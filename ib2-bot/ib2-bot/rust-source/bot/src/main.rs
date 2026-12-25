//! Discord bot: .ib2 with a .txt or .lua file gives the readable script back
use serde_json::Value;
use serenity::all::*;
use std::path::{Path, PathBuf};
use std::process::Stdio;
use std::time::{Duration, Instant};
use tokio::sync::Semaphore;

const COMMAND: &str = ".ib2";
const MAX_BYTES: u32 = 8 * 1024 * 1024;
const MAX_FILES: usize = 5;
const TIME_LIMIT: u64 = 420;
const TOKEN: &str = "Discord did not accept the token. Copy it again from the Developer Portal (Bot > Reset Token) into config.json.";
const PLACEHOLDER: &str = "PUT_YOUR_BOT_TOKEN_HERE";

fn root() -> PathBuf {
    std::env::current_exe().ok().and_then(|p| p.parent().map(Path::to_path_buf)).unwrap_or_default()
}

fn stop(why: &str) -> ! {
    println!("{}", why);
    std::process::exit(1)
}

fn token() -> String {
    let file = root().join("config.json");
    let text = match std::fs::read_to_string(&file) {
        Ok(t) => t,
        Err(_) => {
            let _ = std::fs::write(&file, format!("{{\n    \"token\": \"{}\"\n}}\n", PLACEHOLDER));
            String::new()
        }
    };
    let text = text.trim_start_matches('\u{feff}').trim();
    let token = if text.is_empty() {
        String::new()
    } else {
        match serde_json::from_str::<Value>(text) {
            Ok(v) => v["token"].as_str().unwrap_or("").trim().to_string(),
            Err(_) => stop("config.json is not valid. It must look like this:  {\"token\": \"your bot token\"}"),
        }
    };
    if token.is_empty() || token == PLACEHOLDER {
        stop("Open config.json, put your bot token between the quotes, save it and start start.bat again.");
    }
    token
}

/// NAME.lua -> NAME, with characters that every system accepts
fn base(name: &str) -> String {
    let low = name.to_ascii_lowercase();
    let cut = [".txt", ".luau", ".lua"].iter().find(|e| low.ends_with(*e)).map_or(name.len(), |e| name.len() - e.len());
    let s: String = name[..cut].chars().map(|c| if c.is_ascii_alphanumeric() || " ._()-".contains(c) { c } else { '_' }).collect();
    let s: String = s.trim_matches(|c| c == ' ' || c == '.').chars().take(80).collect();
    if s.is_empty() {
        "script".into()
    } else {
        s
    }
}

fn plain(s: &str) -> String {
    let mut o = String::new();
    for c in s.chars() {
        if "\\*_~`|>#[]".contains(c) {
            o.push('\\');
        }
        o.push(c);
    }
    o
}

struct Done {
    info: Value,
    code: Option<Vec<u8>>,
}

fn failed(why: String) -> Done {
    Done { info: serde_json::json!({"ok": false, "error": why}), code: None }
}

fn quiet(c: &mut tokio::process::Command) -> &mut tokio::process::Command {
    #[cfg(windows)]
    c.creation_flags(0x0800_0000);
    c.stdin(Stdio::null()).kill_on_drop(true)
}

struct Folder(PathBuf);

impl Folder {
    fn new() -> std::io::Result<Folder> {
        let t = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).map_or(0, |d| d.as_nanos());
        let p = std::env::temp_dir().join(format!("bot_{}_{:x}", std::process::id(), t));
        std::fs::create_dir(&p)?;
        Ok(Folder(p))
    }
}

impl Drop for Folder {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

struct Handler {
    slots: Semaphore,
}

impl Handler {
    async fn deobfuscate(&self, data: &[u8]) -> Done {
        let mut run = tokio::process::Command::new(root().join("bin").join(format!("ironbrew2{}", std::env::consts::EXE_SUFFIX)));
        let dir = match Folder::new() {
            Ok(d) => d,
            Err(e) => return failed(format!("the temporary folder cannot be written ({})", e)),
        };
        let (src, out) = (dir.0.join("input.lua"), dir.0.join("result"));
        if let Err(e) = tokio::fs::write(&src, data).await {
            return failed(format!("the temporary folder cannot be written ({})", e));
        }
        run.arg(&src).arg(&out).arg((TIME_LIMIT - 20).to_string()).stdout(Stdio::piped()).stderr(Stdio::piped());
        let r = match tokio::time::timeout(Duration::from_secs(TIME_LIMIT), quiet(&mut run).output()).await {
            Err(_) => return failed(format!("it took longer than {} seconds", TIME_LIMIT)),
            Ok(Err(e)) => return failed(format!("ironbrew2.exe could not be started ({})", e)),
            Ok(Ok(r)) => r,
        };
        let err = String::from_utf8_lossy(&r.stderr);
        if !err.trim().is_empty() {
            eprintln!("{}", err.trim());
        }
        let text = String::from_utf8_lossy(&r.stdout);
        let info = match serde_json::from_str::<Value>(text.trim().lines().last().unwrap_or("")) {
            Ok(v) if v.is_object() => v,
            _ => {
                let why: String = err.lines().map(str::trim).filter(|l| !l.is_empty()).last().unwrap_or("no message").chars().take(300).collect();
                return failed(format!("the engine stopped unexpectedly ({}: {})", r.status, why));
            }
        };
        if info["ok"] != true {
            return Done { info, code: None };
        }
        Done { code: std::fs::read(format!("{}_deobf.txt", out.display())).ok(), info }
    }

    async fn reply(&self, ctx: &Context, to: &Message, text: String, files: Vec<CreateAttachment>) -> serenity::Result<Message> {
        let m = CreateMessage::new().content(text).reference_message(to).allowed_mentions(CreateAllowedMentions::new()).add_files(files);
        to.channel_id.send_message(&ctx.http, m).await
    }

    async fn one(&self, ctx: &Context, msg: &Message, a: &Attachment) -> serenity::Result<()> {
        let name = plain(&a.filename);
        if a.size > MAX_BYTES {
            self.reply(ctx, msg, format!("**{}** is too big (limit {} MB).", name, MAX_BYTES >> 20), vec![]).await?;
            return Ok(());
        }
        let mut status = self.reply(ctx, msg, format!("Working on **{}**...", name), vec![]).await?;
        let data = match a.download().await {
            Ok(d) => d,
            Err(e) => {
                println!("{}  download failed: {}", a.filename, e);
                status.edit(&ctx.http, EditMessage::new().content(format!("**{}**: the file could not be downloaded from Discord.", name))).await?;
                return Ok(());
            }
        };
        let r = {
            let _slot = self.slots.acquire().await;
            let t = Instant::now();
            let r = self.deobfuscate(&data).await;
            println!("{}  {}  {:.1}s", a.filename, if r.info["ok"] == true { "ok".into() } else { format!("failed: {}", r.info["error"].as_str().unwrap_or("?")) }, t.elapsed().as_secs_f64());
            r
        };
        let code = match r.code {
            Some(c) => c,
            None => {
                let why: String = r.info["error"].as_str().unwrap_or("no result").chars().take(1500).collect();
                status.edit(&ctx.http, EditMessage::new().content(format!("**{}**: could not do it, {}.", name, why))).await?;
                return Ok(());
            }
        };
        let mut text = format!("**{}** done in {}s.", name, r.info["seconds"]);
        let n = |k: &str| r.info[k].as_i64().unwrap_or(0);
        if n("errors") > 0 {
            text += &format!("\n{} spot(s) could not be read. They are marked with an `error(\"this part of the script could not be recovered\")` line.", n("errors"));
        }
        let b = base(&a.filename);
        let files = vec![CreateAttachment::bytes(code, format!("{}_deobf.txt", b))];
        if let Err(e) = self.reply(ctx, msg, text, files).await {
            println!("Discord error: {}", e);
            status.edit(&ctx.http, EditMessage::new().content(format!("**{}**: Discord refused the result ({}).", name, e))).await?;
            return Ok(());
        }
        status.delete(&ctx.http).await
    }
}

fn good(m: &Message) -> Vec<Attachment> {
    let ok = |a: &&Attachment| {
        let n = a.filename.to_ascii_lowercase();
        [".txt", ".lua", ".luau"].iter().any(|e| n.ends_with(e))
    };
    m.attachments.iter().filter(ok).cloned().collect()
}

#[serenity::async_trait]
impl EventHandler for Handler {
    async fn ready(&self, _: Context, me: Ready) {
        println!("Online as {}. Use {} with a .txt or .lua file.", me.user.name, COMMAND);
    }

    async fn message(&self, ctx: Context, msg: Message) {
        if msg.author.bot {
            return;
        }
        if !msg.content.split_whitespace().next().is_some_and(|w| w.eq_ignore_ascii_case(COMMAND)) {
            return;
        }
        let mut files = good(&msg);
        if files.is_empty() {
            // the file can also be in the message that was replied to
            if let Some(m) = &msg.referenced_message {
                files = good(m);
            }
        }
        let r = if files.is_empty() {
            self.reply(&ctx, &msg, format!("Attach a `.txt` or `.lua` file to `{0}`, or reply with `{0}` to a message that has one.", COMMAND), vec![]).await.map(|_| ())
        } else {
            let mut r = Ok(());
            for a in files.iter().take(MAX_FILES) {
                if let Err(e) = self.one(&ctx, &msg, a).await {
                    println!("Discord error: {}", e);
                }
            }
            if files.len() > MAX_FILES {
                r = self.reply(&ctx, &msg, format!("Only the first {} files were handled.", MAX_FILES), vec![]).await.map(|_| ());
            }
            r
        };
        if let Err(e) = r {
            println!("Discord error: {}", e);
        }
    }
}

#[tokio::main]
async fn main() {
    let token = token();
    println!("Connecting to Discord...");
    let intents = GatewayIntents::GUILDS | GatewayIntents::GUILD_MESSAGES | GatewayIntents::DIRECT_MESSAGES | GatewayIntents::MESSAGE_CONTENT;
    let handler = Handler { slots: Semaphore::new(2) };
    #[allow(unused_mut)]
    let mut http = HttpBuilder::new(&token);
    #[cfg(feature = "fake")]
    if let Ok(p) = std::env::var("FAKE_DISCORD") {
        http = http.proxy(p).ratelimiter_disabled(true);
    }
    let http = http.build();
    // a wrong token or no connection shows here
    if let Err(e) = http.get_current_user().await {
        if let Error::Http(h) = &e {
            if h.status_code().map_or(false, |s| s.as_u16() == 401) {
                stop(TOKEN);
            }
        }
        let mut why = e.to_string();
        let mut c = std::error::Error::source(&e);
        while let Some(x) = c {
            why += &format!(": {}", x);
            c = x.source();
        }
        stop(&format!("Could not reach Discord. Check your internet connection and start again. ({})", why));
    }
    let client = ClientBuilder::new_with_http(http, intents).event_handler(handler).await;
    let r = match client {
        Ok(mut c) => c.start().await,
        Err(e) => Err(e),
    };
    let e = match r {
        Ok(()) => return,
        Err(e) => e,
    };
    if matches!(e, Error::Gateway(GatewayError::InvalidAuthentication)) {
        stop(TOKEN);
    }
    if matches!(e, Error::Gateway(GatewayError::DisallowedGatewayIntents | GatewayError::InvalidGatewayIntents)) {
        stop("Turn on \"Message Content Intent\" in the Developer Portal (your app > Bot > Privileged Gateway Intents), save, and start again.");
    }
    stop(&format!("Could not reach Discord. Check your internet connection and start again. ({})", e));
}
