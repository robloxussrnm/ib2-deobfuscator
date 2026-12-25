IronBrew 2 deobfuscator bot (.ib2)

1. Unzip the whole folder.
2. Discord Developer Portal (https://discord.com/developers/applications): open your app > Bot.
   Turn on "Message Content Intent" and save.
3. Open config.json and put your bot token between the quotes.
4. Double-click start.bat. Keep the window open.
5. In Discord, send .ib2 with a .txt or .lua file attached.
   Replying .ib2 to a message that has a file also works. Up to 5 files at once, 8 MB each.

You get NAME_deobf.txt, the readable script. Names of local variables are not stored in an
obfuscated file, so the bot picks new ones from what the script does with them.
IronBrew 2 adds no tamper checks of its own, so there is no tamper file.

Only works on IronBrew 2 scripts. Needs 64-bit Windows 10 or 11 and nothing else.
If you already run another bot with the same token, close it first, or both will answer.
If something "could not be started", look whether your antivirus moved an .exe away.
rust-source has the Rust code of the engine and of the bot ("cargo build --release" builds each).
bin also holds the Luau programs (https://luau.org, MIT license), built from the official source.
