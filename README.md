# IronBrew 2 Deobfuscator Bot

A Discord bot that turns scripts obfuscated with **IronBrew 2** back into readable, runnable Luau. Written in Rust.

Send `.ib2` with a `.txt` or `.lua` file attached and the bot replies with the readable script.

## Features

- Rebuilds the whole script: functions, loops, conditions and tables
- Decrypts encrypted strings, including in big files
- Picks useful variable names from what the script does (`player`, `child`, `input`, names of GUI objects)
- Checks that the result compiles before sending it
- Fast: most scripts take around a second
- No Python or other installs needed

## Example output

```lua
local Players = game:GetService("Players")

Players.PlayerAdded:Connect(function(player)
	if player.Name ~= "Guest" and player.AccountAge > 30 then
		print("Welcome " .. player.Name)
	end
end)

for _, child in pairs(workspace:GetChildren()) do
	if child:IsA("Part") then
		child.Transparency = 0.5
	end
end
```

## Setup

You need 64-bit Windows 10 or 11.

1. Download the project and unzip the whole folder.
2. Open the [Discord Developer Portal](https://discord.com/developers/applications), choose your app, go to **Bot** and turn on **Message Content Intent**.
3. Put your bot token in `config.json`:

   ```json
   {
       "token": "PUT_YOUR_BOT_TOKEN_HERE"
   }
   ```

4. Double-click `start.bat` and keep the window open.

Never share or upload a `config.json` that has your real token in it.

## Usage

| What you do | What you get |
| --- | --- |
| Send `.ib2` with a file attached | `NAME_deobf.txt` with the readable script |
| Reply `.ib2` to a message that has a file | The same, for that file |

You can attach up to 5 files at once, 8 MB each. Accepted types are `.txt`, `.lua` and `.luau`.

## Without Discord

The engine also works from the command line:

```
bin\ironbrew2.exe script.lua result
```

This writes `result_deobf.txt`.

## How it works

1. The bot finds the IronBrew 2 virtual machine inside the file.
2. It runs only the loader, in the Luau program, to get the hidden function table. The script itself is not started.
3. It reads how that file's own machine handles each instruction, so shuffled opcodes and renamed variables don't matter.
4. It decrypts the strings, rebuilds the control flow and writes normal Luau.

## Build from source

Install [Rust](https://rustup.rs), then:

```
cd rust-source/engine
cargo build --release

cd ../bot
cargo build --release
```

Put the results together like this:

```
bot.exe
config.json
start.bat
bin/
  ironbrew2.exe
  luau.exe
  luau-compile.exe
```

## Limits

- Only IronBrew 2 is supported. forks may not be suported.

Put the script, for example scripttt.lua, in the bot folder
Click the folder's address bar, type cmd and press Enter
Run this:
bin\ironbrew2.exe script.lua result
