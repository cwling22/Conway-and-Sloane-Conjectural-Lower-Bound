import LeanChecker
open Lean
#eval show IO Unit from do
  for line in (← IO.FS.readFile "lakefile.toml").splitOn "[[lean_lib]]" |>.drop 1 do
    let name := (line.splitOn "\"")[1]!
    IO.println ("Checking " ++ name)
    replayFromImports name.toName
  IO.println "Kernel replay complete."
