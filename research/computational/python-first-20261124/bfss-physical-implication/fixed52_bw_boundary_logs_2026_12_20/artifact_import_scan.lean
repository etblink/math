import Lean
open Lean
partial def walk (d : System.FilePath) : IO (Array System.FilePath) := do
  let mut acc := #[]
  for e in (← d.readDir) do
    if (← e.path.isDir) then acc := acc ++ (← walk e.path)
    else if e.path.extension == some "olean" then acc := acc.push e.path
  return acc
#eval show IO Unit from do
  let roots := #["/home/claude/bu_art/x/compiled/.lake/build/lib/lean/diagnostics",
                 "/home/claude/bu_art/x/compiled/.lake/build/lib/lean/OAI"]
  let mut names : Std.HashSet String := {}
  for r in roots do
    for f in (← walk r) do
      let (md, reg) ← readModuleData f
      for i in md.imports do names := names.insert (toString i.module)
  let out := names.toArray.qsort (· < ·)
  IO.FS.writeFile "/home/claude/olimp/imports.txt" (String.intercalate "\n" out.toList)
  IO.println s!"{out.size} distinct imports"
