import Lean
/-! `lean --run closure.lean ROOT_MODULE ROOT_CONSTANT`, with LEAN_PATH set. One line for each module in the import closure of ROOT_MODULE:
module, number of its constants, number of those on which ROOT_CONSTANT depends (through types and values), imports. Last line: the axioms reached. -/
open Lean
def main (a : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root := a[1]!.toName
  let env ← importModules #[{module := a[0]!.toName}] {}
  let some _ := env.find? root | throw (IO.userError "root not found")
  let mut st := #[root]
  let mut seen : Std.HashSet Name := {}
  let mut ax : List String := []
  let mut hit : Array Nat := Array.replicate env.header.moduleNames.size 0
  while h : st.size > 0 do
    let c := st[st.size - 1]
    st := st.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some i := env.find? c | throw (IO.userError s!"missing {c}")
    let some k := env.getModuleIdxFor? c | throw (IO.userError s!"no module {c}")
    hit := hit.modify k.toNat (· + 1)
    if i matches .axiomInfo _ then ax := toString c :: ax
    for d in i.getUsedConstantsAsSet do
      if !seen.contains d then st := st.push d
    if let .inductInfo v := i then
      for d in v.ctors do st := st.push d
  let mut k := 0
  for m in env.header.moduleNames do
    let d := env.header.moduleData[k]!
    IO.println s!"{m}\t{d.constNames.size}\t{hit[k]!}\t{" ".intercalate (d.imports.toList.map (toString ·.module))}"
    k := k + 1
  IO.println s!"AXIOMS\t{seen.size}\t{" ".intercalate ax}"
