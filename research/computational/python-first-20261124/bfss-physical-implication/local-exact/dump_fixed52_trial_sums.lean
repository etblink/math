import BFSSFixed52AssemblyHint

/-! Dump (compiled `#eval`, untrusted) of slice hints and slice sums for the FIXED52 trial
assembly, read by `gen_fixed52_trial_sums.py`. The generated modules re-check every value with
`decide +kernel`; nothing here is evidence. Output: one JSON object per line. -/

open FCP.BFSSFixed52Assembly FCP.BFSSFixed52TrialContribs FCP.BFSSFixed52RequestValues
open FCP.BFSSFixed52AssemblyHint

def sliceN : ℕ := 1000

def hintsOf (L : List (ℚ × RKey)) : List ℕ :=
  L.map fun ck => trialRequests.findIdx fun r => decide (keyOf r = ck.2)

def qStr (q : Option ℚ) : String :=
  match q with
  | some q => s!"\"{q.num}/{q.den}\""
  | none => "null"

def dumpT (name : String) (L : List (ℚ × RKey)) : List String :=
  let m := (L.length + sliceN - 1) / sliceN
  (List.range m).map fun j =>
    let S := (L.drop (j * sliceN)).take sliceN
    let I := hintsOf S
    s!"\{\"target\":\"{name}\",\"j\":{j},\"m\":{m},\"len\":{L.length},\"hints\":{I},\"q\":{qStr (ratSumH trialRequests (29/20) S I)}}"

#eval IO.println (String.intercalate "\n" (dumpT "mass" cMass ++ dumpT "H" cH ++ dumpT "aux" cAux))
