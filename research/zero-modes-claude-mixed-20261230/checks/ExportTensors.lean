import JointForm

/-! LOCAL CANDIDATE, not qualified. Prints the tensors that `phi_tensors` and `h3_tensors` use, one line per field and representative:
`family monomial representative leaves…` (all `3^n` leaves, in tensor order). Read by `checks/joint_tensors.py`. -/

open Lean Elab Command

def leafOf (e : Expr) : String :=
  match e with
  | .app _ (.app (.const c _) x) =>
    match (x.rawNatLit?.orElse fun _ => x.nat?) with
    | some n => if c == `Int.ofNat then toString n else s!"-{n + 1}"
    | none => "unread"
  | _ => "0"
partial def leavesOf (e : Expr) (n : Nat) (a : Array String) : Array String :=
  if n == 0 then a.push (leafOf e) else
  match e with
  | .app (.app (.app _ x) y) z => leavesOf z (n - 1) (leavesOf y (n - 1) (leavesOf x (n - 1) a))
  | _ => a ++ Array.replicate (3 ^ n) "0"
def line (env : Environment) (s : String) (c : Name) (r n : Nat) : String :=
  match env.find? c with
  | some i => s ++ " " ++ toString r ++ " " ++ " ".intercalate (leavesOf i.value! n #[]).toList
  | none => "missing " ++ toString c

elab "export_tensors" : command => do
  let env ← getEnv
  -- numbers of active triangles; a wrong one would change the digests
  let mut r := 0
  for n in [0, 4, 4, 4, 4, 4, 8, 2, 2, 4, 4, 4, 6, 6, 6, 6, 8, 8] do
    IO.println (line env "S 000" (`FCP.TriangleData ++ Name.mkSimple ("r" ++ toString r)) r n)
    for m in ["003", "012", "021", "030", "102", "111", "120", "201", "210", "300"] do
      IO.println (line env ("Phi " ++ m) (`FCP.BlockArrays ++ Name.mkSimple ("Phi" ++ m) ++ Name.mkSimple ("t" ++ toString r)) r n)
      if m != "111" then
        IO.println (line env ("H3 " ++ m) (`FCP.BlockArrays ++ Name.mkSimple ("H3" ++ m) ++ Name.mkSimple ("t" ++ toString r)) r n)
    r := r + 1
export_tensors
