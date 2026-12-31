import Catalog
/-! Helpers to elaborate the finite certificate. Only ordinary declarations
and kernel-checked proofs are exported. No file access or foreign code. -/
namespace Five.Test
open Lean Elab Command

def unpack (s : String) : List Nat := (s.splitOn " ").map String.toNat!

def addValue (n : Name) (type val : Expr) : CommandElabM Unit := do
  liftCoreM <| addDecl (.defnDecl {
    name := n, levelParams := [], type := type, value := val,
    hints := .abbrev, safety := .safe })

def lit (k : Nat) := Syntax.mkNumLit (toString k)

def makeBatch (a : Nat) (m : Nat) (offset : Nat) (digits : String) : CommandElabM Unit := do
  let mut mask := m
  let mut i := offset
  let mut names := #[]
  let mut proof := ← `(True.intro)
  let mut steps := #[]
  for row in digits.splitOn "/" do
    let items := row.splitOn ";"
    let v := items.head!.toNat!
    let ws := unpack items[1]!
    let ls := (items.drop 2).map unpack
    let label := s!"c{a}_{i}"
    let n := Name.str `Five.Test label
    let pname := mkIdent (Name.mkSimple s!"pass_{label}")
    let j := mkIdent n
    let t := lit a
    let val := mkApp4 (mkConst ``Job.mk) (mkRawNatLit v) (mkRawNatLit mask) (toExpr ws) (toExpr ls)
    addValue n (mkConst ``Job) val
    elabCommand (← `(theorem $pname : accepted $t $j = true := by decide +kernel))
    names := names.push j
    steps := steps.push pname
    mask := mask ^^^ marks ws
    i := i+1
  for s in steps.reverse do
    proof ← `(And.intro $s $proof)
  let name := mkIdent (Name.mkSimple s!"batch_{a}_{offset}")
  let pn := mkIdent (Name.mkSimple s!"checked_{a}_{offset}")
  let t := lit a
  elabCommand (← `(noncomputable def $name : List Job := [$[$names],*]))
  elabCommand (← `(theorem $pn : passed $t $name := $proof))

end Five.Test
