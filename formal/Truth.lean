import Planes
import Lean.Elab.Command

/-! The elaborator suggests literals. Kernel reduction proves each equality.
All quantified bounds are explicit in rows_spec. -/
namespace Five.Test
open Lean Elab Term
set_option maxHeartbeats 0
set_option maxRecDepth 8000

def node (l r : Nat → Nat) (i : Nat) := if i % 2 = 0 then l (i/2) else r (i/2)
def leaf (n : Nat) (_ : Nat) := n
def trie : Nat → (Nat → Nat) → Expr
  | 0, f => mkApp (mkConst ``leaf) (mkRawNatLit (f 0))
  | k+1, f => mkApp2 (mkConst ``node) (trie k (fun i => f (2*i))) (trie k (fun i => f (2*i+1)))

elab "testTable" : term => return trie 8 (fun i => test (i/16) (i%16))
def data : Nat → Nat := testTable
def rows (a r : Nat) := data (16*a+r)

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => f n && every f n

theorem every_spec {f : Nat → Bool} {n : Nat} (h : every f n = true) {i : Nat} (hi : i < n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
    by_cases he : i = n
    · exact he.symm ▸ h1
    exact ih h2 (by omega)

def line (a : Nat) := every (fun r => test a r == rows a r) 16

open Lean.Elab.Command in
run_cmd do
  for a in [:16] do
    let name := mkIdent (Name.mkSimple s!"line_{a}")
    let arg := Syntax.mkNumLit (toString a)
    elabCommand (← `(theorem $name : line $arg = true := by decide +kernel))

theorem all_lines : every line 16 = true := by
  simp only [every,line_15,line_14,line_13,line_12,line_11,line_10,line_9,line_8,
    line_7,line_6,line_5,line_4,line_3,line_2,line_1,line_0,Bool.true_and]

theorem rows_spec {a p r : Nat} (ha : a < 16) (hp : p < 65536) (hr : r < 16)
    (h : Good a p r) : (rows a r).testBit p = true := by
  have q := every_spec (every_spec all_lines ha) hr
  have e : test a r = rows a r := eq_of_beq q
  rw [← e]
  exact test_spec hp h

#print axioms rows_spec
end Five.Test
