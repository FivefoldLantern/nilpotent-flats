import Catalog

/-! All 2^24 input triples in Section 4. Each bit is one 4 by 4 corner.
The overflow plane records whether a count ever exceeded seven. -/
namespace Five.Test.Population
set_option maxHeartbeats 0
set_option exponentiation.threshold 65536
set_option maxRecDepth 20000
set_option Elab.async false

def exceeded (m : M) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let c := count m n
    exceeded m n ||| (c.lo &&& c.mid &&& c.hi &&& zeros (times m (bits n)))

def exactMask (a r : Nat) :=
  let m := matrix a r
  let c := count m 32
  test a r &&& (full ^^^ (c.lo ||| c.mid ||| exceeded m 32))

theorem no_rollover {p a r n : Nat} (hp : p < 65536)
    (h : (exceeded (matrix a r) n).testBit p = false) : nulls (entry a p r) n < 8 := by
  induction n with
  | zero => simp [nulls]
  | succ n ih =>
    have z := zeros_spec hp _ _ (act_spec hp a r (bits n) n.testBit (fun i => flag_spec hp _))
    simp only [exceeded,Nat.testBit_or,Nat.testBit_and,z,Bool.or_eq_false_iff] at h
    have h' := ih h.1
    have e := count_spec hp a r n
    dsimp only [value] at e
    rw [Nat.mod_eq_of_lt h'] at e
    have he := h.2
    rw [nulls,← e]
    revert he
    generalize (count (matrix a r) n).hi.testBit p = x
    generalize (count (matrix a r) n).mid.testBit p = y
    generalize (count (matrix a r) n).lo.testBit p = u
    generalize zero5 (act (entry a p r) n.testBit) = v
    cases x <;> cases y <;> cases u <;> cases v <;> decide

theorem mask_sound {p a r : Nat} (hp : p < 65536)
    (h : (exactMask a r).testBit p = true) : Good a p r := by
  have all : full.testBit p = true := (Nat.testBit_two_pow_sub_one 65536 p).trans (decide_eq_true hp)
  simp only [exactMask,test,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_or,all,
    vanish_spec hp, Bool.and_eq_true,Bool.true_xor,Bool.not_eq_true',Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨hi,h0⟩,h1⟩,h2⟩,h3⟩,h4⟩,⟨⟨lo,mi⟩,ho⟩⟩ := h
  have b := no_rollover hp ho
  have e := count_spec hp a r 32
  dsimp only [value] at e
  rw [Nat.mod_eq_of_lt b,lo,mi,hi] at e
  refine ⟨e.symm,?_⟩
  intro j hj
  have q : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases q with rfl|rfl|rfl|rfl|rfl <;> assumption

def accurate (a : Nat) := every (fun r => rows a r == exactMask a r) 16
theorem exact_rows : every accurate 16 = true := by decide +kernel

theorem iff_good {p a r : Nat} (ha : a < 16) (hp : p < 65536) (hr : r < 16) :
    (rows a r).testBit p = true ↔ Good a p r := by
  refine ⟨fun h => ?_, rows_spec ha hp hr⟩
  have e : rows a r = exactMask a r := eq_of_beq (every_spec (every_spec exact_rows ha) hr)
  exact mask_sound hp (e ▸ h)

def pop (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 =>
    let lo := full ^^^ stripe n 15
    let u := pop x n
    (u &&& lo) + ((u >>> (2^n)) &&& lo)

def total (a : Nat) := ((List.range 16).map fun r => pop (rows a r) 16).sum

theorem census :
    16 * 65536 * 16 = 2^24 ∧ ((List.range 16).map total).sum = 214200 ∧
    pop initial 16 = 3990 := by decide +kernel

#print axioms iff_good
#print axioms exact_rows
#print axioms census
end Five.Test.Population
