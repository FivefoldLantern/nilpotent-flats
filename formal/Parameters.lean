import Population

/-! Section 1 in the column packing of BinaryTest. Bits 0 to 6 select
t,a,b,c,d,e,f, in that order. The bottom row is identically zero. -/
namespace Five.Test.Population
set_option maxHeartbeats 0
set_option maxRecDepth 30000
set_option Elab.async false

def family (q : Nat) : Nat × Nat :=
  let b := fun i => (q.testBit i).toNat
  (8 + 4*b 6 + 2*b 5 + b 3,
   16*b 0 + 256*(b 1 + 2*(1-b 0)) + 4096*(b 2 + 2*b 4 + 4))

theorem size_and_distinct :
    2^7 = (128 : Nat) ∧ ((List.range 128).map family).Nodup := by decide +kernel

theorem all_members :
    every (fun q =>
      let x := family q
      (decide (x.1 < 16) && decide (x.2 < 65536)) && (rows x.1 0).testBit x.2)
        128 = true := by decide +kernel

theorem good_example {q : Nat} (h : q < 128) : Good (family q).1 (family q).2 0 := by
  have e := Bool.and_eq_true_iff.mp (every_spec all_members h)
  have b := Bool.and_eq_true_iff.mp e.1
  exact (iff_good (of_decide_eq_true b.1) (of_decide_eq_true b.2) (by decide : 0 < 16)).mp e.2

theorem incidence_numbers : 256*3 = (768 : Nat) ∧ 31 * 24 < 768 ∧
    (∀ i : Nat, i ≤ 8 → 25 ≤ 2^i → 5 ≤ i) := by
  refine ⟨rfl,by decide,?_⟩
  intro i _ hi
  apply Classical.byContradiction
  intro h
  have h' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h' with rfl|rfl|rfl|rfl|rfl <;> exact absurd hi (by decide)

#print axioms size_and_distinct
#print axioms all_members
#print axioms good_example
#print axioms incidence_numbers
end Five.Test.Population
