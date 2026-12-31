import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The seven-parameter affine family of Nicolas, transported to an arbitrary
five-dimensional vector space over a two-element field. -/
noncomputable section
open Module LinearMap
namespace Five
namespace Example
set_option maxHeartbeats 2200000
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (e : E ≃ₗ[K] (Fin 5 → K))

def entries (q : Fin 7 → K) (x : Fin 5 → K) : Fin 5 → K :=
  ![q 0*x 1 + q 1*x 2 + q 2*x 3 + q 3*x 4,
    q 0*x 2 + q 4*x 3 + q 5*x 4, q 6*x 4, 0, 0]

def member (q : Fin 7 → K) : End K E where
  toFun x := e.symm (entries q (e x))
  map_add' x y := by
    apply e.injective
    simp [entries, funext_iff, Fin.forall_fin_succ]
    repeat' apply And.intro
    all_goals ring
  map_smul' c x := by
    apply e.injective
    simp [entries, funext_iff, Fin.forall_fin_succ]
    repeat' apply And.intro
    all_goals ring

@[simp] theorem member_apply (q : Fin 7 → K) (x : E) :
    e (member e q x) = entries q (e x) := e.apply_symm_apply _

def directions : (Fin 7 → K) →ₗ[K] End K E where
  toFun := member e
  map_add' q r := by
    apply LinearMap.ext
    intro x
    apply e.injective
    simp [entries, funext_iff, Fin.forall_fin_succ]
    repeat' apply And.intro
    all_goals ring
  map_smul' c q := by
    apply LinearMap.ext
    intro x
    apply e.injective
    simp [entries, funext_iff, Fin.forall_fin_succ]
    repeat' apply And.intro
    all_goals ring

theorem injective : Function.Injective (directions e) := by
  intro q r h
  have test (x : Fin 5 → K) : entries q x = entries r x := by
    change member e q = member e r at h
    simpa using congrArg (fun f : End K E => e (f (e.symm x))) h
  have a := test ![0,1,0,0,0]
  have b := test ![0,0,1,0,0]
  have c := test ![0,0,0,1,0]
  have d := test ![0,0,0,0,1]
  simp [entries, funext_iff, Fin.forall_fin_succ] at a b c d ⊢
  exact ⟨a,b.1,c.1,d.1,c.2,d.2.1,d.2.2⟩

def origin : End K E where
  toFun x := e.symm ![0, e x 2, e x 3, e x 4, 0]
  map_add' x y := by
    apply e.injective
    simp
  map_smul' c x := by
    apply e.injective
    simp

def family (q : Fin 7 → K) := origin e + directions e q

theorem coords (q : Fin 7 → K) (x : E) :
    e (family e q x) =
    ![q 0*e x 1 + q 1*e x 2 + q 2*e x 3 + q 3*e x 4,
      (1+q 0)*e x 2 + q 4*e x 3 + q 5*e x 4, e x 3 + q 6*e x 4, e x 4, 0] := by
  unfold family
  rw [LinearMap.add_apply, map_add]
  change e (e.symm _) + e (member e q x) = _
  simp [entries, funext_iff, Fin.forall_fin_succ]
  ring

theorem fifth (q : Fin 7 → K) : family e q ^ 5 = 0 := by
  apply LinearMap.ext
  intro x
  apply e.injective
  simp [pow_succ, Module.End.mul_apply, coords, funext_iff, Fin.forall_fin_succ]

theorem binary [Fintype K] (hK : Fintype.card K = 2) (x : K) : x = 0 ∨ x = 1 := by
  classical
  have u : ({0,1} : Finset K) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hK, zero_ne_one]
  have a : x ∈ ({0,1} : Finset K) := u.symm ▸ Finset.mem_univ x
  simpa using a

def pair (a b : K) : (Fin 2 → K) →ₗ[K] E where
  toFun v := e.symm ![v 0,a*v 1,b*v 1,0,0]
  map_add' x y := by
    apply e.injective
    simp [mul_add]
  map_smul' c x := by
    apply e.injective
    simp [funext_iff, Fin.forall_fin_succ]
    repeat' apply And.intro
    all_goals ring

@[simp] theorem pair_apply (a b : K) (v : Fin 2 → K) :
    e (pair e a b v) = ![v 0,a*v 1,b*v 1,0,0] := e.apply_symm_apply _

theorem kernel [Fintype K] (hK : Fintype.card K = 2) (q : Fin 7 → K) :
    finrank K (family e q).ker = 2 := by
  have two : (1:K) + 1 = 0 := by
    rcases binary hK (1+1) with h|h
    · exact h
    · have h' : (1:K) + 1 = 1 + 0 := by rw [add_zero, h]
      exact (one_ne_zero (add_left_cancel h')).elim
  have desc (x : E) : x ∈ (family e q).ker ↔
      e x 4 = 0 ∧ e x 3 = 0 ∧ (1 + q 0) * e x 2 = 0 ∧ q 0 * e x 1 + q 1 * e x 2 = 0 := by
    rw [LinearMap.mem_ker, ← e.injective.eq_iff, coords, map_zero]
    simp [funext_iff, Fin.forall_fin_succ]
    constructor
    · rintro ⟨h1,h2,h3,h4⟩
      simp [h4] at h3
      simp [h4,h3] at h1 h2
      exact ⟨h4,h3,h2,h1⟩
    · rintro ⟨h4,h3,h2,h1⟩
      simp [h4,h3,h2,h1]
  rcases binary hK (q 0) with h|h
  · have eq : (family e q).ker = (pair e 1 0).range := by
      ext x
      rw [desc, LinearMap.mem_range]
      constructor
      · rintro ⟨h4,h3,h2,_⟩
        simp [h] at h2
        refine ⟨![e x 0,e x 1], e.injective ?_⟩
        simp [funext_iff, Fin.forall_fin_succ,h4,h3,h2]
      · rintro ⟨v,rfl⟩
        simp [h]
    have hi : Function.Injective (pair e 1 0) := by
      intro v w hv
      simpa [funext_iff, Fin.forall_fin_succ] using congrArg e hv
    rw [eq, LinearMap.finrank_range_of_inj hi, Module.finrank_pi, Fintype.card_fin]
  · have eq : (family e q).ker = (pair e (-q 1) 1).range := by
      ext x
      rw [desc, LinearMap.mem_range]
      constructor
      · rintro ⟨h4,h3,_,h1⟩
        rw [h, one_mul] at h1
        have hh := eq_neg_of_add_eq_zero_left h1
        refine ⟨![e x 0,e x 2], e.injective ?_⟩
        simp [funext_iff, Fin.forall_fin_succ,h4,h3,hh]
      · rintro ⟨v,rfl⟩
        simp [h,two]
    have hi : Function.Injective (pair e (-q 1) 1) := by
      intro v w hv
      have hc := congrArg e hv
      simp [funext_iff, Fin.forall_fin_succ] at hc ⊢
      exact ⟨hc.1,hc.2.2⟩
    rw [eq, LinearMap.finrank_range_of_inj hi, Module.finrank_pi, Fintype.card_fin]

end Example

open Example
variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
  [Fintype K] [FiniteDimensional K E]

theorem attainment (hK : Fintype.card K = 2) (hn : finrank K E = 5) :
    ∃ (A : End K E) (V : Submodule K (End K E)), finrank K V = 7 ∧
      (∀ B : V, finrank K (A + (B : End K E)).range = 3) ∧
      ∀ B : V, (A + (B : End K E)) ^ 5 = 0 := by
  let e := (Module.finBasisOfFinrankEq K E hn).equivFun
  refine ⟨origin e,(directions e).range, ?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj (Example.injective e), Module.finrank_pi, Fintype.card_fin]
  · rintro ⟨B,q,rfl⟩
    change finrank K (family e q).range = 3
    have h := (family e q).finrank_range_add_finrank_ker
    rw [Example.kernel e hK q, hn] at h
    omega
  · rintro ⟨B,q,rfl⟩
    exact fifth e q

#print axioms attainment
end Five
