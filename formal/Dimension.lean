import Bridge
import Attainment

/-! The reduction is for dimension exactly eight. We restrict to a subspace
of this dimension, and recover the original nilpotence predicate. -/
noncomputable section
open Module LinearMap
namespace Five
variable {K E : Type} [Field K] [Fintype K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]

theorem power_five (hn : finrank K E = 5) {M : End K E} (h : IsNilpotent M) : M^5 = 0 := by
  obtain ⟨k,hk⟩ := h
  have q := Module.End.ker_pow_le_ker_pow_finrank M k
  rw [hk,hn] at q
  apply LinearMap.ext
  intro x
  exact q (show x ∈ (0 : End K E).ker by simp)

theorem bound_of_empty (empty : Test.Picture → False) (hK : Fintype.card K = 2)
    (hn : finrank K E = 5) (A : End K E) (V : Submodule K (End K E))
    (hr : ∀ B : V, finrank K (A + (B : End K E)).range = 3)
    (hnil : ∀ B : V, IsNilpotent (A + (B : End K E))) :
    finrank K V ≤ 7 := by
  classical
  by_contra! h
  obtain ⟨b,hb⟩ := exists_linearIndependent_of_le_finrank (show 8 ≤ finrank K V from h)
  let W := Submodule.span K (Set.range b)
  have dim : finrank K W = 8 := (finrank_span_eq_card hb).trans (Fintype.card_fin 8)
  let T := W.map V.subtype
  have dt : finrank K T = 8 := (Submodule.finrank_map_subtype_eq V W).trans dim
  have sub : T ≤ V := by
    rintro _ ⟨z,_,rfl⟩
    exact z.property
  obtain ⟨x,f,hx,hf,P,U,D,R,hu,hd,he,_,hs⟩ :=
    reduction hK hn A T dt (fun z => hr ⟨z.val,sub z.property⟩)
      (fun z => power_five hn (hnil ⟨z.val,sub z.property⟩))
  obtain ⟨p⟩ := Test.picture hK hx hf hu hd he hs
  exact empty p

end Five
