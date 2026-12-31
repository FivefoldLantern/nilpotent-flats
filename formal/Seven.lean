import Anchors
import Dimension
import Last

/-! The main result. Every terminal list is compared with its actual
input to the row test. The conclusion involves only endomorphisms. -/
namespace Five
open Module LinearMap
namespace Test
set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem same72 : terminals jobs72 = last72 := by decide +kernel
theorem same20 : terminals jobs20 = last20 := by decide +kernel
theorem same315 : terminals jobs315 = last315 := by decide +kernel

theorem no_picture (p : Picture) : False := by
  apply exhaustive p
  · rw [same72]
    exact fun b hb => noLift_sound (last72_ok b hb)
  · rw [same20]
    exact fun b hb => noLift_sound (last20_ok b hb)
  · rw [same315]
    exact fun b hb => noLift_sound (last315_ok b hb)
end Test

variable {K E : Type} [Field K] [Fintype K] [AddCommGroup E] [Module K E]
  [FiniteDimensional K E]

theorem upper (hK : Fintype.card K = 2) (hn : finrank K E = 5)
    (A : End K E) (V : Submodule K (End K E))
    (hr : ∀ B : V, finrank K (A + (B : End K E)).range = 3)
    (hnil : ∀ B : V, IsNilpotent (A + (B : End K E))) :
    finrank K V ≤ 7 :=
  bound_of_empty Test.no_picture hK hn A V hr hnil

/-- The possible affine dimensions have greatest element seven. -/
theorem seven (hK : Fintype.card K = 2) (hn : finrank K E = 5) :
    IsGreatest {d : ℕ | ∃ (A : End K E) (V : Submodule K (End K E)),
      finrank K V = d ∧ (∀ B : V, finrank K (A + (B : End K E)).range = 3) ∧
      ∀ B : V, IsNilpotent (A + (B : End K E))} 7 := by
  constructor
  · obtain ⟨A,V,hv,hr,hp⟩ := attainment hK hn
    exact ⟨A,V,hv,hr,fun B => ⟨5,hp B⟩⟩
  · rintro _ ⟨A,V,rfl,hr,hnil⟩
    exact upper hK hn A V hr hnil

#print axioms Test.no_picture
#print axioms upper
#print axioms attainment
#print axioms seven

end Five
