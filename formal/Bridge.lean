import Coordinates
import Coverage

/-! Any putative affine family gives a picture in every basis of the
four-dimensional hyperplane. Both the basis and the anchor can change. -/
noncomputable section
open Module LinearMap
namespace Five.Test
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Fintype K]

@[instance_reducible] def enum (K T : Type) [Field K] [Fintype K] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] : Fintype T :=
  Fintype.ofEquiv _ (Module.finBasis K T).equivFun.symm.toEquiv

def coded {T : Type} [Fintype T] (c : T → Nat) : List Nat :=
  Finset.univ.toList.map c

theorem in_coded {T : Type} [Fintype T] {c : T → Nat} {v : Nat} :
    v ∈ coded c ↔ ∃ x, c x = v := by simp [coded]

theorem count_coded {T : Type} [Fintype T] [AddCommGroup T] [Module K T]
    [FiniteDimensional K T] (hK : Fintype.card K = 2) (c : T → Nat) :
    (coded c).length = 2 ^ finrank K T := by
  simp only [coded,List.length_map,Finset.length_toList,Finset.card_univ,Five.card_binary hK]

variable [FiniteDimensional K E]
variable {x : E} {f : Module.Dual K E}
variable {P : End K f.ker} {U : Submodule K f.ker} {D : Submodule K (End K f.ker)}
  {R : Submodule K (Module.Dual K f.ker)}

theorem buildFlat (hK : Fintype.card K = 2) (fx : f x = 1)
    (hu : finrank K U ≤ 3) (hd : 4 ≤ finrank K D)
    (he : finrank K U + finrank K D + finrank K R = 8)
    (h : Five.Shared (Five.Admissible x f) P U D R)
    (e : f.ker ≃ₗ[K] (Fin 4 → K)) (z : D) :
    Nonempty (Flat (encodeMat e (P + z.val))
      (fun n => ∃ b : D, encodeMat e b.val = n)) := by
  classical
  letI := enum K U
  letI := enum K R
  letI := enum K D
  let u : U → Nat := fun a => encodeVec e a.val
  let r : R → Nat := fun s => encodeRow e s.val
  let d : D → Nat := fun b => encodeMat e b.val
  have iu : Function.Injective u := fun _ _ eq => Subtype.ext (encodeVec_injective e hK eq)
  have ir : Function.Injective r := fun _ _ eq => Subtype.ext (encodeRow_injective e hK eq)
  have id' : Function.Injective d := fun _ _ eq => Subtype.ext (encodeMat_injective e hK eq)
  have uu := Function.leftInverse_invFun iu
  have dd := Function.leftInverse_invFun id'
  have u0 : u 0 = 0 := encodeVec_zero e
  have d0 : d 0 = 0 := encodeMat_zero e
  have dadd (b c : D) : d (b+c) = d b ^^^ d c := encodeMat_add e hK _ _
  obtain ⟨s,hs⟩ := h
  have hQ (a : U) : ∃ Q t, (a.val = 0 → Q = P) ∧
      ∀ (b : D) (w : R), Five.Admissible x f a.val (Q+b.val) (t+s b+w.val) := by
    obtain ⟨Q,t,h0,hh⟩ := hs a a.property
    exact ⟨Q,t,h0,fun b w => hh b w w.property⟩
  choose Q t h0 hgood using hQ
  let col := fun a => encodeMat e (Q (Function.invFun u a)+z.val)
  let off := fun a => encodeRow e (t (Function.invFun u a)+s z)
  let l := fun b => encodeRow e (s (Function.invFun d b))
  have lz : l 0 = 0 := by
    have dz : Function.invFun d 0 = 0 := d0 ▸ dd 0
    simp [l,dz]
  have cz : col 0 = encodeMat e (P+z.val) := by
    have uz : Function.invFun u 0 = 0 := u0 ▸ uu 0
    simp only [col,uz,h0 0 rfl]
  have un := (Finset.nodup_toList Finset.univ).map iu
  have rn := (Finset.nodup_toList Finset.univ).map ir
  have dn := (Finset.nodup_toList Finset.univ).map id'
  refine ⟨{
    U := coded u, R := coded r, uc := ?_, un := un, rn := rn,
    uz := in_coded.mpr ⟨0,u0⟩, rz := in_coded.mpr ⟨0,encodeRow_zero e⟩,
    ua := ?_, ra := ?_, uLt := ?_, rLt := ?_, P := col, row := off, slope := l,
    pz := cz, pLt := fun _ _ => encodeMat_lt _ _, rowLt := fun _ _ => encodeRow_lt _ _,
    sLt := fun _ _ => encodeRow_lt _ _, s0 := lz, sa := ?_, ok := ?_,
    small := encodeMat_lt _ _, lt := ?_, zero := ⟨0,d0⟩, add := ?_, size := ?_ }⟩
  · rw [count_coded hK]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hu
  · intro a ha b hb
    obtain ⟨a,rfl⟩ := in_coded.mp ha
    obtain ⟨b,rfl⟩ := in_coded.mp hb
    exact in_coded.mpr ⟨a+b,encodeVec_add e hK _ _⟩
  · intro a ha b hb
    obtain ⟨a,rfl⟩ := in_coded.mp ha
    obtain ⟨b,rfl⟩ := in_coded.mp hb
    exact in_coded.mpr ⟨a+b,encodeRow_add e hK _ _⟩
  · intro a ha
    obtain ⟨a,rfl⟩ := in_coded.mp ha
    exact encodeVec_lt e _
  · intro a ha
    obtain ⟨a,rfl⟩ := in_coded.mp ha
    exact encodeRow_lt e _
  · rintro _ _ ⟨b,rfl⟩ ⟨c,rfl⟩
    change l (d b ^^^ d c) = l (d b) ^^^ l (d c)
    simp only [← dadd,l,dd _,map_add,encodeRow_add e hK]
  · intro a ha b hb w hw
    obtain ⟨a,rfl⟩ := in_coded.mp ha
    obtain ⟨b,rfl⟩ := hb
    obtain ⟨w,rfl⟩ := in_coded.mp hw
    change Good (u a) (col (u a) ^^^ d b) (off (u a) ^^^ l (d b) ^^^ r w)
    simp only [col,off,l,uu _,dd _]
    have q := admissible_good e hK fx (hgood a (z+b) w)
    rw [Submodule.coe_add,map_add,← add_assoc,← add_assoc (t a)] at q
    simpa only [encodeMat_add e hK,encodeRow_add e hK,u,d,r] using q
  · rintro _ ⟨b,rfl⟩
    exact encodeMat_lt e _
  · rintro _ _ ⟨b,rfl⟩ ⟨c,rfl⟩
    exact ⟨b+c,dadd b c⟩
  · intro w hw
    have le : (coded d).length ≤ w.length := List.Nodup.length_le_of_subset dn (by
      intro y hy
      exact hw y (in_coded.mp hy))
    rw [count_coded hK] at le
    rw [count_coded hK,count_coded hK]
    refine ⟨le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hd) le,?_⟩
    have m := Nat.mul_le_mul_right (2^finrank K R) (Nat.mul_le_mul_right (2^finrank K U) le)
    rw [← Nat.pow_add,← Nat.pow_add,Nat.add_comm (finrank K D),he] at m
    exact m

theorem picture (hK : Fintype.card K = 2) (fx : f x = 1) (hf : finrank K f.ker = 4)
    (hu : finrank K U ≤ 3) (hd : 4 ≤ finrank K D)
    (he : finrank K U + finrank K D + finrank K R = 8)
    (h : Five.Shared (Five.Admissible x f) P U D R) : Nonempty Picture := by
  classical
  let Frame := f.ker ≃ₗ[K] (Fin 4 → K)
  let pos (e : Frame) (z : D) := encodeMat e (P+z.val)
  let dir (e : Frame) (v : D) := encodeMat e v.val
  let S := fun a => ∃ e : Frame, ∃ z : D, pos e z = a
  let T := fun a b => ∃ e : Frame, ∃ z v : D, pos e z = a ∧ dir e v = b ∧ v ≠ 0
  have base (e : Frame) (z : D) := buildFlat hK fx hu hd he h e z
  have nonzero (e : Frame) (v : D) (hv : v ≠ 0) : dir e v ≠ 0 := by
    intro q
    apply hv
    exact Subtype.ext (encodeMat_injective e hK (q.trans (encodeMat_zero e).symm))
  have move (e : Frame) (w : Nat) (hw : invertible w = true) :
      ∃ e' : Frame, ∀ Q, encodeMat e' Q = turn w (encodeMat e Q) := by
    obtain ⟨gg,hh⟩ := Bool.and_eq_true_iff.mp hw
    exact conjugate e hK (g:=leftM w) (h:=rightM w)
      (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (eq_of_beq gg) (eq_of_beq hh)
  refine ⟨{
    point := S,dir := T,start := ⟨_,(Module.finBasisOfFinrankEq _ _ hf).equivFun,0,rfl⟩,
    mem := ?_,step := ?_,far := ?_,moved := ?_,movedPair := ?_,flat := ?_}⟩
  · rintro _ ⟨e,z,rfl⟩
    obtain ⟨t⟩ := base e z
    have o := t.ok 0 t.uz 0 t.zero 0 t.rz
    rw [t.pz,t.s0,Nat.xor_zero,Nat.xor_zero,Nat.xor_zero] at o
    exact ⟨t.small,line_of_good (by decide) t.small (t.rowLt _ t.uz) o⟩
  · rintro _ ⟨e,z,rfl⟩
    letI := enum K D
    have j := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    haveI : Nontrivial D := Fintype.one_lt_card_iff_nontrivial.mp (by rw [Five.card_binary hK];omega)
    obtain ⟨v,hv⟩ := exists_ne (0:D)
    exact ⟨_,e,z,v,rfl,rfl,hv⟩
  · rintro _ _ ⟨e,z,v,rfl,rfl,hv⟩
    refine ⟨nonzero _ _ hv,encodeMat_lt e _,e,z+v,?_⟩
    simp only [pos,dir,Submodule.coe_add,encodeMat_add e hK,Nat.xor_assoc]
  · rintro w hw _ ⟨e,z,rfl⟩
    obtain ⟨e',hg⟩ := move e w hw
    exact ⟨e',z,hg _⟩
  · rintro w hw _ _ ⟨e,z,v,rfl,rfl,hv⟩
    obtain ⟨e',hg⟩ := move e w hw
    exact ⟨e',z,v,hg _,hg _,hv⟩
  · rintro _ _ ⟨e,z,v,rfl,rfl,hv⟩
    refine ⟨_,base e z,⟨v,rfl⟩,?_⟩
    rintro _ ⟨b,rfl⟩ hb
    exact ⟨e,z,b,rfl,rfl,by rintro rfl; exact hb (encodeMat_zero e)⟩

#print axioms picture
end Five.Test
