import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-! A finite reduction for the binary rank-three problem.
The two exhaustive searches are run separately from this file. -/
noncomputable section
open Module LinearMap Submodule Finset
namespace Five

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]

section Counts
variable [Fintype K] [FiniteDimensional K E]
@[instance_reducible] private def enumSpace (K E : Type) [Field K] [Fintype K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] : Fintype E :=
  Fintype.ofEquiv _ (Module.finBasis K E).equivFun.symm.toEquiv

theorem card_binary (h : Fintype.card K = 2) [Fintype E] :
    Fintype.card E = 2 ^ finrank K E := by
  rw [Fintype.card_congr (Module.finBasis K E).equivFun.toEquiv,
    Fintype.card_fun, Fintype.card_fin, h]

/-- A binary affine family of dimension eight, acting on a five-space
with rank three, has a nonzero vector killed in a fibre of dimension
at least five. The result bounds the dimension of the evaluation image. -/
theorem incidence (hK : Fintype.card K = 2) (hn : finrank K E = 5)
    (A : End K E) (V : Submodule K (End K E)) (hv : finrank K V = 8)
    (hr : ∀ B : V, finrank K (A + (B : End K E)).range = 3) :
    ∃ (x : E) (B : V), x ≠ 0 ∧ (A + (B : End K E)) x = 0 ∧
      finrank K ((LinearMap.applyₗ x).domRestrict V).range ≤ 3 := by
  classical
  let _ := enumSpace K E
  let _ := enumSpace K V
  let m (B : V) := A + (B : End K E)
  let X := (Finset.univ : Finset E).erase 0
  have cx : X.card = 31 := by
    unfold X
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,card_binary hK,hn]
    decide
  have cv : Fintype.card V = 256 := by rw [card_binary hK,hv]; decide
  have row (B : V) : (∑ x ∈ X, if m B x = 0 then 1 else 0 : ℕ) = 3 := by
    let _ := enumSpace K (m B).ker
    have hk : finrank K (m B).ker = 2 := by
      have z := (m B).finrank_range_add_finrank_ker
      have z' : finrank K (m B).range = 3 := hr B
      omega
    have ck : (∑ x : E, if m B x = 0 then 1 else 0 : ℕ) = 4 := by
      rw [Finset.sum_boole]
      have hn' := card_binary (E := (m B).ker) hK
      rw [hk, Fintype.card_subtype] at hn'
      simpa [LinearMap.mem_ker] using hn'
    have e := Finset.sum_erase_add _ (fun x => if m B x = 0 then (1:ℕ) else 0)
      (Finset.mem_univ 0)
    rw [ck] at e
    simp only [map_zero, if_true] at e
    unfold X
    omega
  by_contra hh
  push Not at hh
  have col (x : E) (hx : x ∈ X) :
      (∑ B : V, if m B x = 0 then 1 else 0 : ℕ) ≤ 16 := by
    have ne : x ≠ 0 := (Finset.mem_erase.mp hx).1
    rw [Finset.sum_boole]
    by_cases e : ∃ B : V, m B x = 0
    · obtain ⟨B,hB⟩ := e
      let f : V →ₗ[K] E := (LinearMap.applyₗ x).domRestrict V
      let _ := enumSpace K f.ker
      have hdim : finrank K f.ker ≤ 4 := by
        have hh' : 3 < finrank K f.range := hh x B ne hB
        have eq := f.finrank_range_add_finrank_ker
        omega
      let g : {D : V // m D x = 0} → f.ker := fun D =>
        ⟨D.val - B,by
          rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
          exact add_left_cancel (a := A x) (D.property.trans hB.symm)⟩
      have hg : Function.Injective g := by
        intro s t h
        exact Subtype.ext (sub_left_inj.mp (show s.val - B = t.val - B from congrArg Subtype.val h))
      rw [← Fintype.card_subtype]
      apply (Fintype.card_le_of_injective g hg).trans
      rw [card_binary hK]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hdim
    · push Not at e
      simp [e]
  have z := Finset.sum_le_sum col
  rw [Finset.sum_comm, Finset.sum_const_nat (fun B _ => row B),
    Finset.card_univ, cv, Finset.sum_const, cx] at z
  norm_num at z
end Counts


section Reduction
set_option maxHeartbeats 460000
/-- Necessary condition tested in both searches. The zero column has a
specified anchor A. Other origins can be chosen separately at each label. -/
def Shared (ok : E → End K E → Module.Dual K E → Prop) (A : End K E)
    (U : Submodule K E) (D : Submodule K (End K E))
    (R : Submodule K (Module.Dual K E)) : Prop :=
  ∃ slope : D →ₗ[K] Module.Dual K E, ∀ a ∈ U, ∃ P r, (a = 0 → P = A) ∧
    ∀ (b : D) (s : Module.Dual K E), s ∈ R → ok a (P + b.val) (r + slope b + s)

/-- The common linear part is essential: this statement does not require
the independently chosen origins to assemble into an affine map. -/
theorem common_lift {F : Type} [AddCommGroup F] [Module K F]
    [FiniteDimensional K F] [FiniteDimensional K E] (hdim : finrank K E = 4)
    (ok : E → End K E → Module.Dual K E → Prop)
    (pair : ∀ a P r s, ok a P r → ok a P s → r a = s a)
    (A : End K E) (b₀ : Module.Dual K E)
    (c : F →ₗ[K] E) (p : F →ₗ[K] End K E) (r : F →ₗ[K] Module.Dual K E)
    (hi : ∀ v, c v = 0 → p v = 0 → r v = 0 → v = 0)
    (hv : finrank K F = 8) (hu : finrank K c.range ≤ 3)
    (hall : ∀ v, ok (c v) (A + p v) (b₀ + r v)) :
    ∃ (U : Submodule K E) (D : Submodule K (End K E))
      (R : Submodule K (Module.Dual K E)),
      finrank K U ≤ 3 ∧ 4 ≤ finrank K D ∧
      finrank K U + finrank K D + finrank K R = 8 ∧
      R ≤ U.dualAnnihilator ∧ Shared ok A U D R := by
  classical
  let U := c.range
  let q := p.domRestrict c.ker
  let D := q.range
  let k := c.ker.subtype.comp q.ker.subtype
  let w := r.comp k
  let R := w.range
  have cin (v : c.ker) : c v = 0 := v.property
  have pin (v : q.ker) : p (k v) = 0 := v.property
  have wi : Function.Injective w := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v h
    exact Subtype.ext (Subtype.ext (hi (k v) (cin v.val) (pin v) h))
  have size : finrank K U + finrank K D + finrank K R = 8 := by
    have a1 := c.finrank_range_add_finrank_ker
    have a2 := q.finrank_range_add_finrank_ker
    have a3 := LinearMap.finrank_range_of_inj wi
    unfold U D R
    omega
  have ann : R ≤ U.dualAnnihilator := by
    rintro _ ⟨v,rfl⟩
    rw [Submodule.mem_dualAnnihilator]
    rintro _ ⟨t,rfl⟩
    have h := hall (t + k v)
    have hz : c (k v) = 0 := cin v.val
    rw [map_add, hz, add_zero, map_add, pin, add_zero, map_add, ← add_assoc] at h
    have e := pair _ _ _ _ h (hall t)
    rw [LinearMap.add_apply, add_eq_left] at e
    exact e
  have dimD : 4 ≤ finrank K D := by
    have z := Subspace.finrank_add_finrank_dualAnnihilator_eq U
    have z' := Submodule.finrank_mono ann
    omega
  refine ⟨U,D,R,hu,dimD,size,ann,?_⟩
  obtain ⟨s,hs⟩ := q.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr q.surjective_rangeRestrict)
  refine ⟨r.comp (c.ker.subtype.comp s), ?_⟩
  intro a ha
  have ex : ∃ z, c z = a ∧ (a = 0 → p z = 0) := by
    by_cases hn : a = 0
    · exact ⟨0,(map_zero _).trans hn.symm,fun _ => map_zero _⟩
    obtain ⟨v,hv'⟩ := ha
    exact ⟨v,hv',fun h => (hn h).elim⟩
  obtain ⟨z,ha',h0⟩ := ex
  refine ⟨A + p z,b₀ + r z,fun h => by rw [h0 h,add_zero],?_⟩
  rintro b _ ⟨v,rfl⟩
  have hq : p (s b) = b.val := congrArg Subtype.val (LinearMap.congr_fun hs b)
  have e := hall (z + (s b).val + k v)
  have hcol : c (k v) = 0 := cin v.val
  rw [map_add,map_add,ha',cin,hcol,add_zero,add_zero,
      map_add,map_add,hq,pin,add_zero,← add_assoc,
      map_add,map_add,← add_assoc,← add_assoc] at e
  exact e
end Reduction


section Coordinates
variable [FiniteDimensional K E]

/-- Coordinates in the direct sum ker(f) + Kx with f(x)=1.
Admissibility retains the rank and fifth power in the original space. -/
def Admissible (x : E) (f : Module.Dual K E)
    (a : f.ker) (P : End K f.ker) (b : Module.Dual K f.ker) : Prop :=
  ∃ M : End K E, finrank K M.range = 3 ∧ M ^ 5 = 0 ∧
    M x = a.val ∧ ∀ z : f.ker, M z.val = (P z).val + b z • x

omit [FiniteDimensional K E] in
theorem kills_fixed {M : End K E} (hn : M ^ 5 = 0) {x : E}
    (he : M x = x) : x = 0 := by
  have aux (j : ℕ) : (M^j) x = x := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ,Module.End.mul_apply,he,ih]
  have h := aux 5
  rw [hn] at h
  exact h.symm


/- A one-dimensional change cannot move the trajectory started at x.
This step uses powers only and works in every characteristic. -/
omit [FiniteDimensional K E] in
private theorem descend {x : E} {M N : End K E} {m : ℕ}
    (pert : ∀ z, ∃ b : K, N z = M z + b • x)
    (dead : (M^(m+1)) x = 0) (live : (M^m) x ≠ 0)
    (q : ℕ) (small : q ≤ m+1) (y : E)
    (hM : (M^(m+1)) y = 0) (hN : (N^q) y = 0) :
    N y = M y ∧ (M^q) y = 0 := by
  induction q generalizing y with
  | zero =>
    change y = 0 at hN
    simp [hN]
  | succ q ih =>
    obtain ⟨b,hb⟩ := pert y
    have he : (M^(m+1)) (N y) = 0 := by
      rw [hb,map_add,map_smul,dead,smul_zero,add_zero,
          ← Module.End.mul_apply,← pow_succ,pow_succ',Module.End.mul_apply,hM,map_zero]
    rw [pow_succ,Module.End.mul_apply] at hN
    have e := (ih (by omega) (N y) he hN).2
    have e' : (M^m) (N y) = 0 := by
      rw [show m = (m-q)+q by omega, pow_add,Module.End.mul_apply,e,map_zero]
    rw [hb,map_add,map_smul,← Module.End.mul_apply,← pow_succ,hM,zero_add] at e'
    have h : N y = M y := by
      rw [hb,(smul_eq_zero.mp e').resolve_right live, zero_smul, add_zero]
    exact ⟨h,by rw [pow_succ,Module.End.mul_apply,← h,e]⟩

omit [FiniteDimensional K E] in
theorem same_second {x : E} {M N : End K E}
    (pert : ∀ z, ∃ b : K, N z = M z + b • x) (h : N x = M x)
    (m : ℕ) (hM : (M^m) x = 0) (hN : (N^m) x = 0) : N (N x) = M (M x) := by
  induction m with
  | zero => change x = 0 at hM; simp [hM]
  | succ m ih =>
    by_cases e : (M^m) x = 0
    · by_cases e' : (N^m) x = 0
      · exact ih e e'
      have hrev (z) : ∃ b : K, M z = N z + b • x := by
        obtain ⟨b,hb⟩ := pert z
        exact ⟨-b,by rw [hb,neg_smul,add_neg_cancel_right]⟩
      have z := descend hrev hN e' m (by omega) (M x)
        (by rw [← h,← Module.End.mul_apply,← pow_succ,pow_succ',Module.End.mul_apply,hN,map_zero])
        (by rw [← Module.End.mul_apply,← pow_succ,hM])
      exact (congrArg N h).trans z.1.symm
    have z := descend pert hM e m (by omega) (N x)
      (by rw [h,← Module.End.mul_apply,← pow_succ,pow_succ',Module.End.mul_apply,hM,map_zero])
      (by rw [← Module.End.mul_apply,← pow_succ,hN])
    exact z.1.trans (congrArg M h)

omit [FiniteDimensional K E] in
/-- The allowable rows in one block all have the same value on its column. -/
theorem pair_rule (x : E) (f : Module.Dual K E) (fx : f x = 1)
    (a : f.ker) (P : End K f.ker) (r s : Module.Dual K f.ker)
    (hr : Admissible x f a P r) (hs : Admissible x f a P s) : r a = s a := by
  obtain ⟨M,_,hm,ma,mp⟩ := hr
  obtain ⟨N,_,hn,na,np⟩ := hs
  have pert (z) : ∃ b : K, N z = M z + b • x := by
    let y : f.ker := ⟨z - f z • x,by simp [fx]⟩
    have e : y.val + f z • x = z := sub_add_cancel _ _
    refine ⟨s y - r y, ?_⟩
    have g (T : End K E) : T z = T y.val + f z • T x := by
      simpa only [map_add,map_smul] using congrArg T e.symm
    rw [g N,g M,ma,na,mp,np,sub_smul]
    abel
  have z := same_second pert (na.trans ma.symm) 5
    (by rw [hm]; rfl) (by rw [hn]; rfl)
  rw [na,ma,np,mp] at z
  have e := congrArg f z
  simpa [fx] using e.symm

variable [Fintype K]

set_option maxHeartbeats 800000 in
/-- From the original endomorphisms to a common lift. -/
theorem reduction (hK : Fintype.card K = 2) (hn : finrank K E = 5)
    (A : End K E) (V : Submodule K (End K E)) (hv : finrank K V = 8)
    (hr : ∀ B : V, finrank K (A + (B : End K E)).range = 3)
    (hnil : ∀ B : V, (A + (B : End K E)) ^ 5 = 0)
    :
    ∃ (x : E) (f : Module.Dual K E), f x = 1 ∧ finrank K f.ker = 4 ∧
    ∃ (P : End K f.ker) (U : Submodule K f.ker) (D : Submodule K (End K f.ker))
      (R : Submodule K (Module.Dual K f.ker)),
      finrank K U ≤ 3 ∧ 4 ≤ finrank K D ∧
      finrank K U + finrank K D + finrank K R = 8 ∧
      R ≤ U.dualAnnihilator ∧ Shared (Admissible x f) P U D R := by
  classical
  obtain ⟨x,B,hx,hB,hu⟩ := incidence hK hn A V hv hr
  let A₀ := A + (B : End K E)
  let g := (LinearMap.applyₗ x).domRestrict V
  have off : x ∉ g.range := by
    rintro ⟨v,e⟩
    apply hx
    apply kills_fixed (hnil (B+v))
    change (v : End K E) x = x at e
    change (A + ((B : End K E) + (v : End K E))) x = x
    rw [← add_assoc,LinearMap.add_apply,hB,e,zero_add]
  obtain ⟨l,hl,hlg⟩ := Submodule.exists_le_ker_of_notMem off
  let f : Module.Dual K E := (l x)⁻¹ • l
  have fx : f x = 1 := by simp [f,hl]
  have fg (v : V) : f (g v) = 0 := by
    have z : l (g v) = 0 := hlg (g.mem_range_self v)
    simp [f,z]
  have fs : Function.Surjective f :=
    fun a => ⟨a • x, by simp [fx]⟩
  have dimK : finrank K f.ker = 4 := by
    have z := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr fs, finrank_top, Module.finrank_self,hn] at z
    omega
  let proj : E →ₗ[K] f.ker :=
    (LinearMap.id - f.smulRight x).codRestrict f.ker (by
      intro y; simp [fx])
  have split (y : E) : (proj y).val + f y • x = y := sub_add_cancel _ _
  let c : V →ₗ[K] f.ker := g.codRestrict f.ker fg
  have hc : finrank K c.range ≤ 3 := by
    have hh : c.ker = g.ker := by
      ext v
      rw [LinearMap.mem_ker,LinearMap.mem_ker]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    have z := c.finrank_range_add_finrank_ker
    rw [hh] at z
    have z' := g.finrank_range_add_finrank_ker
    have equal : finrank K c.range = finrank K g.range :=
      Nat.add_right_cancel (z.trans z'.symm)
    rw [equal]
    exact hu
  let P : End K E →ₗ[K] End K f.ker :=
    { toFun := fun M => proj.comp (M.domRestrict f.ker)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  let r : End K E →ₗ[K] Module.Dual K f.ker :=
    { toFun := fun M => f.comp (M.domRestrict f.ker)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have formula (M : End K E) (z : f.ker) :
      M z.val = (P M z).val + (r M) z • x := (split _).symm
  have joint (v : V) (h : c v = 0) (e : P v = 0) (s : r v = 0) : v = 0 := by
    have hvx : (v : End K E) x = 0 := congrArg Subtype.val h
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    change (v : End K E) y = 0
    calc
      _ = (v : End K E) ((proj y).val + f y • x) := by rw [split]
      _ = 0 := by rw [map_add,map_smul,hvx,formula _ (proj y),e,s]; simp
  have admiss (v : V) : Admissible x f (c v) (P A₀ + P v) (r A₀ + r v) := by
    have h : A₀ + (v : End K E) = A + ((B+v : V) : End K E) := add_assoc _ _ _
    refine ⟨A₀ + (v : End K E),h.symm ▸ hr (B+v),h.symm ▸ hnil (B+v),?_,?_⟩
    · rw [LinearMap.add_apply,show A₀ x = 0 from hB,zero_add]; rfl
    intro z
    rw [← map_add, ← map_add]
    exact formula _ z
  exact ⟨x,f,fx,dimK,P A₀,common_lift dimK (Admissible x f) (pair_rule x f fx)
    (P A₀) (r A₀) c (P.domRestrict V) (r.domRestrict V) joint hv hc admiss⟩

end Coordinates
end Five

#print axioms Five.incidence
#print axioms Five.common_lift
#print axioms Five.pair_rule
#print axioms Five.reduction
