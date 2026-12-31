import Coordinates.Core

/-! The five-dimensional computation acts on all 32 coordinate words.
The four zero images are counted via an equivalence with the actual kernel. -/
noncomputable section
open Module LinearMap Finset
namespace Five.Test
set_option maxHeartbeats 2200000
variable {K H E : Type} [Field K] [AddCommGroup H] [Module K H]
  [AddCommGroup E] [Module K E]

def read4 (e : H ≃ₗ[K] (Fin 4 → K)) (v : BV) : H :=
  e.symm (fun i => scalar K (v i))

@[simp] theorem at_read4 (e : H ≃ₗ[K] (Fin 4 → K)) (v : BV) (i : Fin 4) :
    e (read4 e v) i = scalar K (v i) := by simp [read4]

variable {f : Module.Dual K E} (e : f.ker ≃ₗ[K] (Fin 4 → K)) {x : E}
def read5 (x : E) (v : BV) : E := (read4 e v).val + scalar K (v 4) • x

theorem f_read5 (fx : f x = 1) (v : BV) : f (read5 e x v) = scalar K (v 4) := by
  simp [read5,fx, show f (read4 e v).val = 0 from (read4 e v).property]

theorem read5_eq (fx : f x = 1) {u v : BV} :
    read5 e x u = read5 e x v ↔ ∀ i < 5, u i = v i := by
  constructor
  · intro h
    have t := congrArg f h
    rw [f_read5 e fx,f_read5 e fx] at t
    unfold read5 at h
    rw [t] at h
    have a : read4 e u = read4 e v := Subtype.ext (add_right_cancel h)
    intro i hi
    by_cases hi' : i = 4
    · subst i
      simpa using congrArg bit t
    have r := congrArg (fun z => bit (e z ⟨i,by omega⟩)) a
    simpa using r
  · intro h
    have t : read4 e u = read4 e v := by
      apply e.injective
      funext i
      rw [at_read4,at_read4,h i (by omega)]
    rw [read5,read5,t,h 4 (by decide)]

theorem read5_zero (fx : f x = 1) (v : BV) :
    zero5 v = true ↔ read5 e x v = 0 := by
  have eq : read5 e x (fun _ => false) = 0 := by
    have a : read4 e (fun _ => false) = 0 := by
      apply e.injective
      funext i
      simp [scalar]
    rw [read5,a]
    simp [scalar]
  rw [← eq,read5_eq e fx]
  simp [zero5]
  constructor
  · rintro ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,g⟩ i hi
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> assumption
  · intro h
    exact ⟨⟨⟨⟨h 0 (by decide), h 1 (by decide)⟩,h 2 (by decide)⟩,h 3 (by decide)⟩,h 4 (by decide)⟩

def blockWord (a : f.ker) (P : End K f.ker) (r : Module.Dual K f.ker) :=
  entry (encodeVec e a) (encodeMat e P) (encodeRow e r)

variable {a : f.ker} {P : End K f.ker} {r : Module.Dual K f.ker} {M : End K E}

theorem top_entry (i j : Fin 4) :
    blockWord e a P r i j = bit (e (P (unitVec e j)) i) := by
  simp only [blockWord,entry,if_neg (ne_of_lt i.isLt),if_neg (ne_of_lt j.isLt),encodeMat_bit]

theorem last_entry (j : Fin 4) :
    blockWord e a P r 4 j = bit (r (unitVec e j)) := by
  simp only [blockWord,entry,if_neg (ne_of_lt j.isLt),if_true,encodeRow_bit]

theorem side_entry (i : Fin 4) : blockWord e a P r i 4 = bit (e a i) := by
  simp only [blockWord,entry,if_neg (ne_of_lt i.isLt),if_true,encodeVec_bit]

variable [Fintype K] (hK : Fintype.card K = 2)
include hK

theorem dot_action (v : BV) (row : BV) (l : Module.Dual K f.ker) (c : K)
    (hr : ∀ j : Fin 4, row j = bit (l (unitVec e j))) (hc : row 4 = bit c) :
    scalar K (dot row v) = l (read4 e v) + scalar K (v 4) * c := by
  have t (i : ℕ) (z : K) : bit (scalar K (v i) * z) = (bit z && v i) := by
    rw [mul_comm, bit_mul hK, bit_scalar]
  apply bit_injective hK
  rw [bit_scalar,expand_four e (read4 e v)]
  simp only [at_read4,map_add,map_smul,smul_eq_mul,bit_add hK,t]
  change ((row (0:Fin 4) && v 0) ^^ (row (1:Fin 4) && v 1) ^^
    (row (2:Fin 4) && v 2) ^^ (row (3:Fin 4) && v 3) ^^ (row 4 && v 4)) = _
  rw [hr,hr,hr,hr,hc]
  rfl

theorem action (hx : M x = a.val)
    (hm : ∀ z : f.ker, M z.val = (P z).val + r z • x) (v : BV) :
    read5 e x (act (blockWord e a P r) v) = M (read5 e x v) := by
  let m := blockWord e a P r
  have top : read4 e (act m v) = P (read4 e v) + scalar K (v 4) • a := by
    apply e.injective
    funext i
    rw [at_read4,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    let l : Module.Dual K f.ker := (LinearMap.proj i).comp (e.toLinearMap.comp P)
    exact dot_action e hK v (m i) l (e a i)
      (fun j => top_entry e i j) (side_entry e i)
  have bot : scalar K (act m v 4) = r (read4 e v) := by
    have h := dot_action e hK v (m 4) r 0 (fun j => last_entry e j) bit_zero.symm
    rw [mul_zero,add_zero] at h
    exact h
  change (read4 e (act m v)).val + scalar K (act m v 4) • x = _
  rw [top,bot,read5,map_add,map_smul,hx,hm]
  exact add_right_comm _ _ _

theorem column (hx : M x = a.val)
    (hm : ∀ z : f.ker, M z.val = (P z).val + r z • x) (j : ℕ) (hj : j < 5) :
    ∃ z : E, read5 e x (fun i => blockWord e a P r i j) = M z := by
  by_cases hj4 : j = 4
  · subst j
    refine ⟨x, ?_⟩
    have top : read4 e (fun i => blockWord e a P r i 4) = a := by
      apply e.injective
      funext i
      rw [at_read4, side_entry, scalar_bit hK]
    rw [read5,top,hx]
    simp [blockWord,entry,scalar]
  let k : Fin 4 := ⟨j,by omega⟩
  refine ⟨(unitVec e k).val, ?_⟩
  have top : read4 e (fun i => blockWord e a P r i k) = P (unitVec e k) := by
    apply e.injective
    funext i
    rw [at_read4, top_entry, scalar_bit hK]
  change read5 e x (fun i => blockWord e a P r i k) = _
  rw [read5,top,last_entry,scalar_bit hK,hm]

theorem nil_columns (hx : M x = a.val)
    (hm : ∀ z : f.ker, M z.val = (P z).val + r z • x) (fx : f x = 1)
    (hn : M ^ 5 = 0) (j : ℕ) (hj : j < 5) : zero5 (nil (blockWord e a P r) j) = true := by
  obtain ⟨z,hz⟩ := column e hK hx hm j hj
  rw [read5_zero e fx]
  unfold nil
  simp only [action e hK hx hm,hz]
  change (M^5) z = 0
  rw [hn, LinearMap.zero_apply]

omit hK [Fintype K] in
theorem count_words (m : BM) (n : ℕ) :
    nulls m n = Fintype.card {i : Fin n // zero5 (act m i.val.testBit) = true} := by
  have h : nulls m n = ∑ i ∈ Finset.range n,
      if zero5 (act m i.testBit) = true then (1:ℕ) else 0 := by
    induction n with
    | zero => simp [nulls]
    | succ n ih =>
      rw [nulls, sum_range_succ,ih]
      cases zero5 (act m n.testBit) <;> simp
  rw [h,Finset.sum_range,Finset.sum_boole,Fintype.card_subtype,Nat.cast_id]

variable [FiniteDimensional K E]

theorem admissible_good (fx : f x = 1) (hadm : Five.Admissible x f a P r) :
    Good (encodeVec e a) (encodeMat e P) (encodeRow e r) := by
  classical
  obtain ⟨M,hr,hn,hx,hm⟩ := hadm
  refine ⟨?_,nil_columns e hK hx hm fx hn⟩
  have dim : finrank K E = 5 := by
    have ker := e.finrank_eq
    rw [Module.finrank_pi,Fintype.card_fin] at ker
    have fs : Function.Surjective f := fun a => ⟨a • x, by simp [fx]⟩
    have t := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr fs, finrank_top, Module.finrank_self,ker] at t
    exact t.symm
  have dimker : finrank K M.ker = 2 := by
    have k := M.finrank_range_add_finrank_ker
    rw [hr,dim] at k
    omega
  let _ : Fintype E := Fintype.ofEquiv _ (Module.finBasis K E).equivFun.symm.toEquiv
  let d : Fin 32 → E := fun v => read5 e x v.val.testBit
  have db : Function.Bijective d := by
    rw [Fintype.bijective_iff_injective_and_card]
    constructor
    · intro i j he
      exact Fin.ext (bits_ext (n:=5) i.isLt j.isLt ((read5_eq e fx).mp he))
    · rw [Fintype.card_fin,Five.card_binary hK,dim]
      decide
  let m := blockWord e a P r
  have cond (i : Fin 32) :
      zero5 (act m i.val.testBit) = true ↔ d i ∈ M.ker := by
    rw [read5_zero e fx,LinearMap.mem_ker,action e hK hx hm]
  let l : {i : Fin 32 // zero5 (act m i.val.testBit) = true} ≃ M.ker :=
    Equiv.subtypeEquiv (Equiv.ofBijective d db) cond
  change nulls m 32 = 4
  rw [count_words,Fintype.card_congr l,Five.card_binary hK,dimker]
  decide

end Five.Test
