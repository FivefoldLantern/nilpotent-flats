import BinaryTest
import Reduction

/-! Column-major binary coordinates for a four-dimensional space. -/
noncomputable section
open Module LinearMap
namespace Five.Test
set_option maxHeartbeats 2200000

def pack (f : BV) : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * pack (fun i => f (i+1)) n + (f 0).toNat

theorem pack_test (f : BV) (n i : ℕ) :
    (pack f n).testBit i = if i < n then f i else false := by
  induction n generalizing f i with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack]
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      cases h : f 0 <;> simp
    | succ i =>
      rw [Nat.testBit_succ]
      have h (x : ℕ) (b : Bool) : (2*x+b.toNat)/2 = x := by cases b <;> simp; omega
      rw [h, ih]
      simp

theorem bits_ext {n x y : ℕ} (hx : x < 2^n) (hy : y < 2^n)
    (h : ∀ i < n, x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact h i hi
  have g : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx g),Nat.testBit_lt_two_pow (lt_of_lt_of_le hy g)]

theorem pack_lt (f : BV) (n : ℕ) : pack f n < 2^n := by
  by_contra! h
  obtain ⟨i, hi, he⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
  simp [pack_test, Nat.not_lt.mpr hi] at he

theorem pack_xor {f g h : BV} {n : ℕ} (he : ∀ i, h i = (f i ^^ g i)) :
    pack h n = pack f n ^^^ pack g n := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [pack_test, Nat.testBit_xor, he]
  split <;> rfl

variable {K H : Type} [Field K] [AddCommGroup H] [Module K H]
open scoped Classical in
def bit (x : K) : Bool := decide (x ≠ 0)

def scalar (K : Type) [Field K] (b : Bool) : K := if b then 1 else 0
@[simp] theorem bit_zero : bit (0:K) = false := by simp [bit]
@[simp] theorem bit_one : bit (1:K) = true := by simp [bit]
@[simp] theorem bit_scalar (b : Bool) : bit (scalar K b) = b := by cases b <;> simp [scalar]

variable (e : H ≃ₗ[K] (Fin 4 → K))
def unitVec (j : ℕ) : H := e.symm (fun i => if i.val = j then 1 else 0)
@[simp] theorem unit_entry (j : ℕ) (i : Fin 4) :
    e (unitVec e j) i = if i.val = j then 1 else 0 := by simp [unitVec]

theorem expand_four (z : H) : z =
    e z 0 • unitVec e (0 : Fin 4) + e z 1 • unitVec e (1 : Fin 4) + e z 2 • unitVec e (2 : Fin 4) + e z 3 • unitVec e (3 : Fin 4) := by
  apply e.injective
  simp [funext_iff,Fin.forall_fin_succ]

def ix (i : ℕ) : Fin 4 := ⟨i%4,by omega⟩
def encodeVec (z : H) := pack (fun i => bit (e z (ix i))) 4
def encodeRow (r : Module.Dual K H) := pack (fun j => bit (r (unitVec e j))) 4
def encodeMat (P : End K H) := pack (fun k => bit (e (P (unitVec e (k/4))) (ix k))) 16

theorem encodeVec_lt (z : H) : encodeVec e z < 16 := pack_lt _ 4
theorem encodeRow_lt (r : Module.Dual K H) : encodeRow e r < 16 := pack_lt _ 4
theorem encodeMat_lt (P : End K H) : encodeMat e P < 65536 := pack_lt _ 16

theorem ix_fin (i : Fin 4) : ix i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
theorem encodeVec_bit (z : H) (i : Fin 4) :
    (encodeVec e z).testBit i.val = bit (e z i) := by
  rw [encodeVec,pack_test,if_pos i.isLt,ix_fin]

theorem encodeRow_bit (r : Module.Dual K H) (j : Fin 4) :
    (encodeRow e r).testBit j.val = bit (r (unitVec e j.val)) := by
  rw [encodeRow,pack_test,if_pos j.isLt]

theorem encodeMat_bit (P : End K H) (i j : Fin 4) :
    (encodeMat e P).testBit (4*j.val+i.val) = bit (e (P (unitVec e j.val)) i) := by
  have h : ix (4*j.val+i.val) = i := Fin.ext (by unfold ix; simp)
  rw [encodeMat, pack_test, if_pos (by omega), h, show (4*j.val+i.val)/4=j.val by omega]

@[simp] theorem encodeVec_zero : encodeVec e 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [encodeVec, pack_test]
@[simp] theorem encodeRow_zero : encodeRow e 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [encodeRow, pack_test]
@[simp] theorem encodeMat_zero : encodeMat e 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [encodeMat, pack_test]

variable [Fintype K] (hK : Fintype.card K = 2)
include hK
theorem binary (x : K) : x = 0 ∨ x = 1 := by
  classical
  have u : ({0,1} : Finset K) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [hK, zero_ne_one]
  have a : x ∈ ({0,1} : Finset K) := u.symm ▸ Finset.mem_univ x
  simpa using a

theorem scalar_bit (x : K) : scalar K (bit x) = x := by
  rcases binary hK x with rfl|rfl <;> simp [scalar]

theorem bit_injective : Function.Injective (bit (K:=K)) := by
  intro x y h
  rw [← scalar_bit hK x, h, scalar_bit hK]

theorem bit_add (x y : K) : bit (x+y) = (bit x ^^ bit y) := by
  have two : (1:K)+1 = 0 := by
    rcases binary hK (1+1) with h|h
    · exact h
    · have he : (1:K) + 1 = 1 + 0 := by rw [add_zero,h]
      exact (one_ne_zero (add_left_cancel he)).elim
  rcases binary hK x with rfl|rfl <;> rcases binary hK y with rfl|rfl <;> simp [two]

theorem bit_mul (x y : K) : bit (x*y) = (bit x && bit y) := by
  rcases binary hK x with rfl|rfl <;> simp

theorem encodeVec_add (x y : H) : encodeVec e (x+y) = encodeVec e x ^^^ encodeVec e y :=
  pack_xor (fun i => by simp [bit_add hK])
theorem encodeRow_add (r s : Module.Dual K H) :
    encodeRow e (r+s) = encodeRow e r ^^^ encodeRow e s :=
  pack_xor (fun i => by simp [bit_add hK])
theorem encodeMat_add (P Q : End K H) :
    encodeMat e (P+Q) = encodeMat e P ^^^ encodeMat e Q :=
  pack_xor (fun i => by simp [bit_add hK])

theorem encodeVec_injective : Function.Injective (encodeVec e) := by
  intro x y h
  apply e.injective
  funext i
  apply bit_injective hK
  rw [← encodeVec_bit, ← encodeVec_bit, h]

theorem encodeRow_injective : Function.Injective (encodeRow e) := by
  intro r s h
  have t (i : Fin 4) : r (unitVec e i) = s (unitVec e i) := by
    apply bit_injective hK
    rw [← encodeRow_bit, ← encodeRow_bit, h]
  apply LinearMap.ext
  intro x
  rw [expand_four e x]
  simp only [map_add,map_smul]
  rw [t 0,t 1,t 2,t 3]

theorem encodeMat_injective : Function.Injective (encodeMat e) := by
  intro P Q h
  have t (j : Fin 4) : P (unitVec e j) = Q (unitVec e j) := by
    apply e.injective
    funext i
    apply bit_injective hK
    rw [← encodeMat_bit, ← encodeMat_bit, h]
  apply LinearMap.ext
  intro x
  rw [expand_four e x]
  simp only [map_add,map_smul]
  rw [t 0,t 1,t 2,t 3]

end Five.Test
