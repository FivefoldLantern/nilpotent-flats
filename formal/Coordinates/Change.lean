import Coordinates.Core

/-! A change of frame realizes each two-sided inverse pair of binary words. -/
noncomputable section
open Module LinearMap
namespace Five.Test
set_option maxHeartbeats 2200000

theorem col_bit (p v i : ℕ) :
    (col p v).testBit i = (decide (i < 4) &&
      ((p.testBit i && v.testBit 0) ^^ (p.testBit (4+i) && v.testBit 1) ^^
       (p.testBit (8+i) && v.testBit 2) ^^ (p.testBit (12+i) && v.testBit 3))) := by
  have e (w : ℕ) (b : Bool) :
      (if b then w%16 else 0).testBit i =
        (decide (i < 4) && (w.testBit i && b)) := by
    cases b
    · simp
    · simp only [if_true, Bool.and_true]
      exact Nat.testBit_mod_two_pow w 4 i
  simp only [col, Nat.testBit_xor, e, Nat.testBit_shiftRight]
  cases decide (i<4) <;> simp

theorem mul_bit (p q : ℕ) (i j : Fin 4) :
    (mul p q).testBit (4*j.val+i.val) =
      ((p.testBit i.val && q.testBit (4*j.val+0)) ^^
       (p.testBit (4+i.val) && q.testBit (4*j.val+1)) ^^
       (p.testBit (8+i.val) && q.testBit (4*j.val+2)) ^^
       (p.testBit (12+i.val) && q.testBit (4*j.val+3))) := by
  have hc : (∀ i j : Fin 4, (mul p q).testBit (4*j.val+i.val) =
      (col p (q >>> (4*j.val))).testBit i.val) := by
    simp only [Fin.forall_fin_succ]
    repeat' apply And.intro
    all_goals norm_num [mul, Nat.testBit_or,Nat.testBit_shiftLeft,col_bit,Nat.testBit_shiftRight]
  rw [hc i j, col_bit]
  simp only [i.isLt,decide_true,Bool.true_and,Nat.testBit_shiftRight]

theorem mul_lt (p q : ℕ) : mul p q < 65536 := by
  change mul p q < 2^16
  by_contra! h
  obtain ⟨i,hi,e⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow h
  simp [mul,Nat.testBit_or,Nat.testBit_shiftLeft,col_bit,show ¬ i < 4 by omega,
    show ¬ i-4 < 4 by omega, show ¬ i-8 < 4 by omega,show ¬ i-12 < 4 by omega] at e

theorem words_ext {x y : ℕ} (hx : x < 65536) (hy : y < 65536)
    (h : ∀ i j : Fin 4, x.testBit (4*j.val+i.val) = y.testBit (4*j.val+i.val)) : x = y := by
  apply bits_ext (n:=16) hx hy
  intro k hk
  simpa only [ix, Nat.div_add_mod] using h (ix k) ⟨k/4,by omega⟩

variable {K H : Type} [Field K] [AddCommGroup H] [Module K H]
variable (e : H ≃ₗ[K] (Fin 4 → K))

def decodeCol (g j : ℕ) : H := e.symm (fun i => scalar K (g.testBit (4*j+i.val)))

def decodeMat (g : ℕ) : End K H where
  toFun x := e x 0 • decodeCol e g 0 + e x 1 • decodeCol e g 1 +
    e x 2 • decodeCol e g 2 + e x 3 • decodeCol e g 3
  map_add' x y := by simp [add_smul]; abel
  map_smul' c x := by simp [smul_add,mul_smul]

theorem decode_unit (g : ℕ) (j : Fin 4) :
    decodeMat e g (unitVec e j) = decodeCol e g j := by
  revert j
  simp [Fin.forall_fin_succ,decodeMat]

theorem encode_decodeMat {g : ℕ} (hg : g < 65536) : encodeMat e (decodeMat e g) = g := by
  apply words_ext (encodeMat_lt e _) hg
  intro i j
  rw [encodeMat_bit, decode_unit]
  simp [decodeCol]

theorem encode_id : encodeMat e LinearMap.id = 33825 := by
  apply words_ext (encodeMat_lt e _) (by decide)
  intro i j
  rw [encodeMat_bit, LinearMap.id_apply, unit_entry]
  have hid : ∀ i j : Fin 4, Nat.testBit 33825 (4*j.val+i.val) = decide (i.val = j.val) :=
    by decide +kernel
  rw [hid]
  split <;> simp_all only [bit_zero,bit_one,decide_true,decide_false]

variable [Fintype K] (hK : Fintype.card K = 2)
include hK

theorem encode_comp (P Q : End K H) :
    encodeMat e (P.comp Q) = mul (encodeMat e P) (encodeMat e Q) := by
  apply words_ext (encodeMat_lt e _) (mul_lt _ _)
  intro i j
  rw [mul_bit,encodeMat_bit,LinearMap.comp_apply,expand_four e (Q (unitVec e j))]
  have go (k : Fin 4) :
      bit (e (Q (unitVec e j)) k * e (P (unitVec e k)) i) =
      ((encodeMat e P).testBit (4*k.val+i.val) && (encodeMat e Q).testBit (4*j.val+k.val)) := by
    rw [encodeMat_bit, encodeMat_bit, mul_comm, bit_mul hK]
  simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,bit_add hK]
  rw [go 0, go 1, go 2, go 3]
  norm_num

theorem conjugate {g h : ℕ} (hg : g < 65536) (hh : h < 65536)
    (hgh : mul g h = 33825) (hhg : mul h g = 33825) :
    ∃ e' : H ≃ₗ[K] (Fin 4 → K), ∀ P,
      encodeMat e' P = mul (mul g (encodeMat e P)) h := by
  let G := decodeMat e g
  let T := decodeMat e h
  have eg : encodeMat e G = g := encode_decodeMat e hg
  have et : encodeMat e T = h := encode_decodeMat e hh
  have gt : G.comp T = LinearMap.id := by
    apply encodeMat_injective e hK
    rw [encode_comp e hK, eg, et, hgh, encode_id]
  have tg : T.comp G = LinearMap.id := by
    apply encodeMat_injective e hK
    rw [encode_comp e hK, et, eg, hhg, encode_id]
  let L : H ≃ₗ[K] H := { G with
    invFun := T
    left_inv := fun z => congrArg (fun F : End K H => F z) tg
    right_inv := fun z => congrArg (fun F : End K H => F z) gt }
  refine ⟨L.trans e, fun P => ?_⟩
  have eq : encodeMat (L.trans e) P = encodeMat e ((G.comp P).comp T) := by
    apply words_ext (encodeMat_lt _ _) (encodeMat_lt _ _)
    intro i j
    rw [encodeMat_bit,encodeMat_bit]
    rfl
  rw [eq, encode_comp e hK, encode_comp e hK, eg, et]

end Five.Test
