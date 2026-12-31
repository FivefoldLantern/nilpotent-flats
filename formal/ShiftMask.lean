import Planes

namespace Five.Test
set_option maxRecDepth 8000
set_option maxHeartbeats 2000000

def swap (k m : Nat) : Nat :=
  let hi := stripe k 15
  ((m &&& hi) >>> 2^k) ||| ((m <<< 2^k) &&& hi)

def perm (v m : Nat) : Nat → Nat
  | 0 => m
  | n+1 =>
    let p := perm v m n
    if v.testBit n then swap n p else p

def flip (v m : Nat) := perm v m 16

theorem bound {i j : Nat} (h : i < 65536) (g : j < 65536) : i ^^^ j < 65536 :=
  Nat.xor_lt_two_pow (n:=16) h g

theorem toggle {i k : Nat} (h : i.testBit k = false) : i ^^^ 2^k = i + 2^k := by
  have b := Nat.xor_mod_two_eq_one (a:=i) (b:=2^k)
  have c := Nat.xor_div_two (a:=i) (b:=2^k)
  induction k generalizing i with
  | zero =>
    have e : i / 2 ^^^ 1 / 2 = i / 2 := Nat.xor_zero _
    rw [Nat.testBit_zero] at h
    simp only [Nat.pow_zero,e] at *
    simp at h
    have d : (i ^^^ 1)%2=1 := b.mpr (by simp [h])
    omega
  | succ k ih =>
    rw [Nat.testBit_add_one] at h
    have d := ih h Nat.xor_mod_two_eq_one Nat.xor_div_two
    rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2),d] at c
    rw [Nat.pow_succ] at b ⊢
    omega

theorem swap_spec {i k : Nat} (h : i < 65536) (g : k < 16) (m : Nat) :
    (swap k m).testBit i = m.testBit (i ^^^ 2^k) := by
  have hw : 2^k < 65536 := Nat.pow_lt_pow_right (a:=2) (by decide) g
  have ht := bound h hw
  have e : (stripe k 15).testBit i = i.testBit k := stripe_spec k 15 _ h
  have ex : (stripe k 15).testBit (i ^^^ 2^k) = !(i.testBit k) := by
    rw [stripe_spec k 15 _ ht,Nat.testBit_xor,Nat.testBit_two_pow]
    simp
  rw [swap, Nat.testBit_or, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and,
      e,Nat.testBit_shiftLeft,Nat.add_comm (2^k) i]
  cases hk : i.testBit k with
  | false =>
    have d := toggle hk
    rw [d] at ex ⊢
    simp [ex,hk]
  | true =>
    have eq := toggle (i:=i ^^^ 2^k) (k:=k) (by simp [hk])
    rw [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero] at eq
    have d : i ^^^ 2^k = i - 2^k := by omega
    have hg : 2^k ≤ i := by
      apply Nat.le_of_not_lt
      intro he
      rw [Nat.testBit_lt_two_pow he] at hk
      contradiction
    have ng : (stripe k 15).testBit (i+2^k) = false := by
      by_cases hh : i + 2^k < 65536
      · rw [stripe_spec k 15 _ hh, Nat.testBit_eq_decide_div_mod_eq]
        rw [Nat.testBit_eq_decide_div_mod_eq] at hk
        rw [Nat.add_div_right _ (Nat.two_pow_pos _)]
        simp at hk ⊢; omega
      · have no (n j : Nat) (hx : 2^(n+1) ≤ j) : (stripe k n).testBit j = false := by
          induction n generalizing j with
          | zero =>
            rw [stripe];split
            · rw [show (2:Nat) = 2^1 by rfl,Nat.testBit_two_pow]; simp; omega
            · simp
          | succ n ih =>
            rw [stripe, Nat.pow_succ _ (n+1)] at *
            split
            · rw [Nat.testBit_shiftLeft,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
              simp;omega
            · rw [Nat.testBit_or,Nat.testBit_shiftLeft,ih j (by omega),ih _ (by omega)];simp
        exact no 15 _ (Nat.le_of_not_lt hh)
    simp [ng,hg,d]

theorem perm_spec {i : Nat} (h : i < 65536) (v m n : Nat) (hn : n ≤ 16) :
    (perm v m n).testBit i = m.testBit (i ^^^ (v % 2^n)) := by
  induction n generalizing i with
  | zero => simp [perm,Nat.mod_one]
  | succ n ih =>
    have q : 2^n < 65536 := Nat.pow_lt_pow_right (a:=2) (by decide) (show n < 16 by omega)
    rw [perm]
    split
    next he =>
      have e : v % 2^(n+1) = 2^n ^^^ (v % 2^n) := by
        apply Nat.eq_of_testBit_eq; intro j
        simp only [Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_two_pow]
        rcases Nat.lt_trichotomy j n with hl|rfl|hg
        · simp [hl,show j<n+1 by omega,Nat.ne_of_gt hl]
        · simp [he]
        · simp [show ¬j<n+1 by omega,show ¬j<n by omega,Nat.ne_of_lt hg]
      rw [swap_spec h (by omega),ih (bound h q) (by omega),e,Nat.xor_assoc]
    next he =>
      have e : v % 2^(n+1) = v % 2^n := by
        apply Nat.eq_of_testBit_eq; intro j
        simp only [Nat.testBit_mod_two_pow]
        by_cases t : j = n
        · subst j; simp [he]
        · simp only [show (j < n+1) ↔ (j < n) by omega]
      rw [ih h (by omega),e]

theorem flip_spec {v i : Nat} (hv : v < 65536) (hi : i < 65536) (m : Nat) :
    (flip v m).testBit i = m.testBit (i ^^^ v) := by
  rw [flip,perm_spec hi _ _ _ (by decide),Nat.mod_eq_of_lt (show v < 2^16 from hv)]

end Five.Test
