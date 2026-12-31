import BinaryTest

/-! Exact bit-sliced rank and nilpotence checks. A bit position is one
of the 65536 possible corners. No external arithmetic oracle is used. -/
namespace Five.Test
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def full : Nat := 2^65536-1
def flag (b : Bool) := if b then full else 0

def stripe (k : Nat) : Nat → Nat
  | 0 => if k = 0 then 2 else 0
  | n+1 =>
    if k = n+1 then ((1 <<< 2^(n+1))-1) <<< (2^(n+1))
    else let s := stripe k n
         s ||| (s <<< 2^(n+1))

theorem stripe_spec (k n i : Nat) (hi : i < 2^(n+1)) :
    (stripe k n).testBit i = i.testBit k := by
  induction n generalizing i with
  | zero =>
    rw [stripe]
    by_cases hk : k = 0
    · simp only [hk, if_true]
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl <;> decide
    · rw [if_neg hk, Nat.zero_testBit]
      have hl : i < 2^k := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))
      simpa [Nat.div_eq_of_lt hl] using (Nat.testBit_eq_decide_div_mod_eq (x:=i) (i:=k)).symm
  | succ n ih =>
    rw [stripe, Nat.pow_succ _ (n+1)] at *
    by_cases hk : k = n+1
    · rw [if_pos hk, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Nat.one_mul,
        Nat.testBit_two_pow_sub_one, hk, Nat.testBit_eq_decide_div_mod_eq]
      have hpos := Nat.two_pow_pos (n+1)
      by_cases hx : i < 2^(n+1)
      · simp [Nat.div_eq_of_lt hx, Nat.not_le.mpr hx]
      · have hd : i / 2^(n+1) = 1 := by
          apply Nat.div_eq_of_lt_le <;> omega
        simp [hd]; omega
    rw [if_neg hk, Nat.testBit_or, Nat.testBit_shiftLeft]
    by_cases hx : i < 2^(n+1)
    · simp [Nat.not_le.mpr hx, ih i hx]
    · have h' : i-2^(n+1) < 2^(n+1) := by omega
      have ht : i = (i-2^(n+1)) ||| 2^(n+1) := by
        rw [Nat.or_two_pow_eq_add_of_lt h']
        omega
      have hx' : (i-2^(n+1)).testBit k = i.testBit k := by
        conv => rhs; rw [ht, Nat.testBit_or,Nat.testBit_two_pow]
        simp [Ne.symm hk]
      have no : (stripe k n).testBit i = false := by
        have aux (j u : Nat) (h : 2^(u+1) ≤ j) : (stripe k u).testBit j = false := by
          induction u generalizing j with
          | zero =>
            rw [stripe]
            split
            · rw [show (2:Nat) = 2^1 by rfl,Nat.testBit_two_pow]; simp; omega
            · simp
          | succ u ih' =>
            rw [stripe, Nat.pow_succ _ (u+1)] at *
            split
            · rw [Nat.testBit_shiftLeft,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one]
              simp; omega
            · rw [Nat.testBit_or,Nat.testBit_shiftLeft,ih' j (by omega),ih' _ (by omega)];simp
        exact aux i n (by omega)
      rw [no,ih _ h',hx']
      simp [Nat.le_of_not_lt hx]

abbrev V := Nat → Nat
abbrev M := Nat → V
def matrix (a r : Nat) : M := fun i j =>
  if j = 4 then (if i = 4 then 0 else flag (a.testBit i))
  else if i = 4 then flag (r.testBit j) else stripe (4*j+i) 15
def times (m : M) (v : V) : V := fun i =>
  (m i 0 &&& v 0) ^^^ (m i 1 &&& v 1) ^^^ (m i 2 &&& v 2) ^^^
  (m i 3 &&& v 3) ^^^ (m i 4 &&& v 4)
def zeros (v : V) := full ^^^ (v 0 ||| v 1 ||| v 2 ||| v 3 ||| v 4)
def bits (v p : Nat) := flag (v.testBit p)
def vanish (m : M) (j : Nat) : Nat :=
  let f := times m
  zeros (f (f (f (f (fun i => m i j)))))
def carry (x y : Nat) : Nat := x &&& y
structure Three where
  lo : Nat
  mid : Nat
  hi : Nat
def count (m : M) : Nat → Three
  | 0 => ⟨0,0,0⟩
  | n+1 =>
    let c := count m n
    let z := zeros (times m (bits n))
    let a := carry c.lo z
    ⟨c.lo ^^^ z, c.mid ^^^ a, c.hi ^^^ carry c.mid a⟩

def test (a r : Nat) : Nat :=
  let m := matrix a r
  (count m 32).hi &&& vanish m 0 &&& vanish m 1 &&& vanish m 2 &&& vanish m 3 &&& vanish m 4

section
variable {p : Nat} (hp : p < 65536)
include hp

theorem flag_spec (b : Bool) : (flag b).testBit p = b := by
  cases b
  · exact Nat.zero_testBit _
  · exact (Nat.testBit_two_pow_sub_one 65536 p).trans (decide_eq_true hp)

theorem matrix_spec (a r i j : Nat) :
    (matrix a r i j).testBit p = entry a p r i j := by
  unfold matrix entry
  split <;> split <;> try simp only [flag_spec hp,Nat.zero_testBit]
  exact stripe_spec _ 15 _ hp

theorem act_spec (a r : Nat) (v : V) (w : BV) (h : ∀ i, (v i).testBit p = w i)
    (i : Nat) : (times (matrix a r) v i).testBit p = act (entry a p r) w i := by
  simp only [times,act,dot,Nat.testBit_xor,Nat.testBit_and,h,matrix_spec hp]

theorem zeros_spec (v : V) (w : BV) (h : ∀ i, (v i).testBit p = w i) :
    (zeros v).testBit p = zero5 w := by
  have f : full.testBit p = true := flag_spec hp true
  simp only [zeros,f,Nat.testBit_xor,Nat.testBit_or,h,zero5,Bool.true_xor]

theorem vanish_spec (a r j : Nat) :
    (vanish (matrix a r) j).testBit p = zero5 (nil (entry a p r) j) := by
  apply zeros_spec hp
  iterate 4 apply act_spec hp
  exact fun i => matrix_spec hp a r i j

def value (x y z : Bool) := x.toNat + 2*y.toNat + 4*z.toNat

theorem count_spec (a r n : Nat) :
    let c := count (matrix a r) n
    value (c.lo.testBit p) (c.mid.testBit p) (c.hi.testBit p) = (nulls (entry a p r) n) % 8 := by
  induction n with
  | zero => simp [count,value,nulls]
  | succ n ih =>
    have h := zeros_spec hp _ _ (act_spec hp a r (bits n) n.testBit (fun i => flag_spec hp _))
    have inc (x y z u : Bool) : value (x ^^ u) (y ^^ (x && u)) (z ^^ (y && (x && u))) =
        (value x y z + u.toNat) % 8 := by
      cases x <;> cases y <;> cases z <;> cases u <;> decide
    simp only [count,carry,Nat.testBit_xor,Nat.testBit_and,h,inc,ih,nulls]
    omega

theorem test_spec {a r : Nat} (h : Good a p r) : (test a r).testBit p = true := by
  have g := count_spec hp a r 32
  rw [h.1] at g
  have H : ((count (matrix a r) 32).hi.testBit p) = true := by
    dsimp only [value] at g
    revert g
    generalize (count (matrix a r) 32).hi.testBit p = z
    generalize (count (matrix a r) 32).mid.testBit p = y
    generalize (count (matrix a r) 32).lo.testBit p = x
    cases x <;> cases y <;> cases z <;> decide
  simp only [test,Nat.testBit_and,H,vanish_spec hp,h.2 0 (by decide),h.2 1 (by decide),
    h.2 2 (by decide),h.2 3 (by decide),h.2 4 (by decide)]
  rfl
end

end Five.Test
