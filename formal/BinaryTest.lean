/-! The column at index 4 is (a,0). The last row is (r,0).
The other entries occupy the sixteen bits of p, in column order. -/
namespace Five.Test

abbrev BV := Nat → Bool
abbrev BM := Nat → BV

def entry (a p r : Nat) : BM := fun i j =>
  if j = 4 then (if i = 4 then false else a.testBit i)
  else if i = 4 then r.testBit j else p.testBit (4*j+i)

def dot (x y : BV) : Bool :=
  (x 0 && y 0) ^^ (x 1 && y 1) ^^ (x 2 && y 2) ^^ (x 3 && y 3) ^^ (x 4 && y 4)

def act (m : BM) (x : BV) : BV := fun i => dot (m i) x

def zero5 (v : BV) : Bool := !(v 0 || v 1 || v 2 || v 3 || v 4)

def nulls (m : BM) : Nat → Nat
  | 0 => 0
  | n+1 => nulls m n + (zero5 (act m n.testBit)).toNat

def nil (m : BM) (j : Nat) : BV := let f := act m
  f (f (f (f (fun i => m i j))))

def Good (a p r : Nat) : Prop :=
  let m := entry a p r
  nulls m 32 = 4 ∧ ∀ j < 5, zero5 (nil m j) = true

def col (p v : Nat) : Nat :=
  (if v.testBit 0 then p % 16 else 0) ^^^
  (if v.testBit 1 then (p >>> 4) % 16 else 0) ^^^
  (if v.testBit 2 then (p >>> 8) % 16 else 0) ^^^
  (if v.testBit 3 then (p >>> 12) % 16 else 0)

def mul (p q : Nat) : Nat :=
  col p q ||| (col p (q >>> 4) <<< 4) ||| (col p (q >>> 8) <<< 8) |||
    (col p (q >>> 12) <<< 12)

end Five.Test
