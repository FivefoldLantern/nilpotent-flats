import BinaryTest

namespace Five.Test

/-- All data needed after choosing an anchor and a coordinate system. -/
structure Lift (A : Nat) (D : Nat → Prop) where
  U : List Nat
  R : List Nat
  uc : U.length ≤ 8
  un : U.Nodup
  rn : R.Nodup
  uz : 0 ∈ U
  rz : 0 ∈ R
  ua : ∀ a ∈ U, ∀ b ∈ U, (a ^^^ b) ∈ U
  ra : ∀ a ∈ R, ∀ b ∈ R, (a ^^^ b) ∈ R
  uLt : ∀ a ∈ U, a < 16
  rLt : ∀ r ∈ R, r < 16
  P : Nat → Nat
  row : Nat → Nat
  slope : Nat → Nat
  pz : P 0 = A
  pLt : ∀ a ∈ U, P a < 65536
  rowLt : ∀ a ∈ U, row a < 16
  sLt : ∀ b, D b → slope b < 16
  s0 : slope 0 = 0
  sa : ∀ b c, D b → D c → slope (b ^^^ c) = slope b ^^^ slope c
  ok : ∀ a ∈ U, ∀ b, D b → ∀ r ∈ R,
    Good a (P a ^^^ b) (row a ^^^ slope b ^^^ r)

structure Flat (A : Nat) (D : Nat → Prop) extends Lift A D where
  small : A < 65536
  lt : ∀ b, D b → b < 65536
  zero : D 0
  add : ∀ b c, D b → D c → D (b ^^^ c)
  size : ∀ l : List Nat, (∀ b, D b → b ∈ l) → 16 ≤ l.length ∧ 256 ≤ l.length * U.length * R.length

def AtLeaf (A : Nat) (bs : List Nat) : Prop :=
  ∃ (D : Nat → Prop) (t : Flat A D), (∀ b ∈ bs, D b) ∧
    4 ≤ bs.length ∧ 256 ≤ 2^bs.length * t.U.length * t.R.length

end Five.Test
