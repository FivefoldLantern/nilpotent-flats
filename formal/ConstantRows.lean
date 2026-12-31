import OffsetCore

/-! Constant lifts are cheap witnesses. Try them first. The equality
below allows the same definition of the census for all projections. -/
namespace Five.Test.Offsets
set_option maxHeartbeats 0
set_option maxRecDepth 40000
set_option Elab.async false

def flat (R : Space) : List Nat → List (Nat × Nat) → Bool
  | [], _ => true
  | v::vs, xs =>
    let ys := xs.map fun p => (p.1 ^^^ v, p.2 ^^^ 0)
    (reps R).contains 0 &&
      (ys.all (fun p => (rowSpace R 0 p.2).testBit p.1) && flat R vs (xs ++ ys))

theorem flat_live (R : Space) (bs : List Nat) (xs : List (Nat × Nat))
    (h : flat R bs xs) : extend R bs xs := by
  induction bs generalizing xs with
  | nil => rfl
  | cons v vs ih =>
    rw [flat] at h
    obtain ⟨a,z⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp z
    rw [extend]
    exact List.any_eq_true.mpr ⟨0,List.contains_iff_mem.mp a,
      Bool.and_eq_true_iff.mpr ⟨b,ih _ c⟩⟩

def fastZero (A : Nat) (bs : List Nat) (R : Space) :=
  (options R A).any (fun r => flat R bs [(A,r)]) || zeroLift A bs R

theorem fastZero_eq (A : Nat) (bs : List Nat) (R : Space) :
    fastZero A bs R = zeroLift A bs R := by
  unfold fastZero
  cases e : (options R A).any (fun r => flat R bs [(A,r)]) with
  | false => rfl
  | true =>
    obtain ⟨r,a,h⟩ := List.any_eq_true.mp e
    exact (show zeroLift A bs R = true from
      List.any_eq_true.mpr ⟨r,a,flat_live R bs [(A,r)] h⟩).symm

def fastRow (A : Nat) (bs : List Nat) (u : Nat) : Result :=
  let ls := survivors A bs u
  let n := (ls.map Prod.snd).sum
  let z := (ls.map fun p => if fastZero A bs p.1 then p.2 else 0).sum
  let remaining := if u == 0 then z else if n == 0 ||
    ruledOut A bs (2^u) (2^(8-(u+bs.length))) then 0 else n
  (n,z,remaining)

def fastTable (A : Nat) (ps : List (Nat × List Nat)) :=
  [4,5,6].flatMap fun d => (List.range 4).map fun u =>
    (ps.filter (fun p => p.2.length == d)).foldl
      (fun v p => plus v (scale p.1 (fastRow A p.2 u))) (0,0,0)

theorem fastTable_eq (A : Nat) (ps : List (Nat × List Nat)) :
    fastTable A ps = table A ps := by
  have e : fastZero = zeroLift := by funext a b c; exact fastZero_eq a b c
  simp only [fastTable,fastRow,table,aggregate,row,e]

#print axioms flat_live
#print axioms fastZero_eq
#print axioms fastTable_eq
end Five.Test.Offsets
