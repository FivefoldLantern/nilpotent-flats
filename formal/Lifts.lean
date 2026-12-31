import Setup
import Truth
import ShiftMask

/-! Every bit in a plane is a corner. A plane family is indexed by
the column label and the row. Restricting by a shared increment retains
the entire translated row coset, not just its representative. -/
namespace Five.Test
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

abbrev Family := Nat → Nat → Nat

def tighten (w : Family) (b h : Nat) : Family := fun a r =>
  w a r &&& flip b (w a (r ^^^ h))

/-- Bit p is set when at least k of the first n rows are available at p. -/
def atLeast (w : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => full
  | _+1, 0 => 0
  | k+1, n+1 => atLeast w (k+1) n ||| (w n &&& atLeast w k n)

def corners (bs : List Nat) (m : Nat) : Nat :=
  bs.foldl (fun z b => if z == 0 then 0 else z &&& flip b z) m

def viable (bs : List Nat) (k : Nat) (w : Family) (a : Nat) : Nat :=
  corners bs (atLeast (w a) k 16)

def narrow (bs : List Nat) (k : Nat) (w : Family) (ls : List Nat) :=
  ls.filter (fun a => viable bs k w a != 0)

def reject (A : Nat) (bs : List Nat) (u k : Nat) (w : Family) (ls : List Nat) :=
  !(viable bs k w 0).testBit A || decide ((narrow bs k w ls).length < u)

def lineFails (A : Nat) (bs : List Nat) (u k : Nat) (w : Family) (ls : List Nat) :=
  (if k == 2 && bs.length ≥ 5 then bs.reverse else bs).any fun b => every (fun h => reject A bs u k (tighten w b h) ls) 16

def oneMore (A : Nat) (bs : List Nat) (u k : Nat) (w : Family) (ls : List Nat) :=
  reject A bs u k w ls || lineFails A bs u k w (narrow bs k w ls)

/-- After the count test, one direction often suffices. The other
tests condition on a nonzero row translation or a first direction
and choose a second direction for each surviving increment. -/
def ruledOut (A : Nat) (bs : List Nat) (u k : Nat) : Bool :=
  let ls := narrow bs k rows (List.range 16)
  reject A bs u k rows (List.range 16) ||
  lineFails A bs u k rows ls ||
  (decide (2 ≤ k) && every (fun h => oneMore A bs u k (tighten rows 0 (h+1)) ls) 15) ||
  bs.any (fun b => every (fun h => oneMore A bs u k (tighten rows b h) ls) 16)

def noLift (A : Nat) (bs : List Nat) : Bool :=
  every (fun j => let u := j+1
                  ruledOut A bs u (255 / (2^bs.length*u)+1)) 8
namespace LiftCheck

variable {A : Nat} {D : Nat → Prop} (t : Flat A D)

def Holds (w : Family) : Prop :=
  ∀ a ∈ t.U, ∀ d, D d → ∀ r ∈ t.R,
    (w a (t.row a ^^^ t.slope d ^^^ r)).testBit (t.P a ^^^ d) = true

theorem initial : Holds t rows := by
  intro a ha d hd r hr
  have hl := Nat.xor_lt_two_pow (n:=4) (t.rowLt a ha) (t.sLt d hd)
  exact rows_spec (t.uLt a ha) (bound (t.pLt a ha) (t.lt d hd))
    (Nat.xor_lt_two_pow (n:=4) hl (t.rLt r hr)) (t.ok a ha d hd r hr)

theorem direction {w : Family} (hw : Holds t w) {b : Nat} (hb : D b) :
    Holds t (tighten w b (t.slope b)) := by
  intro a ha d hd r hr
  rw [tighten,Nat.testBit_and,hw a ha d hd r hr,
    flip_spec (t.lt b hb) (bound (t.pLt a ha) (t.lt d hd)),Bool.true_and]
  have he := hw a ha (d ^^^ b) (t.add d b hd hb) r hr
  rw [t.sa d b hd hb] at he
  simp only [Nat.xor_assoc] at he ⊢
  rw [Nat.xor_comm r (t.slope b)]
  exact he

theorem translate {w : Family} (hw : Holds t w) {s : Nat} (hs : s ∈ t.R) :
    Holds t (tighten w 0 s) := by
  intro a ha d hd r hr
  rw [tighten,Nat.testBit_and,hw a ha d hd r hr,
    flip_spec (by decide : 0 < 65536) (bound (t.pLt a ha) (t.lt d hd)),
    Bool.true_and,Nat.xor_zero,Nat.xor_assoc _ r s]
  exact hw a ha d hd (r ^^^ s) (t.ra r hr s hs)

set_option exponentiation.threshold 65536 in
theorem count_ge {w : Nat → Nat} {p : Nat} (hp : p < 65536) {n k : Nat}
    (hc : k ≤ ((List.range n).filter (fun r => (w r).testBit p)).length) :
    (atLeast w k n).testBit p = true := by
  induction n generalizing k with
  | zero =>
    simp at hc
    subst k
    exact flag_spec hp true
  | succ n ih =>
    cases k with
    | zero => exact flag_spec hp true
    | succ k =>
      change (atLeast w (k+1) n ||| (w n &&& atLeast w k n)).testBit p = true
      rw [Nat.testBit_or,Nat.testBit_and]
      rw [List.range_succ,List.filter_append,List.length_append] at hc
      by_cases he : (w n).testBit p = true
      · simp [he] at hc
        simp [he,ih (k:=k) hc]
      · simp [he] at hc
        simp [ih (k:=k+1) hc]

theorem translated_nodup (x : Nat) (l : List Nat) (hl : l.Nodup) :
    (l.map (fun r => x ^^^ r)).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hl.2⟩
    intro h
    obtain ⟨b,hb,e⟩ := List.mem_map.mp h
    have ee := congrArg (fun u => x ^^^ u) e
    simp only [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor] at ee
    exact hl.1 (ee ▸ hb)

theorem count_initial {w : Family} (hw : Holds t w) {k : Nat} (hk : k ≤ t.R.length)
    {a : Nat} (ha : a ∈ t.U) {d : Nat} (hd : D d) :
    (atLeast (w a) k 16).testBit (t.P a ^^^ d) = true := by
  apply count_ge (bound (t.pLt a ha) (t.lt d hd))
  let z := t.row a ^^^ t.slope d
  have h := translated_nodup z t.R t.rn
  have hs : (t.R.map fun r => z ^^^ r) ⊆
      ((List.range 16).filter fun r => (w a r).testBit (t.P a ^^^ d)) := by
    intro v hv
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
    have hz : z < 16 := Nat.xor_lt_two_pow (n:=4) (t.rowLt a ha) (t.sLt d hd)
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.xor_lt_two_pow (n:=4) hz (t.rLt r hr)),
      hw a ha d hd r hr⟩
  have e := h.length_le_of_subset hs
  rw [List.length_map] at e
  exact Nat.le_trans hk e

include t in
theorem valid_corners (bs : List Nat) (hb : ∀ b ∈ bs, D b) (m p : Nat) (hp : p < 65536)
    (h : ∀ d, D d → m.testBit (p ^^^ d) = true) : (corners bs m).testBit p = true := by
  induction bs generalizing m with
  | nil => simpa [corners] using h 0 t.zero
  | cons b bs ih =>
    have db := hb b (by simp)
    have hm : m ≠ 0 := fun e => by have hz := h 0 t.zero; simp [e] at hz
    simp only [corners,List.foldl_cons,if_neg (show ¬(m == 0) = true from fun h0 => hm (eq_of_beq h0))]
    apply ih (fun v hv => hb v (by simp [hv])) (m &&& flip b m)
    intro d hd
    rw [Nat.testBit_and,h d hd,Bool.true_and,flip_spec (t.lt b db) (bound hp (t.lt d hd)),
      Nat.xor_assoc]
    exact h _ (t.add d b hd db)

variable {bs : List Nat} {k u : Nat} {w : Family} {ls : List Nat}
variable (hb : ∀ b ∈ bs, D b) (hk : k ≤ t.R.length)
include hb hk

theorem live (hw : Holds t w) (a : Nat) (ha : a ∈ t.U) :
    (viable bs k w a).testBit (t.P a) = true :=
  valid_corners t bs hb _ _ (t.pLt a ha) (fun _ hd => count_initial t hw hk ha hd)

theorem keep (hw : Holds t w) (hl : t.U ⊆ ls) : t.U ⊆ narrow bs k w ls := by
  intro a ha
  refine List.mem_filter.mpr ⟨hl ha,?_⟩
  have h := live t hb hk hw a ha
  by_cases e : viable bs k w a = 0
  · simp [e] at h
  · simp [e]

variable (hu : u = t.U.length)
include hu

theorem reject_false (hw : Holds t w) (hl : t.U ⊆ ls) :
    reject A bs u k w ls = false := by
  have a := live t hb hk hw 0 t.uz
  rw [t.pz] at a
  have b := t.un.length_le_of_subset (keep t hb hk hw hl)
  simp [reject, a, hu, Nat.not_lt.mpr b]

theorem line_false (hw : Holds t w) (hl : t.U ⊆ ls) :
    lineFails A bs u k w ls = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  obtain ⟨b,hb',q⟩ := List.any_eq_true.mp he
  have db := hb b (by split at hb' <;> simpa using hb')
  have bad := every_spec q (t.sLt b db)
  rw [reject_false t hb hk hu (direction t hw db) hl] at bad
  contradiction

theorem next_false (hw : Holds t w) (hl : t.U ⊆ ls) :
    oneMore A bs u k w ls = false := by
  rw [oneMore,reject_false t hb hk hu hw hl,
    line_false t hb hk hu hw (keep t hb hk hw hl)]
  rfl

theorem possible : ruledOut A bs u k = false := by
  have hw := initial t
  have hl : t.U ⊆ List.range 16 := fun {a} ha => List.mem_range.mpr (t.uLt a ha)
  have hn := keep t hb hk hw hl
  simp only [ruledOut, reject_false t hb hk hu hw hl, line_false t hb hk hu hw hn,
    Bool.false_or]
  apply Bool.eq_false_iff.mpr
  intro he
  rcases Bool.or_eq_true_iff.mp he with g|g
  · obtain ⟨q,h⟩ := Bool.and_eq_true_iff.mp g
    have h2 : 2 ≤ k := of_decide_eq_true q
    have ex : ∃ s ∈ t.R, s ≠ 0 := by
      apply Classical.byContradiction
      intro bad
      have sub : t.R ⊆ [0] := by
        intro s hs
        by_cases heq : s = 0
        · simp [heq]
        exact False.elim (bad ⟨s,hs,heq⟩)
      have eq : t.R.length ≤ 1 := t.rn.length_le_of_subset sub
      omega
    obtain ⟨s,hs,ns⟩ := ex
    have hs' := t.rLt s hs
    have bad := every_spec h (show s-1 < 15 by omega)
    rw [show s-1+1=s by omega, next_false t hb hk hu (translate t hw hs) hn] at bad
    contradiction
  · obtain ⟨b,hb',q⟩ := List.any_eq_true.mp g
    have db := hb b hb'
    have bad := every_spec q (t.sLt b db)
    rw [next_false t hb hk hu (direction t hw db) hn] at bad
    contradiction
end LiftCheck

theorem noLift_sound {A : Nat} {bs : List Nat} (h : noLift A bs = true) : ¬ AtLeaf A bs := by
  rintro ⟨D,t,hb,_,size⟩
  have hu : 0 < t.U.length := List.length_pos_of_mem t.uz
  have hu8 := t.uc
  have h0 : 0 < 2^bs.length * t.U.length := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  have hk : 255 / (2^bs.length*t.U.length)+1 ≤ t.R.length :=
    (Nat.div_lt_iff_lt_mul h0).mpr (by rw [Nat.mul_comm t.R.length];exact size)
  have bad := every_spec h (show t.U.length-1 < 8 by omega)
  rw [show t.U.length-1+1=t.U.length by omega,
      LiftCheck.possible t hb hk (u:=t.U.length) rfl] at bad
  contradiction

#print axioms noLift_sound

end Five.Test
