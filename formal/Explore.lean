import Setup
import ShiftMask

/-! Canonical extension of binary spaces. At each node T is the subspace
whose previously used pivot bits vanish. The mask is allowed to contain
extra candidates, but may not omit a nonzero member of T. -/
namespace Five.Test
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

def splitOff (v m : Nat) : Nat :=
  (m &&& flip v m) &&& (full ^^^ stripe v.log2 15)

def pick : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, m =>
    let hi := m >>> (1 <<< n)
    if hi = 0 then pick n m else (1 <<< n) + pick n hi

def rest (m : Nat) := m ^^^ (1 <<< (pick 16 m))
def each (visit : Nat → Nat → Bool) : Nat → Nat → Bool
  | 0, m => m == 0
  | n+1, m =>
    if m = 0 then true
    else
      let r := rest m
      visit (pick 16 m) r && each visit n r

def explore (finish : List Nat → Bool) : Nat → List Nat → Nat → Bool
  | 0, bs, m => finish bs && (m == 0)
  | n+1, bs, m =>
    (if 4 ≤ bs.length then finish bs else true) &&
      each (fun v r => explore finish n (v :: bs) (splitOff v r)) 4096 m

def sums : List Nat → List Nat
  | [] => [0]
  | v::vs => let l := sums vs
             l ++ l.map (fun w => w ^^^ v)

theorem sums_size (bs : List Nat) : (sums bs).length = 2^bs.length := by
  induction bs with
  | nil => rfl
  | cons v vs ih =>
    simp only [sums,List.length_append,List.length_map,List.length_cons,ih,Nat.pow_succ]
    omega

def Covers (m : Nat) (T : Nat → Prop) := ∀ w, T w → w ≠ 0 → m.testBit w = true

structure Stage (D T : Nat → Prop) (bs : List Nat) : Prop where
  sub : ∀ w, T w → D w
  zero : T 0
  add : ∀ b c, T b → T c → T (b ^^^ c)
  used : ∀ b ∈ bs, D b
  gen : ∀ z, D z → ∃ b ∈ sums bs, ∃ t, T t ∧ z = b ^^^ t

theorem initStage (A : Nat) {D : Nat → Prop} (t : Flat A D) : Stage D D [] where
  sub _ h := h
  zero := t.zero
  add := t.add
  used := by simp
  gen z h := ⟨0,by simp [sums],z,h,(Nat.zero_xor z).symm⟩

def cut (T : Nat → Prop) (v w : Nat) := T w ∧ w.testBit v.log2 = false

theorem Stage.next {D T : Nat → Prop} {bs : List Nat} (s : Stage D T bs) {v : Nat}
    (h : T v) (hn : v ≠ 0) : Stage D (cut T v) (v::bs) where
  sub w hw := s.sub w hw.1
  zero := ⟨s.zero,Nat.zero_testBit _⟩
  add b c hb hc := ⟨s.add _ _ hb.1 hc.1,by simp [hb.2,hc.2]⟩
  used := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hi
    · exact s.sub _ h
    exact s.used _ hi
  gen z hz := by
    obtain ⟨b,hb,w,hw,rfl⟩ := s.gen z hz
    cases eq : w.testBit v.log2 with
    | false => exact ⟨b,List.mem_append_left _ hb,w,⟨hw,eq⟩,rfl⟩
    | true =>
      refine ⟨b ^^^ v,List.mem_append_right _ (List.mem_map.mpr ⟨b,hb,rfl⟩),
        w ^^^ v,⟨s.add _ _ hw h,by simp [eq,Nat.testBit_log2 hn]⟩,?_⟩
      rw [Nat.xor_comm w v,Nat.xor_assoc,Nat.xor_assoc v v w |>.symm,Nat.xor_self,Nat.zero_xor]

theorem cut_covers {A m v : Nat} {T D : Nat → Prop} {bs : List Nat}
    (t : Flat A D) (s : Stage D T bs) (h : T v) (hn : v ≠ 0)
    (e : ∀ w, T w → w ≠ 0 → w ≠ v → m.testBit w = true) :
    Covers (splitOff v m) (cut T v) := by
  intro w hw nw
  have vw := Nat.testBit_log2 hn
  have hv := t.lt _ (s.sub _ h)
  have wk := t.lt _ (s.sub _ hw.1)
  have x := e w hw.1 nw (by intro q; have := hw.2; rw [q,vw] at this; contradiction)
  have y := e (w ^^^ v) (s.add _ _ hw.1 h) (by
    intro q; have g := congrArg (fun n => n.testBit v.log2) q
    simp [hw.2,vw] at g) (by
    intro q; have g := congrArg (fun n => n ^^^ v) q
    simp [Nat.xor_assoc] at g;exact nw g)
  have f : full.testBit w = true := flag_spec wk true
  simp only [splitOff,Nat.testBit_and,Nat.testBit_xor,x,flip_spec hv wk,y,
    f,stripe_spec v.log2 15 _ wk,hw.2]
  rfl

theorem no_top {m w : Nat} (ne : w ≠ (pick 16 m)) : (rest m).testBit w = m.testBit w := by
  rw [rest,Nat.testBit_xor,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow]
  simp [Ne.symm ne]

theorem each_spec {T : Nat → Prop} (nonempty : ∃ v, T v ∧ v ≠ 0)
    {visit : Nat → Nat → Bool} {n m : Nat} (c : Covers m T) (h : each visit n m = true) :
    ∃ v r, T v ∧ v ≠ 0 ∧ (∀ w, T w → w ≠ 0 → w ≠ v → r.testBit w = true) ∧ visit v r = true := by
  have nz (p : Nat) (hc : Covers p T) : p ≠ 0 := by
    obtain ⟨v,ht,hn⟩ := nonempty
    intro he
    have q := hc _ ht hn
    rw [he,Nat.zero_testBit] at q; contradiction
  induction n generalizing m with
  | zero => exact False.elim (nz m c (eq_of_beq h))
  | succ n ih =>
    rw [each,if_neg (nz m c)] at h
    obtain ⟨u,w⟩ := Bool.and_eq_true_iff.mp h
    by_cases hy : T (pick 16 m) ∧ (pick 16 m) ≠ 0
    · refine ⟨(pick 16 m),rest m,hy.1,hy.2,?_,u⟩
      intro b ht hn hb
      rw [no_top hb]; exact c _ ht hn
    apply ih (m:=rest m) _ w
    intro b ht hn
    rw [no_top (show b ≠ (pick 16 m) from fun eq => hy (eq ▸ And.intro ht hn))]
    exact c _ ht hn

theorem explore_sound {A m n : Nat} {T D : Nat → Prop} {bs : List Nat}
    {finish : List Nat → Bool} (t : Flat A D) (s : Stage D T bs) (c : Covers m T)
    (h : explore finish n bs m = true) :
    ∃ l, AtLeaf A l ∧ finish l = true := by
  have done {bs : List Nat} {T : Nat → Prop} (s : Stage D T bs)
      (e : ¬ ∃ v, T v ∧ v ≠ 0) : AtLeaf A bs ∧ 4 ≤ bs.length := by
      have card := t.size (sums bs) (by
        intro z hz
        obtain ⟨b,hb,v,hv,rfl⟩ := s.gen z hz
        have zero : v = 0 := by exact Classical.byContradiction (fun ne => e ⟨v,hv,ne⟩)
        simpa [zero] using hb)
      rw [sums_size] at card
      have len : 4 ≤ bs.length := by
        apply Nat.le_of_not_lt
        intro hl
        have v := Nat.pow_lt_pow_right (a:=2) (by decide) hl
        omega
      exact ⟨⟨D,t,s.used,len,card.2⟩,len⟩
  induction n generalizing m T bs with
  | zero =>
    rw [explore] at h
    obtain ⟨f,e⟩ := Bool.and_eq_true_iff.mp h
    have q : m = 0 := eq_of_beq e
    refine ⟨bs,(done s ?_).1,f⟩
    rintro ⟨v,hv,ne⟩
    have z := c v hv ne
    rw [q,Nat.zero_testBit] at z;contradiction
  | succ n ih =>
    rw [explore] at h
    obtain ⟨f,he⟩ := Bool.and_eq_true_iff.mp h
    by_cases e : ∃ v, T v ∧ v ≠ 0
    · obtain ⟨v,r,hv,ne,part,hg⟩ := each_spec e c he
      exact ih (s.next hv ne) (cut_covers t s hv ne part) hg
    obtain ⟨d,len⟩ := done s e
    rw [if_pos len] at f
    exact ⟨bs,d,f⟩
end Five.Test
