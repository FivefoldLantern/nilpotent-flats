import Catalog

namespace Five.Test
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def Inside (p : Nat → Prop) (m : Nat) := ∀ x, p x → x < 65536 ∧ m.testBit x = true

structure Picture where
  point : Nat → Prop
  dir : Nat → Nat → Prop
  start : ∃ a, point a
  mem : Inside point initial
  step : ∀ a, point a → ∃ v, dir a v
  far : ∀ a v, dir a v → v ≠ 0 ∧ v < 65536 ∧ point (a ^^^ v)
  moved : ∀ w, invertible w = true → ∀ a, point a → point (turn w a)
  movedPair : ∀ w, invertible w = true → ∀ a v, dir a v → dir (turn w a) (turn w v)
  flat : ∀ a v, dir a v →
    ∃ D, Nonempty (Flat a D) ∧ D v ∧ ∀ b, D b → b ≠ 0 → dir a b

theorem marked {x : Nat} {ws : List Nat} (h : (marks ws).testBit x = true) :
    ∃ w ∈ ws, who w = x := by
  induction ws with
  | nil => simp [marks] at h
  | cons w ws ih =>
    simp only [marks,Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    rcases h with he|h
    · exact ⟨w,List.mem_cons_self,he⟩
    obtain ⟨z,hz,hx⟩ := ih h
    exact ⟨z,List.mem_cons_of_mem _ hz,hx⟩

theorem discard {p : Nat → Prop} {m a v : Nat} {ws : List Nat}
    (h : Inside p m) (chk : ws.all (witness a v) = true)
    (transport : ∀ w, invertible w = true → (a = 0 ∨ turn w a = a) →
      p (who w) → p (turn w (who w))) (bad : ¬p v) :
    Inside p (m ^^^ marks ws) := by
  intro x hx
  have no : (marks ws).testBit x = false := by
    apply Bool.eq_false_iff.mpr
    intro hy
    obtain ⟨w,hw,rfl⟩ := marked hy
    have hv := List.all_eq_true.mp chk w hw
    simp only [witness,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hv
    have z := transport w hv.1.1 hv.2 hx
    exact bad (hv.1.2 ▸ z)
  obtain ⟨hx',hm⟩ := h _ hx
  exact ⟨hx',by simp [hm,no]⟩

theorem dirMem (p : Picture) {a m : Nat} (ha : p.point a) (hm : Inside p.point m) :
    Inside (p.dir a) ((flip a m) ^^^ 1) := by
  intro v hv
  obtain ⟨hn,hl,hp⟩ := p.far a v hv
  refine ⟨hl,?_⟩
  have z : (1:Nat).testBit v = false := by
    rw [show (1:Nat) = 2^0 by rfl,Nat.testBit_two_pow]
    simp [Ne.symm hn]
  rw [Nat.testBit_xor,flip_spec (hm _ ha).1 hl,Nat.xor_comm v a,(hm _ hp).2,z]
  rfl

theorem reduceJob (p : Picture) {a : Nat} (j : Job) (h : accepted a j = true)
    (hm : Inside (p.dir a) j.mask)
    (endCase : ∀ l ∈ j.leaves, ¬ AtLeaf a l) : ¬ p.dir a j.rep := by
  intro hd
  obtain ⟨D,⟨t⟩,hv,dirs⟩ := p.flat a j.rep hd
  have q := initStage a t
  have ne := (p.far a j.rep hd).1
  have c := cut_covers (m:=j.mask) t q hv ne (fun w hw nw _ => (hm _ (dirs w hw nw)).2)
  have he := (Bool.and_eq_true_iff.mp h).2
  obtain ⟨l,hl,he'⟩ := explore_sound t (q.next hv ne) c he
  exact endCase l (List.contains_iff_mem.mp he') hl

def terminals (jobs : List Job) := jobs.flatMap Job.leaves

theorem noDirs (p : Picture) {a : Nat} (ha : a ≠ 0)
    {m : Nat} {jobs : List Job} (hm : Inside (p.dir a) m)
    (links : linked m jobs = true) (valid : passed a jobs)
    (leaves : ∀ l ∈ terminals jobs, ¬ AtLeaf a l) :
    ∀ v, ¬ p.dir a v := by
  induction jobs generalizing m with
  | nil =>
    have h : m = 0 := eq_of_beq links
    intro v hv
    have q := (hm v hv).2
    rw [h,Nat.zero_testBit] at q;contradiction
  | cons j js ih =>
    rw [passed] at valid
    rw [linked] at links
    have e := Bool.and_eq_true_iff.mp links
    have eq : j.mask = m := eq_of_beq e.1
    subst m
    have no := reduceJob p j valid.1 hm (by
      intro b hb
      exact leaves b (List.mem_flatMap.mpr ⟨j,List.mem_cons_self,hb⟩))
    have trans (w : Nat) (hw : invertible w = true) (fix : a = 0 ∨ turn w a = a)
        (h : p.dir a (who w)) : p.dir a (turn w (who w)) := by
      have q := p.movedPair w hw _ _ h
      rw [fix.resolve_left ha] at q
      exact q
    have nd := discard hm (Bool.and_eq_true_iff.mp valid.1).1 trans no
    apply ih nd e.2 valid.2
    intro b hb
    exact leaves b (by simpa only [terminals,List.flatMap_cons] using
      (List.mem_append_right j.leaves hb))

theorem advance (p : Picture) {a m : Nat} {ws : List Nat} {jobs : List Job}
    (ha : a ≠ 0) (hm : Inside p.point m)
    (chk : identified a m ws jobs = true) (valid : passed a jobs)
    (leaves : ∀ l ∈ terminals jobs, ¬ AtLeaf a l) :
    Inside p.point (m ^^^ marks ws) := by
  obtain ⟨hc,hl⟩ := Bool.and_eq_true_iff.mp chk
  apply discard hm hc (fun w hw _ => p.moved w hw _)
  intro h
  obtain ⟨v,hv⟩ := p.step a h
  exact noDirs p ha (dirMem p h hm) hl valid leaves v hv

theorem passed_append {a : Nat} {l r : List Job} (h : passed a l) (g : passed a r) :
    passed a (l++r) := by
  induction l with
  | nil => exact g
  | cons j l ih => exact ⟨h.1,ih h.2⟩

theorem line_of_good {a p r : Nat} (ha : a < 16) (hp : p < 65536) (hr : r < 16)
    (h : Good a p r) : (unionRows a 16).testBit p = true := by
  suffices ∀ n, r < n → (unionRows a n).testBit p = true from this 16 hr
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hy
    rw [unionRows,Nat.testBit_or,Bool.or_eq_true]
    by_cases e : n=r
    · exact Or.inl (e.symm ▸ rows_spec ha hp hr h)
    exact Or.inr (ih (by omega))

end Five.Test
