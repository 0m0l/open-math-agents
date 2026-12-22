import OMAReductions.R_arxiv_1909_07141_R1

-- Problem: arxiv-1909.07141
-- Credit: @apullin
-- The last-in, first-out rule is inspired by Takumi Abe, 2n−2 Cuts Are Optimal
-- for Cake-Cutting with Different Entitlements, https://doi.org/10.2139/ssrn.7825246.

namespace CakeLifo

variable {ι : Type} [DecidableEq ι]

-- A last-in, first-out run records one mark per agent and the service counts of those on the stack.
structure State (ι : Type) where
  stack : List (ι × ℕ)
  mark : ι → Option ℕ

def init (a : ι → ℕ) : State ι := ⟨[], fun i => some (a i)⟩

def Good (q : ι → ℕ) (s : State ι) : Prop :=
  (s.stack.map Prod.fst).Nodup ∧
    (∀ i, s.mark i = none ↔ i ∈ s.stack.map Prod.fst) ∧
    ∀ v ∈ s.stack, 0 < v.2 ∧ v.2 < q v.1

def push (s : State ι) (i : ι) (r : ℕ) : State ι :=
  ⟨(i,r) :: s.stack, Function.update s.mark i none⟩

def pop (s : State ι) (i : ι) (p : ℕ) : State ι :=
  ⟨s.stack.tail, Function.update s.mark i (some p)⟩

def replace (s : State ι) (i : ι) (r : ℕ) : State ι :=
  ⟨(i,r) :: s.stack.tail, s.mark⟩

def spin (q : ι → ℕ) (i : ι) (p : ℕ) (forward : Bool) (s : State ι) : State ι :=
  if s.mark i = some p ∧ 1 < q i then
    push s i (if forward then 1 else q i - 1)
  else
    match s.stack with
    | [] => s
    | (j,r) :: _ =>
      if i = j then
        if (if forward then r + 1 = q i else r = 1) then pop s i p
        else replace s i (if forward then r + 1 else r - 1)
      else s

abbrev step (q : ι → ℕ) (i : ι) (p : ℕ) := spin q i p true

def served (q : ι → ℕ) (i : ι) (p : ℕ) (s : State ι) : Prop :=
  (s.mark i = some p ∧ 0 < q i) ∨ s.stack.head?.map Prod.fst = some i

instance (q : ι → ℕ) (i : ι) (p : ℕ) (s : State ι) : Decidable (served q i p s) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem good_init (q a : ι → ℕ) : Good q (init a) := by simp [Good, init]

theorem good_push {q : ι → ℕ} {s : State ι} (h : Good q s)
    (i : ι) (p r : ℕ) (hm : s.mark i = some p) (hr : 0 < r ∧ r < q i) :
    Good q (push s i r) := by
  have hi : i ∉ s.stack.map Prod.fst := by
    intro e
    simpa [hm] using (h.2.1 i).2 e
  refine ⟨by rw [push, State.stack, List.map_cons, List.nodup_cons]; exact ⟨hi, h.1⟩, ?_, ?_⟩
  · intro j
    by_cases e : j = i
    · subst j
      simp [push]
    · simp [push, Function.update_of_ne e, e, h.2.1 j]
  · intro v hv
    simp only [push, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hr
    · exact h.2.2 _ hv

theorem good_pop {q : ι → ℕ} {s : State ι} (h : Good q s)
    (i : ι) (p r : ℕ) (l : List (ι × ℕ)) (hs : s.stack = (i,r) :: l) :
    Good q (pop s i p) := by
  have hn := h.1
  rw [hs, List.map_cons, List.nodup_cons] at hn
  refine ⟨by simpa [pop, hs] using hn.2, ?_, ?_⟩
  · intro j
    by_cases e : j = i
    · subst j
      simp [pop, hs, hn.1]
    · simpa [pop, hs, Function.update_of_ne e, e] using h.2.1 j
  · intro v hv
    exact h.2.2 v (by simp [hs, show v ∈ l by simpa [pop, hs] using hv])

theorem good_replace {q : ι → ℕ} {s : State ι} (h : Good q s)
    (i : ι) (r r' : ℕ) (l : List (ι × ℕ)) (hs : s.stack = (i,r) :: l)
    (hr : 0 < r' ∧ r' < q i) : Good q (replace s i r') := by
  have he : (replace s i r').stack.map Prod.fst = s.stack.map Prod.fst := by
    simp [replace, hs]
  refine ⟨he ▸ h.1, fun j => ?_, ?_⟩
  · rw [he]
    exact h.2.1 j
  · intro v hv
    simp only [replace, hs, List.tail_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact hr
    · exact h.2.2 v (by simp [hs, hv])

theorem top_good {q : ι → ℕ} {s : State ι} (h : Good q s)
    {i : ι} {r : ℕ} {l : List (ι × ℕ)} (hs : s.stack = (i,r) :: l) :
    s.mark i = none ∧ 0 < r ∧ r < q i := by
  exact ⟨(h.2.1 i).2 (by simp [hs]), h.2.2 (i,r) (by simp [hs])⟩

theorem step_good {q : ι → ℕ} {s : State ι} (h : Good q s) (i : ι) (p : ℕ) :
    Good q (step q i p s) := by
  change Good q (spin q i p true s)
  unfold spin
  split
  · rename_i hc
    exact good_push h i p 1 hc.1 (by omega)
  · split
    · exact h
    · rename_i j r l hs
      by_cases hij : i = j
      · subst j
        simp only [if_true]
        have hr := top_good h hs
        split
        · exact good_pop h i p r l hs
        · exact good_replace h i r (r+1) l hs (by omega)
      · simpa [hij] using h

theorem spin_left {q : ι → ℕ} {s : State ι} (h : Good q s) (i : ι) (p : ℕ) :
    spin q i p false (step q i p s) = s := by
  by_cases ha : s.mark i = some p ∧ 1 < q i
  · have hup : Function.update (Function.update s.mark i none) i (some p) = s.mark := by
      rw [Function.update_idem, ← ha.1, Function.update_eq_self]
    simp [spin, ha, push, pop, hup]
  · cases hs : s.stack with
    | nil =>
      simp [spin, ha, hs]
    | cons v l =>
      obtain ⟨j, r⟩ := v
      by_cases hj : i = j
      · subst j
        have hr := top_good h hs
        have hq : 1 < q i := by omega
        by_cases hr' : r + 1 = q i
        · have hrq : q i - 1 = r := by omega
          have hup : Function.update (Function.update s.mark i (some p)) i none = s.mark := by
            rw [Function.update_idem, ← hr.1, Function.update_eq_self]
          simpa [spin, ha, hs, hr', pop, push, hq, hrq, hup, hr.1] using (show ({ stack := (i,r)::l, mark := s.mark } : State ι) = s from by cases s; simp_all)
        · have hne : r ≠ 0 := by omega
          simpa [spin, ha, hs, hr', replace, hr.1, hne] using (show ({ stack := (i,r)::l, mark := s.mark } : State ι) = s from by cases s; simp_all)
      · simp [spin, ha, hs, hj]

theorem step_inj {q : ι → ℕ} {s s' : State ι} (h : Good q s) (h' : Good q s')
    (i : ι) (p : ℕ) (e : step q i p s = step q i p s') : s = s' := by
  rw [← spin_left h i p, ← spin_left h' i p, e]

def scan (q : ι → ℕ) (w : ℕ → ι) (t d : ℕ) (s : State ι) : State ι :=
  (List.range' t d).foldl (fun u p => step q (w p) p u) s

@[simp] theorem scan_zero (q : ι → ℕ) (w : ℕ → ι) (t : ℕ) (s : State ι) :
    scan q w t 0 s = s := rfl

theorem scan_succ (q : ι → ℕ) (w : ℕ → ι) (t d : ℕ) (s : State ι) :
    scan q w t (d+1) s = step q (w (t+d)) (t+d) (scan q w t d s) := by
  simp [scan, List.range'_1_concat, List.foldl_append]

theorem scan_split (q : ι → ℕ) (w : ℕ → ι) (t a b : ℕ) (s : State ι) :
    scan q w t (a+b) s = scan q w (t+a) b (scan q w t a s) := by
  unfold scan
  rw [← List.foldl_append]
  congr 1
  simpa using (List.range'_append (s := t) (m := a) (n := b) (step := 1)).symm

theorem scan_good {q : ι → ℕ} {s : State ι} (h : Good q s) (w : ℕ → ι) (t d : ℕ) :
    Good q (scan q w t d s) := by
  induction d with
  | zero => exact h
  | succ d hd => rw [scan_succ]; exact step_good hd _ _

theorem scan_inj {q : ι → ℕ} {s s' : State ι} (h : Good q s) (h' : Good q s')
    (w : ℕ → ι) (t d : ℕ) (e : scan q w t d s = scan q w t d s') : s = s' := by
  induction d with
  | zero => exact e
  | succ d hd =>
    rw [scan_succ, scan_succ] at e
    exact hd (step_inj (scan_good h w t d) (scan_good h' w t d) _ _ e)


def top (s : State ι) (i : ι) : Prop := s.stack.head?.map Prod.fst = some i

inductive Move (q : ι → ℕ) (i : ι) (p : ℕ) (s : State ι) : State ι → Prop
  | enter (hm : s.mark i = some p) (hq : 1 < q i) : Move q i p s (push s i 1)
  | exit (r l) (hs : s.stack = (i,r) :: l) (hr : r+1 = q i) : Move q i p s (pop s i p)
  | collect (r l) (hs : s.stack = (i,r) :: l) (hr : r+1 ≠ q i) : Move q i p s (replace s i (r+1))
  | idle (ha : ¬ (s.mark i = some p ∧ 1 < q i)) (ht : ¬ top s i) : Move q i p s s

theorem move_step (q : ι → ℕ) (i : ι) (p : ℕ) (s : State ι) :
    Move q i p s (step q i p s) := by
  by_cases ha : s.mark i = some p ∧ 1 < q i
  · simpa [spin, ha] using Move.enter (q := q) (i := i) (p := p) (s := s) ha.1 ha.2
  · by_cases ht : top s i
    · cases hs : s.stack with
      | nil => simp [top, hs] at ht
      | cons v l =>
        rcases v with ⟨j,r⟩
        have hij : j = i := by simpa [top, hs] using ht
        subst j
        by_cases hr : r+1 = q i
        · simpa [spin, ha, hs, hr] using Move.exit (q := q) (i := i) (p := p) r l hs hr
        · simpa [spin, ha, hs, hr] using Move.collect (q := q) (i := i) (p := p) r l hs hr
    · have hs : step q i p s = s := by
        have ht' : ∀ r l, s.stack ≠ (i,r) :: l := by
          intro r l e
          exact ht (by simp [top, e])
        cases he : s.stack with
        | nil => simp [spin, ha, he]
        | cons v l =>
          rcases v with ⟨j,r⟩
          have hji : i ≠ j := by
            rintro rfl
            exact ht' _ _ he
          simp [spin, ha, he, hji]
      rw [hs]
      exact Move.idle ha ht

structure Clock (w : ℕ → ι) (a : ι → ℕ) (t : ℕ) (s : State ι) : Prop where
  waiting : ∀ i, t ≤ a i → s.mark i = some (a i)
  timed : ∀ i p, s.mark i = some p → p = a i ∨ (a i ≤ p ∧ p < t)
  colored : ∀ i p, s.mark i = some p → w p = i
  ordered : s.stack.Pairwise (fun x y => a y.1 < a x.1)

theorem clock_init (w : ℕ → ι) {a : ι → ℕ} (ha : ∀ i, w (a i) = i) :
    Clock w a 0 (init a) := by
  constructor
  · simp [init]
  · simp [init]
  · intro i p hp
    have : p = a i := by simpa [init, eq_comm] using hp
    subst p
    exact ha i
  · simp [init]

theorem Clock.activates {w : ℕ → ι} {a : ι → ℕ} {t : ℕ} {s : State ι}
    (c : Clock w a t s) {i : ι} (e : s.mark i = some t) : a i = t := by
  rcases c.timed i t e with h | h
  · exact h.symm
  · omega

theorem Clock.entered {w : ℕ → ι} {a q : ι → ℕ} {t : ℕ} {s : State ι}
    (c : Clock w a t s) (g : Good q s) (v : ι × ℕ) (hv : v ∈ s.stack) :
    a v.1 < t := by
  by_contra! h
  have e := (g.2.1 v.1).2 (List.mem_map_of_mem hv)
  rw [c.waiting _ h] at e
  cases e

theorem clock_step {q : ι → ℕ} {w : ℕ → ι} {a : ι → ℕ} {t : ℕ} {s : State ι}
    (c : Clock w a t s) (g : Good q s) :
    Clock w a (t+1) (step q (w t) t s) := by
  generalize hi : w t = i
  have hm := move_step q i t s
  generalize step q i t s = s' at hm ⊢
  cases hm with
  | enter hm hq =>
    have htime := c.activates hm
    constructor
    · intro j hj
      have hn : j ≠ i := by rintro rfl; omega
      simpa [push, Function.update_of_ne hn] using c.waiting j (by omega)
    · intro j p hp
      by_cases e : j = i
      · subst j; simp [push] at hp
      · have h := c.timed j p (by simpa [push, Function.update_of_ne e] using hp)
        omega
    · intro j p hp
      by_cases e : j = i
      · subst j; simp [push] at hp
      · exact c.colored j p (by simpa [push, Function.update_of_ne e] using hp)
    · change ((i,1) :: s.stack).Pairwise _
      rw [List.pairwise_cons]
      refine ⟨fun v hv => ?_, c.ordered⟩
      have := c.entered g v hv
      simpa [htime] using this
  | exit r l hs hr =>
    have htime : a i < t := c.entered g (i,r) (by simp [hs])
    constructor
    · intro j hj
      have hn : j ≠ i := by rintro rfl; omega
      simpa [pop, Function.update_of_ne hn] using c.waiting j (by omega)
    · intro j p hp
      by_cases e : j = i
      · subst j
        have he : t = p := by simpa [pop] using hp
        omega
      · have h := c.timed j p (by simpa [pop, Function.update_of_ne e] using hp)
        omega
    · intro j p hp
      by_cases e : j = i
      · subst j
        have he : t = p := by simpa [pop] using hp
        simpa [← he] using hi
      · exact c.colored j p (by simpa [pop, Function.update_of_ne e] using hp)
    · have h := c.ordered
      rw [hs, List.pairwise_cons] at h
      exact (by simpa [pop, hs] using h.2)
  | collect r l hs hr =>
    refine ⟨fun j hj => c.waiting j (by omega), ?_, c.colored, ?_⟩
    · intro j p hp
      have h := c.timed j p hp
      omega
    · have h := c.ordered
      rw [hs, List.pairwise_cons] at h
      simpa [replace, hs, List.pairwise_cons] using h
  | idle ha ht =>
    refine ⟨fun j hj => c.waiting j (by omega), ?_, c.colored, c.ordered⟩
    intro j p hp
    have h := c.timed j p hp
    omega

theorem clock_scan {q : ι → ℕ} {w : ℕ → ι} {a : ι → ℕ} {t : ℕ} {s : State ι}
    (c : Clock w a t s) (g : Good q s) (d : ℕ) :
    Clock w a (t+d) (scan q w t d s) := by
  induction d with
  | zero => simpa using c
  | succ d ih =>
    rw [scan_succ, Nat.add_succ]
    exact clock_step ih (scan_good g w t d)

def stateAt (q : ι → ℕ) (w : ℕ → ι) (a : ι → ℕ) (t : ℕ) : State ι :=
  scan q w 0 t (init a)

theorem at_succ (q : ι → ℕ) (w : ℕ → ι) (a : ι → ℕ) (t : ℕ) :
    stateAt q w a (t+1) = step q (w t) t (stateAt q w a t) := by
  simpa [stateAt] using scan_succ q w 0 t (init a)

theorem at_split (q : ι → ℕ) (w : ℕ → ι) (a : ι → ℕ) (t d : ℕ) :
    stateAt q w a (t+d) = scan q w t d (stateAt q w a t) := by
  simpa [stateAt] using scan_split q w 0 t d (init a)

theorem at_clock (q : ι → ℕ) (w : ℕ → ι) {a : ι → ℕ} (ha : ∀ i, w (a i) = i) (t : ℕ) :
    Clock w a t (stateAt q w a t) := by
  simpa [stateAt] using clock_scan (clock_init w ha) (good_init q a) t

theorem at_good (q : ι → ℕ) (w : ℕ → ι) (a : ι → ℕ) (t : ℕ) :
    Good q (stateAt q w a t) := scan_good (good_init q a) w 0 t


theorem state_ext {s u : State ι} (hs : s.stack = u.stack) (hm : ∀ i, s.mark i = u.mark i) :
    s = u := by
  cases s
  cases u
  simp_all [funext_iff, State.mk.injEq]

-- The part of a run due to arrivals at or after a given time evolves on its own.
def frame (a : ι → ℕ) (p : ℕ) (s : State ι) : State ι :=
  ⟨s.stack.takeWhile (fun v => decide (p ≤ a v.1)), fun i =>
    if p ≤ a i then s.mark i else some (a i)⟩

theorem step_idle {q : ι → ℕ} {i : ι} {p : ℕ} {s : State ι}
    (ha : ¬ (s.mark i = some p ∧ 1 < q i)) (ht : ¬ top s i) :
    step q i p s = s := by
  cases hs : s.stack with
  | nil => simp [spin, ha, hs]
  | cons v l =>
    rcases v with ⟨j,r⟩
    have hj : i ≠ j := by
      rintro rfl
      exact ht (by simp [top, hs])
    simp [spin, ha, hs, hj]

theorem step_head {q : ι → ℕ} {i : ι} {p r : ℕ} {s : State ι} {l : List (ι × ℕ)}
    (hm : s.mark i = none) (hs : s.stack = (i,r) :: l) :
    step q i p s = if r+1 = q i then pop s i p else replace s i (r+1) := by
  simp [spin, hm, hs]

theorem top_frame {a : ι → ℕ} {p : ℕ} {s : State ι} {i : ι} (hi : p ≤ a i) :
    top (frame a p s) i ↔ top s i := by
  cases hs : s.stack with
  | nil => simp [top, frame, hs]
  | cons v l =>
    rcases v with ⟨j,r⟩
    by_cases e : i = j
    · subst j; simp [top, frame, hs, List.takeWhile_cons, hi]
    · simp [top, frame, hs, List.takeWhile_cons, e, Ne.symm e]
      split <;> simp [Ne.symm e]

theorem takeWhile_early {a : ι → ℕ} {p : ℕ} {l : List (ι × ℕ)}
    (h : ∀ v ∈ l, a v.1 < p) :
    l.takeWhile (fun v => decide (p ≤ a v.1)) = [] := by
  cases l with
  | nil => rfl
  | cons v l =>
    have hv : ¬ p ≤ a v.1 := Nat.not_le_of_gt (h v (by simp))
    simp [List.takeWhile_cons, hv]

theorem frame_mark_update {a : ι → ℕ} {p : ℕ} {s : State ι} {i : ι} {v : Option ℕ}
    (hi : p ≤ a i) :
    (fun j => if p ≤ a j then Function.update s.mark i v j else some (a j)) =
      Function.update (frame a p s).mark i v := by
  funext j
  by_cases e : j = i
  · subst j; simp [hi, frame]
  · simp [Function.update_of_ne e, frame]

theorem frame_step {q : ι → ℕ} {w : ℕ → ι} {a : ι → ℕ} {p t : ℕ} {s : State ι}
    (hp : p ≤ t) (c : Clock w a t s) (g : Good q s) :
    frame a p (step q (w t) t s) = step q (w t) t (frame a p s) := by
  let i := w t
  change frame a p (step q i t s) = step q i t (frame a p s)
  have hm : (frame a p s).mark i = if p ≤ a i then s.mark i else some (a i) := rfl
  by_cases hi : p ≤ a i
  · rw [if_pos hi] at hm
    by_cases ha : s.mark i = some t ∧ 1 < q i
    · simp only [step, spin, ha, hm, if_pos, Bool.true_eq]
      apply state_ext
      · simp [frame, push, List.takeWhile_cons, hi]
      · exact congrFun (frame_mark_update (s := s) (v := none) hi)
    · by_cases ht : top s i
      · obtain ⟨r,l,hs⟩ : ∃ r l, s.stack = (i,r) :: l := by
          cases he : s.stack with
          | nil => simp [top, he] at ht
          | cons v l =>
            rcases v with ⟨j,r⟩
            have e : j = i := by simpa [top, he] using ht
            subst j
            exact ⟨r,l,rfl⟩
        have hnone := (top_good g hs).1
        have hsf : (frame a p s).stack =
            (i,r) :: l.takeWhile (fun v => decide (p ≤ a v.1)) := by
          simp [frame, hs, List.takeWhile_cons, hi]
        rw [step_head hnone hs, step_head (hm.trans hnone) hsf]
        split_ifs
        · apply state_ext
          · simp [frame, pop, hs, List.takeWhile_cons, hi]
          · exact congrFun (frame_mark_update (s := s) (v := some t) hi)
        · apply state_ext
          · simp [frame, replace, hs, List.takeWhile_cons, hi]
          · intro j; rfl
      · rw [step_idle ha ht, step_idle (by simpa [hm] using ha)
          (fun h => ht ((top_frame hi).1 h))]
  · rw [if_neg hi] at hm
    have hmk : a i ≠ t := by omega
    have hnf : ¬ top (frame a p s) i := by
      cases hs : s.stack with
      | nil => simp [frame,top,hs]
      | cons v l =>
        rcases v with ⟨j,r⟩
        by_cases e : j = i
        · subst j
          simp [frame,top,hs,List.takeWhile_cons,hi]
        · simp only [frame,top,hs,List.takeWhile_cons]
          split <;> simp [e]
    rw [step_idle (by simp [hm, hmk]) hnf]
    have hg : ¬ (s.mark i = some t ∧ 1 < q i) := fun e => hmk (c.activates e.1)
    by_cases ht : top s i
    · obtain ⟨r,l,hs⟩ : ∃ r l, s.stack = (i,r) :: l := by
        cases he : s.stack with
        | nil => simp [top, he] at ht
        | cons v l =>
          rcases v with ⟨j,r⟩
          have e : j = i := by simpa [top, he] using ht
          subst j
          exact ⟨r,l,rfl⟩
      have hearly : l.takeWhile (fun v => decide (p ≤ a v.1)) = [] := by
        have ho := c.ordered
        rw [hs,List.pairwise_cons] at ho
        apply takeWhile_early
        intro v hv
        have hv' : a v.1 < a i := ho.1 v hv
        omega
      rw [step_head (top_good g hs).1 hs]
      split_ifs
      · apply state_ext
        · simp [frame, pop, hs, List.takeWhile_cons, hi, hearly]
        · intro j
          by_cases e : j = i
          · subst j; simp [frame, hi]
          · simp [frame, pop, Function.update_of_ne e]
      · apply state_ext
        · simp [frame, replace, hs, List.takeWhile_cons, hi]
        · intro j; rfl
    · rw [step_idle hg ht]

theorem frame_initial {q : ι → ℕ} {w : ℕ → ι} {a : ι → ℕ} {t : ℕ} {s : State ι}
    (c : Clock w a t s) (g : Good q s) : frame a t s = init a := by
  apply state_ext
  · exact takeWhile_early (c.entered g)
  · intro i
    by_cases h : t ≤ a i
    · simp [frame, init, h, c.waiting i h]
    · simp [frame, init, h]

theorem frame_read (q : ι → ℕ) (w : ℕ → ι) {a : ι → ℕ} (ha : ∀ i, w (a i) = i)
    (p d : ℕ) :
    frame a p (stateAt q w a (p+d)) = scan q w p d (init a) := by
  induction d with
  | zero => simpa using frame_initial (at_clock q w ha p) (at_good q w a p)
  | succ d ih =>
    rw [Nat.add_succ, at_succ, frame_step (by omega) (at_clock q w ha _) (at_good q w a _),
      ih, scan_succ]

theorem past_step {q : ι → ℕ} {s : State ι} (g : Good q s)
    {i j : ι} {t p : ℕ} (h : p < t) :
    (step q i t s).mark j = some p ↔ s.mark j = some p := by
  have hm := move_step q i t s
  generalize step q i t s = u at hm ⊢
  cases hm with
  | enter e _ =>
    by_cases en : j = i
    · subst j; simp [push, e, show t ≠ p by omega]
    · simp [push, Function.update_of_ne en]
  | exit r l hs _ =>
    by_cases en : j = i
    · subst j; simp [pop, (top_good g hs).1, show t ≠ p by omega]
    · simp [pop, Function.update_of_ne en]
  | collect => rfl
  | idle => rfl

theorem past_at (q : ι → ℕ) (w : ℕ → ι) (a : ι → ℕ) {j : ι} {t p L : ℕ}
    (h : p < t) (ht : t ≤ L) :
    (stateAt q w a L).mark j = some p ↔ (stateAt q w a t).mark j = some p := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le ht
  clear ht
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, at_succ, past_step (at_good q w a _) (show p < t+d by omega), ih]

theorem frame_final {w : ℕ → ι} {a : ι → ℕ} {s : State ι} {t r : ℕ}
    {i : ι} {l : List (ι × ℕ)} (c : Clock w a t s) (hs : s.stack = (i,r) :: l) :
    (frame a (a i) s).stack = [(i,r)] := by
  have ho := c.ordered
  rw [hs,List.pairwise_cons] at ho
  have e : l.takeWhile (fun v => decide (a i ≤ a v.1)) = [] :=
    takeWhile_early ho.1
  simp [frame, hs, List.takeWhile_cons, e]

-- An equal final frame determines the arrival times by running the scan backwards.
theorem frame_final_inj (q : ι → ℕ) (w : ℕ → ι) {a b : ι → ℕ}
    (ha : ∀ i, w (a i) = i) (hb : ∀ i, w (b i) = i)
    {L : ℕ} {i : ι} {r r' : ℕ} {l l' : List (ι × ℕ)}
    (hs : (stateAt q w a L).stack = (i,r) :: l)
    (hs' : (stateAt q w b L).stack = (i,r') :: l')
    (he : frame a (a i) (stateAt q w a L) = frame b (b i) (stateAt q w b L)) :
    a = b := by
  have hap : a i < L := (at_clock q w ha L).entered (at_good q w a L) (i,r) (by simp [hs])
  have hbp : b i < L := (at_clock q w hb L).entered (at_good q w b L) (i,r') (by simp [hs'])
  have no_lt {x y : ι → ℕ} {rx ry : ℕ} {lx ly : List (ι × ℕ)}
      (hx : ∀ j, w (x j) = j) (hy : ∀ j, w (y j) = j)
      (hxs : (stateAt q w x L).stack = (i,rx) :: lx)
      (hys : (stateAt q w y L).stack = (i,ry) :: ly)
      (hf : frame x (x i) (stateAt q w x L) = frame y (y i) (stateAt q w y L))
      (hyl : y i < L) : ¬ x i < y i := by
    intro hlt
    have hxLt : x i ≤ y i := hlt.le
    have eqX : x i + (y i - x i) = y i := by omega
    have eqY : y i + (L - y i) = L := by omega
    have eqXY : x i + ((y i-x i)+(L-y i)) = L := by omega
    have e1 := frame_read q w hx (x i) ((y i-x i)+(L-y i))
    have e2 := frame_read q w hy (y i) (L-y i)
    rw [eqXY, scan_split, eqX, ← frame_read q w hx, eqX] at e1
    rw [eqY] at e2
    have eff := scan_inj (show Good q (frame x (x i) (stateAt q w x (y i))) by
      rw [← eqX, frame_read q w hx]
      exact scan_good (good_init q x) _ _ _)
      (good_init q y) w (y i) (L-y i) (e1.symm.trans (hf.trans e2))
    have em : (stateAt q w x (y i)).mark i = some (y i) := by
      have ee := congrArg (fun s : State ι => s.mark i) eff
      simpa [frame, init] using ee
    exact (Nat.ne_of_lt hlt) ((at_clock q w hx (y i)).activates em)
  have hab : a i = b i := le_antisymm (le_of_not_gt (no_lt hb ha hs' hs he.symm hap))
    (le_of_not_gt (no_lt ha hb hs hs' he hbp))
  have h1 := frame_read q w ha (a i) (L - a i)
  have h2 := frame_read q w hb (b i) (L - b i)
  rw [show a i + (L-a i) = L by omega] at h1
  rw [show b i + (L-b i) = L by omega] at h2
  rw [← hab] at h2 he
  have e := scan_inj (good_init q a) (good_init q b) w (a i) (L-a i)
    (h1.symm.trans (he.trans h2))
  funext j
  exact Option.some.inj (congrArg (fun s : State ι => s.mark j) e)

end CakeLifo

open Set MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators

namespace CakeLifo

theorem cdf_continuous (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : NoAtoms μ) :
    Continuous (cdf μ) := by
  letI : NullSingletonClass μ := hμ
  have hmono := monotone_cdf μ
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [hmono.continuousAt_iff_leftLim_eq_rightLim, (cdf μ).rightLim_eq]
  have h := (cdf μ).measure_singleton x
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at h
  exact le_antisymm (hmono.leftLim_le le_rfl) h

theorem normalized_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : NoAtoms μ)
    (hm : μ (Icc 0 1) = 1) : cdf μ 0 = 0 ∧ cdf μ 1 = 1 := by
  have h := (cdf μ).measure_Icc 0 1
  rw [measure_cdf, (cdf_continuous μ hμ).continuousAt.continuousWithinAt.leftLim_eq, hm] at h
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (sub_nonneg.mpr (monotone_cdf μ zero_le_one))] at hr
  constructor <;> linarith [cdf_nonneg μ 0, cdf_le_one μ 1]

theorem division_of_cdf {n k : ℕ} (μ : Fin n → Measure ℝ) (α : Fin n → ℝ)
    (hp : ∀ i, IsProbabilityMeasure (μ i))
    (c : Fin (k+2) → ℝ) (o : Fin (k+1) → Fin n)
    (hc : Monotone c) (h0 : c 0 = 0) (h1 : c (Fin.last (k+1)) = 1)
    (hα : ∀ i, α i ≤ ∑ j : Fin (k+1),
      if o j = i then cdf (μ i) (c j.succ) - cdf (μ i) (c j.castSucc) else 0) :
    OMA.S_arxiv_1909_07141.DivisionWithCuts μ α k := by
  classical
  refine ⟨c, o, hc, h0, h1, ?_⟩
  intro i
  letI := hp i
  let s : Finset (Fin (k+1)) := Finset.univ.filter (fun j => o j = i)
  let f (j : Fin (k+1)) : Set ℝ := Ioc (c j.castSucc) (c j.succ)
  have hd : (↑s : Set (Fin (k+1))).PairwiseDisjoint f := by
    intro a _ b _ hab
    rcases lt_or_gt_of_ne hab with h | h
    · exact Ioc_disjoint_Ioc_of_le (hc (show a.succ ≤ b.castSucc from by change a.val + 1 ≤ b.val; omega))
    · exact (Ioc_disjoint_Ioc_of_le (hc (show b.succ ≤ a.castSucc from by change b.val + 1 ≤ a.val; omega))).symm
  have hm : (μ i).real (⋃ j ∈ s, f j) =
      ∑ j : Fin (k+1), if o j = i then cdf (μ i) (c j.succ) - cdf (μ i) (c j.castSucc) else 0 := by
    rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_Ioc), ← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    rw [measureReal_def, show μ i (f j) = ENNReal.ofReal (cdf (μ i) (c j.succ) -
        cdf (μ i) (c j.castSucc)) by rw [← (cdf (μ i)).measure_Ioc, measure_cdf],
      ENNReal.toReal_ofReal (sub_nonneg.mpr (monotone_cdf _ (hc (Fin.castSucc_le_succ j))))]
  calc
    _ ≤ ENNReal.ofReal ((μ i).real (⋃ j ∈ s, f j)) := ENNReal.ofReal_le_ofReal (hm ▸ hα i)
    _ = μ i (⋃ j ∈ s, f j) := ENNReal.ofReal_toReal (measure_ne_top _ _)
    _ ≤ _ := measure_mono (by
      intro x hx
      simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, mem_setOf_eq, s] at hx ⊢
      obtain ⟨j, hj, hxj⟩ := hx
      exact ⟨j, hj, Ioc_subset_Icc_self hxj⟩)

end CakeLifo

namespace CakeLifo

structure Beads (n N L : ℕ) (w : ℕ → Fin n) where
  pos : Fin n → Fin N → ℕ
  bound : ∀ i r, pos i r < L
  color : ∀ i r, w (pos i r) = i
  inj : ∀ i, Function.Injective (pos i)
  cover : ∀ t, t < L → ∃ r, pos (w t) r = t

variable {n N L : ℕ} {w : ℕ → Fin n}

noncomputable def Beads.rank (b : Beads n N L w) {t : ℕ} (ht : t < L) : Fin N :=
  (b.cover t ht).choose

theorem Beads.rank_spec (b : Beads n N L w) {t : ℕ} (ht : t < L) :
    b.pos (w t) (b.rank ht) = t :=
  (b.cover t ht).choose_spec

abbrev Beads.arrival (b : Beads n N L w) (A : Fin n → Fin N) (i : Fin n) :=
  b.pos i (A i)

structure Failure (q : Fin n → ℕ) (w : ℕ → Fin n) (a : Fin n → ℕ) (L : ℕ) where
  topAgent : Fin n
  paid : ℕ
  tail : List (Fin n × ℕ)
  shape : (stateAt q w a L).stack = (topAgent, paid) :: tail

theorem frame_has_mark {q : Fin n → ℕ} {a : Fin n → ℕ}
    (ha : ∀ j, w (a j) = j) (hL : ∀ j, a j < L)
    {i : Fin n} {r : ℕ} {l : List (Fin n × ℕ)}
    (hs : (stateAt q w a L).stack = (i,r) :: l)
    {j : Fin n} (hj : j ≠ i) :
    ∃ p, p < L ∧ w p = j ∧ (frame a (a i) (stateAt q w a L)).mark j = some p := by
  by_cases h : a i ≤ a j
  · have g := at_good q w a L
    have c := at_clock q w ha L
    have hm : (stateAt q w a L).mark j ≠ none := by
      intro e
      obtain ⟨⟨k,s⟩, hk, eq⟩ := List.mem_map.mp ((g.2.1 j).1 e)
      change k = j at eq
      subst k
      rw [hs, List.mem_cons] at hk
      rcases hk with hk | hk
      · exact hj (congrArg Prod.fst hk)
      · have ho := c.ordered
        rw [hs, List.pairwise_cons] at ho
        exact (Nat.not_lt_of_ge h) (ho.1 _ hk)
    cases hp : (stateAt q w a L).mark j with
    | none => exact (hm hp).elim
    | some p =>
      refine ⟨p, ?_, c.colored j p hp, by simpa [frame, h] using hp⟩
      rcases c.timed j p hp with hp' | hp'
      · simpa [hp'] using hL j
      · exact hp'.2
  · exact ⟨a j, hL j, ha j, by simp [frame, h]⟩

abbrev Others (i : Fin n) := {j : Fin n // j ≠ i}

abbrev FailCode (N : ℕ) (q : Fin n → ℕ) :=
  Σ i : Fin n, Fin (q i - 1) × (Others i → Fin N)

noncomputable def otherMark (b : Beads n N L w) {q : Fin n → ℕ}
    {A : Fin n → Fin N} (F : Failure q w (b.arrival A) L) (j : Others F.topAgent) : ℕ :=
  (frame_has_mark (fun k => b.color k (A k)) (fun k => b.bound k (A k)) F.shape j.2).choose

theorem otherMark_spec (b : Beads n N L w) {q : Fin n → ℕ}
    {A : Fin n → Fin N} (F : Failure q w (b.arrival A) L) (j : Others F.topAgent) :
    otherMark b F j < L ∧ w (otherMark b F j) = j ∧
      (frame (b.arrival A) (b.arrival A F.topAgent) (stateAt q w (b.arrival A) L)).mark j =
        some (otherMark b F j) :=
  (frame_has_mark (fun k => b.color k (A k)) (fun k => b.bound k (A k)) F.shape j.2).choose_spec

noncomputable def encode (b : Beads n N L w) {q : Fin n → ℕ} {A : Fin n → Fin N}
    (F : Failure q w (b.arrival A) L) : FailCode N q :=
  ⟨F.topAgent, ⟨F.paid - 1, by
    have h := (top_good (at_good q w (b.arrival A) L) F.shape).2
    omega⟩, fun j => b.rank (otherMark_spec b F j).1⟩

theorem encode_inj (b : Beads n N L w) {q : Fin n → ℕ} {A B : Fin n → Fin N}
    (F : Failure q w (b.arrival A) L) (G : Failure q w (b.arrival B) L)
    (h : encode b F = encode b G) : A = B := by
  obtain ⟨i,r,l,hs⟩ := F
  obtain ⟨j,s,m,ht⟩ := G
  have hi : i = j := congrArg Sigma.fst h
  subst j
  let F : Failure q w (b.arrival A) L := ⟨i,r,l,hs⟩
  let G : Failure q w (b.arrival B) L := ⟨i,s,m,ht⟩
  have hdata :
      ((encode b F).2 : Fin (q i - 1) × (Others i → Fin N)) = (encode b G).2 :=
    Sigma.mk.inj_iff.mp h |>.2 |> eq_of_heq
  have hr : r = s := by
    have e := congrArg (fun x : Fin (q i - 1) × (Others i → Fin N) => x.1.val) hdata
    change r - 1 = s - 1 at e
    have ha := (top_good (at_good q w (b.arrival A) L) hs).2
    have hb := (top_good (at_good q w (b.arrival B) L) ht).2
    omega
  have hab := frame_final_inj q w (fun k => b.color k (A k)) (fun k => b.color k (B k)) hs ht
    (by
      apply state_ext
      · rw [frame_final (at_clock q w (fun k => b.color k (A k)) L) hs,
          frame_final (at_clock q w (fun k => b.color k (B k)) L) ht, hr]
      · intro j
        by_cases hj : j = i
        · subst j
          simp [frame, (top_good (at_good q w (b.arrival A) L) hs).1,
            (top_good (at_good q w (b.arrival B) L) ht).1]
        · let u : Others i := ⟨j,hj⟩
          have f := otherMark_spec b F u
          have g := otherMark_spec b G u
          have e := congrArg (fun x : Fin (q i - 1) × (Others i → Fin N) => x.2 u) hdata
          change b.rank f.1 = b.rank g.1 at e
          have ef := b.rank_spec f.1
          have eg := b.rank_spec g.1
          have ef' := (congrArg (fun k => b.pos k (b.rank f.1)) f.2.1).symm.trans ef
          have eg' := (congrArg (fun k => b.pos k (b.rank g.1)) g.2.1).symm.trans eg
          exact f.2.2.trans ((congrArg some (ef'.symm.trans
            ((congrArg (b.pos j) e).trans eg'))).trans g.2.2.symm))
  funext j
  exact b.inj j (congrFun hab j)

-- Count failed arrivals by the top agent, its positive incomplete count, and the other marks.
theorem exists_empty (b : Beads n N L w) (hn : 0 < n) (hN : 0 < N)
    (q : Fin n → ℕ) (hq : ∑ i, q i ≤ N) :
    ∃ A : Fin n → Fin N, (stateAt q w (b.arrival A) L).stack = [] := by
  classical
  by_contra! h
  have hf (A : Fin n → Fin N) : Nonempty (Failure q w (b.arrival A) L) := by
    cases e : (stateAt q w (b.arrival A) L).stack with
    | nil => exact (h A e).elim
    | cons v l => exact ⟨⟨v.1, v.2, l, by simpa using e⟩⟩
  let f (A : Fin n → Fin N) := encode b (Classical.choice (hf A))
  have hc := Fintype.card_le_of_injective f (fun _ _ h => encode_inj b _ _ h)
  have ho (i : Fin n) : Fintype.card (Others i) = n - 1 := by
    rw [Fintype.card_subtype_compl (fun j : Fin n => j = i)]
    simp
  have hsum : (∑ i : Fin n, (q i - 1)) < N := by
    by_cases hp : ∃ i, 0 < q i
    · obtain ⟨i,hi⟩ := hp
      exact (Finset.sum_lt_sum (fun j _ => Nat.sub_le (q j) 1)
        ⟨i, Finset.mem_univ _, by omega⟩).trans_le hq
    · have e (j : Fin n) : q j = 0 := Nat.eq_zero_of_not_pos (fun hj => hp ⟨j,hj⟩)
      simpa [e] using hN
  simp only [FailCode, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, ho] at hc
  rw [← Finset.sum_mul] at hc
  have ep : N ^ n = N * N ^ (n-1) := by
    calc
      _ = N ^ (n-1+1) := congrArg (N ^ ·) (by omega)
      _ = _ := pow_succ' _ _
  rw [ep] at hc
  exact (not_lt_of_ge hc) (Nat.mul_lt_mul_of_pos_right hsum (pow_pos hN (n-1)))

end CakeLifo

namespace CakeLifo

variable {n N L : ℕ} {w : ℕ → Fin n} {q : Fin n → ℕ} {a : Fin n → ℕ}

def arriving (q : Fin n → ℕ) (w : ℕ → Fin n) (a : Fin n → ℕ) (t : ℕ) : Prop :=
  a (w t) = t ∧ 0 < q (w t)

instance : Decidable (arriving q w a t) := inferInstanceAs (Decidable (_ ∧ _))

theorem served_iff (ha : ∀ j, w (a j) = j) (t : ℕ) :
    served q (w t) t (stateAt q w a t) ↔ arriving q w a t ∨ top (stateAt q w a t) (w t) := by
  have c := at_clock q w ha t
  refine or_congr (and_congr_left' ?_) Iff.rfl
  change (stateAt q w a t).mark (w t) = some t ↔ a (w t) = t
  exact ⟨c.activates, fun h => (c.waiting (w t) (by omega)).trans (congrArg some h)⟩

theorem lookup_none {i : Fin n} {l : List (Fin n × ℕ)}
    (h : i ∉ l.map Prod.fst) : l.lookup i = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  have hn : i ≠ p.1 := fun e => h (e ▸ List.mem_map_of_mem hp)
  simpa using hn

-- An arrived agent has been paid either the count on the stack or its full quota.
def credit (q : Fin n → ℕ) (a : Fin n → ℕ) (t : ℕ) (s : State (Fin n)) (j : Fin n) :=
  if t ≤ a j then 0 else (s.stack.lookup j).getD (q j)

theorem credit_step {t : ℕ} {s : State (Fin n)}
    (ha : ∀ j, w (a j) = j) (c : Clock w a t s) (g : Good q s) (j : Fin n) :
    credit q a (t+1) (step q (w t) t s) j =
      credit q a t s j + if w t = j ∧ served q (w t) t s then 1 else 0 := by
  generalize he : w t = i
  have mv := move_step q i t s
  generalize step q i t s = u at mv ⊢
  by_cases hji : j = i
  · subst j
    simp only [true_and, true_iff, eq_self]
    cases mv with
    | enter hm hq =>
      have e := c.activates hm
      have hn : ¬ t+1 ≤ a i := by omega
      have ht : t ≤ a i := by omega
      simp [credit, ht, hn, push, List.lookup_cons, served, hm, show 0 < q i by omega]
    | exit r l hs hr =>
      have ent : a i < t := c.entered g (i,r) (by simp [hs])
      have nd := g.1
      rw [hs, List.map_cons, List.nodup_cons] at nd
      have hnone := lookup_none nd.1
      simpa [credit, show ¬ t ≤ a i by omega, show ¬ t+1 ≤ a i by omega,
        hs, pop, hnone, List.lookup_cons, served] using hr.symm
    | collect r l hs hr =>
      have ent : a i < t := c.entered g (i,r) (by simp [hs])
      simp [credit, show ¬ t ≤ a i by omega, show ¬ t+1 ≤ a i by omega,
        hs, replace, List.lookup_cons, served]
    | idle hm ht =>
      change ¬ (s.stack.head?.map Prod.fst = some i) at ht
      by_cases e : a i = t
      · have hn := c.waiting i (by omega)
        rw [e] at hn
        have hq : q i ≤ 1 := by
          by_contra! h
          exact hm ⟨hn, h⟩
        have hl : s.stack.lookup i = none := lookup_none
          (fun h => by simpa [hn] using (g.2.1 i).2 h)
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq with h | h <;>
          simp [credit, e, hl, h, served, hn, ht]
      · have hh : ¬ (s.mark i = some t ∧ 0 < q i) := fun h => e (c.activates h.1)
        have htime : (t+1 ≤ a i) ↔ (t ≤ a i) := by omega
        simp [credit, htime, served, hh, ht]
  · have heq : a j ≠ t := fun e => hji ((ha j).symm.trans ((congrArg w e).trans he))
    have htime : (t+1 ≤ a j) ↔ (t ≤ a j) := by omega
    have hne : i ≠ j := Ne.symm hji
    have hc : u.stack.lookup j = s.stack.lookup j := by
      cases mv with
      | enter hm hq => simp [push, List.lookup_cons, beq_false_of_ne hji]
      | exit r l hs hr => simp [pop, hs, List.lookup_cons, beq_false_of_ne hji]
      | collect r l hs hr => simp [replace, hs, List.lookup_cons, beq_false_of_ne hji]
      | idle hm ht => rfl
    simp [credit, htime, hc, hne]

theorem service_count (ha : ∀ j, w (a j) = j) (j : Fin n) (t : ℕ) :
    (∑ p ∈ Finset.range t,
      if w p = j ∧ served q (w p) p (stateAt q w a p) then 1 else 0) =
        credit q a t (stateAt q w a t) j := by
  induction t with
  | zero => simp [credit]
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, at_succ, credit_step ha (at_clock q w ha t) (at_good q w a t)]

def retained (b : Beads n N L w) (q : Fin n → ℕ) (A : Fin n → Fin N) (i : Fin n) :
    Finset (Fin N) :=
  Finset.univ.filter fun r => served q (w (b.pos i r)) (b.pos i r)
    (stateAt q w (b.arrival A) (b.pos i r))

theorem retained_card (b : Beads n N L w) (A : Fin n → Fin N)
    (h : (stateAt q w (b.arrival A) L).stack = []) (i : Fin n) :
    (retained b q A i).card = q i := by
  have he := service_count (q := q) (a := b.arrival A) (fun j => b.color j (A j)) i L
  rw [Finset.sum_boole] at he
  simp only [Nat.cast_id, credit, h, List.lookup, Option.getD_none,
    if_neg (Nat.not_le_of_gt (b.bound i (A i)))] at he
  refine Eq.trans ?_ he
  apply Finset.card_bij (fun r _ => b.pos i r)
  · intro r hr
    simp only [retained, Finset.mem_filter, Finset.mem_univ, true_and] at hr
    simpa [b.bound, b.color] using hr
  · intro r _ s _ eq
    exact b.inj i eq
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    obtain ⟨r,hr⟩ := b.cover p hp.1
    have e : b.pos i r = p := hp.2.1 ▸ hr
    refine ⟨r, ?_, e⟩
    simp [retained, e, hp.2.2]

end CakeLifo

namespace CakeLifo

variable {n : ℕ} (q : Fin n → ℕ) (w : ℕ → Fin n) (a : Fin n → ℕ)

def headColor (s : State (Fin n)) : Option (Fin n) := s.stack.head?.map Prod.fst

def palette (t : ℕ) : Option (Fin n) :=
  if arriving q w a t then some (w t) else headColor (stateAt q w a t)

abbrev Paint (n : ℕ) := ℕ × Fin n

def flash (k : ℕ) (o : Option (Fin n)) : List (Paint n) := o.toList.map (fun i => (k,i))

def before (t : ℕ) : List (Paint n) :=
  flash (2*t) (if arriving q w a t then some (w t) else none)

def after (t : ℕ) : List (Paint n) :=
  let h := headColor (stateAt q w a (t+1))
  flash (2*t+1) (if h = palette q w a t then none else h)

-- Two ordered slots per bead allow a new color before service and restoration after service.
def trace : ℕ → List (Paint n)
  | 0 => []
  | t+1 => (trace t ++ before q w a t) ++ after q w a t

def act (t : ℕ) : ℕ :=
  (Finset.univ.filter fun j : Fin n => a j < t ∧ 0 < q j).card

theorem act_succ (ha : ∀ j, w (a j) = j) (t : ℕ) :
    act q a (t+1) = act q a t + if arriving q w a t then 1 else 0 := by
  let S (k : ℕ) := Finset.univ.filter fun j : Fin n => a j < k ∧ 0 < q j
  have hm (j : Fin n) (h : a j = t) : j = w t := (ha j).symm.trans (congrArg w h)
  by_cases he : arriving q w a t
  · have hset : S (t+1) = insert (w t) (S t) := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        by_cases h' : a j < t
        · exact Or.inr ⟨h',h.2⟩
        · exact Or.inl (hm j (by omega))
      · rintro (rfl | h)
        · exact ⟨by have := he.1; omega, he.2⟩
        · exact ⟨by omega, h.2⟩
    have hn : w t ∉ S t := by
      simp [S, he.1]
    simpa [act, he, S] using (show (S (t+1)).card = (S t).card + 1 by
      rw [hset, Finset.card_insert_of_notMem hn])
  · have hset : S (t+1) = S t := by
      ext j
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        refine ⟨?_, h.2⟩
        by_contra! hh
        have e : a j = t := by omega
        have ej := hm j e
        exact he (by simpa [arriving, ← ej] using And.intro e h.2)
      · exact fun h => ⟨by omega, h.2⟩
    simpa [act, he, S] using congrArg Finset.card hset

def creditGap (k : ℕ) (s : State (Fin n)) : ℕ :=
  if s.stack = [] ∧ 0 < k then 1 else 0

theorem paint_step (ha : ∀ j, w (a j) = j) (t k : ℕ) :
    (before q w a t).length + (after q w a t).length +
        (stateAt q w a (t+1)).stack.length +
        creditGap (k + (if arriving q w a t then 1 else 0)) (stateAt q w a (t+1)) ≤
      (stateAt q w a t).stack.length + creditGap k (stateAt q w a t) +
        2 * (if arriving q w a t then 1 else 0) := by
  have c := at_clock q w ha t
  have g := at_good q w a t
  unfold before after palette
  rw [at_succ]
  generalize stateAt q w a t = s at c g ⊢
  have mv := move_step q (w t) t s
  generalize step q (w t) t s = u at mv ⊢
  cases mv with
  | enter hm hq =>
    have hnew : arriving q w a t := ⟨c.activates hm, by omega⟩
    simp [hnew, flash, headColor, push, creditGap]
    split <;> omega
  | exit r l hs hr =>
    have ht : a (w t) < t := c.entered g (w t,r) (by simp [hs])
    have hnew : ¬ arriving q w a t := fun e => (Nat.ne_of_lt ht) e.1
    cases l with
    | nil =>
      simp [hnew, hs, pop, flash, headColor, creditGap]
      split <;> omega
    | cons b l =>
      by_cases hb : b.1 = w t <;> simp [hnew, hs, pop, flash, headColor, creditGap, hb] <;> omega
  | collect r l hs hr =>
    have ht : a (w t) < t := c.entered g (w t,r) (by simp [hs])
    have hnew : ¬ arriving q w a t := fun e => (Nat.ne_of_lt ht) e.1
    simp [hnew, hs, flash, headColor, replace, creditGap]
  | idle hm ht =>
    by_cases hnew : arriving q w a t
    · cases hs : s.stack with
      | nil =>
        simp [hnew, hs, headColor, flash, creditGap]
      | cons b l =>
        by_cases hb : b.1 = w t <;> simp [hnew, hs, flash, headColor, creditGap, hb] <;> omega
    · simp [hnew, flash]

-- Reserve one update when the stack empties, giving at most two updates per arrival minus one.
theorem trace_budget (ha : ∀ j, w (a j) = j) (t : ℕ) :
    (trace q w a t).length + (stateAt q w a t).stack.length +
      creditGap (act q a t) (stateAt q w a t) ≤ 2 * act q a t := by
  induction t with
  | zero => simp [trace, stateAt, init, act, creditGap]
  | succ t ih =>
    have h := paint_step q w a ha t (act q a t)
    simp only [trace, List.length_append, act_succ q w a ha]
    omega

theorem trace_length (ha : ∀ j, w (a j) = j) {L : ℕ}
    (hL : (stateAt q w a L).stack = []) :
    (trace q w a L).length ≤ 2*n-1 := by
  have h := trace_budget q w a ha L
  have hb : act q a L ≤ n := by
    simpa [act] using Finset.card_le_univ (Finset.univ.filter fun j : Fin n => a j < L ∧ 0 < q j)
  simp only [hL, List.length_nil, Nat.add_zero, creditGap, true_and] at h
  split at h <;> omega

def lastColor (l : List (Paint n)) : Option (Fin n) := l.getLast?.map Prod.snd

theorem last_append (l r : List (Paint n)) :
    lastColor (l ++ r) = (lastColor r).or (lastColor l) := by
  simp only [lastColor, List.getLast?_append]
  cases r.getLast? <;> rfl

@[simp] theorem last_flash (k : ℕ) (o : Option (Fin n)) :
    lastColor (flash k o) = o := by
  cases o <;> rfl

theorem mid_color {t : ℕ} {i : Fin n}
    (h : ∀ j, headColor (stateAt q w a t) = some j → lastColor (trace q w a t) = some j)
    (hp : palette q w a t = some i) :
    lastColor (trace q w a t ++ before q w a t) = some i := by
  by_cases ha : arriving q w a t
  · simpa [palette, ha, before, last_append, Option.or] using hp
  · simpa [ha, before, last_append, Option.or] using h i (by simpa [palette, ha] using hp)

theorem trace_head (t : ℕ) {i : Fin n} (hi : headColor (stateAt q w a t) = some i) :
    lastColor (trace q w a t) = some i := by
  induction t generalizing i with
  | zero => simp [headColor, stateAt, init] at hi
  | succ t ih =>
    rw [trace, last_append]
    simp only [after, last_flash, hi]
    split
    · rename_i hp
      exact mid_color q w a (fun _ => ih) hp.symm
    · rfl

theorem trace_served (ha : ∀ j, w (a j) = j) {t : ℕ}
    (hs : served q (w t) t (stateAt q w a t)) :
    lastColor (trace q w a t ++ before q w a t) = some (w t) := by
  apply mid_color q w a (fun _ => trace_head q w a _)
  by_cases h : arriving q w a t
  · simp [palette, h]
  · rcases (served_iff ha t).mp hs with h' | h'
    · exact (h h').elim
    · simpa [palette, h, top, headColor] using h'

theorem flash_key {k : ℕ} {o : Option (Fin n)} {e : Paint n}
    (h : e ∈ flash k o) : e.1 = k := by
  cases o <;> simp_all [flash]

theorem before_key {t : ℕ} {e : Paint n} (h : e ∈ before q w a t) : e.1 = 2*t :=
  flash_key h

theorem after_key {t : ℕ} {e : Paint n} (h : e ∈ after q w a t) : e.1 = 2*t+1 :=
  flash_key h

theorem flash_order (k : ℕ) (o : Option (Fin n)) :
    (flash k o).Pairwise (fun x y => x.1 < y.1) := by
  cases o <;> simp [flash]

theorem trace_order (t : ℕ) :
    (trace q w a t).Pairwise (fun x y => x.1 < y.1) ∧
      ∀ e ∈ trace q w a t, e.1 < 2*t := by
  induction t with
  | zero => simp [trace]
  | succ t ih =>
    rw [trace, List.pairwise_append, List.pairwise_append]
    refine ⟨⟨⟨ih.1, flash_order _ _, ?_⟩, flash_order _ _, ?_⟩, ?_⟩
    · intro e he f hf
      rw [before_key q w a hf]
      exact ih.2 e he
    · intro e he f hf
      rw [after_key q w a hf]
      rcases List.mem_append.mp he with h | h
      · exact (ih.2 e h).trans (by omega)
      · rw [before_key q w a h]; omega
    · intro e he
      rcases List.mem_append.mp he with h | h
      · rcases List.mem_append.mp h with h | h
        · have := ih.2 e h
          omega
        · rw [before_key q w a h]; omega
      · rw [after_key q w a h]; omega

theorem trace_suffix {p L : ℕ} (hp : p < L) :
    ∃ tail, trace q w a L = (trace q w a p ++ before q w a p) ++ tail ∧
      ∀ e ∈ tail, 2*p < e.1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show p+1 ≤ L by omega)
  clear hp
  induction d with
  | zero =>
    exact ⟨after q w a p, rfl, fun e he => by rw [after_key q w a he]; omega⟩
  | succ d ih =>
    obtain ⟨tail, htail, hkey⟩ := ih
    let t := p+1+d
    refine ⟨(tail ++ before q w a t) ++ after q w a t, ?_, ?_⟩
    · change trace q w a (t+1) = _
      rw [trace, show trace q w a t = _ from htail]
      simp [List.append_assoc]
    · intro e he
      rcases List.mem_append.mp he with he | he
      · rcases List.mem_append.mp he with he | he
        · exact hkey e he
        · rw [before_key q w a he]
          dsimp [t]; omega
      · rw [after_key q w a he]
        dsimp [t]; omega

end CakeLifo

namespace CakeLifo

variable {n : ℕ}

def boundary (grid : ℕ → ℝ) (l : List (Paint n)) (j : ℕ) : ℝ :=
  if j = 0 then 0 else (l[j]?.map (fun e => grid (e.1/2))).getD 1

theorem boundary_mono (grid : ℕ → ℝ) (hg : Monotone grid)
    (h0 : ∀ p, 0 ≤ grid p) (h1 : ∀ p, grid p ≤ 1) (l : List (Paint n))
    (hl : l.Pairwise (fun e f => e.1 < f.1)) : Monotone (boundary grid l) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · rfl
  · have hj : j ≠ 0 := by omega
    by_cases hJ : j < l.length
    · have hI : i < l.length := by omega
      have hkey := hl.rel_get_of_lt (show (⟨i,hI⟩ : Fin l.length) < ⟨j,hJ⟩ from hij)
      have hcmp : grid (l[i].1/2) ≤ grid (l[j].1/2) :=
        hg (Nat.div_le_div_right (Nat.le_of_lt hkey))
      by_cases hi : i = 0
      · simpa [boundary, hi, hj, List.getElem?_eq_getElem hJ] using h0 (l[j].1/2)
      · simpa [boundary, hi, hj, List.getElem?_eq_getElem hI, List.getElem?_eq_getElem hJ] using hcmp
    · have eq : boundary grid l j = 1 := by
        simp [boundary, hj, List.getElem?_eq_none (Nat.le_of_not_gt hJ)]
      rw [eq]
      by_cases hi : i = 0
      · simp [boundary, hi]
      · by_cases hI : i < l.length
        · simpa [boundary, hi, List.getElem?_eq_getElem hI] using h1 (l[i].1/2)
        · simp [boundary, hi, List.getElem?_eq_none (Nat.le_of_not_gt hI)]

theorem paint_layout {q : Fin n → ℕ} {a : Fin n → ℕ} {w : ℕ → Fin n}
    {L K : ℕ} (hK : 2*n-1 ≤ K) (default : Fin n)
    (ha : ∀ j, w (a j) = j)
    (hL : (stateAt q w a L).stack = []) (grid : ℕ → ℝ) (hg : Monotone grid)
    (h0 : ∀ p, 0 ≤ grid p) (h1 : ∀ p, grid p ≤ 1) :
    ∃ (c : Fin (K+1) → ℝ) (o : Fin K → Fin n), Monotone c ∧ c 0 = 0 ∧
      c (Fin.last K) = 1 ∧ ∀ p < L, served q (w p) p (stateAt q w a p) →
        ∃ j : Fin K, o j = w p ∧ grid p ∈ Icc (c j.castSucc) (c j.succ) := by
  let l := trace q w a L
  have hl : l.length ≤ K := (trace_length q w a ha hL).trans hK
  let c (j : Fin (K+1)) := boundary grid l j.val
  let o (j : Fin K) := (l[j.val]?.map Prod.snd).getD default
  have hpos : 0 < K := by have := default.isLt; omega
  refine ⟨c, o, fun i j h => boundary_mono grid hg h0 h1 l (trace_order q w a L).1 h,
    by simp [c, boundary], by simp [c, boundary, List.getElem?_eq_none hl, Nat.ne_of_gt hpos], ?_⟩
  intro p hp hs
  let mid := trace q w a p ++ before q w a p
  obtain ⟨tail, htail, hal⟩ := trace_suffix q w a hp
  change l = mid ++ tail at htail
  have hm : lastColor mid = some (w p) := trace_served q w a ha hs
  obtain ⟨e,he⟩ : ∃ e, mid.getLast? = some e := by
    cases hk : mid.getLast? with
    | none => simp [lastColor, hk] at hm
    | some e => exact ⟨e,rfl⟩
  have hc : e.2 = w p := by simpa [lastColor, he] using hm
  let k := mid.length - 1
  have hmid : 0 < mid.length := by
    rw [List.length_pos_iff]
    intro h
    simp [h] at he
  have hk : k < mid.length := by dsimp [k]; omega
  have hks : k < K := by
    have e : l.length = mid.length + tail.length := by simp [htail]
    omega
  have hcut : l[k]? = some e := by
    rwa [htail, List.getElem?_append_left hk, ← List.getLast?_eq_getElem?]
  have hkey : e.1 ≤ 2*p := by
    have he' := List.mem_of_getElem? ((List.getLast?_eq_getElem?).symm.trans he)
    rcases List.mem_append.mp he' with h | h
    · exact ((trace_order q w a p).2 e h).le
    · exact (before_key q w a h).le
  refine ⟨⟨k,hks⟩, by simp [o, hcut, hc], ?_, ?_⟩
  · have hcmp : grid (e.1 / 2) ≤ grid p := hg (by omega)
    by_cases hk0 : k = 0
    · simpa [c, boundary, hk0] using h0 p
    · simpa [c, boundary, hk0, hcut] using hcmp
  · have hnext : k+1 = mid.length := by dsimp [k]; omega
    change grid p ≤ boundary grid l (k+1)
    rw [boundary, if_neg (by omega), htail, hnext, List.getElem?_append_right le_rfl, Nat.sub_self]
    cases hhead : tail[0]? with
    | none => simpa [hhead] using h1 p
    | some f =>
      have hkey' : 2*p < f.1 := hal f (List.mem_of_getElem? hhead)
      simpa [hhead] using hg (show p ≤ f.1 / 2 by omega)

end CakeLifo

namespace CakeLifo

variable {n N K : ℕ}

theorem orderedBeads (default : Fin n) (x : Fin n → Fin N → ℝ)
    (hx : ∀ i r, x i r ∈ Icc (0:ℝ) 1) :
    ∃ (w : ℕ → Fin n) (b : Beads n N (n*N) w) (g : ℕ → ℝ), Monotone g ∧
      (∀ t, 0 ≤ g t) ∧ (∀ t, g t ≤ 1) ∧ ∀ i r, g (b.pos i r) = x i r := by
  let e : Fin n × Fin N ≃ Fin (n*N) := finProdFinEquiv
  let key (p : Fin (n*N)) := x (e.symm p).1 (e.symm p).2
  let s : Fin (n*N) ≃ Fin n × Fin N := (Tuple.sort key).trans e.symm
  let w (t : ℕ) : Fin n := if h : t < n*N then (s ⟨t,h⟩).1 else default
  let g (t : ℕ) : ℝ := if h : t < n*N then x (s ⟨t,h⟩).1 (s ⟨t,h⟩).2 else 1
  let pos (i : Fin n) (r : Fin N) : ℕ := (s.symm (i,r)).val
  have hpos (i : Fin n) (r : Fin N) : pos i r < n*N := (s.symm _).isLt
  have hpr (i : Fin n) (r : Fin N) : s ⟨pos i r,hpos i r⟩ = (i,r) :=
    s.apply_symm_apply _
  let b : Beads n N (n*N) w := {
    pos := pos
    bound := hpos
    color := fun i r => by simp only [w, dif_pos (hpos i r), hpr]
    inj := fun i p r h => congrArg Prod.snd (s.symm.injective (Fin.ext h))
    cover := fun t h => by
      let p := s ⟨t,h⟩
      simp only [w, dif_pos h]
      exact ⟨p.2, congrArg Fin.val (s.symm_apply_apply ⟨t,h⟩)⟩ }
  refine ⟨w,b,g,?_,?_,?_,fun i r => ?_⟩
  · intro a b e
    by_cases hb : b < n*N
    · have ha : a < n*N := e.trans_lt hb
      simp only [g, dif_pos ha, dif_pos hb]
      exact (Tuple.monotone_sort key) (show (⟨a,ha⟩ : Fin (n*N)) ≤ ⟨b,hb⟩ from e)
    · simp only [g, dif_neg hb]
      split
      · exact (hx _ _).2
      · rfl
  · intro t
    simp only [g]
    split
    · exact (hx _ _).1
    · norm_num
  · intro t
    simp only [g]
    split
    · exact (hx _ _).2
    · rfl
  · change g (pos i r) = _
    simp only [g, dif_pos (hpos i r), hpr]

-- Closed intervals can contain one more quantile point than their scaled CDF increment.
theorem spaced_card (S : Finset (Fin N)) (hN : 0 < N) {lo hi : ℝ}
    (hle : lo ≤ hi) (hS : ∀ r ∈ S, (r.val : ℝ) / (N : ℝ) ∈ Icc lo hi) :
    (S.card : ℝ) ≤ N * (hi-lo) + 1 := by
  let T : Finset ℕ := S.image Fin.val
  have hcard : T.card = S.card := Finset.card_image_of_injective _ Fin.val_injective
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  by_cases ht : T.Nonempty
  · let a := T.min' ht
    let b := T.max' ht
    have ham : a ∈ T := Finset.min'_mem _ _
    have hbm : b ∈ T := Finset.max'_mem _ _
    have hab : a ≤ b := Finset.min'_le _ _ hbm
    have hsub : T ⊆ Finset.Icc a b := fun r hr =>
      Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hr, Finset.le_max' _ _ hr⟩
    have hc := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hc
    have hcast : (S.card : ℝ) + a ≤ (b : ℝ) + 1 := by
      exact_mod_cast (show S.card + a ≤ b + 1 by omega)
    have hmem (t : ℕ) (hm : t ∈ T) : (t : ℝ) / (N : ℝ) ∈ Icc lo hi := by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hm
      exact hS r hr
    have ha := (le_div_iff₀ hN').mp (hmem a ham).1
    have hb := (div_le_iff₀ hN').mp (hmem b hbm).2
    nlinarith
  · have hzero : S.card = 0 := by
      rw [← hcard, Finset.not_nonempty_iff_eq_empty.mp ht, Finset.card_empty]
    simp only [hzero, Nat.cast_zero]
    positivity

noncomputable def payoff (F : Fin n → ℝ → ℝ) (c : Fin (K+1) → ℝ) (o : Fin K → Fin n)
    (i : Fin n) : ℝ :=
  ∑ j : Fin K, if o j = i then F i (c j.succ) - F i (c j.castSucc) else 0

theorem discrete_approx (hn : 0 < n) (hK : 2*n-1 ≤ K) (hN : 0 < N)
    (F : Fin n → ℝ → ℝ) (hF : ∀ i, Continuous (F i)) (hm : ∀ i, Monotone (F i))
    (h0 : ∀ i, F i 0 = 0) (h1 : ∀ i, F i 1 = 1)
    (q : Fin n → ℕ) (hq : ∑ i, q i ≤ N) :
    ∃ (c : Fin (K+1) → ℝ) (o : Fin K → Fin n), Monotone c ∧ c 0 = 0 ∧
      c (Fin.last K) = 1 ∧ ∀ i, (q i : ℝ) ≤ N * payoff F c o i + K := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hx (i : Fin n) (r : Fin N) : ∃ x ∈ Icc (0:ℝ) 1, F i x = (r.val : ℝ) / N := by
    have hel : (r.val : ℝ) / N ∈ Icc (0:ℝ) 1 := by
      exact ⟨by positivity, (div_le_iff₀ hNr).2 (by simp)⟩
    have eq := (hF i).continuousOn.image_Icc_of_monotoneOn zero_le_one
      ((hm i).monotoneOn (Icc 0 1))
    rw [h0, h1] at eq
    change (r.val : ℝ) / N ∈ F i '' Icc 0 1
    rwa [eq]
  choose x hx hquant using hx
  let d : Fin n := ⟨0, hn⟩
  obtain ⟨w,b,g,hg,hg0,hg1,hgc⟩ := orderedBeads d x hx
  obtain ⟨A,hA⟩ := exists_empty b hn hN q hq
  obtain ⟨c,o,hc,hc0,hc1,ho⟩ :=
    paint_layout hK d (fun i => b.color i (A i)) hA g hg hg0 hg1
  refine ⟨c,o,hc,hc0,hc1,?_⟩
  intro i
  let S := retained b q A i
  have hs (r : Fin N) (hr : r ∈ S) :
      ∃ j : Fin K, o j = i ∧ x i r ∈ Icc (c j.castSucc) (c j.succ) := by
    have hv : served q (w (b.pos i r)) (b.pos i r) (stateAt q w (b.arrival A) (b.pos i r)) :=
      (Finset.mem_filter.mp hr).2
    simpa only [b.color, hgc] using ho _ (b.bound i r) hv
  let f (r : Fin N) : Fin K := if h : r ∈ S then (hs r h).choose else ⟨0, by omega⟩
  have hf (r : Fin N) (hr : r ∈ S) :
      o (f r) = i ∧ x i r ∈ Icc (c (f r).castSucc) (c (f r).succ) := by
    simpa only [f, dif_pos hr] using (hs r hr).choose_spec
  let P (j : Fin K) : Finset (Fin N) := S.filter fun r => f r = j
  let val (j : Fin K) : ℝ :=
    if o j = i then F i (c j.succ) - F i (c j.castSucc) else 0
  have hpiece (j : Fin K) : ((P j).card : ℝ) ≤ N * val j + 1 := by
    by_cases h : o j = i
    · dsimp only [val]
      rw [if_pos h]
      apply spaced_card (P j) hN (hm i (hc (Fin.castSucc_le_succ j)))
      intro r hr
      obtain ⟨hmr, hrj⟩ := Finset.mem_filter.mp hr
      have h := (hf r hmr).2
      rw [hrj] at h
      rw [← hquant]
      exact ⟨hm i h.1, hm i h.2⟩
    · have he : P j = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨r,hr⟩
        obtain ⟨hmr, hrj⟩ := Finset.mem_filter.mp hr
        exact h (hrj ▸ (hf r hmr).1)
      simp [he, val, h]
  have hsum : (∑ j, ((P j).card : ℝ)) = (q i : ℝ) := by
    have eq := Finset.sum_fiberwise S f (fun _ => (1:ℝ))
    rw [← retained_card b A hA i]
    simpa [P, S] using eq
  have hh := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hpiece j)
  rw [hsum, Finset.sum_add_distrib, ← Finset.mul_sum] at hh
  simpa [val, payoff] using hh

end CakeLifo

namespace CakeLifo

variable {n K : ℕ}

theorem approximate (hn : 0 < n) (hK : 2*n-1 ≤ K) (N : ℕ) (hN : 0 < N)
    (F : Fin n → ℝ → ℝ) (hF : ∀ i, Continuous (F i)) (hm : ∀ i, Monotone (F i))
    (h0 : ∀ i, F i 0 = 0) (h1 : ∀ i, F i 1 = 1)
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i) (hαsum : ∑ i, α i = 1) :
    ∃ (c : Fin (K+1) → ℝ) (o : Fin K → Fin n), Monotone c ∧ c 0 = 0 ∧
      c (Fin.last K) = 1 ∧ ∀ i, α i ≤ payoff F c o i + ((K:ℝ)+1)/N := by
  let q (i : Fin n) := ⌊(N : ℝ)*α i⌋₊
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hq (i : Fin n) : (q i : ℝ) ≤ (N : ℝ)*α i :=
    Nat.floor_le (mul_nonneg hNr.le (hα i))
  have hrs : (∑ i, (q i : ℝ)) ≤ N := by
    calc
      _ ≤ ∑ i, (N:ℝ)*α i := Finset.sum_le_sum fun i _ => hq i
      _ = _ := by rw [← Finset.mul_sum, hαsum, mul_one]
  have hs : (∑ i, q i) ≤ N := by exact_mod_cast hrs
  obtain ⟨c,o,hc,hc0,hc1,he⟩ := discrete_approx hn hK hN F hF hm h0 h1 q hs
  refine ⟨c,o,hc,hc0,hc1,fun i => ?_⟩
  have hlt : (N:ℝ)*α i < (q i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hh : α i - payoff F c o i ≤ ((K:ℝ)+1)/N :=
    (le_div_iff₀ hNr).2 (by linarith [he i])
  linarith

theorem continuous_payoff (F : Fin n → ℝ → ℝ) (hF : ∀ i, Continuous (F i))
    (o : Fin K → Fin n) (i : Fin n) :
    Continuous (fun c : Fin (K+1) → ℝ => payoff F c o i) := by
  unfold payoff
  apply continuous_finsetSum
  intro j _
  by_cases h : o j = i
  · simp only [if_pos h]
    exact ((hF i).comp (continuous_apply _)).sub ((hF i).comp (continuous_apply _))
  · simp [h, continuous_const]

theorem continuous_division (hn : 0 < n) (hK : 2*n-1 ≤ K)
    (F : Fin n → ℝ → ℝ) (hF : ∀ i, Continuous (F i)) (hm : ∀ i, Monotone (F i))
    (h0 : ∀ i, F i 0 = 0) (h1 : ∀ i, F i 1 = 1)
    (α : Fin n → ℝ) (hα : ∀ i, 0 ≤ α i) (hαsum : ∑ i, α i = 1) :
    ∃ (c : Fin (K+1) → ℝ) (o : Fin K → Fin n), Monotone c ∧ c 0 = 0 ∧
      c (Fin.last K) = 1 ∧ ∀ i, α i ≤ payoff F c o i := by
  classical
  let X := Fin (K+1) → ℝ
  let V : Set X := {c | Monotone c ∧ c 0 = 0 ∧ c (Fin.last K) = 1}
  let ε (m : ℕ) : ℝ := ((K:ℝ)+1)/((m:ℝ)+1)
  let G (o : Fin K → Fin n) (m : ℕ) : Set X :=
    V ∩ ⋂ i, {c | α i ≤ payoff F c o i + ε m}
  have memG {o m c} :
      c ∈ G o m ↔ c ∈ V ∧ ∀ i, α i ≤ payoff F c o i + ε m := by
    simp [G]
  have hV : IsClosed V := by
    have hh : IsClosed ({c : X | Monotone c} : Set X) := by
      have hh' : ({c : X | Monotone c} : Set X) = ⋂ j : Fin K, {c | c j.castSucc ≤ c j.succ} := by
        ext c
        simp [Fin.monotone_iff_le_succ]
      rw [hh']
      exact isClosed_iInter fun _ => isClosed_le (continuous_apply _) (continuous_apply _)
    exact hh.inter ((isClosed_eq (continuous_apply _) continuous_const).inter
      (isClosed_eq (continuous_apply _) continuous_const))
  have hVcomp : IsCompact V := by
    apply (isCompact_univ_pi (fun _ : Fin (K+1) => isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset hV
    intro c hc
    change Monotone c ∧ c 0 = 0 ∧ c (Fin.last K) = 1 at hc
    intro j _
    rw [← hc.2.1, ← hc.2.2]
    exact ⟨hc.1 (Fin.zero_le _), hc.1 (Fin.le_last _)⟩
  have hG (o : Fin K → Fin n) (m : ℕ) : IsClosed (G o m) :=
    hV.inter (isClosed_iInter fun i => isClosed_le continuous_const
      ((continuous_payoff F hF o i).add continuous_const))
  have hε : Antitone ε := by
    intro a b hab
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have hcast : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  have hGanti (o : Fin K → Fin n) : Antitone (G o) := by
    intro a b hab c hc
    obtain ⟨hc, h⟩ := memG.mp hc
    exact memG.mpr ⟨hc, fun i => (h i).trans (add_le_add_right (hε hab) _)⟩
  have hall (m : ℕ) : ∃ o, (G o m).Nonempty := by
    obtain ⟨c,o,hm,hc0,hc1,ha⟩ := approximate hn hK (m+1) (by omega) F hF hm h0 h1 α hα hαsum
    exact ⟨o,c,memG.mpr ⟨⟨hm,hc0,hc1⟩, by simpa [ε] using ha⟩⟩
  -- Finitely many owner maps cover all accuracies, so one map works at every accuracy.
  have hfix : ∃ o, ∀ m, (G o m).Nonempty := by
    by_contra! he
    choose m hm using he
    obtain ⟨o,ho⟩ := hall (Finset.univ.sup m)
    have hh := ho.mono (hGanti o (Finset.le_sup (Finset.mem_univ o)))
    simpa [hm o] using hh
  obtain ⟨o,ho⟩ := hfix
  have hGc : IsCompact (G o 0) := hVcomp.of_isClosed_subset (hG o 0) fun _ h => h.1
  obtain ⟨c,hc⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (G o) (fun m => hGanti o (Nat.le_succ m)) ho hGc (hG o)
  have hallm := fun m => memG.mp (Set.mem_iInter.mp hc m)
  obtain ⟨hmc, hc0, hc1⟩ := (hallm 0).1
  refine ⟨c,o,hmc,hc0,hc1,fun i => ?_⟩
  by_contra! hn'
  have hd : 0 < α i - payoff F c o i := sub_pos.mpr hn'
  obtain ⟨m,hm⟩ := exists_nat_gt (((K:ℝ)+1)/(α i - payoff F c o i))
  have he : ε m < α i - payoff F c o i := by
    apply (div_lt_iff₀ (by positivity : 0 < (m:ℝ)+1)).2
    have h := (div_lt_iff₀ hd).mp hm
    linarith
  linarith [(hallm m).2 i]

end CakeLifo

namespace CakeLifo

section NatLayout

variable {n : ℕ}

/-- Integer cut positions read off a paint trace: a paint event with key `e.1` sits at bead
`e.1 / 2` (slot `2t` before bead `t`, slot `2t+1` after it), so the cut is `⌈e.1 / 2⌉`. -/
def bnat (L : ℕ) (l : List (Paint n)) (j : ℕ) : ℕ :=
  if j = 0 then 0 else (l[j]?.map (fun e => (e.1 + 1) / 2)).getD L

theorem bnat_le (L : ℕ) (l : List (Paint n)) (hb : ∀ e ∈ l, e.1 < 2 * L) (j : ℕ) :
    bnat L l j ≤ L := by
  by_cases hj : j = 0
  · simp [bnat, hj]
  · by_cases hJ : j < l.length
    · have := hb l[j] (List.getElem_mem hJ)
      rw [bnat, if_neg hj, List.getElem?_eq_getElem hJ]
      simp only [Option.map_some, Option.getD_some]
      omega
    · rw [bnat, if_neg hj, List.getElem?_eq_none (Nat.le_of_not_gt hJ)]
      simp

theorem bnat_mono (L : ℕ) (l : List (Paint n))
    (hl : l.Pairwise (fun e f => e.1 < f.1)) (hb : ∀ e ∈ l, e.1 < 2 * L) :
    Monotone (bnat L l) := by
  intro i j hij
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact le_rfl
  · have hj : j ≠ 0 := by omega
    by_cases hi : i = 0
    · rw [hi]; simp [bnat]
    by_cases hJ : j < l.length
    · have hI : i < l.length := by omega
      have hkey := hl.rel_get_of_lt (show (⟨i,hI⟩ : Fin l.length) < ⟨j,hJ⟩ from hij)
      have hcmp : (l[i].1 + 1) / 2 ≤ (l[j].1 + 1) / 2 :=
        Nat.div_le_div_right (Nat.add_le_add_right (Nat.le_of_lt hkey) 1)
      rw [bnat, bnat, if_neg hi, if_neg hj, List.getElem?_eq_getElem hI,
        List.getElem?_eq_getElem hJ]
      simpa only [Option.map_some, Option.getD_some] using hcmp
    · have eq : bnat L l j = L := by
        rw [bnat, if_neg hj, List.getElem?_eq_none (Nat.le_of_not_gt hJ)]
        simp
      rw [eq]
      exact bnat_le L l hb i

theorem paint_layout_nat {q : Fin n → ℕ} {a : Fin n → ℕ} {w : ℕ → Fin n}
    {L K : ℕ} (hK : 2*n-1 ≤ K) (default : Fin n)
    (ha : ∀ j, w (a j) = j)
    (hL : (stateAt q w a L).stack = []) :
    ∃ (c : Fin (K+1) → ℕ) (o : Fin K → Fin n), Monotone c ∧ c 0 = 0 ∧
      c (Fin.last K) = L ∧ (∀ j, c j ≤ L) ∧ ∀ p < L, served q (w p) p (stateAt q w a p) →
        ∃ j : Fin K, o j = w p ∧ c j.castSucc ≤ p ∧ p < c j.succ := by
  let l := trace q w a L
  have hl : l.length ≤ K := (trace_length q w a ha hL).trans hK
  have hord := trace_order q w a L
  let c (j : Fin (K+1)) := bnat L l j.val
  let o (j : Fin K) := (l[j.val]?.map Prod.snd).getD default
  have hpos : 0 < K := by have := default.isLt; omega
  refine ⟨c, o, fun i j h => bnat_mono L l hord.1 hord.2 h, by simp [c, bnat], ?_,
    fun j => bnat_le L l hord.2 j.val, ?_⟩
  · show bnat L l K = L
    rw [bnat, if_neg (Nat.ne_of_gt hpos), List.getElem?_eq_none hl]
    simp
  intro p hp hs
  let mid := trace q w a p ++ before q w a p
  obtain ⟨tail, htail, hal⟩ := trace_suffix q w a hp
  change l = mid ++ tail at htail
  have hm : lastColor mid = some (w p) := trace_served q w a ha hs
  obtain ⟨e,he⟩ : ∃ e, mid.getLast? = some e := by
    cases hk : mid.getLast? with
    | none => simp [lastColor, hk] at hm
    | some e => exact ⟨e,rfl⟩
  have hc : e.2 = w p := by simpa [lastColor, he] using hm
  let k := mid.length - 1
  have hmid : 0 < mid.length := by
    rw [List.length_pos_iff]
    intro h
    simp [h] at he
  have hk : k < mid.length := by dsimp [k]; omega
  have hks : k < K := by
    have e : l.length = mid.length + tail.length := by simp [htail]
    omega
  have hcut : l[k]? = some e := by
    rwa [htail, List.getElem?_append_left hk, ← List.getLast?_eq_getElem?]
  have hkey : e.1 ≤ 2*p := by
    have he' := List.mem_of_getElem? ((List.getLast?_eq_getElem?).symm.trans he)
    rcases List.mem_append.mp he' with h | h
    · exact ((trace_order q w a p).2 e h).le
    · exact (before_key q w a h).le
  refine ⟨⟨k,hks⟩, by simp [o, hcut, hc], ?_, ?_⟩
  · show bnat L l k ≤ p
    by_cases hk0 : k = 0
    · rw [hk0]; simp [bnat]
    · rw [bnat, if_neg hk0, hcut]
      simp only [Option.map_some, Option.getD_some]
      omega
  · have hnext : k+1 = mid.length := by dsimp [k]; omega
    show p < bnat L l (k+1)
    rw [bnat, if_neg (by omega), htail, hnext, List.getElem?_append_right le_rfl, Nat.sub_self]
    cases hhead : tail[0]? with
    | none => simpa using hp
    | some f =>
      have hkey' : 2*p < f.1 := hal f (List.mem_of_getElem? hhead)
      simp only [Option.map_some, Option.getD_some]
      omega

end NatLayout

end CakeLifo

open CakeLifo in
theorem OMA.solution : OMA.R_arxiv_1909_07141_R1.H1 := by
  intro n hn N L w hN cnt hcnt a hsum
  classical
  let d : Fin n := ⟨0, by omega⟩
  let wN : ℕ → Fin n := fun t => if h : t < L then w ⟨t, h⟩ else d
  have hwN : ∀ t (h : t < L), wN t = w ⟨t, h⟩ := fun t h => by simp [wN, h]
  let s : Fin n → Finset ℕ := fun i => (Finset.range L).filter (fun t => wN t = i)
  have hs : ∀ i, (s i).card = N := by
    intro i
    rw [← hcnt i]
    refine Finset.card_bij (fun t ht => (⟨t, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩ : Fin L))
      ?_ ?_ ?_
    · intro t ht
      have ht' := Finset.mem_filter.mp ht
      have htL := Finset.mem_range.mp ht'.1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by simpa using htL, ?_⟩
      rw [← hwN t htL]
      exact ht'.2
    · intro t₁ _ t₂ _ h
      simpa using congrArg Fin.val h
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
      refine ⟨h.val, ?_, rfl⟩
      simp only [s, Finset.mem_filter, Finset.mem_range]
      exact ⟨h.isLt, by rw [hwN h.val h.isLt]; exact hh.2⟩
  let b : Beads n N L wN :=
    { pos := fun i r => (s i).orderEmbOfFin (hs i) r
      bound := fun i r => by
        have := (s i).orderEmbOfFin_mem (hs i) r
        exact Finset.mem_range.mp (Finset.mem_filter.mp this).1
      color := fun i r => by
        have := (s i).orderEmbOfFin_mem (hs i) r
        exact (Finset.mem_filter.mp this).2
      inj := fun i => ((s i).orderEmbOfFin (hs i)).injective
      cover := fun t ht => by
        have hmem : t ∈ s (wN t) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, rfl⟩
        have hr : t ∈ Set.range ((s (wN t)).orderEmbOfFin (hs (wN t))) := by
          rw [Finset.range_orderEmbOfFin]
          exact hmem
        obtain ⟨r, hr⟩ := hr
        exact ⟨r, hr⟩ }
  obtain ⟨A, hA⟩ := exists_empty b (by omega) hN a hsum
  obtain ⟨c, o, hc, hc0, hcL, hcle, ho⟩ :=
    paint_layout_nat (K := 2*n-2+1) (by omega) d (fun i => b.color i (A i)) hA
  refine ⟨fun j => ⟨c j, Nat.lt_succ_of_le (hcle j)⟩, o, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact Fin.mk_le_mk.mpr (hc hij)
  · exact Fin.ext (by simpa using hc0)
  · exact Fin.ext (by simpa using hcL)
  intro i
  let S := retained b a A i
  have hS : S.card = a i := retained_card b A hA i
  have hsv (r : Fin N) (hr : r ∈ S) :
      ∃ j : Fin (2*n-2+1), o j = i ∧ c j.castSucc ≤ b.pos i r ∧ b.pos i r < c j.succ := by
    have hv : served a (wN (b.pos i r)) (b.pos i r) (stateAt a wN (b.arrival A) (b.pos i r)) :=
      (Finset.mem_filter.mp hr).2
    have := ho _ (b.bound i r) hv
    simpa only [b.color] using this
  let f (r : Fin N) : Fin (2*n-2+1) := if h : r ∈ S then (hsv r h).choose else ⟨0, by omega⟩
  have hf (r : Fin N) (hr : r ∈ S) :
      o (f r) = i ∧ c (f r).castSucc ≤ b.pos i r ∧ b.pos i r < c (f r).succ := by
    simpa only [f, dif_pos hr] using (hsv r hr).choose_spec
  have hpiece (j : Fin (2*n-2+1)) : (S.filter fun r => f r = j).card ≤
      (if o j = i then cnt i ⟨c j.succ, Nat.lt_succ_of_le (hcle _)⟩ -
        cnt i ⟨c j.castSucc, Nat.lt_succ_of_le (hcle _)⟩ else 0) := by
    by_cases hoj : o j = i
    · rw [if_pos hoj]
      let Thi := Finset.univ.filter fun h : Fin L => h.val < c j.succ ∧ w h = i
      let Tlo := Finset.univ.filter fun h : Fin L => h.val < c j.castSucc ∧ w h = i
      have hsub : Tlo ⊆ Thi := by
        intro h hh
        simp only [Tlo, Thi, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
        exact ⟨lt_of_lt_of_le hh.1 (hc (Fin.castSucc_le_succ j)), hh.2⟩
      have hdiff : cnt i ⟨c j.succ, Nat.lt_succ_of_le (hcle _)⟩ -
          cnt i ⟨c j.castSucc, Nat.lt_succ_of_le (hcle _)⟩ = (Thi \ Tlo).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      rw [hdiff]
      apply Finset.card_le_card_of_injOn (fun r => (⟨b.pos i r, b.bound i r⟩ : Fin L))
      · intro r hr
        have hr' := Finset.mem_filter.mp hr
        have hfr := hf r hr'.1
        rw [hr'.2] at hfr
        have hcol : w ⟨b.pos i r, b.bound i r⟩ = i := by
          rw [← hwN _ (b.bound i r)]
          exact b.color i r
        show (⟨b.pos i r, b.bound i r⟩ : Fin L) ∈ Thi \ Tlo
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfr.2.2, hcol⟩, fun hlo => ?_⟩
        exact absurd (Finset.mem_filter.mp hlo).2.1 (not_lt.mpr hfr.2.1)
      · intro r₁ _ r₂ _ h
        exact b.inj i (congrArg Fin.val h)
    · rw [if_neg hoj]
      have he : (S.filter fun r => f r = j) = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨r, hr⟩
        obtain ⟨hmr, hrj⟩ := Finset.mem_filter.mp hr
        exact hoj (hrj ▸ (hf r hmr).1)
      simp [he]
  have hfib : ∑ j, (S.filter fun r => f r = j).card = S.card :=
    (Finset.card_eq_sum_card_fiberwise (fun r _ => Finset.mem_univ (f r))).symm
  calc a i = S.card := hS.symm
    _ = ∑ j, (S.filter fun r => f r = j).card := hfib.symm
    _ ≤ _ := Finset.sum_le_sum fun j _ => hpiece j
