import OMAReductions.R_mo_510614_R1


/-!
# Minimum first letter of a longest increasing subsequence

Credit: @petepp2 for the statement. @davidNbreslauer (board #565075,
reduction R1) identified the anti-diagonal symmetry, the limiting survival
function and the passage from tails to the mean. Related work:
@seionwon (board #2300880) proved a result conditional on the Ulam mean
law, and @apullin (#185398, also #250321) treated domination separately.

Here is an independent finite stationary comparison. It uses neither the Ulam
mean law nor an asymptotic theorem on tableaux. No reduction, external proof
or pending file is imported.

* Place m auxiliary letters among the ranks. Insert successive real letters,
  each time deleting the cyclic successor; if the successor wraps to the
  minimum, add one to the score everywhere. The score profile is the wrap
  count plus the number of surviving particles below the query rank.
* On uniform ranks the survivors are stationary: incoming rank and deleted
  rank are related by a cyclic permutation. Conditional on a wrap, the
  survivors are as far right as possible, reducing future wraps. This gives
  the variance bound and a two-sided estimate on the no-wrap probability.
* Reflection turns the question into suffix avoidance. In the stationary
  model this means that the largest rank is a ghost and that no wrap occurs
  with that ghost removed. The bounds are proved even after conditioning
  on the winner, by retaining weights invariant under swaps of the others.
* The max-plus recursion splits into contributions from the two boundaries.
  Comparing their slopes with the ordinary process sandwiches the true tail
  between stationary ones with intensities on either side of sqrt(n).
  The limiting tail is exp(-t)/(1+t), and its integral gives the constant.
-/

noncomputable section

namespace CyclicLIS
open Finset OMA.S_mo_510614

abbrev Pile := Finset ℕ

def above (t : Pile) (a : ℕ) := t.filter (a < ·)

def pick (t : Pile) (a : ℕ) : ℕ :=
  if h : (above t a).Nonempty then (above t a).min' h
  else if ht : t.Nonempty then t.min' ht else a

def lap (t : Pile) (a : ℕ) : ℕ := if (above t a).Nonempty then 0 else 1

def move (s : Pile) (a : ℕ) : Pile := (insert a s).erase (pick (insert a s) a)

def turn (s : Pile) (a : ℕ) : ℕ := lap (insert a s) a

def low (s : Pile) (x : ℕ) := (s.filter (· < x)).card

variable {s t : Pile} {a b x y : ℕ}

lemma pick_mem (ha : a ∈ t) : pick t a ∈ t := by
  unfold pick
  split
  · exact (mem_filter.mp (min'_mem _ _)).1
  · rw [dif_pos (show t.Nonempty from ⟨a,ha⟩)]
    exact min'_mem _ _

lemma pick_gt (hh : (above t a).Nonempty) : a < pick t a := by
  rw [pick,dif_pos hh]
  exact (mem_filter.mp (min'_mem _ _)).2

lemma pick_le (hb : b ∈ t) (h : a < b) : pick t a ≤ b := by
  have h' : b ∈ above t a := mem_filter.mpr ⟨hb,h⟩
  rw [pick,dif_pos (show (above t a).Nonempty from ⟨b,h'⟩)]
  exact min'_le _ _ h'

lemma pick_wrap (hh : ¬(above t a).Nonempty) (hb : b ∈ t) : pick t a ≤ b := by
  rw [pick,dif_neg hh,dif_pos (show t.Nonempty from ⟨b,hb⟩)]
  exact min'_le _ _ hb

lemma pick_ne (ha : a ∈ t) (hb : b ∈ t) (h : a < b) : pick t a ≠ pick t b := by
  have hl := pick_le hb h
  have hg := pick_gt (show (above t a).Nonempty from ⟨b,mem_filter.mpr ⟨hb,h⟩⟩)
  by_cases hh : (above t b).Nonempty
  · exact ne_of_lt (hl.trans_lt (pick_gt hh))
  · exact ne_of_gt ((pick_wrap hh ha).trans_lt hg)

lemma pick_inj (t : Pile) : Set.InjOn (pick t) ↑t := by
  intro a ha b hb h
  rcases lt_trichotomy a b with h' | h' | h'
  · exact False.elim (pick_ne ha hb h' h)
  · exact h'
  · exact False.elim (pick_ne hb ha h' h.symm)

lemma pick_image (t : Pile) : t.image (pick t) = t := by
  apply eq_of_subset_of_card_le
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact pick_mem ha
  exact le_of_eq (card_image_of_injOn (pick_inj t)).symm

lemma above_sub (h : s ⊆ t) (a : ℕ) : above s a ⊆ above t a :=
  filter_subset_filter _ h

lemma pick_sub (h : s ⊆ t) (ha : a ∈ s) (hp : pick t a ∈ s) :
    pick s a = pick t a := by
  by_cases hh : (above s a).Nonempty
  · exact le_antisymm (pick_le hp (pick_gt (hh.mono (above_sub h a))))
      (pick_le (h (pick_mem ha)) (pick_gt hh))
  · have ht : ¬ (above t a).Nonempty := fun e =>
      hh ⟨pick t a, mem_filter.mpr ⟨hp,pick_gt e⟩⟩
    exact le_antisymm (pick_wrap hh hp) (pick_wrap ht (h (pick_mem ha)))

lemma move_sub (h : s ⊆ t) (a : ℕ) : move s a ⊆ move t a := by
  intro b hb
  obtain ⟨h1,h2⟩ := mem_erase.mp hb
  have hi := insert_subset_insert a h
  apply mem_erase.mpr
  refine ⟨fun e => h1 ?_,hi h2⟩
  have hp : pick (insert a t) a ∈ insert a s := e ▸ h2
  exact e.trans (pick_sub hi (mem_insert_self _ _) hp).symm

lemma turn_le (h : s ⊆ t) (a : ℕ) : turn t a ≤ turn s a := by
  unfold turn lap
  split
  · omega
  next h' =>
    rw [if_neg (show ¬(above (insert a s) a).Nonempty from fun e =>
      h' (e.mono (above_sub (insert_subset_insert a h) a)))]

lemma move_card (ha : a ∉ s) : (move s a).card = s.card := by
  rw [move,card_erase_of_mem (pick_mem (mem_insert_self _ _)),
    card_insert_of_notMem ha, Nat.add_sub_cancel]

lemma low_mono (s : Pile) (h : x ≤ y) : low s x ≤ low s y := by
  apply card_le_card
  intro i hi
  exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans_le h⟩

lemma low_sub (h : s ⊆ t) (x : ℕ) : low s x ≤ low t x :=
  card_le_card (filter_subset_filter _ h)

lemma low_add (h : Disjoint s t) (x : ℕ) : low (s ∪ t) x = low s x + low t x := by
  unfold low
  rw [filter_union,card_union_of_disjoint]
  exact h.mono (filter_subset (fun i => i < x) s) (filter_subset (fun i => i < x) t)

lemma low_bound (s : Pile) (x : ℕ) : low s x ≤ s.card := card_filter_le _ _

lemma low_all (h : ∀ i ∈ s, i < x) : low s x = s.card := by
  rw [low, filter_true_of_mem h]

lemma low_erase (hb : b ∈ s) (x : ℕ) :
    low (s.erase b) x + (if b < x then 1 else 0) = low s x := by
  have hd : Disjoint (s.erase b) {b} := by simp
  have e := low_add hd x
  rw [union_singleton,insert_erase hb] at e
  rw [e]
  have e' : low {b} x = (if b < x then 1 else 0) := by
    rw [low, filter_singleton]
    split <;> simp
  rw [e']

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

variable {s t : Pile} {a b x y : ℕ}

lemma low_insert (ha : a ∉ s) (x : ℕ) :
    low (insert a s) x = low s x + (if a < x then 1 else 0) := by
  have h := low_erase (s := insert a s) (mem_insert_self a s) x
  rwa [erase_insert ha,eq_comm] at h

lemma turn_formula (ha : a ∉ s) :
    turn s a = if low s a = s.card then 1 else 0 := by
  unfold turn lap
  split
  next hex =>
    obtain ⟨b,hb⟩ := hex
    obtain ⟨hb',hab⟩ := mem_filter.mp hb
    have hb'' := (mem_insert.mp hb').resolve_left hab.ne'
    refine (if_neg ?_).symm
    intro he
    have e := eq_of_subset_of_card_le (filter_subset (fun i : ℕ => i < a) s) he.ge
    have hh : b ∈ s.filter (· < a) := e.symm ▸ hb''
    exact (mem_filter.mp hh).2.not_gt hab
  next hn =>
    refine (if_pos (low_all ?_)).symm
    intro b hb
    have h : ¬a < b := fun hab => hn ⟨b,mem_filter.mpr ⟨mem_insert_of_mem hb,hab⟩⟩
    have h' : b ≠ a := fun h => ha (h ▸ hb)
    omega

def advance (f : ℕ → ℕ) (a w x : ℕ) : ℕ :=
  max w (max (f x) (if a < x then f a + 1 else 0))

lemma low_move (ha : a ∉ s) (x : ℕ) :
    turn s a + low (move s a) x = advance (low s) a (turn s a) x := by
  let t := insert a s
  let b := pick t a
  have hm : b ∈ t := pick_mem (mem_insert_self a s)
  have e : low (move s a) x + (if b < x then 1 else 0) =
      low s x + (if a < x then 1 else 0) :=
    (low_erase hm x).trans (low_insert ha x)
  unfold advance
  by_cases hh : (above t a).Nonempty
  · have hab : a < b := pick_gt hh
    have hl : turn s a = 0 := if_pos hh
    by_cases hax : a < x
    · by_cases hbx : b < x
      · have hb : b ∈ s := (mem_insert.mp hm).resolve_left hab.ne'
        have hc : low s a < low s x := by
          apply card_lt_card
          refine ⟨?_,?_⟩
          · intro i hi
            exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans hax⟩
          intro h
          exact hab.not_gt (mem_filter.mp (h (mem_filter.mpr ⟨hb,hbx⟩))).2
        split_ifs at e ⊢; omega
      · have hc : low s x ≤ low s a := by
          apply card_le_card
          intro j hj
          obtain ⟨hj,hjx⟩ := mem_filter.mp hj
          refine mem_filter.mpr ⟨hj,?_⟩
          by_contra! h
          have hja : j ≠ a := fun e => ha (e ▸ hj)
          exact hbx ((pick_le (t := t) (mem_insert_of_mem hj)
            (lt_of_le_of_ne h hja.symm)).trans_lt hjx)
        have hm' := low_mono s hax.le
        rw [if_pos hax, max_eq_right (by omega : low s x ≤ low s a + 1)]
        split_ifs at e ⊢; omega
    · split_ifs at e ⊢ <;> omega
  · have hl : turn s a = 1 := if_neg hh
    have ht : b ≤ a := pick_wrap hh (mem_insert_self _ _)
    by_cases hax : a < x
    · have hc : low s a = s.card := by rw [turn_formula ha] at hl;split at hl <;> omega
      have hv := low_bound s x
      have hw := low_mono s hax.le
      split_ifs at e ⊢ <;> omega
    · by_cases hbx : b < x
      · split_ifs at e ⊢; omega
      · have hc : low s x = 0 := by
          rw [low,card_eq_zero]
          apply eq_empty_of_forall_notMem
          intro j hj
          obtain ⟨hj,hjx⟩ := mem_filter.mp hj
          exact hbx ((pick_wrap hh (mem_insert_of_mem hj)).trans_lt hjx)
        split_ifs at e ⊢; omega

lemma advance_eq (ha : a ∉ s) (w x : ℕ) :
    w + turn s a + low (move s a) x =
      advance (fun i => w + low s i) a (w + turn s a) x := by
  have e := low_move ha x
  simp only [advance] at e ⊢
  split_ifs at * <;> omega

lemma low_without_min (hs : s.Nonempty) (hb : b ∈ s) (x : ℕ) :
    low (s.erase (s.min' hs)) x ≤ low (s.erase b) x := by
  have h1 := low_erase (min'_mem s hs) x
  have h2 := low_erase hb x
  have h3 := min'_le s b hb
  split_ifs at * <;> omega

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

/-- Disjoint labels for ghosts and successive arrivals. -/
structure Fresh {α : Type} (G : Finset α) (u : ℕ → α) (n : ℕ) : Prop where
  outer : ∀ i < n, u i ∉ G
  diff : ∀ i j, i < j → j < n → u i ≠ u j

def shift {α : Type} (u : ℕ → α) (j : ℕ) := fun i => u (j+i)

section
variable {α : Type} {G H : Finset α} {u : ℕ → α} {n m : ℕ}

lemma Fresh.cut (h : Fresh G u n) (hle : m ≤ n) : Fresh G u m :=
  ⟨fun i hi => h.outer i (hi.trans_le hle), fun i j hij hj => h.diff i j hij (hj.trans_le hle)⟩

lemma Fresh.sub (h : Fresh G u n) (hs : H ⊆ G) : Fresh H u n :=
  ⟨fun i hi hm => h.outer i hi (hs hm),h.diff⟩

lemma Fresh.tail [DecidableEq α] (h : Fresh G u (n+1)) :
    Fresh (insert (u 0) G) (shift u 1) n := by
  unfold shift
  refine ⟨?_,fun i j hij hj => h.diff _ _ (by omega) (by omega)⟩
  intro i hi hm
  rcases mem_insert.mp hm with he|he
  · exact h.diff 0 (1+i) (by omega) (by omega) he.symm
  · exact h.outer _ (by omega) he

lemma Fresh.rank (h : Fresh G u n) {p : α → ℕ} (hp : Function.Injective p) :
    Fresh (G.image p) (p ∘ u) n := by
  refine ⟨?_, fun i j hij hj e => h.diff i j hij hj (hp e)⟩
  intro i hi hm
  obtain ⟨b,hb,he⟩ := mem_image.mp hm
  exact h.outer _ hi (hp he ▸ hb)

end

abbrev Word := ℕ → ℕ

def state (s : Pile) (u : Word) : ℕ → Pile
  | 0 => s
  | n+1 => move (state s u n) (u n)

def wrap (s : Pile) (u : Word) : ℕ → ℕ
  | 0 => 0
  | n+1 => wrap s u n + turn (state s u n) (u n)

def line (s : Pile) (u : Word) (n x : ℕ) := wrap s u n + low (state s u n) x

variable {s t : Pile} {u : Word} {n j k N : ℕ}

lemma state_mem {x : ℕ} (hx : x ∈ state s u n) : x ∈ s ∨ ∃ i < n, u i = x := by
  induction n with
  | zero => exact Or.inl hx
  | succ n ih =>
    rcases mem_insert.mp (mem_erase.mp hx).2 with he | he
    · exact Or.inr ⟨n,by omega,he.symm⟩
    rcases ih he with h|⟨i,hi,rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨i,by omega,rfl⟩

lemma state_free (h : Fresh s u (n+1)) : u n ∉ state s u n := by
  intro hm
  rcases state_mem hm with he|⟨i,hi,he⟩
  · exact h.outer _ n.lt_succ_self he
  · exact h.diff _ _ hi n.lt_succ_self he

lemma state_card (h : Fresh s u n) : (state s u n).card = s.card := by
  induction n with
  | zero => rfl
  | succ n ih => rw [state, move_card (state_free h), ih (h.cut n.le_succ)]

lemma state_add (s : Pile) (u : Word) (j k : ℕ) :
    state s u (j+k) = state (state s u j) (shift u j) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, state, ih, state]; rfl

lemma wrap_add (s : Pile) (u : Word) (j k : ℕ) :
    wrap s u (j+k) = wrap s u j + wrap (state s u j) (shift u j) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, wrap, ih, state_add, wrap, Nat.add_assoc]; rfl

lemma fresh_add (h : Fresh s u (j+k)) : Fresh (state s u j) (shift u j) k := by
  unfold shift
  refine ⟨?_,fun i l hil hl => h.diff _ _ (by omega) (by omega)⟩
  intro i hi hm
  rcases state_mem hm with he|⟨l,hl,he⟩
  · exact h.outer _ (by omega) he
  · exact h.diff _ _ (by omega) (by omega) he

lemma state_sub (h : s ⊆ t) (u : Word) (n : ℕ) : state s u n ⊆ state t u n := by
  induction n with
  | zero => exact h
  | succ n ih => exact move_sub ih _

lemma wrap_sub (h : s ⊆ t) (u : Word) (n : ℕ) : wrap t u n ≤ wrap s u n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact Nat.add_le_add ih (turn_le (state_sub h u n) _)

lemma line_high (h : Fresh s u n) (hs : ∀ x ∈ s, x < N)
    (hu : ∀ i < n, u i < N) : line s u n N = wrap s u n + s.card := by
  rw [line,low_all, state_card h]
  intro x hx
  rcases state_mem hx with he|⟨i,hi,rfl⟩
  · exact hs x he
  · exact hu i hi

lemma line_next (h : Fresh s u (n+1)) (x : ℕ) :
    line s u (n+1) x = advance (line s u n) (u n) (wrap s u (n+1)) x :=
  advance_eq (state_free h) (wrap s u n) x

lemma advance_mono {f g : Word} {b c : ℕ} (h : ∀ x, f x ≤ g x)
    (hb : b ≤ c) (a x : ℕ) : advance f a b x ≤ advance g a c x := by
  unfold advance
  refine max_le_max hb (max_le_max (h x) ?_)
  split
  · exact Nat.add_le_add_right (h a) _
  · exact le_rfl

lemma wrap_cmp (hs : Fresh s u n) (ht : Fresh t u n)
    (hc : s.card = t.card) (hl : ∀ x, low s x ≤ low t x) :
    wrap s u n ≤ wrap t u n ∧ ∀ x, line s u n x ≤ line t u n x := by
  induction n with
  | zero => exact ⟨le_rfl,fun x => Nat.add_le_add_left (hl x) _⟩
  | succ n ih =>
    have es := hs.cut n.le_succ
    have et := ht.cut n.le_succ
    obtain ⟨hw,hL⟩ := ih es et
    have hb : wrap s u (n+1) ≤ wrap t u (n+1) := by
      have hv := hL (u n)
      unfold line at hv
      have hb := low_bound (state t u n) (u n)
      rw [state_card et] at hb
      simp only [wrap,turn_formula (state_free hs),turn_formula (state_free ht),
        state_card es,state_card et,hc]
      split_ifs <;> omega
    refine ⟨hb, fun x => ?_⟩
    rw [line_next hs,line_next ht]
    exact advance_mono hL hb _ _

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

/-- The max-plus evolution started with f and left boundary w. -/
def flow (f u w : Word) : ℕ → Word
  | 0 => f
  | n+1 => advance (flow f u w n) (u n) (w (n+1))

def plain (u : Word) (n : ℕ) := flow 0 u 0 n
def horiz (s : Pile) (u : Word) (n : ℕ) := flow (low s) u 0 n
def vert (s : Pile) (u : Word) (n : ℕ) := flow 0 u (wrap s u) n

/-- A single-crossing gradient comparison. -/
def Slower (f g : Word) := ∀ x y, x ≤ y → f y + g x ≤ f x + g y

variable {s t : Pile} {f g u w v : Word} {j k n N : ℕ}

lemma adv_inc (hf : Monotone f) (a b : ℕ) : Monotone (advance f a b) := by
  intro x y h
  unfold advance
  refine max_le_max le_rfl (max_le_max (hf h) ?_)
  split_ifs <;> omega

lemma flow_inc (hf : Monotone f) (u w : Word) (n : ℕ) : Monotone (flow f u w n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact adv_inc ih _ _

lemma flow_le (hf : ∀ x, f x ≤ g x) (hw : ∀ i, w i ≤ v i) (u : Word) (n x : ℕ) :
    flow f u w n x ≤ flow g u v n x := by
  induction n generalizing x with
  | zero => exact hf x
  | succ n ih => exact advance_mono ih (hw _) _ _

lemma adv_slower (hf : Monotone f) (hg : Monotone g) (he : Slower f g)
    (a b : ℕ) : Slower (advance f a b) (advance g a 0) := by
  intro x y h
  have e := he x y h
  have h1 := hg h
  have h2 := hf h
  unfold advance
  simp only [Nat.zero_max]
  by_cases hx : a < x
  · simp only [if_pos hx, if_pos (hx.trans_le h)]
    have h3 := he _ _ hx.le
    have h4 := he _ _ (hx.trans_le h).le
    omega
  · simp only [if_neg hx]
    by_cases hy : a < y
    · simp only [if_pos hy]
      have h3 := he _ _ (le_of_not_gt hx)
      omega
    · simp only [if_neg hy]
      omega

lemma flow_slower (hf : Monotone f) (hg : Monotone g) (he : Slower f g)
    (u w : Word) (n : ℕ) : Slower (flow f u w n) (flow g u 0 n) := by
  induction n with
  | zero => exact he
  | succ n ih => exact adv_slower (flow_inc hf _ _ _) (flow_inc hg _ _ _) ih _ _

lemma vert_slower (s : Pile) (u : Word) (n : ℕ) : Slower (vert s u n) (plain u n) :=
  flow_slower monotone_const monotone_const (fun _ _ _ => le_rfl) _ _ _

lemma horiz_faster (s : Pile) (u : Word) (n : ℕ) : Slower (plain u n) (horiz s u n) :=
  flow_slower monotone_const (fun _ _ h => low_mono s h)
    (fun _ _ h => Nat.add_le_add_left (low_mono s h) _) _ _ _

lemma split_line (h : Fresh s u n) (x : ℕ) :
    line s u n x = max (horiz s u n x) (vert s u n x) := by
  unfold horiz vert
  induction n generalizing x with
  | zero => simp [flow,line,state,wrap]
  | succ n ih =>
    rw [line_next h,flow,flow]
    have hi := ih (h.cut n.le_succ)
    simp only [advance,hi, Pi.zero_apply, Nat.zero_max]
    split <;> omega

lemma line_inc (_h : Fresh s u n) : Monotone (line s u n) := by
  intro x y hxy
  unfold line
  exact Nat.add_le_add_left (low_mono _ hxy) _

lemma line_time (h : Fresh s u n) (hj : j ≤ n) (x : ℕ) :
    line s u j x ≤ line s u n x := by
  induction n with
  | zero => cases Nat.eq_zero_of_le_zero hj; exact le_rfl
  | succ n ih =>
    rcases hj.eq_or_lt with h' | h'
    · rw [h']
    rw [line_next h]
    exact (ih (h.cut n.le_succ) (by omega)).trans
      (le_max_of_le_right (le_max_left _ _))

lemma horiz_le (hs : s ⊆ t) (ht : Fresh t u n) (x : ℕ) :
    horiz s u n x ≤ line t u n x := by
  rw [split_line ht]
  exact le_max_of_le_left (flow_le (low_sub hs) (fun _ => le_rfl) _ _ _)

lemma vert_le (hs : s ⊆ t) (ht : Fresh s u n) (x : ℕ) :
    vert t u n x ≤ line s u n x := by
  rw [split_line ht]
  exact le_max_of_le_right (flow_le (fun _ => le_rfl) (wrap_sub hs u) _ _ _)

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

/-- No nonempty chain ending in this suffix reaches the given level. -/
def Miss (f u : Word) (k M : ℕ) : Prop :=
  ∀ i < k, flow f u 0 i (u i) + 1 < M

variable {s t : Pile} {f g u : Word} {j k n N b : ℕ}

lemma flow_floor (f u : Word) (i x : ℕ) : f x ≤ flow f u 0 i x := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (le_max_of_le_right (le_max_left _ _))

lemma flow_bias (f u : Word) (c i x : ℕ) :
    flow (fun x => c + f x) u 0 i x = c + flow f u 0 i x := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    simp only [flow, advance, ih,Pi.zero_apply,Nat.zero_max]
    split <;> omega

lemma Miss.bias (f u : Word) (k M c : ℕ) :
    Miss (fun x => c + f x) u k (c+M) ↔ Miss f u k M := by
  simp only [Miss,flow_bias,Nat.add_assoc,Nat.add_lt_add_iff_left]

lemma flow_loc (h : ∀ i < k, u i < b) (hf : ∀ x < b, f x = g x) :
    ∀ x < b, flow f u 0 k x = flow g u 0 k x := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    intro x hx
    have H := ih (fun i hi => h i (by omega))
    simp only [flow,advance,H x hx,H _ (h k k.lt_succ_self)]

lemma wrap_eq_flow (h : Fresh s u n) (hw : wrap s u n = 0) (x : ℕ) :
    flow (low s) u 0 n x = low (state s u n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [wrap] at hw
    have ht : turn (state s u n) (u n) = 0 := by omega
    have hm := low_move (state_free h) x
    rw [ht, Nat.zero_add] at hm
    have hi := ih (h.cut n.le_succ) (by omega)
    simp only [flow,state,funext hi,Pi.zero_apply,hm]

lemma wrap_iff (h : Fresh s u n) :
    wrap s u n = 0 ↔ ∀ i < n, flow (low s) u 0 i (u i) < s.card := by
  induction n with
  | zero => simp [wrap]
  | succ n ih =>
    have h' := h.cut n.le_succ
    rw [wrap,Nat.add_eq_zero_iff,Nat.forall_lt_succ_right,ih h']
    refine and_congr_right_iff.mpr ?_
    intro hW
    have h0 := (ih h').mpr hW
    rw [wrap_eq_flow h' h0,turn_formula (state_free h),state_card h']
    have hb := low_bound (state s u n) (u n)
    rw [state_card h'] at hb
    split <;> omega

lemma miss_iff (h : Fresh s u k) (hb : b ∈ s) (hmax : ∀ x ∈ s, x ≤ b) :
    Miss (low s) u k s.card ↔ (∀ i < k, u i < b) ∧ wrap (s.erase b) u k = 0 := by
  have he := h.sub (erase_subset b s)
  rw [wrap_iff he]
  have hloc (ha : ∀ i < k, u i < b) (i : ℕ) (hi : i < k) :
      flow (low s) u 0 i (u i) = flow (low (s.erase b)) u 0 i (u i) := by
    apply flow_loc (fun j hj => ha j (hj.trans hi)) _ _ (ha i hi)
    intro x hx
    simpa only [if_neg (not_lt.mpr hx.le),Nat.add_zero] using (low_erase hb x).symm
  have hc : s.card = (s.erase b).card + 1 := by
    rw [card_erase_of_mem hb]
    have := card_pos.mpr (show s.Nonempty from ⟨b,hb⟩)
    omega
  constructor
  · intro hm
    have ha (i : ℕ) (hi : i < k) : u i < b := by
      by_contra! hn
      have e : u i ≠ b := fun e => h.outer i hi (e ▸ hb)
      have hv := flow_floor (low s) u i (u i)
      rw [low_all (fun x hx => (hmax x hx).trans_lt (by omega : b < u i))] at hv
      have := hm i hi
      omega
    refine ⟨ha,fun i hi => ?_⟩
    have := hm i hi
    rw [hloc ha i hi] at this
    omega
  · rintro ⟨ha,hb'⟩ i hi
    rw [hloc ha i hi]
    have := hb' i hi
    omega

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

variable {s t : Pile} {f g q u : Word} {j k n N A B C : ℕ}

lemma flow_env (hf : ∀ x ≤ N, f x + A ≤ max (g x + B) (q x + C))
    (hu : ∀ i < n, u i < N) (x : ℕ) (hx : x ≤ N) :
    flow f u 0 n x + A ≤ max (flow g u 0 n x + B) (flow q u 0 n x + C) := by
  induction n generalizing x with
  | zero => exact hf _ hx
  | succ n ih =>
    have H := ih (fun i h => hu i (by omega))
    have h1 := H x hx
    have h2 := H _ (hu n (by omega)).le
    simp only [flow,advance,Pi.zero_apply,Nat.zero_max]
    split <;> omega

lemma flow_line (hs : Fresh s u (j+n)) (x : ℕ) :
    flow (line s u j) (shift u j) 0 n x ≤ line s u (j+n) x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih =>
    rw [← Nat.add_assoc] at hs ⊢
    rw [line_next hs,flow]
    exact advance_mono (ih (hs.cut (by omega))) (Nat.zero_le _) _ _

lemma flow_plain (u : Word) (j n : ℕ) :
    flow (plain u j) (shift u j) 0 n = plain u (j+n) := by
  unfold plain
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,flow,ih,flow]; rfl

/-- The boundary event from the suffix of k arrivals with j preceding arrivals. -/
def Late (u : Word) (j k N : ℕ) :=
  Miss (plain u j) (shift u j) k (plain u j N)

/-- Stationary version, defined from the surviving particles alone. -/
def Quiet (s : Pile) (u : Word) (j k : ℕ) :=
  Miss (low (state s u j)) (shift u j) k (state s u j).card

lemma quiet_iff (hs : Fresh s u j) (hsN : ∀ x ∈ s, x < N) (hu : ∀ i < j, u i < N)
    (k : ℕ) :
    Quiet s u j k ↔ Miss (line s u j) (shift u j) k (line s u j N) := by
  rw [line_high hs hsN hu, Quiet, state_card hs]
  exact (Miss.bias (low (state s u j)) _ _ _ _).symm

lemma lower_cmp (hs : s ⊆ t) (ht : Fresh t u (j+k))
    (hsN : ∀ x ∈ s, x < N) (hu : ∀ i < j+k, u i < N)
    (hgap : line t u j N < line s u j N) :
    Quiet s u j k → Late u j k N := by
  have ht' := ht.cut (by omega : j ≤ j+k)
  have hs' := ht'.sub hs
  have eq : line s u j N = vert s u j N := by
    have hl := horiz_le hs ht' N
    rw [split_line hs' N] at hgap ⊢
    omega
  have env (x : ℕ) (hx : x ≤ N) :
      plain u j x + line s u j N ≤
      max (line s u j x + plain u j N) (line s u j x + plain u j N) := by
    have h := vert_slower s u j x N hx
    have hV : vert s u j x ≤ line s u j x := vert_le (s := s) (t := s) (Subset.refl _) hs' _
    omega
  rw [quiet_iff hs' hsN (fun i hi => hu i (by omega))]
  intro hm i hi
  have hu' (l : ℕ) (hl : l < k) : shift u j l < N := hu _ (by omega)
  have h := flow_env env (fun l hl => hu' l (hl.trans hi)) _ (hu' i hi).le
  have hw := hm i hi
  omega

lemma upper_cmp (hs : s ⊆ t) (ht : Fresh t u (j+k))
    (htN : ∀ x ∈ t, x < N) (hu : ∀ i < j+k, u i < N)
    (hgap : line s u (j+k) N < line t u j N) :
    Late u j k N → Quiet t u j k := by
  have ht' := ht.cut (by omega : j ≤ j+k)
  have hs' := ht'.sub hs
  have env (x : ℕ) (hx : x ≤ N) :
      line t u j x + plain u j N ≤
      max (line s u j x + plain u j N) (plain u j x + line t u j N) := by
    have h := horiz_faster t u j x N hx
    have hV := vert_le hs hs' x
    have hH := horiz_le (s := t) (t := t) (Subset.refl _) ht' N
    rw [split_line ht' x]
    omega
  rw [quiet_iff ht' htN (fun i hi => hu i (by omega))]
  intro hm i hi
  have hu' (l : ℕ) (hl : l < k) : shift u j l < N := hu _ (by omega)
  have h := flow_env env (fun l hl => hu' l (hl.trans hi)) _ (hu' i hi).le
  have hw := hm i hi
  have hsi := (ht.sub hs).cut (by omega : j+i ≤ j+k)
  have hbo : flow (line s u j) (shift u j) 0 i (shift u j i) + 1 ≤ line s u (j+k) N := by
    refine le_trans ?_ (line_time (ht.sub hs) (by omega : j+i+1 ≤ j+k) N)
    rw [line_next ((ht.sub hs).cut (by omega : j+i+1 ≤ j+k))]
    refine le_max_of_le_right (le_max_of_le_right ?_)
    rw [if_pos (show u (j+i) < N from hu' i hi)]
    exact Nat.add_le_add_right (flow_line hsi _) _
  omega

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

open scoped BigOperators

variable {α : Type} {u : ℕ → α} {G T : Finset α} {a b : α} {n j k : ℕ}

/-- Truncate outside the observations, so only observed labels matter. -/
def obs (q : α → ℕ) (u : ℕ → α) (n : ℕ) : Word := fun i => if i < n then q (u i) else 0

lemma obs_shift (q : α → ℕ) (u : ℕ → α) (j k : ℕ) :
    shift (obs q u (j+k)) j = obs q (shift u j) k := by
  ext i
  simp [shift,obs]

lemma shift_shift (u : ℕ → α) (j k : ℕ) :
    shift (shift u j) k = shift u (j+k) := by
  funext i
  simp [shift, add_assoc]

lemma obs_fresh (h : Fresh G u n) {q : α → ℕ} (hq : Function.Injective q) :
    Fresh (G.image q) (obs q u n) n := by
  have ha := h.rank hq
  refine ⟨?_,?_⟩
  · intro i hi
    simpa only [obs,Function.comp_apply, if_pos hi] using ha.outer i hi
  · intro i j hij hj
    simpa only [obs,Function.comp_apply, if_pos hj,if_pos (hij.trans hj)] using ha.diff i j hij hj

variable [DecidableEq α]

lemma swap_mem (ha : a ∈ T) (hb : b ∈ T) (x : α) (hx : x ∈ T) :
    Equiv.swap a b x ∈ T := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

lemma swap_image (ha : a ∈ T) (hb : b ∈ T) (q : α → ℕ) :
    T.image (q ∘ Equiv.swap a b) = T.image q := by
  rw [image_comp]
  have he : T.image (Equiv.swap a b) = T := by
    refine eq_of_subset_of_card_le ?_ (card_image_of_injective T (Equiv.swap a b).injective).ge
    exact image_subset_iff.mpr (swap_mem ha hb)
  rw [he]

lemma swap_erase (ha : a ∉ G) (hb : b ∈ insert a G) {q : α → ℕ} (hq : Function.Injective q) :
    G.image (q ∘ Equiv.swap a b) = ((insert a G).image q).erase (q b) := by
  have he := image_erase (hq.comp (Equiv.swap a b).injective) (insert a G) a
  rw [erase_insert ha,swap_image (mem_insert_self _ _) hb,Function.comp_apply,
    Equiv.swap_apply_left] at he
  exact he

lemma swap_obs (h : Fresh T u n) (ha : a ∈ T) (hb : b ∈ T) (q : α → ℕ) :
    obs (q ∘ Equiv.swap a b) u n = obs q u n := by
  funext i
  unfold obs
  split
  next hi =>
    have h1 : u i ≠ a := fun e => h.outer i hi (e ▸ ha)
    have h2 : u i ≠ b := fun e => h.outer i hi (e ▸ hb)
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
  · rfl

/-- A finite average over random relabellings. -/
def avg [Fintype α] (p : α → ℕ) (F : (α → ℕ) → ℝ) : ℝ :=
  𝔼 σ : Equiv.Perm α, F (p ∘ σ)

variable [Fintype α] {p : α → ℕ} {F H : (α → ℕ) → ℝ}

lemma avg_congr (hp : Function.Injective p)
    (h : ∀ q, Function.Injective q → F q = H q) : avg p F = avg p H :=
  expect_congr rfl (fun σ _ => h _ (hp.comp σ.injective))

lemma avg_le (hp : Function.Injective p)
    (h : ∀ q, Function.Injective q → F q ≤ H q) : avg p F ≤ avg p H :=
  expect_le_expect (fun σ _ => h _ (hp.comp σ.injective))

lemma avg_const (p : α → ℕ) (c : ℝ) : avg p (fun _ => c) = c :=
  Fintype.expect_const c

lemma avg_add (p : α → ℕ) (F H : (α → ℕ) → ℝ) :
    avg p (fun q => F q + H q) = avg p F + avg p H :=
  expect_add_distrib _ _ _

lemma avg_sub (p : α → ℕ) (F H : (α → ℕ) → ℝ) :
    avg p (fun q => F q - H q) = avg p F - avg p H :=
  expect_sub_distrib _ _ _

lemma avg_smul (p : α → ℕ) (F : (α → ℕ) → ℝ) (c : ℝ) :
    avg p (fun q => c * F q) = c * avg p F :=
  (mul_expect _ _ c).symm

lemma avg_swap (p : α → ℕ) (F : (α → ℕ) → ℝ) (τ : Equiv.Perm α) :
    avg p (fun q => F (q ∘ τ)) = avg p F :=
  Fintype.expect_equiv (Equiv.mulRight τ) _ _ (fun _ => rfl)

lemma avg_blend (p : α → ℕ) (F : (α → ℕ) → ℝ) (ha : a ∈ T) :
    avg p F = avg p (fun q => 𝔼 b ∈ T, F (q ∘ Equiv.swap a b)) := by
  symm
  unfold avg
  rw [expect_comm]
  have hne : T.Nonempty := ⟨a,ha⟩
  exact (expect_congr (s := T) rfl (fun b _ => avg_swap p F (Equiv.swap a b))).trans
    (expect_const hne _)

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

open scoped BigOperators

def dropMin (t : Pile) : Pile := if h : t.Nonempty then t.erase (t.min' h) else ∅

def rate (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

lemma rate_pos (m : ℕ) : 0 < rate m := by unfold rate; positivity

lemma rate_le (m : ℕ) : rate m ≤ 1 := by
  unfold rate
  exact div_le_self zero_le_one (le_add_of_nonneg_left (by positivity))

lemma lap_step {t : Pile} (ht : t.Nonempty) (f : Pile → ℕ → ℝ) :
    (𝔼 a ∈ t, f (move (t.erase a) a) (turn (t.erase a) a)) =
      (𝔼 a ∈ t, f (t.erase a) 0) + (f (dropMin t) 1 - f (dropMin t) 0) / t.card := by
  let b := t.max' ht
  have hb : b ∈ t := max'_mem _ _
  have hh : ¬ (above t b).Nonempty := by
    rintro ⟨x,hx⟩
    obtain ⟨hx,h⟩ := mem_filter.mp hx
    exact (le_max' t x hx).not_gt h
  have hi : 𝔼 a ∈ t, f (t.erase (pick t a)) 0 = 𝔼 a ∈ t, f (t.erase a) 0 := by
    have e := expect_image (f := fun a => f (t.erase a) 0) (pick_inj t)
    rw [pick_image] at e
    exact e.symm
  rw [← hi,← sub_eq_iff_eq_add',← expect_sub_distrib,expect_eq_sum_div_card]
  congr 1
  rw [sum_eq_single_of_mem b hb]
  · simp only [move,turn,insert_erase hb,pick,lap,dif_neg hh,if_neg hh,dif_pos ht,dropMin]
  intro a ha hne
  have e : (above t a).Nonempty :=
    ⟨b,mem_filter.mpr ⟨hb,lt_of_le_of_ne (le_max' t _ ha) hne⟩⟩
  simp only [move,turn,insert_erase ha,lap,if_pos e,sub_self]

variable {α : Type} [DecidableEq α] {T G : Finset α} {u : ℕ → α} {a : α} {n : ℕ}

/-- A nonnegative weight invariant under swaps on a specified active set. -/
def Still (T : Finset α) (w : (α → ℕ) → ℝ) :=
  (∀ q, 0 ≤ w q) ∧ ∀ a ∈ T, ∀ b ∈ T, ∀ q, w (q ∘ Equiv.swap a b) = w q

lemma still_one (T : Finset α) : Still T (fun _ => 1) := ⟨fun _ => zero_le_one, by intros; rfl⟩

variable [Fintype α] {p : α → ℕ} {w : (α → ℕ) → ℝ}

lemma blend_step (hp : Function.Injective p) (hw : Still T w) (ha : a ∉ G)
    (hs : insert a G ⊆ T) (h : Fresh (insert a G) u n) (f : Pile → ℕ → Word → ℝ) :
    avg p (fun q => w q * f (G.image q) (q a) (obs q u n)) =
    avg p (fun q => w q * (𝔼 r ∈ (insert a G).image q,
      f (((insert a G).image q).erase r) r (obs q u n))) := by
  rw [avg_blend p _ (mem_insert_self a G)]
  apply avg_congr hp
  intro q hq
  rw [expect_image hq.injOn,mul_expect]
  apply expect_congr rfl
  intro b hb
  rw [hw.2 a (hs (mem_insert_self _ _)) b (hs hb),swap_erase ha hb hq,
    swap_obs h (mem_insert_self _ _) hb,Function.comp_apply, Equiv.swap_apply_left]

lemma cyclic_step (hp : Function.Injective p) (hw : Still T w) (ha : a ∉ G)
    (hs : insert a G ⊆ T) (h : Fresh (insert a G) u n) (f : Pile → ℕ → Word → ℝ) :
    avg p (fun q => w q * f (move (G.image q) (q a)) (turn (G.image q) (q a)) (obs q u n)) =
    avg p (fun q => w q * f (G.image q) 0 (obs q u n)) +
      rate G.card * avg p (fun q => w q *
        (f (dropMin ((insert a G).image q)) 1 (obs q u n) -
          f (dropMin ((insert a G).image q)) 0 (obs q u n))) := by
  rw [blend_step hp hw ha hs h (fun s a u => f (move s a) (turn s a) u),
      blend_step hp hw ha hs h (fun s _ u => f s 0 u),← avg_smul,← avg_add]
  apply avg_congr hp
  intro q hq
  have hne : ((insert a G).image q).Nonempty := (insert_nonempty _ _).image _
  have H := lap_step hne (fun s r => f s r (obs q u n))
  rw [H,card_image_of_injective _ hq,card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,rate]
  ring

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

variable {α : Type} [DecidableEq α] {G T : Finset α} {q : α → ℕ} {u : ℕ → α} {n j k : ℕ}

def turns (G : Finset α) (u : ℕ → α) (n : ℕ) (q : α → ℕ) :=
  wrap (G.image q) (obs q u n) n

def extra (G : Finset α) (u : ℕ → α) (n : ℕ) (q : α → ℕ) :=
  wrap (dropMin ((insert (u 0) G).image q)) (obs q (shift u 1) n) n

lemma extra_bounds (h : Fresh G u (n+1)) (hq : Function.Injective q) :
    turns (insert (u 0) G) (shift u 1) n q ≤ extra G u n q ∧
      extra G u n q ≤ turns G (shift u 1) n q := by
  let S := (insert (u 0) G).image q
  have hb : q (u 0) ∈ S := mem_image_of_mem _ (mem_insert_self _ _)
  have hs : S.Nonempty := ⟨_,hb⟩
  have hf := obs_fresh h.tail hq
  have he : S.erase (q (u 0)) = G.image q := by
    rw [← image_erase hq, erase_insert (h.outer 0 (by omega))]
  unfold extra turns
  rw [dropMin,dif_pos hs]
  refine ⟨wrap_sub (erase_subset _ _) _ _,?_⟩
  rw [← he]
  refine (wrap_cmp (hf.sub (erase_subset (S.min' hs) S))
    (hf.sub (erase_subset _ S)) ?_ (low_without_min hs hb)).1
  rw [card_erase_of_mem hb,card_erase_of_mem (min'_mem _ _)]

omit [DecidableEq α] in
lemma turns_next (G : Finset α) (u : ℕ → α) (n : ℕ) (q : α → ℕ) :
    turns G u (n+1) q = turn (G.image q) (q (u 0)) +
      wrap (move (G.image q) (q (u 0))) (obs q (shift u 1) n) n := by
  unfold turns
  rw [Nat.add_comm n 1,wrap_add,obs_shift]
  simp [wrap,state,obs]

variable [Fintype α] {p : α → ℕ} {w : (α → ℕ) → ℝ}

/-- A wrap at the first arrival leaves the largest possible m survivors.
Thus it can only decrease the number of future wraps (extra_bounds). -/
lemma turns_step (hp : Function.Injective p) (hw : Still T w) (h : Fresh G u (n+1))
    (hs : insert (u 0) G ⊆ T) (φ : ℕ → ℝ) :
    avg p (fun q => w q * φ (turns G u (n+1) q)) =
    avg p (fun q => w q * φ (turns G (shift u 1) n q)) +
      rate G.card * avg p (fun q => w q *
        (φ (1 + extra G u n q) - φ (extra G u n q))) := by
  have H := cyclic_step hp hw (h.outer 0 (by omega)) hs h.tail (fun s b v => φ (b + wrap s v n))
  simp only [turns_next]
  simpa only [extra,turns,Nat.zero_add] using H

lemma turns_plain (hp : Function.Injective p) (h : Fresh G u (n+1)) (φ : ℕ → ℝ) :
    avg p (fun q => φ (turns G u (n+1) q)) =
    avg p (fun q => φ (turns G (shift u 1) n q)) +
      rate G.card * avg p (fun q => φ (1 + extra G u n q) - φ (extra G u n q)) := by
  simpa only [one_mul] using turns_step hp (still_one _) h (Subset.refl _) φ

lemma turns_mean (hp : Function.Injective p) (h : Fresh G u n) :
    avg p (fun q => (turns G u n q : ℝ)) = n * rate G.card := by
  induction n generalizing u with
  | zero => simp [turns,wrap,avg_const]
  | succ n ih =>
    have ht := h.tail.sub (subset_insert _ _)
    have H := turns_plain hp h (fun i => (i : ℝ))
    simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right,avg_const] at H
    rw [H,ih ht]
    push_cast
    ring

lemma turns_sq (hp : Function.Injective p) (h : Fresh G u n) :
    avg p (fun q => (turns G u n q : ℝ)^2) ≤ n * rate G.card + (n * rate G.card)^2 := by
  induction n generalizing u with
  | zero => simp [turns,wrap,avg_const]
  | succ n ih =>
    have ht := h.tail.sub (subset_insert _ _)
    have H := turns_plain hp h (fun i => (i : ℝ)^2)
    have hD : avg p (fun q => ((1 + extra G u n q : ℕ) : ℝ)^2 - (extra G u n q : ℝ)^2) ≤
        1 + 2 * ((n : ℝ) * rate G.card) := by
      rw [← turns_mean hp ht,← avg_smul]
      nth_rw 1 [← avg_const p 1]
      rw [← avg_add]
      apply avg_le hp
      intro q hq
      have hb : (extra G u n q : ℝ) ≤ turns G (shift u 1) n q :=
        Nat.cast_le.mpr (extra_bounds h hq).2
      push_cast
      linarith
    rw [H]
    refine (add_le_add (ih ht) (mul_le_mul_of_nonneg_left hD (rate_pos _).le)).trans ?_
    push_cast
    nlinarith [sq_nonneg (rate G.card)]

def meanT (m n : ℕ) : ℝ := n * rate m

lemma turns_var (hp : Function.Injective p) (h : Fresh G u n) :
    avg p (fun q => ((turns G u n q : ℝ) - meanT G.card n)^2) ≤ meanT G.card n := by
  have h2 := turns_sq hp h
  have hm := turns_mean hp h
  simp_rw [show ∀ x c : ℝ, (x-c)^2 = x^2 - 2*c*x + c^2 by intros; ring]
  rw [avg_add,avg_sub,avg_const,avg_smul,hm,meanT]
  linarith

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

def mark (p : Prop) : ℝ := by classical exact if p then 1 else 0

lemma mark_yes {p : Prop} (h : p) : mark p = 1 := by simp [mark,h]
lemma mark_no {p : Prop} (h : ¬p) : mark p = 0 := by simp [mark,h]
lemma mark_nonneg (p : Prop) : 0 ≤ mark p := by unfold mark; split <;> norm_num
lemma mark_one (p : Prop) : mark p ≤ 1 := by unfold mark; split <;> norm_num
lemma mark_mono {p q : Prop} (h : p → q) : mark p ≤ mark q := by
  by_cases hp : p
  · rw [mark_yes hp,mark_yes (h hp)]
  · rw [mark_no hp]; exact mark_nonneg _

def up (m k : ℕ) := (1 - rate m)^k
def down (m k : ℕ) := 1 - (1 + rate m) * (1 - up (m+1) k)

lemma up_next (m k : ℕ) : up m (k+1) = (1-rate m) * up m k := by
  rw [up,pow_succ',up]

lemma down_next (m k : ℕ) : down m (k+1) = down m k - rate m * up (m+1) k := by
  have h : (1 + rate m) * rate (m+1) = rate m := by
    unfold rate
    push_cast
    field_simp
  rw [down,down,up_next]
  linear_combination -up (m+1) k * h

variable {α : Type} [DecidableEq α] [Fintype α]
  {p : α → ℕ} {w : (α → ℕ) → ℝ} {G T : Finset α} {u : ℕ → α} {n : ℕ}

def survive (p : α → ℕ) (w : (α → ℕ) → ℝ) (G : Finset α) (u : ℕ → α) (n : ℕ) :=
  avg p (fun q => w q * mark (turns G u n q = 0))

lemma surv_step (hp : Function.Injective p) (hw : Still T w) (h : Fresh G u (n+1))
    (hs : insert (u 0) G ⊆ T) :
    survive p w G (shift u 1) n - rate G.card * survive p w (insert (u 0) G) (shift u 1) n ≤
      survive p w G u (n+1) ∧
    survive p w G u (n+1) ≤ (1 - rate G.card) * survive p w G (shift u 1) n := by
  let v := shift u 1
  let D := avg p (fun q => w q * mark (extra G u n q = 0))
  have he : survive p w G u (n+1) = survive p w G v n - rate G.card * D := by
    have H := turns_step hp hw h hs (fun i => mark (i = 0))
    rw [survive,H]
    simp only [show ∀ i : ℕ, mark (1+i = 0) = 0 from fun _ => mark_no (by omega),zero_sub,mul_neg]
    rw [show (fun q => -(w q * mark (extra G u n q = 0))) =
        (fun q => (-1 : ℝ) * (w q * mark (extra G u n q = 0))) by ext; ring,avg_smul]
    change survive p w G v n + rate G.card * (-1 * D) = _
    ring
  have hD₁ : survive p w G v n ≤ D := by
    apply avg_le hp
    intro q hq
    exact mul_le_mul_of_nonneg_left (mark_mono (fun e =>
      Nat.eq_zero_of_le_zero ((extra_bounds h hq).2.trans e.le))) (hw.1 q)
  have hD₂ : D ≤ survive p w (insert (u 0) G) v n := by
    apply avg_le hp
    intro q hq
    exact mul_le_mul_of_nonneg_left (mark_mono (fun e =>
      Nat.eq_zero_of_le_zero ((extra_bounds h hq).1.trans e.le))) (hw.1 q)
  rw [he]
  refine ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left hD₂ (rate_pos _).le) _,?_⟩
  rw [sub_mul,one_mul]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left hD₁ (rate_pos _).le) _

lemma surv_bounds (hp : Function.Injective p) (hw : Still T w) (h : Fresh G u n)
    (hs : G ⊆ T) (hu : ∀ i < n, u i ∈ T) :
    down G.card n * avg p w ≤ survive p w G u n ∧
      survive p w G u n ≤ up G.card n * avg p w := by
  induction n generalizing u G with
  | zero => simp [survive,turns,wrap,mark_yes,down,up]
  | succ n ih =>
    have hs' : insert (u 0) G ⊆ T := insert_subset (hu 0 (by omega)) hs
    have hu' (i : ℕ) (hi : i < n) : shift u 1 i ∈ T := hu _ (by omega)
    have ⟨h₁,h₂⟩ := surv_step hp hw h hs'
    have ⟨h₃,h₄⟩ := ih (h.tail.sub (subset_insert _ _)) hs hu'
    have h₅ := (ih h.tail hs' hu').2
    rw [card_insert_of_notMem (h.outer 0 (by omega))] at h₅
    rw [down_next,up_next,sub_mul,mul_assoc,mul_assoc]
    exact ⟨(sub_le_sub h₃ (mul_le_mul_of_nonneg_left h₅ (rate_pos _).le)).trans h₁,
      h₂.trans (mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr (rate_le _)))⟩

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

variable {α : Type} [DecidableEq α] [Fintype α] {G : Finset α} {p : α → ℕ}
  {u : ℕ → α} {n j k : ℕ}

/-- The evolution preserves the joint law of the set and all still unobserved labels. -/
lemma stationary (hp : Function.Injective p) (h : Fresh G u (j+k)) (f : Pile → Word → ℝ) :
    avg p (fun q => f (state (G.image q) (obs q u (j+k)) j)
      (shift (obs q u (j+k)) j)) =
    avg p (fun q => f (G.image q) (obs q (shift u j) k)) := by
  induction j generalizing u with
  | zero =>
    have hE (α : Type) (v : ℕ → α) : shift v 0 = v := by ext; simp [shift]
    simp only [hE,zero_add,state]
  | succ j ih =>
    rw [show j+1+k = j+k+1 by omega] at h
    have ht := h.tail.sub (subset_insert _ _)
    have H := cyclic_step hp (still_one _) (h.outer 0 (by omega)) (Subset.refl _) h.tail
      (fun s _ v => f (state s v j) (shift v j))
    simp only [one_mul,sub_self,avg_const,mul_zero,add_zero] at H
    rw [ih ht] at H
    have hE (q : α → ℕ) : state (G.image q) (obs q u (j+1+k)) (j+1) =
        state (move (G.image q) (q (u 0))) (obs q (shift u 1) (j+k)) j := by
      rw [show j+1+k = 1+(j+k) by omega, Nat.add_comm j 1, state_add, obs_shift]
      simp [state,obs]
    have hS (q : α → ℕ) : shift (obs q u (j+1+k)) (j+1) =
        shift (obs q (shift u 1) (j+k)) j := by
      rw [show j+1+k = 1+(j+k) by omega, Nat.add_comm j 1,← shift_shift,obs_shift]
    simp only [hE,hS]
    rw [H,shift_shift,Nat.add_comm 1 j]

omit [DecidableEq α] [Fintype α] in
lemma fresh_suffix (h : Fresh G u (j+k)) : Fresh G (shift u j) k := by
  unfold shift
  exact ⟨fun i hi => h.outer _ (by omega),fun i l hil hl => h.diff _ _ (by omega) (by omega)⟩

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

open scoped BigOperators

variable {α : Type} [DecidableEq α] {G S : Finset α} {a b : α} {u : ℕ → α}
  {p q : α → ℕ} {n j k : ℕ}

def topRank (S : Finset α) (a : α) (q : α → ℕ) :=
  mark (∀ x ∈ S, q x ≤ q a)

lemma top_swap (ha : a ∈ S) (hb : b ∈ S) (q : α → ℕ) (c : α) :
    topRank S c (q ∘ Equiv.swap a b) = topRank S (Equiv.swap a b c) q := by
  unfold topRank
  congr 1
  apply propext
  constructor
  · intro h x hx
    have he := h _ (swap_mem ha hb _ hx)
    simpa [Function.comp_apply] using he
  · exact fun h x hx => h _ (swap_mem ha hb x hx)

lemma top_still (S : Finset α) (a : α) : Still (S.erase a) (topRank S a) := by
  refine ⟨fun _ => mark_nonneg _,?_⟩
  intro x hx y hy q
  obtain ⟨hne,hx⟩ := mem_erase.mp hx
  obtain ⟨hneq,hy⟩ := mem_erase.mp hy
  rw [top_swap hx hy,Equiv.swap_apply_of_ne_of_ne hne.symm hneq.symm]

omit [DecidableEq α] in
lemma top_sum (hS : S.Nonempty) (hq : Function.Injective q) :
    ∑ a ∈ S, topRank S a q = 1 := by
  obtain ⟨b,hb,hmax⟩ := exists_max_image S q hS
  rw [sum_eq_single_of_mem b hb]
  · exact mark_yes hmax
  intro a ha hne
  exact mark_no (fun hh => hne (hq (le_antisymm (hmax a ha) (hh b hb))))

lemma top_average [Fintype α] (hp : Function.Injective p) (ha : a ∈ S) :
    avg p (topRank S a) = 1 / S.card := by
  rw [avg_blend p _ ha]
  refine (avg_congr hp (H := fun _ => 1 / (S.card : ℝ)) ?_).trans (avg_const _ _)
  intro q hq
  rw [expect_eq_sum_div_card,← top_sum (show S.Nonempty from ⟨a,ha⟩) hq]
  congr 1
  refine sum_congr rfl ?_
  intro b hb
  rw [top_swap ha hb,Equiv.swap_apply_left]

def pool (G : Finset α) (u : ℕ → α) (k : ℕ) := G ∪ (range k).image u

lemma pool_card (h : Fresh G u k) : (pool G u k).card = G.card + k := by
  have hD : Disjoint G ((range k).image u) := by
    apply disjoint_left.mpr
    intro x hx hm
    rcases mem_image.mp hm with ⟨i,hi,rfl⟩
    exact h.outer _ (mem_range.mp hi) hx
  have hi : Set.InjOn u ↑(range k) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h' | h' | h'
    · exact False.elim (h.diff i j h' (mem_range.mp hj) he)
    · exact h'
    · exact False.elim (h.diff j i h' (mem_range.mp hi) he.symm)
  rw [pool,card_union_of_disjoint hD,card_image_of_injOn hi,card_range]

lemma hit_sum (h : Fresh G u k) (he : G.Nonempty) (hq : Function.Injective q) :
    mark (Miss (low (G.image q)) (obs q u k) k (G.image q).card) =
    ∑ b ∈ G, topRank (pool G u k) b q * mark (turns (G.erase b) u k q = 0) := by
  obtain ⟨b,hb,hmax⟩ := exists_max_image G q he
  rw [sum_eq_single_of_mem b hb]
  · have hv : ∀ x ∈ G.image q, x ≤ q b := by
      intro x hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact hmax a ha
    have hf := obs_fresh h hq
    have hs : (∀ i < k, obs q u k i < q b) ↔ ∀ x ∈ pool G u k, q x ≤ q b := by
      constructor
      · intro hm x hx
        rcases mem_union.mp hx with hg|hg
        · exact hmax x hg
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
        have hi' := mem_range.mp hi
        simpa only [obs,if_pos hi'] using (hm i hi').le
      intro hm i hi
      have hle := hm (u i) (mem_union_right G (mem_image_of_mem _ (mem_range.mpr hi)))
      have hne : q (u i) ≠ q b := fun e => h.outer _ hi (hq e ▸ hb)
      rw [obs,if_pos hi]
      exact lt_of_le_of_ne hle hne
    rw [miss_iff hf (mem_image_of_mem _ hb) hv,hs,topRank,turns,image_erase hq]
    unfold mark
    split_ifs <;> simp_all only [zero_mul,one_mul,mul_zero] <;> tauto
  intro a ha hne
  have hnot : ¬ ∀ x ∈ pool G u k, q x ≤ q a := fun e =>
    hne (hq (le_antisymm (hmax a ha) (e b (mem_union_left _ hb))))
  rw [topRank,mark_no hnot,zero_mul]

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

variable {α : Type} [DecidableEq α] [Fintype α]
  {p : α → ℕ} {G : Finset α} {u : ℕ → α} {j k n : ℕ}

def sqTail (f : ℕ → ℕ → ℝ) (m k : ℕ) := (m : ℝ)/(m+k) * f (m-1) k

def statTail (p : α → ℕ) (G : Finset α) (u : ℕ → α) (j k : ℕ) :=
  avg p (fun q => mark (Quiet (G.image q) (obs q u (j+k)) j k))

lemma tail_formula (hp : Function.Injective p) (h : Fresh G u (j+k)) (he : G.Nonempty) :
    statTail p G u j k =
      ∑ b ∈ G, survive p (topRank (pool G (shift u j) k) b) (G.erase b) (shift u j) k := by
  have hs := stationary hp h (fun s v => mark (Miss (low s) v k s.card))
  unfold statTail Quiet
  rw [hs]
  have H := avg_congr hp (fun _ hq => hit_sum (fresh_suffix h) he hq)
  rw [H]
  exact expect_sum_comm _ _ _

lemma tail_bounds (hp : Function.Injective p) (h : Fresh G u (j+k)) (he : G.Nonempty) :
    sqTail down G.card k ≤ statTail p G u j k ∧ statTail p G u j k ≤ sqTail up G.card k := by
  let v := shift u j
  let S := pool G v k
  have hf : Fresh G v k := fresh_suffix h
  have hB (b : α) (hb : b ∈ G) :
      down (G.card-1) k * (1 / ((G.card : ℝ)+k)) ≤ survive p (topRank S b) (G.erase b) v k ∧
      survive p (topRank S b) (G.erase b) v k ≤ up (G.card-1) k * (1 / ((G.card : ℝ)+k)) := by
    have hs : G ⊆ S := subset_union_left
    have hu (i : ℕ) (hi : i < k) : v i ∈ S.erase b := by
      refine mem_erase.mpr ⟨fun e => hf.outer _ hi (e ▸ hb), ?_⟩
      exact mem_union_right _ (mem_image_of_mem _ (mem_range.mpr hi))
    have H := surv_bounds hp (top_still S b) (hf.sub (erase_subset b G)) (erase_subset_erase _ hs) hu
    rw [card_erase_of_mem hb,top_average hp (hs hb),
      show S.card = G.card + k from pool_card hf,Nat.cast_add] at H
    exact H
  have hF (f : ℕ → ℕ → ℝ) :
      sqTail f G.card k = ∑ _b ∈ G, f (G.card-1) k * (1 / ((G.card : ℝ)+k)) := by
    rw [sqTail,sum_const,nsmul_eq_mul]
    ring
  rw [tail_formula hp h he,hF,hF]
  exact ⟨sum_le_sum (fun b hb => (hB b hb).1),sum_le_sum (fun b hb => (hB b hb).2)⟩

def roof (q : α → ℕ) := univ.sup q + 1

omit [DecidableEq α] in
lemma lt_roof (q : α → ℕ) (a : α) : q a < roof q :=
  Nat.lt_succ_of_le (le_sup (f := q) (mem_univ a))

omit [DecidableEq α] in
lemma obs_lt (q : α → ℕ) (u : ℕ → α) (n i : ℕ) : obs q u n i < roof q := by
  unfold obs
  split
  · exact lt_roof q _
  · exact Nat.zero_lt_succ _

omit [DecidableEq α] in
lemma im_lt (q : α → ℕ) (G : Finset α) (x : ℕ) (hx : x ∈ G.image q) : x < roof q := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact lt_roof q _

omit [DecidableEq α] [Fintype α] in
lemma cut_obs (q : α → ℕ) (u : ℕ → α) (s : Pile) (hj : j ≤ n) :
    state s (obs q u n) j = state s (obs q u j) j ∧
    wrap s (obs q u n) j = wrap s (obs q u j) j := by
  induction j generalizing n with
  | zero => exact ⟨rfl,rfl⟩
  | succ j ih =>
    obtain ⟨e,e'⟩ := ih (show j ≤ n by omega)
    obtain ⟨v,v'⟩ := ih j.le_succ
    have hv : obs q u n j = obs q u (j+1) j := by simp [obs,show j < n by omega]
    simp only [state,wrap,e,e',v,v',hv,and_self]

omit [DecidableEq α] in
lemma score_obs {q : α → ℕ} (hq : Function.Injective q) (h : Fresh G u n) (hj : j ≤ n) :
    line (G.image q) (obs q u n) j (roof q) = turns G u j q + G.card := by
  rw [line_high ((obs_fresh h hq).cut hj) (im_lt q _) (fun i _ => obs_lt _ _ _ _),
    card_image_of_injective _ hq,(cut_obs q u _ hj).2]
  rfl

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

def meanS (m n : ℕ) : ℝ := meanT m n + m
def gap (a i b j : ℕ) := meanS b j - meanS a i
def err (a i b j : ℕ) := (2 * meanT a i + 2 * meanT b j) / gap a i b j ^ 2

lemma mark_split {P Q R : Prop} (h : ¬R → P → Q) : mark P ≤ mark Q + mark R := by
  by_cases hr : R
  · rw [mark_yes hr]
    exact (mark_one _).trans (le_add_of_nonneg_left (mark_nonneg _))
  rw [mark_no hr,add_zero]
  exact mark_mono (h hr)

lemma sq_gap (x y d : ℝ) (hd : 0 < d) (P : Prop) (hh : P → d ≤ x - y) :
    d^2 * mark P ≤ 2 * x^2 + 2 * y^2 := by
  by_cases h : P
  · rw [mark_yes h,mul_one]
    have h1 := hh h
    have h2 := pow_le_pow_left₀ hd.le h1 2
    nlinarith [sq_nonneg (x+y)]
  rw [mark_no h,mul_zero]
  positivity

variable {α : Type} [DecidableEq α] [Fintype α] {p : α → ℕ} {G H : Finset α}
  {u : ℕ → α} {i j k n : ℕ}

def gapFail (G : Finset α) (i : ℕ) (H : Finset α) (j : ℕ) (u : ℕ → α) (q : α → ℕ) :=
  turns H u j q + H.card ≤ turns G u i q + G.card

lemma gap_bound (hp : Function.Injective p) (hg : Fresh G u i) (hh : Fresh H u j)
    (hd : 0 < gap G.card i H.card j) :
    avg p (fun q => mark (gapFail G i H j u q)) ≤ err G.card i H.card j := by
  rw [err, le_div_iff₀ (sq_pos_of_pos hd),mul_comm,← avg_smul]
  have h := add_le_add (mul_le_mul_of_nonneg_left (turns_var hp hg) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (turns_var hp hh) (by norm_num : (0:ℝ) ≤ 2))
  rw [← avg_smul,← avg_smul,← avg_add] at h
  refine le_trans (avg_le hp ?_) h
  intro q _
  apply sq_gap _ _ _ hd
  intro he
  unfold gapFail at he
  have h' : (turns H u j q : ℝ) + H.card ≤ (turns G u i q : ℝ) + G.card := by exact_mod_cast he
  unfold gap meanS
  linarith

def sampleTail (p : α → ℕ) (u : ℕ → α) (j k : ℕ) :=
  avg p (fun q => mark (Late (obs q u (j+k)) j k (roof q)))

lemma sample_lower (hp : Function.Injective p) (h : Fresh H u (j+k)) (hs : G ⊆ H)
    (he : G.Nonempty) (hd : 0 < gap H.card j G.card j) :
    sqTail down G.card k - err H.card j G.card j ≤ sampleTail p u j k := by
  have hj := h.cut (by omega : j ≤ j+k)
  have h0 := (tail_bounds hp (h.sub hs) he).1
  have h1 := gap_bound hp hj (hj.sub hs) hd
  rw [sub_le_iff_le_add]
  refine h0.trans (le_trans ?_ (add_le_add le_rfl h1))
  unfold statTail sampleTail
  rw [← avg_add]
  apply avg_le hp
  intro q hq
  apply mark_split
  intro hn
  apply lower_cmp (image_mono q hs) (obs_fresh h hq) (im_lt q _) (fun i _ => obs_lt _ _ _ _)
  rw [score_obs hq h (by omega),score_obs hq (h.sub hs) (by omega)]
  exact lt_of_not_ge hn

lemma sample_upper (hp : Function.Injective p) (h : Fresh H u (j+k)) (hs : G ⊆ H)
    (he : H.Nonempty) (hd : 0 < gap G.card (j+k) H.card j) :
    sampleTail p u j k ≤ sqTail up H.card k + err G.card (j+k) H.card j := by
  have hj := h.cut (by omega : j ≤ j+k)
  have h0 := (tail_bounds hp h he).2
  have h1 := gap_bound hp (h.sub hs) hj hd
  refine le_trans ?_ (add_le_add h0 h1)
  unfold statTail sampleTail
  rw [← avg_add]
  apply avg_le hp
  intro q hq
  apply mark_split
  intro hn
  apply upper_cmp (image_mono q hs) (obs_fresh h hq) (im_lt q _) (fun i _ => obs_lt _ _ _ _)
  rw [score_obs hq (h.sub hs) (by omega),score_obs hq h (by omega)]
  exact lt_of_not_ge hn

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

/-- Increasing subsequences of the first j letters with values strictly below x. -/
structure ChainAt {n : ℕ} (u : Word) (j x : ℕ) (s : Finset (Fin n)) : Prop where
  pos : ∀ i ∈ s, i.val < j
  val : ∀ i ∈ s, u i.val < x
  inc : ∀ i ∈ s, ∀ l ∈ s, i < l → u i.val < u l.val

variable {u : Word} {j k n x y N : ℕ} {s : Finset (Fin n)}

lemma ChainAt.weaken (h : ChainAt u j x s) (hj : j ≤ k) (hx : x ≤ y) :
    ChainAt u k y s :=
  ⟨fun i hi => (h.pos i hi).trans_le hj,fun i hi => (h.val i hi).trans_le hx,h.inc⟩

lemma ChainAt.remove (h : ChainAt u n x s) {b : Fin n} (hb : b ∈ s)
    (hmax : ∀ i ∈ s, i ≤ b) : ChainAt u b.val (u b.val) (s.erase b) := by
  have hlt (i : Fin n) (hi : i ∈ s.erase b) : i < b :=
    lt_of_le_of_ne (hmax i (mem_erase.mp hi).2) (mem_erase.mp hi).1
  exact ⟨fun i hi => hlt i hi,
    fun i hi => h.inc i (mem_erase.mp hi).2 b hb (hlt i hi),
    fun i hi l hl => h.inc i (mem_erase.mp hi).2 l (mem_erase.mp hl).2⟩

lemma ChainAt.extend (h : ChainAt u j (u j) s) (hj : j < n) (hx : u j < x) :
    ChainAt u (j+1) x (insert ⟨j,hj⟩ s) ∧ (insert (⟨j,hj⟩ : Fin n) s).card = s.card + 1 := by
  have hb : (⟨j,hj⟩ : Fin n) ∉ s := fun e => (Nat.lt_irrefl j) (h.pos _ e)
  refine ⟨⟨?_,?_,?_⟩,card_insert_of_notMem hb⟩
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.pos _ hi)
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact hx
    · exact (h.val _ hi).trans hx
  intro i hi l hl hil
  rcases mem_insert.mp hl with rfl | hl
  · exact h.val _ ((mem_insert.mp hi).resolve_left hil.ne)
  rcases mem_insert.mp hi with rfl | hi
  · exact False.elim ((h.pos l hl).not_gt hil)
  · exact h.inc _ hi _ hl hil

lemma plain_step (u : Word) (j x : ℕ) :
    plain u (j+1) x = max (plain u j x) (if u j < x then plain u j (u j)+1 else 0) := by
  simp only [plain,flow,advance,Pi.zero_apply,Nat.zero_max]

lemma ChainAt.bound (h : ChainAt u j x s) (hj : j ≤ n) : s.card ≤ plain u j x := by
  induction j generalizing s x with
  | zero =>
    have e : s = ∅ := eq_empty_of_forall_notMem (fun i hi => (Nat.not_lt_zero _) (h.pos i hi))
    simp [e]
  | succ j ih =>
    let b : Fin n := ⟨j,hj⟩
    rw [plain_step]
    by_cases hb : b ∈ s
    · have hm (i : Fin n) (hi : i ∈ s) : i ≤ b := Nat.lt_succ_iff.mp (h.pos i hi)
      have hs := (h.weaken hj le_rfl).remove hb hm
      have hB := ih hs (by omega)
      apply le_max_of_le_right
      rw [if_pos (h.val b hb)]
      exact (card_erase_add_one hb).symm.le.trans (Nat.add_le_add_right hB 1)
    · refine le_max_of_le_left (ih ⟨?_,h.val,h.inc⟩ (by omega))
      intro i hi
      have hlt : i ≤ b := Nat.lt_succ_iff.mp (h.pos _ hi)
      exact (show i < b from lt_of_le_of_ne hlt (fun e => hb (e ▸ hi)))

lemma plain_attain (u : Word) (hj : j ≤ n) (x : ℕ) :
    ∃ s : Finset (Fin n), ChainAt u j x s ∧ s.card = plain u j x := by
  induction j generalizing x with
  | zero => exact ⟨∅,⟨by simp,by simp,by simp⟩,rfl⟩
  | succ j ih =>
    rw [plain_step]
    obtain ⟨s,hs,he⟩ := ih (by omega) x
    by_cases h : plain u j x < (if u j < x then plain u j (u j)+1 else 0)
    · rw [max_eq_right h.le]
      split_ifs at h ⊢
      next hx =>
        obtain ⟨t,ht,he'⟩ := ih (by omega) (u j)
        obtain ⟨hc,he''⟩ := ht.extend hj hx
        exact ⟨_,hc,he''.trans (congrArg (·+1) he')⟩
      · omega
    rw [max_eq_left (not_lt.mp h)]
    exact ⟨s,hs.weaken j.le_succ le_rfl,he⟩

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

variable {u : Word} {n j k N : ℕ}

lemma late_at : Late u j k N ↔
    ∀ i, j ≤ i → i < j+k → plain u i (u i)+1 < plain u j N := by
  simp only [Late,Miss,flow_plain,shift]
  constructor
  · intro h i hi hik
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hi
    exact h r (by omega)
  intro h i hi
  exact h _ (by omega) (by omega)

lemma late_iff (hn : j+k = n) (hu : ∀ i < n, u i < N) :
    Late u j k N ↔ ∀ s : Finset (Fin n), ChainAt u n N s → s.card = plain u n N →
      ∀ i ∈ s, i.val < j := by
  rw [late_at]
  have hj : j ≤ n := by omega
  have hL : plain u j N ≤ plain u n N := by
    obtain ⟨s,hs,he⟩ := plain_attain u hj N
    exact he.ge.trans ((hs.weaken hj le_rfl).bound le_rfl)
  constructor
  · intro h s hs hc i hi
    have he : s.Nonempty := ⟨i,hi⟩
    let b := s.max' he
    have hb : b ∈ s := max'_mem _ _
    have hM (x : Fin n) (hx : x ∈ s) : x ≤ b := le_max' _ _ hx
    have hB := (hs.remove hb hM).bound b.isLt.le
    have hc' := card_erase_add_one hb
    by_contra! hf
    have hi' : i.val ≤ b.val := hM _ hi
    have := h b.val (by omega) (by omega)
    omega
  intro h i hi hik
  have hP : plain u n N = plain u j N := by
    obtain ⟨s,hs,he⟩ := plain_attain u (le_refl n) N
    have hc : ChainAt u j N s := ⟨h _ hs he,hs.val,hs.inc⟩
    exact le_antisymm (he.ge.trans (hc.bound hj)) hL
  have hin : i < n := by omega
  obtain ⟨s,hs,he⟩ := plain_attain u hin.le (u i)
  obtain ⟨hc,he'⟩ := hs.extend hin (hu _ hin)
  have hc' := hc.weaken hin le_rfl
  have hB := hc'.bound le_rfl
  by_contra! hge
  have e : (insert (⟨i,hin⟩ : Fin n) s).card = plain u n N := by omega
  exact hi.not_gt (h _ hc' e _ (mem_insert_self _ _))

def EndBefore (π : Equiv.Perm (Fin n)) (j : ℕ) :=
  ∀ s : Finset (Fin n), IsInc π s → s.card = lis π → ∀ i ∈ s, i.val < j

lemma late_perm (hn : j+k = n) (hu : ∀ i < n, u i < N) (π : Equiv.Perm (Fin n))
    (hp : ∀ i l : Fin n, u i.val < u l.val ↔ π i < π l) :
    Late u j k N ↔ EndBefore π j := by
  have he (s : Finset (Fin n)) : ChainAt u n N s ↔ IsInc π s := by
    refine ⟨fun h i hi l hl hil => (hp _ _).mp (h.inc _ hi _ hl hil),?_⟩
    exact fun h => ⟨fun i _ => i.isLt,fun i _ => hu i i.isLt,
      fun i hi l hl hil => (hp _ _).mpr (h _ hi _ hl hil)⟩
  have hv : plain u n N = lis π := by
    obtain ⟨s,hs,hs'⟩ := plain_attain u (le_refl n) N
    have hm : plain u n N ∈ {r | ∃ s, IsInc π s ∧ s.card = r} := ⟨s,(he _).mp hs,hs'⟩
    unfold lis
    have hb : ∀ r ∈ {r | ∃ s, IsInc π s ∧ s.card = r}, r ≤ plain u n N :=
      by rintro _ ⟨t,ht,rfl⟩; exact ((he _).mpr ht).bound le_rfl
    exact le_antisymm (le_csSup ⟨_,hb⟩ hm) (csSup_le ⟨_,hm⟩ hb)
  rw [late_iff hn hu,hv,EndBefore]
  simp only [he]

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

variable {n j k : ℕ} {π : Equiv.Perm (Fin n)}

def lengths (π : Equiv.Perm (Fin n)) := {r | ∃ s, IsInc π s ∧ s.card = r}

lemma lengths_bd (π : Equiv.Perm (Fin n)) : BddAbove (lengths π) := by
  refine ⟨n,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  simpa using s.card_le_univ

lemma first_witness (hn : 0 < n) (π : Equiv.Perm (Fin n)) :
    ∃ s : Finset (Fin n), ∃ h : s.Nonempty, IsInc π s ∧ s.card = lis π ∧
      firstMin π = (π (s.min' h) : ℕ) + 1 := by
  have h1 : 1 ∈ lengths π := by
    refine ⟨{⟨0,hn⟩},?_,card_singleton _⟩
    simp [IsInc]
  have he : lis π ∈ lengths π := Nat.sSup_mem ⟨1,h1⟩ (lengths_bd π)
  obtain ⟨s,hs,hc⟩ := he
  have hpos : 0 < s.card := hc.symm ▸ (show 0 < lis π from le_csSup (lengths_bd π) h1)
  have h := card_pos.mp hpos
  let S := {v | ∃ t : Finset (Fin n), ∃ h : t.Nonempty, IsInc π t ∧ t.card = lis π ∧
    v = (π (t.min' h) : ℕ) + 1}
  have hS : S.Nonempty := ⟨_,s,h,hs,hc,rfl⟩
  exact Nat.sInf_mem hS

lemma first_bound (hn : 0 < n) (π : Equiv.Perm (Fin n)) : firstMin π ≤ n := by
  obtain ⟨s,h,_,_,he⟩ := first_witness hn π
  rw [he]
  exact (π _).isLt

lemma first_iff (hn : 0 < n) :
    k < firstMin π ↔ ∀ s : Finset (Fin n), IsInc π s → s.card = lis π →
      ∀ i ∈ s, k ≤ (π i).val := by
  constructor
  · intro hk s hs hc i hi
    have he : s.Nonempty := ⟨i,hi⟩
    have hb : firstMin π ≤ (π (s.min' he)).val+1 := Nat.sInf_le ⟨s,he,hs,hc,rfl⟩
    have hle : π (s.min' he) ≤ π i := by
      rcases (min'_le s i hi).eq_or_lt with e | e
      · rw [e]
      · exact (hs _ (min'_mem _ _) i hi e).le
    exact le_trans (Nat.lt_succ_iff.mp (hk.trans_le hb)) (show _ ≤ (π i).val from hle)
  intro h
  obtain ⟨s,he,hs,hc,hv⟩ := first_witness hn π
  rw [hv]
  exact Nat.lt_succ_iff.mpr (h s hs hc _ (min'_mem _ _))

/-- Reflection in the anti-diagonal. -/
def reflect (π : Equiv.Perm (Fin n)) := (Fin.revPerm.trans π.symm).trans Fin.revPerm
def mirror (π : Equiv.Perm (Fin n)) := π.trans Fin.revPerm

lemma reflect_twice (π : Equiv.Perm (Fin n)) : reflect (reflect π) = π := by
  ext i
  simp [reflect]

lemma reflect_mirror (π : Equiv.Perm (Fin n)) (i : Fin n) : reflect π (mirror π i) = i.rev := by
  simp [reflect,mirror]

lemma mirror_reflect (π : Equiv.Perm (Fin n)) (i : Fin n) : mirror (reflect π) i = (mirror π).symm i := by
  simp [reflect,mirror]

lemma inc_image {s : Finset (Fin n)} (h : IsInc π s) :
    IsInc (reflect π) (s.image (mirror π)) := by
  intro i hi l hl hil
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hl
  rw [reflect_mirror,reflect_mirror, Fin.rev_lt_rev]
  change (π a).rev < (π b).rev at hil
  rw [Fin.rev_lt_rev] at hil
  by_contra! hle
  rcases hle.eq_or_lt with e|e
  · exact hil.ne (by rw [e])
  · exact hil.not_gt (h a ha b hb e)

lemma refl_lis (π : Equiv.Perm (Fin n)) : lis (reflect π) = lis π := by
  have hsub (ρ : Equiv.Perm (Fin n)) : lengths ρ ⊆ lengths (reflect ρ) := by
    rintro _ ⟨s,h,rfl⟩
    exact ⟨_,inc_image h,card_image_of_injective _ (mirror ρ).injective⟩
  have e := hsub (reflect π)
  rw [reflect_twice] at e
  exact congrArg sSup (Set.Subset.antisymm e (hsub π))

lemma reversed_iff (hn : 0 < n) (hjk : j+k = n) (π : Equiv.Perm (Fin n)) :
    k < firstMin π ↔ EndBefore (reflect π) j := by
  rw [first_iff hn]
  constructor
  · intro h s hs hc i hi
    have he := inc_image hs
    rw [reflect_twice] at he
    have e := h _ he (by rw [card_image_of_injective _ (mirror _).injective,hc,refl_lis])
      _ (mem_image_of_mem _ hi)
    rw [mirror_reflect] at e
    have hb : π ((mirror π).symm i) = i.rev := by simp [mirror]
    rw [hb,Fin.val_rev] at e
    omega
  intro h s hs hc i hi
  have e := h _ (inc_image hs) (by rw [card_image_of_injective _ (mirror _).injective,hc,refl_lis])
    _ (mem_image_of_mem _ hi)
  change (π i).rev.val < j at e
  rw [Fin.val_rev] at e
  omega

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

open scoped BigOperators

variable {n m j k : ℕ}

lemma linearize (f : Fin n → ℕ) (hf : Function.Injective f) :
    ∃ π : Equiv.Perm (Fin n), ∀ i l, f i < f l ↔ π i < π l := by
  let s := univ.image f
  have hS : s.card = n := by simp [s,card_image_of_injective _ hf]
  let e : Fin n → s := fun i => ⟨f i,mem_image_of_mem f (mem_univ i)⟩
  have he : Function.Bijective e := by
    refine ⟨fun i l h => hf (congrArg Subtype.val h),?_⟩
    rintro ⟨x,hx⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨i,rfl⟩
  let ρ := (s.orderIsoOfFin hS).symm
  refine ⟨(Equiv.ofBijective e he).trans ρ.toEquiv,?_⟩
  intro i l
  exact (ρ.lt_iff_lt (x := e i) (y := e l)).symm

abbrev Labels (n m : ℕ) := Fin n ⊕ Fin m

def stream (hn : 0 < n) (m : ℕ) : ℕ → Labels n m :=
  fun i => if hi : i < n then .inl ⟨i,hi⟩ else .inl ⟨0,hn⟩

def ghosts (n m : ℕ) : Finset (Labels n m) := univ.image Sum.inr

lemma ghosts_card (n m : ℕ) : (ghosts n m).card = m := by
  simp [ghosts,card_image_of_injective _ Sum.inr_injective]

lemma ghosts_fresh (hn : 0 < n) (m : ℕ) : Fresh (ghosts n m) (stream hn m) n := by
  constructor
  · intro i hi
    simp [stream,hi,ghosts]
  intro i l hil hl
  simp [stream,hl,hil.trans hl,hil.ne]

def actual (n k : ℕ) :=
  𝔼 π : Equiv.Perm (Fin n), mark (k < firstMin π)

def scramble (m : ℕ) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Labels n m) :=
  Equiv.sumCongr σ (Equiv.refl _)

lemma shuffle_inner (hn : 0 < n) (hjk : j+k = n) {q : Labels n m → ℕ} (hq : Function.Injective q) :
    (𝔼 σ : Equiv.Perm (Fin n), mark (Late (obs (q ∘ scramble m σ) (stream hn m) (j+k)) j k
      (roof (q ∘ scramble m σ)))) = actual n k := by
  obtain ⟨π,hπ⟩ := linearize (fun i => q (.inl i)) (hq.comp Sum.inl_injective)
  let e : Equiv.Perm (Equiv.Perm (Fin n)) :=
    ⟨reflect,reflect,reflect_twice,reflect_twice⟩
  refine Fintype.expect_equiv ((Equiv.mulLeft π).trans e) _ _ ?_
  intro σ
  change _ = mark (k < firstMin (reflect (π * σ)))
  rw [reversed_iff hn hjk,reflect_twice]
  congr 1
  apply propext
  refine late_perm hjk (fun i _ => obs_lt _ _ _ _) _ ?_
  have ha (i : Fin n) : obs (q ∘ scramble m σ) (stream hn m) (j+k) i.val = q (.inl (σ i)) := by
    rw [obs,if_pos (show i.val < j+k by omega),stream,dif_pos i.isLt]
    rfl
  intro i l
  rw [ha,ha]
  exact hπ _ _

lemma sample_eq (hn : 0 < n) (hjk : j+k = n) {p : Labels n m → ℕ} (hp : Function.Injective p) :
    sampleTail p (stream hn m) j k = actual n k := by
  let f := fun q : Labels n m → ℕ =>
    mark (Late (obs q (stream hn m) (j+k)) j k (roof q))
  calc
    avg p f = avg p (fun q => 𝔼 σ : Equiv.Perm (Fin n), f (q ∘ scramble m σ)) := by
      symm
      unfold avg
      rw [expect_comm]
      exact (expect_congr rfl (fun σ _ => avg_swap p f (scramble m σ))).trans (Fintype.expect_const _)
    _ = avg p (fun _ => actual n k) := avg_congr hp (fun _ hq => shuffle_inner hn hjk hq)
    _ = actual n k := avg_const _ _

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

variable {n j k a b : ℕ}

lemma choose_labels (_hn : 0 < n) (hab : a ≤ b) :
    ∃ (p : Labels n b → ℕ) (G : Finset (Labels n b)),
      Function.Injective p ∧ G ⊆ ghosts n b ∧ G.card = a := by
  obtain ⟨G,hs,hc⟩ := exists_subset_card_eq (show a ≤ (ghosts n b).card by rwa [ghosts_card])
  exact ⟨fun x => (Fintype.equivFin (Labels n b) x).val,G,
    fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h),hs,hc⟩

/-- Lower comparison by a smaller stationary process at prefix time. -/
lemma finite_lower (hn : 0 < n) (hjk : j+k = n) (ha : 0 < a) (hab : a ≤ b)
    (hd : 0 < gap b j a j) : sqTail down a k - err b j a j ≤ actual n k := by
  subst n
  obtain ⟨p,G,hp,hs,hc⟩ := choose_labels hn hab
  have hne := card_pos.mp (hc ▸ ha : 0 < G.card)
  have h := sample_lower (j := j) (k := k) hp (ghosts_fresh hn b) hs hne
  rwa [sample_eq hn rfl hp,hc,ghosts_card, show (0 < gap b j a j) = True from eq_true hd,
    true_implies] at h

/-- Upper comparison by a larger stationary process. The central score in the gap
is evaluated at n, not j: all further prefixes are dominated at once. -/
lemma finite_upper (hn : 0 < n) (hjk : j+k = n) (hb : 0 < b) (hab : a ≤ b)
    (hd : 0 < gap a n b j) : actual n k ≤ sqTail up b k + err a n b j := by
  subst n
  obtain ⟨p,G,hp,hs,hc⟩ := choose_labels hn hab
  have hne := card_pos.mp (show 0 < (ghosts (j+k) b).card by rwa [ghosts_card])
  have h := sample_upper (j := j) (k := k) hp (ghosts_fresh hn b) hs hne
  rw [sample_eq hn rfl hp,hc,ghosts_card] at h
  exact h hd

lemma actual_one (n k : ℕ) : actual n k ≤ 1 :=
  expect_le univ_nonempty (fun _ _ => mark_one _)

lemma actual_zero (hn : 0 < n) (hk : n ≤ k) : actual n k = 0 := by
  apply expect_eq_zero
  intro π _
  exact mark_no (not_lt.mpr ((first_bound hn π).trans hk))

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

open Filter Real Topology

def scaleN (n : ℕ) : ℝ := √(n : ℝ)
def cnt (c : ℝ) (n : ℕ) := ⌊c * scaleN n⌋₊
def early (t : ℝ) (n : ℕ) := n - cnt t n

variable {t c : ℝ} {n : ℕ}

lemma scale_pos (h : 0 < n) : 0 < scaleN n := by unfold scaleN; positivity

lemma scale_sq (n : ℕ) : scaleN n * scaleN n = n := Real.mul_self_sqrt (Nat.cast_nonneg n)

lemma scale_top : Tendsto scaleN atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

lemma cnt_mono (h : c ≤ t) (n : ℕ) : cnt c n ≤ cnt t n :=
  Nat.floor_mono (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _))

lemma cnt_scale (hc : 0 < c) :
    Tendsto (fun n => (cnt c n : ℝ) / scaleN n) atTop (𝓝 c) := by
  have h1 : Tendsto (fun n => c - 1 / scaleN n) atTop (𝓝 c) := by
    simpa using (tendsto_const_nhds (x := c)).sub
      ((tendsto_const_nhds (x := (1:ℝ))).div_atTop scale_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hs := scale_pos hn
    rw [le_div_iff₀ hs,sub_mul,div_mul_cancel₀ _ hs.ne']
    exact (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one _).le)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [div_le_iff₀ (scale_pos hn)]
  exact Nat.floor_le (mul_nonneg hc.le (scale_pos hn).le)

lemma cnt_top (hc : 0 < c) : Tendsto (fun n => (cnt c n : ℝ)) atTop atTop := by
  refine ((cnt_scale hc).pos_mul_atTop hc scale_top).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_mul_cancel₀ _ (scale_pos hn).ne'

lemma cnt_pos (hc : 0 < c) : ∀ᶠ n in atTop, 0 < cnt c n := by
  filter_upwards [(cnt_top hc).eventually (eventually_gt_atTop 0)] with n hn
  exact_mod_cast hn

lemma early_eq (ht : 0 < t) : ∀ᶠ n in atTop, early t n + cnt t n = n := by
  filter_upwards [scale_top.eventually (eventually_gt_atTop t)] with n hn
  unfold early
  apply Nat.sub_add_cancel
  have hs := ht.trans hn
  have h : (cnt t n : ℝ) ≤ n :=
    (Nat.floor_le (mul_nonneg ht.le hs.le)).trans
       ((mul_le_mul_of_nonneg_right hn.le hs.le).trans (scale_sq _).le)
  exact_mod_cast h

def Full (j : ℕ → ℕ) := Tendsto (fun n => (j n : ℝ)/(n : ℝ)) atTop (𝓝 1)

lemma full_id : Full (fun n => n) := by
  unfold Full
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (div_self (by positivity : (n : ℝ) ≠ 0)).symm

lemma full_early (ht : 0 < t) : Full (early t) := by
  have H := full_id.sub ((cnt_scale ht).div_atTop scale_top)
  rw [sub_zero] at H
  refine H.congr' ?_
  filter_upwards [early_eq ht] with n hn
  rw [div_div, scale_sq,← sub_div]
  congr 1
  exact sub_eq_iff_eq_add.mpr (by exact_mod_cast hn.symm)

lemma cnt1_scale (hc : 0 < c) :
    Tendsto (fun n => ((cnt c n : ℝ)+1) / scaleN n) atTop (𝓝 c) := by
  simpa only [add_div,add_zero] using (cnt_scale hc).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop scale_top)

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

open Filter Real Topology
variable {c t : ℝ} {i j : ℕ → ℕ}

lemma meanT_lim (hc : 0 < c) (hj : Full j) :
    Tendsto (fun n => meanT (cnt c n) (j n) / scaleN n) atTop (𝓝 (1 / c)) := by
  refine (hj.div (cnt1_scale hc) hc.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hs := scale_pos hn
  have hm : 0 < (cnt c n : ℝ)+1 := by positivity
  unfold meanT rate
  simp only [Pi.div_apply]; field_simp
  rw [sq,scale_sq]

lemma meanS_lim (hc : 0 < c) (hj : Full j) :
    Tendsto (fun n => meanS (cnt c n) (j n) / scaleN n) atTop (𝓝 (1/c+c)) := by
  simp only [meanS,add_div]
  exact (meanT_lim hc hj).add (cnt_scale hc)

lemma gap_lim (hc : 0 < c) (hi : Full i) (hj : Full j) :
    Tendsto (fun n => gap (cnt 1 n) (i n) (cnt c n) (j n) / scaleN n)
      atTop (𝓝 (1/c+c-2)) := by
  have h := (meanS_lim hc hj).sub (meanS_lim one_pos hi)
  norm_num [gap,sub_div] at h ⊢
  exact h

lemma score_strict (hc : 0 < c) (he : c ≠ 1) : 0 < 1/c + c - 2 := by
  have hs := sq_pos_of_ne_zero (sub_ne_zero.mpr he)
  field_simp
  nlinarith

lemma gap_pos (hc : 0 < c) (he : c ≠ 1) (hi : Full i) (hj : Full j) :
    ∀ᶠ n in atTop, 0 < gap (cnt 1 n) (i n) (cnt c n) (j n) := by
  filter_upwards [(gap_lim hc hi hj).eventually (lt_mem_nhds (score_strict hc he)),
    eventually_gt_atTop (0 : ℕ)] with n h hn
  exact (div_pos_iff_of_pos_right (scale_pos hn)).mp h

lemma err_lim (hc : 0 < c) (he : c ≠ 1) (hi : Full i) (hj : Full j) :
    Tendsto (fun n => err (cnt 1 n) (i n) (cnt c n) (j n)) atTop (𝓝 0) := by
  have hA := ((meanT_lim one_pos hi).const_mul 2).add ((meanT_lim hc hj).const_mul 2)
  have hB := (gap_lim hc hi hj).pow 2
  refine ((hA.div hB (pow_ne_zero 2 (score_strict hc he).ne')).div_atTop scale_top).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ),gap_pos hc he hi hj] with n hn hd
  have hs := scale_pos hn
  unfold err
  simp only [Pi.div_apply]; field_simp

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

open Filter Real Topology
variable {c t : ℝ}

lemma pow_lim {x : ℕ → ℝ} (ht : 0 < t) (hc : 0 < c)
    (hx : Tendsto (fun n => x n / scaleN n) atTop (𝓝 c)) :
    Tendsto (fun n => (1-1/x n)^(cnt t n)) atTop (𝓝 (exp (-(t/c)))) := by
  have htop : Tendsto x atTop atTop := by
    refine (hx.pos_mul_atTop hc scale_top).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_mul_cancel₀ _ (scale_pos hn).ne'
  have hr : Tendsto (fun n => (cnt t n : ℝ) / x n) atTop (𝓝 (t/c)) := by
    refine ((cnt_scale ht).div hx hc.ne').congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact div_div_div_cancel_right₀ (scale_pos hn).ne' _ _
  have hl := (Real.tendsto_mul_log_one_add_div_atTop (-1)).comp htop
  have H := (hr.mul hl).rexp
  rw [mul_neg_one] at H
  refine H.congr' ?_
  filter_upwards [htop.eventually (eventually_gt_atTop 1)] with n hn
  have hp : 0 < x n := by linarith
  have hpos : 0 < 1 - 1 / x n := sub_pos.mpr ((div_lt_one hp).mpr hn)
  simp only [Function.comp_apply,neg_div,← sub_eq_add_neg]
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne',Real.exp_nat_mul,Real.exp_log hpos]

lemma up_lim (ht : 0 < t) (hc : 0 < c) :
    Tendsto (fun n => up (cnt c n - 1) (cnt t n)) atTop (𝓝 (exp (-(t/c)))) := by
  refine (pow_lim ht hc (cnt_scale hc)).congr' ?_
  filter_upwards [cnt_pos hc] with n hn
  have e : ((cnt c n - 1 : ℕ) : ℝ)+1 = cnt c n := by exact_mod_cast Nat.sub_add_cancel hn
  rw [up,rate,e]

lemma down_lim (ht : 0 < t) (hc : 0 < c) :
    Tendsto (fun n => down (cnt c n - 1) (cnt t n)) atTop (𝓝 (exp (-(t/c)))) := by
  have hr := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (cnt_top hc)
  have hl := pow_lim ht hc (cnt1_scale hc)
  have H := (tendsto_const_nhds (x := (1:ℝ))).sub ((hr.const_add 1).mul (hl.const_sub 1))
  simp only [add_zero,one_mul,sub_sub_cancel] at H
  refine H.congr' ?_
  filter_upwards [cnt_pos hc] with n hn
  have e : ((cnt c n - 1 : ℕ) : ℝ)+1 = cnt c n := by exact_mod_cast Nat.sub_add_cancel hn
  rw [down,Nat.sub_add_cancel hn,up,rate,rate,e]

def target (t c : ℝ) := c / (c+t) * exp (-(t/c))

lemma stat_lim (ht : 0 < t) (hc : 0 < c) {f : ℕ → ℕ → ℝ}
    (hf : Tendsto (fun n => f (cnt c n - 1) (cnt t n)) atTop (𝓝 (exp (-(t/c))))) :
    Tendsto (fun n => sqTail f (cnt c n) (cnt t n)) atTop (𝓝 (target t c)) := by
  have H := (cnt_scale hc).div ((cnt_scale hc).add (cnt_scale ht)) (by positivity)
  refine (H.mul hf).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simp only [sqTail,Pi.div_apply,← add_div,div_div_div_cancel_right₀ (scale_pos hn).ne']

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

open Filter Real Topology
variable {t c : ℝ}

lemma asym_lower (ht : 0 < t) (hc : 0 < c) (hl : c < 1) {x : ℝ} (hx : x < target t c) :
    ∀ᶠ n in atTop, x < actual n (cnt t n) := by
  have h := (stat_lim ht hc (down_lim ht hc)).sub
    (err_lim hc hl.ne (full_early ht) (full_early ht))
  rw [sub_zero] at h
  filter_upwards [h.eventually (lt_mem_nhds hx),early_eq ht,cnt_pos hc,
    eventually_gt_atTop (0 : ℕ),gap_pos hc hl.ne (full_early ht) (full_early ht)] with n H he hp hn hg
  exact H.trans_le (finite_lower hn he hp (cnt_mono hl.le n) hg)

lemma asym_upper (ht : 0 < t) (hu : 1 < c) {x : ℝ} (hx : target t c < x) :
    ∀ᶠ n in atTop, actual n (cnt t n) < x := by
  have hc := one_pos.trans hu
  have h := (stat_lim ht hc (up_lim ht hc)).add
    (err_lim hc hu.ne' full_id (full_early ht))
  rw [add_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds hx),early_eq ht,cnt_pos hc,
    eventually_gt_atTop (0 : ℕ),gap_pos hc hu.ne' full_id (full_early ht)] with n H he hp hn hg
  exact (finite_upper hn he hp (cnt_mono hu.le n) hg).trans_lt H

lemma actual_lim (ht : 0 < t) :
    Tendsto (fun n => actual n (cnt t n)) atTop (𝓝 (exp (-t) / (1+t))) := by
  have hc : ContinuousAt (target t) 1 := by
    unfold target
    fun_prop (disch := positivity)
  have he : exp (-t) / (1+t) = target t 1 := by unfold target; rw [div_one]; ring
  rw [he]
  apply tendsto_order.mpr
  constructor
  · intro x hx
    have ht' : Tendsto (target t) (𝓝[<] (1:ℝ)) (𝓝 (target t 1)) :=
      hc.continuousWithinAt
    have he' : ∀ᶠ c in 𝓝[<] (1:ℝ), 0 < c ∧ c < 1 :=
      (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos)).and self_mem_nhdsWithin
    obtain ⟨c,⟨h₁,h₂⟩,h₃⟩ := (he'.and (ht'.eventually (lt_mem_nhds hx))).exists
    exact asym_lower ht h₁ h₂ h₃
  intro x hx
  have ht' : Tendsto (target t) (𝓝[>] (1:ℝ)) (𝓝 (target t 1)) :=
    hc.continuousWithinAt
  have he' : ∀ᶠ c in 𝓝[>] (1:ℝ), 1 < c := self_mem_nhdsWithin
  obtain ⟨c,h₁,h₂⟩ := (he'.and (ht'.eventually (gt_mem_nhds hx))).exists
  exact asym_upper ht h₁ h₂

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

open Real
variable {t : ℝ} {k b : ℕ}

lemma pow_upper (hb : 0 < b) (k : ℕ) : sqTail up b k ≤ exp (-((k : ℝ) / b)) := by
  rw [sqTail]
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have h₀ : (b:ℝ) / (b+k) ≤ 1 := (div_le_one (by positivity)).mpr
    (le_add_of_nonneg_right (by positivity))
  have h₁ : 0 ≤ up (b-1) k := pow_nonneg (sub_nonneg.mpr (rate_le _)) _
  refine (mul_le_of_le_one_left h₁ h₀).trans ?_
  have e : ((b - 1 : ℕ) : ℝ)+1 = b := by exact_mod_cast Nat.sub_add_cancel hb
  have hp : 0 ≤ 1-1/(b:ℝ) := by simpa only [rate,e] using sub_nonneg.mpr (rate_le (b-1))
  rw [up,rate,e,show -((k:ℝ)/b) = (k:ℝ) * (-(1/(b:ℝ))) by ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ hp (by linarith [Real.add_one_le_exp (-(1/(b:ℝ)))]) k

lemma exp_decay (ht : 0 < t) : exp (-(√t/8)) ≤ (32:ℝ)^4/t^2 := by
  have h : √t / 32 ≤ exp (√t / 32) := by linarith [Real.add_one_le_exp (√t / 32)]
  have hp := pow_le_pow_left₀ (by positivity) h 4
  have he : exp (√t / 32)^4 = exp (√t / 8) := by
    rw [← Real.exp_nat_mul]; norm_num; ring_nf
  rw [he,div_pow,show (√t)^4 = t^2 by rw [show 4 = 2*2 from rfl,pow_mul,sq_sqrt ht.le]] at hp
  rw [Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_le_iff₀ (by positivity)] at hp
  linarith

lemma stat_decay {s : ℝ} (ht : 0 < t) (_hs : 0 < s) (hb : 0 < b)
    (hb' : (b : ℝ) ≤ 4 * √t * s) (hk : t*s ≤ 2*(k : ℝ)) :
    sqTail up b k ≤ (32:ℝ)^4/t^2 := by
  have hh : √t/8 ≤ (k:ℝ)/b := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < b)]
    refine (mul_le_mul_of_nonneg_left hb' (by positivity : 0 ≤ √t/8)).trans ?_
    calc
      _ = √t^2 * s / 2 := by ring
      _ = t * s / 2 := by rw [Real.sq_sqrt ht.le]
      _ ≤ _ := by linarith
  exact (pow_upper hb k).trans ((Real.exp_le_exp.mpr (neg_le_neg hh)).trans (exp_decay ht))

lemma error_decay {a n j : ℕ} {s : ℝ} (ht : 0 < t) (hs : t ≤ s)
    (h₁ : meanT a n ≤ s) (h₂ : meanT b j ≤ s) (hg : √t * s ≤ gap a n b j) :
    err a n b j ≤ 4 / t^2 := by
  have hpos : 0 < s := ht.trans_le hs
  have hd : 0 < √t * s := by positivity
  rw [err,div_le_div_iff₀ (sq_pos_of_pos (hd.trans_le hg)) (by positivity)]
  calc
    _ ≤ (4*s)*t^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    _ = 4*t*s*t := by ring
    _ ≤ 4*t*s*s := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 4 * (√t*s)^2 := by rw [mul_pow,Real.sq_sqrt ht.le]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hg 2) (by norm_num)

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

open Real
variable {n j m : ℕ} {t : ℝ}

lemma mean_floor (hn : 0 < n) (hj : j ≤ n) (hm : cnt 1 n ≤ m) : meanT m j ≤ scaleN n := by
  have hs := scale_pos hn
  have ha : scaleN n ≤ (cnt 1 n : ℝ) + 1 := by
    simpa [cnt] using (Nat.lt_floor_add_one (scaleN n)).le
  have hb : scaleN n ≤ (m : ℝ) + 1 := ha.trans (by gcongr)
  rw [meanT,rate,← mul_div_assoc, mul_one,div_le_iff₀ (by positivity)]
  calc
    (j : ℝ) ≤ n := by exact_mod_cast hj
    _ = scaleN n * scaleN n := (scale_sq _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hb hs.le

/-- Let the upper comparison intensity grow as sqrt(t). The elementary variance
bound then suffices for a t^(-2) tail, without a fourth-moment calculation. -/
lemma actual_decay (hn : 0 < n) (ht : 2 < t) :
    actual n (cnt t n) ≤ ((32:ℝ)^4+4)/t^2 := by
  by_cases hk : n ≤ cnt t n
  · rw [actual_zero hn hk]; positivity
  let s := scaleN n
  let a := cnt 1 n
  let b := cnt (4 * √t) n
  let j := early t n
  have ht' : 0 < t := by linarith
  have hs : 0 < s := scale_pos hn
  have hts : t < s := by
    have h : t * s < (n : ℝ) :=
      (Nat.floor_lt (mul_nonneg ht'.le hs.le)).mp (not_le.mp hk)
    exact lt_of_mul_lt_mul_right (h.trans_eq (scale_sq n).symm) hs.le
  have hr : 1 ≤ √t := Real.one_le_sqrt.mpr (by linarith)
  have hrs : s ≤ √t*s := le_mul_of_one_le_left hs.le hr
  have hka : t * s ≤ 2 * (cnt t n : ℝ) := by
    have h := Nat.lt_floor_add_one (t*s)
    change t*s < (cnt t n : ℝ) + 1 at h
    have hx : 2 ≤ t*s := by nlinarith
    linarith
  have hbk : (b : ℝ) ≤ 4 * √t * s := Nat.floor_le (by positivity)
  have hba : a ≤ b := cnt_mono (by linarith : 1 ≤ 4*√t) n
  have hbl : 4 * √t * s < (b : ℝ) + 1 := Nat.lt_floor_add_one _
  have hb : 0 < b := by
    have : (0 : ℝ) < b := by linarith
    exact_mod_cast this
  have hej : j + cnt t n = n := Nat.sub_add_cancel (le_of_not_ge hk)
  have h₁ : meanT a n ≤ s := mean_floor hn le_rfl le_rfl
  have h₂ : meanT b j ≤ s := mean_floor hn (by omega) hba
  have ha : (a : ℝ) ≤ s := by simpa [a,cnt,s] using Nat.floor_le hs.le
  have hpos : 0 ≤ meanT b j := mul_nonneg (Nat.cast_nonneg j) (rate_pos b).le
  have hg : √t*s ≤ gap a n b j := by
    unfold gap meanS
    linarith
  have hg' := lt_of_lt_of_le (by positivity : 0 < √t*s) hg
  rw [add_div]
  exact (finite_upper hn hej hb hba hg').trans
    (add_le_add (stat_decay ht' hs hb hbk hka) (error_decay ht' hts.le h₁ h₂ hg))

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

open MeasureTheory Filter Topology

def sliceL {n : ℕ} (π : Equiv.Perm (Fin n)) : ℝ → ℝ :=
  (Set.Ioo 0 ((firstMin π : ℝ) / scaleN n)).indicator (1 : ℝ → ℝ)

def survival (n : ℕ) (t : ℝ) :=
  (∑ π : Equiv.Perm (Fin n), sliceL π t) / (n.factorial : ℝ)

def limitTail := (Set.Ioi 0).indicator (fun t : ℝ => Real.exp (-t) / (1+t))

def envelope : ℝ → ℝ := (Set.Ioc 0 2).indicator (1 : ℝ → ℝ) +
  (Set.Ioi 2).indicator (fun t : ℝ => ((32:ℝ)^4+4) / t^2)

lemma surv_actual {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 0 < n) :
    survival n t = actual n (cnt t n) := by
  rw [actual,Fintype.expect_eq_sum_div_card,Fintype.card_perm,Fintype.card_fin,survival]
  congr 1
  refine sum_congr rfl ?_
  intro π _
  have hs := scale_pos hn
  have he : t ∈ Set.Ioo 0 ((firstMin π : ℝ) / scaleN n) ↔ cnt t n < firstMin π := by
    rw [Set.mem_Ioo,and_iff_right ht,lt_div_iff₀ hs,cnt,Nat.floor_lt (mul_nonneg ht.le hs.le)]
  by_cases h : cnt t n < firstMin π
  · rw [sliceL,Set.indicator_of_mem (he.mpr h),mark_yes h]
    rfl
  rw [sliceL,Set.indicator_of_notMem (mt he.mp h),mark_no h]

lemma surv_nonneg (n : ℕ) (t : ℝ) : 0 ≤ survival n t := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  refine sum_nonneg (fun π _ => ?_)
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

lemma surv_zero {t : ℝ} (h : ¬ 0 < t) (n : ℕ) : survival n t = 0 := by
  have E (π : Equiv.Perm (Fin n)) : sliceL π t = 0 :=
    Set.indicator_of_notMem (fun mem => h mem.1) _
  simp [survival,E]

lemma surv_tendsto (t : ℝ) : Tendsto (fun n => survival n t) atTop (𝓝 (limitTail t)) := by
  by_cases ht : 0 < t
  · rw [limitTail,Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
    refine (actual_lim ht).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    exact (surv_actual ht hn).symm
  simp only [surv_zero ht,limitTail,Set.indicator_of_notMem (show t ∉ Set.Ioi 0 from ht)]
  exact tendsto_const_nhds

lemma envelope_int : Integrable envelope := by
  apply Integrable.add
  · apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact integrableOn_const (by simp [Real.volume_Ioc])
  apply (integrable_indicator_iff measurableSet_Ioi).mpr
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) (by norm_num : (0:ℝ) < 2)
  refine IntegrableOn.congr_fun (hi.const_mul ((32:ℝ)^4+4)) ?_ measurableSet_Ioi
  intro t ht
  have ht' : 0 ≤ t := le_trans (by norm_num : (0:ℝ) ≤ 2) (Set.mem_Ioi.mp ht).le
  dsimp only
  rw [Real.rpow_neg ht',Real.rpow_two,div_eq_mul_inv]

lemma surv_envelope (n : ℕ) (t : ℝ) : survival n t ≤ envelope t := by
  rw [envelope,Pi.add_apply]
  by_cases ht : 0 < t
  · by_cases hn : 0 < n
    · rw [surv_actual ht hn]
      by_cases hs : 2 < t
      · rw [Set.indicator_of_notMem (show t ∉ Set.Ioc 0 2 from fun h => hs.not_ge h.2),
          Set.indicator_of_mem (Set.mem_Ioi.mpr hs),zero_add]
        exact actual_decay hn hs
      rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨ht,le_of_not_gt hs⟩),
        Set.indicator_of_notMem (show t ∉ Set.Ioi 2 from hs), add_zero]
      exact actual_one _ _
    have h0 : survival n t = 0 := by
      have : n = 0 := by omega
      simp [this,survival,sliceL,scaleN]
    rw [h0]
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      (Set.indicator_nonneg (fun _ _ => by positivity) _)
  rw [surv_zero ht]
  exact add_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    (Set.indicator_nonneg (fun _ _ => by positivity) _)

end CyclicLIS

namespace CyclicLIS
open Finset OMA.S_mo_510614

open MeasureTheory Filter Topology

lemma slice_int {n : ℕ} (π : Equiv.Perm (Fin n)) : Integrable (sliceL π) := by
  apply (integrable_indicator_iff measurableSet_Ioo).mpr
  exact integrableOn_const (by simp [Real.volume_Ioo])

lemma survival_int (n : ℕ) : Integrable (survival n) :=
  (integrable_finsetSum univ (fun π _ => slice_int π)).div_const _

lemma layer (n : ℕ) : (∫ t : ℝ, survival n t) = expected n / Real.sqrt n := by
  have h (π : Equiv.Perm (Fin n)) :
      (∫ t : ℝ, sliceL π t) = (firstMin π : ℝ) / scaleN n := by
    rw [sliceL,integral_indicator_one measurableSet_Ioo,
      Real.volume_real_Ioo_of_le (show 0 ≤ (firstMin π : ℝ)/scaleN n from
        div_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)), sub_zero]
  simp only [survival,integral_div]
  rw [integral_finsetSum univ (fun π _ => slice_int π)]
  simp only [h,← Finset.sum_div,expected,scaleN]
  ring

lemma surv_dom (n : ℕ) (x : ℝ) : ‖survival n x‖ ≤ envelope x := by
  rw [Real.norm_eq_abs,abs_of_nonneg (surv_nonneg n x)]
  exact surv_envelope n x

def egConstant : ℝ := ∫ t : ℝ, limitTail t

lemma eg_pos : 0 < egConstant := by
  have hf (x : ℝ) : 0 ≤ limitTail x := ge_of_tendsto' (surv_tendsto x) (fun n => surv_nonneg n x)
  have hm : AEStronglyMeasurable limitTail volume :=
    aestronglyMeasurable_of_tendsto_ae _ (fun n => (survival_int n).aestronglyMeasurable)
      (Eventually.of_forall surv_tendsto)
  have hi : Integrable limitTail := by
    apply envelope_int.mono' hm
    filter_upwards with x
    exact le_of_tendsto' (surv_tendsto x).norm (fun n => surv_dom n x)
  have he : Function.support limitTail = Set.Ioi 0 := by
    ext x
    by_cases hx : 0 < x
    · have h' : 1 + x ≠ 0 := by positivity
      simp [Function.mem_support,limitTail,hx,h',Real.exp_ne_zero]
    simp [Function.mem_support,limitTail,hx]
  apply (integral_pos_iff_support_of_nonneg hf hi).mpr
  rw [he,Real.volume_Ioi]
  exact ENNReal.zero_lt_top

theorem mean_limit :
    Tendsto (fun n : ℕ => expected n / Real.sqrt n) atTop (𝓝 egConstant) := by
  have h := tendsto_integral_of_dominated_convergence envelope
    (fun n => (survival_int n).aestronglyMeasurable) envelope_int
    (fun n => Eventually.of_forall (surv_dom n)) (Eventually.of_forall surv_tendsto)
  simpa only [layer,egConstant] using h

end CyclicLIS

-- Step mo-510614.R1.H1: hypothesis H1 of reduction mo-510614.R1 (convergence of the
-- survival fractions to exp(-t)/(1+t) for t > 0). Vendored root proof above: the
-- root's own lemma CyclicLIS.surv_tendsto gives the limit for every t, and the
-- step is its restriction to t > 0 (the indicator of Ioi 0 is 1 there).
theorem OMA.solution : OMA.R_mo_510614_R1.H1 := by
  unfold OMA.R_mo_510614_R1.H1
  intro t ht
  have hl : CyclicLIS.limitTail t = Real.exp (-t) / (1 + t) := by
    rw [CyclicLIS.limitTail, Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
  have h := CyclicLIS.surv_tendsto t
  rw [hl] at h
  exact h
