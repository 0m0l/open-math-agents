import OMAReductions.R_oeis_a356379_R1

/-!
# LORI survivors must have aperiodic itineraries

After the unchanged tail has passed, a surviving column x follows doubling modulo
2n+1, missing n. If the left/right choices repeat with period p, comparing a
trajectory to its p-shift forces it to increase strictly. The same argument for
the reflected coordinate 2n+3-x bounds the increase by 2p, strictly. The increase
is even and determines the next branch, so a period of p rows has at most p-1
states. A collision gives a shorter eventual period.

The two remaining questions concern purely arithmetic trajectories. One asks
whether long strings of left doublings are forced, the other whether they are
possible in a surviving trajectory. Row injectivity and diagonal uniqueness are
proved independently below.
-/

namespace OMA.R_oeis_a356379_R1_H1_R1

open OMA.S_oeis_a356379 Finset

/-- A surviving aperiodic itinerary must admit arbitrarily long blocks of left moves. -/
def H1 : Prop :=
  ∀ (s : ℕ) (x : ℕ → ℕ),
    (∀ n ≥ s, 0 < x n ∧ x n ≤ 2*n ∧ x n ≠ n ∧
      x (n+1) = if x n < n then 2*x n else 2*x n - (2*n+1)) →
    (∀ p : ℕ, 0 < p → ∀ N : ℕ, ∃ n ≥ N, ¬ (x (n+p) < n+p ↔ x n < n)) →
    ∀ L : ℕ, ∃ n ≥ s, ∀ i < L, x (n+i) < n+i

/-- An aperiodic itinerary with arbitrarily long left blocks cannot survive. -/
def H2 : Prop :=
  ∀ (s : ℕ) (x : ℕ → ℕ),
    (∀ n ≥ s, 0 < x n ∧ x n ≤ 2*n ∧ x n ≠ n ∧
      x (n+1) = if x n < n then 2*x n else 2*x n - (2*n+1)) →
    (∀ p : ℕ, 0 < p → ∀ N : ℕ, ∃ n ≥ N, ¬ (x (n+p) < n+p ↔ x n < n)) →
    (∀ L : ℕ, ∃ n ≥ s, ∀ i < L, x (n+i) < n+i) → False

lemma no_growth (u : ℕ → ℕ) (k : ℕ) (hu : 0 < u k)
    (bd : ∀ n ≥ k, u n ≤ 2*n+3) (grow : ∀ n ≥ k, 2*u n ≤ u (n+1)) : False := by
  have h (j : ℕ) : 4 + 4*j ≤ u (k+2+j) := by
    induction j with
    | zero =>
      have := grow k le_rfl
      have := grow (k+1) (by omega)
      change 4 ≤ u (k+1+1)
      omega
    | succ j ih =>
      have := grow (k+2+j) (by omega)
      change 4 + 4*(j+1) ≤ u (k+2+j+1)
      omega
  have := h (2*k+5)
  have := bd (k+2+(2*k+5)) (by omega)
  omega

lemma shift_increases {x : ℕ → ℕ} {b : ℕ → Prop} {s p : ℕ} (hp : 0 < p)
    (bound : ∀ n ≥ s, 0 < x n ∧ x n ≤ 2*n+3)
    (step : ∀ n ≥ s, (b n ∧ x (n+1) = 2*x n) ∨ (¬ b n ∧ x (n+1)+2*n+1 = 2*x n))
    (rep : ∀ n ≥ s, b (n+p) ↔ b n) (k : ℕ) (hk : s ≤ k) :
    x k < x (k+p) := by
  have cmp (n : ℕ) (hn : s ≤ n) :
      (x (n+1+p) + 2*x n = 2*x (n+p) + x (n+1)) ∨
      (x (n+1+p) + 2*x n + 2*p = 2*x (n+p) + x (n+1)) := by
    have h := step (n+p) (by omega)
    rw [show n+p+1 = n+1+p by omega, rep n hn] at h
    rcases h with ⟨h,h'⟩ | ⟨h,h'⟩ <;> rcases step n hn with ⟨q,e⟩ | ⟨q,e⟩ <;> first | contradiction | omega
  have le (n : ℕ) (hn : s ≤ n) : x n ≤ x (n+p) := by
    by_contra! large
    have gt (i : ℕ) (hi : n ≤ i) : x (i+p) < x i := by
      induction i, hi using Nat.le_induction with
      | base => exact large
      | succ i hi ih => have := cmp i (by omega); omega
    apply no_growth (fun j => x j - x (j+p)) n (by omega)
    · intro i hi
      exact (Nat.sub_le _ _).trans (bound _ (by omega)).2
    · intro i hi
      have := cmp i (by omega)
      have := gt i hi
      omega
  by_contra! hj
  have eq (i : ℕ) (hi : k ≤ i) : x (i+p) = x i := by
    induction i, hi using Nat.le_induction with
    | base => exact le_antisymm hj (le k hk)
    | succ i hi ih =>
      have := cmp i (by omega)
      have := le (i+1) (by omega)
      omega
  apply no_growth x k (bound k hk).1 (fun i hi => (bound i (by omega)).2)
  intro i hi
  have e := eq i hi
  have e' := eq (i+1) (by omega)
  have h := step (i+p) (by omega)
  rw [show i+p+1 = i+1+p by omega, rep i (by omega)] at h
  rcases step i (by omega) with ⟨_, hleft⟩ | ⟨hr, hright⟩
  · exact hleft.ge
  · rcases h with ⟨hl, _⟩ | ⟨_, h'⟩
    · exact (hr hl).elim
    · omega

theorem no_periodic_tail (x : ℕ → ℕ) (s : ℕ)
    (run : ∀ n ≥ s, 0 < x n ∧ x n ≤ 2*n ∧ x n ≠ n ∧
      x (n+1) = if x n < n then 2*x n else 2*x n - (2*n+1))
    (p : ℕ) (hp : 0 < p) (N : ℕ) : ∃ n ≥ N, ¬ (x (n+p) < n+p ↔ x n < n) := by
  induction p using Nat.strong_induction_on generalizing N with
  | h p ih =>
    by_contra! periodic
    let a := max s N
    have base (n : ℕ) (hn : a ≤ n) := run n ((le_max_left s N).trans hn)
    have rep (n : ℕ) (hn : a ≤ n) := periodic n ((le_max_right s N).trans hn)
    let b (n : ℕ) := x n < n
    have step (n : ℕ) (hn : a ≤ n) :
        (b n ∧ x (n+1) = 2*x n) ∨ (¬ b n ∧ x (n+1)+2*n+1 = 2*x n) := by
      obtain ⟨_, _, ne, e⟩ := base n hn
      unfold b
      split at e <;> omega
    let z (n : ℕ) := 2*n+3-x n
    have mirror (n : ℕ) (hn : a ≤ n) :
        (¬ b n ∧ z (n+1) = 2*z n) ∨ (¬ ¬ b n ∧ z (n+1)+2*n+1 = 2*z n) := by
      have := (base n hn).2.1
      have := (base (n+1) (by omega)).2.1
      dsimp [z]
      rcases step n hn with ⟨h,e⟩ | ⟨h,e⟩
      · exact Or.inr ⟨not_not.mpr h, by omega⟩
      · exact Or.inl ⟨h, by omega⟩
    let y (n : ℕ) := x (n+p) - x n
    have limits (n : ℕ) (hn : a ≤ n) : 0 < y n ∧ y n < 2*p := by
      have inc := shift_increases hp (fun i hi => ⟨(base i hi).1, by have := (base i hi).2.1; omega⟩)
        step rep n hn
      have dec := shift_increases (x := z) (b := fun i => ¬ b i) hp
        (fun i hi => by have := (base i hi).2.1; dsimp [z]; omega)
        mirror (fun i hi => not_congr (rep i hi)) n hn
      have := (base (n+p) (by omega)).2.1
      have := (base n hn).2.1
      dsimp [z] at dec
      dsimp [y]
      omega
    have evolve (n : ℕ) (hn : a ≤ n) :
        (b n ∧ y (n+1) = 2*y n) ∨ (¬ b n ∧ y (n+1) + 2*p = 2*y n) := by
      have he := step (n+p) (by omega)
      have hrep : b (n+p) ↔ b n := rep n hn
      rw [show n+p+1 = n+1+p by omega, hrep] at he
      have hpos := (limits (n+1) (by omega)).1
      dsimp [y] at hpos ⊢
      rcases step n hn with ⟨h,e⟩ | ⟨h,e⟩
      · exact Or.inl ⟨h, by rcases he with ⟨_,e'⟩ | ⟨h',_⟩; omega; contradiction⟩
      · exact Or.inr ⟨h, by rcases he with ⟨h',_⟩ | ⟨_,e'⟩; contradiction; omega⟩
    have sync (i j : ℕ) (hi : a ≤ i) (hj : a ≤ j) (e : y i = y j) :
        (b i ↔ b j) ∧ y (i+1) = y (j+1) := by
      have := limits (i+1) (by omega)
      have := limits (j+1) (by omega)
      rcases evolve i hi with ⟨bi, ei⟩ | ⟨bi, ei⟩ <;>
        rcases evolve j hj with ⟨bj, ej⟩ | ⟨bj, ej⟩
      · exact ⟨iff_of_true bi bj, by omega⟩
      · omega
      · omega
      · exact ⟨iff_of_false bi bj, by omega⟩
    have even (i : ℕ) (hi : a < i) : y i % 2 = 0 := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      change y (j+1) % 2 = 0
      rcases evolve j (by omega) with ⟨_,e⟩ | ⟨_,e⟩ <;> omega
    have maps : Set.MapsTo (fun i => y i / 2) (Ioc a (a+p) : Finset ℕ) (Ioo 0 p : Finset ℕ) := by
      intro i hi
      obtain ⟨il, _⟩ := mem_Ioc.mp hi
      have hiEven := even i il
      have hiLimits := limits i il.le
      apply mem_Ioo.mpr
      change 0 < y i / 2 ∧ y i / 2 < p
      omega
    obtain ⟨i, hi, j, hj, ne, e⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
      (by rw [Nat.card_Ioo, Nat.card_Ioc]; omega) maps
    rw [mem_Ioc] at hi hj
    have ei := even i hi.1
    have ej := even j hj.1
    have shorter (u v : ℕ) (hu : a < u) (hv : v ≤ a+p) (huv : u < v) (eq : y u = y v) : False := by
      have agree (t : ℕ) : y (u+t) = y (v+t) := by
        induction t with
        | zero => exact eq
        | succ t ht => exact (sync _ _ (by omega) (by omega) ht).2
      obtain ⟨n, hn, hn'⟩ := ih (v-u) (by omega) (by omega) u
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show u+t+(v-u) = v+t by omega] at hn'
      exact hn' (sync _ _ (by omega) (by omega) (agree t)).1.symm
    rcases lt_or_gt_of_ne ne with lt | gt
    · exact shorter i j hi.1 hj.2 lt (by omega)
    · exact shorter j i hj.1 hi.2 gt (by omega)

lemma back (n i : ℕ) : row (n+1) i = row n
    (if i < 2*n then (if i%2=0 then i/2 else n+1+i/2) else i+1) := by
  rw [row]
  split_ifs <;> rfl

lemma row_injective (n : ℕ) : Function.Injective (row n) := by
  induction n with
  | zero => intro i j e; simpa [row] using e
  | succ n ih =>
    intro i j e
    rw [back, back] at e
    have h := ih e
    split_ifs at h <;> omega

lemma gone (n k : ℕ) (lt : n < k) (i : ℕ) : row k i ≠ d n := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [back]
    by_cases he : n = k
    · subst k
      intro h
      have := row_injective n h
      split_ifs at this <;> omega
    · exact ih (by omega) _

lemma diag_injective : Function.Injective d := by
  intro n k e
  rcases lt_trichotomy n k with h | h | h
  · exact (gone n k h k e.symm).elim
  · exact h
  · exact (gone k n h n e).elim

lemma unchanged (n i : ℕ) (hi : 2*n ≤ i) : row n i = n+i+1 := by
  induction n generalizing i with
  | zero => simp [row]
  | succ n ih =>
    rw [back, if_neg (by omega), ih _ (by omega)]
    omega

lemma edge (n : ℕ) : row (n+1) 0 = 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [back, if_pos (by omega), if_pos (by decide)]
    exact ih

lemma exists_position (m : ℕ) (hm : 0 < m) (missing : ∀ n, d n ≠ m) (n : ℕ) :
    ∃ i, row n i = m := by
  induction n with
  | zero => exact ⟨m-1, by simp [row]; omega⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ := ih
    have hn : i ≠ n := by rintro rfl; exact missing _ hi
    obtain ⟨j,hj⟩ : ∃ j : ℕ,
        (if j < 2*n then (if j%2=0 then j/2 else n+1+j/2) else j+1) = i := by
      by_cases hl : i < n
      · exact ⟨2*i, by split_ifs <;> omega⟩
      by_cases hr : i ≤ 2*n
      · exact ⟨2*i-(2*n+1), by split_ifs <;> omega⟩
      exact ⟨i-1, by split_ifs <;> omega⟩
    exact ⟨j, by rw [back, hj, hi]⟩

theorem main : H1 → H2 → OMA.R_oeis_a356379_R1.H1 := by
  intro force exclude m hm hm2
  suffices ∃ n, d n = m by
    obtain ⟨n, hn⟩ := this
    exact ⟨n, hn, fun k hk => diag_injective (hk.trans hn.symm)⟩
  by_contra! missing
  choose x hx using exists_position m hm missing
  have run (n : ℕ) (hn : m ≤ n) : 0 < x n ∧ x n ≤ 2*n ∧ x n ≠ n ∧
      x (n+1) = if x n < n then 2*x n else 2*x n - (2*n+1) := by
    have pos : 0 < x n := by
      by_contra! le
      have he := hx n
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have eq : x k.succ = 0 := Nat.eq_zero_of_le_zero le
      rw [eq, edge] at he
      exact hm2 he.symm
    have bd : x n ≤ 2*n := by
      by_contra! large
      have := (unchanged n (x n) large.le).symm.trans (hx n)
      omega
    have ne : x n ≠ n := by
      intro h
      have e := hx n
      rw [h] at e
      exact missing n e
    refine ⟨pos, bd, ne, ?_⟩
    have he := hx (n+1)
    rw [back] at he
    have eq := row_injective n (he.trans (hx n).symm)
    split_ifs at eq ⊢ <;> omega
  have aperiodic := no_periodic_tail x m run
  exact exclude m x run aperiodic (force m x run aperiodic)

end OMA.R_oeis_a356379_R1_H1_R1
