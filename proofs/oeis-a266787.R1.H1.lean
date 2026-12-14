import OMAReductions.R_oeis_a266787_R1
import Mathlib

-- Step oeis-a266787.R1.H1: explicit Rule 61 rows for t >= 5, closed forms of a(n), then the recurrence.

namespace OMA_A266787

open OMA.S_oeis_a266787

lemma state_succ (t : ℕ) (i : ℤ) :
    state (t + 1) i = rule (state t (i - 1)) (state t i) (state t (i + 1)) := rfl

lemma bg : ∀ t : ℕ, ∀ i : ℤ, (t : ℤ) < |i| → state t i = (t % 2 == 1)
  | 0, i, h => by
      have : i ≠ 0 := by intro hi; subst hi; simp at h
      simp [state, this]
  | t + 1, i, h => by
      push_cast at h
      rw [lt_abs] at h
      rw [state_succ, bg t (i - 1) (by rw [lt_abs]; omega), bg t i (by rw [lt_abs]; omega),
        bg t (i + 1) (by rw [lt_abs]; omega)]
      rcases Nat.mod_two_eq_zero_or_one t with h2 | h2
      · have h3 : (t + 1) % 2 = 1 := by omega
        rw [h2, h3]; decide
      · have h3 : (t + 1) % 2 = 0 := by omega
        rw [h2, h3]; decide

def E (j : ℤ) : Bool := decide (j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 5)
def O (j : ℤ) : Bool := !decide (j = -1 ∨ j = 1 ∨ j = 2 ∨ j = 3)

lemma key1 (j : ℤ) : rule (E (j - 1)) (E j) (E (j + 1)) = O j := by
  by_cases hlo : j ≤ -3
  · simp only [E, O]
    rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega),
      decide_eq_false (by omega)]
    decide
  by_cases hhi : 7 ≤ j
  · simp only [E, O]
    rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega),
      decide_eq_false (by omega)]
    decide
  interval_cases j <;> decide

lemma key2 (j : ℤ) : rule (O (j - 1)) (O j) (O (j + 1)) = E (j + 1) := by
  by_cases hlo : j ≤ -3
  · simp only [E, O]
    rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega),
      decide_eq_false (by omega)]
    decide
  by_cases hhi : 6 ≤ j
  · simp only [E, O]
    rw [decide_eq_false (by omega), decide_eq_false (by omega), decide_eq_false (by omega),
      decide_eq_false (by omega)]
    decide
  interval_cases j <;> decide

lemma base5 (i : ℤ) : state 5 i = O (i + 2) := by
  by_cases h : (5 : ℤ) < |i|
  · rw [bg 5 i (by exact_mod_cast h)]
    rw [lt_abs] at h
    simp only [O]
    rw [decide_eq_false (by omega)]
    decide
  · rw [not_lt, abs_le] at h
    obtain ⟨h1, h2⟩ := h
    interval_cases i <;> decide

lemma odd_form : ∀ m : ℕ, ∀ i : ℤ, state (2 * m + 5) i = O (i + (m + 2 : ℕ))
  | 0, i => by simpa using base5 i
  | m + 1, i => by
      have ih := odd_form m
      have hev : ∀ i : ℤ, state (2 * m + 6) i = E (i + (m + 3 : ℕ)) := by
        intro i
        rw [show 2 * m + 6 = (2 * m + 5) + 1 by omega, state_succ, ih, ih, ih]
        have := key2 (i + (m + 2 : ℕ))
        push_cast at this ⊢
        rw [show i - 1 + (m + 2) = i + (m + 2) - 1 by ring,
          show i + 1 + (m + 2) = i + (m + 2) + 1 by ring, this]
        congr 1; ring
      rw [show 2 * (m + 1) + 5 = (2 * m + 6) + 1 by omega, state_succ, hev, hev, hev]
      have := key1 (i + (m + 3 : ℕ))
      push_cast at this ⊢
      rw [show i - 1 + (m + 3) = i + (m + 3) - 1 by ring,
        show i + 1 + (m + 3) = i + (m + 3) + 1 by ring, this]
      congr 1
      try ring

lemma even_form (m : ℕ) (i : ℤ) : state (2 * m + 6) i = E (i + (m + 3 : ℕ)) := by
  rw [show 2 * m + 6 = (2 * m + 5) + 1 by omega, state_succ, odd_form, odd_form, odd_form]
  have := key2 (i + (m + 2 : ℕ))
  push_cast at this ⊢
  rw [show i - 1 + (m + 2) = i + (m + 2) - 1 by ring,
    show i + 1 + (m + 2) = i + (m + 2) + 1 by ring, this]
  congr 1; ring


lemma a_int (n : ℕ) : (a n : ℤ) =
    ∑ k ∈ Finset.range (2 * n + 1), if state n ((k : ℤ) - n) then (10 : ℤ) ^ (2 * n - k) else 0 := by
  unfold a; push_cast; rfl

lemma even_val (m : ℕ) : (a (2 * m + 6) : ℤ) =
    10 ^ (3 * m + 9) + 10 ^ (3 * m + 8) + 10 ^ (3 * m + 7) + 10 ^ (3 * m + 6) + 10 ^ (3 * m + 4) := by
  rw [a_int, ← Finset.sum_filter]
  have hf : (Finset.range (2 * (2 * m + 6) + 1)).filter
      (fun k : ℕ => state (2 * m + 6) ((k : ℤ) - ((2 * m + 6 : ℕ) : ℤ)) = true) =
      {m + 3, m + 4, m + 5, m + 6, m + 8} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      even_form, E, decide_eq_true_eq]
    push_cast
    omega
  rw [hf]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  rw [show 2 * (2 * m + 6) - (m + 3) = 3 * m + 9 by omega,
    show 2 * (2 * m + 6) - (m + 4) = 3 * m + 8 by omega,
    show 2 * (2 * m + 6) - (m + 5) = 3 * m + 7 by omega,
    show 2 * (2 * m + 6) - (m + 6) = 3 * m + 6 by omega,
    show 2 * (2 * m + 6) - (m + 8) = 3 * m + 4 by omega]
  ring

lemma odd_val (m : ℕ) : 9 * (a (2 * m + 5) : ℤ) =
    10 ^ (4 * m + 11) - 1 - 9 * (10 ^ (3 * m + 8) + 10 ^ (3 * m + 6) + 10 ^ (3 * m + 5) +
      10 ^ (3 * m + 4)) := by
  rw [a_int]
  set N := 2 * (2 * m + 5) + 1
  have htot := Finset.sum_filter_add_sum_filter_not (Finset.range N)
      (fun k : ℕ => state (2 * m + 5) ((k : ℤ) - ((2 * m + 5 : ℕ) : ℤ)) = true)
      (fun k : ℕ => (10 : ℤ) ^ (2 * (2 * m + 5) - k))
  rw [Finset.sum_filter, Finset.sum_filter] at htot
  have hsplit : (∑ k ∈ Finset.range N,
      if state (2 * m + 5) ((k : ℤ) - ((2 * m + 5 : ℕ) : ℤ)) = true then
        (10 : ℤ) ^ (2 * (2 * m + 5) - k) else 0) =
      (∑ k ∈ Finset.range N, (10 : ℤ) ^ (2 * (2 * m + 5) - k)) -
      ∑ k ∈ Finset.range N, if ¬ state (2 * m + 5) ((k : ℤ) - ((2 * m + 5 : ℕ) : ℤ)) = true then
        (10 : ℤ) ^ (2 * (2 * m + 5) - k) else 0 := by
    rw [← htot]; ring
  rw [hsplit, ← Finset.sum_filter]
  have hf : (Finset.range N).filter
      (fun k : ℕ => ¬ state (2 * m + 5) ((k : ℤ) - ((2 * m + 5 : ℕ) : ℤ)) = true) =
      {m + 2, m + 4, m + 5, m + 6} := by
    ext k
    simp only [N, Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton,
      odd_form, O, Bool.not_eq_true', decide_eq_false_iff_not, not_not]
    push_cast
    omega
  rw [hf]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton]
  rw [show 2 * (2 * m + 5) - (m + 2) = 3 * m + 8 by omega,
    show 2 * (2 * m + 5) - (m + 4) = 3 * m + 6 by omega,
    show 2 * (2 * m + 5) - (m + 5) = 3 * m + 5 by omega,
    show 2 * (2 * m + 5) - (m + 6) = 3 * m + 4 by omega]
  have hrefl : (∑ k ∈ Finset.range N, (10 : ℤ) ^ (2 * (2 * m + 5) - k)) =
      ∑ k ∈ Finset.range N, (10 : ℤ) ^ k := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    congr 1; simp only [N] at hk ⊢; omega
  have hgeom := geom_sum_mul (10 : ℤ) N
  rw [hrefl]
  simp only [N] at hgeom ⊢
  rw [show 2 * (2 * m + 5) + 1 = 4 * m + 11 by ring] at hgeom ⊢
  linear_combination hgeom

end OMA_A266787

open OMA_A266787 OMA.S_oeis_a266787 in
theorem OMA.solution : OMA.R_oeis_a266787_R1.H1 := by
  intro n hn
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 6 := ⟨k - 6, by omega⟩
    subst hk
    have e0 := even_val (m + 3)
    have e1 := even_val (m + 2)
    have e2 := even_val (m + 1)
    have e3 := even_val m
    rw [show m + 6 + (m + 6) = 2 * (m + 3) + 6 by ring,
      show 2 * (m + 3) + 6 - 2 = 2 * (m + 2) + 6 by omega,
      show 2 * (m + 3) + 6 - 4 = 2 * (m + 1) + 6 by omega,
      show 2 * (m + 3) + 6 - 6 = 2 * m + 6 by omega]
    rw [e0, e1, e2, e3]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
    subst hk
    have e0 := odd_val (m + 3)
    have e1 := odd_val (m + 2)
    have e2 := odd_val (m + 1)
    have e3 := odd_val m
    rw [show 2 * (m + 5) + 1 = 2 * (m + 3) + 5 by ring,
      show 2 * (m + 3) + 5 - 2 = 2 * (m + 2) + 5 by omega,
      show 2 * (m + 3) + 5 - 4 = 2 * (m + 1) + 5 by omega,
      show 2 * (m + 3) + 5 - 6 = 2 * m + 5 by omega]
    have h9 : (9 : ℤ) * a (2 * (m + 3) + 5) = 9 * (11001 * a (2 * (m + 2) + 5) -
        10011000 * a (2 * (m + 1) + 5) + 10000000 * a (2 * m + 5)) := by
      linear_combination e0 - 11001 * e1 + 10011000 * e2 - 10000000 * e3
    linarith
