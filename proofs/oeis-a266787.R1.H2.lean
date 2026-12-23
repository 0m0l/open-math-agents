import OMAReductions.R_oeis_a266787_R1
import Mathlib

-- Step oeis-a266787.R1.H2: the g.f., from the explicit Rule 61 rows (recurrence for n > 10, values for n <= 10).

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

open OMA.S_oeis_a266787 in
lemma recur : ∀ n : ℕ, 10 < n →
    (a n : ℤ) = 11001 * a (n - 2) - 10011000 * a (n - 4) + 10000000 * a (n - 6) := by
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

open OMA.S_oeis_a266787 PowerSeries in
lemma coeff_prod (n : ℕ) :
    coeff n (PowerSeries.mk (fun n => (a n : ℚ)) *
      (1 - C (11001 : ℚ) * X ^ 2 + C (10011000 : ℚ) * X ^ 4 - C (10000000 : ℚ) * X ^ 6)) =
    (a n : ℚ) - 11001 * (if 2 ≤ n then (a (n - 2) : ℚ) else 0) +
      10011000 * (if 4 ≤ n then (a (n - 4) : ℚ) else 0) -
      10000000 * (if 6 ≤ n then (a (n - 6) : ℚ) else 0) := by
  have h : PowerSeries.mk (fun n => (a n : ℚ)) *
      (1 - C (11001 : ℚ) * X ^ 2 + C (10011000 : ℚ) * X ^ 4 - C (10000000 : ℚ) * X ^ 6) =
      PowerSeries.mk (fun n => (a n : ℚ)) - C (11001 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 2)
      + C (10011000 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 4)
      - C (10000000 : ℚ) * (PowerSeries.mk (fun n => (a n : ℚ)) * X ^ 6) := by ring
  rw [h]
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk]

open OMA.S_oeis_a266787 in
lemma small_vals : (a 0 : ℚ) = 1 ∧ (a 1 : ℚ) = 11 ∧ (a 2 : ℚ) = 1100 ∧ (a 3 : ℚ) = 1010111 ∧
    (a 4 : ℚ) = 1111000 := by
  have h0 : a 0 = 1 := by decide
  have h1 : a 1 = 11 := by decide
  have h2 : a 2 = 1100 := by decide
  have h3 : a 3 = 1010111 := by decide
  have h4 : a 4 = 1111000 := by decide
  simp [h0, h1, h2, h3, h4]

end OMA_A266787

open OMA_A266787 OMA.S_oeis_a266787 PowerSeries in
theorem OMA.solution : OMA.R_oeis_a266787_R1.H2 := by
  have hD : ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X) * (1 - 1000 * X ^ 2) : ℚ⟦X⟧) =
      1 - C (11001 : ℚ) * X ^ 2 + C (10011000 : ℚ) * X ^ 4 - C (10000000 : ℚ) * X ^ 6 := by
    simp only [map_ofNat]; ring
  have hN : (1 + 11 * X - 9901 * X ^ 2 + 889100 * X ^ 3 - 979100 * X ^ 4 + 7891000 * X ^ 5 - 109001000 * X ^ 6 + 1090110000 * X ^ 7 + 9990000 * X ^ 8 - 1100000000 * X ^ 9 + 100000000 * X ^ 10 : ℚ⟦X⟧) =
      1 + C (11 : ℚ) * X - C (9901 : ℚ) * X ^ 2 + C (889100 : ℚ) * X ^ 3 - C (979100 : ℚ) * X ^ 4 +
      C (7891000 : ℚ) * X ^ 5 - C (109001000 : ℚ) * X ^ 6 + C (1090110000 : ℚ) * X ^ 7 +
      C (9990000 : ℚ) * X ^ 8 - C (1100000000 : ℚ) * X ^ 9 + C (100000000 : ℚ) * X ^ 10 := by
    simp only [map_ofNat]
  show PowerSeries.mk (fun n => (a n : ℚ)) = _
  rw [hD, hN, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  ext n
  rw [coeff_prod]
  simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_one]
  obtain ⟨v0, v1, v2, v3, v4⟩ := small_vals
  by_cases hn : 10 < n
  · have r := recur n hn
    have r' : (a n : ℚ) = 11001 * a (n - 2) - 10011000 * a (n - 4) + 10000000 * a (n - 6) := by
      exact_mod_cast r
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
    simp only [show n ≠ 0 by omega, show n ≠ 1 by omega, show n ≠ 2 by omega, show n ≠ 3 by omega,
      show n ≠ 4 by omega, show n ≠ 5 by omega, show n ≠ 6 by omega, show n ≠ 7 by omega,
      show n ≠ 8 by omega, show n ≠ 9 by omega, show n ≠ 10 by omega, if_false]
    linarith
  · have q5 : (a 5 : ℚ) = 11010001111 := by
      have e : 9 * (a 5 : ℤ) = 9 * 11010001111 := by
        rw [show (5 : ℕ) = 2 * 0 + 5 from rfl, odd_val]; norm_num
      have : (a 5 : ℤ) = 11010001111 := by omega
      exact_mod_cast this
    have q7 : (a 7 : ℚ) = 111010001111111 := by
      have e : 9 * (a 7 : ℤ) = 9 * 111010001111111 := by
        rw [show (7 : ℕ) = 2 * 1 + 5 from rfl, odd_val]; norm_num
      have : (a 7 : ℤ) = 111010001111111 := by omega
      exact_mod_cast this
    have q9 : (a 9 : ℚ) = 1111010001111111111 := by
      have e : 9 * (a 9 : ℤ) = 9 * 1111010001111111111 := by
        rw [show (9 : ℕ) = 2 * 2 + 5 from rfl, odd_val]; norm_num
      have : (a 9 : ℤ) = 1111010001111111111 := by omega
      exact_mod_cast this
    have q6 : (a 6 : ℚ) = 1111010000 := by
      have : (a 6 : ℤ) = 1111010000 := by
        rw [show (6 : ℕ) = 2 * 0 + 6 from rfl, even_val]; norm_num
      exact_mod_cast this
    have q8 : (a 8 : ℚ) = 1111010000000 := by
      have : (a 8 : ℤ) = 1111010000000 := by
        rw [show (8 : ℕ) = 2 * 1 + 6 from rfl, even_val]; norm_num
      exact_mod_cast this
    have q10 : (a 10 : ℚ) = 1111010000000000 := by
      have : (a 10 : ℤ) = 1111010000000000 := by
        rw [show (10 : ℕ) = 2 * 2 + 6 from rfl, even_val]; norm_num
      exact_mod_cast this
    interval_cases n
    all_goals
      simp only [v0, v1, v2, v3, v4, q5, q6, q7, q8, q9, q10, Nat.reduceSub, Nat.reduceLeDiff,
        if_true, if_false, Nat.ofNat_pos, Nat.one_lt_ofNat, OfNat.ofNat_ne_zero]
      norm_num
