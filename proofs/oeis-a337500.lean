import OMAStatements.S_oeis_a337500

-- Problem: A337500: a(n) is the number of ballot sequences of length n tied or won by at most 3 votes.
-- Upstream: formal-conjectures statements/oeis-a337500.lean:0 (declaration OMA.S_oeis_a337500.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Same argument as the merged proof: only three (n even) or four (n odd) binomials survive, which gives
-- a(2m) = (3m+1) C(2m,m)/(m+1) and a(2m+1) = 4(2m+1) C(2m,m)/(m+2); with
-- C(2m+2,m+1) = 2(2m+1) C(2m,m)/(m+1) the recurrence is a rational identity in each parity.

open OMA.S_oeis_a337500 Finset in
theorem even337500 (m : ℕ) : (a (2 * m) : ℚ) = (3 * m + 1) * Nat.centralBinom m / (m + 1) := by
  rcases m with _ | p
  · norm_num [a]
  rw [eq_div_iff (by positivity), a, ← sum_filter, show (range _).filter _ = {p, p + 1, p + 2} by
      ext k; simp only [mem_filter, mem_range, mem_insert, mem_singleton]; constructor <;> intro h <;> omega,
    sum_insert (by simp), sum_insert (by simp), sum_singleton,
    Nat.choose_symm_of_eq_add (by omega : 2 * (p + 1) = p + 2 + p), Nat.centralBinom_eq_two_mul_choose]
  have hr := Nat.choose_succ_right_eq (2 * (p + 1)) p
  rw [show 2 * (p + 1) - p = p + 2 by omega] at hr
  qify at hr
  push_cast
  linear_combination (-2) * hr

open OMA.S_oeis_a337500 Finset in
theorem odd337500 (m : ℕ) :
    (a (2 * m + 1) : ℚ) = 4 * (2 * m + 1) * Nat.centralBinom m / (m + 2) := by
  rcases m with _ | p
  · norm_num [a, sum_range_succ]
  rw [eq_div_iff (by positivity), a, ← sum_filter, show (range _).filter _ = {p, p + 1, p + 2, p + 3} by
      ext k; simp only [mem_filter, mem_range, mem_insert, mem_singleton]; constructor <;> intro h <;> omega,
    sum_insert (by simp), sum_insert (by simp), sum_insert (by simp), sum_singleton,
    Nat.choose_symm_of_eq_add (by omega : 2 * (p + 1) + 1 = p + 3 + p),
    Nat.choose_symm_of_eq_add (by omega : 2 * (p + 1) + 1 = p + 2 + (p + 1)), Nat.centralBinom_eq_two_mul_choose]
  have hr := Nat.choose_succ_right_eq (2 * (p + 1) + 1) p
  have hc := Nat.choose_mul_succ_eq (2 * (p + 1)) (p + 1)
  rw [show 2 * (p + 1) + 1 - p = p + 3 by omega] at hr
  rw [show 2 * (p + 1) + 1 - (p + 1) = p + 2 by omega] at hc
  qify at hr hc
  push_cast
  linear_combination (-2) * hr - 4 * hc

open OMA.S_oeis_a337500 in
theorem OMA.solution : type_of% @OMA.S_oeis_a337500.main := by
  intro n hn
  have c (m : ℕ) : (Nat.centralBinom (m + 1) : ℚ) = 2 * (2 * m + 1) * Nat.centralBinom m / (m + 1) := by
    rw [eq_div_iff (by positivity)]
    have := Nat.succ_mul_centralBinom_succ m
    qify at this
    linear_combination this
  qify
  obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m + 3 ∨ n = 2 * m + 4 := ⟨(n - 3) / 2, by omega⟩
  rw [show 2 * m + 3 - 1 = 2 * (m + 1) by omega, show 2 * m + 3 - 2 = 2 * m + 1 by omega,
    show 2 * m + 3 - 3 = 2 * m by omega, show 2 * m + 3 = 2 * (m + 1) + 1 by omega]
  on_goal 2 => rw [show 2 * m + 4 - 1 = 2 * (m + 1) + 1 by omega, show 2 * m + 4 - 2 = 2 * (m + 1) by omega,
    show 2 * m + 4 - 3 = 2 * m + 1 by omega, show 2 * m + 4 = 2 * (m + 2) by omega]
  all_goals simp only [even337500, odd337500, c]; push_cast; field_simp; ring
