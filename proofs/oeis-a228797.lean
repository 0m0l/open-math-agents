import OMAStatements.S_oeis_a228797
import Mathlib

open OMA.S_oeis_a228797

private lemma rec_a (n : ℕ) : a (n + 4) = a (n + 3) + 3 * a (n + 2) + a (n + 1) := by
  simp [a, state, extend, Columns.total]; ring

private lemma p2 : ∀ n, (a (n + 1) : ℝ) = closedForm (n + 1)
  | 0 => by simp [a, state, Columns.total, closedForm]; ring
  | 1 => by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp [a, state, extend, Columns.total, closedForm]; linear_combination -h2
  | 2 => by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp [a, state, extend, Columns.total, closedForm]; linear_combination -3 * h2
  | m + 3 => by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hr : (a (m + 4) : ℝ) = a (m + 3) + 3 * a (m + 2) + a (m + 1) := by exact_mod_cast rec_a m
    rw [hr, p2 m, p2 (m + 1), p2 (m + 2)]
    unfold closedForm
    linear_combination
      -((1 - Real.sqrt 2) ^ (m + 1) * (2 - Real.sqrt 2) +
        (1 + Real.sqrt 2) ^ (m + 1) * (2 + Real.sqrt 2)) / 2 * h2

private lemma p1 : ∀ n, productCoeff n = if n = 1 then 2 else 0
  | 0 | 1 | 2 | 3 => by decide
  | m + 4 => by have := rec_a m; show a (m + 4) - a (m + 3) - 3 * a (m + 2) - a (m + 1) = 0; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a228797.main :=
  ⟨p1, fun n hn => by obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; exact p2 m⟩
