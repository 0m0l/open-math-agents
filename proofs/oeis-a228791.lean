import OMAStatements.S_oeis_a228791
import Mathlib

open OMA.S_oeis_a228791

private lemma rec_a (n : ℕ) : a (n + 4) = 5 * a (n + 3) - 3 * a (n + 2) := by
  simp [a, state, extend, Rows.total]; ring

private lemma p2 : ∀ n, (a (n + 2) : ℝ) = closedForm (n + 2)
  | 0 => by
    have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    have hpos : (0 : ℝ) < 9 * Real.sqrt 13 := by positivity
    have e2 : a 2 = 8 := by decide
    simp only [e2, closedForm, Nat.cast_ofNat]; rw [eq_div_iff hpos.ne']; linear_combination Real.sqrt 13 * h13
  | 1 => by
    have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    have hpos : (0 : ℝ) < 9 * Real.sqrt 13 := by positivity
    have e3 : a 3 = 36 := by decide
    simp only [e3, closedForm, Nat.cast_ofNat]; rw [eq_div_iff hpos.ne']; linear_combination 2 * Real.sqrt 13 * h13
  | m + 2 => by
    have h13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
    have hr : (a (m + 4) : ℝ) = 5 * a (m + 3) - 3 * a (m + 2) := by exact_mod_cast rec_a m
    rw [hr, p2 m, p2 (m + 1)]
    unfold closedForm
    linear_combination
      (2 / (9 * Real.sqrt 13 * 2 ^ (m + 2)) / 4 *
        ((-11 + Real.sqrt 13) * (5 + Real.sqrt 13) ^ (m + 2) +
          (11 + Real.sqrt 13) * (5 - Real.sqrt 13) ^ (m + 2))) * h13

private lemma p1 : ∀ n, productCoeff n = numeratorCoeff n
  | 0 | 1 | 2 | 3 => by decide
  | m + 4 => by have := rec_a m; show a (m + 4) - 5 * a (m + 3) + 3 * a (m + 2) = 0; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a228791.main :=
  ⟨p1, fun n hn => by obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩; exact p2 m⟩
