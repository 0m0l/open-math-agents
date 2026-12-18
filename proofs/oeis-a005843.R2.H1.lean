import OMAReductions.R_oeis_a005843_R2
import Mathlib

theorem OMA.solution : OMA.R_oeis_a005843_R2.H1 := by
  have h : ∀ n < 52, 3 ≤ n → ∃ p ∈ Finset.range (2 * n + 1), ∃ q ∈ Finset.range (2 * n + 1),
      p.Prime ∧ q.Prime ∧ p + q = 2 * n := by
    decide +kernel
  exact fun n h3 h51 => h n (by omega) h3
