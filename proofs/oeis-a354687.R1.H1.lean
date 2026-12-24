import OMAReductions.R_oeis_a354687_R1

-- Source: Scott R. Shannon, OEIS A354687.
-- Credit: Sudharsan Rajendiran (statement), @eltociear (R1 and the large multiple argument).
open OMA.S_oeis_a354687

private theorem front : ∀ n, (terms n).length = n + 2 ∧ 1 < (terms n).getD 0 0 ∧ ∀ x ∈ terms n, 1 ≤ x
  | 0 => by decide
  | n + 1 => by
    have ⟨_, h, _⟩ := front n
    have : 2 ≤ next (terms n) := by
      generalize terms n = l at *
      set b := l.sum + (diffs l).sum
      have : b + l.getD 0 0 < (b + 2) * l.getD 0 0 := by nlinarith
      refine le_csInf ⟨(b + 2) * l.getD 0 0, by omega, ?_, by simpa, ?_⟩
        fun k h => h.2.2.1.trans_le (Nat.gcd_le_left _ h.1)
      all_goals intro hm; have := List.le_sum_of_mem hm; omega
    simp_all [terms]; omega

theorem OMA.solution : OMA.R_oeis_a354687_R1.H1 := by
  intro n (hn : 1 ≤ n)
  rw [a, if_neg, List.getD_eq_getElem _ _ (by simp [(front n).1]; omega)]
  exact (front n).2.2 _ (by simp)
  omega
