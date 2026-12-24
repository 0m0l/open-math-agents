import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1

open Finset ArithmeticFunction

-- Compare the difference directly with the negated sum on the larger interval.
-- The extra endpoint contributes log 1 = 0.
theorem OMA.solution : OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1.H1 := by
  rintro h _ hn ⟨m, rfl⟩
  rw [← two_mul]
  refine lt_of_lt_of_eq (lt_sub_iff_add_lt.mpr (h m (by omega))) ?_
  rw [sum_filter, sum_filter, sum_filter, ← sum_sub_distrib, ← sum_neg_distrib]
  refine Eq.trans ?_ (sum_subset (Icc_subset_Icc (by decide : (1 : ℕ) ≤ 2) le_rfl) ?_)
  · apply sum_congr rfl
    intro d _
    by_cases hd : Squarefree d
    · rw [moebius_apply_of_squarefree hd]
      rcases Nat.mod_two_eq_zero_or_one (cardFactors d) with e | e
      · simp [hd, e, (Nat.even_iff.mpr e).neg_one_pow, neg_ite]
      · simp [hd, e, (Nat.odd_iff.mpr e).neg_one_pow, neg_div, neg_ite]
    · simp [hd, moebius_eq_zero_of_not_squarefree hd]
  · intro d hd hnot
    simp only [mem_Icc] at hd hnot
    obtain rfl : d = 1 := by omega
    simp
