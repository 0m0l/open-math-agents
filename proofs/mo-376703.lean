import OMAStatements.S_mo_376703

open OMA.S_mo_376703 Finset

-- Witnesses 0 and 1: their histograms are concentrated at 0 and at 1, so the sum has only two terms.
-- Upper bound: each term is at most the sum of the two counts, and each histogram sums to p ^ n by fiberwise counting.
theorem OMA.solution : type_of% @OMA.S_mo_376703.main := @fun p n hp _ =>
  ⟨⟨0, 1, fun e => by simpa [histogram, hp.1.ne_zero] using congrFun e 0, by rw [distance, Fintype.sum_eq_add 0 1] <;> simp_all [histogram, two_mul, eq_comm]⟩,
   fun _ ⟨g, h, _, e⟩ => e ▸ (sum_le_sum fun a _ => by rw [abs_le]; omega).trans (by simp [sum_add_distrib, histogram, ← Nat.cast_sum, ← card_eq_sum_card_fiberwise]; omega : ∑ a, (histogram g a + histogram h a : ℤ) ≤ _)⟩
