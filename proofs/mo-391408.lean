import OMAStatements.S_mo_391408

open scoped BigOperators ArithmeticFunction.Moebius
open OMA.S_mo_391408

theorem OMA.solution : type_of% @OMA.S_mo_391408.main := by
  intro N q a _ S M
  -- Subtract the diagonal from the full double sum.
  -- adapted from `offSum_eq` in mo-339532.lean
  have hOff : offDiagonal S = M ^ 2 - ∑ n ∈ S, (μ n) ^ 2 := by
    change (∑ n ∈ S, ∑ m ∈ S.erase n, μ n * μ m) = _
    rw [pow_two, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    simpa only [pow_two] using
      (Finset.sum_erase_eq_sub (f := fun m => μ n * μ m) hn)
  -- The square of the Möbius function is the squarefree indicator.
  simp only [ArithmeticFunction.moebius_sq, Finset.sum_boole] at hOff
  have hle : ((S.filter Squarefree).card : ℤ) ≤ S.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset Squarefree S)
  refine ⟨hOff, ?_, ?_⟩
  · rw [hOff]
    exact sub_le_sub_left hle _
  · rw [hOff]
    exact sub_le_self _ (Int.natCast_nonneg _)
