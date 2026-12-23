import OMAStatements.S_oeis_a062282

-- Credit: @Solfanbtc

/-! Partition permutations by the number of fixed points, then test parity
once per fiber. -/

open OMA.S_oeis_a062282 Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a062282.main := by
  intro n
  rw [a, card_eq_sum_card_fiberwise (f := fixedPts) (t := range (n + 1))
    fun σ _ => mem_range.mpr (Nat.lt_succ_of_le ((card_filter_le _ _).trans (by simp)))]
  refine sum_congr rfl fun k _ => ?_
  rw [filter_filter, T, chiEven]
  simp only [Nat.even_iff]
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [h, Nat.sub_zero, mul_one]
    congr 1
    exact filter_congr fun σ _ => by
      by_cases e : fixedPts σ = k <;> simp [e, h]
  · rw [h, Nat.sub_self, mul_zero, card_eq_zero, filter_eq_empty_iff]
    rintro σ _ ⟨he, rfl⟩
    omega
