import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1_H2_R1

/-!
Credit: @eltociear

The product constraints alone suffice. For 22 ≤ c and z ≥ c + 3, clearing
denominators shows (1 + 5/z)^5 ≤ (z+1)/(z-2-c), since the difference is a
polynomial with nonnegative coefficients in c - 22 and z - c - 3. Multiplying
over S gives (2501/2500)^5 < 2101/2097, which is false.
-/

namespace OddPrimeCardinality

private lemma key {z c : ℕ} (hz : c + 3 ≤ z) (hc : 21 < c) :
    (1 + 5 / (z : ℚ)) ^ 5 ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - c) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hc
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hz
  push_cast
  rw [add_div' _ _ _ (by positivity), div_pow, div_le_div_iff₀ (by positivity) (by ring_nf; positivity),
    ← sub_nonneg]
  ring_nf
  positivity

end OddPrimeCardinality

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R3_H1_R1_H2_R1.H1 := by
  refine ⟨21, fun _ _ _ S _ h hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ lo _ _ _ => ?_⟩
  by_contra! hc
  have := Finset.prod_le_prod (s := S) (fun z _ => by positivity)
    fun z hz => OddPrimeCardinality.key (h z hz).2 hc
  rw [Finset.prod_pow] at this
  linarith [pow_lt_pow_left₀ lo (by norm_num) (by norm_num : 5 ≠ 0)]
