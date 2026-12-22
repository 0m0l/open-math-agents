import OMAReductions.R_Green64_green_64_variants_p_sub_one_R2

-- Step Green64.green_64.variants.p_sub_one.R2.H2
/-! Ω is completely additive: Ω(2m) = Ω 2 + Ω m = 1 + Ω m, which is odd when Ω m is even. -/
open ArithmeticFunction

theorem OMA.solution : OMA.R_Green64_green_64_variants_p_sub_one_R2.H2 := by
  intro m hm he
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  rw [show 2 * m + 1 - 1 = 2 * m by omega, cardFactors_mul two_ne_zero hm0,
    cardFactors_apply_prime Nat.prime_two]
  rw [add_comm]; exact he.add_one
