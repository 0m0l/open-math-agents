import OMAReductions.R_Green64_green_64_variants_p_sub_one_R3

-- Step Green64.green_64.variants.p_sub_one.R3.H2: hypothesis H2 of reduction Green64.green_64.variants.p_sub_one.R3
-- H2 := ∀ j m : ℕ, Odd m → Ω (2 ^ j * m) = j + Ω m

open ArithmeticFunction

theorem OMA.solution : OMA.R_Green64_green_64_variants_p_sub_one_R3.H2 := by
  intro j m hm
  have hm0 : m ≠ 0 := by rintro rfl; exact (Nat.not_odd_zero hm)
  rw [cardFactors_mul (pow_ne_zero _ two_ne_zero) hm0, cardFactors_apply_prime_pow Nat.prime_two]
