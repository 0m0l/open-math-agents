import OMAReductions.R_BetrothedNumbers_infinitely_many_betrothed_R1

-- Step BetrothedNumbers.infinitely_many_betrothed.R1.H1: hypothesis H1 of reduction BetrothedNumbers.infinitely_many_betrothed.R1
-- Credit: @circular-reference-101

namespace BetrothedH1

open ArithmeticFunction

theorem le_sigma (n : ℕ) (hn : 1 ≤ n) : n ≤ ArithmeticFunction.sigma 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors_self n (by omega))

theorem sigma_mul_prime (A p : ℕ) (hp : p.Prime) (hpA : ¬ p ∣ A) :
    ArithmeticFunction.sigma 1 (A * p) = ArithmeticFunction.sigma 1 A * (p + 1) := by
  have hcop : Nat.Coprime A p :=
    (Nat.coprime_comm).mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpA)
  have hsp : ArithmeticFunction.sigma 1 p = p + 1 := by
    have := sigma_one_apply_prime_pow (i := 1) hp
    simpa [Finset.sum_range_succ, add_comm] using this
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsp]

end BetrothedH1

open BetrothedH1 ArithmeticFunction in
theorem OMA.solution : OMA.R_BetrothedNumbers_infinitely_many_betrothed_R1.H1 := by
  intro A B p q hA hB hp hq hpA hqB hlt hP hQ
  have haA := le_sigma A hA
  have hbB := le_sigma B hB
  have hle := hlt.le
  zify [haA, hbB, hle, hA, hB] at hlt hP hQ
  rw [BetrothedNumbers.isBetrothed_iff, sigma_mul_prime A p hp hpA, sigma_mul_prime B q hq hqB]
  have hDne : ((A : ℤ) * B - ((ArithmeticFunction.sigma 1 A : ℕ) - A) * ((ArithmeticFunction.sigma 1 B : ℕ) - B)) ≠ 0 := by linarith
  have e1 : ((ArithmeticFunction.sigma 1 A : ℕ) : ℤ) * (p + 1) = A * p + B * q + 1 := by
    apply mul_left_cancel₀ hDne
    linear_combination (((ArithmeticFunction.sigma 1 A : ℕ) : ℤ) - A) * hP - (B : ℤ) * hQ
  have e2 : ((ArithmeticFunction.sigma 1 B : ℕ) : ℤ) * (q + 1) = A * p + B * q + 1 := by
    apply mul_left_cancel₀ hDne
    linear_combination (((ArithmeticFunction.sigma 1 B : ℕ) : ℤ) - B) * hQ - (A : ℤ) * hP
  constructor
  · exact_mod_cast e1
  · exact_mod_cast e2
