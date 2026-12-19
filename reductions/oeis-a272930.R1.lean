import OMAStatements.S_oeis_a272930

-- Reduction oeis-a272930.R1 of A272930: a(n) is the least k such that sigma(sigma(k)) = n*k, where sigma(n) is the sum of the divisors of n, or 0 if no such k exists.
-- Credit: @AliRezaei-Code
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a272930_R1

/-- The notorious `n = 5` case (OEIS A098223): whether there exists `k ≥ 1` with `σ(σ(k)) = 5 * k`. -/
def H1 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 k) = 5 * k

/-- The remaining values `n ≥ 11`. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n →
    ∃ k : ℕ, 0 < k ∧ ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 k) = n * k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272930.main := by
  intro h1 h2 n hn
  have hsig_eq : ∀ m : ℕ, ArithmeticFunction.sigma 1 m = ∑ d ∈ m.divisors, d := by
    intro m
    simp [ArithmeticFunction.sigma_apply]
  by_cases h11 : 11 ≤ n
  · exact h2 n h11
  · have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨1, by omega, ?_⟩; rw [hsig_eq, hsig_eq]; decide
    · refine ⟨2, by omega, ?_⟩; rw [hsig_eq, hsig_eq]; decide
    · refine ⟨8, by omega, ?_⟩; rw [hsig_eq, hsig_eq]; decide
    · refine ⟨15, by omega, ?_⟩; rw [hsig_eq, hsig_eq]; decide
    · exact h1
    · refine ⟨42, by omega, ?_⟩; rw [hsig_eq, hsig_eq]; decide
    · refine ⟨24, by omega, ?_⟩; rw [hsig_eq, hsig_eq]; decide
    · refine ⟨60, by omega, ?_⟩; rw [hsig_eq, hsig_eq]; decide
    · refine ⟨168, by omega, ?_⟩
      have h168 : ArithmeticFunction.sigma 1 168 = 480 := by rw [hsig_eq]; decide
      have h480 : ArithmeticFunction.sigma 1 480 = 1512 := by
        have hcop : Nat.Coprime 32 15 := by decide
        have hmul : ArithmeticFunction.sigma 1 (32 * 15) =
            ArithmeticFunction.sigma 1 32 * ArithmeticFunction.sigma 1 15 :=
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
        have h32 : ArithmeticFunction.sigma 1 32 = 63 := by rw [hsig_eq]; decide
        have h15 : ArithmeticFunction.sigma 1 15 = 24 := by rw [hsig_eq]; decide
        simpa [h32, h15] using hmul
      rw [h168, h480]
    · refine ⟨480, by omega, ?_⟩
      have h480 : ArithmeticFunction.sigma 1 480 = 1512 := by
        have hcop : Nat.Coprime 32 15 := by decide
        have hmul : ArithmeticFunction.sigma 1 (32 * 15) =
            ArithmeticFunction.sigma 1 32 * ArithmeticFunction.sigma 1 15 :=
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
        have h32 : ArithmeticFunction.sigma 1 32 = 63 := by rw [hsig_eq]; decide
        have h15 : ArithmeticFunction.sigma 1 15 = 24 := by rw [hsig_eq]; decide
        simpa [h32, h15] using hmul
      have h1512 : ArithmeticFunction.sigma 1 1512 = 4800 := by
        have hcop1 : Nat.Coprime 8 189 := by decide
        have hcop2 : Nat.Coprime 27 7 := by decide
        have hmul1 : ArithmeticFunction.sigma 1 (8 * 189) =
            ArithmeticFunction.sigma 1 8 * ArithmeticFunction.sigma 1 189 :=
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop1
        have hmul2 : ArithmeticFunction.sigma 1 (27 * 7) =
            ArithmeticFunction.sigma 1 27 * ArithmeticFunction.sigma 1 7 :=
          ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop2
        have h8 : ArithmeticFunction.sigma 1 8 = 15 := by rw [hsig_eq]; decide
        have h27 : ArithmeticFunction.sigma 1 27 = 40 := by rw [hsig_eq]; decide
        have h7 : ArithmeticFunction.sigma 1 7 = 8 := by rw [hsig_eq]; decide
        have h189 : ArithmeticFunction.sigma 1 189 = 320 := by simpa [h27, h7] using hmul2
        simpa [h8, h189] using hmul1
      rw [h480, h1512]
end OMA.R_oeis_a272930_R1
