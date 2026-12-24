import OMAReductions.R_mse_1426354_R1_H2_R1

open OMA.S_mse_1426354
namespace OMA.R_mse_1426354_R1_H2_R1_H2_R1

/-- Even case of `mse-1426354.R1.H2.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 1 ≤ n → 2 * n < ArithmeticFunction.sigma 1 n →
  (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n

/-- Odd case of `mse-1426354.R1.H2.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1 ≤ n → 2 * n < ArithmeticFunction.sigma 1 n →
  (ArithmeticFunction.sigma 1 n : ℝ) ≤ upperBound n

theorem main : H1 → H2 → OMA.R_mse_1426354_R1_H2_R1.H2 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_mse_1426354_R1_H2_R1_H2_R1
