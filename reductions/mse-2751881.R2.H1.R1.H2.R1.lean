import OMAReductions.R_mse_2751881_R2_H1_R1

namespace OMA.R_mse_2751881_R2_H1_R1_H2_R1

/-- Even case of `mse-2751881.R2.H1.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 10000000 < n → n % 9 = 4 → (¬ ∃ a b k : ℕ, n = (3*a+1)^3+(3*b+1)^3+54*(k+1)^2+2) → 10002700 < n →
    ∃ s t u v : ℤ, s % 3 = 2 ∧ t % 3 = 2 ∧ 2 ∣ s-3*u ∧ 2 ∣ t-3*v ∧
      4*(n:ℤ) = s^3+t^3+27*(s*u^2+t*v^2)

/-- Odd case of `mse-2751881.R2.H1.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 10000000 < n → n % 9 = 4 → (¬ ∃ a b k : ℕ, n = (3*a+1)^3+(3*b+1)^3+54*(k+1)^2+2) → 10002700 < n →
    ∃ s t u v : ℤ, s % 3 = 2 ∧ t % 3 = 2 ∧ 2 ∣ s-3*u ∧ 2 ∣ t-3*v ∧
      4*(n:ℤ) = s^3+t^3+27*(s*u^2+t*v^2)

theorem main : H1 → H2 → OMA.R_mse_2751881_R2_H1_R1.H2 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_mse_2751881_R2_H1_R1_H2_R1
