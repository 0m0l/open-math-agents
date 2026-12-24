import OMAReductions.R_mse_3897185_R2_H1_R1

namespace OMA.R_mse_3897185_R2_H1_R1_H1_R1

/-- Even case of `mse-3897185.R2.H1.R1.H1`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 4 ≤ n → n % 3 ≠ 2 → (2 * n - 1).Prime → n % 4 = 0 →
    (∀ b : ℕ, n ≠ 4 * b ^ 4) →
    (∀ b d : ℕ, 3 ≤ d → Odd d → d ∣ n → n ≠ b ^ d) →
    (∀ q : ℕ, q.Prime → q ∣ n + 1 → ¬ orderOf (-2 : ZMod q) ∣ n) →
    ¬ Nat.Prime ((n - 1) ^ n + n)

/-- Odd case of `mse-3897185.R2.H1.R1.H1`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 4 ≤ n → n % 3 ≠ 2 → (2 * n - 1).Prime → n % 4 = 0 →
    (∀ b : ℕ, n ≠ 4 * b ^ 4) →
    (∀ b d : ℕ, 3 ≤ d → Odd d → d ∣ n → n ≠ b ^ d) →
    (∀ q : ℕ, q.Prime → q ∣ n + 1 → ¬ orderOf (-2 : ZMod q) ∣ n) →
    ¬ Nat.Prime ((n - 1) ^ n + n)

theorem main : H1 → H2 → OMA.R_mse_3897185_R2_H1_R1.H1 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_mse_3897185_R2_H1_R1_H1_R1
