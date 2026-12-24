import OMAReductions.R_mse_3219050_R2

namespace OMA.R_mse_3219050_R2_H2_R1

/-- Even multiples of 3 (i.e., `6 ∣ n`), where `2 ^ n - n` is even and exceeds `2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ∣ n → 9 < n → Even n → (2 ^ n - n).Prime → ¬ (2 ^ n + n).Prime

/-- Odd multiples of 3 (i.e., `n ≡ 3 (mod 6)`). -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ∣ n → 9 < n → Odd n → (2 ^ n - n).Prime → ¬ (2 ^ n + n).Prime

theorem main : H1 → H2 → OMA.R_mse_3219050_R2.H2 := by
  intro h1 h2 n h3 h9 hp
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n h3 h9 he hp
  · exact h2 n h3 h9 ho hp

end OMA.R_mse_3219050_R2_H2_R1
