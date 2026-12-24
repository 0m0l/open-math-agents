import OMAReductions.R_mse_5154430_R2

namespace OMA.R_mse_5154430_R2_H2_R1

/-- Even tail (`10002 ≤ n`, `Even n`). -/
def H1 : Prop :=
  ∀ n : ℕ, 10001 ≤ n → Even n →
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p ≤ n ^ 2 + (n + 1) / 2

/-- Odd tail (`10001 ≤ n`, `Odd n`). -/
def H2 : Prop :=
  ∀ n : ℕ, 10001 ≤ n → Odd n →
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p ≤ n ^ 2 + (n + 1) / 2

theorem main : H1 → H2 → OMA.R_mse_5154430_R2.H2 := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he
  · exact h2 n hn ho

end OMA.R_mse_5154430_R2_H2_R1
