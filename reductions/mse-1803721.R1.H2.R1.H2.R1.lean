import OMAReductions.R_mse_1803721_R1_H2_R1

namespace OMA.R_mse_1803721_R1_H2_R1_H2_R1

/-- Residue class `n % 3 = 0` of `mse-1803721.R1.H2.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 3 = 0 → 1 < n → Odd n → ¬9 ∣ n → ¬IsPrimePow n →
  (∀ p : ℕ, p.Prime → 5 ≤ p → p < 128 → ¬p ∣ n) →
  (∀ p m e : ℕ, p.Prime → 128 ≤ p → n = m*p^(e+1) → 4 < m ∧ p ∣ (3^m + 2^m + 1 : ℕ) ∧ p^2 ∣ (3^(m*p) + 2^(m*p) + 1 : ℕ)) → ¬n^2 ∣ (3^n + 2^n + 1 : ℕ)

/-- Residue class `n % 3 = 1` of `mse-1803721.R1.H2.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → 1 < n → Odd n → ¬9 ∣ n → ¬IsPrimePow n →
  (∀ p : ℕ, p.Prime → 5 ≤ p → p < 128 → ¬p ∣ n) →
  (∀ p m e : ℕ, p.Prime → 128 ≤ p → n = m*p^(e+1) → 4 < m ∧ p ∣ (3^m + 2^m + 1 : ℕ) ∧ p^2 ∣ (3^(m*p) + 2^(m*p) + 1 : ℕ)) → ¬n^2 ∣ (3^n + 2^n + 1 : ℕ)

/-- Residue class `n % 3 = 2` of `mse-1803721.R1.H2.R1.H2`. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 3 = 2 → 1 < n → Odd n → ¬9 ∣ n → ¬IsPrimePow n →
  (∀ p : ℕ, p.Prime → 5 ≤ p → p < 128 → ¬p ∣ n) →
  (∀ p m e : ℕ, p.Prime → 128 ≤ p → n = m*p^(e+1) → 4 < m ∧ p ∣ (3^m + 2^m + 1 : ℕ) ∧ p^2 ∣ (3^(m*p) + 2^(m*p) + 1 : ℕ)) → ¬n^2 ∣ (3^n + 2^n + 1 : ℕ)

theorem main : H1 → H2 → H3 → OMA.R_mse_1803721_R1_H2_R1.H2 := by
  intro h1 h2 h3 n
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · exact h1 n hm
  · exact h2 n hm
  · exact h3 n hm

end OMA.R_mse_1803721_R1_H2_R1_H2_R1
