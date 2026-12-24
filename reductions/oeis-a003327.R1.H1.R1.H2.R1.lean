import OMAReductions.R_oeis_a003327_R1_H1_R1

namespace OMA.R_oeis_a003327_R1_H1_R1_H2_R1

/-- Residue class `n % 3 = 0` of `oeis-a003327.R1.H1.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 3 = 0 → 7373170279914 < n → n % 2 = 0 →
    (∀ q d : ℕ, 1 < d → n = q*d^3 → q ≤ 7373170279850) → 7373170280034 < n →
    ∃ m k u v : ℕ, u < m ∧ v < k ∧
      n / 2 = m^3 + k^3 + 3*(m*u^2 + k*v^2)

/-- Residue class `n % 3 = 1` of `oeis-a003327.R1.H1.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 3 = 1 → 7373170279914 < n → n % 2 = 0 →
    (∀ q d : ℕ, 1 < d → n = q*d^3 → q ≤ 7373170279850) → 7373170280034 < n →
    ∃ m k u v : ℕ, u < m ∧ v < k ∧
      n / 2 = m^3 + k^3 + 3*(m*u^2 + k*v^2)

/-- Residue class `n % 3 = 2` of `oeis-a003327.R1.H1.R1.H2`. -/
def H3 : Prop :=
  ∀ n : ℕ, n % 3 = 2 → 7373170279914 < n → n % 2 = 0 →
    (∀ q d : ℕ, 1 < d → n = q*d^3 → q ≤ 7373170279850) → 7373170280034 < n →
    ∃ m k u v : ℕ, u < m ∧ v < k ∧
      n / 2 = m^3 + k^3 + 3*(m*u^2 + k*v^2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a003327_R1_H1_R1.H2 := by
  intro h1 h2 h3 n
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with hm | hm | hm
  · exact h1 n hm
  · exact h2 n hm
  · exact h3 n hm

end OMA.R_oeis_a003327_R1_H1_R1_H2_R1
