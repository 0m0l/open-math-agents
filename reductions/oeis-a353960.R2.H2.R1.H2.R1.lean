import OMAReductions.R_oeis_a353960_R2_H2_R1

/-!
Split tail 1 < m at m = 301.
-/

namespace OMA.R_oeis_a353960_R2_H2_R1_H2_R1

open OMA.S_oeis_a353960

def H1 : Prop :=
  ∀ m : ℕ, 1 < m → m ≤ 301 → ¬m.Prime → 10 < m / m.divisors.card →
    ¬(∃ p e : ℕ, p.Prime ∧ 1 < e ∧ m = p ^ e) →
    (∀ d : ℕ, d ∣ m → 1 < d → C (m / d) < d) →
    ∃ i : ℕ, a (i + 1) = m

def H2 : Prop :=
  ∀ m : ℕ, 301 < m → ¬m.Prime → 10 < m / m.divisors.card →
    ¬(∃ p e : ℕ, p.Prime ∧ 1 < e ∧ m = p ^ e) →
    (∀ d : ℕ, d ∣ m → 1 < d → C (m / d) < d) →
    ∃ i : ℕ, a (i + 1) = m

theorem main : H1 → H2 → OMA.R_oeis_a353960_R2_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 301
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a353960_R2_H2_R1_H2_R1
