import OMAReductions.R_oeis_a269304_R3_H1_R1

/-!
Split tail 4 ≤ m at m = 304.
-/

namespace OMA.R_oeis_a269304_R3_H1_R1_H2_R1

open OMA.S_oeis_a269304

def H1 : Prop :=
  ∀ m : ℕ, 4 ≤ m → m ≤ 304 → 8 ∣ m → (¬ ∃ e : ℕ, m = 2 ^ e) →
    (∃ d : ℕ, d ∣ m ∧ max 1 (m.primeFactors.sup id) < d ∧ (d - 1).Prime) →
    ∃ i j : ℕ, (step^[i]) m = (step^[j]) (m + 1)

def H2 : Prop :=
  ∀ m : ℕ, 304 < m → 8 ∣ m → (¬ ∃ e : ℕ, m = 2 ^ e) →
    (∃ d : ℕ, d ∣ m ∧ max 1 (m.primeFactors.sup id) < d ∧ (d - 1).Prime) →
    ∃ i j : ℕ, (step^[i]) m = (step^[j]) (m + 1)

theorem main : H1 → H2 → OMA.R_oeis_a269304_R3_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 304
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_oeis_a269304_R3_H1_R1_H2_R1
