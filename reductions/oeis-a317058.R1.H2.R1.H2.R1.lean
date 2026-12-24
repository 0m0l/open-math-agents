import OMAReductions.R_oeis_a317058_R1_H2_R1

/-!
Split tail 2 ≤ m at m = 300.
-/

namespace OMA.R_oeis_a317058_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 2 ≤ m → m ≤ 300 → ¬ m.Prime → Squarefree m → ¬ (∀ p : ℕ, p.Prime → p ∣ m → (p - 1) ∣ (m - 1) ∧ p ∣ (m / p - 1))

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ¬ m.Prime → Squarefree m → ¬ (∀ p : ℕ, p.Prime → p ∣ m → (p - 1) ∣ (m - 1) ∧ p ∣ (m / p - 1))

theorem main : H1 → H2 → OMA.R_oeis_a317058_R1_H2_R1.H2 := by
  intro h1 h2 m hm hnp hsf
  by_cases hle : m ≤ 300
  · exact h1 m hm hle hnp hsf
  · exact h2 m (by omega) hnp hsf

end OMA.R_oeis_a317058_R1_H2_R1_H2_R1
