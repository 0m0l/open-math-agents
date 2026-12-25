import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R1_H2_R1

/-!
Split tail 4 ≤ k at k = 304.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R1_H2_R1_H2_R1

open Filter

def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → k ≤ 304 → ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 (4 ^ n) →
    (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ A) →
    n ^ 3 * A.card < 4 ^ n

def H2 : Prop :=
  ∀ k : ℕ, 304 < k → ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℕ,
    A ⊆ Finset.Icc 1 (4 ^ n) →
    (∀ a d : ℕ, 0 < d → ∃ i < k, a + i * d ∉ A) →
    n ^ 3 * A.card < 4 ^ n

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 304
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R2_H2_R1_H2_R1_H2_R1
