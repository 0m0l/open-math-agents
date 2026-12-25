import OMAReductions.R_mse_3369746_R1

/-!
Split tail 1 ≤ j at j = 301.
-/

namespace OMA.R_mse_3369746_R1_H2_R1

open OMA.S_mse_3369746 Filter

def H1 : Prop :=
  ∀ j : ℕ, 1 ≤ j → j ≤ 301 → ∀ k ∈ Finset.Icc j (j + 5), ∀ k' ∈ Finset.Icc j (j + 5), k' ≠ k →
    ∀ᶠ x in atTop, k % 6 = 0 → count k' x < count k x

def H2 : Prop :=
  ∀ j : ℕ, 301 < j → ∀ k ∈ Finset.Icc j (j + 5), ∀ k' ∈ Finset.Icc j (j + 5), k' ≠ k →
    ∀ᶠ x in atTop, k % 6 = 0 → count k' x < count k x

theorem main : H1 → H2 → OMA.R_mse_3369746_R1.H2 := by
  intro h1 h2 j hlo
  by_cases hle : j ≤ 301
  · exact h1 j hlo hle
  · exact h2 j (by omega)

end OMA.R_mse_3369746_R1_H2_R1
