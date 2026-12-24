import OMAReductions.R_mse_3369746_R1

open OMA.S_mse_3369746 Filter
namespace OMA.R_mse_3369746_R1_H1_R1

/-- Even case of `mse-3369746.R1.H1`. -/
def H1 : Prop :=
  ∀ j : ℕ, Even j → 1 ≤ j → ∀ k ∈ Finset.Icc j (j + 5), ∀ k' ∈ Finset.Icc j (j + 5), k' ≠ k →
    ∀ᶠ x in atTop, k % 6 = 3 → count k x < count k' x

/-- Odd case of `mse-3369746.R1.H1`. -/
def H2 : Prop :=
  ∀ j : ℕ, Odd j → 1 ≤ j → ∀ k ∈ Finset.Icc j (j + 5), ∀ k' ∈ Finset.Icc j (j + 5), k' ≠ k →
    ∀ᶠ x in atTop, k % 6 = 3 → count k x < count k' x

theorem main : H1 → H2 → OMA.R_mse_3369746_R1.H1 := by
  intro h1 h2 j
  rcases Nat.even_or_odd j with he | ho
  · exact h1 j he
  · exact h2 j ho

end OMA.R_mse_3369746_R1_H1_R1
