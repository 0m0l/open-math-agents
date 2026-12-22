import Mathlib

/-!
# Kaplan-Yorke dimension at the end of the spectrum
Source: https://mathoverflow.net/questions/466405
Use the interpolated partial-sum characterization: take the supremum of the dimensions
in [0,n] at which the linearly interpolated cumulative exponent sum is nonnegative.
Indices in the spectrum start at zero.
-/
namespace OMA.S_mo_466405

noncomputable def ky {n : ℕ} (L : Fin n → ℝ) : ℝ :=
  sSup {d : ℝ | d ∈ Set.Icc 0 (n : ℝ) ∧
    0 ≤ ∑ i, min 1 (max 0 (d - (i.val : ℝ))) * L i}

theorem main : (∀ {n : ℕ} (L : Fin n → ℝ), 0 < ∑ i, L i → ky L = (n : ℝ)) ∧
    (∀ L : Fin 1 → ℝ, 0 < L 0 → ky L = 1) := by
  sorry

end OMA.S_mo_466405
