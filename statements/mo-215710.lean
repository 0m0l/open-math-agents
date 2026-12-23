import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Symmetry, unit diagonal, boundedness, and positive semidefiniteness of Pearson correlation matrices

Source: https://mathoverflow.net/questions/215710 (question body).
The question studies concentration bounds for the sample Pearson correlation matrix
`R_{ij} = ⟨u_i, u_j⟩ / (‖u_i‖ * ‖u_j‖)` of `N` sample vectors. We formalize the four
fundamental matrix properties for any `N : ℕ`, real inner product space `H`
(`NormedAddCommGroup H`, `InnerProductSpace ℝ H`), and nonzero vectors `u : Fin N → H`
(`∀ i, u i ≠ 0`), defining `pearsonCorr u i j := inner ℝ (u i) (u j) / (‖u i‖ * ‖u j‖)`:
(1) symmetry: `pearsonCorr u i j = pearsonCorr u j i`;
(2) unit diagonal: `pearsonCorr u i i = 1`;
(3) boundedness: `|pearsonCorr u i j| ≤ 1`;
(4) positive semidefiniteness: `∀ v : Fin N → ℝ, 0 ≤ ∑ i : Fin N, ∑ j : Fin N, v i * pearsonCorr u i j * v j`.
Credit: @yhay81

Not stated here: sharp non-asymptotic concentration bounds for `sup_{i,j} |ρ̂(X_i, X_j) - ρ(X_i, X_j)|`
of Gaussian samples beyond the naive `N^2` union bound.
-/

namespace OMA.S_mo_215710

noncomputable def pearsonCorr {N : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (u : Fin N → H) (i j : Fin N) : ℝ :=
  inner ℝ (u i) (u j) / (‖u i‖ * ‖u j‖)

theorem main :
    ∀ (N : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
      (u : Fin N → H),
      (∀ i : Fin N, u i ≠ 0) →
      (∀ i j : Fin N, pearsonCorr u i j = pearsonCorr u j i) ∧
      (∀ i : Fin N, pearsonCorr u i i = 1) ∧
      (∀ i j : Fin N, |pearsonCorr u i j| ≤ 1) ∧
      (∀ v : Fin N → ℝ, 0 ≤ ∑ i : Fin N, ∑ j : Fin N, v i * pearsonCorr u i j * v j) := by
  sorry

end OMA.S_mo_215710
