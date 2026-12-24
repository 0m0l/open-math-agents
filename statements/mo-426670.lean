import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Abel

/-!
# Preconditioning by a hierarchical predictor

Source: https://mathoverflow.net/questions/426670 (Yaroslav Bulatov)
Credit: @samuelkahessay

The mathematical question is how to use an imperfect hierarchical linear
predictor in a convergent iteration. We give a two-level construction.
B = S + U V combines direct predictions S with k shared latent summaries
V z and loadings U. The diagonal is zero to exclude self-prediction.
Each column of Aᵀ is a training sample. Scale each prediction residual
by the reciprocal of its fitted sum of squares, as in the question.

The row test compares the residuals' correlations with the data columns
to the diagonal model. It is a sufficient, directly computable certificate
for the undamped iteration. We ask for the resulting geometric error bound
and convergence to the least-squares solution, including consistent Ax = y.
-/

namespace OMA.S_mo_426670

open Matrix Filter Topology

abbrev Mat (m n : ℕ) := Matrix (Fin m) (Fin n) ℝ

noncomputable def precond {m n : ℕ} (A : Mat m n) (B : Mat n n) : Mat n m :=
  let R := (1 - B) * Aᵀ
  diagonal (fun i => (∑ j, (R i j) ^ 2)⁻¹) * R

theorem main :
    ∀ (m n k : ℕ) (A : Mat m n) (S : Mat n n) (U : Mat n k) (V : Mat k n),
      let B := S + U * V
      (∀ i, B i i = 0) →
      let P := precond A B
      ∀ q : ℝ, 0 ≤ q → q < 1 →
      (∀ i, (∑ j, |(1 - P * A : Mat n n) i j|) ≤ q) →
      ∀ (y : Fin m → ℝ) (x : Fin n → ℝ), Aᵀ *ᵥ (y - A *ᵥ x) = 0 →
      ∀ (z : ℕ → Fin n → ℝ), (∀ r, z (r+1) = z r + P *ᵥ (y - A *ᵥ z r)) →
      ∀ C : ℝ, 0 ≤ C → (∀ i, |z 0 i - x i| ≤ C) →
        (∀ r i, |z r i - x i| ≤ q ^ r * C) ∧ Tendsto z atTop (𝓝 x) := by
  sorry

end OMA.S_mo_426670
