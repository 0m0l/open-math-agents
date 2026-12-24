import Mathlib

/-!
# Jacobian bound for the local Steklov domain deformation

Alberto Ferrero and Pier Domenico Lamberti, *Spectral stability for a class
of fourth order Steklov problems under domain perturbations*,
Section 3.2, equations (24)–(25).
https://arxiv.org/abs/2103.04202

The cubic cutoff flattens the perturbed graph on each vertical fiber.
The local deformation fixes the horizontal coordinates, so its Jacobian
has an identity block and a zero upper right block. The lower left
block can be arbitrary in the determinant estimate.
-/

namespace OMA.S_arxiv_2103_04202

theorem main :
    ∀ (n : ℕ) (horizontal : Matrix (Fin 1) (Fin n) ℝ)
      (g perturbed κ K x : ℝ),
      0 < κ → 6 < K → |perturbed - g| < κ → x ≤ perturbed →
      let lower := perturbed - K * κ
      let flatten (y : ℝ) := y - (perturbed - g) * max ((y - lower) / (K * κ)) 0 ^ 3
      let jacobian := Matrix.fromBlocks 1 0 horizontal !![deriv flatten x]
      (1 / 2 : ℝ) ≤ jacobian.det ∧ jacobian.det ≤ (3 / 2 : ℝ) := by
  sorry

end OMA.S_arxiv_2103_04202
