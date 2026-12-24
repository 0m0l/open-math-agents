import Mathlib

/-!
# sl(2)-type singular fibres of the symplectic and odd orthogonal Hitchin system

Johannes Horn, *sl(2)-type singular fibres of the symplectic and odd orthogonal
Hitchin system*, Section 2 (the sp(2n,C)-discriminant), Example labelled
exam:disc:sp(4,C) for Sp(4,C).
https://arxiv.org/abs/2011.02192

Credit: @pankajarm

For an element H = diag(h1, h2, -h2, -h1) of the Cartan subalgebra of sp(4,C), whose
characteristic polynomial is x^4 + a2 x^2 + a4 (stated below, with a2 = -(h1^2 + h2^2)
and a4 = h1^2 h2^2), the paper computes the sp-discriminant
disc_sp = det times disc_sp^red = a4 (a2^2 - 4 a4), where disc_sp^red is the product
over the short roots of -(e_i + e_j)^2 (e_i - e_j)^2, and the sl(4,C)-discriminant
of the characteristic polynomial, a4 (a2^2 - 4 a4)^2. Here det is the determinant of H,
h1^2 h2^2. The paper states the sl(4,C)-discriminant and the product over all eight
roots of sp(4,C) up to a nonzero scalar; below they are stated with the exact
scalar 16: the product over all roots pm 2 e_i, pm e1 pm e2 evaluated at H is
16 a4 (a2^2 - 4 a4), and the product over i less than j of the squared differences of
the eigenvalues is 16 a4 (a2^2 - 4 a4)^2.
-/

namespace OMA.S_arxiv_2011_02192

open Polynomial

theorem main : ∀ h1 h2 : ℂ,
    let μ : Fin 4 → ℂ := ![h1, h2, -h2, -h1]
    let a2 : ℂ := -(h1 ^ 2 + h2 ^ 2)
    let a4 : ℂ := h1 ^ 2 * h2 ^ 2
    (Matrix.diagonal μ).charpoly = X ^ 4 + C a2 * X ^ 2 + C a4 ∧
    (Matrix.diagonal μ).det * ((-(h1 + h2) ^ 2) * (-(h1 - h2) ^ 2)) = a4 * (a2 ^ 2 - 4 * a4) ∧
    (2 * h1) * (-2 * h1) * (2 * h2) * (-2 * h2) * (h1 + h2) * (-(h1 + h2)) * (h1 - h2) *
        (-(h1 - h2)) = 16 * (a4 * (a2 ^ 2 - 4 * a4)) ∧
    (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, (μ i - μ j) ^ 2) = 16 * (a4 * (a2 ^ 2 - 4 * a4) ^ 2) := by
  sorry

end OMA.S_arxiv_2011_02192
