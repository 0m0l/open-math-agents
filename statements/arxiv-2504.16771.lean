import Mathlib

/-!
# Projective Variety Recovery from Unknown Linear Projections

Source: https://arxiv.org/abs/2504.16771 , Lemma lemma::Fn-1 (Section on fundamental
matrices, subsection Construction / From fundamental matrices to projections).
Credit: @pankajarm

What is stated: let M_i = [Mbar_i, m_i] (i = 1, 2) be projection matrices from P^n to
P^(n-1) over the complex numbers, written in block form with Mbar_i an invertible n by n
matrix and m_i a column; a point of P^n is a pair (x, t) with x in C^n, and
M_i (x, t) = Mbar_i x + t m_i. Put H = Mbar_2 Mbar_1^(-1) and
e_2 = -Mbar_2 Mbar_1^(-1) m_1 + m_2 (the epipole formula of the lemma). Then
(1) O_1 = (-Mbar_1^(-1) m_1, 1) is the centre of the first projection: M_1 O_1 = 0, and
every (x, t) with M_1 (x, t) = 0 is a scalar multiple of O_1;
(2) the second epipole, the image of the first centre under the second projection, is
M_2 O_1 = e_2;
(3) for every point Q = (x, t), its two images p_1 = M_1 Q and p_2 = M_2 Q satisfy
p_2 = H p_1 + t e_2, so p_2 lies on the line joining e_2 and H p_1; this is the relation
F_(n-1) p_1 ~ e_2 join H p_1 of the lemma, i.e. F_(n-1) ~ [e_2]_join Mbar_2 Mbar_1^(-1).
Reading choices: the join (exterior product) form of F_(n-1) is replaced by the explicit
linear relation p_2 = H p_1 + t e_2 from which the paper's proof reads it off; vectors are
Fin n to C and the extra homogeneous coordinate is t.
Asks left out: none beyond the exterior algebra packaging.
How it is settled: proved by direct matrix computation in the proof file.
-/

namespace OMA.S_arxiv_2504_16771

open Matrix

theorem main : ∀ (n : ℕ) (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ) (m₁ m₂ : Fin n → ℂ),
    IsUnit A₁.det → IsUnit A₂.det →
    ((A₁ *ᵥ (-(A₁⁻¹ *ᵥ m₁)) + (1 : ℂ) • m₁ = 0 ∧
        ∀ (x : Fin n → ℂ) (t : ℂ), A₁ *ᵥ x + t • m₁ = 0 →
          ∃ c : ℂ, x = c • (-(A₁⁻¹ *ᵥ m₁)) ∧ t = c * 1) ∧
      A₂ *ᵥ (-(A₁⁻¹ *ᵥ m₁)) + (1 : ℂ) • m₂ = -((A₂ * A₁⁻¹) *ᵥ m₁) + m₂ ∧
      ∀ (x : Fin n → ℂ) (t : ℂ),
        A₂ *ᵥ x + t • m₂ =
          (A₂ * A₁⁻¹) *ᵥ (A₁ *ᵥ x + t • m₁) + t • (-((A₂ * A₁⁻¹) *ᵥ m₁) + m₂)) := by
  sorry

end OMA.S_arxiv_2504_16771
