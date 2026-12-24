import Mathlib

/-!
# A uniform bounded-variation estimate for a truncated integral

Source [MathOverflow 425441](https://mathoverflow.net/questions/425441).
-/

namespace OMA.S_mo_425441

open MeasureTheory
open scoped BigOperators ENNReal RealInnerProductSpace

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The divergence of a smooth vector field, computed in the standard orthonormal basis. -/
noncomputable def divergence {n : ℕ} (φ : Euclidean n → Euclidean n) (x : Euclidean n) : ℝ :=
  ∑ i : Fin n, (fderiv ℝ φ x (EuclideanSpace.single i 1)) i

/-- Total variation defined by testing against smooth compactly supported matrix fields of
pointwise Frobenius norm at most one. The rows of the test matrix are the fields `φ i`. -/
noncomputable def totalVariation {n : ℕ} (g : Euclidean n → Euclidean n) : ℝ≥0∞ :=
  sSup {v | ∃ φ : Fin n → Euclidean n → Euclidean n,
    (∀ i, ContDiff ℝ ⊤ (φ i) ∧ HasCompactSupport (φ i)) ∧
    (∀ x, (∑ i, ‖φ i x‖ ^ 2) ≤ 1) ∧
    v = ENNReal.ofReal (∫ x, ∑ i, g x i * divergence (φ i) x)}

/-- The integral over pairs at Euclidean distance between `ε` and `1/2`. -/
noncomputable def truncatedIntegral {n : ℕ} (ε : ℝ)
    (f : Euclidean n → ℝ) (g : Euclidean n → Euclidean n) : ℝ :=
  ∫ p in {p : Euclidean n × Euclidean n | ε ≤ ‖p.1 - p.2‖ ∧ ‖p.1 - p.2‖ ≤ 1 / 2},
    f p.1 * f p.2 * (⟪g p.1 - g p.2, p.1 - p.2⟫ / ‖p.1 - p.2‖ ^ (n + 2))
    ∂((volume : Measure (Euclidean n)).prod volume)

/-- Does the estimate hold with a constant depending only on dimension, uniformly over
positive cutoffs? We normalize $\|f\|_\infty\le 1$. Scaling gives the factor
$\|f\|_\infty^2$ for general $f$. The cutoff, compact support of $f$, and integrability of
$g$ ensure that the kernel is absolutely integrable on the domain of integration. -/
theorem main :
    ∀ n : ℕ, 0 < n → ∃ C : ℝ, 0 < C ∧
      ∀ (f : Euclidean n → ℝ) (g : Euclidean n → Euclidean n),
        Measurable f → HasCompactSupport f →
        (∀ᵐ x ∂(volume : Measure (Euclidean n)), |f x| ≤ 1) →
        Integrable g → totalVariation g < ⊤ →
        ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
          |truncatedIntegral ε f g| ≤ C * (totalVariation g).toReal := by
  sorry

end OMA.S_mo_425441
