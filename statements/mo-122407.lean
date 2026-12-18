import Mathlib

/-!
# Coarea formula in a subelliptic context

Source: https://mathoverflow.net/questions/122407

The question asks for a coarea formula involving derivatives along smooth
Hörmander vector fields on Euclidean space. The comments specify the level sets
of a single real-valued function. We state the scalar C¹ version as a
measure disintegration with respect to Lebesgue measure on the level parameter.

Let X₁, …, Xₖ be smooth vector fields on ℝⁿ. The Hörmander condition
means that the values at each point of all iterated Lie brackets of the
fields, including the fields themselves, span ℝⁿ. For a C¹ function
u : ℝⁿ → ℝ, there is a measurable family of positive measures σₜ carried
by {x : u(x) = t and |∇ₓu(x)| > 0} for almost every t. For every
nonnegative Borel function w,

  ∫ w(x) |∇ₓu(x)| dx = ∫ (∫ w(x) dσₜ(x)) dt,

where |∇ₓu(x)| is the square root of the sum of squares of du(x)[Xᵢ(x)].
Both integrals may be infinite. The same family works for every weight.

The family is expressed as a kernel. Its composition with Lebesgue measure
on the level parameter gives the pushforward of the horizontal-gradient
weighted volume to the graph (u(x), x).
-/

namespace OMA.S_mo_122407

open MeasureTheory ProbabilityTheory
open scoped ENNReal ContDiff

abbrev Point (n : ℕ) := Fin n → ℝ

/-- Fields obtained by iterating the vector-field Lie bracket. -/
inductive BracketWord {n k : ℕ} (X : Fin k → Point n → Point n) :
    (Point n → Point n) → Prop
  | field (i : Fin k) : BracketWord X (X i)
  | bracket {V W : Point n → Point n} :
      BracketWord X V → BracketWord X W → BracketWord X (VectorField.lieBracket ℝ V W)

/-- The values of the bracket words span the tangent space at every point. -/
def Hormander {n k : ℕ} (X : Fin k → Point n → Point n) : Prop :=
  ∀ x : Point n,
    Submodule.span ℝ {v | ∃ V, BracketWord X V ∧ V x = v} = ⊤

/-- Euclidean norm of the horizontal derivatives, as a density. -/
noncomputable def horizontalJacobian {n k : ℕ} (X : Fin k → Point n → Point n)
    (u : Point n → ℝ) (x : Point n) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.sqrt (∑ i, (fderiv ℝ u x (X i x)) ^ 2))

theorem main :
    ∀ {n k : ℕ} (X : Fin k → Point n → Point n),
    (∀ i, ContDiff ℝ (↑(⊤ : ℕ∞) : ℕ∞ω) (X i)) → Hormander X →
    ∀ (u : Point n → ℝ), ContDiff ℝ 1 u →
    ∃ σ : Kernel ℝ (Point n), IsSFiniteKernel σ ∧
      (∀ᵐ t ∂(volume : Measure ℝ),
        ∀ᵐ x ∂σ t, u x = t ∧ 0 < horizontalJacobian X u x) ∧
      (∀ (w : Point n → ℝ≥0∞), Measurable w →
        (∫⁻ x, w x * horizontalJacobian X u x ∂volume) =
          ∫⁻ t, (∫⁻ x, w x ∂σ t) ∂volume) ∧
      Measure.compProd (volume : Measure ℝ) σ =
        (volume.withDensity (horizontalJacobian X u)).map (fun x => (u x, x)) := by
  sorry

end OMA.S_mo_122407
