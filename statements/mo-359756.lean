import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Complementability of divergence-free vector fields in their bidual

MathOverflow question 359756
https://mathoverflow.net/questions/359756
Credit: @deepqntm
-/

namespace OMA.S_mo_359756

open MeasureTheory

private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private noncomputable abbrev VectorFields (n : ℕ) := Lp (E n) 1 (volume : Measure (E n))

/-- The test pairing is the integral of `Dφ(x)` applied to the vector field at `x`.
Smooth compactly supported tests have bounded derivative, so the pairing with an
`L¹` field is integrable. The defining set is already a linear subspace. -/
private noncomputable def DivergenceFree (n : ℕ) : Submodule ℝ (VectorFields n) :=
  Submodule.span ℝ {F | ∀ φ : E n → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ →
    let pairing : E n → ℝ := fun x => fderiv ℝ φ x (F x)
    Integrable pairing volume ∧ ∫ x, pairing x ∂volume = 0}

/-- Does the canonical embedding of the distributionally divergence-free
subspace of `L¹(ℝⁿ; ℝⁿ)` into its bidual have a bounded linear left inverse? -/
theorem main :
    ∀ n : ℕ, 1 < n →
      let N := DivergenceFree n
      ∃ P : StrongDual ℝ (StrongDual ℝ N) →L[ℝ] N,
        Function.LeftInverse P (NormedSpace.inclusionInDoubleDual ℝ N) := by
  sorry

end OMA.S_mo_359756
