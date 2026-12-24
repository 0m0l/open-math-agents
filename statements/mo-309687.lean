import Mathlib

/-!
# An inversion-symmetry obstruction for Laurent majorants

Source: https://mathoverflow.net/questions/309687/

We address the convergence and rate questions under the stated simultaneous
inversion invariance. The Laurent majorants are real valued on the torus.
Conjugating the coefficients as part of the involution would instead impose the
usual reality condition, without forcing invariance of the values under inversion.

The witness is the ordinary bivariate polynomial 3 + i(z₁ + z₂). It is
nowhere zero on the torus. For this witness there is a positive gap independent
of both degree bounds, even for continuous real-valued inversion-invariant
majorants.
-/

open MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_309687

abbrev Torus := Circle × Circle

noncomputable instance : MeasurableSpace Torus := borel Torus
instance : BorelSpace Torus := ⟨rfl⟩

noncomputable abbrev torusHaar : Measure Torus :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts Torus)

noncomputable def witness (z : Torus) : ℂ :=
  3 + Complex.I * ((z.1 : ℂ) + (z.2 : ℂ))

noncomputable def logarithm (z : Torus) : ℝ := Real.log ‖witness z‖

def HasLaurentDegrees (N₁ N₂ : ℕ) (P : C(Torus, ℝ)) : Prop :=
  ∃ c : (ℤ × ℤ) →₀ ℂ,
    (∀ k ∈ c.support, k.1.natAbs ≤ N₁ ∧ k.2.natAbs ≤ N₂) ∧
    ∀ z : Torus, (P z : ℂ) =
      ∑ k ∈ c.support, c k * (z.1 : ℂ) ^ k.1 * (z.2 : ℂ) ^ k.2

theorem main :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ N₁ N₂ : ℕ, ∀ P : C(Torus, ℝ), HasLaurentDegrees N₁ N₂ P →
        (∀ z : Torus, P z⁻¹ = P z) →
        (∀ z : Torus, logarithm z ≤ P z) →
        (∫ z, logarithm z ∂torusHaar) + δ ≤ ∫ z, P z ∂torusHaar := by
  sorry

end OMA.S_mo_309687
