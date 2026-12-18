import Mathlib

/-!
# Integrating over a fundamental domain in SL(d, ℝ) under SL(d, ℤ) action and the choice of the fundamental domain

Source: https://mathoverflow.net/questions/448810
Credit: @marcusbuffett

The counterexample uses a measurable, everywhere finite, nonnegative
function and the Lebesgue integral. A measurable fundamental domain has almost-everywhere disjoint
right translates by the integer subgroup that cover almost every point.
The Haar measure on the real special linear group is bi-invariant.
-/

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace OMA.S_mo_448810

abbrev G (d : ℕ) := Matrix.SpecialLinearGroup (Fin d) ℝ

abbrev Γ (d : ℕ) :=
  (Matrix.SpecialLinearGroup.map (n := Fin d) (Int.castRingHom ℝ)).range

instance (d : ℕ) : MeasurableSpace (G d) := borel (G d)
instance (d : ℕ) : BorelSpace (G d) := ⟨rfl⟩

def fundamental (d : ℕ) (μ : Measure (G d)) (F : Set (G d)) : Prop :=
  MeasurableSet F ∧
    (∀ᵐ x ∂μ, ∃ γ : Γ d, x * (γ : G d) ∈ F) ∧
    Pairwise (fun a b : Γ d =>
      AEDisjoint μ ((fun x => x * (a : G d)) '' F) ((fun x => x * (b : G d)) '' F))

theorem main :
    ∀ (d : ℕ), 2 ≤ d → ∀ (μ : Measure (G d)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (F : Set (G d)), fundamental d μ F → μ F = 1 →
      ∃ F' : Set (G d), fundamental d μ F' ∧ μ F' = 1 ∧
        ∃ f : G d → ℝ≥0∞, Measurable f ∧ (∀ x, f x < ∞) ∧
          (∫⁻ x in F, f x ∂μ) < ∞ ∧ (∫⁻ x in F', f x ∂μ) = ∞ := by
  sorry

end OMA.S_mo_448810
