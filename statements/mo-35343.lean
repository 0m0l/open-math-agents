import Mathlib
/-! # Ideal of compact operators giving the sigma-strong-star topology
https://mathoverflow.net/questions/35343

Test the proposed description in the commutative W*-algebra L∞([0,1]).
We use measurable essentially bounded representatives; all convergence tests
are invariant under a.e. equality. Positive normal functionals are the integrals
against positive L¹ densities. We use squared sigma-strong seminorms; the two
star tests coincide in this commutative algebra. We allow even an arbitrary
family of multipliers, testing equality of the zero-convergence filters. -/
namespace OMA.S_mo_35343
open MeasureTheory Filter Set
open scoped ENNReal Topology
noncomputable abbrev μ : Measure ℝ := volume.restrict (Icc 0 1)
def Mult := {f : ℝ → ℂ // Measurable f ∧ ∃ C : ℝ, ∀ᵐ t ∂μ, ‖f t‖ ≤ C}
def Strong (l : Filter Mult) : Prop := ∀ w : ℝ → ℝ, Integrable w μ → (0 ≤ᵐ[μ] w) →
  Tendsto (fun f : Mult => ∫ t, w t * ‖f.val t‖ ^ 2 ∂μ) l (𝓝 0)
def Strict (F : Set Mult) (l : Filter Mult) : Prop := ∀ a ∈ F, ∀ ε : ℝ, 0 < ε →
  ∀ᶠ f in l, ∀ᵐ t ∂μ, ‖a.val t * f.val t‖ ≤ ε
theorem main : ∃ F : Set Mult, ∀ l : Filter Mult, Strong l ↔ Strict F l := by sorry
end OMA.S_mo_35343
