import Mathlib

/-!
# An explicit core of a self-adjoint divergence-form realization

For a given self-adjoint realization `L` in `L²(ℝᵈ)`, solve
`(L - i)u = g` with `g` ranging over the compactly supported continuous functions.
The resulting functions `u` form an operator core. Density is in the graph topology,
which is induced by either the maximum or the sum of the two coordinate norms.
The construction applies to each given realization, regardless of the growth
of the coefficient.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_85452

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Space (d : ℕ) := Lp ℂ 2 (volume : Measure (Point d))

/-- The classical expression for divergence of the scalar coefficient times the gradient. -/
def divergenceForm {d : ℕ} (a : Point d → ℝ) (f : Point d → ℂ) (x : Point d) : ℂ :=
  ∑ j : Fin d,
    fderiv ℝ (fun y => a y • fderiv ℝ f y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single j 1)

/-- The realization agrees with the original operator on the compactly supported `C²` domain. -/
def ExtendsDivergence {d : ℕ} (a : Point d → ℝ) (L : Space d →ₗ.[ℂ] Space d) : Prop :=
  ∀ f : Point d → ℂ, ContDiff ℝ 2 f → HasCompactSupport f →
    ∃ u : L.domain,
      ((u : Space d) : Point d → ℂ) =ᵐ[volume] f ∧
      (L u : Point d → ℂ) =ᵐ[volume] divergenceForm a f

/-- The right-hand sides with compactly supported continuous representatives. -/
def RightHandSides (d : ℕ) : Set (Space d) :=
  {g | ∃ f : Point d → ℂ, HasCompactSupport f ∧ Continuous f ∧
    (g : Point d → ℂ) =ᵐ[volume] f}

/-- The graph coordinate `Lu - iu`. -/
def shiftedGraph {d : ℕ} (L : Space d →ₗ.[ℂ] Space d) (w : L.graph) : Space d :=
  w.val.2 - Complex.I • w.val.1

/-- The graph points obtained by taking the resolvent of compactly supported data. -/
def resolventCore {d : ℕ} (L : Space d →ₗ.[ℂ] Space d) : Set L.graph :=
  shiftedGraph L ⁻¹' RightHandSides d

theorem main :
    ∀ (d : ℕ) (a : Point d → ℝ) (L : Space d →ₗ.[ℂ] Space d),
      (∀ x, 0 < a x) → Differentiable ℝ a → ExtendsDivergence a L → IsSelfAdjoint L →
      Dense (resolventCore L) ∧
      ∀ g ∈ RightHandSides d, ∃! w : L.graph, shiftedGraph L w = g := by sorry

end OMA.S_mo_85452
