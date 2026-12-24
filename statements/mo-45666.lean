import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Topology.Order.DenselyOrdered

/-!
Source: https://mathoverflow.net/questions/45666
Credit: @Kay0k1

Without relative compactness the boundary assertion fails even in one chart.
On the right half-plane in the complex line inversion is a biholomorphic
involution, but has no continuous extension to the closure. This is a smooth
strictly pseudoconvex domain: the complex tangent space to its boundary is
zero; alternatively exp(-Re z) - 1 is a strictly subharmonic defining
function. The theorem checks openness, convexity, the holomorphic inverse
and the obstruction at zero. Extension is expressed by an ambient function
continuous on the closure, equivalent to a function on that closed subset
with values in the complex line. This does not address the customary
relatively compact formulation of Fefferman's theorem.
-/

namespace OMA.S_mo_45666

def D : Set ℂ := {z | 0 < z.re}

theorem main :
    IsOpen D ∧ Convex ℝ D ∧ (0 : ℂ) ∈ closure D ∧
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f D ∧ Set.MapsTo f D D ∧
      (∀ z ∈ D, f (f z) = z) ∧
      ¬ ∃ g : ℂ → ℂ, ContinuousOn g (closure D) ∧ Set.EqOn g f D := by
  sorry

end OMA.S_mo_45666
