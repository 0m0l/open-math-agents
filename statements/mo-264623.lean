import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
Source: https://mathoverflow.net/questions/264623
Credit: @Kay0k1

Local analytic obstruction for two arcs in the universal plane conic.
At [1:0:0] on the double line Z^2 = 0 compare the smoothings
Z^2 = t X Y and Z^2 = t X (Y + X). Fix a square root u of nonzero t.
In the affine chart X = 1 each fiber is a graph over z = Z/X,
with y = Y/X = (z/u)^2 - a, for a = 0 or 1. Thus the following
subsets of the z-plane parametrize the local fibers in the same
open polydisk of radius r via projection and its continuous inverse.

For every small radius and every sufficiently small nonzero parameter
the first local fiber is connected and the second disconnected. This
is the degree-zero Milnor fiber distinction relevant to nearby cycles,
without retaining monodromy. The comparison of analytic Milnor fibers
with etale stalks and the scheme-theoretic properties of the universal
family are not formalized here.
-/

namespace OMA.S_mo_264623

def localFiber (a u : ℂ) (r : ℝ) : Set ℂ :=
  {z | ‖z‖ < r ∧ ‖(z/u)^2 - a‖ < r}

theorem main :
    ∀ (r : ℝ), 0 < r → r ≤ 1 → ∀ u : ℂ, u ≠ 0 → ‖u‖ < r →
      IsConnected (localFiber 0 u r) ∧ ¬ IsPreconnected (localFiber 1 u r) := by
  sorry

end OMA.S_mo_264623
