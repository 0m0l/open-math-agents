import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-!
# Local intersection of a minimal surface with a positive CMC surface

Source: Eduardo Longa, https://mathoverflow.net/questions/394215 (CC BY-SA).
Credit: @NotAnonymous33

We give a local structure theorem at every intersection point, as in
the comparison requested in the question. Work in graph coordinates.
Write f for the second graph height minus the first, so the intersection
projects isomorphically to {f = 0}. At a transverse intersection take
any common graph direction transverse to both tangent planes.

At a tangency take Riemannian normal coordinates with horizontal
common tangent plane, orienting the last axis toward the mean curvature
vector of the second surface. The metric at the origin is Euclidean,
the Christoffel symbols and both graph gradients vanish. Thus the
second fundamental forms there are the ordinary graph Hessians.
The trace of the Hessian of f is 2H - 0 > 0. We prove the result
for ALL local height differences with this pointwise condition.
No global restriction on the ambient geometry or topology is needed.

After possibly swapping the two horizontal axes, a transverse
intersection is a regular graph. At tangencies the intersection in
local topological coordinates is exactly z² = D(x), with D a smooth
one-variable germ. In particular the fibers have two, one or zero
points according to the sign of D. This includes nonisolated contact.
The order parameter allows both smooth (∞) and real analytic (ω) germs,
the latter relevant in the round analytic setting.
-/

namespace OMA.S_mo_394215

open Filter Topology Set
open scoped ContDiff
noncomputable section

abbrev Plane := ℝ × ℝ

def turn (f : Plane → ℝ) (p : Plane) := f p.swap
def dy (f : Plane → ℝ) (p : Plane) := fderiv ℝ f p (0, 1)

/-- A vertical change of coordinates carrying a neighborhood homeomorphically
onto a neighborhood, and putting the height difference in square form. -/
def SquareForm (n : ℕ∞ω) (f : Plane → ℝ) : Prop :=
  ∃ (D : ℝ → ℝ) (w : Plane → ℝ) (K : Set Plane),
    D 0 = 0 ∧ ContDiffAt ℝ n D 0 ∧ w 0 = 0 ∧ K ∈ 𝓝 (0 : Plane) ∧
    IsEmbedding (fun p : ↥K => (p.val.1, w p.val)) ∧
    (fun p : Plane => (p.1, w p)) '' K ∈ 𝓝 (0 : Plane) ∧
    ∀ p ∈ K, f p = (w p)^2 - D p.1

def LocalModel (n : ℕ∞ω) (f : Plane → ℝ) : Prop :=
  (dy f 0 ≠ 0 ∧ ∃ s : ℝ → ℝ, s 0 = 0 ∧ ContDiffAt ℝ n s 0 ∧
    ∀ᶠ p : Plane in 𝓝 0, f p = 0 ↔ p.2 = s p.1) ∨
  (dy f 0 = 0 ∧ dy (turn f) 0 = 0 ∧ SquareForm n f)

theorem main : ∀ (n : ℕ∞ω) (_ : ∞ ≤ n) (f : Plane → ℝ),
    ContDiffAt ℝ n f 0 → f 0 = 0 →
    (dy f 0 = 0 → dy (turn f) 0 = 0 →
      0 < dy (dy f) 0 + dy (dy (turn f)) 0) →
    LocalModel n f ∨ LocalModel n (turn f) := by
  sorry

end
end OMA.S_mo_394215
