import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Compactness.Compact

/-!
# Compactness plus identification for the conjugate heat equation
Source: https://mathoverflow.net/questions/86629

One sufficient criterion on a smooth closed Ricci flow is uniform L¹
mass control at terminal time T together with weak convergence there
to a point mass at y. For nonnegative probability data the mass bound
is automatic. Uniform interior bounds alone cannot specify a pole.

Here X is the space of smooth conjugate solutions before T with the
smooth compact-open topology. size lists all derivative sup seminorms on
a compact exhaustion away from T. Use as inputs the interior estimates
by a constant times the mass bound, and the smooth Arzelà–Ascoli theorem
for boxes of derivative bounds (the equation passes to smooth limits).
For positive data mass is conserved by the conjugate equation and the
volume variation, so the local parabolic L¹-to-sup and then interior
Schauder estimates apply off T. This criterion also works with direct
derivative estimates whenever the required duality is available.

A test i consists of an earlier time and a smooth spatial function.
obs is pairing there, target is the forward heat continuation evaluated
at (y,T), the defining duality of the fundamental solution. Along the
interval rescaled to [0,1] pair u with that forward solution. In the
derivative the adjoint Laplacian terms cancel by integration by parts
and the curvature contribution cancels the volume variation. The right
endpoint limit is the weak data assumption. The proof constructs the
unique kernel from these inputs and gives convergence of the whole
family, including for a nonsequential filter.
-/

open Filter Set
open scoped Topology

namespace OMA.S_mo_86629

theorem main : ∀ {α X I J : Type} [TopologicalSpace X] (l : Filter α) [l.NeBot]
    (u : α → X) (size : J → X → ℝ) (C : J → ℝ) (M : ℝ)
    (obs : I → X → ℝ) (target : I → ℝ)
    (pair lap curv : α → I → ℝ → ℝ),
    (∀ b : J → ℝ, IsCompact {x | ∀ j, size j x ≤ b j}) →
    (∀ᶠ a in l, ∀ j, size j (u a) ≤ C j * M) →
    (∀ i, Continuous (obs i)) →
    (∀ x y, (∀ i, obs i x = obs i y) → x = y) →
    (∀ a i, pair a i 0 = obs i (u a)) →
    (∀ a i, ContinuousOn (pair a i) (Icc 0 1)) →
    (∀ a i, ∀ t ∈ Ioo (0:ℝ) 1, HasDerivAt (pair a i)
      (-lap a i t + curv a i t + lap a i t - curv a i t) t) →
    (∀ i, Tendsto (fun a => pair a i 1) l (𝓝 (target i))) →
    ∃! k : X, (∀ i, obs i k = target i) ∧ Tendsto u l (𝓝 k) := by
  sorry

end OMA.S_mo_86629
