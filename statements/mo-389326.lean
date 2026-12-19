import Mathlib

/-!
# Nearby convex sets in nearby spaces
Source: https://mathoverflow.net/questions/389326

Does a small additive change of metric under a homeomorphism between CAT(0) spaces
ensure that a convex set has a Hausdorff-near convex counterpart? The answer is negative.
The spaces in the counterexample are closed convex subsets of the Euclidean plane
represented by ℂ. Their induced geodesics are Euclidean segments, so these are CAT(0)
spaces and ambient convexity is equivalent to geodesic convexity in them.

The source space and its convex ray are fixed. For every positive error there is
a target and a homeomorphism with that additive distortion bound. The Hausdorff
distance of the image of the ray from any convex subset of the target is infinite.
Hausdorff distance is evaluated in the Euclidean ambient space with the same metric
as on the target, using the extended-valued version for unbounded sets. The
counterexample relies on an unbounded space and an unbounded ray. The ball and
hyperbolic cases mentioned in the post are left open. The post gives no counterexample.
-/

namespace OMA.S_mo_389326

def domain (t : ℝ) : Set ℂ :=
  {z | 0 ≤ z.re ∧ (t - 1) * Real.sqrt z.re ≤ z.im ∧ z.im ≤ (t + 1) * Real.sqrt z.re}

def axis : Set ℂ := {z | 0 ≤ z.re ∧ z.im = 0}

theorem main :
    IsClosed (domain 0) ∧ Convex ℝ (domain 0) ∧ Convex ℝ axis ∧ axis ⊆ domain 0 ∧
      ∀ a : ℝ, 0 < a →
        ∃ Y : Set ℂ, IsClosed Y ∧ Convex ℝ Y ∧
          ∃ i : (domain 0 : Type) ≃ₜ (Y : Type),
            (∀ x y : (domain 0 : Type), |dist (i x) (i y) - dist x y| ≤ a) ∧
            ∀ C : Set ℂ, C ⊆ Y → Convex ℝ C →
              Metric.hausdorffEDist
                ((fun x : (domain 0 : Type) => (i x).val) '' (Subtype.val ⁻¹' axis)) C = ⊤ := by
  sorry

end OMA.S_mo_389326
