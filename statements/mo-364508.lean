import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Almost-geodesics in an embedded Hilbert submanifold

Source https://mathoverflow.net/questions/364508
Question by Manuel Norman. Argument and formalization by @siddsg7.

Use the induced Riemannian structure. A smooth ambient path is a path
in M precisely when it lies in M, since M is embedded. Length is the
supremum of partition sums in the ambient distance, equivalently the
integral of speed for smooth paths. It does not change on restriction
to M. The intrinsic distance is the infimum of such lengths. We
quantify over the smooth path predicate S, so the comparison applies
also to a nonflat ambient Riemannian distance.

The initial question concerns a specified path in M. For the edit
we fix ε. We address both the existence between every pair of points
of M of a path in M that is ε-minimizing in H, and the converse
comparison for all paths simultaneously, allowing an additive loss ε
in the tolerance. The latter is exactly additive distortion at most ε
for the inclusion on each smooth path component. For the former, equality at the threshold requires
attainment, which cannot simply be assumed for a Hilbert manifold.

We also give a geometric sufficient condition in flat Hilbert space.
Take the graph of a bounded smooth monotone scalar function of one
continuous linear coordinate, in a unit direction perpendicular to
the base. Its height oscillation bounds the loss uniformly, including
on arbitrarily long segments. The theorem applies to infinite-dimensional
bases and nonlinear profiles such as a scaled arctangent.
-/

namespace OMA.S_mo_364508

open Set
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable section

variable {H : Type} [MetricSpace H]

def InPath (S : (ℝ → H) → Prop) (M : Set H) (p q : H) (c : ℝ → H) : Prop :=
  S c ∧ c 0 = p ∧ c 1 = q ∧ MapsTo c (Icc 0 1) M

def len (c : ℝ → H) : ℝ≥0∞ := eVariationOn c (Icc 0 1)

def intrinsic (S : (ℝ → H) → Prop) (M : Set H) (p q : H) : ℝ≥0∞ :=
  ⨅ c, ⨅ _ : InPath S M p q c, len c

def Connect (S : (ℝ → H) → Prop) (M : Set H) (ε : ℝ≥0∞) : Prop :=
  ∀ p ∈ M, ∀ q ∈ M, ∃ c, InPath S M p q c ∧ len c ≤ edist p q + ε

def Transfer (S : (ℝ → H) → Prop) (M : Set H) (ε : ℝ≥0∞) : Prop :=
  ∀ p ∈ M, ∀ q ∈ M, ∀ c, InPath S M p q c → ∀ δ : ℝ≥0∞,
    len c ≤ intrinsic S M p q + δ → len c ≤ edist p q + ε + δ

def Comparison : Prop :=
  ∀ (X : Type) [MetricSpace X] (S : (ℝ → X) → Prop) (M : Set X) (ε : ℝ≥0∞),
    (∀ p q c, InPath S M p q c → len c ≤ edist p q + ε →
      len c ≤ intrinsic S M p q + ε) ∧
    (Connect S M ε ↔ ∀ p ∈ M, ∀ q ∈ M,
      intrinsic S M p q < edist p q + ε ∨
      (intrinsic S M p q = edist p q + ε ∧ ∃ c, InPath S M p q c ∧
        len c = intrinsic S M p q)) ∧
    (Transfer S M ε ↔ ∀ p ∈ M, ∀ q ∈ M, (∃ c, InPath S M p q c) →
      intrinsic S M p q ≤ edist p q + ε)

def GraphBound : Prop :=
  ∀ (E X : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (I : E →ₗᵢ[ℝ] X) (v : X) (L : E →L[ℝ] ℝ) (f : ℝ → ℝ) (ε : ℝ),
    ‖v‖ = 1 → (∀ x, ⟪I x, v⟫ = 0) → ContDiff ℝ ∞ f → Monotone f →
    (∀ s t, |f s - f t| ≤ ε) →
    let M := range (fun x => I x + f (L x) • v)
    let S := fun c : ℝ → X => ContDiffOn ℝ ∞ c (Icc 0 1)
    Connect S M (.ofReal ε) ∧ Transfer S M (.ofReal ε)

def Claim : Prop := Comparison ∧ GraphBound

end

theorem main : Claim := by
  sorry

end OMA.S_mo_364508
