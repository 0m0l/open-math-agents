import Mathlib

/-!
# A failure of the equivariant exponential map on a Hilbert manifold
Source: https://mathoverflow.net/questions/217723/equivariant-exponential-map-on-hilbert-manifolds
Credit: @Cameron-Lyons

The question asks what can go wrong. The distinction is between
strong and weak Riemannian metrics. For a smooth strong metric
the usual local theorem goes through by the Banach ODE and
inverse function theorems. Equivariance at a single point refers
to its stabilizer, or the whole group at a fixed point.

Here is a failure when smooth positive definite metrics are
allowed to be weak. We use a single global chart on the real
Hilbert space ℓ² and an effective action of the two-element Lie
group fixing the origin. Its generator is a bounded linear
involution. There need not even be a geodesic exponential on a
neighborhood of zero. We also specify where the obstruction occurs
in the geodesic equation. No regularity or equivariance requirements
on the proposed endpoint map are needed for the failure.
-/

namespace OMA.S_mo_217723

open Set Filter Function
open scoped Classical Topology ContDiff RealInnerProductSpace

noncomputable section

abbrev H := lp (fun _ : ℕ => ℝ) 2
abbrev Form := H →L[ℝ] H →L[ℝ] ℝ

def metric (g : H → Form) : Prop :=
  ContDiff ℝ ∞ g ∧ (∀ x v w, g x v w = g x w v) ∧
  ∀ x v, v ≠ 0 → 0 < g x v v

def weakAt (g : H → Form) (x : H) : Prop :=
  ¬ Surjective (g x)

def isometricInvolution (g : H → Form) (S : H →L[ℝ] H) : Prop :=
  Involutive S ∧ (∃ x, S x ≠ x) ∧ ∀ x u v, g (S x) (S u) (S v) = g x u v

/-- Euler–Lagrange equation for kinetic energy, tested against
constant vectors. No inverse to the metric tensor is presumed. -/
def geodesicEquation (g : H → Form) (x v a : H) : Prop :=
  ∀ w, 2 * (g x a w + fderiv ℝ g x v v w) = fderiv ℝ g x w v v

def geodesicSegment (g : H → Form) (x v : H) (γ : ℝ → H) : Prop :=
  γ 0 = x ∧ deriv γ 0 = v ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 γ t ∧
      geodesicEquation g (γ t) (deriv γ t) (deriv (deriv γ) t)

def localExponential (g : H → Form) (x : H) (E : H → H) : Prop :=
  ∀ᶠ v in 𝓝 (0 : H), ∃ γ, geodesicSegment g x v γ ∧ γ 1 = E v

theorem main :
    ∃ (g : H → Form) (S : H →L[ℝ] H),
      metric g ∧ isometricInvolution g S ∧
      (∀ x, weakAt g x) ∧
      (∀ x v, v ≠ 0 → ∀ a, ¬ geodesicEquation g x v a) ∧
      ∀ x, ¬ ∃ E, localExponential g x E := by
  sorry

end

end OMA.S_mo_217723
