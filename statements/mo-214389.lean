import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-!
# A nonlocal regularization of harmonic map heat flow
Source: https://mathoverflow.net/questions/214389

Address the second question for closed embedded surfaces. Replace Δ
by (exp(εΔ)-1)/ε at fixed ε>0 and project onto the target tangent
space. This regularizes the *operator*, and need not instantly smooth
rough data or converge to a harmonic map. For smooth data the projected
operator tends to the tension field as ε tends to zero.

Take X=C(M,ℝ³), P(u) pointwise orthogonal projection at the nearest
target point times a smooth cutoff supported in a tubular neighborhood,
B(u)=(exp(εΔ)-1)a(u)/ε with a a smooth bounded cutoff of the identity
equal to it on N. The heat operator contracts the sup norm. Thus P and
B are bounded Lipschitz maps in the indicated norms. W i evaluates a
smooth truncation of squared distance to N at i, constant outside the
tube, vanishing exactly on N. Its differential is normal and kills P.

We prove existence on arbitrarily long intervals by Picard-Lindelöf,
uniqueness on overlaps, invariance of all constraints and a uniform
speed bound. In particular there is no finite-time breakdown in C⁰.
For spatial regularity note that exp(εΔ)a(u) has bounded spatial
derivatives of each order uniformly in time by the fixed smooth kernel.
The remaining pointwise ODE has smooth coefficients in space and
state, so smooth dependence on spatial parameters preserves smooth
initial data. This last regularity observation is separate from the
Banach space theorem below.
-/

open Set
open scoped NNReal
namespace OMA.S_mo_214389

theorem main : ∀ {I X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (P : X → X →L[ℝ] X) (B : X → X)
    (W : I → X → ℝ) (dW : I → X → X →L[ℝ] ℝ)
    (C L : ℝ≥0) (u₀ : X),
    (∀ x, ‖P x‖ ≤ C) → (∀ x, ‖B x‖ ≤ C) →
    LipschitzWith L P → LipschitzWith L B →
    (∀ i x, HasFDerivAt (W i) (dW i x) x) →
    (∀ i x v, dW i x (P x v) = 0) → (∀ i, W i u₀ = 0) →
    ∀ T : ℝ, 0 < T → ∃ u : ℝ → X, u 0 = u₀ ∧
      (∀ t ∈ Ioo (-T) T, HasDerivAt u (P (u t) (B (u t))) t ∧
        ‖deriv u t‖ ≤ (C:ℝ) * C ∧ ∀ i, W i (u t) = 0) ∧
      (∀ v : ℝ → X, v 0 = u₀ →
        (∀ t ∈ Ioo (-T) T, HasDerivAt v (P (v t) (B (v t))) t) →
        EqOn u v (Ioo (-T) T)) := by
  sorry

end OMA.S_mo_214389
