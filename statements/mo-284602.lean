import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.TaylorSeries

/-!
Take the group of integer translations, a thin group in the question's
geometric sense: the vertical strip has a full interval as ideal edge.
All weights have trivial automorphy factor on these translations.
We classify its holomorphic forms with boundedness at infinity:
every holomorphic function on the disk is allowed, with Fourier
expansion given by its Taylor coefficients. Vanishing at the cusp is
vanishing at the disk center. Functions are represented by periodic
extensions to the plane (one can extend by zero off the upper half-plane).
No regularity outside the upper half-plane or outside the disk is imposed.
-/
namespace OMA.S_mo_284602

open Filter Function.Periodic
open scoped Topology

def form (f : ℂ → ℂ) : Prop :=
  Function.Periodic f 1 ∧
  (∀ z : ℂ, 0 < z.im → DifferentiableAt ℂ f z) ∧
  BoundedAtFilter (comap Complex.im atTop) f

theorem main :
    (∀ f : ℂ → ℂ, form f ↔
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 1) ∧
        f = F ∘ qParam 1) ∧
    ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 1) →
      Tendsto (F ∘ qParam 1) (comap Complex.im atTop) (𝓝 (F 0)) ∧
      (∀ z : ℂ, 0 < z.im → HasSum
        (fun n : ℕ => (Nat.factorial n : ℂ)⁻¹ * (qParam 1 z)^n * iteratedDeriv n F 0)
        (F (qParam 1 z))) ∧
      (∀ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.ball 0 1) →
        (∀ z : ℂ, 0 < z.im → F (qParam 1 z) = G (qParam 1 z)) →
        Set.EqOn F G (Metric.ball 0 1)) := by
  sorry

end OMA.S_mo_284602
