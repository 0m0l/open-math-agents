import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
Problem: mo-433319 — Weak-strong uniqueness for Hamilton-Jacobi equation?
Source: https://mathoverflow.net/questions/433319
LeftToSolve: https://lefttosolve.com/p/mo-433319

Let `H ∈ C^∞(ℝ^d; ℝ)` and let `f` be a Lipschitz, semiconvex function on `ℝ₊ × ℝ^d`
satisfying
  `∂_t f - H(∇_x f) = 0`   almost everywhere in `(0, ∞) × ℝ^d`,
whose initial condition `f(0, ·)` is smooth with uniformly bounded derivatives of all orders.
The question asks whether there exists a short time `t₀ > 0` such that `f` coincides on
`[0, t₀] × ℝ^d` with the classical smooth solution `u` to the Cauchy problem.
-/

namespace OMA.S_mo_433319

open MeasureTheory

/-- `g : ℝ^d → ℝ` is `C^∞` with uniformly bounded derivatives of every order. -/
def HasBoundedSmoothDerivs {d : ℕ} (g : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ k : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ k g x‖ ≤ M

/-- `f : ℝ × ℝ^d → ℝ` is semiconvex on `[0, ∞) × ℝ^d`: there exists `C : ℝ` such that
`(t, x) ↦ f(t, x) + C t² + C ‖x‖²` is convex on `[0, ∞) × ℝ^d`. -/
def IsSemiconvexOnHalfSpace {d : ℕ} (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ C : ℝ, ConvexOn ℝ (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))
    (fun p : ℝ × EuclideanSpace ℝ (Fin d) => f p + C * p.1 ^ 2 + C * ‖p.2‖ ^ 2)

/-- `u : ℝ × ℝ^d → ℝ` is a classical `C²` solution to `∂_t u - H(∇_x u) = 0` on
`[0, T] × ℝ^d` with uniformly bounded first and second derivatives on `[0, T] × ℝ^d`. -/
def IsClassicalHJSolution {d : ℕ} (H : EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  0 < T ∧
  ContDiff ℝ 2 u ∧
  (∃ M₁ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, ‖fderiv ℝ u (t, x)‖ ≤ M₁) ∧
  (∃ M₂ : ℝ, ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x, ‖iteratedFDeriv ℝ 2 u (t, x)‖ ≤ M₂) ∧
  (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x,
    deriv (fun s => u (s, x)) t - H (gradient (fun y => u (t, y)) x) = 0)

/--
Weak-strong uniqueness for the Hamilton–Jacobi equation `∂_t f - H(∇_x f) = 0`:
if `H ∈ C^∞(ℝ^d; ℝ)`, `f` is Lipschitz and semiconvex on `[0, ∞) × ℝ^d`, satisfies
`∂_t f - H(∇_x f) = 0` almost everywhere on `(0, ∞) × ℝ^d`, and `f(0, ·)` is smooth with
uniformly bounded derivatives of all orders, then for any classical solution `u` on
`[0, T] × ℝ^d` with `u(0, ·) = f(0, ·)`, there exists `t₀ ∈ (0, T]` such that
`f(t, x) = u(t, x)` for all `(t, x) ∈ [0, t₀] × ℝ^d`.
-/
theorem main :
    ∀ (d : ℕ) (H : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) H →
      ∀ (f : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
        (∃ L : NNReal, LipschitzOnWith L f
          (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))) →
        IsSemiconvexOnHalfSpace f →
        HasBoundedSmoothDerivs (fun x => f (0, x)) →
        (∀ᵐ p ∂(volume.restrict
            (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))))),
          deriv (fun s => f (s, p.2)) p.1 - H (gradient (fun y => f (p.1, y)) p.2) = 0) →
        ∀ (T : ℝ) (u : ℝ × EuclideanSpace ℝ (Fin d) → ℝ),
          IsClassicalHJSolution H T u →
          (∀ x, u (0, x) = f (0, x)) →
          ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ T ∧
            ∀ t ∈ Set.Icc (0 : ℝ) t₀, ∀ x, f (t, x) = u (t, x) := by
  sorry

end OMA.S_mo_433319
