import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Compactness in the Alt–Caffarelli existence argument
Source: https://mathoverflow.net/questions/339193
H. W. Alt and L. A. Caffarelli, J. Reine Angew. Math. 325 (1981),
105–144. See also the comments on the question.

We isolate the three steps asked about. Work on a countable cover by
bounded connected Lipschitz subdomains meeting a fixed positive-measure
portion of the trace boundary, using larger connecting patches if the
ball intersections are disconnected. The spaces E j model H¹ with
zero trace there, v j n is the restriction of u n minus its fixed
boundary extension b, J is the L² inclusion and G the gradient.

Inputs are the graph norm inequality, Rellich compactness and trivial
gradient kernel on each zero-trace space. The last is where positive
boundary measure enters: a zero-gradient function on a connected piece
is constant, and a constant of zero trace on a positive-measure patch
vanishes. We prove the anchored Poincaré estimate from these inputs.
The gradient bound is supplied by the energy bound and the fixed datum.

The positivity indicators are viewed via their integration functionals
on L¹. With the usual dual identification for sigma-finite measures,
the last conclusion is exactly weak-star convergence in L∞ to a density
between zero and one. The subsequence is common to all conclusions.
-/

open Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_339193

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    [TopologicalSpace.SeparableSpace (Lp ℝ 1 μ)]
    (D : ℕ → Set Ω)
    (E : ℕ → Type) [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
    [∀ j, CompleteSpace (E j)]
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (G : ∀ j, E j →L[ℝ] H) (J : ∀ j, E j →L[ℝ] Lp ℝ 2 (μ.restrict (D j)))
    (v : ∀ j, ℕ → E j) (M : ℝ) (u : ℕ → Ω → ℝ) (b : Ω → ℝ)
    (I : ℕ → WeakDual ℝ (Lp ℝ 1 μ)),
    (∀ j, MeasurableSet (D j)) → (⋃ j, D j) = Set.univ →
    (∀ j, IsCompactOperator (J j)) →
    (∀ j x, ‖x‖ ≤ ‖G j x‖ + ‖J j x‖) →
    (∀ j x, G j x = 0 → x = 0) →
    (∀ j n, ‖G j (v j n)‖ ≤ M) →
    (∀ j n, ∀ᵐ x ∂μ.restrict (D j), J j (v j n) x = u n x - b x) →
    (∀ n (f : Lp ℝ 1 μ), I n f = ∫ x in {x | 0 < u n x}, f x ∂μ) →
    (∀ j, ∃ C : ℝ, 0 < C ∧ (∀ x, ‖x‖ ≤ C * ‖G j x‖) ∧
      ∀ n, ‖J j (v j n)‖ ≤ ‖J j‖ * (C * M)) ∧
    ∃ (φ : ℕ → ℕ) (w : Ω → ℝ) (γ : WeakDual ℝ (Lp ℝ 1 μ)), StrictMono φ ∧
      (∀ᵐ x ∂μ, Tendsto (fun n => u (φ n) x) atTop (𝓝 (w x))) ∧
      Tendsto (I ∘ φ) atTop (𝓝 γ) ∧
      ∀ f : Lp ℝ 1 μ, (∀ᵐ x ∂μ, 0 ≤ f x) → 0 ≤ γ f ∧ γ f ≤ ∫ x, f x ∂μ := by
  sorry

end OMA.S_mo_339193
