import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Hecke equidistribution in norm and at a fixed point

Source: https://mathoverflow.net/questions/338233

The two assertions address the two convergence modes discussed in the
thread. For norm convergence, take the given L² equidistribution as
input, in the weaker L¹ norm on those same test functions. A normalized
Hecke operator is an L¹ contraction: the two projections of its finite
correspondence push the normalized invariant measure to the invariant
probability measure, so the triangle inequality under the fiber average
bounds the integral of its absolute value. The first assertion proves
the extension to every L¹ function from these inputs.

At a fixed point the finite Hecke multisets form a countable union of
points, each of measure zero. The second assertion applies to arbitrary
nonempty finite averaging lists at that point (with repetitions).
-/

namespace OMA.S_mo_338233

open MeasureTheory Filter Topology

noncomputable def mean {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ :=
  (L1.integralCLM (μ := μ)).smulRight ((memLp_const (1 : ℝ)).toLp (fun _ : X => 1))

theorem main : ∀ {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ],
    (∀ T : ℕ → Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ,
      (∀ n, ‖T n‖ ≤ 1) →
      (∀ g : Lp ℝ 1 μ, MemLp (g : X → ℝ) 2 μ →
        Tendsto (fun n => T n g) atTop (𝓝 (mean μ g))) →
      ∀ f : Lp ℝ 1 μ, Tendsto (fun n => T n f) atTop (𝓝 (mean μ f))) ∧
    (∀ [NullSingletonClass μ] [MeasurableSingletonClass X]
      (size : ℕ → ℕ) (_ : ∀ n, 0 < size n) (point : ∀ n, Fin (size n) → X),
      ∃ f : X → ℝ, Measurable f ∧ MemLp f 1 μ ∧ (∫ x, f x ∂μ) = 0 ∧
        ∀ n, (∑ j, f (point n j)) / (size n : ℝ) = 1) := by
  sorry

end OMA.S_mo_338233
