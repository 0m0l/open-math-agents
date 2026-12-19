import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Weighted duality in Bourgain's estimate (2.13)

Source: https://mathoverflow.net/questions/396199

The argument works on the frequency measure space with counting measure in
the integer coordinate and Lebesgue measure in the continuous coordinate.
The second measure is the measure on the physical space-time domain.
The measurable unit-modulus kernel is the exponential appearing in (2.6).
We state the result for arbitrary measure spaces and such kernels.

The hypothesis `synthesisBound` is (2.6), in bilinear form after pairing
with a test function in L^(4/3) by Hölder, with the equivalent weight
`1 + |λ+n²|^(3/4)`. A change in the constant absorbs the equivalence of
weights. The conclusion controls the full weighted Fourier integral by
testing on finite-measure frequency sets. The multiplier inequality is
uniform and applies on every frequency truncation.
-/

namespace OMA.S_mo_396199

open MeasureTheory Set Complex Filter Topology
open scoped ENNReal

local instance fourAtLeastOne : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

noncomputable def analysis {U V : Type} [MeasurableSpace V] (ν : Measure V)
    (K : U × V → ℂ) (f : V → ℂ) (u : U) : ℂ :=
  ∫ v, star (K (u,v)) * f v ∂ν

noncomputable def synthesis {U V : Type} [MeasurableSpace U] (μ : Measure U)
    (K : U × V → ℂ) (a : U → ℂ) (v : V) : ℂ :=
  ∫ u, K (u,v) * a u ∂μ

noncomputable def synthesisBound {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) (ν : Measure V) (K : U × V → ℂ) (w : U → ℝ) (f : V → ℂ)
    (B : ℝ) : Prop :=
  ∀ a : U → ℂ, Measurable a → Integrable a μ →
    Integrable (fun u => w u * ‖a u‖^2) μ →
    ‖∫ v, star (synthesis μ K a v) * f v ∂ν‖ ≤
      B * Real.sqrt (∫ u, w u * ‖a u‖^2 ∂μ)

noncomputable def physicalNorm {V : Type} [MeasurableSpace V] (p : ℝ)
    (ν : Measure V) (f : V → ℂ) : ℝ :=
  (∫ v, ‖f v‖ ^ p ∂ν) ^ (1 / p)

noncomputable def weightedEnergy {U : Type} [MeasurableSpace U] (μ : Measure U)
    (w : U → ℝ) (a : U → ℂ) : ℝ :=
  ∫ u, w u * ‖a u‖^2 ∂μ

/-- The synthesis estimate (2.6) on integrable coefficients of finite energy. -/
noncomputable def estimate26 {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) (ν : Measure V) (K : U × V → ℂ) (w : U → ℝ) (C : ℝ) : Prop :=
  ∀ a : U → ℂ, Measurable a → Integrable a μ →
    Integrable (fun u => w u * ‖a u‖^2) μ →
    MemLp (synthesis μ K a) 4 ν ∧
    physicalNorm 4 ν (synthesis μ K a) ≤ C * Real.sqrt (weightedEnergy μ w a)

noncomputable def modulationWeight {U : Type} (m : U → ℝ) (u : U) : ℝ :=
  (1 + |m u|) ^ (3/4 : ℝ)

noncomputable def denominatorEnergy {U : Type} [MeasurableSpace U] (μ : Measure U)
    (m : U → ℝ) (p : ℝ) (F : U → ℂ) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (‖F u‖^2 / (1 + |m u| ^ p)) ∂μ

noncomputable def truncatedCoefficient {U : Type} (s : Set U) (m : U → ℝ)
    (F : U → ℂ) : U → ℂ :=
  (s ∩ {u | 1 < |m u|}).indicator (fun u => F u / (m u : ℂ))

theorem main :
    (∀ t : ℝ, 1 ≤ t →
      (1 + t) ^ (3/4 : ℝ) / t^2 ≤ 4 / (1 + t ^ (5/4 : ℝ)) ∧
      1 / (1 + t ^ (5/4 : ℝ)) ≤ 1 / (1 + t ^ (3/4 : ℝ))) ∧
    (∀ {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
      (μ : Measure U) [SigmaFinite μ] (ν : Measure V) [SigmaFinite ν]
      (K : U × V → ℂ) (w : U → ℝ) (f : V → ℂ) (B : ℝ),
      Measurable K → (∀ z, ‖K z‖ = 1) →
      Measurable w → (∀ u, 1 ≤ w u) →
      Measurable f → Integrable f ν → 0 ≤ B →
      synthesisBound μ ν K w f B →
      (∫⁻ u, ENNReal.ofReal (‖analysis ν K f u‖^2 / w u) ∂μ) ≤
        ENNReal.ofReal (B^2)) ∧
    (∀ {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
      (μ : Measure U) [SigmaFinite μ] (ν : Measure V) [IsFiniteMeasure ν]
      (K : U × V → ℂ) (w : U → ℝ) (f : V → ℂ) (C : ℝ),
      Measurable K → (∀ z, ‖K z‖ = 1) →
      Measurable w → (∀ u, 1 ≤ w u) →
      Measurable f → MemLp f (ENNReal.ofReal (4/3 : ℝ)) ν → 0 ≤ C →
      estimate26 μ ν K w C →
      (∫⁻ u, ENNReal.ofReal (‖analysis ν K f u‖^2 / w u) ∂μ) ≤
        ENNReal.ofReal ((C * physicalNorm (4/3) ν f)^2)) ∧
    (∀ {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
      (μ : Measure U) [SigmaFinite μ] (ν : Measure V) [IsFiniteMeasure ν]
      (K : U × V → ℂ) (m : U → ℝ) (f : V → ℂ) (C : ℝ),
      Measurable K → (∀ z, ‖K z‖ = 1) → Measurable m →
      Measurable f → MemLp f (ENNReal.ofReal (4/3 : ℝ)) ν → 0 ≤ C →
      estimate26 μ ν K (modulationWeight m) C →
      let F := analysis ν K f
      denominatorEnergy μ m (3/4) F ≤
        2 * ENNReal.ofReal ((C * physicalNorm (4/3) ν f)^2) ∧
      denominatorEnergy μ m (5/4) F ≤ 2 * denominatorEnergy μ m (3/4) F ∧
      (∀ s : Set U, MeasurableSet s → μ s < ∞ →
        physicalNorm 4 ν (synthesis μ K (truncatedCoefficient s m F)) ≤
          2 * C * Real.sqrt (denominatorEnergy μ m (5/4) F).toReal) ∧
      (∃ (h : ∀ n, MemLp (synthesis μ K
          (truncatedCoefficient (spanningSets μ n) m F)) 4 ν) (g : Lp ℂ 4 ν),
        Tendsto (fun n => (h n).toLp _) atTop (𝓝 g) ∧
        ‖g‖ ≤ 2 * C * Real.sqrt (denominatorEnergy μ m (5/4) F).toReal)) := by
  sorry

end OMA.S_mo_396199
