import Mathlib

/-!
# Parametric distances d_F on probability measures: two explicit choices of F
Source: https://mathoverflow.net/questions/303603

For a set F of bounded continuous functions on X x X, the asker defines
`d_F(mu, nu) = sup_{f in F} E_{(x,y) ~ mu x nu} f(x, y)` and asks (Q1) for choices of F other than the
Wasserstein-type families for which `d_F` is a metric on the probability measures, (Q2) what the
convergence `d_F(mu, nu_n) -> 0` says about `nu_n -> mu`, and (Q3) for choices of F such that
`inf_nu d_F(mu, nu)` is attained only at `nu = mu`.

We work on a compact metric space X (the asker allows X compact) with its Borel sigma algebra and
prove, for two explicit families built from 1-bounded functions u:
* `F_TV = { (x,y) -> u x - u y : u continuous, ‖u‖ ≤ 1 }`  (total variation type), and
* `F_BL = { (x,y) -> u x - u y : u continuous, ‖u‖ ≤ 1, u 1-Lipschitz }`  (bounded Lipschitz type):

1. both `d_{F_TV}` and `d_{F_BL}` are metrics on the probability measures of X (values in the reals,
   nonnegative, symmetric, triangle inequality, zero only on the diagonal);
2. for both, `d_F(mu, nu_n) -> 0` implies weak convergence `nu_n -> mu`, and for `F_BL` the converse
   holds as well, i.e. `d_{F_BL}` metrizes the weak topology;
3. consequently for each of them `nu = mu` is the unique minimizer of `nu -> d_F(mu, nu)`, with
   minimum value 0.
The supremum is the real `sSup` of the (nonempty, bounded) set of expectations.
-/

open MeasureTheory BoundedContinuousFunction Filter Topology

namespace OMA.S_mo_303603

/-- `d_F(mu, nu) = sup_{f in F} E_{mu x nu} f`, as a real supremum. -/
noncomputable def dF {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    (F : Set (X × X →ᵇ ℝ)) (μ ν : ProbabilityMeasure X) : ℝ :=
  sSup ((fun f : X × X →ᵇ ℝ => ∫ p, f p ∂((μ : Measure X).prod (ν : Measure X))) '' F)

/-- Total variation type family. -/
def FTV (X : Type) [TopologicalSpace X] : Set (X × X →ᵇ ℝ) :=
  {f | ∃ u : X →ᵇ ℝ, ‖u‖ ≤ 1 ∧ ∀ x y, f (x, y) = u x - u y}

/-- Bounded Lipschitz type family. -/
def FBL (X : Type) [MetricSpace X] : Set (X × X →ᵇ ℝ) :=
  {f | ∃ u : X →ᵇ ℝ, ‖u‖ ≤ 1 ∧ LipschitzWith 1 u ∧ ∀ x y, f (x, y) = u x - u y}

/-- `d` is a metric on `α` (with values in the reals). -/
def IsMetricOn {α : Type} (d : α → α → ℝ) : Prop :=
  (∀ a b, 0 ≤ d a b) ∧ (∀ a b, d a b = d b a) ∧ (∀ a b, d a b = 0 ↔ a = b) ∧
    (∀ a b c, d a c ≤ d a b + d b c)

theorem main : ∀ (X : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X],
    IsMetricOn (dF (FTV X)) ∧ IsMetricOn (dF (FBL X)) ∧
    (∀ (μ : ProbabilityMeasure X) (ν : ℕ → ProbabilityMeasure X),
      Tendsto (fun n => dF (FTV X) μ (ν n)) atTop (𝓝 0) → Tendsto ν atTop (𝓝 μ)) ∧
    (∀ (μ : ProbabilityMeasure X) (ν : ℕ → ProbabilityMeasure X),
      Tendsto (fun n => dF (FBL X) μ (ν n)) atTop (𝓝 0) ↔ Tendsto ν atTop (𝓝 μ)) ∧
    (∀ μ : ProbabilityMeasure X, dF (FTV X) μ μ = 0 ∧ dF (FBL X) μ μ = 0 ∧
      ∀ ν : ProbabilityMeasure X, ν ≠ μ → 0 < dF (FTV X) μ ν ∧ 0 < dF (FBL X) μ ν) := by
  sorry

end OMA.S_mo_303603
