import Mathlib

/-!
# Closure of pseudodifferential operators of order 0 on compact manifolds

Source: https://mathoverflow.net/questions/163202
Credit: @bufoproover

Let M be a compact smooth manifold without boundary, of any finite dimension.
Use complex scalar functions and form L²(M) with respect to a smooth positive
density μ. An operator P on L²(M) is pseudolocal if, for every continuous
complex-valued function f on M, the commutator M_f P − P M_f is compact,
where M_f is multiplication by f. Every order-zero pseudodifferential
operator is pseudolocal. Does the operator-norm closure of the order-zero
pseudodifferential operators in B(L²(M)) coincide with the space D*(M) of
pseudolocal operators? The author expects a negative answer in the comments,
so the statement negates the claim that equality holds for every compact
manifold.

Use the full Hörmander class S⁰_{1,0}, with no polyhomogeneity condition.
In coordinates, a smooth symbol has mixed derivatives of every pair of
orders i and j in position and frequency, respectively, bounded by
Cᵢⱼ (1 + ‖ξ‖)⁻ʲ. The operators are realized on smooth inputs by a finite sum
of chart quantizations with smooth cutoffs supported inside the chart
domains, plus an integral operator with smooth kernel relative to μ.
The chart input is extended by zero and the Fourier phase is normalized
with 2π. Agreement of the bounded operator with this formula is taken
almost everywhere.
-/

namespace OMA.S_mo_163202

open MeasureTheory
open scoped BigOperators ContDiff FourierTransform Manifold

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def CoordinateModel (n : ℕ) := modelWithCornersSelf ℝ (Coordinates n)

abbrev BoundedOperators {M : Type*} [MeasurableSpace M] (μ : Measure M) :=
  Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ

def pseudolocal {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (μ : Measure M) : Set (BoundedOperators μ) :=
  {P | ∀ f : ContinuousMap M ℂ, ∃ A : BoundedOperators μ,
    (∀ u : Lp ℂ 2 μ, (fun x => (A u) x) =ᵐ[μ] (fun x => f x * u x)) ∧
    IsCompactOperator (fun u : Lp ℂ 2 μ => (A.comp P - P.comp A) u)}

def IsOrderZeroSymbol {n : ℕ} (a : Coordinates n × Coordinates n → ℂ) : Prop :=
  ContDiff ℝ ∞ a ∧
    ∀ i j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ξ : Coordinates n,
      ‖iteratedFDeriv ℝ j
        (fun η : Coordinates n => iteratedFDeriv ℝ i
          (fun y : Coordinates n => a (y, η)) x) ξ‖ ≤ C / (1 + ‖ξ‖) ^ j

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

def IsSmoothPositiveDensity [MeasurableSpace M] (μ : Measure M) : Prop :=
  ∀ p : M,
    let e := chartAt (Coordinates n) p
    ∃ ρ : Coordinates n → ℝ,
      ContDiffOn ℝ ∞ ρ e.target ∧
      (∀ z ∈ e.target, 0 < ρ z) ∧
      Measure.map (fun x => e x) (μ.restrict e.source) =
        ((volume : Measure (Coordinates n)).restrict e.target).withDensity
          (fun z => ENNReal.ofReal (ρ z))

noncomputable def chartQuantization (p : M) (χ ψ : M → ℂ)
    (a : Coordinates n × Coordinates n → ℂ) (u : M → ℂ) (x : M) : ℂ := by
  classical
  let e := chartAt (Coordinates n) p
  let g : Coordinates n → ℂ :=
    fun y => if y ∈ e.target then ψ (e.symm y) * u (e.symm y) else 0
  exact χ x * (𝓕⁻ (fun ξ : Coordinates n => a (e x, ξ) * (𝓕 g) ξ)) (e x)

def psiZero [CompactSpace M] [SecondCountableTopology M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ] :
    Set (BoundedOperators μ) :=
  {P | ∃ (r : ℕ) (p : Fin r → M) (χ ψ : Fin r → M → ℂ)
      (a : Fin r → Coordinates n × Coordinates n → ℂ) (k : M × M → ℂ),
    ContMDiff ((CoordinateModel n).prod (CoordinateModel n))
      (modelWithCornersSelf ℝ ℂ) ∞ k ∧
    (∀ i : Fin r,
      ContMDiff (CoordinateModel n) (modelWithCornersSelf ℝ ℂ) ∞ (χ i) ∧
      ContMDiff (CoordinateModel n) (modelWithCornersSelf ℝ ℂ) ∞ (ψ i) ∧
      tsupport (χ i) ⊆ (chartAt (Coordinates n) (p i)).source ∧
      tsupport (ψ i) ⊆ (chartAt (Coordinates n) (p i)).source ∧
      IsOrderZeroSymbol (a i)) ∧
    ∀ (u : M → ℂ)
      (hu : ContMDiff (CoordinateModel n) (modelWithCornersSelf ℝ ℂ) ∞ u),
      (fun x => (P (ContinuousMap.toLp 2 μ ℂ ⟨u, hu.continuous⟩)) x) =ᵐ[μ]
        (fun x => (∑ i : Fin r, chartQuantization (p i) (χ i) (ψ i) (a i) u x) +
          (∫ y, k (x, y) * u y ∂μ))}

theorem main :
    ¬ (∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
        [SecondCountableTopology M] [CompactSpace M]
        [ChartedSpace (Coordinates n) M] [IsManifold (CoordinateModel n) ∞ M]
        [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ],
        IsSmoothPositiveDensity (n := n) μ →
          closure (psiZero (n := n) μ) = pseudolocal μ) := by
  sorry

end OMA.S_mo_163202
