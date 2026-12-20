import Mathlib

/-!
# Schauder basis of the Hardy space of semimartingales

Source: https://mathoverflow.net/questions/425228

The question asks for an explicit Schauder basis of the real semimartingale
Hardy space for a filtered probability space and `1 ≤ p ≤ 2`. This presupposes
existence for every such probability space. The defining norm is the infimum,
over decompositions `X = M + A`, of the `L^p` norm of the sum of the square
root of terminal quadratic variation of `M` and the total variation of `A`.
Here `M` is a local martingale starting at zero, and the variation of `A`
includes the initial jump `A 0 = X 0`.

We use convergence in probability of the sums of squared increments on
dyadic partitions of each integer time horizon to specify the corresponding
quadratic variation. Integer horizons suffice for its terminal value because
quadratic variation is increasing. Processes are represented by adapted
càdlàg versions, with equality of paths in a decomposition almost surely.
Convergence in the Hardy norm gives convergence on the space of processes
modulo indistinguishability.

The existence claim allows both an infinite sequence and a finite basis.
In the finite case the coefficient sequence is zero beyond the basis length.
-/

namespace OMA.S_mo_425228

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

abbrev Process (Ω : Type) := ℝ≥0 → Ω → ℝ

def Cadlag (x : ℝ≥0 → ℝ) : Prop :=
  (∀ t, ContinuousWithinAt x (Ici t) t) ∧
    ∀ t, 0 < t → ∃ l, Tendsto x (𝓝[<] t) (𝓝 l)

variable {Ω : Type} [m : MeasurableSpace Ω]

/-- Localization in nonnegative real time. The localizing times may take the value infinity. -/
def LocalMartingale (F : Filtration ℝ≥0 m) (μ : Measure Ω) (M : Process Ω) : Prop :=
  Adapted F M ∧ (∀ᵐ ω ∂μ, Cadlag (fun t => M t ω)) ∧
    ∃ τ : ℕ → Ω → WithTop ℝ≥0,
      (∀ᵐ ω ∂μ, Monotone (fun n => τ n ω) ∧
        ∀ t : ℝ≥0, ∀ᶠ n in atTop, (t : WithTop ℝ≥0) ≤ τ n ω) ∧
      ∀ n, IsStoppingTime F (τ n) ∧ Martingale (stoppedProcess M (τ n)) F μ

/-- Sum of squared increments on the partition of `[0,t]` into `2^n` equal pieces. -/
noncomputable def sumSquaredIncrements (M : Process Ω) (t : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  ∑ k ∈ Finset.range (2 ^ n), (Real.toNNReal
    ((M (t * ((k + 1 : ℕ) : ℝ≥0) / 2 ^ n) ω - M (t * (k : ℝ≥0) / 2 ^ n) ω) ^ 2))

/-- The components and the integer-time quadratic variation used in the Hardy norm. -/
structure Decomposition (F : Filtration ℝ≥0 m) (μ : Measure Ω) (X : Process Ω) where
  M : Process Ω
  A : Process Ω
  q : ℕ → Ω → ℝ≥0
  localM : LocalMartingale F μ M
  initial : ∀ᵐ ω ∂μ, M 0 ω = 0
  adaptedA : Adapted F A
  variationA : ∀ᵐ ω ∂μ, LocallyBoundedVariationOn (fun t => A t ω) univ
  decomposition : ∀ᵐ ω ∂μ, ∀ t, X t ω = M t ω + A t ω
  quadraticVariation : ∀ k : ℕ,
    TendstoInMeasure μ (sumSquaredIncrements M (k : ℝ≥0)) atTop (q k)

/-- Total variation on nonnegative time, including the initial jump from zero. -/
noncomputable def totalVariation (x : ℝ≥0 → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |x 0| + eVariationOn x univ

noncomputable def hardyNorm (p : ℝ) (F : Filtration ℝ≥0 m) (μ : Measure Ω)
    (X : Process Ω) : ℝ≥0∞ :=
  ⨅ d : Decomposition F μ X,
    (∫⁻ ω, ((⨆ k, (d.q k ω : ℝ≥0∞)) ^ (1 / 2 : ℝ) +
      totalVariation (fun t => d.A t ω)) ^ p ∂μ) ^ (1 / p)

def HardyProcess (p : ℝ) (F : Filtration ℝ≥0 m) (μ : Measure Ω) :=
  {X : Process Ω // Adapted F X ∧ (∀ᵐ ω ∂μ, Cadlag (fun t => X t ω)) ∧
    hardyNorm p F μ X ≠ ∞}

theorem main :
    ∀ (p : ℝ), p ∈ Icc 1 2 →
      ∀ (Ω : Type) (m : MeasurableSpace Ω) (F : Filtration ℝ≥0 m)
        (μ : @Measure Ω m), IsProbabilityMeasure μ →
      ∃ (length : WithTop ℕ) (e : ℕ → HardyProcess p F μ),
        ∀ X : HardyProcess p F μ, ∃! c : ℕ → ℝ,
          (∀ i : ℕ, length ≤ (i : WithTop ℕ) → c i = 0) ∧
          Tendsto (fun n : ℕ => hardyNorm p F μ
            (fun t ω => X.val t ω - ∑ i ∈ Finset.range n, c i * (e i).val t ω))
            atTop (𝓝 0) := by
  sorry

end OMA.S_mo_425228
