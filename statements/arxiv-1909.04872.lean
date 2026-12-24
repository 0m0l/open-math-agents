import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The critical parameter of a singular Dirichlet problem

Nikolaos S. Papageorgiou, Vicenţiu D. Rădulescu, and Dušan D. Repovš,
https://arxiv.org/abs/1909.04872, equation (25) and Remark 2.
The authors conjecture that the infimum of the admissible parameters is
itself inadmissible. Use their definition of solution before Proposition 3.
Credit: @samuelmichelich
-/

namespace OMA.S_arxiv_1909_04872

open MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {n : ℕ}

/-- A bounded domain with C² boundary, represented near each boundary
point by the negative side of a regular C² defining function. -/
def IsC2Domain (Ω : Set (Space n)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
  ∀ z ∈ frontier Ω, ∃ (V : Set (Space n)) (g : Space n → ℝ),
    IsOpen V ∧ z ∈ V ∧ ContDiffOn ℝ 2 g V ∧ g z = 0 ∧
    fderiv ℝ g z ≠ 0 ∧ ∀ y ∈ V, y ∈ Ω ↔ g y < 0

def sobolevExponent (n : ℕ) : ℝ≥0∞ :=
  if n = 2 then ⊤ else ENNReal.ofReal (2 * (n : ℝ) / ((n : ℝ) - 2))

def primitive (f : Space n → ℝ → ℝ) (z : Space n) (x : ℝ) : ℝ :=
  ∫ t in 0..x, f z t

/-- The five conditions H(f), with the uniform limits expressed by
thresholds that are independent of the spatial variable. -/
def ReactionHypotheses (Ω : Set (Space n)) (f : Space n → ℝ → ℝ) : Prop :=
  let μ := volume.restrict Ω
  (∀ x, AEMeasurable (fun z => f z x) μ) ∧
  (∀ᵐ z ∂μ, Continuous (f z) ∧ f z 0 = 0) ∧
  ∃ (r : ℝ) (a : Space n → ℝ),
    2 < r ∧ ENNReal.ofReal r < sobolevExponent n ∧ MemLp a ⊤ μ ∧
    (∀ᵐ z ∂μ, ∀ x ≥ 0, f z x ≤ a z * (1 + x ^ (r - 1))) ∧
    (∀ B : ℝ, ∃ M > 0, ∀ᵐ z ∂μ, ∀ x ≥ M, B ≤ primitive f z x / x ^ 2) ∧
    (∃ τ β₀ : ℝ, r - 2 < τ ∧ ENNReal.ofReal τ < sobolevExponent n ∧ 0 < β₀ ∧
      ∀ ε > 0, ∃ M > 0, ∀ᵐ z ∂μ, ∀ x ≥ M,
        β₀ - ε ≤ (f z x * x - 2 * primitive f z x) / x ^ τ) ∧
    (∀ ρ > 0, ∀ ℓ > 0, ∃ ξ > 0, ∀ᵐ z ∂μ,
      MonotoneOn (fun x => ℓ * f z x + ξ * x) (Icc 0 ρ)) ∧
    (∀ s > 0, ∃ m > 0, ∀ᵐ z ∂μ, IsGLB (f z '' Ici s) m) ∧
    (∃ q δ₀ c : ℝ, 2 < q ∧ 0 < δ₀ ∧ 0 < c ∧
      ∀ᵐ z ∂μ, ∀ x ∈ Icc 0 δ₀, c * x ^ (q - 1) ≤ f z x) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ᵐ z ∂μ, ∀ x ∈ Ioo 0 δ,
      |primitive f z x / x ^ 2| < ε)

def gradient (v : Space n → ℝ) (z : Space n) : Space n :=
  WithLp.toLp 2 (fun i => fderiv ℝ v z (EuclideanSpace.single i 1))

/-- Membership in H¹₀ with weak gradient G, using its definition as the
closure of compactly supported smooth functions in the H¹ norm. -/
def HasZeroTraceGradient (Ω : Set (Space n)) (v : Space n → ℝ)
    (G : Space n → Space n) : Prop :=
  let μ := volume.restrict Ω
  MemLp v 2 μ ∧ MemLp G 2 μ ∧
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ φ : Space n → ℝ,
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧
    eLpNorm (fun z => v z - φ z) 2 μ < ε ∧
    eLpNorm (fun z => G z - gradient φ z) 2 μ < ε

/-- The solution conditions (a)–(c) preceding Proposition 3. -/
def IsPositiveSolution (Ω : Set (Space n)) (f : Space n → ℝ → ℝ)
    (γ ℓ : ℝ) (u : Space n → ℝ) (Du : Space n → Space n) : Prop :=
  let μ := volume.restrict Ω
  HasZeroTraceGradient Ω u Du ∧ MemLp u ⊤ μ ∧
  (∀ᵐ z ∂μ, 0 < u z) ∧ Integrable (fun z => u z ^ (-γ)) μ ∧
  (∃ c > 0, ∀ᵐ z ∂μ, c * Metric.infDist z (frontier Ω) ≤ u z) ∧
  ∀ (v : Space n → ℝ) (Dv : Space n → Space n), HasZeroTraceGradient Ω v Dv →
    Integrable (fun z => u z ^ (-γ) * v z) μ ∧
    Integrable (fun z => f z (u z) * v z) μ ∧
    (∫ z in Ω, ⟪Du z, Dv z⟫_ℝ) + (∫ z in Ω, u z ^ (-γ) * v z) =
      ℓ * (∫ z in Ω, f z (u z) * v z)

def admissible (Ω : Set (Space n)) (f : Space n → ℝ → ℝ) (γ : ℝ) : Set ℝ :=
  {ℓ | 0 < ℓ ∧ ∃ u Du, IsPositiveSolution Ω f γ ℓ u Du}

/-- Remark 2, with the critical value defined by equation (25). -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ (Ω : Set (Space n)), IsC2Domain Ω →
    ∀ (γ : ℝ), γ ∈ Ioo (0 : ℝ) 1 → ∀ f : Space n → ℝ → ℝ,
    ReactionHypotheses Ω f → sInf (admissible Ω f γ) ∉ admissible Ω f γ := by
  sorry

end

end OMA.S_arxiv_1909_04872
