import Mathlib

/-!
# Existence theorem for a partially parabolic cross-diffusion system

Source: https://arxiv.org/abs/2304.04329
Credit: @dr-jun

What is stated: Xiangsheng Xu (arXiv:2304.04329, 2023) studies the two-species competing
population cross-diffusion initial-boundary value problem (1.1)-(1.4) on a bounded Lipschitz
domain `Ω ⊂ ℝ^(N+1)` and time horizon `T > 0`:
  `∂_t ρ = Δ ρ + div (ρ ∇ μ)`   in `Ω_T = Ω × (0, T)`,
  `∂_t μ = Δ μ + div (μ ∇ ρ)`   in `Ω_T = Ω × (0, T)`,
  `∇ ρ · n = ∇ μ · n = 0`       on `∂Ω × (0, T)`,
  `ρ(x, 0) = ρ₀(x)`, `μ(x, 0) = μ₀(x)` on `Ω`,
under hypotheses (H1) `∂Ω` is Lipschitz and (H2) `ρ₀, μ₀ ≥ 0` with `ρ₀ ln ρ₀, μ₀ ln μ₀ ∈ L¹(Ω)`.

Because the diffusion matrix `[[1, ρ], [μ, 1]]` has eigenvalue `1 - √(ρ μ)`, which changes sign
across `√(ρ μ) = 1`, Theorem 1.2 of the paper proves weak existence only for the truncated
system (1.34)-(1.35) where `√(ρ μ)` is replaced by `θ₁(√(ρ μ)) = min(1, √(ρ μ))`, matching the
original system only in the parabolic region `{√(ρ μ) < 1}`. The abstract states as an open
problem whether one can construct a vector-valued weak solution `(ρ, μ)` satisfying the
unmodified original system (1.1)-(1.4) in both the parabolic and anti-parabolic regions.
-/

namespace OMA.S_arxiv_2304_04329

open MeasureTheory

/-- Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- First `N` coordinates of a vector in `ℝ^(N+1)`. -/
def initCoord {N : ℕ} (v : E (N + 1)) : E N :=
  WithLp.toLp 2 (fun i : Fin N => v i.castSucc)

/-- Last coordinate of a vector in `ℝ^(N+1)`. -/
def lastCoord {N : ℕ} (v : E (N + 1)) : ℝ :=
  v (Fin.last N)

/-- Bounded connected open domain in `ℝ^(N+1)` with Lipschitz boundary (hypothesis (H1)). -/
def IsBoundedLipschitzDomain {N : ℕ} (Ω : Set (E (N + 1))) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
  ∀ x₀ ∈ frontier Ω,
    ∃ (r : ℝ) (Q : E (N + 1) ≃ₗᵢ[ℝ] E (N + 1)) (γ : E N → ℝ) (K : NNReal),
      0 < r ∧ LipschitzWith K γ ∧
      ∀ y ∈ Metric.ball x₀ r,
        y ∈ Ω ↔ γ (initCoord (Q (y - x₀))) < lastCoord (Q (y - x₀))

/-- Space-time cylinder `Ω_T = Ω × (0, T)`. -/
def spaceTime {N : ℕ} (Ω : Set (E (N + 1))) (T : ℝ) : Set (E (N + 1) × ℝ) :=
  Ω ×ˢ Set.Ioo 0 T

/-- Nonnegative initial density with finite Boltzmann entropy `f ln f ∈ L¹(Ω)` (hypothesis (H2)). -/
def HasFiniteEntropy {N : ℕ} (Ω : Set (E (N + 1))) (f : E (N + 1) → ℝ) : Prop :=
  (∀ x ∈ Ω, 0 ≤ f x) ∧
  IntegrableOn f Ω volume ∧
  IntegrableOn (fun x => f x * Real.log (f x)) Ω volume

/-- Uniform-in-time entropy bound `u ln u ∈ L^∞(0, T; L¹(Ω))` (condition (D1)). -/
def HasLinfL1Entropy {N : ℕ} (Ω : Set (E (N + 1))) (T : ℝ) (u : E (N + 1) × ℝ → ℝ) : Prop :=
  ∃ M : ℝ, ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
    IntegrableOn (fun x => u (x, t) * Real.log (u (x, t))) Ω volume ∧
    ∫ x in Ω, |u (x, t) * Real.log (u (x, t))| ≤ M

/-- Time partial derivative `∂_t φ` of a space-time test function. -/
noncomputable def partialT {N : ℕ} (φ : E (N + 1) × ℝ → ℝ) (p : E (N + 1) × ℝ) : ℝ :=
  fderiv ℝ φ p (0, 1)

/-- Spatial partial derivative `∂_{x_i} φ` of a space-time test function. -/
noncomputable def partialX {N : ℕ} (φ : E (N + 1) × ℝ → ℝ) (p : E (N + 1) × ℝ)
    (i : Fin (N + 1)) : ℝ :=
  fderiv ℝ φ p (EuclideanSpace.single i 1, 0)

/-- Integrable weak spatial gradient `g = ∇_x u` on `Ω_T`. -/
def HasWeakSpatialGrad {N : ℕ} (Ω : Set (E (N + 1))) (T : ℝ)
    (u : E (N + 1) × ℝ → ℝ) (g : E (N + 1) × ℝ → Fin (N + 1) → ℝ) : Prop :=
  IntegrableOn u (spaceTime Ω T) volume ∧
  (∀ i : Fin (N + 1), IntegrableOn (fun p => g p i) (spaceTime Ω T) volume) ∧
  ∀ (i : Fin (N + 1)) (ψ : E (N + 1) × ℝ → ℝ),
    ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ spaceTime Ω T →
    ∫ p in spaceTime Ω T, u p * partialX ψ p i =
      - ∫ p in spaceTime Ω T, g p i * ψ p

/-- Weak solution `(ρ, μ)` of the full unmodified cross-diffusion system (1.1)-(1.4)
on both the parabolic region `{√(ρ μ) < 1}` and the anti-parabolic region `{√(ρ μ) ≥ 1}`. -/
def IsWeakSolutionFull {N : ℕ} (Ω : Set (E (N + 1))) (T : ℝ)
    (ρ₀ μ₀ : E (N + 1) → ℝ)
    (ρ μ : E (N + 1) × ℝ → ℝ)
    (gρ gμ : E (N + 1) × ℝ → Fin (N + 1) → ℝ) : Prop :=
  (∀ p ∈ spaceTime Ω T, 0 ≤ ρ p ∧ 0 ≤ μ p) ∧
  HasLinfL1Entropy Ω T ρ ∧
  HasLinfL1Entropy Ω T μ ∧
  HasWeakSpatialGrad Ω T ρ gρ ∧
  HasWeakSpatialGrad Ω T μ gμ ∧
  (∀ i : Fin (N + 1),
    IntegrableOn (fun p => gρ p i + ρ p * gμ p i) (spaceTime Ω T) volume) ∧
  (∀ i : Fin (N + 1),
    IntegrableOn (fun p => gμ p i + μ p * gρ p i) (spaceTime Ω T) volume) ∧
  ∀ φ₁ φ₂ : E (N + 1) × ℝ → ℝ,
    ContDiff ℝ 1 φ₁ → ContDiff ℝ 1 φ₂ →
    (∀ x ∈ Ω, φ₁ (x, T) = 0 ∧ φ₂ (x, T) = 0) →
    (∫ p in spaceTime Ω T, ρ p * partialT φ₁ p =
      ∫ p in spaceTime Ω T,
        (∑ i : Fin (N + 1), (gρ p i + ρ p * gμ p i) * partialX φ₁ p i) -
        ∫ x in Ω, ρ₀ x * φ₁ (x, 0)) ∧
    (∫ p in spaceTime Ω T, μ p * partialT φ₂ p =
      ∫ p in spaceTime Ω T,
        (∑ i : Fin (N + 1), (gμ p i + μ p * gρ p i) * partialX φ₂ p i) -
        ∫ x in Ω, μ₀ x * φ₂ (x, 0))

theorem main :
    ∀ (N : ℕ) (Ω : Set (E (N + 1))) (T : ℝ) (ρ₀ μ₀ : E (N + 1) → ℝ),
      IsBoundedLipschitzDomain Ω →
      0 < T →
      HasFiniteEntropy Ω ρ₀ →
      HasFiniteEntropy Ω μ₀ →
      ∃ (ρ μ : E (N + 1) × ℝ → ℝ)
        (gρ gμ : E (N + 1) × ℝ → Fin (N + 1) → ℝ),
        IsWeakSolutionFull Ω T ρ₀ μ₀ ρ μ gρ gμ := by
  sorry

end OMA.S_arxiv_2304_04329
