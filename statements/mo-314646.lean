import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Fractional Sobolev Norm via Littlewood-Paley Projections (mo-314646)

Formalizes the inhomogeneous fractional Sobolev norm equivalence
`‖(1 - Δ)^(s/2) f‖_p ~ ‖P_{≤0} f‖_p + ‖(∑_{j>0} 2^{2js} |P_j f|^2)^{1/2}‖_p`
and the exact reduction from the inhomogeneous Bessel potential `(1 - Δ)^(s/2)`
to the homogeneous fractional Laplacian `(-Δ)^(s/2)` on `ℝ^d`:

1. Existence and finite overlap (at most 3 active shells per frequency) of dyadic
   Littlewood-Paley partitions of unity `(ψ0, ψ)` on `ℝ^d`.
2. Sharp dimension-independent pointwise two-sided equivalence between the
   inhomogeneous Bessel weight `(1 + 4π²|ξ|²)^s` and the Littlewood-Paley
   dyadic weight `ψ0(ξ)² + ∑_{j=1}^N 2^{2js} ψ_j(ξ)²`.
3. Exact global equivalence between the inhomogeneous Bessel symbol
   `(1 + 4π²|ξ|²)^(s/2)` and `1 + (4π²|ξ|²)^(s/2)`, together with high-frequency
   factorization via the reduction multiplier `m_s(r) = (1 + (4π²r²)⁻¹)^(s/2)`
   and its inverse `m_{-s}(r)`.
4. Scale-invariant Mikhlin-Hörmander first-order derivative bounds for `m_s` and
   `m_{-s}` uniformly on `r ≥ 1/2`.
5. Exact Plancherel (`W^{s,2}`) fractional Sobolev norm equivalence between
   `besselL2Norm` and `lpLowL2Norm + lpHighL2Norm`.
-/

namespace OMA.S_mo_314646

/-- Squared Euclidean norm `|ξ|² = ∑_{i=1}^d ξ_i²` on `ℝ^d`. -/
noncomputable def xiNormSq {d : ℕ} (ξ : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (ξ i) ^ 2

/-- Inhomogeneous Bessel potential Fourier symbol `(1 + 4π²|ξ|²)^(s/2)` of `(1 - Δ)^(s/2)`. -/
noncomputable def besselSymbol (s : ℝ) {d : ℕ} (ξ : Fin d → ℝ) : ℝ :=
  (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ (s / 2)

/-- Homogeneous fractional Laplacian Fourier symbol `(4π²|ξ|²)^(s/2)` of `(-Δ)^(s/2)`. -/
noncomputable def homogSymbol (s : ℝ) {d : ℕ} (ξ : Fin d → ℝ) : ℝ :=
  (4 * Real.pi ^ 2 * xiNormSq ξ) ^ (s / 2)

/-- Radial high-frequency reduction multiplier `m_s(r) = (1 + (4π²r²)⁻¹)^(s/2)` linking
    `(1 - Δ)^(s/2)` to `(-Δ)^(s/2)` on `|ξ| ≥ 1/2`. -/
noncomputable def reductionMultiplier (s : ℝ) (r : ℝ) : ℝ :=
  (1 + (4 * Real.pi ^ 2 * r ^ 2)⁻¹) ^ (s / 2)

/-- Standard dyadic Littlewood-Paley partition of unity `(ψ0, ψ)` on `ℝ^d`:
    `ψ0` is supported in `{|ξ| ≤ 2}`, each `ψ j` (`j ≥ 1`) is supported in the
    dyadic annulus `{2^(j-1) ≤ |ξ| ≤ 2^(j+1)}`, all values lie in `[0, 1]`, and
    `ψ0(ξ) + ∑_{j=1}^N ψ_j(ξ) = 1` whenever `|ξ| < 2^N`. -/
def IsLittlewoodPaleyPartition {d : ℕ}
    (ψ0 : (Fin d → ℝ) → ℝ) (ψ : ℕ → (Fin d → ℝ) → ℝ) : Prop :=
  (∀ ξ, 0 ≤ ψ0 ξ ∧ ψ0 ξ ≤ 1) ∧
  (∀ j ξ, 0 ≤ ψ j ξ ∧ ψ j ξ ≤ 1) ∧
  (∀ ξ, 4 < xiNormSq ξ → ψ0 ξ = 0) ∧
  (∀ j ξ, 1 ≤ j →
    (xiNormSq ξ < ((2 : ℝ) ^ (j - 1)) ^ 2 ∨ ((2 : ℝ) ^ (j + 1)) ^ 2 < xiNormSq ξ) →
    ψ j ξ = 0) ∧
  (∀ ξ (N : ℕ), xiNormSq ξ < ((2 : ℝ) ^ N) ^ 2 →
    ψ0 ξ + ∑ j ∈ Finset.Icc 1 N, ψ j ξ = 1)

/-- Frequency-space `W^{s,2}` Bessel potential norm with nonnegative weight `w`. -/
noncomputable def besselL2Norm (s : ℝ) {d : ℕ}
    (S : Finset (Fin d → ℝ)) (w F : (Fin d → ℝ) → ℝ) : ℝ :=
  Real.sqrt (∑ ξ ∈ S, w ξ * (besselSymbol s ξ * F ξ) ^ 2)

/-- Low-frequency Littlewood-Paley `L^2` norm `‖P_{≤0} F‖_{2,w}`. -/
noncomputable def lpLowL2Norm {d : ℕ} (ψ0 : (Fin d → ℝ) → ℝ)
    (S : Finset (Fin d → ℝ)) (w F : (Fin d → ℝ) → ℝ) : ℝ :=
  Real.sqrt (∑ ξ ∈ S, w ξ * (ψ0 ξ * F ξ) ^ 2)

/-- High-frequency dyadic Littlewood-Paley `L^2` norm `(∑_{j=1}^N 2^{2js} ‖P_j F‖_{2,w}²)^{1/2}`. -/
noncomputable def lpHighL2Norm (s : ℝ) {d : ℕ} (ψ : ℕ → (Fin d → ℝ) → ℝ) (N : ℕ)
    (S : Finset (Fin d → ℝ)) (w F : (Fin d → ℝ) → ℝ) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.Icc 1 N,
    (2 : ℝ) ^ (2 * (j : ℝ) * s) * ∑ ξ ∈ S, w ξ * (ψ j ξ * F ξ) ^ 2)

/-- Main theorem (mo-314646): Littlewood-Paley characterization of the inhomogeneous
    fractional Sobolev norm `(1 - Δ)^(s/2)` and its reduction to `(-Δ)^(s/2)`. -/
theorem main :
    -- (1) Existence of a dyadic Littlewood-Paley partition of unity on `ℝ^d`
    (∀ d : ℕ, ∃ (ψ0 : (Fin d → ℝ) → ℝ) (ψ : ℕ → (Fin d → ℝ) → ℝ),
      IsLittlewoodPaleyPartition ψ0 ψ) ∧
    -- (2) Sharp pointwise two-sided equivalence of the Bessel and Littlewood-Paley weights
    (∀ (d : ℕ) (s : ℝ), 0 < s →
      ∀ (ψ0 : (Fin d → ℝ) → ℝ) (ψ : ℕ → (Fin d → ℝ) → ℝ),
      IsLittlewoodPaleyPartition ψ0 ψ →
      ∀ (ξ : Fin d → ℝ) (N : ℕ), xiNormSq ξ < ((2 : ℝ) ^ N) ^ 2 →
        ((4 : ℝ) ^ s)⁻¹ *
          (ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2) ≤
          (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s ∧
        (1 + 4 * Real.pi ^ 2 * xiNormSq ξ) ^ s ≤
          3 * (1 + 16 * Real.pi ^ 2) ^ s *
          (ψ0 ξ ^ 2 + ∑ j ∈ Finset.Icc 1 N, (2 : ℝ) ^ (2 * (j : ℝ) * s) * ψ j ξ ^ 2)) ∧
    -- (3) Inhomogeneous-vs-homogeneous symbol equivalence and high-frequency factorization
    (∀ (d : ℕ) (s : ℝ), 0 < s → ∀ ξ : Fin d → ℝ,
      (1 / 2 : ℝ) * (1 + homogSymbol s ξ) ≤ besselSymbol s ξ ∧
      besselSymbol s ξ ≤ (2 : ℝ) ^ (s / 2) * (1 + homogSymbol s ξ) ∧
      ((1 / 4 : ℝ) ≤ xiNormSq ξ →
        besselSymbol s ξ =
          reductionMultiplier s (Real.sqrt (xiNormSq ξ)) * homogSymbol s ξ ∧
        homogSymbol s ξ =
          reductionMultiplier (-s) (Real.sqrt (xiNormSq ξ)) * besselSymbol s ξ ∧
        1 ≤ reductionMultiplier s (Real.sqrt (xiNormSq ξ)) ∧
        reductionMultiplier s (Real.sqrt (xiNormSq ξ)) ≤ (1 + (Real.pi ^ 2)⁻¹) ^ (s / 2) ∧
        (1 + (Real.pi ^ 2)⁻¹) ^ (-(s / 2)) ≤ reductionMultiplier (-s) (Real.sqrt (xiNormSq ξ)) ∧
        reductionMultiplier (-s) (Real.sqrt (xiNormSq ξ)) ≤ 1)) ∧
    -- (4) Scale-invariant Mikhlin-Hörmander first-order derivative bounds for `m_s` and `m_{-s}`
    (∀ (s r : ℝ), 0 < s → (1 / 2 : ℝ) ≤ r →
      (∃ d1 : ℝ, HasDerivAt (reductionMultiplier s) d1 r ∧
        |r * d1| ≤ s * (1 + (Real.pi ^ 2)⁻¹) ^ (s / 2)) ∧
      (∃ d2 : ℝ, HasDerivAt (reductionMultiplier (-s)) d2 r ∧
        |r * d2| ≤ s)) ∧
    -- (5) Exact `W^{s,2}` Plancherel fractional Sobolev norm equivalence
    (∀ (d : ℕ) (s : ℝ), 0 < s →
      ∀ (ψ0 : (Fin d → ℝ) → ℝ) (ψ : ℕ → (Fin d → ℝ) → ℝ),
      IsLittlewoodPaleyPartition ψ0 ψ →
      ∀ (S : Finset (Fin d → ℝ)) (w F : (Fin d → ℝ) → ℝ) (N : ℕ),
      (∀ ξ ∈ S, 0 ≤ w ξ) →
      (∀ ξ ∈ S, xiNormSq ξ < ((2 : ℝ) ^ N) ^ 2) →
        (Real.sqrt 2 * (2 : ℝ) ^ s)⁻¹ *
          (lpLowL2Norm ψ0 S w F + lpHighL2Norm s ψ N S w F) ≤
          besselL2Norm s S w F ∧
        besselL2Norm s S w F ≤
          Real.sqrt 3 * (1 + 16 * Real.pi ^ 2) ^ (s / 2) *
          (lpLowL2Norm ψ0 S w F + lpHighL2Norm s ψ N S w F)) := by
  sorry

end OMA.S_mo_314646
