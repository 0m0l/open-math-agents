import Mathlib

/-!
# Pathwise uniqueness for the two-dimensional stochastic Gierer–Meinhardt morphogenesis system

Source: https://arxiv.org/abs/2103.05400
Credit: @dr-jun

What is stated: Hausenblas and Panda (arXiv:2103.05400v2, Sections 1.3, 2, 3, and 5) study the
stochastic activator-inhibitor Gierer–Meinhardt reaction-diffusion system modeling biological
morphogenesis on a bounded domain `𝒪 ⊂ ℝ^d` (`d ∈ {1, 2}`) with homogeneous Neumann boundary
conditions and linear multiplicative infinite-dimensional `Q`-Wiener noise (written in Itô form
after the Stratonovich correction in Section 3):
  `du(t) = [r_u Δu(t) + κ_u u(t)² / v(t) - (μ_u - (1/2) σ_u² q₁(x)) u(t)] dt + σ_u u(t) dW₁(t)`,
  `dv(t) = [r_v Δv(t) + κ_v u(t)² - (μ_v - (1/2) σ_v² q₂(x)) v(t)] dt + σ_v v(t) dW₂(t)`,
where `W_j(t, x) = ∑_{k ∈ ℕ × ℕ} β_k^j(t) (1 + λ_k)^{-γ_j / 2} e_k(x)` (`γ_j > 2`) are two
independent `Q_j = (I - Δ_N)^{-γ_j}`-Wiener processes on `L²(𝒪)` for the 2D square domain
`𝒪 = (0, 1)²` with Neumann eigenvalues `λ_{l,m} = (l π)² + (m π)²` and orthonormal cosine
eigenfunctions `e_{l,m}(x, y)`, and `q_j(x) = ∑_k (1 + λ_k)^{-γ_j} e_k(x)²` is the spatial
Stratonovich-to-Itô trace density.

In dimension one, Hausenblas and Panda prove pathwise uniqueness (Theorem 5.2). In dimension two,
pathwise uniqueness for solutions in `C_b([0, T]; L²(𝒪))` (with `u ∈ L²(0, T; H^{2-ρ}_2(𝒪))`
for `ρ ∈ (1, 6/5)` and `v ∈ L²(0, T; H^1_2(𝒪))`) is explicitly stated as an open problem.
We formalize this exact 2D pathwise uniqueness conjecture using the spectral Neumann eigenbasis
of `(0, 1)²`, standard Mathlib Gaussian increments for independent Brownian coordinates, and
`L²(ℙ)` convergence of dyadic left-endpoint Riemann–Itô sums for the stochastic integral.
-/

namespace OMA.S_arxiv_2103_05400

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal NNReal

noncomputable section

/-- Two-dimensional unit square domain `𝒪 = (0, 1) × (0, 1)`. -/
def square2D : Set (ℝ × ℝ) :=
  Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1

/-- 1D Neumann cosine eigenfunction normalization factor (`1` for `k = 0`, `√2` for `k ≥ 1`). -/
def neumannNorm1D (k : ℕ) : ℝ :=
  if k = 0 then 1 else Real.sqrt 2

/-- Orthonormal Neumann Laplacian eigenfunction `e_{l,m}(x, y)` on `𝒪 = (0, 1)²`. -/
def neumannEigenfun (k : ℕ × ℕ) (x : ℝ × ℝ) : ℝ :=
  neumannNorm1D k.1 * Real.cos ((k.1 : ℝ) * Real.pi * x.1) *
    (neumannNorm1D k.2 * Real.cos ((k.2 : ℝ) * Real.pi * x.2))

/-- Neumann Laplacian eigenvalue `λ_{l,m} = (l π)² + (m π)²` on `𝒪 = (0, 1)²`. -/
def neumannEigenval (k : ℕ × ℕ) : ℝ :=
  ((k.1 : ℝ) * Real.pi) ^ 2 + ((k.2 : ℝ) * Real.pi) ^ 2

/-- Spatial trace density `q_γ(x) = ∑_k (1 + λ_k)^{-γ} e_k(x)²` entering the Stratonovich-to-Itô
correction for `Q = (I - Δ_N)^{-γ}` with `γ > 2`. -/
def stratonovichCorr (γ : ℝ) (x : ℝ × ℝ) : ℝ :=
  ∑' k : ℕ × ℕ, (1 + neumannEigenval k) ^ (-γ) * (neumannEigenfun k x) ^ 2

/-- Spectral inner product `⟨f, e_k⟩_{L²(𝒪)}`. -/
def modeCoeff (f : ℝ × ℝ → ℝ) (k : ℕ × ℕ) : ℝ :=
  ∫ x in square2D, f x * neumannEigenfun k x

/-- Standard real Brownian motion on `[0, T]` with continuous sample paths, starting at `0`,
and independent `𝒩(0, t - s)` increments. -/
def IsStandardBrownian {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (T : ℝ)
    (β : ℝ → Ω → ℝ) : Prop :=
  (∀ ω, β 0 ω = 0) ∧
  (∀ ω, ContinuousOn (fun t => β t ω) (Icc 0 T)) ∧
  (∀ t ∈ Icc 0 T, Measurable (β t)) ∧
  (∀ (s t : ℝ), 0 ≤ s → (hst : s < t) → t ≤ T →
    μ.map (fun ω => β t ω - β s ω) = gaussianReal 0 ⟨t - s, sub_nonneg.mpr hst.le⟩) ∧
  (∀ (m : ℕ) (ts : Fin (m + 1) → ℝ),
    (∀ i, ts i ∈ Icc 0 T) →
    (∀ i j, i < j → ts i < ts j) →
    iIndepFun (fun i : Fin m => fun ω => β (ts i.succ) ω - β (ts i.castSucc) ω) μ)

/-- Dyadic `n`-th left-endpoint Riemann–Itô approximation of the modal stochastic integral
`∫₀ᵗ ⟨g(s) e_k, dW_γ(s)⟩` driven by coordinate Brownian motions `β`. -/
def dyadicItoSum {Ω : Type*} (γ : ℝ) (β : (ℕ × ℕ) → ℝ → Ω → ℝ)
    (g : ℝ → Ω → ℝ × ℝ → ℝ) (k : ℕ × ℕ) (t : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ r ∈ Finset.range (2 ^ n),
    let s₀ : ℝ := (r : ℝ) * t / (2 ^ n : ℝ)
    let s₁ : ℝ := ((r + 1 : ℕ) : ℝ) * t / (2 ^ n : ℝ)
    ∑' j : ℕ × ℕ,
      (1 + neumannEigenval j) ^ (-γ / 2) *
        (∫ x in square2D, g s₀ ω x * neumannEigenfun k x * neumannEigenfun j x) *
        (β j s₁ ω - β j s₀ ω)

/-- `I` is the `L²(μ)` modal Itô stochastic integral `∫₀ᵗ ⟨g(s) e_k, dW_γ(s)⟩`. -/
def IsModalItoIntegral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (γ : ℝ) (β : (ℕ × ℕ) → ℝ → Ω → ℝ) (g : ℝ → Ω → ℝ × ℝ → ℝ)
    (k : ℕ × ℕ) (t : ℝ) (I : Ω → ℝ) : Prop :=
  Tendsto (fun n : ℕ => ∫ ω, (dyadicItoSum γ β g k t n ω - I ω) ^ 2 ∂μ) atTop (𝓝 0)

/-- Spectral Sobolev-class weak/strong solution `(u, v)` to the 2D stochastic Gierer–Meinhardt
system (1.7)–(1.8) of Hausenblas & Panda on `𝒪 = (0, 1)²` over `[0, T]` with parameters
`r_u, r_v, κ_u, κ_v, μ_u, μ_v, σ_u, σ_v > 0`, noise exponents `γ₁, γ₂ > 2`, and `ρ ∈ (1, 6/5)`. -/
def IsStochGMSolution2D {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (T r_u r_v κ_u κ_v μ_u μ_v σ_u σ_v γ₁ γ₂ ρ : ℝ)
    (β₁ β₂ : (ℕ × ℕ) → ℝ → Ω → ℝ)
    (u₀ v₀ : ℝ × ℝ → ℝ)
    (u v : ℝ → Ω → ℝ × ℝ → ℝ) : Prop :=
  -- Almost sure positivity and `C_b([0, T]; L²(𝒪))` + fractional Sobolev `L²(0, T; H^{2-ρ}_2)` / `H^1_2` bounds
  (∀ᵐ ω ∂μ,
    (∀ t ∈ Icc 0 T, ∀ x ∈ square2D, 0 ≤ u t ω x ∧ 0 < v t ω x) ∧
    (∃ M : ℝ, ∀ t ∈ Icc 0 T,
      IntegrableOn (fun x => (u t ω x) ^ 2) square2D volume ∧
      IntegrableOn (fun x => (v t ω x) ^ 2) square2D volume ∧
      (∫ x in square2D, (u t ω x) ^ 2) ≤ M ∧
      (∫ x in square2D, (v t ω x) ^ 2) ≤ M) ∧
    (∀ k : ℕ × ℕ, ContinuousOn (fun t => modeCoeff (u t ω) k) (Icc 0 T) ∧
      ContinuousOn (fun t => modeCoeff (v t ω) k) (Icc 0 T)) ∧
    IntegrableOn
      (fun t => ∑' k : ℕ × ℕ, (1 + neumannEigenval k) ^ (2 - ρ) * (modeCoeff (u t ω) k) ^ 2)
      (Icc 0 T) volume ∧
    IntegrableOn
      (fun t => ∑' k : ℕ × ℕ, (1 + neumannEigenval k) * (modeCoeff (v t ω) k) ^ 2)
      (Icc 0 T) volume ∧
    (∀ x ∈ square2D, u 0 ω x = u₀ x ∧ v 0 ω x = v₀ x)) ∧
  -- Modal weak form of the coupled 2D stochastic Gierer–Meinhardt equations for every mode `k` and `t ∈ [0, T]`
  (∀ (k : ℕ × ℕ) (t : ℝ), t ∈ Icc 0 T →
    ∃ (Iu Iv : Ω → ℝ),
      IsModalItoIntegral μ γ₁ β₁ u k t Iu ∧
      IsModalItoIntegral μ γ₂ β₂ v k t Iv ∧
      (∀ᵐ ω ∂μ,
        modeCoeff (u t ω) k = modeCoeff u₀ k +
          (∫ s in (0 : ℝ)..t,
            (-r_u * neumannEigenval k * modeCoeff (u s ω) k +
              ∫ x in square2D,
                (κ_u * (u s ω x) ^ 2 / v s ω x -
                  (μ_u - (1 / 2 : ℝ) * σ_u ^ 2 * stratonovichCorr γ₁ x) * u s ω x) *
                  neumannEigenfun k x)) +
          σ_u * Iu ω ∧
        modeCoeff (v t ω) k = modeCoeff v₀ k +
          (∫ s in (0 : ℝ)..t,
            (-r_v * neumannEigenval k * modeCoeff (v s ω) k +
              ∫ x in square2D,
                (κ_v * (u s ω x) ^ 2 -
                  (μ_v - (1 / 2 : ℝ) * σ_v ^ 2 * stratonovichCorr γ₂ x) * v s ω x) *
                  neumannEigenfun k x)) +
          σ_v * Iv ω))

/-- Open pathwise uniqueness conjecture for the 2D stochastic Gierer–Meinhardt system
(Hausenblas & Panda, arXiv:2103.05400v2, Abstract & Section 5): any two `C_b([0, T]; L²(𝒪))`
solutions driven by the same independent `Q_j`-Wiener processes `(W₁, W₂)` (`γ_j > 2`) from the
same smooth positive initial data `(u₀, v₀)` are indistinguishable in `L²(𝒪)` on `[0, T]`. -/
theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (T r_u r_v κ_u κ_v μ_u μ_v σ_u σ_v γ₁ γ₂ ρ : ℝ)
      (β₁ β₂ : (ℕ × ℕ) → ℝ → Ω → ℝ)
      (u₀ v₀ : ℝ × ℝ → ℝ)
      (u₁ v₁ u₂ v₂ : ℝ → Ω → ℝ × ℝ → ℝ),
      0 < T → 0 < r_u → 0 < r_v → 0 < κ_u → 0 < κ_v →
      0 < μ_u → 0 < μ_v → 0 < σ_u → 0 < σ_v →
      2 < γ₁ → 2 < γ₂ → 1 < ρ → ρ < 6 / 5 →
      (∀ k, IsStandardBrownian μ T (β₁ k)) →
      (∀ k, IsStandardBrownian μ T (β₂ k)) →
      iIndepFun (fun idx : Bool × (ℕ × ℕ) => fun ω =>
        if idx.1 then fun t => β₁ idx.2 t ω else fun t => β₂ idx.2 t ω) μ →
      ContinuousOn u₀ (closure square2D) →
      ContinuousOn v₀ (closure square2D) →
      (∀ x ∈ closure square2D, 0 ≤ u₀ x ∧ 0 < v₀ x) →
      IsStochGMSolution2D μ T r_u r_v κ_u κ_v μ_u μ_v σ_u σ_v γ₁ γ₂ ρ β₁ β₂ u₀ v₀ u₁ v₁ →
      IsStochGMSolution2D μ T r_u r_v κ_u κ_v μ_u μ_v σ_u σ_v γ₁ γ₂ ρ β₁ β₂ u₀ v₀ u₂ v₂ →
      ∀ t ∈ Icc 0 T, ∀ᵐ ω ∂μ,
        (∫ x in square2D, (u₁ t ω x - u₂ t ω x) ^ 2) = 0 ∧
        (∫ x in square2D, (v₁ t ω x - v₂ t ω x) ^ 2) = 0 := by
  sorry

end

end OMA.S_arxiv_2103_05400
