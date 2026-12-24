import Mathlib

/-!
# Properties of the DMMSE and optimal trace-free matrix denoisers for rectangular OAMP

Source: https://arxiv.org/abs/2602.03283 (`Template.tex`, Section 2.1,
equations `\eqref{eq:dmmse_estimator_def}`, `\eqref{eq:div_free_f}`,
`\eqref{eq:tFstar}`, `\eqref{eq:tGstar}`, `\eqref{eq: Pstar}`, `\eqref{eq:Qstar}`).

The optimal rectangular OAMP algorithm pairs:
1. a divergence-free scalar denoiser (`\eqref{eq:dmmse_estimator_def}`)
   $$\bar\phi(x; c \mid \omega) =
     \frac{\phi(x; c \mid \omega) - \frac{\mathbb{E}[Z \phi(X; C \mid \omega)]}{\sqrt{1-\omega}} x}
          {1 - \frac{\sqrt{\omega}}{\sqrt{1-\omega}} \mathbb{E}[Z \phi(X; C \mid \omega)]}$$
   under the Gaussian channel $X = \sqrt{\omega} X_* + \sqrt{1-\omega} Z$ with
   $Z \sim \mathcal{N}(0, 1)$ independent of $(X_*, C)$ and $\omega \in (0, 1)$,
   required to satisfy the divergence-free condition `\eqref{eq:div_free_f}`;
2. trace-free matrix denoisers $F_t^*$, $G_t^*$ (`\eqref{eq:tFstar}`, `\eqref{eq:tGstar}`)
   constructed from $P_t^*$, $\widetilde{P}_t^*$, $Q_t^*$, $\widetilde{Q}_t^*$
   with common denominator
   $D_t(\lambda) = (\rho_1 \varphi_1(\lambda) + 1)(\rho_2 \varphi_2(\lambda) + \delta)\lambda - \rho_1 \rho_2 \varphi_3(\lambda)^2$.

Conventions mapped to Mathlib:
- Standard Gaussian density is `ProbabilityTheory.gaussianPDFReal 0 1` and
  standard Gaussian law is `ProbabilityTheory.gaussianReal 0 1`.
- Signal and side information `(x_*, c)` follow an arbitrary probability
  measure `ν : Measure (ℝ × α)` with `Integrable Prod.fst ν`, independent of `Z`.
- `main` proves:
  1. 1D Gaussian Stein's lemma, zero mean, and unit second moment;
  2. the exact derivative formula for `dmmseEstimator`, the Stein identity
     `E[∂_x φ(X; C)] = E[Z φ(X; C)] / √(1 - ω)`, the divergence-free identity
     `E[∂_x \bar\phi(X; C)] = 0`, and noise orthogonality `E[Z \bar\phi(X; C)] = 0`;
  3. the trace-free identities `∫ F_t^* dμ = 0` and `∫ G_t^* dμ̃ = 0` for
     arbitrary probability measures `μ, μ̃` on `ℝ`, and the exact $2 \times 2$
     matrix-inverse relation satisfied by `(P_t^*, Q̃_t^*, P̃_t^*, Q_t^*)`.

Not stated: the asymptotic spectral convergence Lemma `\ref{lem:spectral_measures}`,
State Evolution Theorem `\ref{Thm:StateEvolution}`, or Propositions
`\ref{Pro:OAMP_FP}` and `\ref{thm:OAMP_Wigner_FP}`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2602_03283

open MeasureTheory ProbabilityTheory

/-- Standard normal probability density function. -/
noncomputable def stdGaussPDF (z : ℝ) : ℝ :=
  gaussianPDFReal 0 1 z

/-- DMMSE scalar denoiser `\eqref{eq:dmmse_estimator_def}`. -/
noncomputable def dmmseEstimator (ω eZphi φx x : ℝ) : ℝ :=
  (φx - (eZphi / √(1 - ω)) * x) / (1 - (√ω / √(1 - ω)) * eZphi)

/-- Spatial derivative of `dmmseEstimator` with respect to `x`. -/
noncomputable def dmmseDeriv (ω eZphi dφx : ℝ) : ℝ :=
  (dφx - eZphi / √(1 - ω)) / (1 - (√ω / √(1 - ω)) * eZphi)

/-- Common denominator $D_t(\lambda)$ with explicit argument `lam`. -/
def matD (δ ρ₁ ρ₂ : ℝ) (φ₁ φ₂ φ₃ : ℝ → ℝ) (lam : ℝ) : ℝ :=
  (ρ₁ * φ₁ lam + 1) * (ρ₂ * φ₂ lam + δ) * lam - ρ₁ * ρ₂ * (φ₃ lam) ^ 2

noncomputable def matP (δ ρ₁ ρ₂ : ℝ) (φ₁ φ₂ φ₃ : ℝ → ℝ) (lam : ℝ) : ℝ :=
  lam * (ρ₂ * φ₂ lam + δ) / matD δ ρ₁ ρ₂ φ₁ φ₂ φ₃ lam

noncomputable def matPtilde (δ ρ₁ ρ₂ : ℝ) (φ₁ φ₂ φ₃ : ℝ → ℝ) (lam : ℝ) : ℝ :=
  √δ * ρ₂ * φ₃ lam / matD δ ρ₁ ρ₂ φ₁ φ₂ φ₃ lam

noncomputable def matQ (δ ρ₁ ρ₂ : ℝ) (φ₁ φ₂ φ₃ : ℝ → ℝ) (lam : ℝ) : ℝ :=
  δ * lam * (ρ₁ * φ₁ lam + 1) / matD δ ρ₁ ρ₂ φ₁ φ₂ φ₃ lam

noncomputable def matQtilde (δ ρ₁ ρ₂ : ℝ) (φ₁ φ₂ φ₃ : ℝ → ℝ) (lam : ℝ) : ℝ :=
  √δ * ρ₁ * φ₃ lam / matD δ ρ₁ ρ₂ φ₁ φ₂ φ₃ lam

noncomputable def matFstar (ρ₁ meanP : ℝ) (P : ℝ → ℝ) (lam : ℝ) : ℝ :=
  (1 + ρ₁⁻¹) * (1 - meanP⁻¹ * P lam)

noncomputable def matGstar (ρ₂ meanQ : ℝ) (Q : ℝ → ℝ) (lam : ℝ) : ℝ :=
  (1 + ρ₂⁻¹) * (1 - meanQ⁻¹ * Q lam)

theorem main :
    (∀ h h' : ℝ → ℝ,
      (∀ z : ℝ, HasDerivAt h (h' z) z) →
      Integrable (fun z => h z * stdGaussPDF z) →
      Integrable (fun z => h' z * stdGaussPDF z) →
      Integrable (fun z => z * h z * stdGaussPDF z) →
      ∫ z : ℝ, z * h z * stdGaussPDF z = ∫ z : ℝ, h' z * stdGaussPDF z) ∧
    (∫ z : ℝ, z * stdGaussPDF z = 0) ∧
    (∫ z : ℝ, z ^ 2 * stdGaussPDF z = 1) ∧
    (∀ (α : Type) [MeasurableSpace α] (ν : Measure (ℝ × α)) [IsProbabilityMeasure ν]
      (ω : ℝ) (_hω0 : 0 < ω) (_hω1 : ω < 1)
      (φ φ' : ℝ → α → ℝ)
      (_hXstar : Integrable Prod.fst ν)
      (_hderiv : ∀ x c, HasDerivAt (fun t => φ t c) (φ' x c) x)
      (_hφ_int : ∀ x c, Integrable (fun z => φ (√ω * x + √(1 - ω) * z) c * stdGaussPDF z))
      (_hφ'_slice : ∀ x c, Integrable (fun z => φ' (√ω * x + √(1 - ω) * z) c * stdGaussPDF z))
      (_hzφ_slice : ∀ x c, Integrable (fun z => z * φ (√ω * x + √(1 - ω) * z) c * stdGaussPDF z))
      (_hφ'_prod : Integrable (fun p : (ℝ × α) × ℝ => φ' (√ω * p.1.1 + √(1 - ω) * p.2) p.1.2)
        (ν.prod (gaussianReal 0 1)))
      (_hzφ_prod : Integrable (fun p : (ℝ × α) × ℝ => p.2 * φ (√ω * p.1.1 + √(1 - ω) * p.2) p.1.2)
        (ν.prod (gaussianReal 0 1))),
      let γ := gaussianReal 0 1
      let eZphi := ∫ p : (ℝ × α) × ℝ, p.2 * φ (√ω * p.1.1 + √(1 - ω) * p.2) p.1.2 ∂(ν.prod γ)
      (1 - (√ω / √(1 - ω)) * eZphi ≠ 0) →
      (∀ x c, HasDerivAt
        (fun t => dmmseEstimator ω eZphi (φ t c) t)
        (dmmseDeriv ω eZphi (φ' x c)) x) ∧
      (∫ p : (ℝ × α) × ℝ, φ' (√ω * p.1.1 + √(1 - ω) * p.2) p.1.2 ∂(ν.prod γ) =
        eZphi / √(1 - ω)) ∧
      (∫ p : (ℝ × α) × ℝ, dmmseDeriv ω eZphi (φ' (√ω * p.1.1 + √(1 - ω) * p.2) p.1.2) ∂(ν.prod γ) = 0) ∧
      (∫ p : (ℝ × α) × ℝ,
        p.2 * dmmseEstimator ω eZphi (φ (√ω * p.1.1 + √(1 - ω) * p.2) p.1.2)
          (√ω * p.1.1 + √(1 - ω) * p.2) ∂(ν.prod γ) = 0)) ∧
    (∀ (μ μt : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure μt]
      (δ ρ₁ ρ₂ : ℝ) (_hδ : 0 < δ) (φ₁ φ₂ φ₃ : ℝ → ℝ)
      (_hPi : Integrable (matP δ ρ₁ ρ₂ φ₁ φ₂ φ₃) μ)
      (_hPn : ∫ lam, matP δ ρ₁ ρ₂ φ₁ φ₂ φ₃ lam ∂μ ≠ 0)
      (_hQi : Integrable (matQ δ ρ₁ ρ₂ φ₁ φ₂ φ₃) μt)
      (_hQn : ∫ lam, matQ δ ρ₁ ρ₂ φ₁ φ₂ φ₃ lam ∂μt ≠ 0),
      (∫ lam, matFstar ρ₁ (∫ t, matP δ ρ₁ ρ₂ φ₁ φ₂ φ₃ t ∂μ) (matP δ ρ₁ ρ₂ φ₁ φ₂ φ₃) lam ∂μ = 0) ∧
      (∫ lam, matGstar ρ₂ (∫ t, matQ δ ρ₁ ρ₂ φ₁ φ₂ φ₃ t ∂μt) (matQ δ ρ₁ ρ₂ φ₁ φ₂ φ₃) lam ∂μt = 0) ∧
      (∀ lam : ℝ, lam ≠ 0 → matD δ ρ₁ ρ₂ φ₁ φ₂ φ₃ lam ≠ 0 →
        !![ρ₁ * φ₁ lam + 1, -ρ₁ * φ₃ lam;
           -ρ₂ * φ₃ lam, (ρ₂ * φ₂ lam + δ) * lam] *
        !![matP δ ρ₁ ρ₂ φ₁ φ₂ φ₃ lam, matQtilde δ ρ₁ ρ₂ φ₁ φ₂ φ₃ lam / √δ;
           matPtilde δ ρ₁ ρ₂ φ₁ φ₂ φ₃ lam / √δ, matQ δ ρ₁ ρ₂ φ₁ φ₂ φ₃ lam / (δ * lam)] =
        (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by sorry

end OMA.S_arxiv_2602_03283
