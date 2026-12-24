import Mathlib

/-!
# Invertibility of the Interior Transmission Operator `A_λ` for Complex Refractive Index (arXiv:1807.11828)

Source: https://arxiv.org/abs/1807.11828
Paper: New Interior Transmission Problem Applied to a Single Floquet-Bloch Mode Imaging of Local
Perturbations in Periodic Media
Claim formalized: Theorem `\ref{neba}`: if `q ∈ L^∞(D)` satisfies `q_min + 1 > 0` and
`q_⋆ > sup_R (Im q)^2 ≥ 0` on a measurable neighborhood `R ⊆ D`, then for all sufficiently large
`λ > 0`, the operator `A_λ : X → X` is a continuous linear isomorphism.

Conventions mapped to Mathlib:
- `(D, μ)` is a measure space with measurable subset `R ⊆ D` (representing `D_int` and `R`).
- `q : D → ℂ` is measurable and essentially/pointwise bounded (`∀ x, ‖q x‖ ≤ M_q`), satisfying
  `-1 < q_min ≤ Re(q x)` on `D`, `q_star ≤ Re(q x)` on `R`, and `(Im(q x))^2 ≤ s_im < q_star`
  on `R` with `0 ≤ s_im`.
- `X` is a complex Banach space continuously/linearly embedded via an injective linear map
  `toL2 : X →ₗ[ℂ] Lp ℂ 2 μ × Lp ℂ 2 μ` (representing `(v, f) ∈ X ⊆ H²₀(D) × L²(D)`).
- `A B : ℝ → X →L[ℂ] X` satisfy the Fredholm splitting used in the proof: `B λ` is bijective for
  all sufficiently large `λ` (Lemma `\ref{lem:isoA}`) and `A λ - B λ` is compact
  (Lemma `\ref{lem:compAmA}`).
- For any `(v, f) ∈ ker (A λ)`, the paper's Lemma `\ref{lem:pro1}` (`‖p S_{i√λ} f‖ ≤ C e^{-θ√λ} ‖f‖`),
  Lemma `\ref{lem:Kirsch}` (`∫_{D \ R} |f|² ≤ c e^{-2d√λ} ∫_R |Re q| |f|²`), variational identity
  `\eqref{eq:dk1}`, and the real part of `\eqref{eq:dk22}` (after dropping `∫ |∇v|² ≥ 0`) hold.
- Conclusion: `∃ λ₀ > 0, ∀ λ ≥ λ₀, ∃ e : X ≃L[ℂ] X, ∀ x : X, e x = A λ x`.
- Note on the proof: we track the exponential decay rate `ε(λ)² = C_ε (λ + 1) e^{-min(θ, d)√λ}`
  explicitly (fixing the paper's handwave where `λ² ε(λ)² → 0` is needed in deducing
  `∫_R |f|² → 0` from `\eqref{NPT:1}`, and correcting the minor `\eqref{wrong}` exponent/factor
  typos and `v̄` typo in `\eqref{eq:dk1}`), and invoke the Fredholm alternative for compact
  operators to upgrade injectivity of `A λ` to a continuous linear isomorphism.

Not stated: We do not construct the Sobolev space `H²₀(D)`, the Green operator `S_{i√λ}`, or the
underlying PDE proofs of Lemmas `\ref{lem:pro1}`, `\ref{lem:compAmA}`, `\ref{lem:Kirsch}`,
`\ref{lem:isoA}`, and the integration-by-parts identities `\eqref{eq:dk1}`–`\eqref{eq:dk22}`. We
also do not formalize the `q^* < 0` case Theorem `\ref{lem:isoAlbda}` (whose equation
`\eqref{contrac1}` omits an imaginary-part cross term when `q` is complex), nor the main imaging
theorem `\ref{DiffImagFunc}`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_1807_11828

open MeasureTheory

theorem main :
    ∀ {D : Type*} [MeasurableSpace D] (μ : Measure D)
      (R : Set D) (q : D → ℂ) (M_q q_min q_star s_im : ℝ)
      {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
      (toL2 : X →ₗ[ℂ] Lp ℂ 2 μ × Lp ℂ 2 μ)
      (A B : ℝ → X →L[ℂ] X) (pS : ℝ → Lp ℂ 2 μ → Lp ℂ 2 μ),
      MeasurableSet R →
      Measurable q →
      (∀ t : D, ‖q t‖ ≤ M_q) →
      -1 < q_min →
      (∀ t : D, q_min ≤ (q t).re) →
      0 ≤ s_im →
      s_im < q_star →
      (∀ t ∈ R, q_star ≤ (q t).re) →
      (∀ t ∈ R, (q t).im ^ 2 ≤ s_im) →
      Function.Injective toL2 →
      (∃ lam1 > 0, ∀ lam ≥ lam1, Function.Bijective (B lam)) →
      (∀ lam > 0, IsCompactOperator (A lam - B lam)) →
      (∃ C > 0, ∃ θ > 0, ∀ lam > 0, ∀ f : Lp ℂ 2 μ,
        ‖pS lam f‖ ≤ C * Real.exp (-θ * Real.sqrt lam) * ‖f‖) →
      (∃ c > 0, ∃ d > 0, ∀ lam > 0, ∀ x : X, A lam x = 0 →
        ∫ t in Rᶜ, ‖(toL2 x).2 t‖ ^ 2 ∂μ ≤
          c * Real.exp (-2 * d * Real.sqrt lam) *
            ∫ t in R, |(q t).re| * ‖(toL2 x).2 t‖ ^ 2 ∂μ) →
      (∀ lam > 0, ∀ x : X, A lam x = 0 →
        ∫ t, q t * ((‖(toL2 x).2 t‖ ^ 2 : ℝ) : ℂ) ∂μ =
          -(∫ t, pS lam (toL2 x).2 t * starRingEnd ℂ ((toL2 x).2 t) ∂μ) -
            (lam : ℂ) * ∫ t, q t * (toL2 x).1 t * starRingEnd ℂ ((toL2 x).2 t) ∂μ) →
      (∀ lam > 0, ∀ x : X, A lam x = 0 →
        lam * ∫ t, (1 + (q t).re) * ‖(toL2 x).1 t‖ ^ 2 ∂μ ≤
          (-(∫ t, q t * (toL2 x).2 t * starRingEnd ℂ ((toL2 x).1 t) ∂μ) -
            ∫ t, pS lam (toL2 x).2 t * starRingEnd ℂ ((toL2 x).1 t) ∂μ).re) →
      ∃ lam0 > 0, ∀ lam ≥ lam0, ∃ e : X ≃L[ℂ] X, ∀ x : X, e x = A lam x := by
  sorry

end OMA.S_arxiv_1807_11828
