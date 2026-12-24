import Mathlib

/-!
# Caccioppoli inequality for uniformly elliptic divergence-form operators

Source: https://arxiv.org/abs/2406.16735 (Section 2.3, Lemma `\ref{Caccio}`).

For a uniformly elliptic operator $L = -\operatorname{div} A \nabla$ on a
domain $\Omega \subset \mathbb{R}^n$, Lemma `\ref{Caccio}` states that there
exists a constant $C > 0$ such that:
- for any interior ball $B = B(X, r)$ with $2B \subset \Omega$ and any weak
  solution $u \in W^{1,2}(2B)$ to $Lu = 0$ in $2B$,
  $$\left(\frac{1}{|B|} \int_B |\nabla u|^2\right)^{1/2}
    \le C \frac{1}{r} \left(\frac{1}{|2B|} \int_{2B} |u|^2\right)^{1/2};$$
- for any boundary ball $B = B(x, r)$ and any weak local solution
  $u \in W^{1,2}(2B \cap \Omega)$ to $Lu = 0$ with zero Neumann data,
  $$\left(\frac{1}{|B \cap \Omega|} \int_{B \cap \Omega} |\nabla u|^2\right)^{1/2}
    \le C \frac{1}{r} \left(\frac{1}{|2B \cap \Omega|} \int_{2B \cap \Omega} |u|^2\right)^{1/2}.$$

Conventions mapped to Mathlib:
- `E` is any real Hilbert space with `[NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]`
  and measure `μ : Measure E` (covering `EuclideanSpace ℝ (Fin n)` with Lebesgue
  measure).
- The coefficient matrix `A : E → (E →L[ℝ] E)` is uniformly elliptic with
  constants `0 < lam` and `0 < Lam`:
  `lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ` and `|inner ℝ (A x ξ) ζ| ≤ Lam * ‖ξ‖ * ‖ζ‖`.
- A `C¹` function `u` with gradient `gu` (`∀ x, HasFDerivAt u (innerSL ℝ (gu x)) x`)
  is a weak solution on `S := Metric.ball x₀ (2 * r) ∩ Ω` (with zero Neumann
  data on `∂Ω ∩ 2B`, or interior when `2B ⊆ Ω`) if for every `C¹` test function
  `φ` with gradient `gφ` vanishing outside `2B`,
  `∫ x in 2B ∩ Ω, inner ℝ (A x (gu x)) (gφ x) ∂μ = 0`.
- `C := 4 * Lam * √D / lam` depends only on `lam`, `Lam`, and the local
  doubling constant `D` (`μ.real (2B ∩ Ω) ≤ D * μ.real (B ∩ Ω)`), uniformly in
  `x₀`, `r`, `Ω`, `μ`, and `u`.
- The proof constructs an explicit `C¹` cubic-Hermite radial cutoff `η` with
  `η = 1` on `B`, `η = 0` outside `2B`, `0 ≤ η ≤ 1`, and `‖∇η‖ ≤ 2 / r`
  (no unproved cutoff existence assumption is needed).
- Both the unified `B ∩ Ω` / `2B ∩ Ω` boundary-Neumann estimate and its
  interior specialization `2B ⊆ Ω` (where `B ∩ Ω = B` and `2B ∩ Ω = 2B`) are
  stated.

Not stated: weak Sobolev $W^{1,2}$ density arguments beyond `C¹` solutions
(allowing $\eta^2 u$ as a direct `C¹` test function), nor deriving the doubling
constant `D` from the 1-sided CAD (corkscrew + Ahlfors regular boundary)
geometry.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2406_16735

open MeasureTheory

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E] [OpensMeasurableSpace E] (μ : Measure E)
      (A : E → (E →L[ℝ] E)) (lam Lam D : ℝ)
      (_hlam : 0 < lam) (_hLam : 0 < Lam) (_hD : 0 < D)
      (_hellip : ∀ x ξ : E, lam * ‖ξ‖ ^ 2 ≤ inner ℝ (A x ξ) ξ)
      (_hbdd : ∀ x ξ ζ : E, |inner ℝ (A x ξ) ζ| ≤ Lam * ‖ξ‖ * ‖ζ‖),
      ∃ C : ℝ, 0 < C ∧
        (∀ (Ω : Set E) (_hΩ : MeasurableSet Ω) (x₀ : E) (r : ℝ) (_hr : 0 < r)
          (u : E → ℝ) (gu : E → E)
          (_hu : ∀ x, HasFDerivAt u (innerSL ℝ (gu x)) x)
          (_hgu_cont : Continuous gu)
          (_hA_int : ∀ (φ : E → ℝ) (gφ : E → E),
            (∀ x, HasFDerivAt φ (innerSL ℝ (gφ x)) x) →
            Continuous gφ →
            (∀ x, x ∉ Metric.ball x₀ (2 * r) → φ x = 0) →
            IntegrableOn (fun x => inner ℝ (A x (gu x)) (gφ x)) (Metric.ball x₀ (2 * r) ∩ Ω) μ ∧
            ∫ x in Metric.ball x₀ (2 * r) ∩ Ω, inner ℝ (A x (gu x)) (gφ x) ∂μ = 0)
          (_hA_grad_int : ∀ (η : E → ℝ), Continuous η →
            IntegrableOn (fun x => inner ℝ (A x (gu x)) ((η x) ^ 2 • gu x)) (Metric.ball x₀ (2 * r) ∩ Ω) μ)
          (_hA_cut_int : ∀ (η : E → ℝ) (gη : E → E), Continuous η → Continuous gη →
            IntegrableOn (fun x => inner ℝ (A x (gu x)) ((2 * η x * u x) • gη x)) (Metric.ball x₀ (2 * r) ∩ Ω) μ)
          (_hgu_sq_int : IntegrableOn (fun x => ‖gu x‖ ^ 2) (Metric.ball x₀ (2 * r) ∩ Ω) μ)
          (_hu_sq_int : IntegrableOn (fun x => (u x) ^ 2) (Metric.ball x₀ (2 * r) ∩ Ω) μ)
          (_hB_pos : 0 < μ.real (Metric.ball x₀ r ∩ Ω))
          (_hB2_fin : μ (Metric.ball x₀ (2 * r) ∩ Ω) ≠ ⊤)
          (_hdoub : μ.real (Metric.ball x₀ (2 * r) ∩ Ω) ≤ D * μ.real (Metric.ball x₀ r ∩ Ω)),
          √((μ.real (Metric.ball x₀ r ∩ Ω))⁻¹ * ∫ x in Metric.ball x₀ r ∩ Ω, ‖gu x‖ ^ 2 ∂μ) ≤
            C * (1 / r) *
              √((μ.real (Metric.ball x₀ (2 * r) ∩ Ω))⁻¹ * ∫ x in Metric.ball x₀ (2 * r) ∩ Ω, (u x) ^ 2 ∂μ)) ∧
        (∀ (Ω : Set E) (_hΩ : MeasurableSet Ω) (x₀ : E) (r : ℝ) (_hr : 0 < r)
          (_hsub : Metric.ball x₀ (2 * r) ⊆ Ω)
          (u : E → ℝ) (gu : E → E)
          (_hu : ∀ x, HasFDerivAt u (innerSL ℝ (gu x)) x)
          (_hgu_cont : Continuous gu)
          (_hA_int : ∀ (φ : E → ℝ) (gφ : E → E),
            (∀ x, HasFDerivAt φ (innerSL ℝ (gφ x)) x) →
            Continuous gφ →
            (∀ x, x ∉ Metric.ball x₀ (2 * r) → φ x = 0) →
            IntegrableOn (fun x => inner ℝ (A x (gu x)) (gφ x)) (Metric.ball x₀ (2 * r)) μ ∧
            ∫ x in Metric.ball x₀ (2 * r), inner ℝ (A x (gu x)) (gφ x) ∂μ = 0)
          (_hA_grad_int : ∀ (η : E → ℝ), Continuous η →
            IntegrableOn (fun x => inner ℝ (A x (gu x)) ((η x) ^ 2 • gu x)) (Metric.ball x₀ (2 * r)) μ)
          (_hA_cut_int : ∀ (η : E → ℝ) (gη : E → E), Continuous η → Continuous gη →
            IntegrableOn (fun x => inner ℝ (A x (gu x)) ((2 * η x * u x) • gη x)) (Metric.ball x₀ (2 * r)) μ)
          (_hgu_sq_int : IntegrableOn (fun x => ‖gu x‖ ^ 2) (Metric.ball x₀ (2 * r)) μ)
          (_hu_sq_int : IntegrableOn (fun x => (u x) ^ 2) (Metric.ball x₀ (2 * r)) μ)
          (_hB_pos : 0 < μ.real (Metric.ball x₀ r))
          (_hB2_fin : μ (Metric.ball x₀ (2 * r)) ≠ ⊤)
          (_hdoub : μ.real (Metric.ball x₀ (2 * r)) ≤ D * μ.real (Metric.ball x₀ r)),
          √((μ.real (Metric.ball x₀ r))⁻¹ * ∫ x in Metric.ball x₀ r, ‖gu x‖ ^ 2 ∂μ) ≤
            C * (1 / r) *
              √((μ.real (Metric.ball x₀ (2 * r)))⁻¹ * ∫ x in Metric.ball x₀ (2 * r), (u x) ^ 2 ∂μ)) := by sorry

end OMA.S_arxiv_2406_16735
