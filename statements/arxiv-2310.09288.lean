import Mathlib

/-!
# Weighted `L²` interpolation inequality under far-field vacuum conditions

Source: https://arxiv.org/abs/2310.09288 (Appendix A, Proposition `\ref{Prop-intp}`).

Proposition `\ref{Prop-intp}` states that for `d ∈ {2, 3}`, any nonnegative
function `η ∈ L^∞(ℝ^d)` satisfying either
- `(condf1)`: `(1 / η) · 1_{η < δ₀} ∈ L¹(ℝ^d)` for some `δ₀ > 0`, or
- `(condf2)`: `(η₀ - η)_+ ∈ L^p(ℝ^d)` for some `η₀ > 0` and `p ∈ (d/2, ∞)`,

there exists a constant `C_* > 0` (depending only on `d, δ₀, ‖η⁻¹ 1_{η < δ₀}‖_{L¹}`
in case `(condf1)`, or `d, p, η₀, C_GN, ‖(η₀ - η)_+‖_{L^p}` in case `(condf2)`)
such that for every `z ∈ Ḋ^{1,2}(ℝ^d)`,
$$\|z\|_{L^2} \le C_* \left(\|\sqrt{\eta}\, z\|_{L^2} + \|\nabla z\|_{L^2}\right).$$

Conventions mapped to Mathlib:
- Stated for an arbitrary measure space `(α, μ)` (covering `ℝ²`, `ℝ³`, and domains)
  and `eLpNorm` in `ℝ≥0∞`, with `d : ℕ` satisfying `d = 2 ∨ d = 3`, and `G : ENNReal`
  representing `‖∇z‖_{L²}`.
- Part 1 (`condf2`): given `η₀ > 0`, `p > d / 2`, `C_GN > 0`, `M ≥ 0`, there exists
  `C_* > 0` depending only on `d, p, η₀, C_GN, M` such that for all `η, z : α → ℝ`
  with `0 ≤ η` a.e., `AEStronglyMeasurable η μ`, `AEStronglyMeasurable z μ`,
  `eLpNorm (fun x => max (η₀ - η x) 0) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal M`,
  `eLpNorm z 2 μ ≠ ⊤`, and the Gagliardo--Nirenberg bound
  `eLpNorm z (ENNReal.ofReal (2 * p / (p - 1))) μ ≤ ENNReal.ofReal C_GN * (eLpNorm z 2 μ) ^ (1 - d / (2 * p)) * G ^ (d / (2 * p))`,
  we have `eLpNorm z 2 μ ≤ ENNReal.ofReal C_* * (eLpNorm (fun x => √(η x) * z x) 2 μ + G)`.
- Part 2 (`condf1`): given `δ₀ > 0`, `C_H > 0`, `M₁ ≥ 0`, there exists `C_* > 0`
  depending only on `δ₀, C_H, M₁` such that for all `η, z : α → ℝ` with
  `0 ≤ η` a.e., `∀ᵐ x ∂μ, η x < δ₀ → 0 < η x`, `AEStronglyMeasurable η μ`,
  `AEStronglyMeasurable z μ`,
  `eLpNorm (fun x => if η x < δ₀ then (η x)⁻¹ else 0) 1 μ ≤ ENNReal.ofReal M₁`,
  and the `Le-H1` estimate
  `eLpNorm z 2 μ ≤ ENNReal.ofReal C_H * (eLpNorm (fun x => if η x < δ₀ then z x else 0) 1 μ + eLpNorm (fun x => if η x ≥ δ₀ then z x else 0) 2 μ + G)`,
  we get both intermediate bounds (`L²` on `{η ≥ δ₀}` and `L¹` on `{η < δ₀}`) and
  `eLpNorm z 2 μ ≤ ENNReal.ofReal C_* * (eLpNorm (fun x => √(η x) * z x) 2 μ + G)`.

Not stated: proving the cited Gagliardo--Nirenberg inequality (`Proposition \ref{GN}`,
Galdi Lemma II.3.3) or the homogeneous Sobolev embedding `Lemma \ref{Le-H1}`
(P.-L. Lions) inside Mathlib; both are supplied as explicit hypotheses matching
the paper's proof.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2310_09288

open MeasureTheory Real

theorem main :
    (∀ (d : ℕ) (_hd : d = 2 ∨ d = 3) (p η₀ C_GN M : ℝ)
      (_hp : (d : ℝ) / 2 < p) (_hη₀ : 0 < η₀) (_hCGN : 0 < C_GN) (_hM : 0 ≤ M),
      ∃ Cstar : ℝ, 0 < Cstar ∧
        ∀ (α : Type) [MeasurableSpace α] (μ : Measure α)
          (η z : α → ℝ) (G : ENNReal)
          (_hη_m : AEStronglyMeasurable η μ) (_hz_m : AEStronglyMeasurable z μ)
          (_hη_nn : ∀ᵐ x ∂μ, 0 ≤ η x)
          (_hcond2 : eLpNorm (fun x => max (η₀ - η x) 0) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal M)
          (_hz_fin : eLpNorm z 2 μ ≠ ⊤)
          (_hGN : eLpNorm z (ENNReal.ofReal (2 * p / (p - 1))) μ ≤
            ENNReal.ofReal C_GN * (eLpNorm z 2 μ) ^ (1 - (d : ℝ) / (2 * p)) * G ^ ((d : ℝ) / (2 * p))),
          eLpNorm z 2 μ ≤ ENNReal.ofReal Cstar * (eLpNorm (fun x => √(η x) * z x) 2 μ + G)) ∧
    (∀ (δ₀ C_H M₁ : ℝ) (_hδ₀ : 0 < δ₀) (_hCH : 0 < C_H) (_hM₁ : 0 ≤ M₁),
      ∃ Cstar : ℝ, 0 < Cstar ∧
        ∀ (α : Type) [MeasurableSpace α] (μ : Measure α)
          (η z : α → ℝ) (G : ENNReal)
          (_hη_m : AEStronglyMeasurable η μ) (_hz_m : AEStronglyMeasurable z μ)
          (_hη_nn : ∀ᵐ x ∂μ, 0 ≤ η x)
          (_hη_pos : ∀ᵐ x ∂μ, η x < δ₀ → 0 < η x)
          (_hcond1 : eLpNorm (fun x => if η x < δ₀ then (η x)⁻¹ else 0) 1 μ ≤ ENNReal.ofReal M₁)
          (_hLeH1 : eLpNorm z 2 μ ≤ ENNReal.ofReal C_H *
            (eLpNorm (fun x => if η x < δ₀ then z x else 0) 1 μ +
             eLpNorm (fun x => if η x ≥ δ₀ then z x else 0) 2 μ + G)),
          eLpNorm (fun x => if η x ≥ δ₀ then z x else 0) 2 μ ≤
            ENNReal.ofReal (1 / √δ₀) * eLpNorm (fun x => √(η x) * z x) 2 μ ∧
          eLpNorm (fun x => if η x < δ₀ then z x else 0) 1 μ ≤
            eLpNorm (fun x => √(η x) * z x) 2 μ * ENNReal.ofReal √M₁ ∧
          eLpNorm z 2 μ ≤ ENNReal.ofReal Cstar * (eLpNorm (fun x => √(η x) * z x) 2 μ + G)) := by sorry

end OMA.S_arxiv_2310_09288
