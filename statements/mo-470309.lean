import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Duality of Homogeneous Triebel–Lizorkin Spaces (mo-470309)

For exponents `p, q ∈ (1, ∞)` with Hölder conjugates `p', q' ∈ (1, ∞)` (`1 / p + 1 / p' = 1`,
`1 / q + 1 / q' = 1`) and smoothness index `s ∈ ℝ`, the homogeneous Triebel–Lizorkin space
`\dot{F}^s_{p,q}` is governed by the weighted mixed-norm functional
`[F]_{\dot{F}^s_{p,q}} = (∫ (∑_{j ∈ ℤ} (2^{js} |F_j(x)|)^q)^{p/q} dμ(x))^{1/p}`.

We formalize:
1. The exact mixed-norm duality characterization of `tlNorm μ s p q F` against `tlNorm μ (-s) p' q' G`:
   sharp Hölder upper bound, existence of a sign-aligned unit-norm dual witness attaining equality
   for `0 < [F]_{\dot{F}^s_{p,q}} < ∞`, and exact supremum identity.
2. Uniqueness of the dual smoothness exponent `σ = -s` whenever a uniform duality bound holds on
   any measure space with a set of positive finite measure.
3. The overlapping-band Littlewood–Paley pairing bound accounting for adjacent frequency blocks
   `|j - k| ≤ 1`, with explicit constant `2^{-s} + 1 + 2^s`.
4. The two-sided energy equivalence `1 / 2 ≤ ∑_j ψ_j^2 ≤ 1` for any nonnegative dyadic partition
   of unity with adjacent-only overlap (`|j - k| > 1 → ψ_j ψ_k = 0`).
-/

namespace OMA.S_mo_470309

/-- Pointwise weighted `ℓ^q_s(ℤ)` norm of a dyadic block family `F : ℤ → α → ℝ`. -/
noncomputable def tlPointwiseNorm {α : Type*} (s q : ℝ) (F : ℤ → α → ℝ) (x : α) : ENNReal :=
  (∑' j : ℤ, ENNReal.ofReal ((2 : ℝ) ^ ((j : ℝ) * s) * |F j x|) ^ q) ^ (1 / q)

/-- Homogeneous Triebel–Lizorkin mixed norm `[F]_{\dot{F}^s_{p,q}(μ)}`. -/
noncomputable def tlNorm {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (s p q : ℝ) (F : ℤ → α → ℝ) : ENNReal :=
  (∫⁻ x, (tlPointwiseNorm s q F x) ^ p ∂μ) ^ (1 / p)

/-- Diagonal Littlewood–Paley pairing `∫⁻ x, ∑' j : ℤ, |F j x * G j x| ∂μ`. -/
noncomputable def lpDiagPairing {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (F G : ℤ → α → ℝ) : ENNReal :=
  ∫⁻ x, (∑' j : ℤ, ENNReal.ofReal |F j x * G j x|) ∂μ

/-- Overlapping-band Littlewood–Paley pairing for adjacent frequency blocks `|j - k| ≤ 1`. -/
noncomputable def lpOverlapPairing {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
    (F G : ℤ → α → ℝ) : ENNReal :=
  ∫⁻ x, (∑' j : ℤ,
    (ENNReal.ofReal |F j x * G (j - 1) x| +
     ENNReal.ofReal |F j x * G j x| +
     ENNReal.ofReal |F j x * G (j + 1) x|)) ∂μ

theorem main :
    -- (1) Exact mixed-norm duality characterization of `\dot{F}^s_{p,q}` via `\dot{F}^{-s}_{p',q'}`
    (∀ {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
      (s p p' q q' : ℝ),
      1 < p → 1 < p' → 1 / p + 1 / p' = 1 →
      1 < q → 1 < q' → 1 / q + 1 / q' = 1 →
      (∀ (F G : ℤ → α → ℝ), (∀ j, Measurable (F j)) → (∀ j, Measurable (G j)) →
        lpDiagPairing μ F G ≤ tlNorm μ s p q F * tlNorm μ (-s) p' q' G) ∧
      (∀ (F : ℤ → α → ℝ), (∀ j, Measurable (F j)) →
        0 < tlNorm μ s p q F → tlNorm μ s p q F ≠ ⊤ →
        ∃ G : ℤ → α → ℝ,
          (∀ j, Measurable (G j)) ∧
          (∀ j x, 0 ≤ F j x * G j x) ∧
          tlNorm μ (-s) p' q' G = 1 ∧
          lpDiagPairing μ F G = tlNorm μ s p q F) ∧
      (∀ (F : ℤ → α → ℝ), (∀ j, Measurable (F j)) → tlNorm μ s p q F ≠ ⊤ →
        tlNorm μ s p q F =
          ⨆ (G : ℤ → α → ℝ)
            (_ : (∀ j, Measurable (G j)) ∧ tlNorm μ (-s) p' q' G ≤ 1),
            lpDiagPairing μ F G)) ∧
    -- (2) Uniqueness of the dual smoothness exponent `σ = -s`
    (∀ {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
      (E : Set α), MeasurableSet E → 0 < μ E → μ E ≠ ⊤ →
      ∀ (s σ p p' q q' : ℝ),
      1 < p → 1 < p' → 1 / p + 1 / p' = 1 →
      1 < q → 1 < q' → 1 / q + 1 / q' = 1 →
      (∃ C : ENNReal, C ≠ ⊤ ∧
        ∀ (F G : ℤ → α → ℝ), (∀ j, Measurable (F j)) → (∀ j, Measurable (G j)) →
          lpDiagPairing μ F G ≤ C * tlNorm μ s p q F * tlNorm μ σ p' q' G) →
      σ = -s) ∧
    -- (3) Overlapping-band Littlewood–Paley pairing bound with explicit constant `2^{-s} + 1 + 2^s`
    (∀ {α : Type} [MeasurableSpace α] (μ : MeasureTheory.Measure α)
      (s p p' q q' : ℝ),
      1 < p → 1 < p' → 1 / p + 1 / p' = 1 →
      1 < q → 1 < q' → 1 / q + 1 / q' = 1 →
      ∀ (F G : ℤ → α → ℝ), (∀ j, Measurable (F j)) → (∀ j, Measurable (G j)) →
        lpOverlapPairing μ F G ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-s) + 1 + (2 : ℝ) ^ s) *
            tlNorm μ s p q F * tlNorm μ (-s) p' q' G) ∧
    -- (4) Dyadic partition of unity energy equivalence `1/2 ≤ ∑_j ψ_j^2 ≤ 1`
    (∀ (ψ : ℤ → ℝ),
      (∀ j, 0 ≤ ψ j) →
      (∀ j k : ℤ, 1 < |j - k| → ψ j * ψ k = 0) →
      HasSum ψ 1 →
      HasSum (fun j => ψ j ^ 2) (∑' j : ℤ, ψ j ^ 2) ∧
        (1 : ℝ) / 2 ≤ (∑' j : ℤ, ψ j ^ 2) ∧ (∑' j : ℤ, ψ j ^ 2) ≤ 1) := by
  sorry

end OMA.S_mo_470309
