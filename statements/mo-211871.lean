import Mathlib

/-!
# MathOverflow 211871: Ergodic Markov operator

Source: https://mathoverflow.net/questions/211871
Credit: @YevhenDiachenko0

Setting of the post: `(E, Σ, μ)` a measure space, `P : L¹(μ) → L¹(μ)` a Markov operator (linear,
`f ≥ 0 → P f ≥ 0` and `f ≥ 0 → ‖P f‖ = ‖f‖`), ergodic in the sense that every `h ∈ L^∞(μ)` with
`P* h = h` is constant, and `g` an invariant density (`P g = g`).  Question 2 of the post (its one
precise yes/no question; Question 1 asks open-endedly for a way to write an ergodic theorem):
does ergodicity imply `‖Pⁿ f - g‖ → 0` in `L¹(μ)` for every density `f` (`f ≥ 0`, `‖f‖ = 1`)?

Conventions: `L¹ = Lp ℝ 1 μ`, `L^∞ = Lp ℝ ⊤ μ`; `P* h = h` is written through the duality pairing
of the post, `∫ (P f) h dμ = ∫ f h dμ` for all `f ∈ L¹`; constant means a.e. equal to a constant.
We also assume `μ` is σ-finite (so that `L^∞` is the dual of `L¹` and `P*` exists) and that the
invariant `g` is a density (`g ≥ 0`, `‖g‖ = 1`); these extra hypotheses only make the claim weaker.
-/

namespace OMA.S_mo_211871

open MeasureTheory Filter Topology

theorem main : ∀ (E : Type) [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ]
    (P : Lp ℝ 1 μ →ₗ[ℝ] Lp ℝ 1 μ),
    (∀ f : Lp ℝ 1 μ, 0 ≤ f → 0 ≤ P f) →
    (∀ f : Lp ℝ 1 μ, 0 ≤ f → ‖P f‖ = ‖f‖) →
    (∀ h : Lp ℝ ⊤ μ, (∀ f : Lp ℝ 1 μ, ∫ x, P f x * h x ∂μ = ∫ x, f x * h x ∂μ) →
        ∃ c : ℝ, h =ᵐ[μ] fun _ => c) →
    ∀ g : Lp ℝ 1 μ, 0 ≤ g → ‖g‖ = 1 → P g = g →
    ∀ f : Lp ℝ 1 μ, 0 ≤ f → ‖f‖ = 1 →
      Tendsto (fun n : ℕ => ‖(P ^ n) f - g‖) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_211871
