import Mathlib

/-!
# Covering lemma for Lebesgue measure of neighborhoods of connected compact sets

Source: https://arxiv.org/abs/2112.08335, Lemma `lem:covering_lemma` (in `cle_tightness_final.tex`,
Section 3, before Proposition `prop:boundary_distance_tail_bounds`)
Credit: @yhay81

Claim: There exists c₀ > 0 such that for all ε > 0, all δ ∈ (0, 1/2), and every connected compact
set K ⊆ ℂ, the Lebesgue measure of the (δ ε)-neighborhood of K is at least c₀ δ times the
Lebesgue measure of the ε-neighborhood of K.

Conventions:
- `ℂ` carries its standard two-dimensional Lebesgue measure `MeasureTheory.volume`.
- The ε-neighborhood of `K ⊆ ℂ` is `Metric.thickening ε K`. (The claim fails for both
  `Metric.thickening` and `Metric.cthickening`, since the counterexample uses only ball volume
  bounds.)
- `IsConnected K` matches connected (and nonempty); `IsCompact K` matches compact.

Not stated here: any lower bound on the diameter of K relative to ε (omitted in the printed lemma
statement), and the remainder of the paper (tightness of chemical distance approximations for
CLE_κ carpets).
-/

namespace OMA.S_arxiv_2112_08335

open MeasureTheory

/-- Printed Lemma `lem:covering_lemma`: there exists `c₀ > 0` such that for all `ε > 0`,
`δ ∈ (0, 1/2)`, and connected compact `K ⊆ ℂ`,
`c₀ * δ * volume (Metric.thickening ε K) ≤ volume (Metric.thickening (δ * ε) K)`. -/
theorem main :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ ε : ℝ, 0 < ε →
      ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
      ∀ K : Set ℂ, IsConnected K → IsCompact K →
        ENNReal.ofReal (c₀ * δ) * volume (Metric.thickening ε K) ≤
          volume (Metric.thickening (δ * ε) K) := by
  sorry

end OMA.S_arxiv_2112_08335
