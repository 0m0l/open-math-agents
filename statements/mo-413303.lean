import Mathlib

/-!
# The minor arcs estimate for quartic forms

Source: https://mathoverflow.net/questions/413303

The singular weight in (*) diverges on every symmetric interval around zero.
For 2 ≤ B and 0 < Δ < 1 this persists on the actual admissible minor-arc
offsets at the reduced centre 1 / (⌊B^Δ⌋ + 1). In particular, a full
neighborhood of zero lies in both its Dirichlet window and the translated
minor arcs.

The last conclusion deduces the stated saving from the preceding Weyl
estimate, equation (8.18) of Browning's Quantitative Arithmetic of Projective
Varieties. It uses the continuous extension at zero of the two factors
involving the distance to the rational centre. Major arcs are taken
periodically, by allowing every rational centre of the appropriate reduced
denominator.

Using (8.18) directly was suggested in the comments at
https://mathoverflow.net/questions/398214. Here the three terms of (8.18) are
bounded by three times the inverse of the combined denominator and distance.
Dyadic shells in that quantity have measure bounded by a quadratic function
of the scale. The resulting geometric series has ratio 2^(2 - n/24), which
explains the condition n > 48. Taking 0 < ε < Δ(n/24 - 2) gives the required
saving over B^(n - 4).
-/

namespace OMA.S_mo_413303

open Set MeasureTheory
open scoped ENNReal

/-- Denominator and scaled distance combined for the last term of (8.18). -/
noncomputable def height (B : ℝ) (r : ℚ) (x : ℝ) : ℝ :=
  max (r.den : ℝ) (B ^ 4 * |(r.den : ℝ) * x - (r.num : ℝ)|)

/-- The parenthesis in (8.18), with removable singularities simplified. -/
noncomputable def weyl (B : ℝ) (r : ℚ) (x : ℝ) : ℝ :=
  (B ^ 3)⁻¹ + max ((r.den : ℝ) * |x - (r : ℝ)|) ((r.den : ℝ) / B ^ 4) +
    (height B r x)⁻¹

/-- The complement of the periodic major arcs in one period. -/
noncomputable def minor (B T : ℝ) : Set ℝ :=
  Icc 0 1 \ {x | ∃ r : ℚ, (r.den : ℝ) ≤ T ∧ |x - (r : ℝ)| ≤ T / B ^ 4}

/-- The offsets at a rational centre that are in its Dirichlet window and
translate into the actual minor arcs. -/
noncomputable def minorOffsets (B T : ℝ) (r : ℚ) : Set ℝ :=
  {z | |z| ≤ 1 / ((r.den : ℝ) * B ^ 2) ∧ (r : ℝ) + z ∈ minor B T}

theorem main :
    ∀ (n : ℕ) (_ : 48 < n),
      let p : ℝ := (n : ℝ) / 24
      (∀ B η : ℝ, 0 < B → 0 < η →
        ¬ IntegrableOn (fun z : ℝ => (min 1 (|z| * B ^ 4)) ^ (-p)) (Ioo (-η) η)) ∧
      (∀ B Δ : ℝ, 2 ≤ B → 0 < Δ → Δ < 1 →
        ∃ r : ℚ, r.num = 1 ∧ r.den = ⌊B ^ Δ⌋₊ + 1 ∧
          B ^ Δ < (r.den : ℝ) ∧ (r.den : ℝ) ≤ B ^ 2 ∧
          (∃ η : ℝ, 0 < η ∧ Ioo (-η) η ⊆ minorOffsets B (B ^ Δ) r) ∧
          (∫⁻ z in minorOffsets B (B ^ Δ) r,
            ENNReal.ofReal ((min 1 (|z| * B ^ 4)) ^ (-p))) = ⊤) ∧
      (∀ (B Δ ε K : ℝ) (S : ℝ → ℂ), 2 ≤ B → 0 < Δ → 0 ≤ K →
        (∀ (r : ℚ) (x : ℝ), (r.den : ℝ) ≤ B ^ 2 →
          |x - (r : ℝ)| ≤ 1 / ((r.den : ℝ) * B ^ 2) →
          ‖S x‖ ≤ K * B ^ ((n : ℝ) + ε) * (weyl B r x) ^ p) →
        (∫⁻ x in minor B (B ^ Δ), ENNReal.ofReal ‖S x‖) ≤
          ENNReal.ofReal ((16 * (3 : ℝ) ^ p / (1 - (2 : ℝ) ^ (2 - p))) * K *
            B ^ ((n : ℝ) - 4 - Δ * (p - 2) + ε))) := by
  sorry

end OMA.S_mo_413303
