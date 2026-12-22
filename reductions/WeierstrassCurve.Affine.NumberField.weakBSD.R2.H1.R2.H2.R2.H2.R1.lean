import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2

/-! Separate the large-argument theta bound from reciprocity with polar terms. -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H2
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R1

open MeasureTheory Set Filter Asymptotics
open scoped Topology

-- Quantitative decay of the original, unreflected theta series at infinity.
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ B r α : ℝ, 0 ≤ B ∧ 0 < r ∧ 0 < α ∧
      ∀ y : ℝ, 1 ≤ y → ‖θ y‖ ≤ (B / y ^ 2) * Real.exp (-r * y ^ α)

-- Reciprocity for the completed profile, allowing the finite power terms of simple poles.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    2 ≤ Module.finrank ℚ K →
    let W := fun t : ℝ ↦ ∫ u : Fin (Module.finrank ℚ K - 1) → ℝ,
      Real.exp (-(t * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i)))
    let θ := fun x : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (W (n * x) : ℂ)
    ∃ (k : ℕ) (b a : Fin k → ℂ) (u : ℝ) (w : ℂ),
      (∀ j, -(3 / 2 : ℝ) ≤ (a j).re) ∧ 0 < u ∧ (w = 1 ∨ w = -1) ∧
      ∀ x : ℝ, 0 < x → x ≤ 1 →
        θ x - ∑ j, b j * (x : ℂ) ^ a j = (w * (u : ℂ)) * θ (u / x) / (x : ℂ) ^ 2

lemma reflected_tail {θ R : ℝ → ℂ} {B r α u : ℝ} {v : ℂ} (hu : 0 < u)
    (hθ : ∀ y : ℝ, 1 ≤ y → ‖θ y‖ ≤ (B / y ^ 2) * Real.exp (-r * y ^ α))
    (hR : ∀ x : ℝ, 0 < x → x ≤ 1 → R x = v * θ (u / x) / (x : ℂ) ^ 2) :
    R =O[𝓝[>] 0] (fun x : ℝ ↦ Real.exp (-(r * u ^ α) * x ^ (-α))) := by
  refine IsBigO.of_bound (‖v‖ * B / u ^ 2) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hu)] with x hx
  have hx0 : 0 < x := hx.1
  have hx1 : x ≤ 1 := hx.2.le.trans (min_le_left _ _)
  have hxu : x ≤ u := hx.2.le.trans (min_le_right _ _)
  have hy : 1 ≤ u / x := (le_div_iff₀ hx0).2 (by simpa using hxu)
  have he : -r * (u / x) ^ α = -(r * u ^ α) * x ^ (-α) := by
    rw [Real.div_rpow hu.le hx0.le, Real.rpow_neg hx0.le, div_eq_mul_inv]
    ring
  rw [hR x hx0 hx1, norm_div, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hx0.le, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc
    _ ≤ ‖v‖ * ((B / (u / x) ^ 2) * Real.exp (-r * (u / x) ^ α)) / x ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hθ _ hy) (norm_nonneg _)) (sq_nonneg x)
    _ = _ := by
      rw [he]
      field_simp [hu.ne', hx0.ne'] <;> ring

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2.H2 := by
  intro htail hreflect K _ _ _ E _ hd
  obtain ⟨B, r, α, _, hr, hα, hθ⟩ := htail K E hd
  obtain ⟨k, b, a, u, w, ha, hu, _, hR⟩ := hreflect K E hd
  exact ⟨k, b, a, r * u ^ α, α, ha, mul_pos hr (Real.rpow_pos_of_pos hu _), hα,
    reflected_tail hu hθ hR⟩

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H2_R1
