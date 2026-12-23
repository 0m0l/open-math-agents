import OMAStatements.S_mo_364681
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open OMA.S_mo_364681

theorem OMA.solution : type_of% @OMA.S_mo_364681.main := by
  intro r₁ r₂ c₁ c₂ hr₁ hr₁₂ hc
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  have hdiff_pos : 0 < r₂ - r₁ := sub_pos.mpr hr₁₂
  have hdiff_ne : r₂ - r₁ ≠ 0 := ne_of_gt hdiff_pos
  have hr₁_ne : r₁ ≠ 0 := ne_of_gt hr₁
  have hr₂_ne : r₂ ≠ 0 := ne_of_gt hr₂
  refine ⟨?_, ?_⟩
  · dsimp only
    set A : ℝ := (c₂ * r₂ - c₁ * r₁) / (r₂ - r₁)
    set B : ℝ := ((c₁ - c₂) * r₁ * r₂) / (r₂ - r₁)
    have hB_pos : 0 < B := by
      have hc_pos : 0 < c₁ - c₂ := sub_pos.mpr hc
      positivity
    have hΦ_eq : ∀ r : ℝ, radialPotential r₁ r₂ c₁ c₂ r = A + B * r⁻¹ := by
      intro r
      simp only [radialPotential, A, B, div_eq_mul_inv, mul_inv_rev]
      ring
    have hΦ_r₁ : radialPotential r₁ r₂ c₁ c₂ r₁ = c₁ := by
      rw [hΦ_eq]
      dsimp only [A, B]
      field_simp [hdiff_ne, hr₁_ne]
      ring
    have hΦ_r₂ : radialPotential r₁ r₂ c₁ c₂ r₂ = c₂ := by
      rw [hΦ_eq]
      dsimp only [A, B]
      field_simp [hdiff_ne, hr₂_ne]
      ring
    have hΦ_deriv : ∀ r : ℝ, 0 < r → deriv (radialPotential r₁ r₂ c₁ c₂) r = -B / r ^ 2 := by
      intro r hr
      have hr_ne : r ≠ 0 := ne_of_gt hr
      have h1 : HasDerivAt (fun t : ℝ => A + B * t⁻¹) (0 + B * (-(r ^ 2)⁻¹)) r :=
        (hasDerivAt_const r A).add ((hasDerivAt_inv hr_ne).const_mul B)
      have h2 : HasDerivAt (radialPotential r₁ r₂ c₁ c₂) (-B / r ^ 2) r := by
        have hfun : radialPotential r₁ r₂ c₁ c₂ = fun t : ℝ => A + B * t⁻¹ := funext hΦ_eq
        rw [hfun]
        have hval : 0 + B * (-(r ^ 2)⁻¹) = -B / r ^ 2 := by
          field_simp [hr_ne]
          ring
        rw [← hval]
        exact h1
      exact h2.deriv
    refine ⟨hΦ_r₁, hΦ_r₂, ?_, ?_⟩
    · intro r hr
      rw [hΦ_deriv r hr]
      have : 0 < B / r ^ 2 := div_pos hB_pos (sq_pos_of_pos hr)
      linarith [neg_div (r ^ 2) B]
    · intro r hr
      have hr_ne : r ≠ 0 := ne_of_gt hr
      have hev : deriv (radialPotential r₁ r₂ c₁ c₂) =ᶠ[nhds r] (fun t : ℝ => -B * (t ^ 2)⁻¹) := by
        filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
        rw [hΦ_deriv t ht, div_eq_mul_inv]
      have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
        have hsq : (fun t : ℝ => t ^ 2) = (fun t : ℝ => t * t) := funext sq
        rw [hsq]
        have hmul := (hasDerivAt_id r).mul (hasDerivAt_id r)
        have hval : 1 * r + r * 1 = 2 * r := by ring
        rw [← hval]
        exact hmul
      have hinv2 : HasDerivAt (fun t : ℝ => (t ^ 2)⁻¹) (-(2 * r) / (r ^ 2) ^ 2) r :=
        hpow.inv (pow_ne_zero 2 hr_ne)
      have hmul : HasDerivAt (fun t : ℝ => -B * (t ^ 2)⁻¹) (-B * (-(2 * r) / (r ^ 2) ^ 2)) r :=
        hinv2.const_mul (-B)
      have hd2 : deriv (deriv (radialPotential r₁ r₂ c₁ c₂)) r = -B * (-(2 * r) / (r ^ 2) ^ 2) :=
        (hmul.congr_of_eventuallyEq hev).deriv
      rw [hd2, hΦ_deriv r hr]
      field_simp [hr_ne]
      ring
  · intro w hw hw' hode hw₁ hw₂
    let h : ℝ → ℝ := fun r => r ^ 2 * deriv w r
    have hh_deriv : ∀ r : ℝ, 0 < r → HasDerivAt h 0 r := by
      intro r hr
      have hr_ne : r ≠ 0 := ne_of_gt hr
      have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
        have hsq : (fun t : ℝ => t ^ 2) = (fun t : ℝ => t * t) := funext sq
        rw [hsq]
        have hmul := (hasDerivAt_id r).mul (hasDerivAt_id r)
        have hval : 1 * r + r * 1 = 2 * r := by ring
        rw [← hval]
        exact hmul
      have hdw : HasDerivAt (deriv w) (deriv (deriv w) r) r := (hw' r hr).hasDerivAt
      have hprod := hpow.mul hdw
      have hval : 2 * r * deriv w r + r ^ 2 * deriv (deriv w) r = 0 := by
        have h0 := hode r hr
        have h1 : r ^ 2 * (deriv (deriv w) r + (2 / r) * deriv w r) = 0 := by rw [h0, mul_zero]
        have h2 : r ^ 2 * (2 / r) = 2 * r := by field_simp [hr_ne]
        linear_combination h1 - deriv w r * h2
      rw [← hval]
      exact hprod
    have hh_const : ∀ r : ℝ, 0 < r → h r = h r₁ := fun r hr =>
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun t ht => (hh_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (hh_deriv t ht).deriv) hr hr₁
    set C : ℝ := h r₁
    let g : ℝ → ℝ := fun r => w r + C * r⁻¹
    have hg_deriv : ∀ r : ℝ, 0 < r → HasDerivAt g 0 r := by
      intro r hr
      have hr_ne : r ≠ 0 := ne_of_gt hr
      have hdw : HasDerivAt w (deriv w r) r := (hw r hr).hasDerivAt
      have hinv : HasDerivAt (fun t : ℝ => C * t⁻¹) (C * (-(r ^ 2)⁻¹)) r :=
        (hasDerivAt_inv hr_ne).const_mul C
      have hadd := hdw.add hinv
      have hval : deriv w r + C * (-(r ^ 2)⁻¹) = 0 := by
        have hC : r ^ 2 * deriv w r = C := hh_const r hr
        rw [← hC]
        field_simp [hr_ne]
        ring
      rw [← hval]
      exact hadd
    have hg_const : ∀ r : ℝ, 0 < r → g r = g r₁ := fun r hr =>
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun t ht => (hg_deriv t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => (hg_deriv t ht).deriv) hr hr₁
    have hC_zero : C = 0 := by
      have hg2 := hg_const r₂ hr₂
      simp only [g, hw₁, hw₂, zero_add] at hg2
      have hsub : C * (r₂⁻¹ - r₁⁻¹) = 0 := by linarith
      have hne : r₂⁻¹ - r₁⁻¹ ≠ 0 := by
        intro heq
        have : r₂⁻¹ = r₁⁻¹ := sub_eq_zero.mp heq
        have : r₂ = r₁ := inv_injective this
        linarith
      exact (mul_eq_zero.mp hsub).resolve_right hne
    intro r hr
    have hgr := hg_const r hr
    simp only [g, hC_zero, zero_mul, add_zero, hw₁] at hgr
    exact hgr
