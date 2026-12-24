import OMAStatements.S_arxiv_2401_02108
import Mathlib

namespace OMA_Helpers
open OMA.S_arxiv_2401_02108

lemma vel_scale (β : ℝ) (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    vel (scaleCurve β γ) t = (β * (vel γ t).1, β * (vel γ t).2) := by
  simp only [vel, scaleCurve, deriv_const_mul_field]

lemma acc_scale (β : ℝ) (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    acc (scaleCurve β γ) t = (β * (acc γ t).1, β * (acc γ t).2) := by
  simp only [acc, vel_scale, deriv_const_mul_field]

lemma normSq_scale (β : ℝ) (u : ℝ × ℝ) :
    normSq2 (β * u.1, β * u.2) = β ^ 2 * normSq2 u := by
  simp only [normSq2]; ring

lemma sqrt_scale {β : ℝ} (hβ : 0 < β) (u : ℝ × ℝ) :
    Real.sqrt (normSq2 (β * u.1, β * u.2)) = β * Real.sqrt (normSq2 u) := by
  rw [normSq_scale, Real.sqrt_mul (sq_nonneg β), Real.sqrt_sq hβ.le]

lemma speed_scale {β : ℝ} (hβ : 0 < β) (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    speed (scaleCurve β γ) t = β * speed γ t := by
  simp only [speed, vel_scale, sqrt_scale hβ]

lemma normal_scale {β : ℝ} (hβ : 0 < β) (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    outNormal (scaleCurve β γ) t = outNormal γ t := by
  simp only [outNormal, speed_scale hβ, vel_scale, ← mul_neg, mul_div_mul_left _ _ hβ.ne']

lemma curv_scale {β : ℝ} (hβ : 0 < β) (γ : ℝ → ℝ × ℝ) (t : ℝ) :
    curv (scaleCurve β γ) t = β⁻¹ * curv γ t := by
  simp only [curv, speed_scale hβ, vel_scale, acc_scale, cross2, div_eq_mul_inv, mul_pow, mul_inv]
  field_simp

lemma area_scale (β : ℝ) (γ : ℝ → ℝ × ℝ) (a b : ℝ) :
    area (scaleCurve β γ) a b = β ^ 2 * area γ a b := by
  have h : ∀ t, cross2 (scaleCurve β γ t) (vel (scaleCurve β γ) t)
      = β ^ 2 * cross2 (γ t) (vel γ t) := by
    intro t; rw [vel_scale]; simp only [scaleCurve, cross2]; ring
  simp only [area, h, intervalIntegral.integral_const_mul]; ring

lemma g1_scale {β : ℝ} (hβ : 0 < β) (γ : ℝ → ℝ × ℝ) (t s : ℝ) (n : ℝ × ℝ) :
    greenD1 (scaleCurve β γ t) (scaleCurve β γ s) n = β⁻¹ * greenD1 (γ t) (γ s) n := by
  simp only [greenD1, scaleCurve, ← mul_sub]
  rw [normSq_scale β ((γ t).1 - (γ s).1, (γ t).2 - (γ s).2)]
  simp only [dot2, div_eq_mul_inv, mul_inv]
  field_simp

lemma g2_scale {β : ℝ} (hβ : 0 < β) (γ : ℝ → ℝ × ℝ) (t s : ℝ) (n m : ℝ × ℝ) :
    greenD2 (scaleCurve β γ t) (scaleCurve β γ s) n m = (β ^ 2)⁻¹ * greenD2 (γ t) (γ s) n m := by
  simp only [greenD2, scaleCurve, ← mul_sub]
  rw [normSq_scale β ((γ t).1 - (γ s).1, (γ t).2 - (γ s).2)]
  simp only [dot2, div_eq_mul_inv, mul_inv, mul_pow]
  field_simp
  try ring

lemma dens_scale {β : ℝ} (hβ : 0 < β) (γ : ℝ → ℝ × ℝ) (a b s : ℝ) :
    area (scaleCurve β γ) a b / (Real.pi * normSq2 (scaleCurve β γ s))
      = area γ a b / (Real.pi * normSq2 (γ s)) := by
  have h : normSq2 (scaleCurve β γ s) = β ^ 2 * normSq2 (γ s) := normSq_scale β (γ s)
  rw [area_scale, h, mul_left_comm, mul_div_mul_left _ _ (pow_ne_zero 2 hβ.ne')]

lemma dot_scale (β : ℝ) (γ : ℝ → ℝ × ℝ) (s : ℝ) (n : ℝ × ℝ) :
    dot2 (scaleCurve β γ s) n = β * dot2 (γ s) n := by
  simp only [dot2, scaleCurve]; ring

lemma opM_scale {β : ℝ} (hβ : 0 < β) (τ : ℝ) (γ : ℝ → ℝ × ℝ) (a b t : ℝ) :
    opM τ (scaleCurve β γ) a b t = β ^ (-2 : ℤ) * opM τ γ a b t := by
  simp only [opM]
  rw [← intervalIntegral.integral_const_mul]
  congr 1
  funext s
  rw [curv_scale hβ, g2_scale hβ, speed_scale hβ, normal_scale hβ, normal_scale hβ]
  have : β ^ (-2 : ℤ) = (β ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
  rw [this]
  field_simp

lemma opG_scale {β : ℝ} (hβ : 0 < β) (K₁ K₂ : ℝ) (γ : ℝ → ℝ × ℝ) (a b t : ℝ)
    (hpos : ∀ s ∈ Set.uIcc a b, 0 < normSq2 (γ s))
    (h1 : IntervalIntegrable (fun s =>
      greenD2 (γ t) (γ s) (outNormal γ t) (outNormal γ s) * speed γ s) MeasureTheory.volume a b)
    (h2 : IntervalIntegrable (fun s =>
      Real.log (Real.sqrt (normSq2 (γ s))) *
      greenD2 (γ t) (γ s) (outNormal γ t) (outNormal γ s) * speed γ s) MeasureTheory.volume a b)
    (h0 : (∫ s in a..b, greenD2 (γ t) (γ s) (outNormal γ t) (outNormal γ s) * speed γ s) = 0) :
    opG K₁ K₂ (scaleCurve β γ) a b t = β * opG K₁ K₂ γ a b t := by
  have e1 : (∫ s in a..b, (1 - area (scaleCurve β γ) a b /
        (Real.pi * normSq2 (scaleCurve β γ s))) *
        dot2 (scaleCurve β γ s) (outNormal (scaleCurve β γ) s) *
        greenD1 (scaleCurve β γ t) (scaleCurve β γ s) (outNormal (scaleCurve β γ) t) *
        speed (scaleCurve β γ) s)
      = β * ∫ s in a..b, (1 - area γ a b / (Real.pi * normSq2 (γ s))) *
        dot2 (γ s) (outNormal γ s) * greenD1 (γ t) (γ s) (outNormal γ t) * speed γ s := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext s
    rw [dens_scale hβ, normal_scale hβ, normal_scale hβ, dot_scale, g1_scale hβ, speed_scale hβ]
    generalize area γ a b / (Real.pi * normSq2 (γ s)) = q
    field_simp
  have e2 : (∫ s in a..b, Real.log (Real.sqrt (normSq2 (scaleCurve β γ s))) *
        greenD2 (scaleCurve β γ t) (scaleCurve β γ s) (outNormal (scaleCurve β γ) t)
          (outNormal (scaleCurve β γ) s) * speed (scaleCurve β γ) s)
      = β⁻¹ * ∫ s in a..b, Real.log (Real.sqrt (normSq2 (γ s))) *
        greenD2 (γ t) (γ s) (outNormal γ t) (outNormal γ s) * speed γ s := by
    have : (∫ s in a..b, Real.log (Real.sqrt (normSq2 (scaleCurve β γ s))) *
        greenD2 (scaleCurve β γ t) (scaleCurve β γ s) (outNormal (scaleCurve β γ) t)
          (outNormal (scaleCurve β γ) s) * speed (scaleCurve β γ) s)
        = ∫ s in a..b, ((β⁻¹ * Real.log β) *
            (greenD2 (γ t) (γ s) (outNormal γ t) (outNormal γ s) * speed γ s) +
          β⁻¹ * (Real.log (Real.sqrt (normSq2 (γ s))) *
            greenD2 (γ t) (γ s) (outNormal γ t) (outNormal γ s) * speed γ s)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hs' : Real.sqrt (normSq2 (scaleCurve β γ s)) = β * Real.sqrt (normSq2 (γ s)) :=
        sqrt_scale hβ (γ s)
      simp only
      rw [hs', Real.log_mul hβ.ne' (Real.sqrt_pos.2 (hpos s hs)).ne', normal_scale hβ,
        normal_scale hβ, g2_scale hβ, speed_scale hβ]
      field_simp
    rw [this, intervalIntegral.integral_add (h1.const_mul _) (h2.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h0]
    ring
  simp only [opG]
  rw [e1, e2, dens_scale hβ, normal_scale hβ, dot_scale, area_scale]
  generalize (K₂ - K₁) / (K₁ * K₂) = c
  generalize (K₁ + K₂) / (K₁ * K₂) = d
  generalize area γ a b / (Real.pi * normSq2 (γ t)) = q
  field_simp

lemma const_of_deriv {f : ℝ → ℝ} {a b : ℝ} (h : ∀ x ∈ Set.Icc a b, HasDerivAt f 0 x) :
    ∀ x ∈ Set.Icc a b, f x = f a :=
  constant_of_has_deriv_right_zero (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    (fun x hx => (h x (Set.Ico_subset_Icc_self hx)).hasDerivWithinAt)

end OMA_Helpers

open OMA.S_arxiv_2401_02108 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_arxiv_2401_02108.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk R J f t hR hf h
    have hc : 0 < (k - 2) / R t ^ 2 := div_pos (by linarith) (by positivity)
    rw [h]
    generalize k * (k ^ 2 - 1) / (k - 2) / R t = q
    constructor
    · rw [mul_pos_iff_of_pos_right hf, mul_pos_iff_of_pos_left hc, sub_pos]
    · rw [← neg_pos, ← neg_mul, ← mul_neg, mul_pos_iff_of_pos_right hf,
        mul_pos_iff_of_pos_left hc, neg_sub, sub_pos]
  · intro k hk R J f t₀ t₁ _ hR hJ h
    apply const_of_deriv
    intro x hx
    have := h x hx
    rw [hJ x hx] at this
    simpa using this
  · intro R J T hT hd h t ht
    have key : R t ^ 2 - 2 * J * t = R 0 ^ 2 - 2 * J * 0 :=
      const_of_deriv (f := fun t => R t ^ 2 - 2 * J * t) (a := 0) (b := T) (by
        intro x hx
        have h1 := ((hd x hx).pow 2).sub ((hasDerivAt_id x).const_mul (2 * J))
        refine h1.congr_deriv ?_
        have := h x hx
        norm_num
        linear_combination 2 * this) t ht
    linarith
  · intro K₁ K₂ J τ κ V xdotn n lnx γ₁ γ₂ I₁ I₂ h1 h2 _ e0 e1 e2
    generalize xdotn / n = q at *
    have g1 : γ₁ = ((K₂ - K₁) / (K₁ * K₂)) * (V - J * q) := by
      have : γ₁ = (-V / K₂ + J / K₂ * q) - (-V / K₁ + J / K₁ * q) := by linarith
      rw [this]; field_simp; ring
    have e1' : K₁ * (I₁ - (1 / 2) * γ₁ + I₂) = J * q - V := by
      have : I₁ - (1 / 2) * γ₁ + I₂ = -V / K₁ + J / K₁ * q := by linarith
      rw [this]; field_simp; ring
    have e2' : K₂ * (I₁ + (1 / 2) * γ₁ + I₂) = J * q - V := by
      have : I₁ + (1 / 2) * γ₁ + I₂ = -V / K₂ + J / K₂ * q := by linarith
      rw [this]; field_simp; ring
    refine ⟨by linarith, g1, by linarith, ?_⟩
    linear_combination (K₂ / 2) * e1' + (K₁ / 2) * e2'
  · intro τ K₁ K₂ γ a b t β hβ hpos h1 h2 h0
    have hM := opM_scale hβ τ γ a b t
    have hG := opG_scale hβ K₁ K₂ γ a b t hpos h1 h2 h0
    refine ⟨hM, hG, ?_⟩
    intro C hC
    rw [hM, hG]
    have : β ^ (-2 : ℤ) = (β ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
    rw [this]
    have e : (β ^ 2)⁻¹ * opM τ γ a b t + C / β ^ 3 * (β * opG K₁ K₂ γ a b t)
        = (β ^ 2)⁻¹ * (opM τ γ a b t + C * opG K₁ K₂ γ a b t) := by
      field_simp
    rw [e, hC, mul_zero]
  · intro R C T hT hd h t ht
    have key : R t ^ 3 - 3 * C * t = R 0 ^ 3 - 3 * C * 0 :=
      const_of_deriv (f := fun t => R t ^ 3 - 3 * C * t) (a := 0) (b := T) (by
        intro x hx
        have h1 := ((hd x hx).pow 3).sub ((hasDerivAt_id x).const_mul (3 * C))
        refine h1.congr_deriv ?_
        have := h x hx
        norm_num
        linear_combination 3 * this) t ht
    linarith
