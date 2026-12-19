import OMAStatements.S_mo_151101

namespace OMA.S_mo_151101_proof

open MeasureTheory
open scoped Pointwise

theorem main : type_of% @OMA.S_mo_151101.main := by
  intro C hC_comp hC_conv h0C hvol R hR hnorm a b f hf_nn hf_int hf_one
  let A : ℝ := max a 0
  let B : ℝ := max b 0 * R
  have hA0 : 0 ≤ A := le_max_right a 0
  have hb0 : 0 ≤ max b 0 := le_max_right b 0
  have hB0 : 0 ≤ B := mul_nonneg hb0 hR
  have hC_meas : MeasurableSet C := hC_comp.isClosed.measurableSet
  have hC_ne_top : volume C ≠ ⊤ := by simp [hvol]
  have hf_meas : AEStronglyMeasurable f (volume.restrict C) := hf_int.aestronglyMeasurable
  have hsqrt_int : IntegrableOn (fun x => Real.sqrt (f x)) C := by
    have hmeas : AEStronglyMeasurable (fun x => Real.sqrt (f x)) (volume.restrict C) :=
      Real.continuous_sqrt.comp_aestronglyMeasurable hf_meas
    have hdom : IntegrableOn (fun x => (1 : ℝ) + ‖f x‖) C :=
      (integrableOn_const hC_ne_top).add hf_int.norm
    refine hdom.mono' hmeas (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rcases le_total (f x) 0 with hx | hx
    · rw [Real.sqrt_eq_zero_of_nonpos hx]
      linarith [norm_nonneg (f x)]
    · rcases le_total (f x) 1 with hx1 | hx1
      · have h1 : Real.sqrt (f x) ≤ 1 := Real.sqrt_le_one.mpr hx1
        linarith [norm_nonneg (f x)]
      · have h1 : Real.sqrt (f x) ≤ f x := by
          nlinarith [Real.sqrt_nonneg (f x), Real.sq_sqrt hx]
        have h2 : f x ≤ ‖f x‖ := Real.le_norm_self (f x)
        linarith
  have hmul_int : IntegrableOn (fun x => b * ‖x‖ * f x) C := by
    have hmeas : AEStronglyMeasurable (fun x => b * ‖x‖ * f x) (volume.restrict C) :=
      ((continuous_const.mul continuous_norm).aestronglyMeasurable).mul hf_meas
    have hdom : IntegrableOn (fun x => (|b| * R) * ‖f x‖) C :=
      hf_int.norm.const_mul (|b| * R)
    refine hdom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem hC_meas] with x hx
    rw [norm_mul, norm_mul, Real.norm_eq_abs, norm_norm]
    have h1 : |b| * ‖x‖ ≤ |b| * R := mul_le_mul_of_nonneg_left (hnorm x hx) (abs_nonneg b)
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg (f x))
  have hlhs_int : IntegrableOn (fun x => a * Real.sqrt (f x) + b * ‖x‖ * f x) C :=
    (hsqrt_int.const_mul a).add hmul_int
  by_cases hAB : A + B = 0
  · have hA_eq : A = 0 := by linarith
    have hB_eq : B = 0 := by linarith
    have ha_le : a ≤ 0 := by
      have := le_max_left a 0
      linarith [hA_eq]
    have hae_le : ∀ᵐ x ∂volume.restrict C, a * Real.sqrt (f x) + b * ‖x‖ * f x ≤ 0 := by
      filter_upwards [ae_restrict_mem hC_meas, hf_nn] with x hx hfx
      have h1 : a * Real.sqrt (f x) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg ha_le (Real.sqrt_nonneg _)
      have h2 : b * ‖x‖ * f x ≤ max b 0 * R * f x := by
        have hb1 : b * ‖x‖ ≤ max b 0 * ‖x‖ :=
          mul_le_mul_of_nonneg_right (le_max_left b 0) (norm_nonneg x)
        have hb2 : max b 0 * ‖x‖ ≤ max b 0 * R :=
          mul_le_mul_of_nonneg_left (hnorm x hx) hb0
        exact mul_le_mul_of_nonneg_right (hb1.trans hb2) hfx
      have h3 : max b 0 * R * f x = 0 := by
        change B * f x = 0
        rw [hB_eq, zero_mul]
      linarith
    have hmono : (∫ x in C, a * Real.sqrt (f x) + b * ‖x‖ * f x) ≤ ∫ _ in C, (0 : ℝ) :=
      integral_mono_ae hlhs_int (integrableOn_const hC_ne_top) hae_le
    simp only [integral_zero] at hmono
    rw [show max a 0 = A from rfl, show max b 0 * R = B from rfl, hA_eq, hB_eq]
    simpa using hmono
  · have hAB_pos : 0 < A + B := lt_of_le_of_ne (add_nonneg hA0 hB0) (Ne.symm hAB)
    let C' : Set OMA.S_mo_151101.Plane := (2⁻¹ : ℝ) • C
    have hC'_sub : C' ⊆ C := by
      rintro x ⟨y, hy, rfl⟩
      have h := hC_conv h0C hy (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹)
        (by norm_num : (2⁻¹ : ℝ) + 2⁻¹ = 1)
      simpa using h
    have hC'_norm : ∀ x ∈ C', ‖x‖ ≤ R / 2 := by
      rintro x ⟨y, hy, rfl⟩
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      linarith [hnorm y hy]
    have hC'_comp : IsCompact C' := hC_comp.smul (2⁻¹ : ℝ)
    have hC'_meas : MeasurableSet C' := hC'_comp.isClosed.measurableSet
    have hC'_vol : volume C' = ENNReal.ofReal (1 / 4) := by
      change volume ((2⁻¹ : ℝ) • C) = ENNReal.ofReal (1 / 4)
      rw [Measure.addHaar_smul volume (2⁻¹ : ℝ) C, finrank_euclideanSpace_fin, hvol, mul_one]
      norm_num
    have hC'_real : volume.real C' = 1 / 4 := by
      rw [Measure.real, hC'_vol, ENNReal.toReal_ofReal (by norm_num)]
    have hC_real : volume.real C = 1 := by
      rw [Measure.real, hvol]; simp
    let c : ℝ := A * B / (2 * (A + B))
    let g : OMA.S_mo_151101.Plane → ℝ :=
      fun x => (A / 2 + B) * f x + A / 2 - C'.indicator (fun _ => c) x
    have hg_int : IntegrableOn g C := by
      have h1 : IntegrableOn (fun x => (A / 2 + B) * f x) C := hf_int.const_mul _
      have h2 : IntegrableOn (fun _ : OMA.S_mo_151101.Plane => A / 2) C :=
        integrableOn_const hC_ne_top
      have h3 : IntegrableOn (C'.indicator (fun _ : OMA.S_mo_151101.Plane => c)) C :=
        (integrableOn_const hC_ne_top).indicator hC'_meas
      exact (h1.add h2).sub h3
    have hae_le : ∀ᵐ x ∂volume.restrict C,
        a * Real.sqrt (f x) + b * ‖x‖ * f x ≤ g x := by
      filter_upwards [ae_restrict_mem hC_meas, hf_nn] with x hx hfx
      let t : ℝ := Real.sqrt (f x)
      have ht2 : t ^ 2 = f x := Real.sq_sqrt hfx
      have h_ab : a * t + b * ‖x‖ * t ^ 2 ≤ A * t + max b 0 * ‖x‖ * t ^ 2 := by
        have h1 : a * t ≤ A * t :=
          mul_le_mul_of_nonneg_right (le_max_left a 0) (Real.sqrt_nonneg _)
        have h2 : b * ‖x‖ * t ^ 2 ≤ max b 0 * ‖x‖ * t ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left b 0) (norm_nonneg x)) (sq_nonneg t)
        linarith
      dsimp only [g]
      change a * t + b * ‖x‖ * f x ≤ (A / 2 + B) * f x + A / 2 - C'.indicator (fun _ => c) x
      rw [← ht2]
      by_cases hx' : x ∈ C'
      · rw [Set.indicator_of_mem hx']
        have hbx : max b 0 * ‖x‖ ≤ B / 2 := by
          have := mul_le_mul_of_nonneg_left (hC'_norm x hx') hb0
          linarith [show B = max b 0 * R from rfl]
        have hbx_t : max b 0 * ‖x‖ * t ^ 2 ≤ (B / 2) * t ^ 2 :=
          mul_le_mul_of_nonneg_right hbx (sq_nonneg t)
        have hsq : 0 ≤ ((A + B) * t - A) ^ 2 / (2 * (A + B)) :=
          div_nonneg (sq_nonneg _) (by linarith)
        have halg : (A / 2 + B) * t ^ 2 + A / 2 - c - (A * t + (B / 2) * t ^ 2) =
            ((A + B) * t - A) ^ 2 / (2 * (A + B)) := by
          dsimp only [c]
          field_simp [hAB]
          ring
        linarith
      · rw [Set.indicator_of_notMem hx']
        have hbx : max b 0 * ‖x‖ ≤ B :=
          mul_le_mul_of_nonneg_left (hnorm x hx) hb0
        have hbx_t : max b 0 * ‖x‖ * t ^ 2 ≤ B * t ^ 2 :=
          mul_le_mul_of_nonneg_right hbx (sq_nonneg t)
        have hsq : 0 ≤ (A / 2) * (t - 1) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        have halg : (A / 2 + B) * t ^ 2 + A / 2 - (A * t + B * t ^ 2) = (A / 2) * (t - 1) ^ 2 := by
          ring
        linarith
    have hmono : (∫ x in C, a * Real.sqrt (f x) + b * ‖x‖ * f x) ≤ ∫ x in C, g x :=
      integral_mono_ae hlhs_int hg_int hae_le
    have hint_g : (∫ x in C, g x) = A + B - A * B / (8 * (A + B)) := by
      have h1 : IntegrableOn (fun x => (A / 2 + B) * f x) C := hf_int.const_mul _
      have h2 : IntegrableOn (fun _ : OMA.S_mo_151101.Plane => A / 2) C :=
        integrableOn_const hC_ne_top
      have h3 : IntegrableOn (C'.indicator (fun _ : OMA.S_mo_151101.Plane => c)) C :=
        (integrableOn_const hC_ne_top).indicator hC'_meas
      have hg_eq1 : (∫ x in C, g x) =
          (∫ x in C, (A / 2 + B) * f x + A / 2) -
            (∫ x in C, C'.indicator (fun _ => c) x) :=
        integral_sub (h1.add h2) h3
      have hg_eq2 : (∫ x in C, (A / 2 + B) * f x + A / 2) =
          (∫ x in C, (A / 2 + B) * f x) + (∫ _ in C, (A / 2 : ℝ)) :=
        integral_add h1 h2
      rw [hg_eq1, hg_eq2, integral_const_mul, hf_one, mul_one, setIntegral_const, hC_real,
        smul_eq_mul, one_mul, setIntegral_indicator hC'_meas,
        Set.inter_eq_self_of_subset_right hC'_sub, setIntegral_const, hC'_real, smul_eq_mul]
      dsimp only [c]
      field_simp [hAB]
      ring
    linarith

end OMA.S_mo_151101_proof

theorem OMA.solution : type_of% @OMA.S_mo_151101.main := OMA.S_mo_151101_proof.main
