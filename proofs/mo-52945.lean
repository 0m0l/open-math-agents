import OMAStatements.S_mo_52945

namespace OMA.P_mo_52945

open OMA.S_mo_52945
open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators ComplexConjugate

/-- Blocks at superexponentially spaced sites, with relative width tending to zero. -/
private def lattice (j : ℕ) : ℕ := 2 ^ ((j + 2) ^ 2)

private noncomputable def width (j : ℕ) : ℝ := (lattice j : ℝ) / ((j : ℝ) + 2)

private def window (j : ℕ) : Set ℝ := Icc (lattice j : ℝ) ((lattice j : ℝ) + width j)

private theorem lattice_pos (j : ℕ) : 0 < lattice j := by
  unfold lattice
  positivity

private theorem lattice_gt_one (j : ℕ) : 1 < lattice j := by
  exact one_lt_pow₀ (by norm_num) (by positivity)

private theorem lattice_mul_two (j : ℕ) : 2 * (lattice j : ℝ) ≤ lattice (j + 1) := by
  have he : (j + 2) ^ 2 + 1 ≤ (j + 1 + 2) ^ 2 := by
    calc
      (j + 2) ^ 2 + 1 ≤ (j + 2) ^ 2 + 2 * (j + 2) + 1 := by omega
      _ = (j + 1 + 2) ^ 2 := by ring
  simp only [lattice, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_comm, ← pow_succ]
  exact pow_le_pow_right₀ (by norm_num) he

private theorem lattice_strict : StrictMono (fun j => (lattice j : ℝ)) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h := lattice_mul_two j
  have hp : 0 < (lattice j : ℝ) := by exact_mod_cast lattice_pos j
  linarith

private theorem width_pos (j : ℕ) : 0 < width j := by
  unfold width
  have hp : 0 < (lattice j : ℝ) := by exact_mod_cast lattice_pos j
  positivity

private theorem window_before {j k : ℕ} (h : j < k) :
    (lattice j : ℝ) + width j < lattice k := by
  have hp : 0 < (lattice j : ℝ) := by exact_mod_cast lattice_pos j
  have hw : width j < (lattice j : ℝ) := by
    unfold width
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hp.le (Nat.cast_nonneg j)]
  have H := lattice_mul_two j
  exact (show (lattice j : ℝ) + width j < (lattice (j + 1) : ℝ) by linarith).trans_le
    (lattice_strict.monotone h)

private theorem window_unique {x : ℝ} {j k : ℕ} (hj : x ∈ window j) (hk : x ∈ window k) :
    j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact False.elim (not_lt_of_ge (hk.1.trans hj.2) (window_before h))
  · exact h
  · exact False.elim (not_lt_of_ge (hj.1.trans hk.2) (window_before h))

private noncomputable def roundBlock (x : ℝ) : ℤ := by
  classical
  exact if h : ∃ j, x ∈ window j then (lattice (Classical.choose h) : ℤ) else ⌊x⌋

private theorem round_in_window {x : ℝ} {j : ℕ} (hx : x ∈ window j) :
    roundBlock x = (lattice j : ℤ) := by
  classical
  have h : ∃ j, x ∈ window j := ⟨j, hx⟩
  rw [roundBlock, dif_pos h, window_unique (Classical.choose_spec h) hx]

private theorem round_outside {x : ℝ} (hx : ¬ ∃ j, x ∈ window j) :
    roundBlock x = ⌊x⌋ := by
  classical
  rw [roundBlock, dif_neg hx]

private theorem round_measurable : Measurable roundBlock := by
  apply measurable_to_countable
  intro x
  let k := roundBlock x
  let U := ⋃ j, window j
  have hU : MeasurableSet U := MeasurableSet.iUnion fun _ => measurableSet_Icc
  let V : Set ℝ := ⋃ j, {y | (lattice j : ℤ) = k} ∩ window j
  have hV : MeasurableSet V := by
    apply MeasurableSet.iUnion
    intro j
    exact ((measurable_const : Measurable (fun _ : ℝ => (lattice j : ℤ)))
      (measurableSet_singleton k)).inter measurableSet_Icc
  have he : roundBlock ⁻¹' {k} = V ∪ Uᶜ ∩ (Int.floor ⁻¹' {k}) := by
    ext y
    constructor
    · intro hy
      change roundBlock y = k at hy
      by_cases hyU : y ∈ U
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hyU
        exact Or.inl (mem_iUnion.mpr ⟨j, (round_in_window hj).symm.trans hy, hj⟩)
      · right
        refine ⟨hyU, ?_⟩
        change ⌊y⌋ = k
        rw [← round_outside (fun h => hyU (mem_iUnion.mpr h))]
        exact hy
    · rintro (hy | ⟨h₁, h₂⟩)
      · obtain ⟨j, hjk, hj⟩ := mem_iUnion.mp hy
        exact (round_in_window hj).trans hjk
      · rw [mem_preimage, mem_singleton_iff, round_outside (fun h => h₁ (mem_iUnion.mpr h))]
        exact h₂
  rw [he]
  exact hV.union (hU.compl.inter (Int.measurable_floor (measurableSet_singleton k)))

private theorem round_bounds {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ (roundBlock x : ℝ) ∧ (roundBlock x : ℝ) ≤ x := by
  by_cases h : ∃ j, x ∈ window j
  · obtain ⟨j, hj⟩ := h
    rw [round_in_window hj, Int.cast_natCast]
    exact ⟨Nat.cast_nonneg _, hj.1⟩
  rw [round_outside h]
  exact ⟨by exact_mod_cast Int.floor_nonneg.mpr (by linarith), Int.floor_le x⟩

/-- Moving each block to its left lattice point preserves the relative scale. -/
private theorem round_relative :
    Tendsto (fun x : ℝ => (roundBlock x : ℝ) / x) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨J, hJ⟩ := exists_nat_gt (1 / ε)
  filter_upwards [eventually_ge_atTop (max (lattice J : ℝ) (max 1 (1 / ε + 1)))] with x hx
  have hxl : (lattice J : ℝ) ≤ x := (le_max_left _ _).trans hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hx2 : 1 / ε < x := (lt_add_one _).trans_le ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hxp : 0 < x := by linarith
  have hb := round_bounds hx1
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ((div_le_iff₀ hxp).mpr (by simpa using hb.2))),
    neg_sub, show 1 - (roundBlock x : ℝ) / x = (x - (roundBlock x : ℝ)) / x by
      field_simp [hxp.ne'], div_lt_iff₀ hxp]
  by_cases h : ∃ j, x ∈ window j
  · obtain ⟨j, hj⟩ := h
    have hjJ : J ≤ j := by
      by_contra! hlt
      exact (not_lt_of_ge (hxl.trans hj.2)) (window_before hlt)
    have hjR : (J : ℝ) ≤ j := by exact_mod_cast hjJ
    have hεj : 1 / ((j : ℝ) + 2) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have H := (div_lt_iff₀ hε).mp (hJ.trans_le hjR)
      nlinarith
    have hdiv : width j < ε * x := by
      unfold width
      calc
        (lattice j : ℝ) / ((j : ℝ) + 2) = (lattice j : ℝ) * (1 / ((j : ℝ) + 2)) := by ring
        _ < (lattice j : ℝ) * ε := mul_lt_mul_of_pos_left hεj (by exact_mod_cast lattice_pos j)
        _ ≤ ε * x := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hj.1 hε.le
    rw [round_in_window hj, Int.cast_natCast]
    linarith only [hj.2, hdiv]
  · rw [round_outside h]
    have H := (div_lt_iff₀ hε).mp hx2
    linarith only [Int.lt_floor_add_one x, H]

private noncomputable def logDensity (x : ℝ) : ℝ := x ^ (-(5 / 2 : ℝ)) * Real.log x

private theorem density_nonneg {x : ℝ} (hx : 1 ≤ x) : 0 ≤ logDensity x := by
  unfold logDensity
  exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.log_nonneg hx)

private theorem density_pos {x : ℝ} (hx : 1 < x) : 0 < logDensity x := by
  unfold logDensity
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.log_pos hx)

private theorem density_weight_integrable (r : ℝ) (hr : r ≤ 1) :
    IntegrableOn (fun x => x ^ r * logDensity x) (Ioi (1 : ℝ)) := by
  have hdom : IntegrableOn (fun x : ℝ => 4 * x ^ (r - 9 / 4)) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : r - 9 / 4 < -1) zero_lt_one).const_mul 4
  apply hdom.mono' (by unfold logDensity; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' : 0 < x := zero_lt_one.trans hx
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx'.le _) (density_nonneg hx.le))]
  have hl : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    have H := Real.log_le_rpow_div hx'.le (ε := 1 / 4) (by norm_num)
    linarith only [H]
  unfold logDensity
  calc
    x ^ r * (x ^ (-(5 / 2 : ℝ)) * Real.log x) ≤
        x ^ r * (x ^ (-(5 / 2 : ℝ)) * (4 * x ^ (1 / 4 : ℝ))) := by gcongr
    _ = 4 * (x ^ r * (x ^ (-(5 / 2 : ℝ)) * x ^ (1 / 4 : ℝ))) := by ring
    _ = _ := by
      rw [← Real.rpow_add hx', ← Real.rpow_add hx']
      congr 2
      ring

private theorem density_integrable : IntegrableOn logDensity (Ioi (1 : ℝ)) := by
  simpa using density_weight_integrable 0 zero_le_one

private theorem density_moment : IntegrableOn (fun x => x * logDensity x) (Ioi (1 : ℝ)) := by
  simpa using density_weight_integrable 1 le_rfl

private noncomputable def mass : ℝ := ∫ x : ℝ in Ioi 1, logDensity x

private theorem mass_pos : 0 < mass := by
  unfold mass
  apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ density_integrable).mpr
  · apply (show (0 : ℝ≥0∞) < volume (Ioo (2 : ℝ) 3) by rw [Real.volume_Ioo]; norm_num).trans_le
    apply measure_mono
    intro x hx
    have hx' : 1 < x := lt_trans (by norm_num) hx.1
    exact ⟨(density_pos hx').ne', hx'⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact density_nonneg hx.le

private theorem cos_deficit (x : ℝ) :
    0 ≤ 1 - Real.cos x ∧ 1 - Real.cos x ≤ 2 ∧ 1 - Real.cos x ≤ x ^ 2 / 2 := by
  refine ⟨sub_nonneg.mpr (Real.cos_le_one _), by linarith [Real.neg_one_le_cos x], ?_⟩
  have h := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := x / 2)) 2
  rw [sq_abs, sq_abs] at h
  have hz := Real.cos_two_mul (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hz
  nlinarith only [h, hz, Real.cos_sq_add_sin_sq (x / 2)]

private noncomputable def deficit (t : ℝ) : ℝ :=
  ∫ x : ℝ in Ioi 1, (1 - Real.cos (t * (roundBlock x : ℝ))) * logDensity x

private noncomputable def kernel (y : ℝ) : ℝ :=
  (1 - Real.cos y) * y ^ (-(5 / 2 : ℝ))

private noncomputable def integrand (t y : ℝ) : ℝ :=
  if t < y then (1 - Real.cos (t * (roundBlock (y / t) : ℝ))) *
    y ^ (-(5 / 2 : ℝ)) * (1 + Real.log y / Real.log (1 / t)) else 0

private theorem integrand_measurable (t : ℝ) : Measurable (integrand t) := by
  unfold integrand
  have hR : Measurable (fun y : ℝ => (roundBlock (y / t) : ℝ)) :=
    (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp
      (round_measurable.comp (by fun_prop))
  apply Measurable.piecewise measurableSet_Ioi
  · fun_prop
  · exact measurable_const

private theorem scaled_deficit {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    (∫ y : ℝ in Ioi 0, integrand t y) = deficit t / (t ^ (3 / 2 : ℝ) * Real.log (1 / t)) := by
  have hlog : Real.log (1 / t) ≠ 0 := ne_of_gt (Real.log_pos ((one_lt_div ht).mpr ht1))
  have hset : (∫ y : ℝ in Ioi 0, integrand t y) = ∫ y : ℝ in Ioi t, integrand t y := by
    calc
      (∫ y : ℝ in Ioi 0, integrand t y) =
          ∫ y : ℝ in Ioi 0, (Ioi t).indicator (integrand t) y := by
        apply integral_congr_ae
        filter_upwards [] with y
        by_cases hy : t < y <;> simp [indicator, hy, integrand]
      _ = _ := by
        rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict_of_subset
          (Ioi_subset_Ioi ht.le)]
  have hC := integral_comp_mul_left_Ioi (integrand t) 1 ht
  rw [mul_one, smul_eq_mul] at hC
  rw [hset, ← mul_inv_cancel_left₀ ht.ne' (∫ y : ℝ in Ioi t, integrand t y), ← hC]
  have hc : (∫ y : ℝ in Ioi (1 : ℝ), integrand t (t * y)) =
      (t ^ (-(5 / 2 : ℝ)) / Real.log (1 / t)) * deficit t := by
    rw [deficit, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    have hyp : 0 < y := zero_lt_one.trans hy
    have hty : t < t * y := lt_mul_of_one_lt_right ht hy
    have hreduce : (t * y) / t = y := by field_simp [ht.ne']
    change integrand t (t * y) =
      (t ^ (-(5 / 2 : ℝ)) / Real.log (1 / t)) *
        ((1 - Real.cos (t * (roundBlock y : ℝ))) * logDensity y)
    rw [integrand, if_pos hty, hreduce, Real.mul_rpow ht.le hyp.le]
    have hratio : 1 + Real.log (t * y) / Real.log (1 / t) =
        Real.log y / Real.log (1 / t) := by
      rw [Real.log_mul ht.ne' hyp.ne', one_div, Real.log_inv]
      have hh : Real.log t ≠ 0 := fun he => hlog (by simp [one_div, Real.log_inv, he])
      field_simp [hh]
      ring
    rw [hratio, logDensity]
    ring
  have hpow : t * t ^ (-(5 / 2 : ℝ)) = (t ^ (3 / 2 : ℝ))⁻¹ := by
    nth_rw 1 [← Real.rpow_one t]
    rw [← Real.rpow_add ht, show (1 : ℝ) + -(5 / 2) = -(3 / 2) by norm_num, Real.rpow_neg ht.le]
  rw [hc, ← mul_assoc, ← mul_div_assoc, hpow]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private noncomputable def envelope (y : ℝ) : ℝ :=
  if y ≤ 1 then y ^ (-(1 / 2 : ℝ)) else 10 * y ^ (-(9 / 4 : ℝ))

private theorem envelope_integrable : IntegrableOn envelope (Ioi (0 : ℝ)) := by
  have hnear : IntegrableOn (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (Ioc 0 1) := by
    have h := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mpr
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
    exact (integrableOn_Ioc_iff_integrableOn_Ioo (by finiteness)).mpr h
  have hfar : IntegrableOn (fun y : ℝ => 10 * y ^ (-(9 / 4 : ℝ))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(9 / 4 : ℝ) < -1) zero_lt_one).const_mul 10
  rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 by
    ext x
    simp]
  apply IntegrableOn.union
  · exact hnear.congr_fun (fun y hy => by simp [envelope, hy.2]) measurableSet_Ioc
  · exact hfar.congr_fun (fun y hy => by simp [envelope, not_le.mpr (show 1 < y from hy)]) measurableSet_Ioi

private theorem integrand_bound {t : ℝ} (ht : 0 < t) (hlog : 1 ≤ Real.log (1 / t))
    {y : ℝ} (hy : 0 < y) : ‖integrand t y‖ ≤ envelope y := by
  have hL : 0 < Real.log (1 / t) := zero_lt_one.trans_le hlog
  by_cases hty : t < y
  · rw [integrand, if_pos hty]
    have hX : 1 < y / t := (one_lt_div ht).mpr hty
    have hab := round_bounds hX.le
    have hT : 0 ≤ t * (roundBlock (y / t) : ℝ) ∧ t * (roundBlock (y / t) : ℝ) ≤ y := by
      exact ⟨mul_nonneg ht.le hab.1, (mul_le_mul_of_nonneg_left hab.2 ht.le).trans_eq (by field_simp [ht.ne'])⟩
    let a := 1 - Real.cos (t * (roundBlock (y / t) : ℝ))
    let b := y ^ (-(5 / 2 : ℝ))
    let c := 1 + Real.log y / Real.log (1 / t)
    have ha : 0 ≤ a := (cos_deficit _).1
    have hb : 0 ≤ b := Real.rpow_nonneg hy.le _
    have hc : 0 ≤ c := by
      dsimp [c]
      have H := Real.log_pos hX
      rw [Real.log_div hy.ne' ht.ne'] at H
      rw [show 1 + Real.log y / Real.log (1 / t) =
        (Real.log (1 / t) + Real.log y) / Real.log (1 / t) by field_simp [hL.ne']]
      apply div_nonneg _ hL.le
      rw [one_div, Real.log_inv]
      linarith only [H]
    change ‖a * b * c‖ ≤ _
    rw [Real.norm_of_nonneg (by positivity)]
    by_cases hy1 : y ≤ 1
    · have hc1 : c ≤ 1 := by
        exact add_le_of_nonpos_right (div_nonpos_of_nonpos_of_nonneg
          (Real.log_nonpos hy.le hy1) hL.le)
      have ha1 : a ≤ y ^ 2 := (cos_deficit _).2.2.trans (by
        have H := pow_le_pow_left₀ hT.1 hT.2 2
        nlinarith)
      rw [envelope, if_pos hy1]
      calc
        a * b * c ≤ (y ^ 2 * b) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_right ha1 hb) hc1 hc (by positivity)
        _ = y ^ (-(1 / 2 : ℝ)) := by
          rw [mul_one, ← Real.rpow_natCast, show ((2 : ℕ) : ℝ) = 2 by norm_num]
          dsimp [b]
          rw [← Real.rpow_add hy, show (2 : ℝ) + -(5 / 2) = -(1 / 2) by norm_num]
    · have h1 : 1 < y := lt_of_not_ge hy1
      have hly := Real.log_nonneg h1.le
      have hr : Real.log y / Real.log (1 / t) ≤ Real.log y := by
        rw [div_le_iff₀ hL]
        simpa using mul_le_mul_of_nonneg_left hlog hly
      have hly' := Real.log_le_rpow_div hy.le (ε := 1 / 4) (by norm_num)
      have hcy : c ≤ 5 * y ^ (1 / 4 : ℝ) := by
        have hyQuarter := Real.one_le_rpow h1.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
        dsimp [c]
        linarith only [hr, hly', hyQuarter]
      rw [envelope, if_neg hy1]
      calc
        a * b * c ≤ (2 * b) * (5 * y ^ (1 / 4 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (cos_deficit _).2.1 hb) hcy hc (by positivity)
        _ = _ := by
          calc
            (2 * b) * (5 * y ^ (1 / 4 : ℝ)) = 10 * (b * y ^ (1 / 4 : ℝ)) := by ring
            _ = _ := by
              dsimp [b]
              rw [← Real.rpow_add hy, show -(5 / 2 : ℝ) + 1 / 4 = -(9 / 4) by norm_num]
  · simp only [integrand, if_neg hty, norm_zero, envelope]
    split <;> positivity

/-- Scaling the cosine deficit isolates the slowly varying logarithm. -/
private theorem deficit_asymptotic :
    Tendsto (fun t : ℝ => deficit t / (t ^ (3 / 2 : ℝ) * Real.log (1 / t)))
      (𝓝[>] 0) (𝓝 (∫ y : ℝ in Ioi 0, kernel y)) := by
  have ht : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hInv : Tendsto (fun t : ℝ => 1 / t) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hLog : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hInv
  have hdc : Tendsto (fun t : ℝ => ∫ y : ℝ in Ioi 0, integrand t y)
      (𝓝[>] 0) (𝓝 (∫ y : ℝ in Ioi 0, kernel y)) := by
    apply tendsto_integral_filter_of_dominated_convergence envelope
    · exact Eventually.of_forall (fun t => (integrand_measurable t).aestronglyMeasurable)
    · filter_upwards [ht, hLog.eventually_ge_atTop 1] with t htp hL
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact integrand_bound htp hL hy
    · exact envelope_integrable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hyPos : 0 < y := hy
      have hX : Tendsto (fun t : ℝ => y / t) (𝓝[>] 0) atTop := by
        simpa only [one_div, div_eq_mul_inv, one_mul] using hInv.const_mul_atTop hyPos
      have ha : Tendsto (fun t : ℝ => t * (roundBlock (y / t) : ℝ)) (𝓝[>] 0) (𝓝 y) := by
        have H : Tendsto (fun t : ℝ => y * ((roundBlock (y / t) : ℝ) / (y / t)))
            (𝓝[>] 0) (𝓝 y) := by simpa only [mul_one, Function.comp_apply] using (round_relative.comp hX).const_mul y
        refine H.congr' ?_
        filter_upwards [ht] with t ht
        field_simp [ht.ne', hyPos.ne']
      have hc : Tendsto (fun t : ℝ => 1 + Real.log y / Real.log (1 / t)) (𝓝[>] 0) (𝓝 1) := by
        simpa only [Function.comp_apply, Pi.inv_apply, div_eq_mul_inv, mul_zero, add_zero] using
          ((hLog.inv_tendsto_atTop.const_mul (Real.log y)).const_add (1 : ℝ))
      have hb : Tendsto (fun t : ℝ =>
          (1 - Real.cos (t * (roundBlock (y / t) : ℝ))) * y ^ (-(5 / 2 : ℝ)) *
            (1 + Real.log y / Real.log (1 / t))) (𝓝[>] 0) (𝓝 (kernel y)) := by
        have hcos : Tendsto (fun t : ℝ => Real.cos (t * (roundBlock (y / t) : ℝ)))
            (𝓝[>] 0) (𝓝 (Real.cos y)) := Real.continuous_cos.continuousAt.tendsto.comp ha
        simpa only [kernel, mul_one] using (((tendsto_const_nhds.sub hcos).mul_const
            (y ^ (-(5 / 2 : ℝ)))).mul hc)
      refine hb.congr' ?_
      have hty : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < y :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hyPos)
      filter_upwards [hty] with t hty
      rw [integrand, if_pos hty]
  refine hdc.congr' ?_
  have ht1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [ht, ht1] with t htp ht1
  exact scaled_deficit htp ht1

private theorem kernel_integrable : IntegrableOn kernel (Ioi (0 : ℝ)) := by
  apply envelope_integrable.mono' (by unfold kernel; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hyPos : 0 < y := hy
  unfold kernel
  rw [Real.norm_of_nonneg (mul_nonneg (cos_deficit _).1 (Real.rpow_nonneg hyPos.le _))]
  by_cases h : y ≤ 1
  · rw [envelope, if_pos h]
    refine (mul_le_mul_of_nonneg_right (show 1 - Real.cos y ≤ y ^ 2 by
      nlinarith [(cos_deficit y).2.2]) (Real.rpow_nonneg hyPos.le _)).trans_eq ?_
    rw [← Real.rpow_natCast, show ((2 : ℕ) : ℝ) = 2 by norm_num, ← Real.rpow_add hyPos]
    norm_num
  · rw [envelope, if_neg h]
    have hY : 1 ≤ y := le_of_not_ge h
    calc
      (1 - Real.cos y) * y ^ (-(5 / 2 : ℝ)) ≤ 2 * y ^ (-(5 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right (cos_deficit y).2.1 (Real.rpow_nonneg hyPos.le _)
      _ ≤ 2 * y ^ (-(9 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (by norm_num)) (by norm_num)
      _ ≤ 10 * y ^ (-(9 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_nonneg hyPos.le _)

private theorem kernel_mass_pos : 0 < ∫ y : ℝ in Ioi (0 : ℝ), kernel y := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae ?_ kernel_integrable).mpr
  · let S := {y : ℝ | Real.cos y < 1} ∩ Ioi 0
    have hS : IsOpen S := (isOpen_lt Real.continuous_cos continuous_const).inter isOpen_Ioi
    have hN : S.Nonempty := ⟨Real.pi, by simp [S, Real.pi_pos]⟩
    refine (hS.measure_pos volume hN).trans_le (measure_mono ?_)
    intro y hy
    exact ⟨(mul_pos (sub_pos.mpr hy.1) (Real.rpow_pos_of_pos hy.2 _)).ne', hy.2⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    exact mul_nonneg (cos_deficit _).1 (Real.rpow_nonneg (le_of_lt hy) _)

private noncomputable def rho (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (mass⁻¹ * logDensity x)

private theorem rho_measurable : Measurable rho := by unfold rho logDensity; fun_prop

private theorem rho_nonneg_ae :
    0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))] (fun x => mass⁻¹ * logDensity x) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact mul_nonneg (inv_nonneg.mpr mass_pos.le) (density_nonneg hx.le)

private theorem rho_integrable : IntegrableOn (fun x => mass⁻¹ * logDensity x) (Ioi (1 : ℝ)) :=
  density_integrable.const_mul _

private noncomputable def magnitude : ProbabilityMeasure ℝ :=
  ⟨(volume.restrict (Ioi (1 : ℝ))).withDensity rho, ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, show rho =
      (fun x => ENNReal.ofReal (mass⁻¹ * logDensity x)) by rfl,
      ← ofReal_integral_eq_lintegral_ofReal rho_integrable rho_nonneg_ae,
      integral_const_mul]
    change ENNReal.ofReal (mass⁻¹ * mass) = 1
    rw [inv_mul_cancel₀ mass_pos.ne', ENNReal.ofReal_one]⟩⟩

private theorem magnitude_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → E) :
    (∫ x, f x ∂(magnitude : Measure ℝ)) =
      mass⁻¹ • ∫ x in Ioi (1 : ℝ), logDensity x • f x := by
  change (∫ x, f x ∂(volume.restrict (Ioi (1 : ℝ))).withDensity rho) = _
  rw [integral_withDensity_eq_integral_toReal_smul rho_measurable (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [rho, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr mass_pos.le) (density_nonneg hx.le)), mul_smul]

private theorem round_integrable : Integrable (fun x => (roundBlock x : ℝ)) (magnitude : Measure ℝ) := by
  change Integrable _ ((volume.restrict (Ioi (1 : ℝ))).withDensity rho)
  apply (integrable_withDensity_iff_integrable_smul' rho_measurable
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))).mpr
  refine (density_moment.const_mul mass⁻¹).mono' ?_ ?_
  · have hR := (measurable_of_countable (fun z : ℤ => (z : ℝ))).comp round_measurable
    exact (rho_measurable.ennreal_toReal.smul hR).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hw := round_bounds hx.le
    change ‖(rho x).toReal • (roundBlock x : ℝ)‖ ≤ mass⁻¹ * (x * logDensity x)
    rw [rho, ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr mass_pos.le) (density_nonneg hx.le)),
      smul_eq_mul, Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg (inv_nonneg.mpr mass_pos.le) (density_nonneg hx.le)) hw.1)]
    calc
      mass⁻¹ * logDensity x * (roundBlock x : ℝ) ≤ (mass⁻¹ * logDensity x) * x :=
        mul_le_mul_of_nonneg_left hw.2 (mul_nonneg (inv_nonneg.mpr mass_pos.le) (density_nonneg hx.le))
      _ = _ := by ring

private noncomputable def half : ℝ≥0∞ := ENNReal.ofReal (1 / 2 : ℝ)

private theorem half_finite : half ≠ ⊤ := ENNReal.ofReal_ne_top

private theorem half_real : half.toReal = 1 / 2 :=
  ENNReal.toReal_ofReal (by norm_num)

private noncomputable def average {X : Type*} [MeasurableSpace X]
    (p q : ProbabilityMeasure X) : ProbabilityMeasure X :=
  ⟨half • (p : Measure X) + half • (q : Measure X), ⟨by
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one, half]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩⟩

private theorem average_real {X : Type*} [MeasurableSpace X] (p q : ProbabilityMeasure X) (S : Set X) :
    (average p q : Measure X).real S =
      (p : Measure X).real S / 2 + (q : Measure X).real S / 2 := by
  simp only [average, ProbabilityMeasure.coe_mk, measureReal_def, Measure.add_apply, Measure.smul_apply,
    smul_eq_mul]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top half_finite (measure_ne_top _ _))
    (ENNReal.mul_ne_top half_finite (measure_ne_top _ _))]
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, half_real]
  ring

private theorem average_integrable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {p q : ProbabilityMeasure X} {f : X → E}
    (hp : Integrable f (p : Measure X)) (hq : Integrable f (q : Measure X)) :
    Integrable f (average p q : Measure X) :=
  (hp.smul_measure half_finite).add_measure (hq.smul_measure half_finite)

private theorem average_integral {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p q : ProbabilityMeasure X} {f : X → E}
    (hp : Integrable f (p : Measure X)) (hq : Integrable f (q : Measure X)) :
    (∫ x, f x ∂(average p q : Measure X)) =
      (1 / 2 : ℝ) • (∫ x, f x ∂(p : Measure X)) + (1 / 2 : ℝ) • (∫ x, f x ∂(q : Measure X)) := by
  change (∫ x, f x ∂(half • (p : Measure X) + half • (q : Measure X))) = _
  rw [integral_add_measure (hp.smul_measure half_finite) (hq.smul_measure half_finite),
    integral_smul_measure, integral_smul_measure, half_real]

private noncomputable def point (k : ℤ) : ProbabilityMeasure ℤ :=
  ⟨Measure.dirac k, inferInstance⟩

private noncomputable def roundedLaw : ProbabilityMeasure ℤ :=
  ProbabilityMeasure.map magnitude (f := roundBlock) round_measurable.aemeasurable

private noncomputable def positiveLaw : ProbabilityMeasure ℤ :=
  average (point 1) roundedLaw

private noncomputable def mirrorLaw : ProbabilityMeasure ℤ :=
  ProbabilityMeasure.map positiveLaw (f := fun z : ℤ => -z)
    (measurable_of_countable _).aemeasurable

private noncomputable def witness : ProbabilityMeasure ℤ :=
  average (point 0) (average positiveLaw mirrorLaw)

private theorem positive_integrable : Integrable (fun k : ℤ => (k : ℝ)) (positiveLaw : Measure ℤ) := by
  apply average_integrable (by simp [point, integrable_dirac])
  change Integrable _ (Measure.map roundBlock (magnitude : Measure ℝ))
  exact (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    round_measurable.aemeasurable).mpr round_integrable

private theorem mirror_integrable : Integrable (fun k : ℤ => (k : ℝ)) (mirrorLaw : Measure ℤ) := by
  change Integrable _ (Measure.map (fun z : ℤ => -z) (positiveLaw : Measure ℤ))
  apply (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aemeasurable).mpr
  change Integrable (fun k : ℤ => ((-k : ℤ) : ℝ)) (positiveLaw : Measure ℤ)
  simpa only [Int.cast_neg, Pi.neg_def] using positive_integrable.neg

private theorem witness_integrable : Integrable (fun k : ℤ => (k : ℝ)) (witness : Measure ℤ) :=
  average_integrable (by simp [point, integrable_dirac])
    (average_integrable positive_integrable mirror_integrable)

private theorem witness_center : (∫ k : ℤ, (k : ℝ) ∂(witness : Measure ℤ)) = 0 := by
  have hflip : (∫ x : ℤ, (x : ℝ) ∂(mirrorLaw : Measure ℤ)) =
      -(∫ x : ℤ, (x : ℝ) ∂(positiveLaw : Measure ℤ)) := by
    change (∫ x : ℤ, (x : ℝ) ∂Measure.map (fun x : ℤ => -x) (positiveLaw : Measure ℤ)) = _
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    simp only [Int.cast_neg, integral_neg]
  unfold witness
  rw [average_integral (by simp [point, integrable_dirac])
    (average_integrable positive_integrable mirror_integrable),
    average_integral positive_integrable mirror_integrable, hflip]
  simp [point, integral_dirac, smul_eq_mul]

private theorem witness_zero : 0 < (witness : Measure ℤ).real {0} := by
  unfold witness
  rw [average_real]
  have H : ((point 0 : ProbabilityMeasure ℤ) : Measure ℤ).real {0} = 1 := by simp [point, measureReal_def]
  rw [H]
  positivity

private theorem witness_one : 0 < (witness : Measure ℤ).real {1} := by
  unfold witness positiveLaw
  simp only [average_real]
  have H : ((point 1 : ProbabilityMeasure ℤ) : Measure ℤ).real {1} = 1 := by simp [point, measureReal_def]
  rw [H]
  positivity

private theorem witness_aperiodic : Aperiodic witness := by
  rintro ⟨a, d, hd, h⟩
  have h0 := h 0 (fun hh => by simpa [measureReal_def, hh] using witness_zero)
  have h1 := h 1 (fun hh => by simpa [measureReal_def, hh] using witness_one)
  have hD : (d : ℤ) ∣ 1 := by
    have H := dvd_sub h1 h0
    rw [show (1 : ℤ) - a - (0 - a) = 1 by ring] at H
    exact H
  have H := Int.le_of_dvd (show (0 : ℤ) < 1 by norm_num) hD
  exact not_lt_of_ge (by exact_mod_cast H) hd

private noncomputable def osc (t : ℝ) (k : ℤ) : ℂ :=
  Complex.exp ((↑(t * (k : ℝ)) : ℂ) * Complex.I)

private theorem osc_integrable (t : ℝ) (p : ProbabilityMeasure ℤ) :
    Integrable (osc t) (p : Measure ℤ) := by
  apply (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
  exact ae_of_all _ (fun k => by simp [osc, Complex.norm_exp, Complex.mul_re])

private noncomputable def totalDeficit (t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * (1 - Real.cos t) + (1 / 4 : ℝ) * mass⁻¹ * deficit t

private theorem witness_characteristic (t : ℝ) :
    (∫ k : ℤ, osc t k ∂(witness : Measure ℤ)) = ↑(1 - totalDeficit t) := by
  have hFlip : (∫ k : ℤ, osc t k ∂(mirrorLaw : Measure ℤ)) =
      ∫ k : ℤ, osc t (-k) ∂(positiveLaw : Measure ℤ) := by
    change (∫ k : ℤ, osc t k ∂Measure.map (fun z : ℤ => -z) (positiveLaw : Measure ℤ)) = _
    exact integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable
  have hIntNeg : Integrable (fun k : ℤ => osc t (-k)) (positiveLaw : Measure ℤ) := by
    have H := (integrable_map_measure (measurable_of_countable (osc t)).aestronglyMeasurable
      (measurable_of_countable (fun k : ℤ => -k)).aemeasurable).mp (osc_integrable t mirrorLaw)
    exact H
  have hPair : ((∫ k : ℤ, osc t k ∂(positiveLaw : Measure ℤ)) +
        ∫ k : ℤ, osc t (-k) ∂(positiveLaw : Measure ℤ)) =
      2 * ∫ k : ℤ, (↑(Real.cos (t * (k : ℝ))) : ℂ) ∂(positiveLaw : Measure ℤ) := by
    rw [← integral_add (osc_integrable t _) hIntNeg, ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ (fun k => by
      simp only [osc, Int.cast_neg, mul_neg, Complex.ofReal_neg, Complex.exp_mul_I,
        Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
      ring)
  have hCos (p : ProbabilityMeasure ℤ) :
      Integrable (fun k : ℤ => Real.cos (t * (k : ℝ))) (p : Measure ℤ) :=
    (integrable_const (1 : ℝ)).mono' (measurable_of_countable _).aestronglyMeasurable
      (ae_of_all _ fun k => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (t * (k : ℝ)))
  have hRound :
      (∫ k : ℤ, Real.cos (t * (k : ℝ)) ∂(roundedLaw : Measure ℤ)) = 1 - mass⁻¹ * deficit t := by
    change (∫ k : ℤ, Real.cos (t * (k : ℝ)) ∂Measure.map roundBlock (magnitude : Measure ℝ)) = _
    rw [integral_map round_measurable.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    have hh : Integrable (fun x : ℝ => Real.cos (t * (roundBlock x : ℝ))) (magnitude : Measure ℝ) :=
      (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
        round_measurable.aemeasurable).mp (hCos roundedLaw)
    have H : (∫ x, 1 - Real.cos (t * (roundBlock x : ℝ)) ∂(magnitude : Measure ℝ)) =
        mass⁻¹ * deficit t := by
      rw [magnitude_integral, smul_eq_mul, deficit]
      congr 1
      exact integral_congr_ae (ae_of_all _ fun _ => by simp [smul_eq_mul, mul_comm])
    rw [integral_sub (integrable_const 1) hh, integral_const] at H
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at H
    linarith only [H]
  have hAverage :
      (∫ k : ℤ, Real.cos (t * (k : ℝ)) ∂(positiveLaw : Measure ℤ)) =
        (1 / 2 : ℝ) * Real.cos t + (1 / 2 : ℝ) * (1 - mass⁻¹ * deficit t) := by
    unfold positiveLaw
    rw [average_integral (hCos _) (hCos _), hRound]
    simp [point, integral_dirac, smul_eq_mul]
  unfold witness
  simp only [average_integral (osc_integrable t _) (osc_integrable t _), Complex.real_smul, hFlip]
  rw [show ∫ k : ℤ, osc t k ∂(point 0 : Measure ℤ) = 1 by simp [point, osc, integral_dirac]]
  rw [← mul_add, ← mul_add, hPair, integral_complex_ofReal, hAverage]
  unfold totalDeficit
  push_cast
  ring

private theorem magnitude_window_real (j : ℕ) :
    (magnitude : Measure ℝ).real (window j) =
      mass⁻¹ * (∫ x in window j, logDensity x) := by
  have hs : window j ⊆ Ioi (1 : ℝ) := fun x hx =>
    (show (1 : ℝ) < lattice j by exact_mod_cast lattice_gt_one j).trans_le hx.1
  have hi : IntegrableOn logDensity (window j) := density_integrable.mono_set hs
  have hf : IntegrableOn (fun x => mass⁻¹ * logDensity x) (window j) := hi.const_mul _
  have hn : 0 ≤ᵐ[volume.restrict (window j)] (fun x => mass⁻¹ * logDensity x) :=
    ae_mono (Measure.restrict_mono hs le_rfl) rho_nonneg_ae
  rw [measureReal_def]
  change ((volume.restrict (Ioi (1 : ℝ))).withDensity rho (window j)).toReal = _
  rw [withDensity_apply _ (show MeasurableSet (window j) from measurableSet_Icc),
    Measure.restrict_restrict_of_subset hs]
  unfold rho
  rw [← ofReal_integral_eq_lintegral_ofReal hf hn, ENNReal.toReal_ofReal (integral_nonneg_of_ae hn),
    integral_const_mul]

private theorem positive_window (j : ℕ) :
    (magnitude : Measure ℝ).real (window j) / 8 ≤
      (witness : Measure ℤ).real {(lattice j : ℤ)} := by
  have hmap :
      (magnitude : Measure ℝ).real (window j) ≤ (roundedLaw : Measure ℤ).real {(lattice j : ℤ)} := by
    change _ ≤ (Measure.map roundBlock (magnitude : Measure ℝ)).real {(lattice j : ℤ)}
    change (magnitude : Measure ℝ).real (window j) ≤
      (Measure.map roundBlock (magnitude : Measure ℝ) {(lattice j : ℤ)}).toReal
    rw [Measure.map_apply round_measurable (measurableSet_singleton _)]
    exact measureReal_mono (fun _ hx => round_in_window hx)
  unfold witness positiveLaw
  simp only [average_real]
  have hp : 0 ≤ (point 0 : Measure ℤ).real {(lattice j : ℤ)} := measureReal_nonneg
  have hp' : 0 ≤ (point 1 : Measure ℤ).real {(lattice j : ℤ)} := measureReal_nonneg
  have hm : 0 ≤ (mirrorLaw : Measure ℤ).real {(lattice j : ℤ)} := measureReal_nonneg
  linarith only [hmap, hp, hp', hm]

/-- The lattice atom at a block endpoint exceeds the unweighted stable tail scale. -/
private theorem atoms_grow :
    Tendsto (fun j : ℕ => (lattice j : ℝ) ^ (3 / 2 : ℝ) *
      (witness : Measure ℤ).real {(lattice j : ℤ)}) atTop atTop := by
  let C : ℝ := (2 : ℝ) ^ (-(5 / 2 : ℝ)) * Real.log 2 / (8 * mass)
  have hC : 0 < C := div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.log_pos (by norm_num))) (mul_pos (by norm_num) mass_pos)
  have hcast : Tendsto (fun j : ℕ => (j : ℝ) + 2) atTop atTop :=
    tendsto_atTop_mono (fun j : ℕ => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun j : ℕ => C * ((j : ℝ) + 2)) atTop atTop := hcast.const_mul_atTop hC
  apply tendsto_atTop_mono' _ _ hlim
  apply Eventually.of_forall
  intro j
  let k : ℝ := lattice j
  have hk : 1 < k := by dsimp only [k]; exact_mod_cast lattice_gt_one j
  have hpos : 0 < k := zero_lt_one.trans hk
  have hs : window j ⊆ Ioi (1 : ℝ) := fun x hx => hk.trans_le hx.1
  have hlow (x : ℝ) (hx : x ∈ window j) :
      (2 * k) ^ (-(5 / 2 : ℝ)) * Real.log k ≤ logDensity x := by
    have hU : x ≤ 2 * k := by
      have hW : width j ≤ k := by
        unfold width
        exact div_le_self hpos.le (by have H := Nat.cast_nonneg (α := ℝ) j; linarith)
      linarith [hx.2]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hU (by norm_num))
      (Real.log_le_log (by positivity) hx.1) (Real.log_nonneg hk.le) (Real.rpow_nonneg (by linarith [hx.1]) _)
  have hw : (2 * k) ^ (-(5 / 2 : ℝ)) * Real.log k * width j ≤
      ∫ x in window j, logDensity x := by
    have hvol : volume (window j) = ENNReal.ofReal (width j) := by
      unfold window
      rw [Real.volume_Icc]
      congr 1
      ring
    have hi : IntegrableOn (fun _ : ℝ => (2 * k) ^ (-(5 / 2 : ℝ)) * Real.log k) (window j) := by
      exact integrableOn_const (by simp [hvol])
    have H := setIntegral_mono_on hi (density_integrable.mono_set hs)
      (show MeasurableSet (window j) from measurableSet_Icc) hlow
    rw [setIntegral_const, measureReal_def, hvol, ENNReal.toReal_ofReal (width_pos j).le, smul_eq_mul] at H
    simpa only [mul_comm (width j)] using H
  have hbound := (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr mass_pos.le))
  rw [← magnitude_window_real] at hbound
  have hbound' := (div_le_div_of_nonneg_right hbound (by norm_num : (0 : ℝ) ≤ 8)).trans (positive_window j)
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hbound' (Real.rpow_nonneg hpos.le _))
  change C * ((j : ℝ) + 2) = k ^ (3 / 2 : ℝ) *
    (mass⁻¹ * ((2 * k) ^ (-(5 / 2 : ℝ)) * Real.log k * width j) / 8)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hpos.le]
  have hlog : Real.log k = ((j : ℝ) + 2) ^ 2 * Real.log 2 := by
    simp only [k, lattice, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_add]
  have hpow : k ^ (3 / 2 : ℝ) * k ^ (-(5 / 2 : ℝ)) * k = 1 := by
    rw [← Real.rpow_add hpos, show (3 / 2 : ℝ) + -(5 / 2) = -1 by norm_num, Real.rpow_neg hpos.le,
      Real.rpow_one, inv_mul_cancel₀ hpos.ne']
  rw [hlog]
  change _ = _ * (_ * (_ * _ * _ * (k / ((j : ℝ) + 2))) / _)
  have hJ : (j : ℝ) + 2 ≠ 0 := by positivity
  calc
    C * ((j : ℝ) + 2) = C * ((j : ℝ) + 2) *
      (k ^ (3 / 2 : ℝ) * k ^ (-(5 / 2 : ℝ)) * k) := by rw [hpow, mul_one]
    _ = _ := by
      dsimp only [C]
      field_simp [mass_pos.ne', hJ]

private noncomputable def B (n : ℕ) : ℝ :=
  (((n : ℝ) + 2) * Real.log ((n : ℝ) + 2)) ^ (2 / 3 : ℝ)

private theorem shifted_gt_one (n : ℕ) : 1 < (n : ℝ) + 2 := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem B_pos (n : ℕ) : 0 < B n := by
  have hn := shifted_gt_one n
  exact Real.rpow_pos_of_pos (mul_pos (by positivity) (Real.log_pos hn)) _

private theorem B_pow (n : ℕ) :
    (B n) ^ (3 / 2 : ℝ) = ((n : ℝ) + 2) * Real.log ((n : ℝ) + 2) := by
  have hlog : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (shifted_gt_one n).le
  unfold B
  rw [← Real.rpow_mul (by positivity), show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num, Real.rpow_one]

private theorem shifted_tendsto : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
  tendsto_atTop_mono (fun j : ℕ => le_add_of_nonneg_right (by norm_num : (0 : ℝ) ≤ 2))
    tendsto_natCast_atTop_atTop

private theorem B_tendsto : Tendsto B atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp
    (shifted_tendsto.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp shifted_tendsto))

private theorem log_ratio (u : ℝ) (hu : 0 < u) :
    Tendsto (fun n : ℕ => Real.log (B n / u) / Real.log ((n : ℝ) + 2))
      atTop (𝓝 (2 / 3 : ℝ)) := by
  let W : ℕ → ℝ := fun n => Real.log ((n : ℝ) + 2)
  have hW : Tendsto W atTop atTop := Real.tendsto_log_atTop.comp shifted_tendsto
  have hRatio : Tendsto (fun n => Real.log (W n) / W n) atTop (𝓝 0) := by
    have H : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa only [pow_one, one_mul, add_zero] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero)
    exact H.comp hW
  have hC : Tendsto (fun n : ℕ => Real.log u / W n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, Pi.inv_apply, mul_zero] using hW.inv_tendsto_atTop.const_mul (Real.log u)
  have H : Tendsto (fun n : ℕ => (2 / 3 : ℝ) * (1 + Real.log (W n) / W n) - Real.log u / W n)
      atTop (𝓝 (2 / 3 : ℝ)) := by
    simpa only [add_zero, mul_one, sub_zero] using
      (((hRatio.const_add (1 : ℝ)).const_mul (2 / 3 : ℝ)).sub hC)
  refine H.congr (fun n => ?_)
  have hn : 0 < (n : ℝ) + 2 := by positivity
  have hlog : 0 < W n := Real.log_pos (shifted_gt_one n)
  have hbase : 0 < ((n : ℝ) + 2) * W n := mul_pos hn hlog
  rw [Real.log_div (B_pos n).ne' hu.ne']
  change _ = (Real.log ((((n : ℝ) + 2) * W n) ^ (2 / 3 : ℝ)) - Real.log u) / W n
  rw [Real.log_rpow hbase, Real.log_mul hn.ne' hlog.ne']
  change _ = ((2 / 3 : ℝ) * (W n + Real.log (W n)) - Real.log u) / W n
  field_simp [hlog.ne']

private noncomputable def constant : ℝ :=
  (1 / 4 : ℝ) * mass⁻¹ * (∫ y : ℝ in Ioi 0, kernel y)

private theorem constant_pos : 0 < constant := by
  unfold constant
  have h1 := kernel_mass_pos
  have h2 := mass_pos
  positivity

private theorem total_deficit_asymptotic :
    Tendsto (fun t : ℝ => totalDeficit t / (t ^ (3 / 2 : ℝ) * Real.log (1 / t)))
      (𝓝[>] 0) (𝓝 constant) := by
  have hPos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hI : Tendsto (fun t : ℝ => 1 / t) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hLog : Tendsto (fun t : ℝ => Real.log (1 / t)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hI
  have hCos : Tendsto (fun t : ℝ => (1 - Real.cos t) /
      (t ^ (3 / 2 : ℝ) * Real.log (1 / t))) (𝓝[>] 0) (𝓝 0) := by
    have hR : Tendsto (fun t : ℝ => t ^ (1 / 2 : ℝ) / 2) (𝓝[>] 0) (𝓝 0) := by
      have H := (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto
      simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
        (H.mono_left nhdsWithin_le_nhds).div_const 2
    apply squeeze_zero' _ _ hR
    · filter_upwards [hPos, hLog.eventually_ge_atTop 1] with t ht hL
      have hh : 0 ≤ Real.log (1 / t) := zero_le_one.trans hL
      exact div_nonneg (cos_deficit t).1 (by positivity)
    · filter_upwards [hPos, hLog.eventually_ge_atTop 1] with t ht hL
      have hl : 0 < Real.log (1 / t) := zero_lt_one.trans_le hL
      rw [div_le_iff₀ (by positivity)]
      have H := mul_le_mul_of_nonneg_left hL (show 0 ≤ t ^ 2 / 2 by positivity)
      have hp : t ^ (1 / 2 : ℝ) / 2 * (t ^ (3 / 2 : ℝ) * Real.log (1 / t)) =
          (t ^ 2 / 2) * Real.log (1 / t) := by
        have he : t ^ (1 / 2 : ℝ) * t ^ (3 / 2 : ℝ) = t ^ 2 := by
          rw [← Real.rpow_add ht, show (1 / 2 : ℝ) + 3 / 2 = 2 by norm_num, Real.rpow_two]
        calc
          _ = (t ^ (1 / 2 : ℝ) * t ^ (3 / 2 : ℝ)) / 2 * Real.log (1 / t) := by ring
          _ = _ := by rw [he]
      rw [hp]
      exact (cos_deficit t).2.2.trans (by simpa only [mul_one] using H)
  have H : Tendsto (fun t : ℝ =>
    (1 / 4 : ℝ) * ((1 - Real.cos t) / (t ^ (3 / 2 : ℝ) * Real.log (1 / t))) +
    ((1 / 4 : ℝ) * mass⁻¹) * (deficit t / (t ^ (3 / 2 : ℝ) * Real.log (1 / t))))
      (𝓝[>] 0) (𝓝 constant) := by
    simpa only [constant, mul_zero, zero_add] using
      (hCos.const_mul (1 / 4 : ℝ)).add (deficit_asymptotic.const_mul ((1 / 4 : ℝ) * mass⁻¹))
  exact H.congr (fun _ => by unfold totalDeficit; ring)

private theorem n_deficit (u : ℝ) (hu : 0 < u) :
    Tendsto (fun n : ℕ => (n : ℝ) * totalDeficit (u / B n))
      atTop (𝓝 ((2 / 3 : ℝ) * constant * u ^ (3 / 2 : ℝ))) := by
  have hU : Tendsto (fun n : ℕ => u / B n) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall (fun n => div_pos hu (B_pos n))⟩
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_apply] using B_tendsto.inv_tendsto_atTop.const_mul u
  have hA := total_deficit_asymptotic.comp hU
  have hN : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop (2 : ℝ)
  have H := (((hN.mul (log_ratio u hu)).mul_const (u ^ (3 / 2 : ℝ))).mul hA)
  rw [one_mul, mul_right_comm (2 / 3 : ℝ)] at H
  refine H.congr' ?_
  filter_upwards [B_tendsto.eventually_gt_atTop u] with n hB
  simp only [Function.comp_apply]
  have hB0 := B_pos n
  have hNB : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (shifted_gt_one n)
  have hup : 0 < u / B n := div_pos hu hB0
  have hlog : 0 < Real.log (B n / u) := Real.log_pos ((one_lt_div hu).mpr hB)
  rw [one_div_div, Real.div_rpow hu.le hB0.le, B_pow]
  field_simp [hlog.ne', hNB.ne', hB0.ne', (Real.rpow_pos_of_pos hu (3 / 2 : ℝ)).ne']

private theorem total_deficit_abs (t : ℝ) : totalDeficit |t| = totalDeficit t := by
  by_cases ht : 0 ≤ t
  · simp [abs_of_nonneg ht]
  · simp [abs_of_neg (lt_of_not_ge ht), totalDeficit, deficit, neg_mul, Real.cos_neg]

private noncomputable def scale : ℝ := (2 / 3 : ℝ) * constant

private theorem scale_pos : 0 < scale := mul_pos (by norm_num) constant_pos

private theorem scaled_characteristic (n : ℕ) (t : ℝ) :
    charFun (scaledLaw witness B n : Measure ℝ) t =
      (↑(1 - totalDeficit (t / B n)) : ℂ) ^ n := by
  rw [scaledLaw, ProbabilityMeasure.toMeasure_map, charFun_apply_real,
    integral_map (measurable_of_countable _).aemeasurable (by fun_prop)]
  change (∫ k : ℤ, Complex.exp (↑t * ↑((k : ℝ) / B n) * Complex.I)
    ∂Measure.map (fun x : Fin n → ℤ => ∑ i : Fin n, x i)
      (Measure.pi fun _ : Fin n => (witness : Measure ℤ))) = _
  rw [integral_map (measurable_of_countable _).aemeasurable (measurable_of_countable _).aestronglyMeasurable]
  change (∫ x : Fin n → ℤ, Complex.exp (↑t * ↑(((∑ i : Fin n, x i : ℤ) : ℝ) / B n) * Complex.I)
    ∂Measure.pi (fun _ => (witness : Measure ℤ))) = _
  have H (x : Fin n → ℤ) :
      Complex.exp (↑t * ↑(((∑ i : Fin n, x i : ℤ) : ℝ) / B n) * Complex.I) =
        ∏ i : Fin n, osc (t / B n) (x i) := by
    simp only [osc, ← Complex.exp_sum]
    congr 1
    push_cast
    simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  simp_rw [H, integral_fintype_prod_eq_prod, witness_characteristic, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

private theorem characteristic_limit (t : ℝ) :
    Tendsto (fun n : ℕ => charFun (scaledLaw witness B n : Measure ℝ) t)
      atTop (𝓝 (Complex.exp (↑(-(scale * |t| ^ (3 / 2 : ℝ))) : ℂ))) := by
  by_cases ht : t = 0
  · simp [ht, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  have H := n_deficit |t| (abs_pos.mpr ht)
  have H' : Tendsto (fun n : ℕ => (n : ℝ) * -totalDeficit (t / B n))
      atTop (𝓝 (-(scale * |t| ^ (3 / 2 : ℝ)))) := by
    refine H.neg.congr (fun n => ?_)
    rw [← total_deficit_abs (t / B n), abs_div, abs_of_pos (B_pos n)]
    ring
  have hpow := Real.tendsto_one_add_pow_exp_of_tendsto H'
  have hc : Tendsto (fun n : ℕ => (↑((1 + -totalDeficit (t / B n)) ^ n) : ℂ)) atTop
      (𝓝 ((↑(Real.exp (-(scale * |t| ^ (3 / 2 : ℝ))))) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hpow
  rw [Complex.ofReal_exp] at hc
  refine hc.congr (fun n => ?_)
  rw [scaled_characteristic, Complex.ofReal_pow, sub_eq_add_neg]

/-- Tightness and the characteristic-function limit give a symmetric stable law. -/
private theorem stable_limit :
    ∃ ν : ProbabilityMeasure ℝ,
      (∀ t : ℝ, charFun (ν : Measure ℝ) t = Complex.exp (↑(-(scale * |t| ^ (3 / 2 : ℝ))) : ℂ)) ∧
      Tendsto (scaledLaw witness B) atTop (𝓝 ν) := by
  let φ : ℝ → ℂ := fun t => Complex.exp (↑(-(scale * |t| ^ (3 / 2 : ℝ))) : ℂ)
  have hcont : ContinuousAt φ 0 := by
    unfold φ
    fun_prop (disch := norm_num)
  let p : ℕ → ProbabilityMeasure ℝ := scaledLaw witness B
  let (n : ℕ) : IsProbabilityMeasure (p n : Measure ℝ) := (p n).prop
  have hT : IsTightMeasureSet (range fun n => (p n : Measure ℝ)) :=
    isTightMeasureSet_of_tendsto_charFun hcont characteristic_limit
  have hC : IsCompact (closure (range p)) := by
    apply isCompact_closure_of_isTightMeasureSet
    convert hT using 1
    ext μ
    simp only [mem_ofPred_eq, mem_range]
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨p n, ⟨n, rfl⟩, rfl⟩
  obtain ⟨ν, hν, ns, hns, ht⟩ := hC.isSeqCompact (fun n => subset_closure (mem_range_self n))
  have hνchar (t : ℝ) : charFun (ν : Measure ℝ) t = φ t :=
    tendsto_nhds_unique (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp ht t)
      ((characteristic_limit t).comp hns.tendsto_atTop)
  refine ⟨ν, hνchar, ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr (fun t => ?_)⟩
  rw [hνchar]
  exact characteristic_limit t

private noncomputable def phi (A y : ℝ) : ℝ := Real.exp (-A * y ^ (3 / 2 : ℝ))

private noncomputable def phi₁ (A y : ℝ) : ℝ :=
  -(3 / 2 * A) * (y ^ (1 / 2 : ℝ) * phi A y)

private noncomputable def phi₂ (A y : ℝ) : ℝ :=
  ((3 / 2 * A) ^ 2 * y - (3 / 4 * A) * y ^ (-(1 / 2 : ℝ))) * phi A y

private theorem phi_deriv (A : ℝ) {y : ℝ} (hy : 0 < y) : HasDerivAt (phi A) (phi₁ A y) y := by
  have h := (Real.hasDerivAt_rpow_const (x := y) (p := (3 / 2 : ℝ)) (Or.inl hy.ne')).const_mul (-A)
  have H : HasDerivAt (phi A) (Real.exp (-A * y ^ (3 / 2 : ℝ)) *
      (-A * ((3 / 2 : ℝ) * y ^ (3 / 2 - 1 : ℝ)))) y := h.exp
  apply H.congr_deriv
  unfold phi₁ phi
  rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
  ring

private theorem phi₁_deriv (A : ℝ) {y : ℝ} (hy : 0 < y) : HasDerivAt (phi₁ A) (phi₂ A y) y := by
  have h := ((Real.hasDerivAt_rpow_const (x := y) (p := (1 / 2 : ℝ)) (Or.inl hy.ne')).mul
    (phi_deriv A hy)).const_mul (-(3 / 2) * A)
  have hf : (fun z : ℝ => -(3 / 2 : ℝ) * A * (((fun x : ℝ => x ^ (1 / 2 : ℝ)) * phi A) z)) =
      phi₁ A := by
    funext x
    dsimp [phi₁]
    ring
  rw [hf] at h
  apply h.congr_deriv
  unfold phi₁ phi₂
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num]
  have hs : (y ^ (1 / 2 : ℝ)) ^ 2 = y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num,
      Real.rpow_one]
  linear_combination (3 / 2 * A) ^ 2 * phi A y * hs

private theorem phi_integrable {A : ℝ} (hA : 0 < A) :
    IntegrableOn (phi A) (Ioi (0 : ℝ)) := by
  change IntegrableOn (fun x : ℝ => Real.exp (-A * x ^ (3 / 2 : ℝ))) (Ioi 0)
  simpa only [Real.rpow_zero, one_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 3 / 2) (by norm_num) (by norm_num) hA)

private theorem phi₁_integrable {A : ℝ} (hA : 0 < A) :
    IntegrableOn (phi₁ A) (Ioi (0 : ℝ)) :=
  (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1 / 2) (p := 3 / 2)
    (by norm_num) (by norm_num) hA).const_mul _

private theorem phi₂_integrable {A : ℝ} (hA : 0 < A) :
    IntegrableOn (phi₂ A) (Ioi (0 : ℝ)) := by
  have h₁ := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 1) (p := 3 / 2)
    (by norm_num) (by norm_num) hA).const_mul ((3 / 2 * A) ^ 2)
  have h₂ := (integrableOn_rpow_mul_exp_neg_mul_rpow (s := -(1 / 2)) (p := 3 / 2)
    (by norm_num) (by norm_num) hA).const_mul (3 / 4 * A)
  refine (h₁.sub h₂).congr ?_
  exact ae_of_all _ (fun y => by simp only [Pi.sub_apply, phi, phi₂, Real.rpow_one]; ring)

private theorem mul_bounded_integrable {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioi (0 : ℝ)))
    (hg : Continuous g) (hbound : ∀ x, |g x| ≤ 1) :
    IntegrableOn (fun x => f x * g x) (Ioi (0 : ℝ)) := by
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  exact ae_of_all _ (fun x => by
    change ‖f x * g x‖ ≤ ‖f x‖
    rw [norm_mul, Real.norm_eq_abs (g x)]
    exact (mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)).trans_eq (mul_one _))

private theorem mul_bounded_tendsto_zero {f g : ℝ → ℝ} {l : Filter ℝ}
    (hf : Tendsto f l (𝓝 0)) (hbound : ∀ x, |g x| ≤ 1) :
    Tendsto (fun x => f x * g x) l (𝓝 0) := by
  apply squeeze_zero_norm (a := fun x => ‖f x‖)
  · intro x
    rw [norm_mul, Real.norm_eq_abs (g x)]
    exact (mul_le_mul_of_nonneg_left (hbound x) (norm_nonneg _)).trans_eq (mul_one _)
  · simpa only [norm_zero] using hf.norm

private theorem phi_atTop {A : ℝ} (hA : 0 < A) :
    Tendsto (phi A) atTop (𝓝 0) := by
  have H := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (0 : ℝ) A hA
  have h := H.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2))
  change Tendsto (fun x : ℝ => Real.exp (-A * x ^ (3 / 2 : ℝ))) atTop (𝓝 0)
  simpa only [Function.comp_apply, Function.comp_def, Real.rpow_zero, one_mul] using h

private theorem phi₁_atTop {A : ℝ} (hA : 0 < A) :
    Tendsto (phi₁ A) atTop (𝓝 0) := by
  have H := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 3 : ℝ) A hA
  have h := (H.comp (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 2))).const_mul (-(3 / 2 * A))
  simp only [mul_zero] at h
  refine h.congr' ((eventually_ge_atTop (0 : ℝ)).mono (fun y hy => ?_))
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul hy, show (3 / 2 : ℝ) * (1 / 3) = 1 / 2 by norm_num]
  rfl

private theorem phi_atZero (A : ℝ) : Tendsto (phi A) (𝓝[>] 0) (𝓝 1) := by
  have H : ContinuousAt (phi A) 0 := by unfold phi; fun_prop (disch := norm_num)
  simpa [phi, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)] using H.tendsto.mono_left nhdsWithin_le_nhds

private theorem phi₁_atZero (A : ℝ) : Tendsto (phi₁ A) (𝓝[>] 0) (𝓝 0) := by
  have H := ((Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto
    |>.mono_left nhdsWithin_le_nhds).mul (phi_atZero A)
  change Tendsto (fun x : ℝ => -(3 / 2 * A) * (x ^ (1 / 2 : ℝ) * phi A x)) (𝓝[>] 0) (𝓝 0)
  simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
    H.const_mul (-(3 / 2 * A))

/-- Two integrations by parts give a uniform quadratic decay bound for the limiting density. -/
private theorem cosine_decay {A : ℝ} (hA : 0 < A) (x : ℝ) :
    x ^ 2 * |∫ y : ℝ in Ioi 0, phi A y * Real.cos (x * y)| ≤
      ∫ y : ℝ in Ioi 0, |phi₂ A y| := by
  let C : ℝ → ℝ := fun y => Real.cos (x * y)
  let S : ℝ → ℝ := fun y => Real.sin (x * y)
  have hC : Continuous C := by unfold C; fun_prop
  have hS : Continuous S := by unfold S; fun_prop
  have hCB (y : ℝ) : |C y| ≤ 1 := Real.abs_cos_le_one _
  have hSB (y : ℝ) : |S y| ≤ 1 := Real.abs_sin_le_one _
  have dC (y : ℝ) : HasDerivAt C (-x * S y) y := by
    have h := ((hasDerivAt_id y).const_mul x).cos
    simpa [C, S, mul_comm] using h
  have dS (y : ℝ) : HasDerivAt S (x * C y) y := by
    have h := ((hasDerivAt_id y).const_mul x).sin
    simpa [C, S, mul_comm] using h
  have iC := mul_bounded_integrable (phi_integrable hA) hC hCB
  have iS := mul_bounded_integrable (phi₁_integrable hA) hS hSB
  have i2 := mul_bounded_integrable (phi₂_integrable hA) hC hCB
  have ia : IntegrableOn (phi A * (fun y => x * C y)) (Ioi (0 : ℝ)) := by
    change Integrable (fun y => phi A y * (x * C y)) (volume.restrict (Ioi (0 : ℝ)))
    simpa only [mul_left_comm] using iC.const_mul x
  have ib : IntegrableOn (phi₁ A * (fun y => -x * S y)) (Ioi (0 : ℝ)) := by
    change Integrable (fun y => phi₁ A y * (-x * S y)) (volume.restrict (Ioi (0 : ℝ)))
    simpa only [mul_left_comm] using iS.const_mul (-x)
  have b0 : Tendsto (phi A * S) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto S (𝓝[>] 0) (𝓝 0) := by
      have H : ContinuousAt S 0 := hS.continuousAt
      simpa [S] using H.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    change Tendsto (fun y => phi A y * S y) (𝓝[>] 0) (𝓝 0)
    simpa only [mul_zero] using (phi_atZero A).mul h
  have bInf : Tendsto (phi A * S) atTop (𝓝 0) :=
    mul_bounded_tendsto_zero (phi_atTop hA) hSB
  have b₁0 : Tendsto (phi₁ A * C) (𝓝[>] 0) (𝓝 0) :=
    mul_bounded_tendsto_zero (phi₁_atZero A) hCB
  have b₁Inf : Tendsto (phi₁ A * C) atTop (𝓝 0) :=
    mul_bounded_tendsto_zero (phi₁_atTop hA) hCB
  have e₁ := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun y hy => phi_deriv A (show 0 < y from hy)) (fun y _ => dS y) ia iS b0 bInf
  have e₂ := integral_Ioi_mul_deriv_eq_deriv_mul
    (fun y hy => phi₁_deriv A (show 0 < y from hy)) (fun y _ => dC y) ib i2 b₁0 b₁Inf
  simp only [sub_self, zero_sub] at e₁ e₂
  simp_rw [mul_left_comm (phi A _), integral_const_mul] at e₁
  simp_rw [mul_left_comm (phi₁ A _), integral_const_mul] at e₂
  have h := congrArg (fun t : ℝ => x * t) e₁
  have e : x ^ 2 * (∫ y : ℝ in Ioi 0, phi A y * C y) =
      -(∫ y : ℝ in Ioi 0, phi₂ A y * C y) := by
    linear_combination h + e₂
  change x ^ 2 * |∫ y : ℝ in Ioi 0, phi A y * C y| ≤ _
  rw [← abs_of_nonneg (sq_nonneg x), ← abs_mul, e, abs_neg]
  refine (norm_integral_le_integral_norm
    (μ := volume.restrict (Ioi (0 : ℝ))) (fun y : ℝ => phi₂ A y * C y)).trans ?_
  refine integral_mono_ae i2.norm (phi₂_integrable hA).norm (ae_of_all _ fun y => ?_)
  change ‖phi₂ A y * C y‖ ≤ ‖phi₂ A y‖
  rw [norm_mul, Real.norm_eq_abs (C y)]
  exact (mul_le_mul_of_nonneg_left (hCB y) (norm_nonneg _)).trans_eq (mul_one _)

private theorem density_decay {A : ℝ} (hA : 0 < A) (ν : ProbabilityMeasure ℝ)
    (hν : ∀ t : ℝ, charFun (ν : Measure ℝ) t = Complex.exp (↑(-(A * |t| ^ (3 / 2 : ℝ))) : ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ≥ (1 : ℝ), x ^ (3 / 2 : ℝ) * |stableDensity ν x| ≤ C := by
  let M := Real.pi⁻¹ * ∫ y : ℝ in Ioi 0, |phi₂ A y|
  have hM : 0 ≤ M :=
    mul_nonneg (inv_nonneg.mpr Real.pi_pos.le) (integral_nonneg (fun y => abs_nonneg _))
  refine ⟨M, hM, fun x hx => ?_⟩
  let f : ℝ → ℝ := fun y => phi A |y| * Real.cos (x * y)
  have he : stableDensity ν x = (2 * Real.pi)⁻¹ * ∫ y : ℝ, f y := by
    unfold stableDensity
    congr 1
    apply integral_congr_ae
    exact ae_of_all _ (fun y => by
      change (charFun (ν : Measure ℝ) y * Complex.exp (↑(-y * x) * Complex.I)).re = f y
      rw [hν, ← Complex.ofReal_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re,
        show -y * x = -(x * y) by ring, Real.cos_neg]
      simp only [f, phi, neg_mul])
  rw [he]
  by_cases hi : Integrable f
  · have hF : (∫ y : ℝ, f y) = 2 * ∫ y : ℝ in Ioi 0, phi A y * Real.cos (x * y) := by
      have hE : Function.Even f := by intro y; simp [f, mul_neg, Real.cos_neg]
      have hEq : (∫ y : ℝ in Iic (0 : ℝ), f y) = ∫ y : ℝ in Ioi 0, f y := by
        have H := (integral_comp_neg_Ioi 0 f).symm
        rw [neg_zero, show (fun y => f (-y)) = f from funext hE] at H
        exact H
      rw [← integral_add_compl measurableSet_Ioi hi, compl_Ioi, hEq, ← two_mul]
      congr 1
      exact setIntegral_congr_fun measurableSet_Ioi (fun y hy => by simp [f, abs_of_pos (show 0 < y from hy)])
    rw [hF, show (2 * Real.pi)⁻¹ * (2 * ∫ y : ℝ in Ioi 0, phi A y * Real.cos (x * y)) =
        Real.pi⁻¹ * (∫ y : ℝ in Ioi 0, phi A y * Real.cos (x * y)) by field_simp [Real.pi_ne_zero]]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr Real.pi_pos.le)]
    have hp : x ^ (3 / 2 : ℝ) ≤ x ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
    calc
      _ ≤ x ^ 2 * (Real.pi⁻¹ * |∫ y : ℝ in Ioi 0, phi A y * Real.cos (x * y)|) :=
        mul_le_mul_of_nonneg_right hp (by positivity)
      _ = Real.pi⁻¹ * (x ^ 2 * |∫ y : ℝ in Ioi 0, phi A y * Real.cos (x * y)|) := by ring
      _ ≤ M := mul_le_mul_of_nonneg_left (cosine_decay hA x) (inv_nonneg.mpr Real.pi_pos.le)
  · simp only [integral_undef hi, mul_zero, abs_zero]
    exact hM

/-- One summand at the large atom and all others at zero already give the needed lower bound. -/
private theorem one_large_summand (n : ℕ) (k : ℤ) :
    ((witness : Measure ℤ).real {0}) ^ n * (witness : Measure ℤ).real {k} ≤
      (sumLaw witness (n + 1) : Measure ℤ).real {k} := by
  let v : Fin (n + 1) → ℤ := fun i => if i = 0 then k else 0
  let G : (Fin (n + 1) → ℤ) → ℤ := fun x => ∑ i, x i
  let μ : Measure (Fin (n + 1) → ℤ) := Measure.pi (fun _ => (witness : Measure ℤ))
  have hG : G v = k := by simp [G, v]
  have hsub : {v} ⊆ G ⁻¹' {k} := by
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    exact hx.symm ▸ hG
  change _ ≤ (Measure.map G μ).real {k}
  have hmono : μ.real {v} ≤ (Measure.map G μ).real {k} := by
    change (μ {v}).toReal ≤ (Measure.map G μ {k}).toReal
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    exact measureReal_mono hsub
  refine le_trans (le_of_eq ?_) hmono
  change _ = (Measure.pi (fun _ : Fin (n + 1) => (witness : Measure ℤ)) {v}).toReal
  rw [Measure.pi_singleton, Finset.prod_eq_mul_prod_sdiff_singleton 0 _ (by simp)]
  rw [show v 0 = k by simp [v]]
  have hc : ((Finset.univ : Finset (Fin (n + 1))) \ {0}).card = n := by
    simp [Finset.card_sdiff_of_subset (Finset.subset_univ ({0} : Finset (Fin (n + 1))))]
  have hprod : ∏ i ∈ (Finset.univ : Finset (Fin (n + 1))) \ {0},
      (witness : Measure ℤ) {v i} = (witness : Measure ℤ) {0} ^ n := by
    calc
      _ = ∏ _i ∈ (Finset.univ : Finset (Fin (n + 1))) \ {0}, (witness : Measure ℤ) {0} := by
        apply Finset.prod_congr rfl
        intro i hi
        have hi0 : i ≠ 0 := by
          simpa only [Finset.mem_singleton] using (Finset.mem_sdiff.mp hi).2
        simp [v, hi0]
      _ = _ := by rw [Finset.prod_const, hc]
  rw [hprod, ENNReal.toReal_mul, ENNReal.toReal_pow]
  simp only [measureReal_def, mul_comm]

private theorem lattice_tendsto : Tendsto (fun j : ℕ => (lattice j : ℝ)) atTop atTop := by
  have hex : Tendsto (fun j : ℕ => (j + 2) ^ 2) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro j
    dsimp
    calc
      j ≤ j + 2 := by omega
      _ ≤ (j + 2) ^ 2 := by
        have hp : 1 ≤ j + 2 := by omega
        simpa only [pow_two] using Nat.le_mul_of_pos_right (j + 2) (by omega : 0 < j + 2)
  have H := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp hex
  refine H.congr (fun j => ?_)
  simp only [Function.comp_apply, lattice, Nat.cast_pow, Nat.cast_ofNat]

private theorem cannot_converge (ν : ProbabilityMeasure ℝ)
    (hν : ∀ t : ℝ, charFun (ν : Measure ℝ) t = Complex.exp (↑(-(scale * |t| ^ (3 / 2 : ℝ))) : ℂ)) :
    ¬ (∀ᶠ n in atTop, ∀ k : ℤ, max 1 (|(k : ℝ)| ^ (3 / 2 : ℝ) / (B n) ^ (3 / 2 : ℝ)) *
      |B n * (sumLaw witness n : Measure ℤ).real {k} - stableDensity ν ((k : ℝ) / B n)| ≤ 1) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let n := N + 1
  have hpos := B_pos n
  obtain ⟨C, _, hC⟩ := density_decay scale_pos ν hν
  let W : ℝ := ((witness : Measure ℤ).real {0}) ^ N * B n / (B n) ^ (3 / 2 : ℝ)
  have hW : 0 < W := by dsimp only [W]; have h0 := witness_zero; positivity
  have hG := atoms_grow.const_mul_atTop hW
  obtain ⟨j, hj, hj'⟩ :=
    ((lattice_tendsto.eventually_ge_atTop (B n)).and (hG.eventually_gt_atTop (1 + C))).exists
  let k : ℤ := lattice j
  have hkR : (k : ℝ) = lattice j := by simp [k]
  have hk : 0 < (k : ℝ) := by rw [hkR]; exact hpos.trans_le hj
  let x := (k : ℝ) / B n
  have hx : 1 ≤ x := (le_div_iff₀ hpos).mpr (by rw [one_mul, hkR]; exact hj)
  let r := x ^ (3 / 2 : ℝ)
  have hr : 0 ≤ r := Real.rpow_nonneg (by linarith) _
  have hr_eq : r = |(k : ℝ)| ^ (3 / 2 : ℝ) / (B n) ^ (3 / 2 : ℝ) := by
    dsimp [r, x]
    rw [abs_of_pos hk, Real.div_rpow hk.le hpos.le]
  have hsmall := hN n (by dsimp [n]; omega) k
  rw [← hr_eq] at hsmall
  have herror :
      r * (B n * (sumLaw witness n : Measure ℤ).real {k} - stableDensity ν x) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) hr).trans ?_
    exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)).trans hsmall
  have hdens : r * stableDensity ν x ≤ C :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) hr).trans (hC x hx)
  have hsum := one_large_summand N k
  have hb : W * ((lattice j : ℝ) ^ (3 / 2 : ℝ) * (witness : Measure ℤ).real {(lattice j : ℤ)}) ≤
      r * (B n * (sumLaw witness n : Measure ℤ).real {k}) := by
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hpos.le) hr)
    rw [hr_eq, abs_of_pos hk, hkR]
    dsimp only [W, k]
    ring
  have hsum' : r * (B n * (sumLaw witness n : Measure ℤ).real {k}) ≤ 1 + C := by
    rw [mul_sub] at herror
    linarith only [herror, hdens]
  exact (not_lt_of_ge (hb.trans hsum')) hj'

end OMA.P_mo_52945

open OMA.S_mo_52945 OMA.P_mo_52945 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_52945.main) := by
  intro h
  obtain ⟨ν, hν, hlim⟩ := stable_limit
  have hs : StableLaw (3 / 2) ν := by
    refine ⟨scale, 0, 0, scale_pos, by norm_num, fun t => ?_⟩
    simpa only [zero_mul, mul_zero, add_zero, Complex.ofReal_zero] using hν t
  exact cannot_converge ν hν
    (h (3 / 2) witness B ν (by norm_num) (by norm_num) witness_integrable
      witness_center witness_aperiodic B_pos hs hlim 1 zero_lt_one)
