import OMAStatements.S_mo_496651
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_496651.main := by
  rintro ⟨g, hg, hEq⟩
  let μ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  change MemLp g (2 : ENNReal) μ at hg
  have hg_int : Integrable g μ := hg.integrable (by norm_num)
  have hg_sq : Integrable (fun x => g x ^ 2) μ := hg.integrable_sq
  have hgOn : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume := by
    change Integrable g μ
    exact hg_int
  have hg_sqOn : IntegrableOn (fun x => g x ^ 2) (Set.Icc (0 : ℝ) 1) volume := by
    change Integrable (fun x => g x ^ 2) μ
    exact hg_sq
  have hsubset (t : ℝ) (ht : 0 ≤ t) :
      Set.Ioc t 1 ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨ht.trans hx.1.le, hx.2⟩
  have hmin_int (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      IntegrableOn (fun x => min x t * g x) (Set.Icc (0 : ℝ) 1) volume := by
    change Integrable (fun x => min x t * g x) μ
    have hk_meas : Measurable (fun x : ℝ => min (max x 0) t) :=
      (measurable_id.max measurable_const).min measurable_const
    have hk_bound : ∀ x, ‖min (max x 0) t‖ ≤ (1 : ℝ) := by
      intro x
      have hnonneg : 0 ≤ min (max x 0) t :=
        le_min (le_max_right _ _) ht.1
      rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact (min_le_right _ _).trans ht.2
    have hkint : Integrable (fun x => min (max x 0) t * g x) μ := by
      refine Integrable.mono' hg_int.norm
        (hk_meas.aestronglyMeasurable.mul hg_int.aestronglyMeasurable) ?_
      filter_upwards with x
      calc
        ‖min (max x 0) t * g x‖ = ‖min (max x 0) t‖ * ‖g x‖ := norm_mul _ _
        _ ≤ 1 * ‖g x‖ :=
          mul_le_mul_of_nonneg_right (hk_bound x) (norm_nonneg _)
        _ = ‖g x‖ := one_mul _
    refine hkint.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
    simp [max_eq_left hx.1, mul_comm]
  have hH_int (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      IntegrableOn (fun x => min x 1 * g x - min x t * g x)
        (Set.Icc (0 : ℝ) 1) volume :=
    (hmin_int 1 (by norm_num)).sub (hmin_int t ht)
  have htail_int (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      IntegrableOn (fun x => (x - t) * g x) (Set.Ioc t 1) volume := by
    have h := (hH_int t ht).mono_set (hsubset t ht.1)
    refine h.congr ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
    rw [min_eq_left hx.2, min_eq_right hx.1.le]
    ring
  have htail (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∫ x in Set.Ioc t 1, (x - t) * g x ∂volume = 1 - t := by
    have hdiff :
        ∫ x in Set.Icc (0 : ℝ) 1,
            (min x 1 * g x - min x t * g x) ∂volume = 1 - t := by
      rw [integral_sub (hmin_int 1 (by norm_num)) (hmin_int t ht),
        hEq 1 (by norm_num), hEq t ht]
    have hind :
        (Set.Icc (0 : ℝ) 1).indicator
            (fun x => min x 1 * g x - min x t * g x) =
          (Set.Ioc t 1).indicator (fun x => (x - t) * g x) := by
      funext x
      by_cases hxI : x ∈ Set.Icc (0 : ℝ) 1
      · by_cases hxT : x ∈ Set.Ioc t 1
        · rw [Set.indicator_of_mem hxI, Set.indicator_of_mem hxT,
            min_eq_left hxI.2, min_eq_right hxT.1.le]
          ring
        · have hxt : x ≤ t := le_of_not_gt fun htx => hxT ⟨htx, hxI.2⟩
          rw [Set.indicator_of_mem hxI, Set.indicator_of_notMem hxT,
            min_eq_left hxI.2, min_eq_left hxt]
          ring
      · have hxT : x ∉ Set.Ioc t 1 := fun hx => hxI (hsubset t ht.1 hx)
        rw [Set.indicator_of_notMem hxI, Set.indicator_of_notMem hxT]
    calc
      ∫ x in Set.Ioc t 1, (x - t) * g x ∂volume =
          ∫ x, (Set.Ioc t 1).indicator (fun x => (x - t) * g x) x ∂volume :=
        (integral_indicator measurableSet_Ioc).symm
      _ = ∫ x, (Set.Icc (0 : ℝ) 1).indicator
            (fun x => min x 1 * g x - min x t * g x) x ∂volume := by
        rw [hind]
      _ = ∫ x in Set.Icc (0 : ℝ) 1,
            (min x 1 * g x - min x t * g x) ∂volume :=
        integral_indicator measurableSet_Icc
      _ = 1 - t := hdiff
  have hlower (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (ht1 : t < 1) :
      1 ≤ ∫ x in Set.Ioc t 1, ‖g x‖ ∂volume := by
    have hgTail : IntegrableOn g (Set.Ioc t 1) volume :=
      hgOn.mono_set (hsubset t ht.1)
    have hmul := htail_int t ht
    have hle :
        ∫ x in Set.Ioc t 1, ‖(x - t) * g x‖ ∂volume ≤
          ∫ x in Set.Ioc t 1, (1 - t) * ‖g x‖ ∂volume := by
      refine integral_mono_ae hmul.norm (hgTail.norm.const_mul (1 - t)) ?_
      filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with x hx
      calc
        ‖(x - t) * g x‖ = (x - t) * ‖g x‖ := by
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1.le)]
        _ ≤ (1 - t) * ‖g x‖ :=
          mul_le_mul_of_nonneg_right (by linarith [hx.2]) (norm_nonneg _)
    have hbound :
        1 - t ≤ (1 - t) * ∫ x in Set.Ioc t 1, ‖g x‖ ∂volume := by
      calc
        1 - t = ∫ x in Set.Ioc t 1, (x - t) * g x ∂volume := (htail t ht).symm
        _ ≤ ‖∫ x in Set.Ioc t 1, (x - t) * g x ∂volume‖ := by
          rw [Real.norm_eq_abs]
          exact le_abs_self _
        _ ≤ ∫ x in Set.Ioc t 1, ‖(x - t) * g x‖ ∂volume :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ x in Set.Ioc t 1, (1 - t) * ‖g x‖ ∂volume := hle
        _ = (1 - t) * ∫ x in Set.Ioc t 1, ‖g x‖ ∂volume := by
          rw [integral_const_mul]
    have hδ : 0 < 1 - t := sub_pos.mpr ht1
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using hbound) hδ
  let C : ℝ := ∫ x in Set.Icc (0 : ℝ) 1, g x ^ 2 ∂volume
  have hC : 0 ≤ C := by
    dsimp [C]
    exact integral_nonneg fun x => sq_nonneg (g x)
  let d : ℝ := C + 1
  have hd : 0 < d := by
    dsimp [d]
    linarith
  let t : ℝ := C / d
  have ht0 : 0 ≤ t := div_nonneg hC hd.le
  have ht1 : t < 1 := by
    change C / d < 1
    apply (div_lt_one hd).2
    dsimp [d]
    linarith
  have ht_mem : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0, ht1.le⟩
  have hI := hlower t ht_mem ht1
  have hgTail : IntegrableOn g (Set.Ioc t 1) volume :=
    hgOn.mono_set (hsubset t ht0)
  have hgSqTail : IntegrableOn (fun x => g x ^ 2) (Set.Ioc t 1) volume :=
    hg_sqOn.mono_set (hsubset t ht0)
  have hCtail : ∫ x in Set.Ioc t 1, g x ^ 2 ∂volume ≤ C := by
    dsimp [C]
    refine setIntegral_mono_set hg_sqOn (ae_of_all _ fun x => sq_nonneg (g x)) ?_
    exact ae_of_all _ fun x hx => hsubset t ht0 hx
  have hfin_tail : IsFiniteMeasure (volume.restrict (Set.Ioc t 1)) := by
    refine ⟨?_⟩
    simp [Real.volume_Ioc]
  have hconstInt : IntegrableOn (fun _ : ℝ => d) (Set.Ioc t 1) volume :=
    integrable_const d
  have hri : IntegrableOn (fun x => (d + g x ^ 2 / d) / 2)
      (Set.Ioc t 1) volume :=
    (hconstInt.add (hgSqTail.div_const d)).div_const 2
  have hy (x : ℝ) : ‖g x‖ ≤ (d + g x ^ 2 / d) / 2 := by
    rw [Real.norm_eq_abs]
    have hcancel : (g x ^ 2 / d) * d = g x ^ 2 := div_mul_cancel₀ _ hd.ne'
    have hsq : |g x| ^ 2 = g x ^ 2 := sq_abs _
    refine le_of_mul_le_mul_right ?_ (show 0 < 2 * d by positivity)
    nlinarith [sq_nonneg (d - |g x|)]
  have hYoung :
      ∫ x in Set.Ioc t 1, ‖g x‖ ∂volume ≤
        ∫ x in Set.Ioc t 1, (d + g x ^ 2 / d) / 2 ∂volume := by
    refine integral_mono_ae hgTail.norm hri ?_
    exact ae_of_all _ hy
  have hconst_eval : ∫ _x : ℝ in Set.Ioc t 1, d ∂volume = (1 - t) * d := by
    rw [integral_const]
    simp [Real.volume_Ioc, sub_nonneg.mpr ht1.le, mul_comm]
  have heval :
      ∫ x in Set.Ioc t 1, (d + g x ^ 2 / d) / 2 ∂volume =
        ((1 - t) * d + (∫ x in Set.Ioc t 1, g x ^ 2 ∂volume) / d) / 2 := by
    rw [integral_div, integral_add hconstInt (hgSqTail.div_const d),
      integral_div, hconst_eval]
  have hYoung2 :
      ∫ x in Set.Ioc t 1, ‖g x‖ ∂volume ≤ ((1 - t) * d + C / d) / 2 := by
    calc
      ∫ x in Set.Ioc t 1, ‖g x‖ ∂volume ≤
          ∫ x in Set.Ioc t 1, (d + g x ^ 2 / d) / 2 ∂volume := hYoung
      _ = ((1 - t) * d + (∫ x in Set.Ioc t 1, g x ^ 2 ∂volume) / d) / 2 := heval
      _ ≤ ((1 - t) * d + C / d) / 2 := by
        gcongr
  have htd : (1 - t) * d = 1 := by
    dsimp [t]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hd.ne']
    dsimp [d]
    ring
  have hCd : C / d < 1 := by
    apply (div_lt_one hd).2
    dsimp [d]
    linarith
  have hlt : ∫ x in Set.Ioc t 1, ‖g x‖ ∂volume < 1 := by
    calc
      ∫ x in Set.Ioc t 1, ‖g x‖ ∂volume ≤ ((1 - t) * d + C / d) / 2 := hYoung2
      _ = (1 + C / d) / 2 := by rw [htd]
      _ < 1 := by linarith
  linarith
