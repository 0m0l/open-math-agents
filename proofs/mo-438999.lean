import OMAStatements.S_mo_438999
import Mathlib
-- Credit: @pankajarm

namespace OMA.X210w2H

open MeasureTheory Set

theorem abs_log_mul_le (a b : ℝ) : |Real.log (a * b)| ≤ |Real.log a| + |Real.log b| := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  rw [Real.log_mul ha hb]
  exact abs_add_le _ _

theorem abs_log_prod_le {ι : Type} (s : Finset ι) (g : ι → ℝ) :
    |Real.log (∏ j ∈ s, g j)| ≤ ∑ j ∈ s, |Real.log (g j)| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (abs_log_mul_le _ _).trans (by linarith)

theorem log_intOn (a b : ℝ) : IntegrableOn (fun s : ℝ => |Real.log s|) (Icc a b) := by
  rcases le_or_gt a b with h | h
  · have := (intervalIntegrable_iff_integrableOn_Icc_of_le h).mp
      (intervalIntegral.intervalIntegrable_log' (a := a) (b := b))
    exact this.abs
  · rw [Set.Icc_eq_empty_of_lt h]; simp

theorem shift_bound (R M b : ℝ) (hR : 0 < R) (hb : |b| ≤ M) :
    IntegrableOn (fun t : ℝ => |Real.log (t - b)|) (Icc (-R) R) ∧
    ∫ t in Icc (-R) R, |Real.log (t - b)| ≤ ∫ s in Icc (-(R + M)) (R + M), |Real.log s| := by
  have hle : -R ≤ R := by linarith
  have hII : IntervalIntegrable (fun t : ℝ => |Real.log (t - b)|) volume (-R) R := by
    have h1 := ((intervalIntegral.intervalIntegrable_log' (a := -R - b) (b := R - b)).abs).comp_sub_right b
    simpa using h1
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hle).mp hII, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_comp_sub_right (fun s => |Real.log s|),
    intervalIntegral.integral_of_le (by linarith)]
  have hb' := abs_le.mp hb
  refine setIntegral_mono_set (log_intOn _ _) ?_ ?_
  · exact ae_of_all _ (fun x => abs_nonneg _)
  · have hsub : Ioc (-R - b) (R - b) ⊆ Icc (-(R + M)) (R + M) := by
      intro x hx
      simp only [mem_Ioc] at hx
      constructor <;> linarith [hx.1, hx.2]
    exact hsub.eventuallyLE

theorem log_norm_bound (R M t : ℝ) (a : ℂ) (ht : t ∈ Icc (-R) R)
    (ha : ‖a‖ ≤ M) (hne : t ≠ a.re) :
    |Real.log ‖(t : ℂ) - a‖| ≤ |Real.log (t - a.re)| + |Real.log (R + M)| := by
  have hy1 : |t - a.re| ≤ ‖(t : ℂ) - a‖ := by
    have := Complex.abs_re_le_norm ((t : ℂ) - a)
    simpa using this
  have hpos : 0 < |t - a.re| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hy0 : 0 < ‖(t : ℂ) - a‖ := lt_of_lt_of_le hpos hy1
  have hy2 : ‖(t : ℂ) - a‖ ≤ R + M := by
    have h1 := norm_sub_le (t : ℂ) a
    have h2 : ‖(t : ℂ)‖ ≤ R := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ⟨ht.1, ht.2⟩
    linarith
  rcases le_total 1 ‖(t : ℂ) - a‖ with h | h
  · rw [abs_of_nonneg (Real.log_nonneg h)]
    have := Real.log_le_log hy0 hy2
    linarith [le_abs_self (Real.log (R + M)), abs_nonneg (Real.log (t - a.re))]
  · rw [abs_of_nonpos (Real.log_nonpos hy0.le h)]
    have := Real.log_le_log hpos hy1
    rw [Real.log_abs] at this
    linarith [neg_le_abs (Real.log (t - a.re)), abs_nonneg (Real.log (R + M))]


theorem oneD (m d : ℕ) (R M c₁ c₂ : ℝ) (u : (Fin m → ℝ) × ℝ → ℂ)
    (α : Fin d → (Fin m → ℝ) → ℂ) (hR : 0 < R) (hc1 : 0 < c₁) (hu : Measurable u)
    (x' : Fin m → ℝ)
    (hub : ∀ t ∈ Icc (-R) R, c₁ ≤ ‖u (x', t)‖ ∧ ‖u (x', t)‖ ≤ c₂)
    (hαb : ∀ j, ‖α j x'‖ ≤ M) :
    IntegrableOn (fun t : ℝ => Real.log ‖u (x', t) * ∏ j : Fin d, ((t : ℂ) - α j x')‖)
      (Icc (-R) R) ∧
    ∫ t in Icc (-R) R, |Real.log ‖u (x', t) * ∏ j : Fin d, ((t : ℂ) - α j x')‖| ≤
      2 * R * max |Real.log c₁| |Real.log c₂| +
        d * ((∫ s in Icc (-(R + M)) (R + M), |Real.log s|) + 2 * R * |Real.log (R + M)|) := by
  set K := max |Real.log c₁| |Real.log c₂| with hKdef
  set L := |Real.log (R + M)| with hLdef
  set J := ∫ s in Icc (-(R + M)) (R + M), |Real.log s| with hJdef
  set F := fun t : ℝ => Real.log ‖u (x', t) * ∏ j : Fin d, ((t : ℂ) - α j x')‖ with hFdef
  have hb : ∀ j, |(α j x').re| ≤ M := fun j => (Complex.abs_re_le_norm _).trans (hαb j)
  let Bd := fun t : ℝ => K + ∑ j : Fin d, (|Real.log (t - (α j x').re)| + L)
  have hKi : IntegrableOn (fun _ : ℝ => K) (Icc (-R) R) := continuous_const.integrableOn_Icc
  have hLi : IntegrableOn (fun _ : ℝ => L) (Icc (-R) R) := continuous_const.integrableOn_Icc
  have hji : ∀ j : Fin d, IntegrableOn (fun t : ℝ => |Real.log (t - (α j x').re)| + L)
      (Icc (-R) R) := fun j => (shift_bound R M _ hR (hb j)).1.add hLi
  have hsi : IntegrableOn (fun t : ℝ => ∑ j : Fin d, (|Real.log (t - (α j x').re)| + L))
      (Icc (-R) R) := integrable_finsetSum _ (fun j _ => hji j)
  have hBi : IntegrableOn Bd (Icc (-R) R) := hKi.add hsi
  have hFm : Measurable F := by
    have h1 : Measurable (fun t : ℝ => u (x', t)) := hu.comp (measurable_const.prodMk measurable_id)
    have h2 : Measurable (fun t : ℝ => ∏ j : Fin d, ((t : ℂ) - α j x')) :=
      Finset.measurable_prod _ (fun j _ => Complex.measurable_ofReal.sub_const _)
    exact (h1.mul h2).norm.log
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), ∀ j : Fin d, t ≠ (α j x').re := by
    rw [ae_all_iff]
    intro j
    rw [ae_iff]
    simp only [ne_eq, not_not, Set.ofPred_eq_eq_singleton]
    exact measure_singleton _
  have hbound : ∀ᵐ t ∂(volume.restrict (Icc (-R) R)), ‖F t‖ ≤ Bd t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae] with t ht hne
    rw [Real.norm_eq_abs]
    simp only [F, Bd, norm_mul, norm_prod]
    refine (abs_log_mul_le _ _).trans (add_le_add ?_ ?_)
    · obtain ⟨h1, h2⟩ := hub t ht
      have l1 := Real.log_le_log hc1 h1
      have l2 := Real.log_le_log (hc1.trans_le h1) h2
      rw [abs_le]
      constructor
      · have := neg_abs_le (Real.log c₁)
        have := le_max_left |Real.log c₁| |Real.log c₂|
        linarith
      · have := le_abs_self (Real.log c₂)
        have := le_max_right |Real.log c₁| |Real.log c₂|
        linarith
    · refine (abs_log_prod_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      exact log_norm_bound R M t (α j x') ht (hαb j) (hne j)
  have hFi : IntegrableOn F (Icc (-R) R) :=
    Integrable.mono' hBi hFm.aestronglyMeasurable hbound
  refine ⟨hFi, ?_⟩
  have hvol : volume.real (Icc (-R) R) = 2 * R := by
    rw [Real.volume_real_Icc_of_le (by linarith)]; ring
  calc ∫ t in Icc (-R) R, |F t| ≤ ∫ t in Icc (-R) R, Bd t := by
        apply integral_mono_ae hFi.abs hBi
        filter_upwards [hbound] with t ht
        rw [Real.norm_eq_abs] at ht
        exact ht
    _ = 2 * R * K + ∑ j : Fin d,
          ((∫ t in Icc (-R) R, |Real.log (t - (α j x').re)|) + 2 * R * L) := by
        simp only [Bd]
        rw [integral_add hKi hsi, integral_finsetSum _ (fun j _ => hji j), setIntegral_const,
          hvol, smul_eq_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro j _
        rw [integral_add (shift_bound R M _ hR (hb j)).1 hLi, setIntegral_const, hvol, smul_eq_mul]
    _ ≤ 2 * R * K + ∑ _j : Fin d, (J + 2 * R * L) := by
        gcongr with j _
        exact (shift_bound R M _ hR (hb j)).2
    _ = 2 * R * K + d * (J + 2 * R * L) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end OMA.X210w2H

theorem OMA.solution : type_of% @OMA.S_mo_438999.main := by
  intro m d V R M c₁ c₂ f u α hV hVfin hR hM hc1 hu hα hub hαb hf
  set C := 2 * R * max |Real.log c₁| |Real.log c₂| +
        d * ((∫ s in Set.Icc (-(R + M)) (R + M), |Real.log s|) + 2 * R * |Real.log (R + M)|)
    with hCdef
  have hJ : 0 ≤ ∫ s in Set.Icc (-(R + M)) (R + M), |Real.log s| :=
    MeasureTheory.setIntegral_nonneg measurableSet_Icc (fun _ _ => abs_nonneg _)
  have hC : 0 ≤ C := by
    have h1 : 0 ≤ max |Real.log c₁| |Real.log c₂| := (abs_nonneg _).trans (le_max_left _ _)
    have h2 : 0 ≤ |Real.log (R + M)| := abs_nonneg _
    positivity
  let F := fun p : (Fin m → ℝ) × ℝ => Real.log ‖u p * ∏ j : Fin d, ((p.2 : ℂ) - α j p.1)‖
  have hEq : ∀ x' ∈ V, Set.EqOn (fun t : ℝ => Real.log ‖f (x', t)‖) (fun t => F (x', t))
      (Set.Icc (-R) R) := by
    intro x' hx t ht
    simp only [F]
    rw [hf (x', t) ⟨hx, ht⟩]
  have h1D : ∀ x' ∈ V, MeasureTheory.IntegrableOn (fun t : ℝ => F (x', t)) (Set.Icc (-R) R) ∧
      ∫ t in Set.Icc (-R) R, |F (x', t)| ≤ C := by
    intro x' hx
    exact OMA.X210w2H.oneD m d R M c₁ c₂ u α hR hc1 hu x'
      (fun t ht => hub (x', t) ⟨hx, ht⟩) (fun j => hαb j x' hx)
  refine ⟨⟨C, hC, fun x' hx => ⟨?_, ?_⟩⟩, ?_⟩
  · exact (h1D x' hx).1.congr_fun (hEq x' hx).symm measurableSet_Icc
  · rw [MeasureTheory.setIntegral_congr_fun measurableSet_Icc
      (fun t ht => congrArg abs (hEq x' hx ht))]
    exact (h1D x' hx).2
  · have hFm : Measurable F := by
      have h2 : Measurable (fun p : (Fin m → ℝ) × ℝ => ∏ j : Fin d, ((p.2 : ℂ) - α j p.1)) :=
        Finset.measurable_prod _ (fun j _ =>
          (Complex.measurable_ofReal.comp measurable_snd).sub ((hα j).comp measurable_fst))
      exact (hu.mul h2).norm.log
    have hset : MeasurableSet (V ×ˢ Set.Icc (-R) R) := hV.prod measurableSet_Icc
    refine MeasureTheory.IntegrableOn.congr_fun (f := F) ?_ (fun p hp => ?_) hset
    · show MeasureTheory.Integrable F (MeasureTheory.volume.restrict (V ×ˢ Set.Icc (-R) R))
      rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict]
      rw [MeasureTheory.integrable_prod_iff hFm.aestronglyMeasurable]
      constructor
      · filter_upwards [MeasureTheory.ae_restrict_mem hV] with x hx
        exact (h1D x hx).1
      · refine MeasureTheory.IntegrableOn.of_bound hVfin ?_ C ?_
        · exact (hFm.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
        · filter_upwards [MeasureTheory.ae_restrict_mem hV] with x hx
          rw [Real.norm_eq_abs, abs_of_nonneg (MeasureTheory.integral_nonneg
            (fun _ => norm_nonneg _))]
          simpa only [Real.norm_eq_abs] using (h1D x hx).2
    · show F p = Real.log ‖f p‖
      simp only [F]
      rw [hf p hp]
