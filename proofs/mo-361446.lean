import OMAStatements.S_mo_361446
import Mathlib
open MeasureTheory Set OMA.S_mo_361446
open scoped ENNReal
 theorem OMA.solution : type_of% @OMA.S_mo_361446.main := by
  intro n hn C hb hc hi hcl
  have hm := hcl.measurableSet
  have hf : volume C ≠ ⊤ := hb.measure_lt_top.ne
  have hp : volume C ≠ 0 := ne_of_gt (lt_of_lt_of_le (IsOpen.measure_pos volume isOpen_interior hi) (measure_mono interior_subset))
  let D := Metric.closedBall (0 : E n) 1
  have hD : omega n ≠ ⊤ := Metric.isBounded_closedBall.measure_lt_top.ne
  have hP : omega n ≠ 0 := ne_of_gt (lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : E n) (by norm_num : (0:ℝ)<1)) (measure_mono Metric.ball_subset_closedBall))
  have hvol (x : E n) : volume (C ∩ ((x + ·) '' C)) = ∫⁻ y in C, C.indicator (fun _ => (1:ℝ≥0∞)) (y-x) := by
    have he : C ∩ ((x + ·) '' C) = C ∩ ((fun y => y-x) ⁻¹' C) := by ext y; simp [sub_eq_neg_add, add_comm x, Set.mem_image]; simp [add_comm] 
    let S := (fun y : E n => y-x) ⁻¹' C
    have hs : MeasurableSet S := hm.preimage (measurable_id.sub_const x)
    have hi' (y : E n) : C.indicator (fun _ => (1:ℝ≥0∞)) (y-x) = S.indicator 1 y := by
      by_cases h : y-x ∈ C <;> simp [S, Set.indicator, h]
    simp_rw [hi']; rw [lintegral_indicator_one hs, Measure.restrict_apply hs, he, inter_comm]
  have hmeas : Measurable (fun p : E n × E n => C.indicator (fun _ => (1:ℝ≥0∞)) (p.2-p.1)) := (measurable_const.indicator hm).comp (measurable_snd.sub measurable_fst)
  have hall : (∫⁻ x, volume (C ∩ ((x + ·) '' C))) = volume C * volume C := by
    simp_rw [hvol]
    rw [lintegral_lintegral_swap]
    · have hh (y : E n) : (∫⁻ x, C.indicator (fun _ => (1:ℝ≥0∞)) (y-x)) = volume C := by
        have hz := MeasurePreserving.add_left (volume : Measure (E n)) y (Measure.measurePreserving_neg volume)
        simpa only [sub_eq_add_neg] using (hz.lintegral_comp (measurable_const.indicator hm : Measurable (C.indicator (fun _ => (1:ℝ≥0∞))))).trans (lintegral_indicator_one hm)
      simp_rw [hh]; simp
    · exact hmeas.aemeasurable
  unfold tau
  apply le_min
  · calc
      _ ≤ (∫⁻ _x in D, (1:ℝ≥0∞)) / omega n := by gcongr with x; exact (ENNReal.div_le_iff hp hf).2 (by simpa using measure_mono (inter_subset_left : C ∩ ((x + ·) '' C) ⊆ C))
      _ = 1 := by simpa [D, omega] using ENNReal.div_self hP hD
  · gcongr
    calc
      _ ≤ ∫⁻ x, volume (C ∩ ((x + ·) '' C)) / volume C := by
        exact lintegral_mono' Measure.restrict_le_self (fun _ => le_rfl) 
      _ = volume C := by simp_rw [div_eq_mul_inv]; rw [lintegral_mul_const' (volume C)⁻¹ _ (by simp [hp]), hall, mul_assoc, ENNReal.mul_inv_cancel hp hf, mul_one]
