import OMAStatements.S_mo_450451

/-! An atom at zero gives a uniform lower bound on averages at nearby positive points. -/

open MeasureTheory Set OMA.S_mo_450451
open scoped ENNReal NNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450451.main) := by
  intro h
  let μ : Measure ℝ := Measure.dirac 0 + volume.restrict (Icc 0 1)
  have hu : μ univ = 2 := by
    simp [μ, Measure.add_apply, Measure.restrict_apply, Real.volume_Icc, one_add_one_eq_two]
  have hm : IsFiniteMeasure μ := ⟨by rw [hu]; finiteness⟩
  obtain ⟨δ, hδ, lim⟩ := h μ hm (1 / 2) (by norm_num)
  let r := min (δ / 2) 1
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  have hrδ : r < δ := (min_le_left _ _).trans_lt (by linarith)
  let S := Ioo 0 r
  let a := r.toNNReal
  let f : ℝ → ℝ≥0 := S.indicator (fun _ ↦ a⁻¹)
  let g : ℝ → ℝ≥0 := ({0} : Set ℝ).indicator (fun _ ↦ 1)
  have hs : MeasurableSet S := measurableSet_Ioo
  have hf : Measurable f := measurable_const.indicator hs
  have hg : Measurable g := measurable_const.indicator (measurableSet_singleton _)
  have ha : a ≠ 0 := by dsimp [a]; positivity
  have sub : S ⊆ Icc 0 1 :=
    fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans (min_le_right _ _)⟩
  have hS : μ S = (a : ℝ≥0∞) := by
    dsimp only [μ]
    rw [Measure.add_apply, Measure.dirac_apply' _ hs,
      Measure.restrict_apply hs, inter_eq_left.mpr sub]
    simp [S, a, Real.volume_Ioo]
    rfl
  have h0 : μ {0} = 1 := by
    simp [μ, Measure.add_apply, Measure.dirac_apply']
  have hc : (fun x ↦ (g x : ℝ≥0∞)) = ({0} : Set ℝ).indicator (fun _ ↦ 1) := by
    ext x
    by_cases hx : x = 0 <;> simp [g, hx]
  have hf1 : (∫⁻ x, (f x : ℝ≥0∞) ∂μ) = 1 := by
    have eq : (fun x ↦ (f x : ℝ≥0∞)) = S.indicator (fun _ ↦ (a : ℝ≥0∞)⁻¹) := by
      ext x
      by_cases hx : x ∈ S <;> simp [f, hx, ENNReal.coe_inv ha]
    rw [eq, lintegral_indicator_const hs, hS, ENNReal.inv_mul_cancel (by exact_mod_cast ha) (by finiteness)]
  have zeroProd (x : ℝ) : (f x : ℝ≥0∞) * (g x : ℝ≥0∞) = 0 := by
    by_cases hx : x = 0 <;> simp [f, g, S, hx]
  have avg (x : ℝ) : centeredAverage μ r g x =
      μ ({0} ∩ Icc (x - r) (x + r)) / μ (Icc (x - r) (x + r)) := by
    rw [centeredAverage, hc, lintegral_indicator_const (measurableSet_singleton _),
      Measure.restrict_apply (measurableSet_singleton _), one_mul]
  have upper (x : ℝ) : centeredAverage μ r g x ≤ 1 := by
    rw [avg]
    exact (ENNReal.div_le_div_right (measure_mono inter_subset_right) _).trans ENNReal.div_self_le_one
  have lower (x : ℝ) (hx : x ∈ S) : (1 / 2 : ℝ≥0∞) ≤ centeredAverage μ r g x := by
    have hit : ({0} : Set ℝ) ⊆ Icc (x - r) (x + r) := by
      simpa using (show x - r ≤ 0 ∧ 0 ≤ x + r from ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    rw [avg, inter_eq_left.mpr hit, h0]
    exact ENNReal.div_le_div le_rfl ((measure_mono (subset_univ _)).trans_eq hu)
  let L := ∫⁻ x, (f x : ℝ≥0∞) * centeredAverage μ r g x ∂μ
  have hL : L ≤ 1 := by
    rw [← hf1]
    exact lintegral_mono fun x ↦ mul_le_of_le_one_right' (upper x)
  have hge : (1 / 2 : ℝ≥0∞) ≤ L := by
    calc
      _ = ∫⁻ x, (f x : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ∂μ := by
        rw [lintegral_mul_const _ hf.coe_nnreal_ennreal, hf1, one_mul]
      _ ≤ L := lintegral_mono fun x ↦ by
        by_cases hx : x ∈ S
        · gcongr
          exact lower x hx
        · simp [f, hx]
  have realLower := ENNReal.toReal_mono (ne_of_lt (hL.trans_lt ENNReal.one_lt_top)) hge
  have result := lim r hr hrδ f g hf hg hf1.le (fun x ↦ by
    by_cases hx : x = 0 <;> simp [g, hx])
  simp only [zeroProd, lintegral_zero, ENNReal.toReal_zero, sub_zero] at result
  change |L.toReal| < 1 / 2 at result
  norm_num [ENNReal.toReal_div] at realLower
  linarith [le_abs_self L.toReal]
