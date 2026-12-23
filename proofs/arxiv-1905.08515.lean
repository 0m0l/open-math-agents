import OMAStatements.S_arxiv_1905_08515

/-!
The two translated Gaussian tails compare to complementary half-lines of
one centered Gaussian. This retains the constant one in the bound for
absolute values in del Álamo and Munk, Proposition 2.
Credit: @Oceanswave
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal

private lemma shiftedTail (v : ℝ≥0) (hv : v ≠ 0) (b t : ℝ) (s : Set ℝ)
    (hs : MeasurableSet s) (h : ∀ x ∈ s, v * t^2 + (x-b)^2 ≤ x^2) :
    gaussianReal 0 v s ≤ ENNReal.ofReal (Real.exp (-t^2/2)) *
      gaussianReal 0 v ((fun x : ℝ => x + b) ⁻¹' s) := by
  have pos : 0 < (v:ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have shift : gaussianReal 0 v ((fun x : ℝ => x + b) ⁻¹' s) = gaussianReal b v s := by
    have meas : Measurable (fun x : ℝ => x + b) := by fun_prop
    rw [← Measure.map_apply (μ := gaussianReal 0 v) meas hs, gaussianReal_map_add_const, zero_add]
  rw [shift, gaussianReal_apply _ hv, gaussianReal_apply _ hv,
    ← lintegral_const_mul _ (measurable_gaussianPDF _ _)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  unfold gaussianPDF
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp only [gaussianPDFReal, sub_zero]
  rw [mul_left_comm (Real.exp _), ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have z := h x hx
  field_simp
  nlinarith

private lemma tail (v : ℝ≥0) (c t : ℝ) (hc : 0 < c) (ht : 0 ≤ t) (hv : (v:ℝ) ≤ c^2) :
    gaussianReal 0 v {x | c*t ≤ |x|} ≤ ENNReal.ofReal (Real.exp (-t^2/2)) := by
  by_cases ht0 : t = 0
  · subst t
    simp
  have ha : 0 < c*t := mul_pos hc (lt_of_le_of_ne ht (Ne.symm ht0))
  by_cases hz : v = 0
  · subst v
    rw [gaussianReal_zero_var, Measure.dirac_apply' _ (isClosed_le continuous_const continuous_abs).measurableSet]
    simp [not_le.mpr ha]
  let a := c*t
  have ha' : 0 ≤ a := ha.le
  have var : (v:ℝ)*t^2 ≤ a^2 := by
    simpa [a, mul_pow] using mul_le_mul_of_nonneg_right hv (sq_nonneg t)
  have L := shiftedTail v hz (-a) t (Iic (-a)) measurableSet_Iic (by
    intro x hx
    have hx' : x ≤ -a := hx
    nlinarith [mul_nonneg ha' (sub_nonneg.mpr hx')])
  have R := shiftedTail v hz a t (Ici a) measurableSet_Ici (by
    intro x hx
    have hx' : a ≤ x := hx
    nlinarith [mul_nonneg ha' (sub_nonneg.mpr hx')])
  have eL : (fun x : ℝ => x + -a) ⁻¹' Iic (-a) = Iic 0 := by ext x; simp
  have eR : (fun x : ℝ => x + a) ⁻¹' Ici a = Ici 0 := by ext x; simp
  rw [eL] at L
  rw [eR] at R
  let _ := nullSingletonClass_gaussianReal (μ := 0) hz
  have halves : gaussianReal 0 v (Iic 0) + gaussianReal 0 v (Ici 0) = 1 := by
    rw [measure_congr (Iio_ae_eq_Iic (μ := gaussianReal 0 v)).symm]
    simpa using (measure_add_measure_compl (μ := gaussianReal 0 v) (s := Iio (0:ℝ)) measurableSet_Iio)
  have union : {x : ℝ | c*t ≤ |x|} = Iic (-a) ∪ Ici a := by
    ext x
    change a ≤ |x| ↔ x ≤ -a ∨ a ≤ x
    rw [le_abs]
    constructor <;> rintro (h|h) <;> (first | (left; linarith) | (right; linarith))
  rw [union]
  exact (measure_union_le _ _).trans ((add_le_add L R).trans_eq (by rw [← mul_add, halves, mul_one]))

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_08515.main := by
  intro Ω X ι _ _ _ P _ ν u Z c t hc ht hu hZ law
  let s (i : ι) := {ω | c*t ≤ |Z i ω|}
  have h (i : ι) : P (s i) ≤ ENNReal.ofReal (Real.exp (-t^2/2)) := by
    have hm : MeasurableSet {x : ℝ | c*t ≤ |x|} := (isClosed_le continuous_const continuous_abs).measurableSet
    change P ((Z i) ⁻¹' {x : ℝ | c*t ≤ |x|}) ≤ _
    rw [← Measure.map_apply (hZ i) hm, law i]
    apply tail _ _ _ hc ht
    simpa using pow_le_pow_left₀ (norm_nonneg (u i)) (hu i) 2
  have e : {ω | ∃ i, c*t ≤ |Z i ω|} = ⋃ i, s i := by ext; simp [s]
  rw [e]
  exact (measure_iUnion_fintype_le P s).trans ((Finset.sum_le_sum fun i _ => h i).trans_eq (by simp))
