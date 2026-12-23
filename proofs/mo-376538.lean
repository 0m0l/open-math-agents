import OMAStatements.S_mo_376538

namespace GaussianThreshold

open MeasureTheory ProbabilityTheory OMA.S_mo_376538
open scoped RealInnerProductSpace NNReal ENNReal

lemma integrable_exp_quadratic (a b c : ℝ) :
    Integrable (fun x : ℝ => Real.exp (a * x ^ 2 + b * x + c)) ↔ a < 0 := by
  constructor
  · intro h
    have hr := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable h
    have hs : Integrable (fun x : ℝ => Real.exp (a * x ^ 2 + b * x + c) +
        Real.exp (a * (-x) ^ 2 + b * (-x) + c)) := h.add hr
    have hh : Integrable (fun x : ℝ => Real.exp c * Real.exp (a * x ^ 2)) := by
      refine hs.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (by positivity), ← Real.exp_add]
      by_cases hx : 0 ≤ b * x
      · exact le_trans (Real.exp_le_exp.mpr (by linarith))
          (le_add_of_nonneg_right (Real.exp_nonneg _))
      · refine le_trans (Real.exp_le_exp.mpr ?_) (le_add_of_nonneg_left (Real.exp_nonneg _))
        rw [neg_sq, mul_neg]
        linarith
    have hbase := (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.exp_ne_zero c))
        (fun x : ℝ => Real.exp (a * x ^ 2))).mp hh
    have hpos : 0 < -a := integrable_exp_neg_mul_sq_iff.mp (by simpa using hbase)
    linarith
  · intro ha
    have hpos : 0 < -a := by linarith
    let r := b / (2 * a)
    have hr : 2 * a * r = b := by dsimp [r]; field_simp [ne_of_lt ha]
    have hbase := (integrable_exp_neg_mul_sq hpos).comp_add_right r
    have hscaled := hbase.const_mul (Real.exp (c - a * r ^ 2))
    convert hscaled using 1
    ext x
    rw [← Real.exp_add, neg_neg, Real.exp_eq_exp]
    linear_combination -x * hr

lemma integrable_exp_gaussian (m : ℝ) (v : ℝ≥0) (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * x ^ 2)) (gaussianReal m v) ↔
      2 * t * (v : ℝ) < 1 := by
  by_cases hv : v = 0
  · subst v
    rw [gaussianReal_zero_var]
    simp only [NNReal.coe_zero, mul_zero, zero_lt_one, iff_true]
    exact integrable_dirac (by simp)
  have hv' : 0 < (v : ℝ) := by positivity
  have hd : 0 < 2 * (v : ℝ) := by positivity
  have hs : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ≠ 0 := by positivity
  have hm : Measurable (gaussianPDF m v) := measurable_gaussianPDF m v
  rw [gaussianReal_of_var_ne_zero m hv,
    integrable_withDensity_iff_integrable_smul' hm (ae_of_all _ fun x => by
      exact ENNReal.ofReal_lt_top)]
  simp only [toReal_gaussianPDF, smul_eq_mul, gaussianPDFReal]
  have heq : (fun x : ℝ =>
      (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp (-(x - m)^2 / (2 * (v : ℝ))) * Real.exp (t * x^2)) =
      (fun x : ℝ => (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
        Real.exp ((t - (2 * (v : ℝ))⁻¹) * x^2 +
          (2 * m / (2 * (v : ℝ))) * x + (-(m^2 / (2 * (v : ℝ)))))) := by
    funext x
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [heq, integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hs)]
  rw [integrable_exp_quadratic, sub_lt_zero, ← one_div, lt_div_iff₀ hd]
  simp only [mul_comm, mul_left_comm]

lemma integrable_exp_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} (hY : HasGaussianLaw Y P) (t : ℝ) :
    Integrable (fun ω => Real.exp (t * Y ω ^ 2)) P ↔ 2 * t * Var[Y; P] < 1 := by
  change Integrable ((fun x : ℝ => Real.exp (t * x ^ 2)) ∘ Y) P ↔ _
  rw [← integrable_map_measure (g := fun x : ℝ => Real.exp (t * x ^ 2))
    (by fun_prop) hY.aemeasurable, hY.map_eq_gaussianReal, integrable_exp_gaussian,
    Real.coe_toNNReal _ (variance_nonneg _ _)]

lemma signedSum_eq_inner {n : ℕ} (s : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) :
    signedSum s x = ⟪(WithLp.toLp 2 (fun i : Fin n => signWeight (s i)) :
      EuclideanSpace ℝ (Fin n)), x⟫ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [signedSum, dotProduct, mul_comm]

lemma abs_signedSum_le {n : ℕ} (s : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) :
    |signedSum s x| ≤ absSum x := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i _
  cases s i <;> simp [signWeight]

lemma exists_signedSum_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ∃ s : Fin n → Bool, signedSum s x = absSum x := by
  classical
  refine ⟨fun i => decide (0 ≤ x i), Finset.sum_congr rfl fun i _ => ?_⟩
  by_cases h : 0 ≤ x i
  · simp [signWeight, h, abs_of_nonneg h]
  · simp [signWeight, h, abs_of_neg (lt_of_not_ge h)]

end GaussianThreshold

open MeasureTheory ProbabilityTheory OMA.S_mo_376538 GaussianThreshold

theorem OMA.solution : type_of% @OMA.S_mo_376538.main := by
  intro n Ω _ P X hX t ht
  have hs (s : Fin n → Bool) : HasGaussianLaw (fun ω => signedSum s (X ω)) P := by
    simpa only [signedSum_eq_inner, innerSL_apply_apply] using
      hX.map_fun (innerSL ℝ (WithLp.toLp 2 (fun i : Fin n => signWeight (s i)) :
        EuclideanSpace ℝ (Fin n)))
  simp_rw [← integrable_exp_law (hs _) t]
  have hm : AEStronglyMeasurable (fun ω => Real.exp (t * absSum (X ω) ^ 2)) P := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) =>
        Real.exp (t * absSum x ^ 2)) := by
      unfold absSum
      fun_prop
    exact (hcont.measurable.comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
  constructor
  · intro h s
    have hms : AEStronglyMeasurable (fun ω => Real.exp (t * signedSum s (X ω) ^ 2)) P := by
      exact ((by fun_prop : Measurable (fun x : ℝ => Real.exp (t * x ^ 2))).comp_aemeasurable
        (hs s).aemeasurable).aestronglyMeasurable
    refine h.mono' hms (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ ht.le
    rw [← sq_abs (signedSum s (X ω))]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_signedSum_le s (X ω)) _
  · intro h
    have hsum : Integrable (fun ω => ∑ s : Fin n → Bool,
        Real.exp (t * signedSum s (X ω)^2)) P :=
      integrable_finsetSum _ fun s _ => h s
    refine hsum.mono' hm (ae_of_all _ fun ω => ?_)
    obtain ⟨s, heq⟩ := exists_signedSum_eq (X ω)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← heq]
    exact Finset.single_le_sum (f := fun s : Fin n → Bool =>
      Real.exp (t * signedSum s (X ω)^2)) (fun i _ => Real.exp_nonneg _) (Finset.mem_univ s)
