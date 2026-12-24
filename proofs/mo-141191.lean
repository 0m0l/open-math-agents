import OMAStatements.S_mo_141191
import Mathlib
-- Credit: @pankajarm

open MeasureTheory ProbabilityTheory in
lemma OMA.std_real_eq : stdGaussian ℝ = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_stdGaussian, charFun_gaussianReal]
  have : ((|t|:ℝ):ℂ)^2 = (t:ℂ)^2 := by rw [← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
  simp [Real.norm_eq_abs, this, neg_div]

lemma OMA.int_r_exp : ∫ r in Set.Ioi (0:ℝ), r * Real.exp (-(1/2) * r ^ 2) = 1 := by
  have h := integral_mul_cexp_neg_mul_sq (b := (1/2 : ℂ)) (by norm_num)
  have h2 : (∫ r in Set.Ioi (0:ℝ), ((r * Real.exp (-(1/2) * r ^ 2) : ℝ) : ℂ)) = 1 := by
    norm_num at h; rw [← h]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    push_cast; ring_nf
  rw [integral_complex_ofReal] at h2
  exact_mod_cast h2

open MeasureTheory ProbabilityTheory in
lemma OMA.abs_gauss : ∫ x, |x| ∂(gaussianReal 0 1) = 2 / Real.sqrt (2 * Real.pi) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have : (fun x : ℝ => gaussianPDFReal 0 1 x • |x|) =
      fun x => (fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (y * Real.exp (-(1/2) * y ^ 2))) |x| := by
    ext x; simp [gaussianPDFReal, smul_eq_mul]; rw [← sq_abs x]; ring_nf
  rw [this, integral_comp_abs (f := fun y : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (y * Real.exp (-(1/2) * y ^ 2))), MeasureTheory.integral_const_mul, OMA.int_r_exp]
  ring

open MeasureTheory ProbabilityTheory in
lemma OMA.sSup_eq (g : ℝ) : sSup ((fun y : ℝ ↦ inner ℝ g y) '' Metric.closedBall 0 1) = |g| := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨if 0 ≤ g then 1 else -1, ?_, ?_⟩
    · split_ifs <;> simp
    · split_ifs with h
      · simp [abs_of_nonneg h]
      · simp [abs_of_neg (not_le.mp h)]
  · rintro _ ⟨y, hy, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hy
    simp only [inner]
    calc y * g ≤ |y * g| := le_abs_self _
      _ = |y| * |g| := abs_mul _ _
      _ ≤ 1 * |g| := by gcongr
      _ = |g| := one_mul _

open MeasureTheory ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141191.main) := by
  intro h
  have := h ℝ (Metric.closedBall 0 1) 1 (fun _ => ⊤) (by simp) one_pos (isCompact_closedBall 0 1)
    (convex_closedBall 0 1) (by rw [interior_closedBall _ one_ne_zero]; simp)
    (by intro x hx; simpa using hx)
  simp only [Submodule.top_coe, Set.iUnion_const, Set.inter_univ, Module.finrank_self,
    Nat.cast_one, div_one, Real.rpow_one, Real.sqrt_one, one_mul] at this
  rw [OMA.std_real_eq, div_self] at this
  · simp_rw [OMA.sSup_eq] at this
    rw [OMA.abs_gauss] at this
    have hpi : (2:ℝ) * 2 < 2 * Real.pi := by nlinarith [Real.pi_gt_three]
    have hs : (2:ℝ) < Real.sqrt (2 * Real.pi) := by
      rw [Real.lt_sqrt (by norm_num)]; linarith
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  · simp [Real.volume_closedBall]
