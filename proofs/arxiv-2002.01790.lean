import OMAStatements.S_arxiv_2002_01790

namespace OMA.P2002

open MeasureTheory ProbabilityTheory Real

theorem gauss_abs : ∫ x, |x| ∂(gaussianReal 0 1) = 2 / √(2 * π) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [gaussianPDFReal_def, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
  have e : ∀ x : ℝ, (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) * |x| =
      (fun y : ℝ => (√(2 * π))⁻¹ * (y ^ (1 : ℝ) * rexp (-(1 / 2) * y ^ (2 : ℝ)))) |x| := by
    intro x
    simp only [Real.rpow_one]
    rw [show (|x| ^ (2 : ℝ)) = x ^ 2 by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]]
    ring_nf
  simp_rw [e]
  have key := integral_comp_abs
    (f := fun y : ℝ => (√(2 * π))⁻¹ * (y ^ (1 : ℝ) * rexp (-(1 / 2) * y ^ (2 : ℝ))))
  rw [key, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num)]
  norm_num
  field_simp

end OMA.P2002

open MeasureTheory ProbabilityTheory Real OMA.S_arxiv_2002_01790 OMA.P2002 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2002_01790.main := by
  intro F _ _ _ K hK
  have hpi : 1 < √(π / 2) := by
    rw [show (1 : ℝ) = √1 by simp]
    apply Real.sqrt_lt_sqrt (by norm_num)
    linarith [Real.pi_gt_three]
  refine ⟨?_, hpi⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  set m := ∫ x, |x| ∂(gaussianReal 0 1) with hm
  have hmval : m = 2 / √(2 * π) := gauss_abs
  have hmpos : 0 < m := by rw [hmval]; positivity
  have h1 : ∀ c : ℝ, ∫ x : Fin 1 → ℝ, |x 0| * c ∂(Measure.pi fun _ : Fin 1 => gaussianReal 0 1)
      = m * c := by
    intro c
    have := integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun (_ : Fin 1) (y : ℝ) => |y| * c)
      (μ := fun _ : Fin 1 => gaussianReal 0 1)
    simp only [Fintype.prod_unique, Fin.default_eq_zero] at this
    rw [this, integral_mul_const]
  have h2 : ∀ c : ℝ, ∫ x : Fin 1 × Fin 1 → ℝ, |x (0, 0)| * c
      ∂(Measure.pi fun _ : Fin 1 × Fin 1 => gaussianReal 0 1) = m * c := by
    intro c
    have := integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun (_ : Fin 1 × Fin 1) (y : ℝ) => |y| * c)
      (μ := fun _ : Fin 1 × Fin 1 => gaussianReal 0 1)
    simp only [fun f => Fintype.prod_subsingleton f ((0, 0) : Fin 1 × Fin 1)] at this
    rw [this, integral_mul_const]
  have h := hK 1 (fun _ _ => v)
  simp only [Fin.sum_univ_one, norm_smul, Real.norm_eq_abs, abs_mul] at h
  rw [h2] at h
  have h3 : ∫ p : (Fin 1 → ℝ) × (Fin 1 → ℝ), |p.1 0| * |p.2 0| * ‖v‖
      ∂((Measure.pi fun _ : Fin 1 => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin 1 => gaussianReal 0 1)) = m * (m * ‖v‖) := by
    simp_rw [mul_assoc]
    rw [integral_prod_mul (fun x : Fin 1 → ℝ => |x 0|) (fun y : Fin 1 → ℝ => |y 0| * ‖v‖), h1]
    have := h1 1
    simp only [mul_one] at this
    rw [this]
  rw [h3] at h
  have hKm : 1 ≤ K * m := by
    have : m * ‖v‖ * 1 ≤ m * ‖v‖ * (K * m) := by nlinarith
    exact le_of_mul_le_mul_left this (mul_pos hmpos hvpos)
  have hs : √(π / 2) = 1 / m := by
    rw [hmval, one_div_div]
    have h2pi : 0 < 2 * π := by positivity
    rw [show √(2 * π) / 2 = √(2 * π) / √4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    rw [← Real.sqrt_div h2pi.le]
    congr 1
    ring
  rw [hs, div_le_iff₀ hmpos]
  linarith
