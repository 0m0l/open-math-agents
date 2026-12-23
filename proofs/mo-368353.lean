import OMAStatements.S_mo_368353
import Mathlib
open MeasureTheory Complex OMA.S_mo_368353

theorem OMA.solution : type_of% @OMA.S_mo_368353.main := by
  refine ⟨fun D _ L T F rad freq hr hf => by simp [hf, hr], fun hyp => ?_⟩
  let f := fun x : ℝ => exp (-(1/2 : ℂ) * (x : ℂ)^2)
  let A : ℂ := (Real.pi / (1/2 : ℂ)) ^ (1/2 : ℂ)
  have hb : 0 < (1/2 : ℂ).re := by norm_num
  have J : (∫ x, f x) = A := integral_gaussian_complex hb
  have AA : A * A = Real.pi / (1/2 : ℂ) := by
    rw [← cpow_add _ _ (by simp [Real.pi_ne_zero])]
    norm_num
  have hf : Integrable f := integrable_cexp_neg_mul_sq hb
  have H : hat f = fun ξ => A * f ξ := by
    funext ξ
    convert fourierIntegral_gaussian hb (-(ξ : ℂ)) using 1
    · apply integral_congr_ae; filter_upwards with x; dsimp [f]; rw [mul_comm]; congr 2; ring
    · dsimp [A,f]; congr 2; ring
  have e := hyp f (by fun_prop) hf (H ▸ hf.const_mul A) 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at e
  rw [H, integral_const_mul, J, AA] at e
  norm_num [f] at e
  have t := congrArg Complex.re e
  simp [Complex.div_re] at t
  linarith [Real.pi_gt_three]
