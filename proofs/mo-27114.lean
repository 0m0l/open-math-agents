import OMAStatements.S_mo_27114
import Mathlib
-- Credit: @pankajarm

open MeasureTheory

theorem OMA.x213w5_hasDerivE (ω x : ℝ) :
    HasDerivAt (fun x : ℝ => Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)))
      ((-Complex.I * (ω : ℂ)) * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun x : ℝ => -Complex.I * (ω : ℂ) * (x : ℂ)) (-Complex.I * (ω : ℂ)) x := by
    have := ((hasDerivAt_id x).ofReal_comp).const_mul (-Complex.I * (ω : ℂ))
    simpa using this
  have := h1.cexp
  convert this using 1
  ring

theorem OMA.x213w5_contE (ω : ℝ) :
    Continuous (fun x : ℝ => Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ))) := by
  fun_prop

theorem OMA.x213w5_ibp (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (ω : ℝ) :
    ∫ x : ℝ, deriv f x * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) =
      (Complex.I * (ω : ℂ)) * ∫ x : ℝ, f x * Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) := by
  set E : ℝ → ℂ := fun x => Complex.exp (-Complex.I * (ω : ℂ) * (x : ℂ)) with hE
  have hEc : Continuous E := OMA.x213w5_contE ω
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hf'c : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hfc : Continuous f := hf.continuous
  have hs' : HasCompactSupport (deriv f) := hs.deriv
  have key := integral_mul_deriv_eq_deriv_mul_of_integrable (u := E) (v := f)
    (u' := fun x => (-Complex.I * (ω : ℂ)) * E x) (v' := deriv f)
    (fun x _ => OMA.x213w5_hasDerivE ω x)
    (fun x _ => (hfd x).hasDerivAt)
    ((hEc.mul hf'c).integrable_of_hasCompactSupport (hs'.mul_left))
    (((continuous_const.mul hEc).mul hfc).integrable_of_hasCompactSupport (hs.mul_left))
    ((hEc.mul hfc).integrable_of_hasCompactSupport (hs.mul_left))
  have e1 : ∫ x : ℝ, deriv f x * E x = ∫ x : ℝ, E x * deriv f x := by
    congr 1; ext x; ring
  have e2 : ∫ x : ℝ, (-Complex.I * (ω : ℂ)) * E x * f x =
      (-Complex.I * (ω : ℂ)) * ∫ x : ℝ, f x * E x := by
    rw [← integral_const_mul]
    congr 1; ext x; ring
  rw [e1, key, e2]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_27114.main := by
  intro y hy hs ω
  have hy1 : ContDiff ℝ 1 (deriv y) := hy.deriv'
  have hy0 : ContDiff ℝ 1 y := hy.of_le (by norm_num)
  rw [OMA.x213w5_ibp (deriv y) hy1 hs.deriv ω, OMA.x213w5_ibp y hy0 hs ω]
  rw [← mul_assoc]
  congr 1
  rw [mul_mul_mul_comm, Complex.I_mul_I]
  ring
