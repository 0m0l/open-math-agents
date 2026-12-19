import OMAStatements.S_mo_186599
import Mathlib.Analysis.Complex.RealDeriv

open OMA.S_mo_186599
open Complex ComplexConjugate

namespace OMA.P_mo_186599

lemma norm_coord (p : Circle × ℝ) : ‖coord p‖ = Real.exp p.2 := by
  simp [coord, norm_mul, Circle.norm_coe, Complex.norm_exp, Complex.mul_re]

noncomputable def backward (z : Punctured) : Circle × ℝ :=
  (⟨(z : ℂ) * Complex.exp (-((Real.log ‖(z : ℂ)‖ : ℝ) : ℂ) * (1 + I)), by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_mul, Complex.norm_exp]
    have hn : ‖(z : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr z.property
    simp [Complex.mul_re, Real.exp_neg, Real.exp_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn)), hn]⟩,
    Real.log ‖(z : ℂ)‖)

noncomputable def single : Circle × ℝ ≃ₜ Punctured where
  toFun p := ⟨coord p, mul_ne_zero (Circle.coe_ne_zero _) (Complex.exp_ne_zero _)⟩
  invFun := backward
  left_inv p := by
    have h : Real.log ‖coord p‖ = p.2 := by rw [norm_coord, Real.log_exp]
    apply Prod.ext
    · apply Circle.ext
      change coord p * Complex.exp (-((Real.log ‖coord p‖ : ℝ) : ℂ) * (1 + I)) = (p.1 : ℂ)
      rw [h, coord, neg_mul, mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    · exact h
  right_inv z := by
    apply Subtype.ext
    change ((z : ℂ) * Complex.exp (-((Real.log ‖(z : ℂ)‖ : ℝ) : ℂ) * (1 + I))) *
      Complex.exp (((Real.log ‖(z : ℂ)‖ : ℝ) : ℂ) * (1 + I)) = (z : ℂ)
    rw [neg_mul, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  continuous_toFun := by
    apply Continuous.subtype_mk
    unfold coord
    fun_prop
  continuous_invFun := by
    have hlog : Continuous (fun z : Punctured => Real.log ‖(z : ℂ)‖) := by
      apply continuous_iff_continuousAt.mpr
      intro z
      exact ContinuousAt.comp' (f := fun w : Punctured => ‖(w : ℂ)‖) (Real.continuousAt_log (norm_ne_zero_iff.mpr z.property)) (continuous_subtype_val.norm.continuousAt)
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      fun_prop
    · exact hlog

lemma curve (c : ℂ) : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * c)) c 0 := by
  have hc : HasDerivAt (fun z : ℂ => Complex.exp (z * c)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const c).cexp
  exact hc.comp_ofReal

end OMA.P_mo_186599

open OMA.P_mo_186599

theorem OMA.solution : type_of% @OMA.S_mo_186599.main := by
  constructor
  · exact ⟨Homeomorph.piCongrRight (fun _ => single), fun _ _ => rfl⟩
  rintro ⟨F, hF, hd⟩
  let g : ℂ → ℂ := fun z => conj (F (fun _ => z) 0)
  have hdg : DifferentiableAt ℂ g 1 := by
    have hconst : DifferentiableAt ℂ (fun z : ℂ => fun _ : Fin 3 => z) 1 :=
      differentiableAt_pi.mpr fun _ => differentiableAt_id
    have hf : DifferentiableAt ℂ (fun z : ComplexCoords => conj (F z 0)) (fun _ => 1) := differentiableAt_pi.mp hd 0
    exact DifferentiableAt.fun_comp' (f := fun z : ℂ => fun _ : Fin 3 => z) (g := fun z : ComplexCoords => conj (F z 0)) (1 : ℂ) hf hconst
  let d := deriv g 1
  have hgd : HasDerivAt g d 1 := hdg.hasDerivAt
  have h1 : (fun t : ℝ => g (Complex.exp ((t : ℂ) * I))) =
      fun t : ℝ => Complex.exp ((t : ℂ) * (-I)) := by
    funext t
    have h := congrFun (hF (fun _ => (Circle.exp t, 0))) 0
    simp [coord, fiberNegation, Circle.coe_exp] at h
    change conj (F (fun _ => Complex.exp ((t : ℂ) * I)) 0) = _
    rw [h, ← Complex.exp_conj]
    simp
  have h2 : (fun t : ℝ => g (Complex.exp ((t : ℂ) * (1 + I)))) =
      fun t : ℝ => Complex.exp ((t : ℂ) * (-(1 - I))) := by
    funext t
    have h := congrFun (hF (fun _ => ((1 : Circle), t))) 0
    simp [coord, fiberNegation] at h
    change conj (F (fun _ => Complex.exp ((t : ℂ) * (1 + I))) 0) = _
    rw [h, ← Complex.exp_conj]
    simp [sub_eq_add_neg]
    ring
  have hc (c : ℂ) : HasDerivAt (fun t : ℝ => g (Complex.exp ((t : ℂ) * c))) (c * d) 0 := by
    simpa [Function.comp_def, smul_eq_mul] using
      hgd.scomp_of_eq (0 : ℝ) (curve c) (by simp)
  have hc1 := hc I
  rw [h1] at hc1
  have hc2 := hc (1 + I)
  rw [h2] at hc2
  have he1 := hc1.unique (curve (-I))
  have he2 := hc2.unique (curve (-(1 - I)))
  have hr := congrArg Complex.re he1
  have hi := congrArg Complex.im he1
  have hr2 := congrArg Complex.im he2
  simp [Complex.mul_re, Complex.mul_im] at hr hi hr2
  linarith
