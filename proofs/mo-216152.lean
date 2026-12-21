import OMAStatements.S_mo_216152
import Mathlib

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_216152.main := by
  intro a c ha
  let b : ℝ := a ^ (-c)
  have hb : 0 < b := Real.rpow_pos_of_pos ha (-c)
  let f : ℝ → ℝ := fun x => b * Real.exp (-b * x)
  refine ⟨f, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [f]
      exact (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
    · intro x _
      exact mul_nonneg hb.le (Real.exp_pos _).le
    · dsimp only [f]
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0).const_mul b
    · dsimp only [f]
      rw [MeasureTheory.integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hb) 0,
        mul_zero, Real.exp_zero, neg_div_neg_eq, one_div, mul_inv_cancel₀ hb.ne']
  · intro s hs
    let g : ℝ → ℂ := fun t => (Real.exp (-t) : ℂ)
    have hf_eq : (fun x : ℝ => (f x : ℂ)) = fun t : ℝ => (b : ℂ) • g (b * t) := by
      ext t
      simp only [f, g, Complex.ofReal_mul, smul_eq_mul, neg_mul]
    have heq : (fun t : ℝ => (t : ℂ) ^ (s - 1) • g t) =
        fun x : ℝ => (Real.exp (-x) : ℂ) * (x : ℂ) ^ (s - 1) := by
      ext x
      simp only [g, smul_eq_mul, mul_comm]
    have hg_conv : MellinConvergent g s := by
      rw [MellinConvergent, heq]
      exact Complex.GammaIntegral_convergent hs
    have hg_val : mellin g s = Complex.Gamma s := by
      rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, mellin, heq]
    have hpow : (b : ℂ) * (b : ℂ) ^ (-s) = (a : ℂ) ^ ((c : ℂ) * (s - 1)) := by
      calc
        (b : ℂ) * (b : ℂ) ^ (-s)
            = (b : ℂ) ^ (1 : ℂ) * (b : ℂ) ^ (-s) := by rw [Complex.cpow_one]
        _ = (b : ℂ) ^ (1 - s) := by
            rw [← Complex.cpow_add 1 (-s) (Complex.ofReal_ne_zero.mpr hb.ne'), sub_eq_add_neg]
        _ = (a : ℂ) ^ (((-c : ℝ) : ℂ) * (1 - s)) :=
            (Complex.cpow_mul_ofReal_nonneg ha.le (-c) (1 - s)).symm
        _ = (a : ℂ) ^ ((c : ℂ) * (s - 1)) := by
            congr 1
            push_cast
            ring
    refine ⟨?_, ?_⟩
    · rw [hf_eq]
      exact ((MellinConvergent.comp_mul_left hb).mpr hg_conv).const_smul (b : ℂ)
    · rw [hf_eq, mellin_const_smul (fun t => g (b * t)) s (b : ℂ),
        mellin_comp_mul_left g s hb, hg_val]
      simp only [smul_eq_mul, ← mul_assoc]
      rw [hpow]
