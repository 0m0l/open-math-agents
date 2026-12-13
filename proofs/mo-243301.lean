import OMAStatements.S_mo_243301
import Mathlib

open OMA.S_mo_243301


theorem OMA.solution : type_of% @OMA.S_mo_243301.main := by
  intro lambda u₀
  refine ⟨by simp, fun t => ?_, fun t => ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => ((s : ℝ) : ℂ)) 1 t := (hasDerivAt_id' t).ofReal_comp
    have h4 := ((h1.const_mul (Complex.I * lambda)).cexp).mul_const u₀
    have e : Complex.I * lambda * (Complex.exp (Complex.I * lambda * t) * u₀) =
        Complex.exp (Complex.I * lambda * t) * (Complex.I * lambda * 1) * u₀ := by ring
    rw [e]; exact h4
  · rw [norm_mul, Complex.norm_exp]; simp
