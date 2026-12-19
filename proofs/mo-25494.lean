import OMAStatements.S_mo_25494
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_25494.main := by
  intro a b u du f hu hdu hf ha hb
  refine ⟨?_, fun c x => (hu x).add_const c⟩
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hdu x) hf.neg
  rw [intervalIntegral.integral_neg, ha, hb, sub_zero] at this
  linarith
