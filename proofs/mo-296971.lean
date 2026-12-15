import OMAStatements.S_mo_296971
import Mathlib
open OMA.S_mo_296971

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296971.main) := by
  intro h
  have e : density 0 = fun z => |1 + z| := funext fun z => by
    rw [density, (by simpa [tube] using ((Real.hasDerivAt_cos 0).const_mul (1 + z)).prodMk ((Real.hasDerivAt_sin 0).const_mul (1 + z)) : HasDerivAt (fun s => tube s z) (0, 1 + z) 0).deriv,
      (by simpa [tube] using ((hasDerivAt_id z).const_add 1).prodMk (hasDerivAt_const z (0 : ℝ)) : HasDerivAt (fun z => tube 0 z) (1, 0) z).deriv]
    simp [det]; rw [← abs_neg]; ring_nf
  have := h 0
  rw [e, (by simpa [Function.comp_def] using (hasDerivAt_abs_pos (by norm_num : (0 : ℝ) < 1 + 0)).comp 0 ((hasDerivAt_id 0).const_add 1) : HasDerivAt (fun z : ℝ => |1 + z|) 1 0).deriv,
    (by simpa [tangent] using (Real.hasDerivAt_sin 0).neg.prodMk (Real.hasDerivAt_cos 0) : HasDerivAt (fun t => tangent t) (-1, 0) 0).deriv] at this
  norm_num [dot, normal] at this
