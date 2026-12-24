import OMAStatements.S_mo_505990
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_505990 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_505990.main) := by
  intro h
  set f : ℝ → ℝ := fun x => 2 + Real.sin x with hf
  have d1 : deriv f = fun x => Real.cos x := by
    funext x; simp [hf]
  have d2 : deriv (deriv f) = fun x => - Real.sin x := by
    rw [d1]; funext x; simp
  have hfθ : (fun t => f t * thetaX f t) = fun t => Real.cos t := by
    funext t
    have : f t ≠ 0 := by simp only [hf]; nlinarith [Real.neg_one_le_sin t]
    simp only [thetaX, d1]; field_simp
  have key := h f (by simp only [hf]; fun_prop)
    (fun x => by simp [hf, Real.sin_add_two_pi])
    (fun x => by simp only [hf]; linarith [Real.neg_one_le_sin x]) (Real.pi / 2)
  simp only [ddCtop, codiffLee, thetaX, d2, d1, hfθ, hf, Real.sin_pi_div_two,
    Real.cos_pi_div_two, Real.deriv_cos'] at key
  norm_num at key
