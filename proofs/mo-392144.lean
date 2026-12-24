import OMAStatements.S_mo_392144
import Mathlib

-- Problem: mo-392144
-- Upstream: https://mathoverflow.net/questions/392144
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open UpperHalfPlane OMA.S_mo_392144

theorem OMA.solution : type_of% @OMA.S_mo_392144.main := by
  intro z w
  have hz := z.im_pos
  have hw := w.im_pos
  constructor
  · rw [cosh_dist, dist_eq_norm]
    field_simp
    ring
  · rw [cosh_dist', Matrix.det_mul, Matrix.det_nonsing_inv]
    simp [frobNormSq, matOfUpper, Matrix.inv_def, Ring.inverse_eq_inv,
      Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      hw.ne']
    field_simp
    ring
