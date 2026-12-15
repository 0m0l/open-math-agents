import OMAStatements.S_mo_239017
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_239017.main := by
  intro z
  have h1 : HasDerivAt (fun w : ℂ => w - 2*w^2) (1 - 4*z) z :=
    ((hasDerivAt_id z).sub ((hasDerivAt_pow 2 z).const_mul 2)).congr_deriv (by norm_num <;> ring)
  have h2 : HasDerivAt (fun w : ℂ => -Complex.I*(w+2*w^2)) (-Complex.I*(1+4*z)) z :=
    (((hasDerivAt_id z).add ((hasDerivAt_pow 2 z).const_mul 2)).const_mul (-Complex.I)).congr_deriv (by norm_num <;> ring)
  have h3 : HasDerivAt (fun w : ℂ => -2*Complex.I*w^3) (-6*Complex.I*z^2) z :=
    ((hasDerivAt_pow 3 z).const_mul (-2*Complex.I)).congr_deriv (by norm_num <;> ring)
  rw [h1.deriv, h2.deriv, h3.deriv]
  constructor
  · linear_combination ((1 + 4*z)^2 + 36*z^4) * Complex.I_sq
  · norm_num
