import OMAStatements.S_mo_372134

open OMA.S_mo_372134 WeierstrassCurve

-- With sigma n = 2n the coefficients are a2 = 2 - n, a4 = -2n; unfold everything, normalize,
-- clear the (positive) denominator, and close the remaining Delta /= 0 by positivity.
theorem OMA.solution : type_of% @OMA.S_mo_372134.main := fun n _ hs => by
  simp [E, Δ, c₄, b₂, b₄, b₆, b₈, Affine.equation_iff, hs]
  ring_nf
  field_simp
  ring_nf
  simp
  positivity
