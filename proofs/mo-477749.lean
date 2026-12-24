import OMAStatements.S_mo_477749

/-!
Source: https://mathoverflow.net/questions/477749
Credit: @Kay0k1

Additive group on the affine line by fractional transformations. Inversion conjugates the rational action to regular translations on the affine line on the common domain. No general regularization theorem.
-/

theorem OMA.solution : type_of% @OMA.S_mo_477749.main := by
  intro K _ x s t hx ht hst
  have h : 1 + s*(x / (1 + t*x)) = (1 + (s+t)*x)/(1+t*x) := by
    rw [← mul_div_assoc, eq_div_iff ht, add_mul, div_mul_cancel₀ _ ht]
    ring
  constructor
  · rw [inv_div]; field_simp
  · rw [h, div_div_div_cancel_right₀ ht]
