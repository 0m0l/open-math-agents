import OMAStatements.S_mo_390307

/-!
Source: https://mathoverflow.net/questions/390307
Credit: @Kay0k1

Reduced determinant units for C2 over fields of characteristic different from two. In coefficient coordinates a+b*s, s squared equals one, the ratio of sign to trivial evaluation is surjective with precisely scalar kernel on units. This computes a quotient detected by determinant, not higher K-theory.
-/

theorem OMA.solution : type_of% @OMA.S_mo_390307.main := by
  intro K _ h2
  constructor
  · intro a b hp _
    rw [div_eq_iff hp, one_mul]
    constructor
    · intro h
      apply (mul_eq_zero.mp (show (2 : K)*b = 0 by linear_combination -h)).resolve_left h2
    · intro h; simp [h]
  · intro u hu
    refine ⟨1+u, 1-u, ?_⟩
    rw [show 1+u+(1-u) = 2 by ring, show 1+u-(1-u) = u*2 by ring]
    exact ⟨h2, mul_ne_zero hu h2, (div_eq_iff h2).mpr rfl⟩
