import OMAStatements.S_mo_243159

/-!
Source: https://mathoverflow.net/questions/243159
Credit: @Kay0k1

Type C1 fundamental matrix: the q-alternating tensor is fixed precisely by the two row relations and two mixed determinant equations. Coefficients are expanded in an arbitrary noncommutative ring with central invertible parameter. No classification in higher rank.
-/

theorem OMA.solution : type_of% @OMA.S_mo_243159.main := by
  intro R _ q a b c d _
  have aux : c*b - (q : R)*(d*a) = -(q : R) ↔ d*a = 1 + (↑(q⁻¹) : R)*(c*b) := by
    conv_rhs => rw [← q.mul_right_inj, mul_add, mul_one, ← mul_assoc (q : R) (↑(q⁻¹) : R) (c*b), Units.mul_inv, one_mul]
    rw [sub_eq_iff_eq_add, neg_add_eq_sub, eq_sub_iff_add_eq, add_comm (c*b), eq_comm]
  rw [aux, sub_eq_zero, sub_eq_zero, sub_eq_iff_eq_add]
  tauto
