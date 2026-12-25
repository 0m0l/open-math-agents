import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1

open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point Polynomial

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  classical
  intro K _ W _
  constructor
  · intro x y u v h k hx
    have e := (equation_iff x y).mp h.1
    have f := (equation_iff u v).mp k.1
    rw [sub_eq_add_neg (Point.some x y h), neg_some, add_of_X_ne hx, add_of_X_ne hx]
    refine ⟨_, _, _, _, _, _, rfl, rfl, ?_⟩
    simp only [slope_of_X_ne hx, addX, negY, b₂, b₄, b₆]
    have d := sub_ne_zero.mpr hx
    field_simp
    linear_combination 2*e + 2*f
  · intro x y h
    have e := (equation_iff x y).mp h.1
    have sq : W.Ψ₂Sq.eval x = (y - W.toAffine.negY x y)^2 := by
      simp only [Ψ₂Sq, eval_add, eval_mul, eval_C, eval_X, eval_pow, negY, b₂, b₄, b₆]
      linear_combination -4*e
    rw [sq, two_smul]
    constructor
    · intro hz
      exact add_self_of_Y_eq (sub_eq_zero.mp (sq_eq_zero_iff.mp hz))
    · intro hn
      have d : y - W.toAffine.negY x y ≠ 0 := fun hz => hn (by rw [hz]; ring)
      have hy := sub_ne_zero.mp d
      have xd : W.toAffine.addX x x (W.toAffine.slope x x y y) =
          (W.Φ 2).eval x / (y - W.toAffine.negY x y)^2 := by
        rw [slope_of_Y_ne rfl hy, addX, Φ_two]
        simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_C, b₄, b₆, b₈]
        field_simp
        simp only [negY]
        linear_combination -(W.a₁^2 + 4*W.a₂ + 8*x)*e
      rw [← xd, add_self_of_Y_ne hy]
      exact ⟨_, _, rfl⟩
