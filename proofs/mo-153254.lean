import OMAStatements.S_mo_153254

/-!
Source: https://mathoverflow.net/questions/153254
Credit: @Kay0k1

Uniform denominator criterion for normalized values satisfying a common quadratic equation shape with integral coefficients and fixed nonzero leading coefficient. No assertion that ordinary forms meet this hypothesis.
-/

open OMA.S_mo_153254

theorem OMA.solution : type_of% @OMA.S_mo_153254.main := by
  intro K _ _ S d hd h
  refine ⟨d,hd,?_⟩
  intro x hx
  obtain ⟨a,b,he⟩ := h x hx
  refine ⟨Polynomial.X^2 + Polynomial.C a * Polynomial.X + Polynomial.C (d*b), ?_, ?_⟩
  · monicity <;> norm_num
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X, map_mul]
    linear_combination (d:K) * he
