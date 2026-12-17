import OMAStatements.S_mo_104924
open Complex
theorem OMA.solution : type_of% @OMA.S_mo_104924.main := by
  rintro ⟨v, E, hv, hE, hvI, heq⟩
  have c0 (z : ℂ) : z * v z 0 + v z 1 = E z * v z 0 := by
    simpa [OMA.S_mo_104924.H, Matrix.mulVec, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] using congrFun (heq z) 0
  have c1 (z : ℂ) : v z 0 + -z * v z 1 = E z * v z 1 := by
    simpa [OMA.S_mo_104924.H, Matrix.mulVec, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] using congrFun (heq z) 1
  have hrel (z : ℂ) (hz : v z ≠ 0) : (E * E) z = z ^ 2 + 1 := by
    have hv0 : v z 0 ≠ 0 := fun h0 => hz <| funext fun j => by
      fin_cases j; exact h0; simpa [h0] using c0 z
    have hmul : (E z * E z - z ^ 2 - 1) * v z 0 = 0 := by
      linear_combination -(E z + z) * c0 z - c1 z
    exact (by linear_combination (mul_eq_zero.1 hmul).resolve_right hv0 : E z * E z = z ^ 2 + 1)
  have hEI : E I = 0 := mul_self_eq_zero.1 <| by simpa [I_sq] using hrel I hvI
  have h1 : HasDerivAt (E * E) 0 I := by
    simpa [hEI] using (hE I).hasDerivAt.mul (hE I).hasDerivAt
  have hz : HasDerivAt (fun z : ℂ => z ^ 2 + 1) (2 * I) I := by
    simpa using (hasDerivAt_pow 2 I).add_const (1 : ℂ)
  have := h1.unique (hz.congr_of_eventuallyEq <| (hv.continuous.continuousAt.eventually_ne hvI).mono hrel)
  exact I_ne_zero (by linear_combination -this / 2)
