import OMAStatements.S_mo_303032

/-!
Source: https://mathoverflow.net/questions/303032
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the smallest concrete instance, the braiding of the vector representation of quantum sl(2) on a two-dimensional space, as an explicit 4 by 4 matrix R(q) over any field, with P the flip of the two tensor factors (the left-right mirror of the diagram). Proved: the mirrored braiding P R(q) P is the inverse of R(1/q), so the mirror image of a crossing is the opposite crossing with q inverted; both R and its mirror satisfy the same Hecke (skein) relation (X - q)(X + 1/q) = 0; and P R P = R holds if and only if q^2 = 1. So the left-right asymmetry of the tensor equations is genuine exactly away from the classical point, and it is repaired by the combined operation mirror, crossing change, q to 1/q, which is a symmetry of the formalism. No general quantum Lie algebra structure constants are treated.
-/

open OMA.S_mo_303032 in
theorem OMA.solution : type_of% @OMA.S_mo_303032.main := by
  intro K _ q hq
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, P, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply, hq]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;>
      try (field_simp; ring)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R, P, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply] <;>
      try (field_simp; ring)
  · constructor
    · intro h
      have h1 := congrFun (congrFun h 1) 1
      simp [R, P, Matrix.mul_apply, Fin.sum_univ_four] at h1
      have h2 : q⁻¹ = q := by linear_combination h1
      calc q ^ 2 = q * q := by ring
        _ = q * q⁻¹ := by rw [h2]
        _ = 1 := mul_inv_cancel₀ hq
    · intro h
      have h2 : q⁻¹ = q := inv_eq_of_mul_eq_one_left (by rw [← h]; ring)
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [R, P, Matrix.mul_apply, Fin.sum_univ_four, h2]
