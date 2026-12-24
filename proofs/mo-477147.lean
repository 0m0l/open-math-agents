import OMAStatements.S_mo_477147
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_477147.main := by
  constructor
  · intro S _ i h hi hh
    refine ⟨{
      toFun := fun q => !![q.re + q.imI * i, q.imJ + q.imK * i; -q.imJ + q.imK * i, q.re - q.imI * i]
      invFun := fun m => ⟨h * (m 0 0 + m 1 1), -i * h * (m 0 0 - m 1 1), h * (m 0 1 - m 1 0), -i * h * (m 0 1 + m 1 0)⟩
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_
      map_add' := ?_
      commutes' := ?_ }⟩
    · intro q
      apply QuaternionAlgebra.ext <;> simp
      · linear_combination q.re * hh
      · linear_combination (-2 * h * q.imI) * hi + q.imI * hh
      · linear_combination q.imJ * hh
      · linear_combination (-2 * h * q.imK) * hi + q.imK * hh
    · intro m
      ext a b
      fin_cases a <;> fin_cases b <;> simp
      · linear_combination (-h * (m 0 0 - m 1 1)) * hi + m 0 0 * hh
      · linear_combination (-h * (m 0 1 + m 1 0)) * hi + m 0 1 * hh
      · linear_combination (-h * (m 0 1 + m 1 0)) * hi + m 1 0 * hh
      · linear_combination (h * (m 0 0 - m 1 1)) * hi + m 1 1 * hh
    · intro p q
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linear_combination (-(p.imI * q.imI + p.imK * q.imK)) * hi
      · linear_combination (-(p.imI * q.imK - p.imK * q.imI)) * hi
      · linear_combination (-(p.imK * q.imI - p.imI * q.imK)) * hi
      · linear_combination (-(p.imI * q.imI + p.imK * q.imK)) * hi
    · intro p q
      ext a b
      fin_cases a <;> fin_cases b <;> simp <;> ring
    · intro r
      ext a b
      fin_cases a <;> fin_cases b <;> simp [Matrix.algebraMap_matrix_apply]
  · rintro ⟨e⟩
    have h1 : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 0, 0] = 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp
    have h2 := congrArg e.symm h1
    rw [map_mul, map_zero, mul_self_eq_zero] at h2
    have h3 := (map_eq_zero_iff e.symm e.symm.injective).mp h2
    have h4 := congrFun (congrFun h3 0) 1
    simp at h4
