import OMAStatements.S_mo_266316

/-!
Source: https://mathoverflow.net/questions/266316
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: a necessary Frobenius-polynomial test for a symplectic (USp(4)-type) Galois image. Every matrix in the symplectic group Sp(4, R) over a commutative ring has a two-sided inverse with the same characteristic polynomial, which is the self-reciprocity constraint on Euler factors. This is only a necessary condition; no motives, no Zariski closure computation and no algorithm determining the motivic Galois group are formalized.
-/

open OMA.S_mo_266316

theorem OMA.solution : type_of% @OMA.S_mo_266316.main := by
  intro R _ A hA
  have hA : A * Matrix.J (Fin 2) R * A.transpose = Matrix.J (Fin 2) R := hA
  have hJ : Matrix.J (Fin 2) R * Matrix.J (Fin 2) R = -1 := Matrix.J_squared _ _
  have hAB : A * (-Matrix.J (Fin 2) R * A.transpose * Matrix.J (Fin 2) R) = 1 := by
    have e : A * (-Matrix.J (Fin 2) R * A.transpose * Matrix.J (Fin 2) R)
        = -(A * Matrix.J (Fin 2) R * A.transpose) * Matrix.J (Fin 2) R := by
      simp [Matrix.mul_assoc]
    rw [e, hA, Matrix.neg_mul, hJ, neg_neg]
  refine ⟨_, hAB, mul_eq_one_comm.mp hAB, ?_⟩
  rw [Matrix.charpoly_mul_comm]
  have e2 : Matrix.J (Fin 2) R * (-Matrix.J (Fin 2) R * A.transpose) = A.transpose := by
    rw [← Matrix.mul_assoc, Matrix.mul_neg, hJ, neg_neg, Matrix.one_mul]
  rw [e2, Matrix.charpoly_transpose]
