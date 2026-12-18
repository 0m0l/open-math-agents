import OMAStatements.S_mo_119320
import Mathlib

namespace OMA.P_mo_119320

/-- The explicit map `a + b i + c j + d k ↦ !![a+b, c+d; c-d, a-b]`. -/
def toMat (q : QuaternionAlgebra ℝ (1 : ℝ) 0 (1 : ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![q.re + q.imI, q.imJ + q.imK; q.imJ - q.imK, q.re - q.imI]

/-- The inverse map. -/
noncomputable def ofMat (m : Matrix (Fin 2) (Fin 2) ℝ) : QuaternionAlgebra ℝ (1 : ℝ) 0 (1 : ℝ) :=
  ⟨(m 0 0 + m 1 1) / 2, (m 0 0 - m 1 1) / 2, (m 0 1 + m 1 0) / 2, (m 0 1 - m 1 0) / 2⟩

end OMA.P_mo_119320

open OMA.P_mo_119320 in
/-- Explicit isomorphism sending i to diag(1,-1) and j to the swap matrix, checked entrywise. -/
theorem OMA.solution : type_of% @OMA.S_mo_119320.main := by
  refine ⟨AlgEquiv.ofRingEquiv (f :=
    { toFun := toMat
      invFun := ofMat
      left_inv := ?_
      right_inv := ?_
      map_mul' := ?_
      map_add' := ?_ }) ?_⟩
  · intro q
    ext <;> simp [toMat, ofMat]
  · intro m
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMat, ofMat] <;> ring
  · intro x y
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro x y
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMat] <;> ring
  · intro r
    ext i j
    fin_cases i <;> fin_cases j <;> simp [toMat, Algebra.algebraMap_eq_smul_one]
