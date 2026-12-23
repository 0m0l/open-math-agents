import OMAStatements.S_mo_284251

open OMA.S_mo_284251

namespace OMA.P_mo_284251

def M : Matrix (Fin 5) (Fin 5) ℚ :=
  A.submatrix Fin.succ Fin.castSucc

def B : Matrix (Fin 5) (Fin 4) ℚ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 1, 1;
     0, 0, 0, 1]

def C : Matrix (Fin 4) (Fin 5) ℚ :=
  !![1, 1, 0, 0, 0;
     1, 2, 1, 0, 0;
     0, 1, 0, 1, 0;
     0, 0, 1, 0, 1]

def L : Matrix (Fin 4) (Fin 5) ℚ :=
  !![ 1,  0, 0, 0, 0;
     -1,  1, 0, 0, 0;
      0,  0, 1, 0, 0;
      1, -1, 0, 0, 1]

def R : Matrix (Fin 5) (Fin 4) ℚ :=
  !![1, 0, 0, 0;
     0, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

lemma eq_B_mul_C : M = B * C := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, B, C, A, Matrix.mul_apply, Fin.sum_univ_four]

lemma L_mul_M_mul_R : L * M * R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, L, R, A, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum, Fin.sum_univ_five] <;>
    norm_num

end OMA.P_mo_284251

theorem OMA.solution : type_of% @OMA.S_mo_284251.main := by
  change OMA.P_mo_284251.M.rank = 4
  apply le_antisymm
  · rw [OMA.P_mo_284251.eq_B_mul_C]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  · calc
      4 = (1 : Matrix (Fin 4) (Fin 4) ℚ).rank := by simp
      _ = (OMA.P_mo_284251.L * OMA.P_mo_284251.M * OMA.P_mo_284251.R).rank := by
            rw [OMA.P_mo_284251.L_mul_M_mul_R]
      _ ≤ (OMA.P_mo_284251.L * OMA.P_mo_284251.M).rank := Matrix.rank_mul_le_left _ _
      _ ≤ OMA.P_mo_284251.M.rank := Matrix.rank_mul_le_right _ _
