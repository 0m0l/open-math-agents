import OMAStatements.S_arxiv_2107_08521
import Mathlib

-- Lemma lem:K_i-prod of arXiv:2107.08521 is inconsistent: at j = 1 the listed entries give
-- 𝒥 = π • R with R = [[4,3,-1,3,1],[3,4,-1/2,2,2],[-1,-1/2,2,-2,0],[3,2,-2,4,1/2],[1,2,0,1/2,2]],
-- so det 𝒥 = π⁵ det R = 35/4 π⁵, while the printed formula gives 140/64 π⁵ = 35/16 π⁵.
-- (Exact rational computation: for j = 1, 2, 1/2 the true determinant is 4 times the formula.)

namespace OMA.Proof_arxiv_2107_08521

open Real OMA.S_arxiv_2107_08521

noncomputable def R : Matrix (Fin 5) (Fin 5) ℝ :=
  !![4, 3, -1, 3, 1;
     3, 4, -1/2, 2, 2;
     -1, -1/2, 2, -2, 0;
     3, 2, -2, 4, 1/2;
     1, 2, 0, 1/2, 2]

lemma J1 : Jmat 1 = π • R := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [Jmat, R] <;> ring

noncomputable def Lm : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0;
     3/4, 1, 0, 0, 0;
     -1/4, 1/7, 1, 0, 0;
     3/4, -1/7, -17/24, 1, 0;
     1/4, 5/7, 1/24, -1/41, 1]

noncomputable def Um : Matrix (Fin 5) (Fin 5) ℝ :=
  !![4, 3, -1, 3, 1;
     0, 7/4, 1/4, -1/4, 5/4;
     0, 0, 12/7, -17/14, 1/14;
     0, 0, 0, 41/48, -1/48;
     0, 0, 0, 0, 35/41]

lemma LU : R = Lm * Um := by
  ext i k
  fin_cases i <;> fin_cases k <;> simp [R, Lm, Um, Matrix.mul_apply, Fin.sum_univ_five] <;> norm_num

lemma Ltri : Lm.transpose.IsUpperTriangular := by
  intro i k hik
  fin_cases i <;> fin_cases k <;> simp_all [Lm, Matrix.transpose_apply, Fin.lt_def]

lemma Utri : Um.IsUpperTriangular := by
  intro i k hik
  fin_cases i <;> fin_cases k <;> simp_all [Um, Fin.lt_def]

lemma detR : R.det = 35 / 4 := by
  rw [LU, Matrix.det_mul, ← Matrix.det_transpose Lm, Matrix.det_of_isUpperTriangular Ltri,
    Matrix.det_of_isUpperTriangular Utri]
  simp [Lm, Um, Fin.prod_univ_five]
  norm_num

theorem not_main : ¬ (∀ j : ℝ, 0 < j →
    (Jmat j).det =
      j ^ 8 * (3 * j ^ 16 + 22 * j ^ 12 + 51 * j ^ 8 + 48 * j ^ 4 + 16) / (j ^ 4 + 1) ^ 6 *
        π ^ 5) := by
  intro h
  have h1 := h 1 one_pos
  rw [J1, Matrix.det_smul, detR, Fintype.card_fin] at h1
  have hp : π ^ 5 ≠ 0 := pow_ne_zero _ pi_pos.ne'
  apply hp
  linarith

end OMA.Proof_arxiv_2107_08521

open OMA.Proof_arxiv_2107_08521 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2107_08521.main) := not_main
