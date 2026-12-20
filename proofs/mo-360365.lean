import OMAStatements.S_mo_360365
import Mathlib
open Matrix OMA.S_mo_360365
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_360365.main := by
  have e2 {R : Type} (a b c : R) : ![a, b, c] 2 = c := rfl
  refine ⟨fun n S _ A w p h => ?_, fun ⟨a, b, c⟩ t => ?_, fun p => ⟨by simp [Fintype.sum_prod_type, middle, count, weight]; ring, by simp [Fintype.sum_prod_type, largest, count, weight]; ring, fun t => ?_⟩⟩
  · ext i j
    simp only [Matrix.sum_apply, laplace, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib, h, diagonal_apply, mul_ite, mul_zero, Finset.mul_sum]
    split_ifs with hij
    · subst hij; rw [Finset.sum_comm]; simp [h, ones, Finset.sum_ite, Finset.filter_ne, Nat.cast_pred i.pos]; ring
    · simp [hij, ones]
  · rw [show laplace (adjThree (a, b, c)) = !![edge a + edge b, -edge a, -edge b; -edge a, edge a + edge c, -edge c; -edge b, -edge c, edge b + edge c] by ext i j; fin_cases i <;> fin_cases j <;> simp [laplace, adjThree, Fin.sum_univ_three]]
    cases a <;> cases b <;> cases c <;> simp only [det_fin_three, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply, of_apply, e2, cons_val_zero, cons_val_one] <;> norm_num [middle, largest, count, edge, Fin.ext_iff] <;> ring
  · rw [show (∑ e : Edges, weight p e • laplace (adjThree e)) = p • !![2, -1, -1; -1, 2, -1; -1, -1, 2] by ext i j; fin_cases i <;> fin_cases j <;> simp [Fintype.sum_prod_type, laplace, adjThree, edge, weight, Fin.sum_univ_three] <;> ring]
    simp only [det_fin_three, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, one_apply, of_apply, e2, cons_val_zero, cons_val_one]
    norm_num [Fin.ext_iff]
    ring
