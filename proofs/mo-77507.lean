import OMAStatements.S_mo_77507

/-!
Source: https://mathoverflow.net/questions/77507
Credit: @Kay0k1

Three-strand matrix model: the unreduced Burau blocks obey the braid relation and are invertible for unit parameter (given inverse). No identification with an F1 group.
-/

open OMA.S_mo_77507

theorem OMA.solution : type_of% @OMA.S_mo_77507.main := by
  intro R _ t u h A B
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A,B,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring
  · simp [A,B,Matrix.det_fin_three,h]
