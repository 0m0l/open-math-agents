import OMAReductions.R_oeis_a141822_R2

-- Step oeis-a141822.R2.H1: hypothesis H1 of reduction oeis-a141822.R2
-- Credit: @mihaisolomon
-- Continuant identity via 2x2 matrices: the fold is a product of symmetric matrices,
-- so the reversed list gives the transpose, and the middle block is a scaled square form.

namespace OMA.P_oeis_a141822_R2_H1

/-- The continuant matrix of one partial quotient. -/
def M (a : ℕ) : Matrix (Fin 2) (Fin 2) ℕ := !![a, 1; 1, 0]

lemma M_transpose (a : ℕ) : (M a).transpose = M a := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma fold_eq (L : List ℕ) (x y : ℕ) :
    L.foldr (fun a p => (a * p.1 + p.2, p.1)) (x, y) =
      (((L.map M).prod.mulVec ![x, y]) 0, ((L.map M).prod.mulVec ![x, y]) 1) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.foldr_cons, ih, List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
    simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma prod_reverse (L : List ℕ) :
    (L.reverse.map M).prod = ((L.map M).prod).transpose := by
  rw [Matrix.transpose_list_prod, List.map_map, List.map_reverse]
  congr 2
  apply List.map_congr_left
  intro a _
  exact (M_transpose a).symm

end OMA.P_oeis_a141822_R2_H1

open OMA.P_oeis_a141822_R2_H1 in
theorem OMA.solution : OMA.R_oeis_a141822_R2.H1 := by
  intro u c y
  rw [fold_eq, fold_eq]
  simp only [List.map_append, List.prod_append, prod_reverse]
  set P := (u.map M).prod with hP
  simp [M, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply]
  ring
