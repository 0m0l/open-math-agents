import OMAStatements.S_mo_290855
import Mathlib

namespace OMA.S_mo_290855

lemma gram_eq (x y : Oct) : octGram x y = (columns x).transpose * columns y := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [octGram, polar, octMul, octStar, P, octJ, columns, coeff, Matrix.mul_apply,
      Fin.sum_univ_four] <;> ring

end OMA.S_mo_290855

open OMA.S_mo_290855 in
theorem OMA.solution : type_of% @OMA.S_mo_290855.main := by
  intro x y z
  simp only [gram_eq, OMA.S_mo_290855.comm, tangent, sub_eq_add_neg, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.zero_mul, Matrix.mul_zero,
    zero_add, add_zero, neg_zero]
  congr 1 <;>
  simp only [Matrix.transpose_add, Matrix.transpose_neg, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_assoc,
    Matrix.mul_add, Matrix.add_mul] <;>
  first | abel | noncomm_ring
