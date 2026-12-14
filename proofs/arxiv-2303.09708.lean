import OMAStatements.S_arxiv_2303_09708
import Mathlib

open OMA.S_arxiv_2303_09708 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2303_09708.main := by
  intro n _
  have hA : (A n).val = !![1, 1 + 2 * Real.cos (Real.pi / n); 0, 1] := rfl
  have hC : C.val = !![-1, 1; -1, 0] := rfl
  have hR : R.val = !![0, -1; 1, 0] := rfl
  constructor
  · show A n * (C * R) = (C * R) * A n
    apply Subtype.ext
    show (A n).val * (C.val * R.val) = (C.val * R.val) * (A n).val
    rw [hA, hC, hR]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> try ring
  · have key : C * (R * A n) = A n * C * R := by
      apply Subtype.ext
      show C.val * (R.val * (A n).val) = (A n).val * C.val * R.val
      rw [hA, hC, hR]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> try ring
    have e : R * A n * R⁻¹ = C⁻¹ * (C * (R * A n)) * R⁻¹ := by group
    rw [e, key]
    group
