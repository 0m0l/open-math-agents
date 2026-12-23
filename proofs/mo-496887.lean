import OMAStatements.S_mo_496887
import Mathlib

open Matrix in
open scoped ComplexOrder Matrix.Norms.L2Operator in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496887.main) := by
  intro h
  let d : OMA.S_mo_496887.Qubits 1 → ℂ := fun x => if x.1.val = x.2.val then 1 / 2 else 0
  have hd0 : ∀ x, 0 ≤ d x := by
    intro x; simp only [d]; split_ifs
    · exact div_nonneg zero_le_one zero_le_two
    · exact le_rfl
  have hmarg : OMA.S_mo_496887.marginal (diagonal d) = diagonal (fun _ => (1 / 2 : ℂ)) := by
    ext a a'
    simp only [OMA.S_mo_496887.marginal, diagonal_apply, Prod.mk.injEq, and_true, d]
    fin_cases a <;> fin_cases a' <;> simp [Fin.sum_univ_two]
  have hm : (diagonal (fun _ => (1 / 2 : ℂ)) : Matrix (Fin (2 ^ 1)) (Fin (2 ^ 1)) ℂ) ≠ 0 := by
    intro h0
    have := congrFun (congrFun h0 0) 0
    simp at this
  have hexp : ∀ i, OMA.S_mo_496887.expectation (diagonal d) i = 0 := by
    intro i
    simp only [OMA.S_mo_496887.expectation, trace, diag_apply, diagonal_mul, of_apply, d,
      Fintype.sum_prod_type, if_true]
    fin_cases i <;> simp [Fin.sum_univ_two, OMA.S_mo_496887.pauli]
  have hnot := h 1 (diagonal d) (PosSemidef.diagonal hd0) (by
      simp [trace, d, Fintype.sum_prod_type, Fin.sum_univ_two]; norm_num)
    (by rw [hmarg]; exact (posDef_diagonal_iff).mpr (fun _ => by norm_num))
    (by
      rw [hmarg]
      simp only [hexp, norm_zero]
      norm_num)
  have := (posDef_diagonal_iff.mp hnot) (0, 1)
  simp [d] at this

