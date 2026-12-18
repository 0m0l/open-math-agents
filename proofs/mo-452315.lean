import OMAStatements.S_mo_452315
open OMA.S_mo_452315

-- Off-diagonal entries vanish by omega on the column norm equations; diagonal signs then follow.
set_option maxHeartbeats 0 in
theorem OMA.solution : type_of% @OMA.S_mo_452315.main := by
  have p : ∀ s, (signMat s).transpose * D * signMat s = D ∧ ((signMat s).det = 1 ↔ evenSign s) := by
    simp only [signMat, Matrix.det_diagonal, evenSign]; decide +kernel
  refine ⟨fun A => ⟨fun ⟨h, d⟩ => ?_, fun ⟨s, hs, e⟩ => e ▸ ⟨(p s).1, (p s).2.2 hs⟩⟩, by decide +kernel, by unfold evenSign; decide +kernel⟩
  have E (j) := congrFun (congrFun h j) j
  simp [D, Matrix.mul_apply, Fin.sum_univ_five] at E
  ring_nf at E
  have z (i j) (H : i ≠ j) : A i j = 0 := by
    have e := E j
    have := fun k => Int.natAbs_le_self_sq (A k j)
    simp [Fin.forall_fin_succ, abs_le] at this
    fin_cases i <;> fin_cases j <;> simp at H e this ⊢ <;> omega
  have e : A = signMat fun i => if 0 < A i i then 0 else 1 := by
    ext i j
    have e := E j
    simp [signMat, Matrix.diagonal_apply]
    fin_cases i <;> fin_cases j <;> simp [z] at e ⊢ <;> split_ifs <;> omega
  exact ⟨_, (p _).2.1 (e ▸ d), e⟩
