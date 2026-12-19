import OMAStatements.S_mo_342733

open OMA.S_mo_342733

theorem OMA.solution : type_of% @OMA.S_mo_342733.main := by
  intro n a b c hab _
  have h : a ≠ b := by omega
  refine ⟨?_, ?_, fun t => ?_⟩
  · have ne (x y : Bool) : ((x,a) : Label n) ≠ (y,b) := by simp [h]
    simp [rep, Matrix.det_permutation, perm, Equiv.Perm.sign_swap (ne false c),
      Equiv.Perm.sign_swap (ne true (!c))]
  -- The same cases give preservation of opposite labels and the action on eigenvalues.
  all_goals
    rintro ⟨d,i⟩
    by_cases ha : i = a <;> by_cases hb : i = b <;> cases c <;> cases d <;>
      simp_all [perm, opp, val, reflect, Equiv.Perm.mul_apply, Equiv.swap_apply_def, h.symm]
