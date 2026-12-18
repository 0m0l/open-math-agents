import OMAStatements.S_mo_316946

open scoped InnerProductSpace ComplexConjugate

theorem OMA.solution : type_of% @OMA.S_mo_316946.main := by
  rintro H _ _ _ T k μ ⟨lam, ⟨f, hf, h⟩, rfl⟩
  refine ⟨f, hf, fun j r => ?_⟩
  rw [ContinuousLinearMap.add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm (T (f r)) (f j), h j r, h r j]
  split_ifs <;> simp_all
