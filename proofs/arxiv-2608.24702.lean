import OMAStatements.S_arxiv_2608_24702

open OMA.S_arxiv_2608_24702 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_24702.main := by
  intro n k _ _ f _ x
  congr 1
  unfold hilbertSchmidtSq
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Fin.consEquiv fun _ => Fin n) _ _ ?_).symm
  rintro ⟨i, j⟩
  rw [iteratedFDeriv_succ_apply_left]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero]
  rfl
