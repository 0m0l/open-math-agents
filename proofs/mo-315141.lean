import OMAStatements.S_mo_315141
open OMA.S_mo_315141

-- Unfold e and let simp evaluate everything: abs_ite, tsum_ite_eq, and the range of the indicator is {1, 0}.
theorem OMA.solution : type_of% @OMA.S_mo_315141.main := by
  refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩, fun p q _ hq => ?_, ?_⟩ <;> simp [MemLpLqFinite, MemLpLInf, e, abs_ite, Set.range_ite_const, summable_const_iff, (exists_ne _).imp fun _ => Ne.symm]
  simp [(by linarith : q ≠ 0), summable_const_iff]
