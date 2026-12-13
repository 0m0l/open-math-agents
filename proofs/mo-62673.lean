import OMAStatements.S_mo_62673
open OMA.S_mo_62673
-- Pullbacks are FiberBundle.pullback instances; the counterexample chain is a single constant 2-simplex,
-- and simp (with ContinuousMap.const_comp and Fin.sum_univ_succ) computes both boundaries.
theorem OMA.solution : type_of% @OMA.S_mo_62673.main := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ => ⟨(⟨.pullback ·⟩), fun _ => ⟨.pullback (ContinuousMap.mk Subtype.val)⟩⟩, fun _ _ x => ⟨.single (.const _ x) 1, ?_, ⟨.const _ x, ?_, stdSimplex.vertex 0, rfl⟩, ?_⟩⟩ <;> simp [boundary, Fin.sum_univ_succ, imageSupport]
