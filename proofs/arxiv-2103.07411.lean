import OMAStatements.S_arxiv_2103_07411

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_07411.main := by
  intro m n r d e x y hx hy
  obtain ⟨p, hp, hne⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (weightedHomogeneousSubmodule ℂ OMA.S_arxiv_2103_07411.blockWeight (d, e))
    (fun i : Fin r => (aeval (R := ℂ) (Sum.elim (x i) (y i))).toLinearMap) (by
      intro i
      obtain ⟨k, hk⟩ := Function.ne_iff.mp (hx i)
      obtain ⟨l, hl⟩ := Function.ne_iff.mp (hy i)
      refine ⟨X (Sum.inl k) ^ d * X (Sum.inr l) ^ e, ?_, ?_⟩
      · rw [mem_weightedHomogeneousSubmodule]
        have h1 := ((isWeightedHomogeneous_X ℂ OMA.S_arxiv_2103_07411.blockWeight
          (Sum.inl k : Fin (m+1) ⊕ Fin (n+1))).pow d)
        have h2 := ((isWeightedHomogeneous_X ℂ OMA.S_arxiv_2103_07411.blockWeight
          (Sum.inr l : Fin (m+1) ⊕ Fin (n+1))).pow e)
        have := h1.mul h2
        simpa [OMA.S_arxiv_2103_07411.blockWeight] using this
      · simp at hk hl ⊢
        exact ⟨fun h => absurd h hk, fun h => absurd h hl⟩)
  refine ⟨p, (mem_weightedHomogeneousSubmodule _ _ _ _).mp hp, fun i => ?_⟩
  simpa using hne i
