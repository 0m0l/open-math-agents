import OMAStatements.S_mo_483788

/-!
Proof for MathOverflow 483788: `bipartiteDouble E` is 2-colorable, has block adjacency
matrix `Matrix.fromBlocks 0 (digraphAdj E) (digraphAdj E).transpose 0`, preserves
out-degrees and in-degrees, and has left-to-right perfect matchings in bijection with
permutation cycle covers of `E`.
Credit: @yhay81
-/

open OMA.S_mo_483788

theorem OMA.solution : type_of% @OMA.S_mo_483788.main := by
  intro V _ _ E _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Sum.isLeft, ?_⟩
    rintro (u | u) (v | v) h <;> simp [bipartiteDouble] at h ⊢
  · ext (u | u) (v | v) <;> simp [bipartiteAdj, digraphAdj, Matrix.fromBlocks]
  · intro u
    symm
    refine Finset.card_bij (fun v _ => Sum.inr v) ?_ ?_ ?_
    · intro v hv
      rw [Finset.mem_filter] at hv ⊢
      exact ⟨Finset.mem_univ _, hv.2⟩
    · intro v₁ _ v₂ _ h
      exact Sum.inr.inj h
    · rintro (v | v) hv
      · rw [Finset.mem_filter] at hv
        exact False.elim hv.2
      · rw [Finset.mem_filter] at hv
        exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv.2⟩, rfl⟩
  · intro v
    symm
    refine Finset.card_bij (fun u _ => Sum.inl u) ?_ ?_ ?_
    · intro u hu
      rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ _, hu.2⟩
    · intro u₁ _ u₂ _ h
      exact Sum.inl.inj h
    · rintro (u | u) hu
      · rw [Finset.mem_filter] at hu
        exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu.2⟩, rfl⟩
      · rw [Finset.mem_filter] at hu
        exact False.elim hu.2
  · exact ⟨{
      toFun := fun f => ⟨f.1, f.2⟩
      invFun := fun σ => ⟨σ.1, σ.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
    }⟩
