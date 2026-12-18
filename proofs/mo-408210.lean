import OMAStatements.S_mo_408210
open OMA.S_mo_408210

-- Trivial representation of the trivial group on the span of countably many basis vectors: the coordinate
-- forms span a space of rank at most aleph0, but the dual has larger rank (rank_lt_rank_dual).
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_408210.main) := fun h => by
  have k (V : Type) [AddCommGroup V] [Module ℂ V] (b : Module.Basis ℕ ℂ V) (ht : Submodule.span ℂ (Set.range b.coord) = ⊤) : False := by
    have := rank_span_le (R := ℂ) (Set.range b.coord)
    rw [ht, rank_top] at this
    exact not_lt.2 (this.trans (Cardinal.mk_range_le.trans_eq b.mk_eq_rank'')) (rank_lt_rank_dual (b.mk_eq_rank''.symm.trans Cardinal.mk_nat).ge)
  exact k _ _ (h _ _ _ _ (by simp) (by simp) (by simp) _ (by simp) ⟨ℕ, inferInstance, ⟨Finsupp.basisSingleOne⟩⟩ _ _ (Finsupp.basisSingleOne.map (LinearEquiv.ofTop (fixed ⊤ ⊤ () (1 : Representation ℂ _ (ℕ →₀ ℂ))) (eq_top_iff.2 fun w _ g => rfl)).symm))
