import OMAStatements.S_mo_158091

theorem OMA.solution : type_of% @OMA.S_mo_158091.main := by
  intro I A
  refine ⟨Set (Σ i, A i), fun i => ⟨fun e => ?_⟩⟩
  apply Function.cantor_injective (fun s : Set (Σ i, A i) => (⟨i, e.symm s⟩ : Σ i, A i))
  intro s t h
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and] at h
  exact e.symm.injective h
