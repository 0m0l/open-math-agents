import OMAStatements.S_mo_362799

open OMA.S_mo_362799

theorem OMA.solution : type_of% @OMA.S_mo_362799.main := by
  intro P _ _
  classical
  refine ⟨⟨fun p => Pi.single p 1, ?_⟩, ?_, ?_⟩
  · rw [eq_top_iff]
    intro f _
    have hf : f = ∑ p, f p • (Pi.single p 1 : P → ℕ) := by
      funext q
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hf]
    refine AddSubmonoid.sum_mem _ (fun p _ => AddSubmonoid.nsmul_mem _ ?_ _)
    exact AddSubmonoid.subset_closure ⟨p, rfl⟩
  · intro a b
    constructor
    · intro h
      refine ⟨b - a, ?_⟩
      funext q
      simp only [Pi.add_apply, Pi.sub_apply]
      exact (Nat.add_sub_cancel' (h q)).symm
    · rintro ⟨c, rfl⟩
      intro q
      simp
  · refine ⟨OrderEmbedding.ofMapLEIff (fun p : P => fun q : P => if q ≤ p then 1 else 0) ?_⟩
    intro p p'
    constructor
    · intro h
      have := h p
      simp only [le_refl, if_true] at this
      by_contra hn
      simp [hn] at this
    · intro h q
      by_cases hq : q ≤ p
      · simp [hq, hq.trans h]
      · simp [hq]
