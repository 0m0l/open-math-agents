import OMAStatements.S_mo_136819

open OMA.S_mo_136819

theorem OMA.solution : type_of% @OMA.S_mo_136819.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro N
    constructor
    · rw [boundaryComplex, Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.Subset.refl _)),
        Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
    · intro σ hσ τ hτσ
      rw [boundaryComplex, Finset.mem_erase, Finset.mem_powerset] at hσ ⊢
      refine ⟨fun hτ => hσ.1 (Finset.eq_univ_of_forall fun x => hτσ (hτ ▸ Finset.mem_univ x)),
        Finset.subset_univ _⟩
  · intro N K hnot
    constructor
    · intro σ hσ
      rw [boundaryComplex, Finset.mem_erase, Finset.mem_powerset]
      exact ⟨fun heq => hnot (heq ▸ hσ), Finset.subset_univ _⟩
    · rintro x ⟨hnn, hsum, σ, hσ, hsupp⟩
      refine ⟨hnn, hsum, ?_⟩
      have hne : σ ≠ Finset.univ := fun heq => hnot (heq ▸ hσ)
      have hex : ∃ i : Fin N, i ∉ σ := by
        by_contra hall
        push Not at hall
        exact hne (Finset.eq_univ_of_forall hall)
      obtain ⟨i, hi⟩ := hex
      refine ⟨i, ?_⟩
      by_contra hxi
      exact hi (hsupp i hxi)
  · intro N K σ' hσ'
    rw [Finset.mem_image] at hσ'
    obtain ⟨σ, _, rfl⟩ := hσ'
    rw [boundaryComplex, Finset.mem_erase, Finset.mem_powerset]
    refine ⟨?_, Finset.subset_univ _⟩
    intro heq
    have hmem : Fin.last N ∈ σ.image Fin.castSucc := heq ▸ Finset.mem_univ (Fin.last N)
    rw [Finset.mem_image] at hmem
    obtain ⟨i, _, hi⟩ := hmem
    exact (Fin.castSucc_lt_last i).ne hi
