import OMAStatements.S_mo_136819

open OMA.S_mo_136819

theorem OMA.solution : type_of% @OMA.S_mo_136819.main := by
  classical
  have mem_boundary (N : ℕ) (σ : Finset (Fin N)) :
      σ ∈ boundaryComplex N ↔ σ ≠ Finset.univ := by
    simp [boundaryComplex, Finset.mem_powerset]
  refine ⟨?_, ?_, ?_⟩
  · intro N
    constructor
    · unfold boundaryComplex
      rw [Finset.card_erase_of_mem (Finset.mem_powerset_self _), Finset.card_powerset]
      simp
    · intro σ hσ τ hτσ
      apply (mem_boundary N τ).2
      intro hτ
      apply (mem_boundary N σ).1 hσ
      exact Finset.Subset.antisymm (Finset.subset_univ _) (hτ ▸ hτσ)
  · intro N K hK
    have hsub : K ⊆ boundaryComplex N := by
      intro σ hσ
      exact (mem_boundary N σ).2 (fun h => hK (h ▸ hσ))
    refine ⟨hsub, ?_⟩
    rintro x ⟨hx, hsum, σ, hσ, hsupp⟩
    refine ⟨hx, hsum, ?_⟩
    by_contra h
    apply (mem_boundary N σ).1 (hsub hσ)
    apply Finset.eq_univ_of_forall
    intro i
    exact hsupp i (fun hi => h ⟨i, hi⟩)
  · intro N K τ hτ
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.1 hτ
    apply (mem_boundary (N + 1) _).2
    intro h
    have hlast : Fin.last N ∈ σ.image Fin.castSucc := h.symm ▸ Finset.mem_univ _
    obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hlast
    exact Fin.castSucc_ne_last i hi
