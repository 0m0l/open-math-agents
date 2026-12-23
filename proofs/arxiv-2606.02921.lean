import OMAStatements.S_arxiv_2606_02921

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_02921.main := by
  intro V _ _ _ B hAlt hNondeg K
  constructor
  · intro hK
    obtain ⟨S, hKS, hIso, hMax⟩ := exists_maximal_ge_of_wellFoundedGT
      (fun S : Submodule ℂ V => S ≤ B.orthogonal S) (B.orthogonal K) (B.orthogonal_le hK)
    have hSK : S ≤ K := by
      rw [← B.orthogonal_orthogonal hNondeg hAlt.isRefl K]
      exact hIso.trans (B.orthogonal_le hKS)
    refine ⟨S, hSK, le_antisymm hIso ?_⟩
    intro x hx
    -- Adjoining a vector of the orthogonal complement preserves isotropy.
    let L := Submodule.span ℂ ({x} : Set V)
    have hxL : x ∈ L := Submodule.subset_span (Set.mem_singleton x)
    have hL : L ≤ B.orthogonal S :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hx)
    have hLL : L ≤ B.orthogonal L := by
      apply Submodule.span_le.mpr
      rw [Set.singleton_subset_iff]
      change x ∈ L.orthogonalBilin B
      rw [LinearMap.orthogonal_span_singleton_eq_to_lin_ker, LinearMap.mem_ker]
      exact hAlt.self_eq_zero x
    have flip_le {P Q : Submodule ℂ V} (h : P ≤ B.orthogonal Q) :
        Q ≤ B.orthogonal P :=
      (B.le_orthogonal_orthogonal hAlt.isRefl).trans (B.orthogonal_le h)
    have hTS : S ⊔ L ≤ B.orthogonal S := sup_le hIso hL
    have hTL : S ⊔ L ≤ B.orthogonal L := sup_le (flip_le hL) hLL
    have hT : S ⊔ L ≤ B.orthogonal (S ⊔ L) := sup_le (flip_le hTS) (flip_le hTL)
    have hLS : L ≤ S := le_sup_right.trans (hMax hT le_sup_left)
    exact hLS hxL
  · rintro ⟨S, hSK, hS⟩
    exact (B.orthogonal_le hSK).trans (hS.ge.trans hSK)
