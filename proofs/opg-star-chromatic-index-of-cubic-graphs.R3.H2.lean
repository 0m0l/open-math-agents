import OMAReductions.R_opg_star_chromatic_index_of_cubic_graphs_R3
import Mathlib

theorem OMA.solution : OMA.R_opg_star_chromatic_index_of_cubic_graphs_R3.H2 := by
  unfold OMA.R_opg_star_chromatic_index_of_cubic_graphs_R3.H2
  classical
  intro n m G hdeg x
  obtain ⟨a, b, hab⟩ := G.exists_isLink_of_mem_edgeSet x.prop
  obtain ⟨S, hSdef⟩ : ∃ S : Set (Fin m),
      S = (G.incidenceSet a \ {x.val}) ∪ (G.incidenceSet b \ {x.val}) := ⟨_, rfl⟩
  have hxa : x.val ∈ G.incidenceSet a := hab.inc_left
  have hxb : x.val ∈ G.incidenceSet b := hab.inc_right
  have hA : (G.incidenceSet a \ {x.val}).ncard ≤ 2 := by
    have h3 := hdeg a
    first
      | (rw [Set.ncard_sdiff_singleton_of_mem hxa]; omega)
      | (rw [Set.ncard_diff_singleton_of_mem hxa]; omega)
  have hB : (G.incidenceSet b \ {x.val}).ncard ≤ 2 := by
    have h3 := hdeg b
    first
      | (rw [Set.ncard_sdiff_singleton_of_mem hxb]; omega)
      | (rw [Set.ncard_diff_singleton_of_mem hxb]; omega)
  have hS : S.ncard ≤ 4 := by
    rw [hSdef]
    exact (Set.ncard_union_le _ _).trans (by omega)
  have hSf : S.Finite := Set.toFinite S
  refine ⟨hSf.toFinset.subtype (· ∈ G.edgeSet), ?_, ?_⟩
  · calc (hSf.toFinset.subtype (· ∈ G.edgeSet)).card
        ≤ hSf.toFinset.card :=
          (Finset.card_subtype _ _).le.trans (Finset.card_filter_le _ _)
      _ = S.ncard := (Set.ncard_eq_toFinset_card S hSf).symm
      _ ≤ 4 := hS
  · rintro y hxy ⟨v, hxv, hyv⟩
    rw [Finset.mem_subtype, Set.Finite.mem_toFinset, hSdef]
    simp only [Set.mem_union, Set.mem_diff, Set.mem_singleton_iff, Graph.mem_incidenceSet]
    have hne : y.val ≠ x.val := fun h => hxy (Subtype.ext h).symm
    rcases hxv.eq_or_eq_of_isLink hab with h | h
    · rw [h] at hyv
      exact Or.inl ⟨hyv, hne⟩
    · rw [h] at hyv
      exact Or.inr ⟨hyv, hne⟩
