import OMAStatements.S_mo_508381
import Mathlib.Combinatorics.SimpleGraph.Trails

theorem OMA.solution : type_of% @OMA.S_mo_508381.main := by
  intro V _ _ hne G _ hreg u v p heul
  obtain ⟨x0⟩ := hne
  have hcard_ge : 4 ≤ Fintype.card V := by
    have hnotmem : x0 ∉ G.neighborFinset x0 := by
      simp [SimpleGraph.mem_neighborFinset]
    have hsub : insert x0 (G.neighborFinset x0) ⊆ Finset.univ := Finset.subset_univ _
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem, SimpleGraph.card_neighborFinset_eq_degree,
      hreg x0, Finset.card_univ] at h1
    omega
  have hpair_le : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two
  have hex : ∃ w : V, w ≠ u ∧ w ≠ v := by
    by_contra h
    push Not at h
    have hsub : Finset.univ ⊆ ({u, v} : Finset V) := by
      intro w _
      by_cases hwu : w = u
      · simp [hwu]
      · simp [h w hwu]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_univ] at hle
    omega
  obtain ⟨w, hwu, hwv⟩ := hex
  have heven : Even (G.degree w) := by
    rw [heul.even_degree_iff]
    intro _
    exact ⟨hwu, hwv⟩
  rw [hreg w] at heven
  exact absurd heven (by decide)
