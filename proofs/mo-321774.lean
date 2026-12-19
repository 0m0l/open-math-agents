import OMAStatements.S_mo_321774
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_321774.main := by
  intro V _ _ G _ hcard hore
  have hcomm : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj w v := by
    intro u v huv hna
    have hsub : G.neighborFinset u ∪ G.neighborFinset v ⊆ (Finset.univ.erase u).erase v := by
      intro w hw
      simp only [Finset.mem_union, mem_neighborFinset, Finset.mem_erase, Finset.mem_univ,
        and_true] at hw ⊢
      rcases hw with huw | hvw
      · exact ⟨fun h => hna (h ▸ huw), (G.ne_of_adj huw).symm⟩
      · exact ⟨(G.ne_of_adj hvw).symm, fun h => hna (h ▸ hvw.symm)⟩
    have hcard_er : ((Finset.univ.erase u).erase v).card = Fintype.card V - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
      omega
    have hunion : (G.neighborFinset u ∪ G.neighborFinset v).card ≤ Fintype.card V - 2 :=
      (Finset.card_le_card hsub).trans_eq hcard_er
    have hsum := Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
    have hdeg := hore u v huv hna
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree] at hdeg
    have hinter : 0 < (G.neighborFinset u ∩ G.neighborFinset v).card := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hinter
    simp only [Finset.mem_inter, mem_neighborFinset] at hw
    exact ⟨w, hw.1, hw.2.symm⟩
  refine ⟨hcomm, ?_⟩
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine ⟨fun u v => ?_⟩
  by_cases huv : u = v
  · subst huv; exact Reachable.refl u
  · by_cases hadj : G.Adj u v
    · exact hadj.reachable
    · obtain ⟨w, huw, hwv⟩ := hcomm u v huv hadj
      exact huw.reachable.trans hwv.reachable
