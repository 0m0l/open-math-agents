import OMAStatements.S_arxiv_1905_04761
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_04761.main := by
  intro V _ _ L _proper j hj hjn
  constructor
  · intro h s hs
    obtain ⟨hne, hnot⟩ := hs
    by_contra hlt
    push Not at hlt
    have hc := Finset.card_compl s
    have hsle : s.card ≤ Fintype.card V := Finset.card_le_univ s
    have htj : sᶜ.card ≤ j := by omega
    obtain ⟨u, hsu, hu⟩ := Finset.exists_superset_card_eq htj hjn
    have huL : u ∈ L := h u hu
    have hmem : u ∈ L.faces := huL
    have := (L.isRelLowerSet_faces hmem).2 hsu (Finset.nonempty_iff_ne_empty.2 hne)
    exact hnot this
  · intro h s hs
    by_contra hsL
    have hsne : s.Nonempty := Finset.card_pos.1 (by omega)
    have hd : sᶜ ∈ OMA.S_arxiv_1905_04761.dualFaces L := by
      refine ⟨?_, ?_⟩
      · rw [compl_compl]; exact Finset.nonempty_iff_ne_empty.1 hsne
      · rw [compl_compl]; exact hsL
    have := h _ hd
    have hc := Finset.card_compl s
    have hsle : s.card ≤ Fintype.card V := Finset.card_le_univ s
    omega
