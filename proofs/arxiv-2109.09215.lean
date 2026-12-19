import OMAStatements.S_arxiv_2109_09215
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_09215.main := by
  intro L _ _ ⟨a, b, c, h⟩
  by_contra hc
  push_neg at hc
  have : Fintype L := Fintype.ofFinite L
  haveI : Nonempty L := ⟨a⟩
  letI : BoundedOrder L := Fintype.toBoundedOrder L
  apply h
  apply le_antisymm _ (le_inf (sup_le inf_le_left inf_le_left) (sup_le (inf_le_right.trans le_sup_left) (inf_le_right.trans le_sup_right)))
  obtain ⟨s, hs, hirr⟩ := exists_supIrred_decomposition (a ⊓ (b ⊔ c))
  rw [← hs]
  refine Finset.sup_le fun p hp => ?_
  have hp' : p ≤ a ⊓ (b ⊔ c) := hs ▸ Finset.le_sup (f := id) hp
  rcases (hc p (hirr hp)).2 (le_inf_iff.1 hp').2 with h1 | h1
  · exact le_sup_of_le_left (le_inf (le_inf_iff.1 hp').1 h1)
  · exact le_sup_of_le_right (le_inf (le_inf_iff.1 hp').1 h1)
