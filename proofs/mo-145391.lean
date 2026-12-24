import OMAStatements.S_mo_145391
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_145391.main := by
  intro V W X _ _ G H K f π choices hπ hadj
  rw [Finset.all_card_le_biUnion_card_iff_exists_injective]
  constructor
  · rintro ⟨g, hg, hgc⟩
    exact ⟨⟨g, fun huv => hadj _ _ huv _ (hgc _) _ (hgc _)⟩, hg, hgc, fun v => hπ v _ (hgc v)⟩
  · rintro ⟨g, hg, hgc, -⟩
    exact ⟨g, hg, hgc⟩
