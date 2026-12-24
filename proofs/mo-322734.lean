import OMAStatements.S_mo_322734

-- The directed 3-cycle needs 3 colours for a majority colouring (each vertex has one in-edge, so
-- its in-neighbour must get a different colour), but adding the edge (0, 2) allows 2 colours.
-- Same witness as the merged proof. All colourings with fewer colours are ruled out by `decide`.

open OMA.S_mo_322734

theorem OMA.solution : type_of% @OMA.S_mo_322734.main := by
  refine ⟨3, {(0, 1), (1, 2), (2, 0)}, by decide, 0, 2, by decide, by decide, 3, 2,
    ⟨⟨by decide, ![0, 1, 2], ?_⟩, ?_⟩, ⟨⟨by decide, ![0, 1, 1], ?_⟩, ?_⟩, by decide⟩ <;>
  try (rintro k ⟨hk, c, hc⟩; by_contra! h; interval_cases k <;> revert c)
  all_goals unfold majorityColouring; decide
