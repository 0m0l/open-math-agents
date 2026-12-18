import OMAStatements.S_mo_487358
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_487358.main := by
  refine ⟨⟨Sum.inl ()⟩, ⟨fun x => x.elim, rfl⟩, ?_⟩
  rintro ⟨s, hs⟩
  rcases s with u | e
  · cases u; exact absurd hs (by decide)
  · exact e.elim
