import OMAStatements.S_mo_396899
open OMA.S_mo_396899

-- The counit identities at (inl bot, diag bot) and (diag bot, diag bot) force f (diag bot) to be
-- both 0 and 1; one contextual simp collapses both sums (the Path sum via Fintype.sum_eq_single).
theorem OMA.solution : type_of% @OMA.S_mo_396899.main := fun P k _ _ _ _ _ _ _ ⟨f, hf⟩ => by
  have A := hf (.inl ⊥) (diag ⊥)
  have B := hf (diag ⊥) (diag ⊥)
  simp +contextual [delta, diag, Fintype.sum_sum_type, Fintype.sum_eq_single (⟨(⊥, ⊥), .inl le_rfl⟩ : Path P), Subtype.ext_iff] at A B
  simp [A] at B
