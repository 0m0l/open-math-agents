import OMAStatements.S_mo_406751
import Mathlib

-- The multiset image of S under an injective map is the underlying multiset of
-- S.map, and S.map = S.image for an embedding; so the multiset equation is S = S.image π.

theorem OMA.solution : type_of% @OMA.S_mo_406751.main := by
  intro n π S
  have h1 : S.val.map π = (S.map π.toEmbedding).val := rfl
  rw [Multiset.map_id', h1, Finset.val_inj, Finset.map_eq_image]
  exact eq_comm
