import OMAStatements.S_mo_405025

open OMA.S_mo_405025

-- An equivariant map sends a fixed vertex to a fixed vertex; apply it in both directions.
theorem OMA.solution : type_of% @OMA.S_mo_405025.main := fun G _ _ T S hT hS =>
  have t {X Y H} : Dominates G X Y → Elliptic G X H → Elliptic G Y H := fun ⟨f, hf⟩ ⟨v, hv⟩ => ⟨f v, by simp [← hf, hv]⟩
  Set.ext fun _ => ⟨t (hT.2.2 S hS.1 hS.2.1), t (hS.2.2 T hT.1 hT.2.1)⟩
