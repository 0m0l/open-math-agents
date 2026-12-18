import OMAStatements.S_mo_177252
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_177252.main := by
  intro H F hF X Y u v hvu p
  have key : ∀ x, H.map v.left.op (H.map u.left.op x) = x := by
    intro x
    have h1 : H.map u.left.op ≫ H.map v.left.op = 𝟙 _ := by
      rw [← H.map_comp, ← op_comp, hvu, op_id, H.map_id]
    have := congrArg (fun f => f.hom x) h1
    simpa using this
  ext z
  simp only [AddSubgroup.mem_map, AddSubgroup.mem_inf, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, hF u p x hx⟩
  · rintro ⟨⟨x, rfl⟩, hz⟩
    refine ⟨x, ?_, rfl⟩
    have := hF v p _ hz
    rwa [key] at this
