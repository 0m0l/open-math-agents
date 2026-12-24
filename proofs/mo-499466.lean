import OMAStatements.S_mo_499466
import Mathlib
-- Credit: @pankajarm

universe u

open CategoryTheory CategoryTheory.Limits Opposite in
theorem OMA.r83w7_mo499466 :
    (OMA.S_mo_499466.sourceArrow ≫ OMA.S_mo_499466.loopArrow =
      𝟙 (op WalkingReflexivePair.zero)) ∧
    (OMA.S_mo_499466.targetArrow ≫ OMA.S_mo_499466.loopArrow =
      𝟙 (op WalkingReflexivePair.zero)) ∧
    ∀ G : OMA.S_mo_499466.GraphData.{u},
      (∃ F : OMA.S_mo_499466.Shapeᵒᵖ ⥤ Type u, OMA.S_mo_499466.read F = G) ↔
        ∀ v : G.vertices, G.source (G.loop v) = v ∧ G.target (G.loop v) = v := by
  have h1 : OMA.S_mo_499466.sourceArrow ≫ OMA.S_mo_499466.loopArrow =
      𝟙 (op WalkingReflexivePair.zero) := rfl
  have h2 : OMA.S_mo_499466.targetArrow ≫ OMA.S_mo_499466.loopArrow =
      𝟙 (op WalkingReflexivePair.zero) := rfl
  refine ⟨h1, h2, fun G => ⟨?_, ?_⟩⟩
  · rintro ⟨F, rfl⟩ v
    constructor
    · change (F.map OMA.S_mo_499466.loopArrow.op ≫ F.map OMA.S_mo_499466.sourceArrow.op) v = v
      rw [← F.map_comp, ← op_comp, h1]
      rw [op_id, F.map_id]; rfl
    · change (F.map OMA.S_mo_499466.loopArrow.op ≫ F.map OMA.S_mo_499466.targetArrow.op) v = v
      rw [← F.map_comp, ← op_comp, h2]
      rw [op_id, F.map_id]; rfl
  · intro h
    refine ⟨unopUnop _ ⋙ reflexivePair (C := Type u) (A := G.edges) (B := G.vertices)
      (↾G.source) (↾G.target) (↾G.loop) (by ext v; exact (h v).1) (by ext v; exact (h v).2), rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_499466.main := OMA.r83w7_mo499466
