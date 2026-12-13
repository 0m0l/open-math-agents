import OMAStatements.S_mo_371576
open CategoryTheory
-- Term-mode proof; composites are filled by l followed by beta.app X, and IsIso.out already is a filler of the identity.
theorem OMA.solution : type_of% @OMA.S_mo_371576.main := fun F G H α β =>
  ⟨fun h X Y f => have := h f; ⟨_, (CommSq.mk (α.naturality f).symm).fac_left, CommSq.fac_right _⟩,
   fun X Y f l m ⟨a, b⟩ ⟨c, d⟩ => ⟨by simp [c, ← a], by simp [d, ← b]⟩,
   fun ha _ X Y f => let ⟨l, a, b⟩ := ha f; ⟨l ≫ β.app X, by simp [← a], by simp [← b]⟩,
   ⟨fun h X Y f => ⟨h f⟩, fun h X Y f => (h f).1⟩,
   fun h X Y f => have := h f; ⟨_, ⟨IsIso.hom_inv_id_assoc _ _, by simp⟩, fun l hl => by simp [← hl.1]⟩⟩
