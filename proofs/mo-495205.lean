import OMAStatements.S_mo_495205
import Mathlib
open Function

theorem OMA.solution : type_of% @OMA.S_mo_495205.main := by
  intro K E R W _ _ _ _ _ _ _ n v u F A split compat J b r i
  classical
  dsimp only
  constructor
  · have h := (split.collectedBasis b).linearIndependent.comp
        (Subtype.val : {p : Sigma J // i ≤ u p.1 (v r)} → Sigma J) Subtype.val_injective
    simpa [comp_def] using h
  · rw [compat]
    apply le_antisymm
    · apply Submodule.span_le.2
      rintro _ ⟨p, rfl⟩
      exact (le_iSup (fun w : {w : W // i ≤ u w (v r)} => A w.1) ⟨p.1.1, p.2⟩) (b p.1.1 p.1.2).2
    · apply iSup_le
      intro w
      have he : Submodule.map (A w.1).subtype (Submodule.span K (Set.range (b w.1))) = A w.1 := by simp [(b w.1).span_eq]
      rw [← he, Submodule.map_span]
      apply Submodule.span_mono
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨⟨⟨w.1, j⟩, w.2⟩, rfl⟩
