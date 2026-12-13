import OMAStatements.S_mo_339522
import Mathlib.Tactic

open OMA.S_mo_339522

private theorem shapeIsDisk : DiskShelling faces outerBoundary := by
  have first : DiskShelling [upper] upper :=
    .single upper (by unfold SimplePolygon; decide)
  have second : DiskShelling [leftDigon, upper]
      [forward .leftLower, forward .rightUpper, backward .outerUpper] := by
    refine DiskShelling.attach (before := []) (arc := [forward .leftUpper])
      (after := [forward .rightUpper, backward .outerUpper]) (forward .leftLower)
      first (by decide) (by decide) ?_ (by unfold SimplePolygon; decide)
      (by unfold SimplePolygon; decide)
    intro f hf
    simp only [List.mem_singleton] at hf
    subst f
    decide
  have third : DiskShelling [rightDigon, leftDigon, upper]
      [forward .leftLower, forward .rightLower, backward .outerUpper] := by
    refine DiskShelling.attach (before := [forward .leftLower])
      (arc := [forward .rightUpper]) (after := [backward .outerUpper]) (forward .rightLower)
      second (by decide) (by decide) ?_ (by unfold SimplePolygon; decide)
      (by unfold SimplePolygon; decide)
    intro f hf
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
    rcases hf with rfl | rfl <;> decide
  refine DiskShelling.attach (before := []) (arc := [forward .leftLower, forward .rightLower])
    (after := [backward .outerUpper]) (forward .outerLower)
    third (by decide) (by decide) ?_ (by unfold SimplePolygon; decide)
    (by unfold SimplePolygon; decide)
  intro f hf
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl <;> decide

private theorem boundaryLength {α : Type} {words : Edge → List (Letter α)}
    {relator : List (Letter α)} {f : List Dart}
    (h : relator.IsRotated (boundaryWord words f) ∨
      (inverseWord relator).IsRotated (boundaryWord words f)) :
    (boundaryWord words f).length = relator.length := by
  rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [← hk, List.length_rotate]
  · rw [← hk, List.length_rotate]
    simp [inverseWord]

theorem OMA.solution : type_of% @OMA.S_mo_339522.main := by
  refine ⟨shapeIsDisk, ?_, ?_⟩
  · intro v
    cases v <;> decide
  · intro α h
    rcases h with ⟨words, relator, hNonempty, hFaces⟩
    have hu := boundaryLength (hFaces upper (by simp [faces]))
    have hl := boundaryLength (hFaces lower (by simp [faces]))
    have hLeft := boundaryLength (hFaces leftDigon (by simp [faces]))
    have hRight := boundaryLength (hFaces rightDigon (by simp [faces]))
    simp [boundaryWord, upper, lower, leftDigon, rightDigon, forward, backward, inverseWord]
      at hu hl hLeft hRight
    have hOuter : 0 < (words .outerUpper).length :=
      List.length_pos_iff.mpr (hNonempty Edge.outerUpper)
    omega
