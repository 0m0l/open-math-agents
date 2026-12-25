import OMAStatements.S_mo_158406
import Mathlib
-- Credit: @pankajarm

theorem OMA.cont158406 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : ∀ s : Set X, IsClosed s ↔ s = Set.univ ∨ s.Finite)
    (hY : ∀ s : Set Y, IsClosed s ↔ s = Set.univ ∨ s.Finite) (e : X ≃ Y) :
    Continuous e := by
  rw [continuous_iff_isClosed]
  intro s hs
  rw [hY] at hs
  rw [hX]
  rcases hs with hs | hs
  · left; simp [hs]
  · right; exact hs.preimage e.injective.injOn

theorem OMA.solution : type_of% @OMA.S_mo_158406.main := by
  intro X Y _ _ hX hY e
  have h1 := OMA.cont158406 hX hY e
  have h2 := OMA.cont158406 hY hX e.symm
  exact ⟨Homeomorph.mk e h1 h2, rfl⟩
