import OMAStatements.S_mo_248350
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_248350.main := by
  intro L E R L' E' R' _ _ _ _ _ _ S T nuL nuE h
  have key : ∀ y, nuE y + nuE y = 0 ↔ ∃ z, nuL (S.eta (S.i y)) = z + z := by
    intro y
    rw [← map_add, S.double, h, T.pinch]
  have ht : ∀ x, x + x = 0 → ∃ y, S.i y = x := fun x hx => (S.restrict x).1 hx
  have hi : ∀ y, S.i y + S.i y = 0 := fun y => (S.restrict _).2 ⟨y, rfl⟩
  refine ⟨⟨fun H x hx => ?_, fun H y => (key y).2 (H _ (hi y))⟩, fun x hx hn => ?_⟩
  · obtain ⟨y, rfl⟩ := ht x hx
    exact (key y).1 (H y)
  · obtain ⟨y, rfl⟩ := ht x hx
    refine ⟨y, rfl, fun c => hn ((key y).1 c), ?_⟩
    have h4 : (y + y) + (y + y) = 0 := by
      rw [S.double (y + y), map_add S.i, hi, map_zero, map_zero]
    have := congrArg nuE h4
    simpa only [map_add, map_zero] using this
