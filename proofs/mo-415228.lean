import OMAStatements.S_mo_415228
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_415228.main := by
  refine ⟨fun P => ⟨fun h => ?_, fun h => ?_⟩, ?_, ?_⟩
  · classical
    refine ⟨Nat.find h, ⟨Nat.find_spec h, fun y hy => Nat.find_min h hy⟩, ?_⟩
    rintro x ⟨hx, hmin⟩
    apply le_antisymm
    · by_contra hlt
      exact hmin _ (not_le.mp hlt) (Nat.find_spec h)
    · exact Nat.find_min' h hx
  · obtain ⟨x, ⟨hx, -⟩, -⟩ := h
    exact ⟨x, hx⟩
  · refine ⟨fun x y => (x, y) ∈ ({(0, 0), (0, 1), (1, 0)} : Finset (Fin 2 × Fin 2)), ?_⟩
    simp only [ExistsUnique]
    decide
  · refine ⟨fun x y => (x, y) ∈ ({(0, 1), (0, 2), (1, 0)} : Finset (Fin 3 × Fin 3)), ?_⟩
    simp only [ExistsUnique]
    decide
