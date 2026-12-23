import OMAStatements.S_mo_473435
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_473435.main := by
  refine ⟨ℕ, fun a b => b ≤ a, fun n => Set.Iic n, fun n => Set.Iic_subset_Iic.2 (by omega), fun n => ⟨n, le_refl n, fun y hy => ⟨y, hy, hy, le_refl y⟩⟩, ?_⟩
  rintro ⟨x, -, h⟩
  obtain ⟨z, -, h1, h2⟩ := h (x+1) (Set.mem_iUnion.2 ⟨x+1, Set.mem_Iic.2 le_rfl⟩)
  omega
