import OMAStatements.S_mo_151260
import Mathlib.GroupTheory.Subgroup.Centralizer

open OMA.S_mo_151260

theorem OMA.solution : type_of% @OMA.S_mo_151260.main := by
  classical
  intro G _ h
  push_neg at h
  obtain ⟨x, y, hxy⟩ := h
  let H : Subgroup G := Subgroup.centralizer {x}
  have hx : x ∈ H := Subgroup.mem_centralizer_singleton_iff.mpr rfl
  refine ⟨H, ?_, ?_⟩
  · intro hb
    rw [hb, Subgroup.mem_bot] at hx
    exact hxy (by simp [hx])
  · intro ht
    have hy : y ∈ H := ht ▸ Subgroup.mem_top y
    exact hxy (Subgroup.mem_centralizer_singleton_iff.mp hy).symm
