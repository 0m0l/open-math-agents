import OMAStatements.S_mo_290982
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290982.main) := by
  rintro ⟨-, h⟩
  have h1 : (4:ℤ) ∈ AddSubgroup.closure ((∅ : Set ℤ) ∪ {2}) := by
    rw [Set.empty_union, AddSubgroup.mem_closure_singleton]
    exact ⟨2, by norm_num⟩
  have h2 : (4:ℤ) ∉ AddSubgroup.closure (∅ : Set ℤ) := by
    rw [AddSubgroup.closure_empty, AddSubgroup.mem_bot]; norm_num
  have h3 := h ∅ 2 4 h1 h2
  rw [Set.empty_union, AddSubgroup.mem_closure_singleton] at h3
  obtain ⟨n, hn⟩ := h3
  simp at hn
  omega
