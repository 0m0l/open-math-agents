import OMAStatements.S_mo_62
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_62.main := by
  intro G _ _ _ H hH
  obtain ⟨U, Z, hU, hZ, hs⟩ := hH
  have hHU : (H : Set G) ⊆ U := hs ▸ Set.inter_subset_left
  have hHZ : (H : Set G) ⊆ Z := hs ▸ Set.inter_subset_right
  have hclZ : closure (H : Set G) ⊆ Z := closure_minimal hHZ hZ
  rw [← closure_subset_iff_isClosed]
  intro g hg
  have hN : IsOpen {x : G | x⁻¹ * g ∈ U} :=
    hU.preimage (by fun_prop)
  have hgN : g ∈ {x : G | x⁻¹ * g ∈ U} := by
    simp only [Set.mem_setOf_eq, inv_mul_cancel]
    exact hHU H.one_mem
  obtain ⟨h, hhN, hhH⟩ := mem_closure_iff.mp hg _ hN hgN
  have hK : h⁻¹ * g ∈ closure (H : Set G) := by
    rw [← Subgroup.topologicalClosure_coe] at hg ⊢
    exact H.topologicalClosure.mul_mem
      (H.topologicalClosure.inv_mem (H.le_topologicalClosure hhH)) hg
  have hmem : h⁻¹ * g ∈ (H : Set G) := by
    rw [hs]; exact ⟨hhN, hclZ hK⟩
  have : g = h * (h⁻¹ * g) := by group
  rw [this]
  exact H.mul_mem hhH hmem
