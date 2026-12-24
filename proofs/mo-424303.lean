import OMAStatements.S_mo_424303
import Mathlib

open OMA.S_mo_424303 in
theorem OMA.solution : type_of% @OMA.S_mo_424303.main := by
  intro n m f b
  have hmem : ∀ b' : Assignment m, b' ∈ ((List.ofFn fun (i : Fin (2 ^ m)) =>
      (finFunctionFinEquiv (m := 2) (n := m)).symm i).map (fun b j => b j != 0)) := by
    intro b'
    rw [List.mem_map]
    refine ⟨fun j => if b' j then 1 else 0, ?_, ?_⟩
    · rw [List.mem_ofFn]
      exact ⟨finFunctionFinEquiv (fun j => if b' j then 1 else 0), by simp⟩
    · funext j; cases h : b' j <;> simp [h]
  constructor
  · rintro h ⟨a, ha⟩
    have hc : (List.ofFn fun j => (j, !b j)) ∈ impossibleOutputs f := by
      unfold impossibleOutputs
      simp only [List.mem_map, List.mem_filter]
      exact ⟨b, ⟨List.mem_map.mp (hmem b), by simpa using ⟨a, ha⟩⟩, rfl⟩
    obtain ⟨l, hl, hl2⟩ := h _ hc
    rw [List.mem_ofFn] at hl
    obtain ⟨j, rfl⟩ := hl
    simp at hl2
  · intro h c hc
    unfold impossibleOutputs at hc
    simp only [List.mem_map, List.mem_filter, decide_eq_true_eq] at hc
    obtain ⟨b', ⟨-, a, ha⟩, rfl⟩ := hc
    have hne : b ≠ b' := by rintro rfl; exact h ⟨a, ha⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    refine ⟨(j, !b' j), List.mem_ofFn.mpr ⟨j, rfl⟩, ?_⟩
    simp only
    cases hb : b j <;> cases hb' : b' j <;> simp_all
