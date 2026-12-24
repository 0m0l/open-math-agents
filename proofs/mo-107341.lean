import OMAStatements.S_mo_107341
import Mathlib

theorem memsub107341 {α : Type*} [DecidableEq α] (l : List α) (s : Finset α) (hs : ∀ x ∈ s, x ∈ l) :
    s ∈ l.sublists.map List.toFinset := by
  refine List.mem_map.mpr ⟨l.filter (fun x => decide (x ∈ s)), List.mem_sublists.mpr List.filter_sublist, ?_⟩
  ext x
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hs x h, h⟩⟩

theorem memfs107341 {L R : Type*} [LinearOrder L] [LinearOrder R] [Fintype L] [Fintype R]
    (F : Finset (Finset L × Finset R)) :
    F ∈ (((Finset.univ : Finset L).sort (· ≤ ·)).sublists.map List.toFinset |>.flatMap
      fun l => (((Finset.univ : Finset R).sort (· ≤ ·)).sublists.map List.toFinset).map
        fun r => (l, r)).sublists.map List.toFinset := by
  apply memsub107341
  rintro ⟨l, r⟩ _
  refine List.mem_flatMap.mpr ⟨l, memsub107341 _ _ (fun x _ => by simp), ?_⟩
  exact List.mem_map.mpr ⟨r, memsub107341 _ _ (fun x _ => by simp), rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_107341.main := by
  intro L R A _ _ _ _ _ _ adj _ cL cR
  have hmem : ∀ F, OMA.S_mo_107341.Covers adj F →
      F ∈ ((((Finset.univ : Finset L).sort (· ≤ ·)).sublists.map List.toFinset |>.flatMap
        fun l => (((Finset.univ : Finset R).sort (· ≤ ·)).sublists.map List.toFinset).map
          fun r => (l, r)).sublists.map List.toFinset).filter
            (fun F => decide (OMA.S_mo_107341.Covers adj F)) := by
    intro F hF
    exact List.mem_filter.mpr ⟨memfs107341 F, decide_eq_true hF⟩
  unfold OMA.S_mo_107341.Solve
  simp only
  refine ⟨⟨fun h ⟨F, hF⟩ => ?_, fun h => ?_⟩, fun F hF => ?_⟩
  · rw [List.argmin_eq_none] at h
    have := hmem F hF
    rw [h] at this
    exact List.not_mem_nil this
  · rw [List.argmin_eq_none, List.filter_eq_nil_iff]
    intro F _ hF
    exact h ⟨F, of_decide_eq_true hF⟩
  · have h1 := List.argmin_mem hF
    have hc : OMA.S_mo_107341.Covers adj F := of_decide_eq_true (List.mem_filter.mp h1).2
    exact ⟨hc, fun G hG => List.le_of_mem_argmin (hmem G hG) hF⟩
