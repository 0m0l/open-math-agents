import OMAStatements.S_mo_364575

open OMA.S_mo_364575

open scoped Pointwise

theorem OMA.solution : type_of% @OMA.S_mo_364575.main := by
  refine ⟨0, fun n => {n}, fun m => if m = 0 then Set.univ else ∅, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, fun a b => ?_⟩
    simp [Set.singleton_add_singleton]
  · refine ⟨⟨by simp, fun a b => ?_⟩, fun n => by simp, fun K _ hG m => ?_⟩
    · by_cases ha : a = 0
      · by_cases hb : b = 0
        · subst ha; subst hb; simp
        · simp [hb]
      · simp [ha]
    · by_cases hm : m = 0
      · subst hm
        intro x _
        have := hG x (Set.mem_singleton x)
        simpa using this
      · simp [hm]
  · rintro ⟨h0, -⟩
    have h1 : (1:ℤ) ∈ ({0} : Set ℤ) := by
      rw [← h0]; simp
    simp at h1
  · rintro ⟨K, ⟨h0, -⟩, hG, -⟩
    have := hG 1 (Set.mem_singleton 1)
    simp [h0] at this
