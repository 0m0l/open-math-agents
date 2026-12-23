import OMAStatements.S_mo_138237

theorem OMA.solution : type_of% @OMA.S_mo_138237.main := by
  intro V E k
  constructor
  · rintro ⟨F, hF⟩
    choose I hI using fun e : E => hF e.1 e.2
    refine ⟨F, fun i => {e : E | i ∈ I e}, fun x e => ?_⟩
    calc
      x ∈ e.val ↔ x ∈ ⋃ i ∈ I e, F i := by rw [← hI e]
      _ ↔ ∃ i, x ∈ F i ∧ i ∈ I e := by
        simp [Set.mem_iUnion, and_comm]
      _ ↔ ∃ i, x ∈ F i ∧ e ∈ {e' : E | i ∈ I e'} := by rfl
  · rintro ⟨L, R, h⟩
    refine ⟨L, fun e he => ⟨{i : Fin k | ⟨e, he⟩ ∈ R i}, ?_⟩⟩
    ext x
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    constructor
    · intro hx
      obtain ⟨i, hxi, hei⟩ := (h x ⟨e, he⟩).mp hx
      exact ⟨i, hei, hxi⟩
    · rintro ⟨i, hei, hxi⟩
      exact (h x ⟨e, he⟩).mpr ⟨i, hxi, hei⟩
