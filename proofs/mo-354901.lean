import OMAStatements.S_mo_354901

open scoped Pointwise
open OMA.S_mo_354901

theorem OMA.solution : type_of% @OMA.S_mo_354901.main := by
  intro F E V _ _ _ _ _ _ _ _ _ _ _ h _ _ _ anis
  have hpar : parabolics h = {⊤} := by
    ext P
    rw [Set.mem_singleton_iff]
    constructor
    · rintro ⟨L, _, hiso, rfl⟩
      apply top_unique
      intro g _ W hW x
      have hz : W = ⊥ := eq_bot_iff.mpr fun y hy =>
        (Submodule.mem_bot E).mpr (anis y (hiso W hW y hy y hy))
      simp [hz]
    · rintro rfl
      exact ⟨∅, by simp, by simp, by ext; simp [stabilizer]⟩
  refine ⟨hpar, ?_⟩
  intro _ _ K _ _ P hP
  rw [hpar, Set.mem_singleton_iff] at hP
  rw [hP, Subgroup.coe_top]
  exact Set.univ_mul ⟨1, K.one_mem⟩
