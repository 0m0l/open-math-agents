import OMAStatements.S_mo_236445

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_236445.main := by
  intro m G A _ _ Gi _ Ki g a gi hg ha h1 h2
  have hk : g.ker ≤ a.ker := by
    intro w hw
    rw [MonoidHom.mem_ker] at hw ⊢
    have e1 := (h1 w).and (h2 w)
    obtain ⟨i, hi1, hi2⟩ := e1.exists
    have : gi i w = 1 := hi1.mpr hw
    exact hi2.mp (by rw [this]; exact Subgroup.one_mem _)
  set φ : G →* A := MonoidHom.liftOfSurjective g hg ⟨a, hk⟩ with hφ
  have hcomp : ∀ w, φ (g w) = a w := fun w => by
    simp [hφ]
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨w, rfl⟩ := ha x
    exact ⟨g w, hcomp w⟩
  · exact MonoidHom.ext hcomp
  · intro w
    rw [MonoidHom.mem_ker, hcomp]
    constructor
    · intro hw
      filter_upwards [h2 w] with i hi
      exact hi.mpr hw
    · intro hev
      obtain ⟨i, hi1, hi2⟩ := ((h2 w).and hev).exists
      exact hi1.mp hi2
