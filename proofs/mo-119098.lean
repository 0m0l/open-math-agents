import OMAStatements.S_mo_119098

open OMA.S_mo_119098

theorem OMA.solution : type_of% @OMA.S_mo_119098.main := by
  constructor
  · intro R S _ _ f hf
    have hf' : ∀ y : nonZeroDivisors R, IsUnit (f y) := fun y => hf y.1 y.2
    refine ⟨IsLocalization.lift hf', IsLocalization.lift_comp hf', ?_⟩
    intro g hg
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    rw [hg, IsLocalization.lift_comp]
  · intro R S _ _ f hf
    have hcomp : ∀ y : nonZeroDivisors R,
        IsUnit (((algebraMap S (Localization (nonZeroDivisors S))).comp f) y) := by
      intro y
      exact IsLocalization.map_units (Localization (nonZeroDivisors S)) ⟨f y.1, hf y.1 y.2⟩
    refine ⟨IsLocalization.lift hcomp, IsLocalization.lift_comp hcomp, ?_⟩
    intro g hg
    apply IsLocalization.ringHom_ext (nonZeroDivisors R)
    rw [hg, IsLocalization.lift_comp]
