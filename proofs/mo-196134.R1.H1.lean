import OMAReductions.R_mo_196134_R1

open MeasureTheory

-- Credit: @bigdegenenergy.
theorem OMA.solution : OMA.R_mo_196134_R1.H1 := by
  classical
  intro X _ _ _ I f hclosed hconsistent
  let F : X → ℝ := fun x => if Measure.dirac x ∈ I then f (Measure.dirac x) x else 0
  refine ⟨F, measurable_of_countable F, ?_⟩
  intro μ hμ
  rw [Filter.EventuallyEq, ae_iff]
  apply (measure_null_iff_singleton (Set.to_countable _)).2
  intro x hx
  by_contra hmass
  have hac : Measure.dirac x ≪ μ := by
    intro s hs
    apply (dirac_eq_zero_iff_not_mem (MeasurableSet.of_discrete : MeasurableSet s)).2
    intro hxs
    exact hmass (measure_mono_null (Set.singleton_subset_iff.mpr hxs) hs)
  have hdirac : Measure.dirac x ∈ I := hclosed μ hμ _ inferInstance hac
  have heq := hconsistent μ hμ _ hdirac hac
  have hx_eq : f (Measure.dirac x) x = f μ x := by
    change ∀ᵐ y ∂(Measure.dirac x), f (Measure.dirac x) y = f μ y at heq
    simpa only [ae_dirac_eq, Filter.eventually_pure] using heq
  exact hx (by simpa only [F, if_pos hdirac] using hx_eq)
