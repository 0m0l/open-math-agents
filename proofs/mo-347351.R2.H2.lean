import OMAReductions.R_mo_347351_R2

-- Step mo-347351.R2.H2: hypothesis H2 of reduction mo-347351.R2
-- Credit: @Survex
-- Proof: split the sphere into the measurable cells A i = ball (u i) η minus the earlier balls
-- (disjointed). Take w i = μ.real (A i): they sum to 1. An annulus meets only cells whose centre
-- lies in the η-enlarged annulus, and on A i × A j the kernel is at least L i j, so splitting both
-- integrals over the cells gives the quadratic lower bound.

open MeasureTheory OMA.S_mo_347351

theorem OMA.solution : OMA.R_mo_347351_R2.H2 := by
  intro μ hμ K hK n u η cover L hL
  classical
  set A : Fin n → Set Sphere := disjointed (fun i => Metric.ball (u i) η) with hA
  have Asub : ∀ i, A i ⊆ Metric.ball (u i) η := fun i => disjointed_subset _ i
  have Ameas : ∀ i, MeasurableSet (A i) := by
    intro i
    rw [hA, disjointed_eq_inter_compl]
    exact measurableSet_ball.inter
      (MeasurableSet.biInter (Set.to_countable _) fun j _ => measurableSet_ball.compl)
  have Adisj : Pairwise (Function.onFun Disjoint A) := disjoint_disjointed _
  have Aunion : (⋃ i, A i) = Set.univ := by
    rw [hA, iUnion_disjointed]
    exact Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 (cover y)
  refine ⟨fun i => μ.real (A i), fun i => measureReal_nonneg, ?_, ?_, ?_⟩
  · rw [← measureReal_iUnion_fintype Adisj Ameas, Aunion, probReal_univ]
  · intro x r s
    set S : Set Sphere := {y | r ≤ dist y x ∧ dist y x ≤ s}
    have hS : S = ⋃ i, S ∩ A i := by rw [← Set.inter_iUnion, Aunion, Set.inter_univ]
    have hdisj : Pairwise (Function.onFun Disjoint fun i => S ∩ A i) :=
      fun i j hij => (Adisj hij).mono Set.inter_subset_right Set.inter_subset_right
    rw [hS, measureReal_iUnion_fintype hdisj (fun i => ?_)]
    · refine Finset.sum_le_sum fun i _ => ?_
      split_ifs with hc
      · exact measureReal_mono Set.inter_subset_right
      · have : S ∩ A i = ∅ := by
          apply Set.eq_empty_of_forall_notMem
          rintro y ⟨⟨h1, h2⟩, hy⟩
          have hy' : dist y (u i) < η := Asub i hy
          apply hc
          constructor
          · linarith [dist_triangle y (u i) x]
          · linarith [dist_triangle (u i) y x, dist_comm (u i) y]
        rw [this, measureReal_empty]
    · exact (measurableSet_le measurable_const (measurable_id.dist measurable_const)).inter
        (measurableSet_le (measurable_id.dist measurable_const) measurable_const) |>.inter (Ameas i)
  · obtain ⟨C, hC⟩ : ∃ C, ∀ p : Sphere × Sphere, |K p.1 p.2| ≤ C := by
      obtain ⟨C, hC⟩ := (isCompact_univ.image hK.abs).isBounded.bddAbove
      exact ⟨C, fun p => hC ⟨p, Set.mem_univ _, rfl⟩⟩
    have intK : ∀ y, Integrable (K y) μ := by
      intro y
      refine Integrable.of_bound (C := C) ?_ (Filter.Eventually.of_forall fun z => ?_)
      · exact (hK.comp (Continuous.prodMk_right y)).aestronglyMeasurable
      · simpa [Real.norm_eq_abs] using hC (y, z)
    have contF : Continuous fun y => ∫ z, K y z ∂μ := by
      have := continuous_parametric_integral_of_continuous (μ := μ) hK isCompact_univ
      simpa [Measure.restrict_univ] using this
    have intF : Integrable (fun y => ∫ z, K y z ∂μ) μ := by
      refine Integrable.of_bound (C := C) contF.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => ?_)
      have h1 := norm_integral_le_of_norm_le_const (μ := μ) (f := K y) (C := C)
        (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using hC (y, z))
      simpa using h1
    have split : ∀ (F : Sphere → ℝ), Integrable F μ → ∫ y, F y ∂μ = ∑ i, ∫ y in A i, F y ∂μ := by
      intro F hF
      rw [← integral_iUnion_fintype Ameas Adisj (fun i => hF.integrableOn), Aunion,
        Measure.restrict_univ]
    rw [split _ intF]
    refine Finset.sum_le_sum fun i _ => ?_
    have cell : ∀ y ∈ A i, (∑ j, μ.real (A j) * L i j) ≤ ∫ z, K y z ∂μ := by
      intro y hy
      rw [split _ (intK y)]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_comm]
      exact setIntegral_ge_of_const_le_real (Ameas j) (measure_ne_top _ _)
        (fun z hz => hL i j y z (Asub i hy) (Asub j hz)) (intK y).integrableOn
    have := setIntegral_ge_of_const_le_real (Ameas i) (measure_ne_top _ _) cell intF.integrableOn
    linarith
