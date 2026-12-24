import OMAStatements.S_mo_115538

/-! Domination holds under almost every conditional law at once. The diagonal law couples the conditioning-measurable parameter to itself under those same conditional laws. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
theorem OMA.solution : type_of% @OMA.S_mo_115538.main := by
  intro Ω E mΩ _ _ _ _ _ _ _ _ P _ m hm H D M hH hD hM hder hbound
  let : MeasurableSpace Ω := mΩ
  dsimp only
  have hHs (t : ℝ) : Measurable fun ω => H (t,ω) := hH.comp measurable_prodMk_left
  have hDs (t : ℝ) : Measurable fun ω => D (t,ω) := hD.comp measurable_prodMk_left
  refine ⟨fun t => (condExp_ae_eq_integral_condExpKernel hm (hM.mono' (hHs t).aestronglyMeasurable (ae_of_all _ fun ω => (hbound t ω).1))).symm,
    fun t => (condExp_ae_eq_integral_condExpKernel hm (hM.mono' (hDs t).aestronglyMeasurable (ae_of_all _ fun ω => (hbound t ω).2))).symm, ?_, ?_⟩
  · filter_upwards [hM.condExpKernel_ae (m := m)] with ω hω
    intro t
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t x => H (t,x))
      (F' := fun t x => D (t,x)) (s := univ) univ_mem
      (Eventually.of_forall fun s => (hHs s).aestronglyMeasurable)
      (hω.mono' (hHs t).aestronglyMeasurable (ae_of_all _ fun x => (hbound t x).1))
      (hDs t).aestronglyMeasurable
      (ae_of_all _ fun x s _ => (hbound s x).2) hω
      (ae_of_all _ fun x s _ => hder s x)).2
  · intro u hu
    have huv : Measurable u := hu.mono hm le_rfl
    have hs : ∀ᵐ ω ∂P, ∀ᵐ y ∂condExpKernel P m ω, u ω = u y := by
      apply ae_of_ae_trim hm
      apply Measure.ae_ae_of_ae_compProd (p := fun p => u p.1 = u p.2)
      rw [compProd_trim_condExpKernel hm]
      let : MeasurableSpace (Ω × Ω) := m.prod mΩ
      have hdiag : Measurable[mΩ, m.prod mΩ] Function.diag := (measurable_id'' hm).prodMk measurable_id
      have hf : Measurable[m.prod mΩ, borel ℝ] (fun p : Ω × Ω => u p.1) := hu.comp (@measurable_fst Ω Ω m mΩ)
      have hg : Measurable[m.prod mΩ, borel ℝ] (fun p : Ω × Ω => u p.2) := huv.comp (@measurable_snd Ω Ω m mΩ)
      exact (ae_map_iff (μ := P) (p := fun p : Ω × Ω => u p.1 = u p.2) hdiag.aemeasurable (measurableSet_eq_fun hf hg)).mpr (ae_of_all _ fun _ => rfl)

    refine EventuallyEq.trans ?_ (condExp_ae_eq_integral_condExpKernel hm
      (hM.mono' (hD.comp (huv.prodMk measurable_id)).aestronglyMeasurable (ae_of_all _ fun x => (hbound (u x) x).2))).symm
    filter_upwards [hs] with ω hω
    exact integral_congr_ae (hω.mono fun y h => congrArg (fun t => D (t,y)) h)
