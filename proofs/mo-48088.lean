import OMAStatements.S_mo_48088

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_48088.main := by
  intro X _ T μ _ hT hμ hS
  obtain ⟨S, hS, hpos, hlt⟩ := hS
  have hd : Measurable (fun x : X => (x, x)) := measurable_id.prodMk measurable_id
  refine ⟨Measure.map (fun x : X => (x, x)) μ,
    Measure.isProbabilityMeasure_map hd.aemeasurable, ?_, ?_, ?_⟩
  · calc
      _ = Measure.map (Prod.map T T ∘ (fun x : X => (x, x))) μ :=
        Measure.map_map (hT.prodMap hT) hd
      _ = _ := by
        change Measure.map ((fun x : X => (x, x)) ∘ T) μ = _
        rw [← Measure.map_map hd hT, hμ]
  · calc
      _ = (Measure.map T μ).prod (Measure.map T μ) :=
        (Measure.map_prod_map μ μ hT hT).symm
      _ = _ := by rw [hμ]
  · intro heq
    have hc : μ Sᶜ ≠ 0 := by
      intro hz
      have ha := measure_add_measure_compl (μ := μ) hS
      rw [hz, add_zero, measure_univ] at ha
      exact hlt.ne ha
    have hp : (fun x : X => (x, x)) ⁻¹' (S ×ˢ Sᶜ) = ∅ := by
      ext x
      simp
    have he := congrArg (fun m : Measure (X × X) => m (S ×ˢ Sᶜ)) heq
    change Measure.map (fun x : X => (x, x)) μ (S ×ˢ Sᶜ) =
      (μ.prod μ) (S ×ˢ Sᶜ) at he
    rw [Measure.map_apply hd (hS.prod hS.compl), hp, measure_empty, Measure.prod_prod] at he
    exact (mul_ne_zero hpos.ne' hc) he.symm
