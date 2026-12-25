import OMAStatements.S_mo_222470
open MeasureTheory ProbabilityTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_222470.main := by
  intro Ω E _ m P _ μ _ X S K _ hx hs hadd pair f hf bound
  obtain ⟨C,hC⟩ := bound
  refine ⟨fun s t => funext fun ω => by simp [Function.comp_def,hadd], ?_, ?_⟩
  · intro t
    have hu := hx.comp (hs t)
    have hm : StronglyMeasurable (fun x => f x ^ 2) := (hf.pow_const 2).stronglyMeasurable
    rw [← hu.map_eq, integral_map hu.measurable.aemeasurable hm.aestronglyMeasurable]
    rfl
  intro t ht
  let G := fun x => ∫ y, f y ∂K t x
  have mg : StronglyMeasurable G := hf.stronglyMeasurable.integral_kernel
  have bg (x : E) : ‖G x‖ ≤ C := by
    simpa [G] using norm_integral_le_of_norm_le_const (μ := K t x)
      (f := f) (C := C) (Filter.Eventually.of_forall hC)
  have ig : Integrable (G ∘ X) P :=
    (integrable_const C).mono' (mg.comp_measurable hx.measurable).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => bg _)
  have mf := (hf.comp hx.measurable).comp (S t).measurable
  refine ae_eq_condExp_of_forall_setIntegral_eq hx.measurable.comap_le
    ((integrable_const C).mono' mf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => hC _))
    (fun _ _ _ => ig.integrableOn) ?_
    (mg.comp_measurable (comap_measurable X)).aestronglyMeasurable
  rintro _ ⟨s,hs',rfl⟩ _
  let Y := fun ω => (X ω,X (S t ω))
  let F := fun p : E × E => f p.2
  have my : Measurable Y := hx.measurable.prodMk (hx.measurable.comp (S t).measurable)
  have mh : StronglyMeasurable F := (hf.comp measurable_snd).stronglyMeasurable
  have ih : Integrable F (μ ⊗ₘ K t) :=
    (integrable_const C).mono' mh.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => hC _)
  have eq := Measure.setIntegral_compProd hs' MeasurableSet.univ ih.integrableOn
  simp only [setIntegral_univ] at eq
  have hleft := setIntegral_map (μ := P) hs' mg.aestronglyMeasurable hx.measurable.aemeasurable
  rw [hx.map_eq] at hleft
  have hright := setIntegral_map (μ := P) (hs'.prod (show MeasurableSet (univ : Set E) from MeasurableSet.univ))
    mh.aestronglyMeasurable my.aemeasurable
  have py : P.map Y = μ ⊗ₘ K t := pair t ht
  have pre : Y ⁻¹' (s ×ˢ univ) = X ⁻¹' s := by ext; simp [Y]
  rw [py,pre] at hright
  exact hleft.symm.trans (eq.symm.trans hright)
