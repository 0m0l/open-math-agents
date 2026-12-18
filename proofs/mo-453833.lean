import OMAStatements.S_mo_453833

open OMA.S_mo_453833 MeasureTheory Set

private theorem observe_eq (l : ℝ → ℝ) (hl : Measurable l) :
    observations l = (inferInstance : MeasurableSpace ℝ) := by
  have hp : Measurable (fun ω => (fieldAt (l ω) ω, fieldAt 0 ω)) := by unfold fieldAt; fun_prop
  refine le_antisymm hp.comap_le ?_
  have hp' : @Measurable _ _ (observations l) _ (fun ω => (fieldAt (l ω) ω, fieldAt 0 ω)) :=
    Measurable.of_comap_le le_rfl
  have hi : @Measurable _ _ (observations l) _ (id : ℝ → ℝ) := by
    change @Measurable ℝ ℝ (observations l) Real.measurableSpace (fun x : ℝ => x)
    exact (show @Measurable ℝ ℝ (observations l) Real.measurableSpace (fun x : ℝ => x) by
      simpa only [Function.comp_apply, Function.comp_def, fieldAt, add_zero] using measurable_snd.comp hp')
  simpa using hi.comap_le

theorem OMA.solution : type_of% @OMA.S_mo_453833.main := by
  classical
  dsimp only
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hμ : μ ≠ 0 := by
    intro he
    have hm := congrArg (fun m : Measure ℝ => m Set.univ) he
    simp [μ] at hm
  have hm : Measurable eventIndicator := measurable_const.indicator measurableSet_Ioo
  have hint : Integrable eventIndicator μ := (integrable_const _).indicator measurableSet_Ioo
  have cond (l : ℝ → ℝ) (hl : Measurable l) : μ[eventIndicator | observations l] = eventIndicator := by
    rw [observe_eq l hl]
    exact condExp_of_stronglyMeasurable le_rfl hm.stronglyMeasurable hint
  refine ⟨fun ω => by unfold fieldAt; fun_prop, by unfold fieldAt; fun_prop, ?_⟩
  let p (y ω : ℝ) := if ω = y then eventIndicator ω + 1 else eventIndicator ω
  refine ⟨p, ?_, ?_, ?_⟩
  · change Measurable (fun z : ℝ × ℝ => if z.2 = z.1 then eventIndicator z.2 + 1 else eventIndicator z.2)
    exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst)
      ((hm.comp measurable_snd).add measurable_const) (hm.comp measurable_snd)
  · intro y
    change p y =ᵐ[μ] μ[eventIndicator | observations (fun _ => y)]
    rw [cond _ measurable_const]
    filter_upwards [μ.ae_ne y] with ω hω
    simp [p,hω]
  · change ¬ (fun ω => p (fieldAt 0 ω) ω) =ᵐ[μ] μ[eventIndicator | observations (fieldAt 0)]
    rw [cond _ (by unfold fieldAt; fun_prop)]
    intro h
    have hf : ∀ᵐ ω ∂μ, False := h.mono (by intro ω he; simp [p,fieldAt] at he)
    exact hμ (by simpa using hf)

