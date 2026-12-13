import OMAStatements.S_mo_85743

open MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85743.main) := by
  intro h
  let p : Seminorm ℂ (ℂ × ℂ) :=
    (normSeminorm ℂ ℂ).comp (LinearMap.fst ℂ ℂ ℂ)
  have hp : ∀ x, p x = ‖x.1‖ := fun x => rfl
  have key := h (fun _ => ContinuousLinearMap.id ℂ (ℂ × ℂ)) (fun v => rfl)
    (fun s t v => rfl) (fun v => contDiff_const) (fun _ => 1) contDiff_const
    ((0 : ℂ), (1 : ℂ)) p
    (by
      intro h0
      have := congrArg (fun q : Seminorm ℂ (ℂ × ℂ) => q ((1 : ℂ), (0 : ℂ))) h0
      simp [hp] at this)
    (by
      show Continuous fun x : ℂ × ℂ => ‖x.1‖
      fun_prop)
    (by simp [hp])
  simp only [ContinuousLinearMap.id_apply, one_smul] at key
  rw [integrable_const_iff] at key
  rcases key with h1 | h1
  · simp [Prod.ext_iff] at h1
  · have := measure_lt_top (volume : Measure ℝ) Set.univ
    simp [Real.volume_univ] at this
