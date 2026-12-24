import OMAStatements.S_mo_330387

open Set intervalIntegral

theorem OMA.solution : type_of% @OMA.S_mo_330387.main := by
  let F : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s
  have hleft : ∀ t ∈ Icc (0 : ℝ) 1, F t = t := by
    intro t ht
    dsimp [F]
    calc
      (∫ s in (0 : ℝ)..t, (Iic (1 : ℝ)).indicator (fun _ : ℝ => (1 : ℝ)) s) = ∫ _ in (0 : ℝ)..t, (1 : ℝ) := by
        apply integral_congr
        intro s hs
        rw [uIcc_of_le ht.1] at hs
        have hs' : s ∈ Iic (1 : ℝ) := le_trans hs.2 ht.2
        exact Set.indicator_of_mem hs' _
      _ = t := by simp
  have hright : ∀ t ≥ (1 : ℝ), F t = 1 := by
    intro t ht
    dsimp [F]
    have hh := intervalIntegral.integral_indicator (f := fun _ : ℝ => (1 : ℝ)) (μ := MeasureTheory.volume) (a₁ := 0) (a₂ := 1) (a₃ := t) ⟨by norm_num, ht⟩
    change (∫ s in (0 : ℝ)..t, {x : ℝ | x ≤ 1}.indicator (fun _ : ℝ => (1 : ℝ)) s) = 1
    simpa using hh
  refine ⟨hleft, hright, ?_⟩
  change ¬ DifferentiableAt ℝ F 1
  intro h
  have h₁ : deriv F 1 = 1 :=
    (uniqueDiffOn_Icc_zero_one 1 (by norm_num)).eq_deriv _ h.hasDerivAt.hasDerivWithinAt <|
      (hasDerivWithinAt_id _ _).congr_of_mem (fun x hx => hleft x hx) (by norm_num)
  have h₂ : deriv F 1 = 0 :=
    (uniqueDiffOn_Ici _ _ Set.self_mem_Ici).eq_deriv _ h.hasDerivAt.hasDerivWithinAt <|
      (hasDerivWithinAt_const 1 _ _).congr_of_mem (fun x hx => hright x hx) Set.self_mem_Ici
  linarith