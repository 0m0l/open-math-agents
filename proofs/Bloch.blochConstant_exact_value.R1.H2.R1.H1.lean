import OMAReductions.R_Bloch_blochConstant_exact_value_R1_H2_R1

-- Step Bloch.blochConstant_exact_value.R1.H2.R1.H1: hypothesis H1 of reduction Bloch.blochConstant_exact_value.R1.H2.R1
-- Credit: @ryanchard

theorem OMA.solution : OMA.R_Bloch_blochConstant_exact_value_R1_H2_R1.H1 := by
  intro h
  set c := Real.Gamma (1 / 3) * Real.Gamma (11 / 12) / (Real.Gamma (1 / 4) * Real.sqrt (1 + Real.sqrt 3)) with hc
  have hcpos : 0 < c := by
    have h1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 3 by norm_num)
    have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 11 / 12 by norm_num)
    have h3 := Real.Gamma_pos_of_pos (show (0 : ℝ) < 1 / 4 by norm_num)
    have h4 : 0 < Real.sqrt (1 + Real.sqrt 3) := Real.sqrt_pos.2 (by positivity)
    positivity
  set A := {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) → deriv f 0 = 1 →
    ∃ S, IsOpen S ∧ S ⊆ Metric.ball 0 1 ∧ ∃ x, f '' S = Metric.ball x B ∧ Set.InjOn f S} with hA
  have hbdd : BddAbove A := by
    refine ⟨1, fun B hB => ?_⟩
    obtain ⟨S, -, hS, x, hball, -⟩ := hB id differentiableOn_id (by simp)
    simp only [Set.image_id] at hball
    by_cases hpos : (0 : ℝ) < B
    · exact Bloch.radius_le_of_ball_subset_ball (𝕜 := ℂ) hpos (hball ▸ hS)
    · linarith
  have hmem : ∀ B, 0 < B → B < c → B ∈ A := by
    intro B hB hBc f hf hd
    set g : ℂ → ℂ := fun z => f z - f 0 with hg
    have hgd : DifferentiableOn ℂ g (Metric.ball 0 1) := hf.sub_const _
    have hg0 : g 0 = 0 := by simp [hg]
    have hgd0 : deriv g 0 = 1 := by
      rw [hg, deriv_sub_const]; exact hd
    obtain ⟨S, hSo, hS, x, himg, hinj⟩ := h B hB hBc g hgd hg0 hgd0
    refine ⟨S, hSo, hS, x + f 0, ?_, ?_⟩
    · ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        have : g w ∈ Metric.ball x B := himg ▸ Set.mem_image_of_mem g hw
        rw [Metric.mem_ball] at this ⊢
        simpa [hg, dist_eq_norm, sub_sub, add_comm] using this
      · intro hz
        have : z - f 0 ∈ g '' S := by
          rw [himg, Metric.mem_ball]
          rw [Metric.mem_ball, dist_eq_norm] at hz
          rw [dist_eq_norm]; convert hz using 2; ring
        obtain ⟨w, hw, hwz⟩ := this
        exact ⟨w, hw, by simp only [hg] at hwz; linear_combination hwz⟩
    · intro a ha b hb hab
      exact hinj ha hb (by simp [hg, hab])
  have hc2 : c / 2 ≤ Bloch.blochConstant :=
    le_csSup hbdd (hmem (c / 2) (by linarith) (by linarith))
  apply le_of_forall_lt_imp_le_of_dense
  intro B hB
  rcases le_or_gt B (c / 2) with hle | hlt
  · linarith
  · exact le_csSup hbdd (hmem B (by linarith) hB)
