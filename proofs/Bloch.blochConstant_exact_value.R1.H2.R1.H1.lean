import OMAReductions.R_Bloch_blochConstant_exact_value_R1_H2_R1

open Metric Set

theorem OMA.solution :
    OMA.R_Bloch_blochConstant_exact_value_R1_H2_R1.H1 := by
  intro hcore
  set L : ℝ := Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
      (Real.Gamma (1 / 4) * Real.sqrt (1 + Real.sqrt 3))
  have hL_pos : 0 < L := by
    dsimp only [L]
    have h1 : 0 < Real.Gamma (1 / 3) := Real.Gamma_pos_of_pos (by norm_num)
    have h2 : 0 < Real.Gamma (11 / 12) := Real.Gamma_pos_of_pos (by norm_num)
    have h3 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
    have h4 : 0 < Real.sqrt (1 + Real.sqrt 3) := Real.sqrt_pos.mpr (by positivity)
    positivity
  have hbdd : BddAbove {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
      ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ InjOn f S} := by
    refine ⟨1, fun B hB => ?_⟩
    obtain ⟨S, -, hS, x, hball, -⟩ := hB id differentiableOn_id (by simp)
    simp only [image_id] at hball
    by_cases hBpos : 0 < B
    · exact Bloch.radius_le_of_ball_subset_ball (𝕜 := ℂ) hBpos (hball ▸ hS)
    · linarith
  refine le_of_forall_lt_imp_le_of_dense fun B hBL => ?_
  by_cases hBpos : 0 < B
  · refine le_csSup hbdd ?_
    intro f hf hderiv
    set g : ℂ → ℂ := fun z => f z - f 0
    have hg_diff : DifferentiableOn ℂ g (ball 0 1) := hf.sub (differentiableOn_const _)
    have hg0 : g 0 = 0 := by simp [g]
    have hg_deriv : deriv g 0 = 1 := by
      have h1 : deriv g 0 = deriv f 0 - deriv (fun _ : ℂ => f 0) 0 := by
        have hda : DifferentiableAt ℂ f 0 :=
          hf.differentiableAt (isOpen_ball.mem_nhds (by simp))
        exact deriv_sub hda (differentiableAt_const _)
      rw [h1, deriv_const, hderiv, sub_zero]
    obtain ⟨S, hSopen, hSsub, x, hSimg, hSinj⟩ := hcore B hBpos hBL g hg_diff hg0 hg_deriv
    refine ⟨S, hSopen, hSsub, x + f 0, ?_, ?_⟩
    · ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hgz : g z ∈ ball x B := by
          rw [← hSimg]
          exact ⟨z, hz, rfl⟩
        simp only [Metric.mem_ball, dist_eq_norm, g] at hgz ⊢
        simpa [sub_add_eq_sub_sub, sub_right_comm] using hgz
      · intro hw
        have hw' : w - f 0 ∈ ball x B := by
          simp only [Metric.mem_ball, dist_eq_norm] at hw ⊢
          simpa [sub_add_eq_sub_sub, sub_right_comm] using hw
        rw [← hSimg] at hw'
        rcases hw' with ⟨z, hz, hgz⟩
        refine ⟨z, hz, ?_⟩
        dsimp only [g] at hgz
        linear_combination hgz
    · intro z₁ hz₁ z₂ hz₂ heq
      apply hSinj hz₁ hz₂
      simp [g, heq]
  · have h0mem : (0 : ℝ) ∈ {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
        deriv f 0 = 1 → ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ InjOn f S} :=
      fun _ _ _ => ⟨∅, isOpen_empty, empty_subset _, 0, by simp⟩
    exact le_trans (by linarith) (le_csSup hbdd h0mem)
