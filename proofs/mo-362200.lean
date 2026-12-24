import OMAStatements.S_mo_362200

-- Problem: Show identity for a norm on Fréchet differentiable functions on a Banach space
-- Upstream: formal-conjectures statements/mo-362200.lean:0 (declaration OMA.S_mo_362200.main)
-- Credit: @ACabrejas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362200.main) := by
  intro h
  have h1 := h ℝ (fun _ : ℝ => (1 : ℝ)) (1 : ℝ) (MeasureTheory.Measure.dirac (0 : ℝ))
    (fun _ : ℝ => (-1 : ℝ))
    continuous_const
    ⟨1, one_pos, fun _ => le_rfl⟩
    zero_lt_one
    le_rfl
    (MeasureTheory.integrable_dirac (by simp))
    (MeasureTheory.integrable_const (-1))
    (differentiable_const (-1))
    ⟨0, le_rfl, fun x y => by simp⟩
  have h_lip : OMA.S_mo_362200.lipSeminorm
      (OMA.S_mo_362200.weightedDistance (fun _ : ℝ => (1 : ℝ)) 1)
      (fun _ : ℝ => (-1 : ℝ)) = 0 := by
    unfold OMA.S_mo_362200.lipSeminorm
    have hs : {s : ℝ | ∃ x y : ℝ, x ≠ y ∧
        s = |(-1 : ℝ) - (-1 : ℝ)| /
          OMA.S_mo_362200.weightedDistance (fun _ : ℝ => (1 : ℝ)) 1 x y} = {0} := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, sub_self, abs_zero, zero_div]
      exact ⟨fun ⟨_, _, _, hs⟩ => hs, fun hs => ⟨0, 1, zero_ne_one, hs⟩⟩
    rw [hs, csSup_singleton]
  have h_deriv : OMA.S_mo_362200.derivSeminorm (fun _ : ℝ => (1 : ℝ)) 1
      (fun _ : ℝ => (-1 : ℝ)) = 0 := by
    unfold OMA.S_mo_362200.derivSeminorm
    have hs : {s : ℝ | ∃ x : ℝ,
        s = ‖fderiv ℝ (fun _ : ℝ => (-1 : ℝ)) x‖ / (1 : ℝ) ^ (1 : ℝ)} = {0} := by
      ext s
      simp
    rw [hs, csSup_singleton]
  rw [h_lip, h_deriv] at h1
  simp at h1
  norm_num at h1
