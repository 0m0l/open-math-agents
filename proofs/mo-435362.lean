import OMAStatements.S_mo_435362
import Mathlib
open Real OMA.S_mo_435362 in
theorem OMA.solution : type_of% @OMA.S_mo_435362.main := by
  constructor
  · unfold printedProfile unconstrainedProfile
    rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num [Real.arctan_one]
    intro h
    nlinarith [Real.pi_gt_three]
  · intro θ hθ
    obtain ⟨h0, hπ⟩ := hθ
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    have hB : (cos θ + 1) * arctan (sin θ / (1 + cos θ)) = (cos θ + 1) * (θ / 2) := by
      by_cases he : θ = π
      · subst he; simp
      have hlt : θ < π := lt_of_le_of_ne hπ he
      have hc : 0 < cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
      have key : sin θ / (1 + cos θ) = tan (θ / 2) := by
        rw [Real.tan_eq_sin_div_cos]
        have e1 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
          have := Real.sin_two_mul (θ / 2)
          rw [show 2 * (θ / 2) = θ by ring] at this
          exact this
        have e2 : cos θ = 2 * cos (θ / 2) ^ 2 - 1 := by
          have := Real.cos_two_mul (θ / 2)
          rw [show 2 * (θ / 2) = θ by ring] at this
          exact this
        rw [e1, e2]
        field_simp
        ring
      rw [key, Real.arctan_tan (by linarith) (by linarith)]
    have hA : (cos θ - 1) * arctan (sin θ / (1 - cos θ)) = (cos θ - 1) * (π / 2 - θ / 2) := by
      by_cases he : θ = 0
      · subst he; simp
      have hgt : 0 < θ := lt_of_le_of_ne h0 (Ne.symm he)
      have hs : 0 < sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      have key : sin θ / (1 - cos θ) = tan (π / 2 - θ / 2) := by
        rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
        have e1 : sin θ = 2 * sin (θ / 2) * cos (θ / 2) := by
          have := Real.sin_two_mul (θ / 2)
          rw [show 2 * (θ / 2) = θ by ring] at this
          exact this
        have e2 : cos θ = 1 - 2 * sin (θ / 2) ^ 2 := by
          have := Real.cos_two_mul (θ / 2)
          have h2 := Real.sin_sq_add_cos_sq (θ / 2)
          rw [show 2 * (θ / 2) = θ by ring] at this
          linarith
        rw [e1, e2]
        field_simp
        ring
      rw [key, Real.arctan_tan (by linarith) (by linarith)]
    unfold correctedProfile unconstrainedProfile
    have r1 : 2 * (cos θ - 1) * arctan (sin θ / (1 - cos θ)) =
        2 * ((cos θ - 1) * arctan (sin θ / (1 - cos θ))) := by ring
    have r2 : 2 * (cos θ + 1) * arctan (sin θ / (1 + cos θ)) =
        2 * ((cos θ + 1) * arctan (sin θ / (1 + cos θ))) := by ring
    rw [r1, r2, hA, hB]
    field_simp
    ring
