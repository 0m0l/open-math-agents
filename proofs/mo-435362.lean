import OMAStatements.S_mo_435362
import Mathlib

open Real OMA.S_mo_435362

theorem OMA.solution : type_of% @OMA.S_mo_435362.main := by
  constructor
  · intro h
    norm_num [printedProfile, unconstrainedProfile, arctan_one] at h
    linarith only [h, pi_gt_three]
  · intro θ hθ
    obtain ⟨h0, hπ⟩ := hθ
    rcases h0.eq_or_lt with rfl | h0
    · simp [correctedProfile, unconstrainedProfile]
    rcases hπ.eq_or_lt with rfl | hπ
    · simp [correctedProfile, unconstrainedProfile]
      field_simp [pi_ne_zero]
      ring
    have hs : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])
    have hc : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
    have hdouble : 2 * (θ / 2) = θ := by ring
    have hsin := sin_two_mul (θ / 2)
    have hcos₁ := cos_two_mul_eq_one_sub (θ / 2)
    have hcos₂ := cos_two_mul (θ / 2)
    rw [hdouble] at hsin hcos₁ hcos₂
    have hminus : 1 - cos θ = 2 * sin (θ / 2) ^ 2 := by rw [hcos₁, sub_sub_cancel]
    have hplus : 1 + cos θ = 2 * cos (θ / 2) ^ 2 := by rw [hcos₂]; ring
    have hfirst : arctan (sin θ / (1 - cos θ)) = π / 2 - θ / 2 := by
      have ht : tan (π / 2 - θ / 2) = sin θ / (1 - cos θ) := by
        rw [tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub, hsin, hminus]
        field_simp [hs.ne']
      rw [← ht]
      exact arctan_tan (by linarith [pi_pos]) (by linarith)
    have hsecond : arctan (sin θ / (1 + cos θ)) = θ / 2 := by
      have ht : tan (θ / 2) = sin θ / (1 + cos θ) := by
        rw [tan_eq_sin_div_cos, hsin, hplus]
        field_simp [hc.ne']
      rw [← ht]
      exact arctan_tan (by linarith [pi_pos]) (by linarith)
    rw [correctedProfile, unconstrainedProfile, hfirst, hsecond]
    field_simp [pi_ne_zero]
    ring
