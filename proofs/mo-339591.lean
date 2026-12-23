import OMAStatements.S_mo_339591
import Mathlib

open OMA.S_mo_339591

theorem OMA.solution : type_of% @OMA.S_mo_339591.main := by
  intro a₀ ha₀
  refine ⟨fun t => a₀ - 4 * t, fun _ => 2 / a₀, ?_, rfl, ?_⟩
  · ring
  · intro t ht0 htlt
    have hat : 0 < a₀ - 4 * t := by linarith
    have ha_deriv : HasDerivAt (fun s => a₀ - 4 * s) (-2 * 2) t := by
      have h1 : HasDerivAt (fun s : ℝ => a₀ - 4 * s) (0 - 4 * 1) t :=
        (hasDerivAt_const t a₀).sub ((hasDerivAt_id t).const_mul 4)
      convert h1 using 1
      ring
    have hQ : ∀ x : ℝ, Q x x x = 0 := by intro x; unfold Q; ring
    refine ⟨hat, ha_deriv, ?_, ?_, ?_⟩
    · rw [hQ, neg_zero]
      exact hasDerivAt_const t (2 / a₀)
    · rw [hQ, neg_zero, zero_add]
      have hd := (hasDerivAt_const t (2 : ℝ)).div ha_deriv hat.ne'
      exact hd.congr_deriv (by rw [div_pow]; ring)
    · intro htpos
      exact div_lt_div_of_pos_left (by norm_num) hat (by linarith)
