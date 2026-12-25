import OMAStatements.S_mo_416143
import Mathlib

open OMA.S_mo_416143 Real in
theorem OMA.solution : type_of% @OMA.S_mo_416143.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro fz fzb μ h hμ J
    have m0 := norm_nonneg μ
    have d : 0 < 1 - ‖μ‖ := by linarith
    have hb : ‖fzb‖ = ‖μ‖ * ‖fz‖ := by rw [h, norm_mul]
    have hJ : J = (1 - ‖μ‖ ^ 2) * ‖fz‖ ^ 2 := by
      show ‖fz‖ ^ 2 - ‖fzb‖ ^ 2 = _
      rw [hb]; ring
    have p : 0 < 1 - ‖μ‖^2 := by nlinarith
    have e : (‖fz‖ + ‖fzb‖) ^ 2 = qcDil ‖μ‖ * J := by
      rw [hJ, hb]; unfold qcDil; field_simp; ring
    refine ⟨?_, hJ, ?_, ?_, e, ?_⟩
    · unfold qcDil; rw [le_div_iff₀ d]; linarith
    · rw [hJ]; exact mul_nonneg p.le (sq_nonneg _)
    · intro h0
      rw [hJ]
      have := norm_pos_iff.mpr h0
      exact mul_pos p (by positivity)
    · rw [← e]
      nlinarith [norm_nonneg fz, norm_nonneg fzb, mul_nonneg (norm_nonneg fz) (norm_nonneg fzb)]
  · intro r ρ R hr h1 h2
    have hρ : 0 < ρ := hr.trans h1
    have hR : 0 < R := hρ.trans h2
    have tp : 0 < 2 * π := by have := pi_pos; positivity
    have pos : ∀ a b : ℝ, 0 < a → a < b → 0 < annMod a b := fun a b ha hab => by
      unfold annMod
      exact div_pos (log_pos (by rw [lt_div_iff₀ ha]; linarith)) tp
    have add : annMod r ρ + annMod ρ R = annMod r R := by
      unfold annMod
      rw [log_div hρ.ne' hr.ne', log_div hR.ne' hρ.ne', log_div hR.ne' hr.ne']; ring
    refine ⟨pos r R hr (h1.trans h2), ?_, add, ?_⟩
    · rw [integral_one_div_of_pos hr hR]; rfl
    · have := pos ρ R hρ h2
      linarith
  · have h : Filter.Tendsto (fun r : ℝ => log r⁻¹) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    have tp : 0 < 2 * π := by have := pi_pos; positivity
    have := h.atTop_div_const tp
    refine this.congr (fun r => ?_)
    unfold annMod
    rw [one_div]
  · intro μp μm kp km z h1 h2 hp hm μ
    have a : ‖μ z‖ ≤ max kp km := by
      show ‖if ‖z‖ < 1 then μp z else μm z‖ ≤ _
      split_ifs with h
      · exact (hp z h).trans (le_max_left _ _)
      · exact (hm z (not_lt.mp h)).trans (le_max_right _ _)
    have b : max kp km < 1 := max_lt h1 h2
    refine ⟨a, b, fun _ => ?_⟩
    unfold qcDil
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
