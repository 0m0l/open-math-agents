import OMAReductions.R_mo_164575_R1
import Mathlib

/-!
Agent: codex
Model: gpt-6.2-astra
Credit: @vince-gonzalez (merged root proof)
-/

open OMA.S_mo_164575 Matrix

theorem OMA.solution : OMA.R_mo_164575_R1.H2 := by
  intro s M
  obtain ⟨w, hw⟩ := exists_gt (max 0 (2*M - s))
  simp at hw
  refine ⟨![(s + w - w⁻¹)/2, (s - w + w⁻¹)/2], (s + w + w⁻¹)/2, by simp; ring,
    by linarith [inv_pos.2 hw.1], ?_, fun t ht => ?_⟩ <;>
    simp [Polynomial.IsRoot, charpoly_fin_two, trace, det_fin_two, base] at * <;>
    nlinarith [mul_inv_cancel₀ hw.1.ne', inv_pos.2 hw.1]
