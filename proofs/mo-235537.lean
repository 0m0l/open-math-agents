import OMAStatements.S_mo_235537
import Mathlib

open OMA.S_mo_235537

theorem OMA.solution : type_of% @OMA.S_mo_235537.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Kbar κ₁ κ₂
    have hid : (meanCurv κ₁ κ₂) ^ 2 - gaussCurv Kbar κ₁ κ₂ + Kbar = traceFreeSq κ₁ κ₂ := by
      unfold meanCurv gaussCurv traceFreeSq; ring
    refine ⟨hid, by rw [hid]; unfold traceFreeSq; positivity, ?_⟩
    rw [hid]; unfold traceFreeSq
    exact ⟨fun h => by linarith [sq_eq_zero_iff.mp h], fun h => by rw [h]; ring⟩
  · intro Kbar Kbar' κ₁ κ₂ lam s dA hlam
    dsimp only
    have hid : ∀ (Kb a b : ℝ), (meanCurv a b) ^ 2 - gaussCurv Kb a b + Kb = traceFreeSq a b :=
      fun Kb a b => by unfold meanCurv gaussCurv traceFreeSq; ring
    have hconf : traceFreeSq (lam⁻¹ * κ₁ + s) (lam⁻¹ * κ₂ + s) * (lam ^ 2 * dA) =
        traceFreeSq κ₁ κ₂ * dA := by
      unfold traceFreeSq; field_simp [hlam.ne']; ring
    exact ⟨hconf, by rw [hid, hid, hconf]⟩
  · unfold meanCurv gaussCurv; exact ⟨by ring, by ring, by ring⟩
  · unfold meanCurv gaussCurv; exact ⟨by ring, by ring, by ring, by ring⟩
