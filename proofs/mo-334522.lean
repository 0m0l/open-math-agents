-- Upstream: statements/mo-334522.lean (declaration OMA.S_mo_334522.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_334522
import Mathlib

namespace OMA.P_mo_334522

theorem main_proof : type_of% @OMA.S_mo_334522.main := by
  have part1 : ∀ (r : ℕ) (h : ℕ → ℕ → ℕ), (∀ p q : ℕ, h p q = h q p) →
      ∑ p ∈ Finset.range (2 * r + 2), h p (2 * r + 1 - p) =
        2 * ∑ p ∈ Finset.range (r + 1), h p (2 * r + 1 - p) := by
    intro r h hsym
    have hsplit : 2 * r + 2 = (r + 1) + (r + 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have h2 : ∑ p ∈ Finset.range (r + 1), h (r + 1 + p) (2 * r + 1 - (r + 1 + p)) =
        ∑ p ∈ Finset.range (r + 1), h p (2 * r + 1 - p) := by
      rw [← Finset.sum_range_reflect (fun p => h p (2 * r + 1 - p)) (r + 1)]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp' : p < r + 1 := Finset.mem_range.mp hp
      have ha : 2 * r + 1 - (r + 1 + p) = r - p := by omega
      have hb : 2 * r + 1 - (r + 1 - 1 - p) = r + 1 + p := by omega
      have hc : r + 1 - 1 - p = r - p := by omega
      rw [ha, hb, hc, hsym]
    rw [h2, ← two_mul]
  refine ⟨part1, ?_, ?_, ?_⟩
  · intro r h hsym hzero
    rw [part1 r h hsym]
    congr 1
    rw [Finset.sum_eq_single r]
    · have : 2 * r + 1 - r = r + 1 := by omega
      rw [this]
    · intro p hp hne
      have hp' : p < r + 1 := Finset.mem_range.mp hp
      exact hzero p (by omega) hne (by omega)
    · intro hr
      exact absurd (Finset.mem_range.mpr (by omega)) hr
  · intro V _ _ _
    rw [← Module.finrank_mul_finrank ℝ ℂ V, Complex.finrank_real_complex]
  · intro p q r h
    omega

end OMA.P_mo_334522

theorem OMA.solution : type_of% @OMA.S_mo_334522.main := OMA.P_mo_334522.main_proof
