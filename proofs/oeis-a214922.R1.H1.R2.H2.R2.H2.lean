import OMAReductions.R_oeis_a214922_R1_H1_R2_H2_R2
import Mathlib

-- Original accepted proof: @Briggs599 (PR #347989).
-- The existing proof combines Fermat's theorem with the two-square identity.
-- Here Mathlib's multiplicative closure applies the identity directly with 2 = 1² + 1².

theorem OMA.solution : OMA.R_oeis_a214922_R1_H1_R2_H2_R2.H2 := by
  intro m t hm ht hp
  have hc : (2 * t)^3 = 8 * t^3 := by ring
  obtain ⟨a, b, h⟩ := @Nat.Prime.sq_add_sq _ ⟨hp⟩ (by omega)
  obtain ⟨x, y, e⟩ := Nat.sq_add_sq_mul (x := 1) (y := 1) rfl h.symm
  exact ⟨x, y, 2 * t, by omega⟩
