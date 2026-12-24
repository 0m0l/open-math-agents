import OMAReductions.R_oeis_a214922_R1_H1_R2_H2_R2
import Mathlib

-- Step H1: m - (4t+1)^3 is a prime congruent to 1 mod 4, since m = 2 (mod 8) and
-- (4t+1)^3 = 1 (mod 4). By Fermat it is a sum of two squares a^2 + b^2, so
-- m = a^2 + b^2 + (4t+1)^3.

theorem OMA.solution : OMA.R_oeis_a214922_R1_H1_R2_H2_R2.H1 := by
  intro m t hm ht hp
  have hc : (4 * t + 1) ^ 3 = 4 * (16 * t ^ 3 + 12 * t ^ 2 + 3 * t) + 1 := by ring
  have h3 : (m - (4 * t + 1) ^ 3) % 4 ≠ 3 := by omega
  haveI := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq h3
  exact ⟨a, b, 4 * t + 1, by omega⟩
