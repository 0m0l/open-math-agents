import OMAReductions.R_oeis_a214922_R1_H1_R2_H2_R2
import Mathlib

-- Step H2: m - (2t)^3 = 2 (mod 8), so q = (m - (2t)^3) / 2 is a prime congruent to 1 mod 4.
-- By Fermat q = a^2 + b^2, and 2q = (a+b)^2 + (a-b)^2, so with d = |a - b| and
-- s = a + b we get m = s^2 + d^2 + (2t)^3.

theorem OMA.solution : OMA.R_oeis_a214922_R1_H1_R2_H2_R2.H2 := by
  intro m t hm ht hp
  have hc : (2 * t) ^ 3 = 8 * t ^ 3 := by ring
  have h3 : (m - (2 * t) ^ 3) / 2 % 4 ≠ 3 := by omega
  haveI := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq h3
  rcases le_total b a with h | h
  · obtain ⟨d, rfl⟩ : ∃ d, a = b + d := ⟨a - b, by omega⟩
    have e : (b + d + b) ^ 2 + d ^ 2 = 2 * ((b + d) ^ 2 + b ^ 2) := by ring
    exact ⟨b + d + b, d, 2 * t, by omega⟩
  · obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
    have e : (a + d + a) ^ 2 + d ^ 2 = 2 * (a ^ 2 + (a + d) ^ 2) := by ring
    exact ⟨a + d + a, d, 2 * t, by omega⟩
