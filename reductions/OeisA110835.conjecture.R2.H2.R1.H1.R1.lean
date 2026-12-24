import OMAReductions.R_OeisA110835_conjecture_R2_H2_R1
import Mathlib

/-!
  Threshold split for H1 of OeisA110835.conjecture.R2.H2.R1 at x = 500.
  For every 256 ≤ x ≤ 500, x.sqrt ≥ 16 and (2 * x.sqrt + 3).sqrt ≥ 5, so the window has width
  at least 34, covered by the nine primes 283, 317, 349, 383, 409, 443, 467, 499, 523.
  The leftover is every x > 500.
-/

namespace OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1

def H1 : Prop :=
  ∀ x : ℕ, 256 ≤ x → x ≤ 500 →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + x.sqrt + 3 + 3 * (2 * x.sqrt + 3).sqrt

def H2 : Prop :=
  ∀ x : ℕ, 500 < x →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + x.sqrt + 3 + 3 * (2 * x.sqrt + 3).sqrt

theorem H1_holds : H1 := by
  intro x hxlo hxhi
  have hs1 : 16 ≤ x.sqrt := Nat.le_sqrt.mpr (by omega)
  have hs2 : 5 ≤ (2 * x.sqrt + 3).sqrt := Nat.le_sqrt.mpr (by omega)
  have hwid : x + 34 ≤ x + x.sqrt + 3 + 3 * (2 * x.sqrt + 3).sqrt := by omega
  by_cases h1 : x < 283
  · exact ⟨283, by norm_num, h1, by omega⟩
  by_cases h2 : x < 317
  · exact ⟨317, by norm_num, h2, by omega⟩
  by_cases h3 : x < 349
  · exact ⟨349, by norm_num, h3, by omega⟩
  by_cases h4 : x < 383
  · exact ⟨383, by norm_num, h4, by omega⟩
  by_cases h5 : x < 409
  · exact ⟨409, by norm_num, h5, by omega⟩
  by_cases h6 : x < 443
  · exact ⟨443, by norm_num, h6, by omega⟩
  by_cases h7 : x < 467
  · exact ⟨467, by norm_num, h7, by omega⟩
  by_cases h8 : x < 499
  · exact ⟨499, by norm_num, h8, by omega⟩
  exact ⟨523, by norm_num, by omega, by omega⟩

theorem main : H1 → H2 → OMA.R_OeisA110835_conjecture_R2_H2_R1.H1 := by
  intro h1 h2 x hx
  rcases Nat.lt_or_ge 500 x with h | h
  · exact h2 x h
  · exact h1 x hx h

end OMA.R_OeisA110835_conjecture_R2_H2_R1_H1_R1
