import OMAReductions.R_mse_4815847_R1_H2_R2_H1_R1_H1_R1
import Mathlib

open Finset OMA.S_mse_4815847

/-! Split at the least admissible value. -/

namespace OMA.R_mse_4815847_R1_H2_R2_H1_R1_H1_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 300 < n → n % 2 = 0 → n = 301 → ∀ u v : ℤ, (∑ p ∈ (entries n).filter (fun p => ¬ ((p.1 : ℤ) + p.2 < u ∨ (p.1 : ℤ) + p.2 = u ∧ (p.1 : ℤ) ≤ v)), p.1.choose p.2) ≠ ∑ p ∈ (entries n).filter (fun p => (p.1 : ℤ) + p.2 < u ∨ (p.1 : ℤ) + p.2 = u ∧ (p.1 : ℤ) ≤ v), p.1.choose p.2
def H2 : Prop := ∀ n : ℕ, 300 < n → n % 2 = 0 → n ≠ 301 → ∀ u v : ℤ, (∑ p ∈ (entries n).filter (fun p => ¬ ((p.1 : ℤ) + p.2 < u ∨ (p.1 : ℤ) + p.2 = u ∧ (p.1 : ℤ) ≤ v)), p.1.choose p.2) ≠ ∑ p ∈ (entries n).filter (fun p => (p.1 : ℤ) + p.2 < u ∨ (p.1 : ℤ) + p.2 = u ∧ (p.1 : ℤ) ≤ v), p.1.choose p.2
theorem main : H1 → H2 → OMA.R_mse_4815847_R1_H2_R2_H1_R1_H1_R1.H1 := by
  intro hA hB n
  intro h1
  intro h2
  by_cases h : n = 301
  · exact hA n h1 h2 h
  · exact hB n h1 h2 h
end OMA.R_mse_4815847_R1_H2_R2_H1_R1_H1_R1_H1_R1
