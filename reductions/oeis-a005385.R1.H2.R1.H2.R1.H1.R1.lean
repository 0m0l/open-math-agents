import OMAReductions.R_oeis_a005385_R1_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a005385
open Finset
open ArithmeticFunction (moebius vonMangoldt)

/-! Split at the least admissible value. -/

namespace OMA.R_oeis_a005385_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop := ∀ D : ℕ, 1625 ≤ D → D = 1625 → (∑ d ∈ Icc 1 D with d.Coprime 6, (moebius d : ℝ) * Real.log d / Nat.totient d) ≤ -2
def H2 : Prop := ∀ D : ℕ, 1625 ≤ D → D ≠ 1625 → (∑ d ∈ Icc 1 D with d.Coprime 6, (moebius d : ℝ) * Real.log d / Nat.totient d) ≤ -2
theorem main : H1 → H2 → OMA.R_oeis_a005385_R1_H2_R1_H2_R1.H1 := by
  intro hA hB D
  intro h1
  by_cases h : D = 1625
  · exact hA D h1 h
  · exact hB D h1 h
end OMA.R_oeis_a005385_R1_H2_R1_H2_R1_H1_R1
