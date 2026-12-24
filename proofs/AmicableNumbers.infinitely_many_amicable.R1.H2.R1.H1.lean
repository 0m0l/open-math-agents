import OMAReductions.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1
import Mathlib

-- Credit: @mjkang-estrella
open scoped ArithmeticFunction.sigma

-- A single odd amicable pair suffices throughout the interval.
theorem OMA.solution : OMA.R_AmicableNumbers_infinitely_many_amicable_R1_H2_R1.H1 := by
  intro N _ h
  refine ⟨1175265, 1438983, by omega, by decide, ?_⟩
  have mul (x y : ℕ) (hc : x.Coprime y) : σ 1 (x * y) = σ 1 x * σ 1 y :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc
  have core : σ 1 5733 = 10374 := by
    rw [show (5733 : ℕ) = 9 * 49 * 13 by decide, mul _ 13 (by decide), mul 9 49 (by decide)]
    decide
  rw [show (1175265 : ℕ) = 5733 * 205 by decide,
      show (1438983 : ℕ) = 5733 * 251 by decide, mul 5733 205 (by decide),
      mul 5733 251 (by decide), core, show (205 : ℕ) = 5 * 41 by decide, mul 5 41 (by decide)]
  decide
