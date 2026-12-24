import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient

/-!
# Joint totient sums for two sequences with controlled multiplicities

Source: https://mathoverflow.net/questions/401032 (Joshua Stucky).
Credit: @Cameron-Lyons

The post asks for results on joint means of arithmetic functions on two
structured sequences, explicitly including upper and lower bounds. We give
a class of pairs for Euler's totient function, then specialize to the third
displayed example, the two floor powers, for arbitrary exponents in (0,1].
The constants are explicit, the estimates hold for all positive cutoffs,
and the two exponents need not be distinct.

The general class is defined using only the separate multiplicities of
the input values. The sequences can be arbitrarily dependent. The sums
run over positive n up to N. This answers the request for examples and
bounds, without claiming a survey or a solution of the motivating
von Mangoldt problem.
-/

namespace OMA.S_mo_401032
open Finset

/-- The input values are in [1,M]. Each occurs at most A times the average
multiplicity N/M. -/
def Sample (N M : ℕ) (A : ℝ) (u : ℕ → ℕ) : Prop :=
  1 ≤ M ∧ 0 ≤ A ∧ (∀ i ∈ Icc 1 N, u i ∈ Icc 1 M) ∧
    ∀ m ∈ Icc 1 M, (((Icc 1 N).filter fun i => u i = m).card : ℝ) ≤ A * N / M

noncomputable def joint (N : ℕ) (u v : ℕ → ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, ((u n).totient : ℝ) * ((v n).totient : ℝ)

noncomputable def floorPower (a : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) ^ a⌋₊

theorem main :
    (∀ (N M K : ℕ) (A B : ℝ) (u v : ℕ → ℕ), 1 ≤ N →
      Sample N M A u → Sample N K B v →
      (N : ℝ) * M * K * Real.exp (-3 * (A + B)) ≤ joint N u v ∧
      joint N u v ≤ (N : ℝ) * M * K) ∧
    (∀ (a b : ℝ), 0 < a → a ≤ 1 → 0 < b → b ≤ 1 →
      ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) ^ (1 + a + b) / 4 * Real.exp (-6 * (1/a + 1/b)) ≤
          joint N (floorPower a) (floorPower b) ∧
      joint N (floorPower a) (floorPower b) ≤ (N : ℝ) ^ (1 + a + b)) := by
  sorry

end OMA.S_mo_401032
