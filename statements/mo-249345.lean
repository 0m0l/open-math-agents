import Mathlib

/-!
# L2-minimizing makespan versus L-infinity-minimizing makespan

Source: https://mathoverflow.net/questions/249345
Credit: @zarnab222-dev

The question compares the least makespan L_inf of a partition of n positive numbers into m parts
with the makespan L_2 of a partition minimizing the sum of squares of the part sizes (ties broken
toward the larger makespan), and asserts for the example n = 6, m = 3 with numbers
13, 9, 9, 6, 6, 6: L_inf is 18, attained by (13), (9,9), (6,6,6), while the partition minimizing
the sum of squares is (13,6), (9,6), (9,6), so L_2 / L_inf = 19/18. Stated here: the least
makespan is 18, and some sum-of-squares minimizer has makespan 19 while every sum-of-squares
minimizer has makespan at most 19 (so L_2 = 19 with the stated tie-breaking).
Conventions: a partition into 3 parts is a map from the 6 indexed numbers to Fin 3 (parts may
be empty); the load of a part is the sum of the numbers sent to it.
-/

namespace OMA.S_mo_249345

/-- The six numbers of the example. -/
def xs : Fin 6 → ℕ := ![13, 9, 9, 6, 6, 6]

/-- Size of part `j` under the assignment `σ`. -/
def load (σ : Fin 6 → Fin 3) (j : Fin 3) : ℕ := ∑ i, if σ i = j then xs i else 0

/-- Largest part size. -/
def makespan (σ : Fin 6 → Fin 3) : ℕ := Finset.univ.sup (load σ)

/-- Sum of the squares of the part sizes. -/
def sumsq (σ : Fin 6 → Fin 3) : ℕ := ∑ j, load σ j ^ 2

theorem main : (∃ σ, makespan σ = 18) ∧ (∀ σ, 18 ≤ makespan σ) ∧
    ∃ σ, (∀ τ, sumsq σ ≤ sumsq τ) ∧ makespan σ = 19 ∧
      ∀ τ, sumsq τ = sumsq σ → makespan τ ≤ 19 := by
  sorry

end OMA.S_mo_249345
