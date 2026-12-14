import OMAStatements.S_mo_473805

-- Reduction mo-473805.R1 of The exponential sum over primes on average
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction R1 for mo-473805 (the `L¹` mean of the von Mangoldt exponential sum)

The target says that the `L¹` mean over `[0, 1]` of the exponential sum
`∑_{n ≤ N} Λ(n) e(nα)` is of order `√(N log N)`: for some positive constants `c` and `C` and
all large `N` it lies between `c √(N log N)` and `C √(N log N)`. The upper and the lower bound
are independent statements about the same quantity, so the target splits into them.

* H1: the upper bound `L1Mean N ≤ C √(N log N)` for all large `N`. By Cauchy-Schwarz the mean
  is at most the `L²` norm, whose square is a sum of `Λ(m) Λ(n)` over `m - n ≤ N`; this is the
  classical side.
* H2: the lower bound `c √(N log N) ≤ L1Mean N` for all large `N`. This is the open side
  (Vaughan's conjecture); the best known lower bounds are of order `√N`.

Each half has its own threshold `N₀`; the proof takes the larger one.
-/

namespace OMA.R_mo_473805_R1

open OMA.S_mo_473805

/-- Upper bound: for some `C > 0` the mean is at most `C √(N log N)` for all large `N`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    L1Mean N ≤ C * Real.sqrt (N * Real.log N)

/-- Lower bound: for some `c > 0` the mean is at least `c √(N log N)` for all large `N`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    c * Real.sqrt (N * Real.log N) ≤ L1Mean N

theorem main : H1 → H2 → type_of% @OMA.S_mo_473805.main := by
  intro ⟨C, hC, N₁, hup⟩ ⟨c, hc, N₂, hlow⟩
  refine ⟨c, C, hc, hC, max N₁ N₂, fun N hN => ⟨?_, ?_⟩⟩
  · exact hlow N (le_trans (le_max_right N₁ N₂) hN)
  · exact hup N (le_trans (le_max_left N₁ N₂) hN)

end OMA.R_mo_473805_R1
