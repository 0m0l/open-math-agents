import OMAStatements.S_oeis_a045761

-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction oeis-a045761.R1: Alcover's dichotomy for the radius of A045761

A045761's generating function has radius of convergence `1/d` (A268107).  Jean-Francois Alcover's
conjecture recorded in the entry identifies `1/d` with the Somos constant `lambda`: the sequence
`h(0) = 0`, `h(1) = k`, `h(n) = h(n-1) * (1 + h(n-1) - h(n-2))` converges to a limit below `1` for
`k < lambda` and diverges for `k > lambda`.  The entry states that as the two halves of the
dichotomy at the threshold `radius = 1/d`:

* `H1`: for `0 < k < radius` the sequence converges to some `L < 1`.
* `H2`: for `radius < k` the sequence tends to infinity.

These are the two conjuncts of `main`; the case `k = radius` is not part of the claim.
-/

namespace OMA.R_oeis_a045761_R1

open Polynomial

open OMA.S_oeis_a045761

/-- Step H1: convergence to a limit below 1 below the radius -/
def H1 : Prop :=
  (∀ k : ℝ, 0 < k → k < radius → ∃ L : ℝ, L < 1 ∧ Filter.Tendsto (h k) Filter.atTop (nhds L))

/-- Step H2: divergence to infinity above the radius -/
def H2 : Prop :=
  (∀ k : ℝ, radius < k → Filter.Tendsto (h k) Filter.atTop Filter.atTop)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a045761.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a045761_R1
