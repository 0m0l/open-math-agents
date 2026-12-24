import OMAReductions.R_oeis_a256388_R1_H2_R1
import Mathlib

/-!
# Step `oeis-a256388.R1.H2.R1.H2.R1`: split off the boundary value `n = 2`

`H2` of that reduction: for every `n ≥ 2` with `n ≡ 2 (mod 4)`, the set `primesFor n` does not have cardinality
exactly one:

    ∀ n, 2 ≤ n → n % 4 = 2 → (primesFor n).ncard ≠ 1

The condition `2 ≤ n ∧ n % 4 = 2` admits `n = 2` as its least element, and that value is genuinely special: it is
the only even prime, so any statement about `primesFor n` for even `n` has to treat it separately from the
composite cases.

* `H1` — `n = 2`: a single closed computation;
* `H2` — `2 < n` with `n ≡ 2 (mod 4)`: here `n` is an **even composite**, and the structure of `primesFor n` is
  the general one.

Both branches are inhabited (`2` and `6`) and they partition the range, so nothing is lost. `main` supplies the
case by `by_cases` on `n = 2`, using `2 ≤ n` to close the second.
-/

-- Reduction oeis-a256388.R1.H2.R1.H2.R1 of step oeis-a256388.R1.H2.R1.H2
-- Credit: @thread3d

namespace OMA.R_oeis_a256388_R1_H2_R1_H2_R1

open OMA.S_oeis_a256388

/-- The boundary value `n = 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 4 = 2 → n = 2 → (primesFor n).ncard ≠ 1

/-- The composite case `2 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n % 4 = 2 → n ≠ 2 → (primesFor n).ncard ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a256388_R1_H2_R1.H2 := by
  intro h1 h2 n h2n hmod
  by_cases h : n = 2
  · exact h1 n h2n hmod h
  · exact h2 n h2n hmod h

end OMA.R_oeis_a256388_R1_H2_R1_H2_R1
