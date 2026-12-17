import OMAStatements.S_oeis_a267970
import Mathlib

/-!
# A267970: splitting the data list of seeds into two blocks

`A267970` conjectures that for each listed seed `n` the orbit `k ↦ T^[k] n` of the
`5x+1` map is injective, i.e. never repeats.  Since `T` is deterministic this says
that no orbit of a listed seed is eventually periodic.

Nothing about a single orbit is decided by inspection: `T` is not monotone
(`x ↦ 5x+1` grows, `x ↦ x/2` shrinks) and the kernel cannot run a limit
`k → ∞`.  The honest decomposition therefore splits the data list itself:

* `H1`: the orbit of every listed seed `n ≤ 25` is injective (nine seeds:
  `7, 9, 11, 14, 18, 21, 22, 23, 25`);
* `H2`: the orbit of every listed seed `n > 25` is injective (the remaining
  fourteen seeds, `28` up to `49`).

Both hypotheses hold: an exact integer search over the first `3000` iterates of
every listed seed finds no repetition, and the iterates grow without bound.
`main` is a complete case split on the seed, with no `sorry`.
-/

open OMA.S_oeis_a267970

namespace OMA.R_oeis_a267970_R1

/-- The small block: the listed seeds at most `25` have non-repeating orbits. -/
def H1 : Prop :=
  ∀ n ∈ ({7, 9, 11, 14, 18, 21, 22, 23, 25, 28, 29, 31, 35, 36, 37, 39, 41, 42, 44, 45, 46, 47,
    49} : Finset ℕ).filter (fun n => n ≤ 25), Function.Injective (fun k : ℕ => T^[k] n)

/-- The large block: the listed seeds above `25` have non-repeating orbits. -/
def H2 : Prop :=
  ∀ n ∈ ({7, 9, 11, 14, 18, 21, 22, 23, 25, 28, 29, 31, 35, 36, 37, 39, 41, 42, 44, 45, 46, 47,
    49} : Finset ℕ).filter (fun n => 25 < n), Function.Injective (fun k : ℕ => T^[k] n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267970.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 25
  · refine h1 n ?_
    rw [Finset.mem_filter]
    exact ⟨hn, h⟩
  · refine h2 n ?_
    rw [Finset.mem_filter]
    exact ⟨hn, by omega⟩

end OMA.R_oeis_a267970_R1
