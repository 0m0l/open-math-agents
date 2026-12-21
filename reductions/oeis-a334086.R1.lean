import OMAStatements.S_oeis_a334086

-- Reduction oeis-a334086.R1 of A334086: Positive numbers not of the form 2*x^4 + y*(y+1)/2 + z*(z+1)/2.
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The conjecture has a finite part and an open part.

* H1, finite: up to 4592329 (the largest known term) there are exactly 216 positive integers that
  are not of the form `2x^4 + y(y+1)/2 + z(z+1)/2`. This is a finite computation: a bitset sumset
  decides it (OR the shifted copies of the triangular-number bitset by every triangular number,
  then by every `2x^4`), using only the kernel's accelerated shifts and ors.
* H2, open: every integer above 4592329 has such a form (Sun found no exception below 10^8, and
  Resta none below 10^9).

`main` identifies the set of non-representable positive integers with its part below 4592329 by H2,
and reads off the count from H1. (Note that `Set.ncard` of an infinite set is 0, so the target
`= 216` really encodes finiteness plus the exact count.)
-/

namespace OMA.R_oeis_a334086_R1

open OMA.S_oeis_a334086

/-- Finite part: exactly 216 exceptions up to 4592329. -/
def H1 : Prop :=
  Set.ncard {n : ℕ | 0 < n ∧ n ≤ 4592329 ∧ ¬ Rep n} = 216

/-- Open part: every integer above 4592329 is of the form `2x^4 + y(y+1)/2 + z(z+1)/2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4592329 < n → Rep n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334086.main := by
  intro hcard htail
  have hS : {n : ℕ | 0 < n ∧ ¬ Rep n} = {n : ℕ | 0 < n ∧ n ≤ 4592329 ∧ ¬ Rep n} := by
    ext n
    constructor
    · rintro ⟨h0, h⟩
      refine ⟨h0, ?_, h⟩
      by_contra hle
      exact h (htail n (by omega))
    · rintro ⟨h0, -, h⟩
      exact ⟨h0, h⟩
  rw [hS]
  exact hcard

end OMA.R_oeis_a334086_R1
