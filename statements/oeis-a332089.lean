import Mathlib

/-!
# OEIS A332089: Lexicographically first minimal superpermutations

Source: https://oeis.org/A332089 (lefttosolve: https://lefttosolve.com/p/oeis-a332089)

A superpermutation of order `n` is a finite word over an `n`-element alphabet (here `Fin n`)
that contains every permutation `σ : Equiv.Perm (Fin n)` as a contiguous substring (`List.IsInfix`).
For `n = 1, 2, 3, 4, 5`, the minimal length of a superpermutation of order `n` equals
`∑_{k=1}^n k!` (1, 3, 9, 33, 153), and it was long conjectured that this formula held for all `n`.

In 2014, Robin Houston disproved this conjecture at `n = 6` by constructing superpermutations
of order `6` of length `872`, strictly less than the conjectured minimal length
`∑_{k=1}^6 k! = 873`.

`main` formalizes Houston's theorem: there exists a superpermutation of `Fin 6` of length `872`,
which is strictly less than `∑ k ∈ Finset.Icc 1 6, Nat.factorial k`.
-/

namespace OMA.S_oeis_a332089

/-- A word `w : List (Fin n)` is a superpermutation of order `n` if every permutation
`σ : Equiv.Perm (Fin n)` occurs as a contiguous sublist (`List.IsInfix`) of `w`. -/
def IsSuperpermutation (n : ℕ) (w : List (Fin n)) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), List.ofFn σ <:+: w

/-- Robin Houston's disproof (2014) of the `∑_{k=1}^n k!` minimal superpermutation length
conjecture at `n = 6`: there exists a superpermutation of `Fin 6` of length `872`, strictly
shorter than `∑_{k=1}^6 k! = 873`. -/
theorem main :
    ∃ w : List (Fin 6),
      IsSuperpermutation 6 w ∧
      w.length = 872 ∧
      w.length < ∑ k ∈ Finset.Icc 1 6, Nat.factorial k := by
  sorry

end OMA.S_oeis_a332089
