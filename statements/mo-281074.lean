import Mathlib

/-!
# Admissible tuples versus prime tuples

Source: https://mathoverflow.net/questions/281074
Credit: @anthoctz

Let `ρ*(x)` be the maximal length of an admissible sequence in `[1, x]`, i.e. of a set of
integers in `[1, x]` that does not cover all the residue classes modulo any `n ≥ 2`. Hensley and
Richards showed `ρ*(x) > π(x)` for `x = 20000`, and Clark and Jarvis (2001) found that already
`x = 4916` satisfies `ρ*(x) > π(x)`. The question asks whether smaller values of `x` with
`ρ*(x) > π(x)` are available.

The comments on the page answer it: by Engelsma's computations, `x = 3159` works (there is an
admissible set of `447` integers in `[1, 3159]`, while `π(3159) = 446`). The statement records
that some `x < 4916` satisfies `ρ*(x) > π(x)`.
-/

namespace OMA.S_mo_281074

/-- A set `S` of natural numbers is admissible if for every `n ≥ 2` some residue class
modulo `n` contains no element of `S`. -/
def Admissible (S : Finset ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ r : ℕ, ∀ s ∈ S, ¬ s ≡ r [MOD n]

/-- `ρ*(x)`: the maximal size of an admissible set contained in `[1, x]`. -/
noncomputable def rhoStar (x : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 x ∧ Admissible S ∧ S.card = k}

/-- There is a value `x < 4916` with `ρ*(x) > π(x)`. -/
theorem main : ∃ x : ℕ, x < 4916 ∧ Nat.primeCounting x < rhoStar x := by
  sorry

end OMA.S_mo_281074
