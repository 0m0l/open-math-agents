import OMAStatements.S_oeis_a391938

/-!
# Reduction of OEIS A391938

The target characterises membership in the sequence:

  `∀ k, 1 ≤ k → k ≠ 5 → (IsTerm k ↔ NoPP k ∧ k < A373842 k)`

The right-hand side is a **conjunction** of two conditions (not divisible by any `p^p`, and the arithmetic
derivative at least `k`), so both directions of the `↔` carry real content:

* `→`: a term must satisfy both conditions — two separate exclusions/inequalities to establish.
* `←`: satisfying both conditions forces membership — a construction/closure argument.

`main` reassembles the equivalence with `Iff.intro`, passing both guards through.
-/

namespace OMA.R_oeis_a391938_R1

open OMA.S_oeis_a391938

/-- Being a term forces both conditions. -/
def H1 : Prop := ∀ k : ℕ, 1 ≤ k → k ≠ 5 → (IsTerm k → NoPP k ∧ k < A373842 k)

/-- Both conditions together force membership. -/
def H2 : Prop := ∀ k : ℕ, 1 ≤ k → k ≠ 5 → (NoPP k ∧ k < A373842 k → IsTerm k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a391938.main := by
  intro h1 h2 k hk h5
  exact Iff.intro (h1 k hk h5) (h2 k hk h5)

end OMA.R_oeis_a391938_R1
