import OMAStatements.S_oeis_a321855

/-!
# Reduction of OEIS A321855

The target asserts the existence of "good" permutations, in three increasingly constrained forms:

1. `∀ n > 0, ∃ f : Equiv.Perm (Fin n), Good f` — a good permutation exists (parity **unconstrained**).
2. `∀ n > 0, ∃ f, Equiv.Perm.sign f = 1 ∧ Good f` — a good permutation of **even** parity exists.
3. `∀ n > 2, ∃ f, Equiv.Perm.sign f = -1 ∧ Good f` — a good permutation of **odd** parity exists.

These are independent: the parity-constrained claims do not follow from the unconstrained one (existence says nothing
about sign), and the even and odd cases are mutually exclusive conclusions, so neither implies the other. The proofs also
differ in character — (1) is an existence/construction, while (2) and (3) additionally require controlling the sign (a
parity-counting argument). Splitting gives three separately attackable existence statements; `main` regroups them.
-/

namespace OMA.R_oeis_a321855_R1

open OMA.S_oeis_a321855

/-- A good permutation exists for every `n > 0`. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ∃ f : Equiv.Perm (Fin n), Good f

/-- A good *even* permutation exists for every `n > 0`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ f : Equiv.Perm (Fin n), Equiv.Perm.sign f = 1 ∧ Good f

/-- A good *odd* permutation exists for every `n > 2`. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 < n → ∃ f : Equiv.Perm (Fin n), Equiv.Perm.sign f = -1 ∧ Good f

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a321855.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a321855_R1
