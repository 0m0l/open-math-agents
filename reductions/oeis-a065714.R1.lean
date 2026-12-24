import OMAStatements.S_oeis_a065714

/-!
# Reduction of OEIS A065714

The target describes the **level sets** `{n | a n = x}` in three increasingly informative ways:

1. `(∀ x, {n | a n = x}.Finite)` — every level set is **finite**: each value occurs only finitely often.
2. `(∀ x < N.length, Nat.card {n | a n = x} = N.getD x 0)` — the **exact cardinality** of each level set is recorded in
   the array `N`.
3. `(∀ x < I.length, a (I.getD x 0) = x ∧ ∀ n, a n = x → n ≤ I.getD x 0)` — `I` records a **greatest index** attaining
   `x`: it is attained there, and no later index attains it.

These are independent statements of increasing specificity: finiteness says nothing about cardinalities; cardinalities do
not say where the values occur; and the greatest-index characterisation is neither implied by nor implies the counts.
Each is separately attackable — finiteness by a growth argument, cardinalities by computation, the greatest-index claim by
monotonicity. `main` regroups them.
-/

namespace OMA.R_oeis_a065714_R1

open OMA.S_oeis_a065714

/-- Every level set is finite. -/
def H1 : Prop := ∀ x : ℕ, {n : ℕ | a n = x}.Finite

/-- The recorded cardinalities are exact. -/
def H2 : Prop := ∀ x : ℕ, x < N.length → Nat.card {n : ℕ | a n = x} = N.getD x 0

/-- `I` records a greatest index attaining each value. -/
def H3 : Prop :=
  ∀ x : ℕ, x < I.length →
    a (I.getD x 0) = x ∧ ∀ n : ℕ, a n = x → n ≤ I.getD x 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a065714.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a065714_R1
