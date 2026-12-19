import OMAStatements.S_oeis_a276511

/-!
# Reduction of OEIS A276511

With `x := catalanMersenne 4` and `candidate := 2^x + 2x - 3`, the target asserts three independent facts:

1. `inA276511 candidate` — the constructed `candidate` **belongs to A276511**.
2. `{p | p < candidate ∧ inA276511 p}.ncard = 4` — there are **exactly four** members of the sequence below `candidate`, so
   `candidate` is the fifth term.
3. `∀ k, (catalanMersenne k).Prime → (2^(catalanMersenne k) - 1).Prime` — a **general implication**: whenever a Catalan
   number is prime, the corresponding Mersenne number `2^p - 1` is prime.

These are independent: (1) is a single membership fact, (2) is a counting statement about the initial segment, and (3) is a
universally quantified implication about a different family entirely. In particular (2) does not follow from (1) (membership
gives no count), and (3) says nothing about the specific `candidate`. Splitting gives three separately attackable claims;
`main` regroups them. The `let` bindings are repeated in each `H` because the file lint allows only the `H` definitions.
-/

namespace OMA.R_oeis_a276511_R1

open OMA.S_oeis_a276511

/-- The constructed candidate is a member. -/
def H1 : Prop :=
  let x := catalanMersenne 4
  let candidate := 2 ^ x + 2 * x - 3
  inA276511 candidate

/-- Exactly four members precede the candidate. -/
def H2 : Prop :=
  let x := catalanMersenne 4
  let candidate := 2 ^ x + 2 * x - 3
  {p : ℕ | p < candidate ∧ inA276511 p}.ncard = 4

/-- Prime Catalan numbers give prime Mersenne numbers. -/
def H3 : Prop :=
  ∀ k : ℕ, (catalanMersenne k).Prime → (2 ^ catalanMersenne k - 1).Prime

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a276511.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a276511_R1
