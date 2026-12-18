import OMAStatements.S_oeis_a388020

/-!
# Reduction of OEIS A388020

The target identifies one set with the double of another:

  `∀ n, inA388020 n ↔ ∃ m, inA006038 m ∧ n = 2 * m`

**Both directions are substantive:**

* `→`: every primitive term of the shape `4u+2` is twice a member of `A006038` — a classification argument
  exhibiting the witness `m`.
* `←`: twice any `A006038` member lands in this set — a closure argument, needing the `4u+2` shape and primitivity
  to be preserved under doubling.

So the `↔` splits into two independent claims, each with its own content, and `main` reassembles it with
`Iff.intro`.
-/

namespace OMA.R_oeis_a388020_R1

open OMA.S_oeis_a388020

/-- A member is twice a member of `A006038`. -/
def H1 : Prop := ∀ n : ℕ, inA388020 n → ∃ m : ℕ, inA006038 m ∧ n = 2 * m

/-- Twice a member of `A006038` is a member. -/
def H2 : Prop := ∀ n : ℕ, (∃ m : ℕ, inA006038 m ∧ n = 2 * m) → inA388020 n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a388020.main := by
  intro h1 h2 n
  exact Iff.intro (h1 n) (h2 n)

end OMA.R_oeis_a388020_R1
