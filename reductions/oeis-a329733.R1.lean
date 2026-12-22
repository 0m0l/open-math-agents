import OMAStatements.S_oeis_a329733

/-!
# Reduction of OEIS A329733

The target characterises the record positions of the sequence:

  `∀ n, (∀ k < n, a k < a n) ↔ (n = 0 ∨ (n.Prime ∧ n ≠ 2))`

Left of the `↔` is "every earlier value is smaller" (a record-position condition); right of it is
"`n` is `0`, or `n` is an odd prime". **Both directions carry real content:**

* `→`: a record position must be `0` or an odd prime — an arithmetic exclusion argument.
* `←`: every odd prime (and `0`) really is a record position — a construction/growth argument.

Neither direction is trivial, so the `↔` splits into two independent, separately meaningful claims. `main`
reassembles them with `Iff.intro`.
-/

namespace OMA.R_oeis_a329733_R1

open OMA.S_oeis_a329733

/-- A record position is either `0` or an odd prime. -/
def H1 : Prop := ∀ n : ℕ, (∀ k < n, a k < a n) → (n = 0 ∨ (n.Prime ∧ n ≠ 2))

/-- `0` and every odd prime are record positions. -/
def H2 : Prop := ∀ n : ℕ, (n = 0 ∨ (n.Prime ∧ n ≠ 2)) → (∀ k < n, a k < a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329733.main := by
  intro h1 h2 n
  exact Iff.intro (h1 n) (h2 n)

end OMA.R_oeis_a329733_R1
