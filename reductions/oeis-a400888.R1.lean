import OMAStatements.S_oeis_a400888

-- Reduction oeis-a400888.R1 of A400888: Contents of the quarter-turn corrected Stern vectors associated with the column words of the Gosper-Lafitte triangle.
-- Credit: @haiyu-nb
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A400888 split by the parity of the value

The entry states, as results rather than as conjectures, that every positive integer divides some
term and that every positive **even** integer occurs infinitely often as a term; the remaining open
content is the odd case, where in particular 51, 55 and 57 are absent for `n < 20000`.

So the target splits into the even half `H1` (an infinite-occurrence statement, strictly stronger
than what `main` needs) and the odd half `H2`, which is exactly the part still open. `main` is the
parity case split of `Nat.even_or_odd`, and there is no other glue: `H1 ∧ H2` is the statement.
-/

namespace OMA.R_oeis_a400888_R1

open OMA.S_oeis_a400888

/-- Even half, in the form the entry states it: every positive even `m` occurs as `a n` infinitely
often, hence in particular for arbitrarily large `n`. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → Even m → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ a n = m

/-- Odd half: every positive odd `m` occurs as `a n`. This is the part of the conjecture that the
entry leaves open (`51`, `55`, `57` do not occur below `20000`). -/
def H2 : Prop := ∀ m : ℕ, 0 < m → Odd m → ∃ n : ℕ, a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400888.main := by
  intro h1 h2 m hm
  rcases Nat.even_or_odd m with he | ho
  · obtain ⟨n, _, hn⟩ := h1 m hm he 0
    exact ⟨n, hn⟩
  · exact h2 m hm ho

end OMA.R_oeis_a400888_R1
