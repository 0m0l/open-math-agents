import OMAStatements.S_oeis_a324037

/-!
# Reduction of OEIS A324037

For every `n` the target asserts three independent facts about two iteration processes:

1. `∃ k, fs^[k] (1 + 2 * n) = 1` — the `fs` iteration starting at `1 + 2n` **reaches `1`** (termination of one map).
2. `∃ k, f^[k] n = 0` — the `f` iteration starting at `n` **reaches `0`** (termination of the other map).
3. `a n = b n` — the two resulting sequences **agree**.

These are independent: termination of `fs` says nothing about termination of `f` (different maps on different
arguments), and neither termination claim identifies the resulting values, so the agreement `a n = b n` is a separate
arithmetic statement. Splitting yields three separately attackable obligations — two termination proofs and one
identification — and `main` regroups them.
-/

namespace OMA.R_oeis_a324037_R1

open OMA.S_oeis_a324037

/-- The `fs` iteration from `1 + 2n` reaches `1`. -/
def H1 : Prop := ∀ n : ℕ, ∃ k, fs^[k] (1 + 2 * n) = 1

/-- The `f` iteration from `n` reaches `0`. -/
def H2 : Prop := ∀ n : ℕ, ∃ k, f^[k] n = 0

/-- The two sequences agree. -/
def H3 : Prop := ∀ n : ℕ, a n = b n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a324037.main := by
  intro h1 h2 h3 n
  exact ⟨h1 n, h2 n, h3 n⟩

end OMA.R_oeis_a324037_R1
