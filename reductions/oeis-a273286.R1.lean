import OMAStatements.S_oeis_a273286

/-!
# Reduction of OEIS A273286

The target has two parts with genuinely different content:

1. `Set.Infinite {n | ∃ p q, D n p q}` — **infinitely many** `n` admit a witness pair (a density/infinitude claim).
2. `∀ n p q p' q', D n p q → D n p' q' → p = p' ∧ q = q'` — for each such `n` the witness pair is **unique** (a
   determinacy claim).

These do not imply one another: an infinite set of `n` may have many witnesses each, and uniqueness at every `n` says
nothing about how many `n` work. So the conjunction splits into an existence/density obligation and a uniqueness
obligation — different proof techniques (construction versus analysis of the predicate `D`) — and `main` pairs them.
-/

namespace OMA.R_oeis_a273286_R1

open OMA.S_oeis_a273286

/-- Infinitely many `n` admit a witness pair. -/
def H1 : Prop := Set.Infinite {n : ℕ | ∃ p q : ℕ, D n p q}

/-- The witness pair is unique whenever it exists. -/
def H2 : Prop := ∀ n p q p' q' : ℕ, D n p q → D n p' q' → p = p' ∧ q = q'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273286.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a273286_R1
