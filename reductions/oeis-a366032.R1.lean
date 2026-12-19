import OMAStatements.S_oeis_a366032

/-!
# Reduction of OEIS A366032

The target is a **three-fold conjunction** whose parts play different roles:

1. `∀ n, 3 ≤ n → IsTerm n 0 → ¬ GilbreathConjecture` — if `n` is a term (with the `0` parameter) then the Gilbreath
   conjecture would fail; a **conditional refutation** linking the sequence to a famous conjecture.
2. `IsLeast (replacements 3) 7` — `7` is the **least** element of a replacement set (a minimality claim).
3. `IsTerm 3 2` — `3` is a term with parameter `2` (a membership witness).

These are independent: the implication in (1) concerns the terms at parameter `0` for `n ≥ 3`, (2) is a minimisation
over a different set, and (3) is a single membership fact at a different parameter. None implies another. Splitting at
the conjunction (not inside the `IsLeast`, which is the already-taken shape) gives three clean obligations; `main`
regroups them.
-/

namespace OMA.R_oeis_a366032_R1

open OMA.S_oeis_a366032

/-- Terms at parameter `0` would refute Gilbreath. -/
def H1 : Prop := ∀ n : ℕ, 3 ≤ n → IsTerm n 0 → ¬ GilbreathConjecture

/-- The least replacement value at depth `3` is `7`. -/
def H2 : Prop := IsLeast (replacements 3) 7

/-- `3` is a term at parameter `2`. -/
def H3 : Prop := IsTerm 3 2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a366032.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a366032_R1
