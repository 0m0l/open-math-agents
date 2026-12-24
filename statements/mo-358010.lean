import Mathlib

/-!
Source: https://mathoverflow.net/questions/358010
Credit: @Kay0k1

Finite discrete semantics of the propositional precursor only. Every predicate on a finite family of distinct Boolean valuations is defined by a finite disjunction of conjunctions of literals, with at most one separating literal per rival valuation. Not an infinity-pretopos construction.
-/

namespace OMA.S_mo_358010

theorem main :
  ∀ (M V : Type) [Fintype M] (v : M → V → Bool), Function.Injective v →
    ∀ P : M → Prop, ∃ clauses : Finset (Finset (V × Bool)),
    clauses.card ≤ Fintype.card M ∧
    (∀ c ∈ clauses, c.card ≤ Fintype.card M) ∧
    ∀ x, P x ↔ ∃ c ∈ clauses, ∀ l ∈ c, v x l.1 = l.2 := by
  sorry

end OMA.S_mo_358010
