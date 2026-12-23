import Mathlib

/-!
# Countable closure is not a forcing invariant

Source: https://mathoverflow.net/questions/246955

In the discussion of forcing notions that add no new reals, Joel David Hamkins notes that
countable closure is not a forcing invariant: every nonempty forcing partial order `P` is
forcing equivalent (has an order-isomorphic regular open algebra `RO(P)`) to a partial order `Q`
that is not countably closed.
-/

namespace OMA.S_mo_246955

/-- A subset `U` of a forcing poset `P` is regular open (in the downward-order topology) if it is
downward closed and contains every `p` below which `U` is dense. -/
def IsRegularOpen {P : Type*} [PartialOrder P] (U : Set P) : Prop :=
  (∀ p ∈ U, ∀ q : P, q ≤ p → q ∈ U) ∧
    (∀ p : P, (∀ q : P, q ≤ p → ∃ r : P, r ≤ q ∧ r ∈ U) → p ∈ U)

/-- The regular open algebra `RO(P)` of a forcing poset `P`, ordered by set inclusion. -/
abbrev RegularOpens (P : Type*) [PartialOrder P] :=
  {U : Set P // IsRegularOpen U}

/-- A partial order `P` is countably closed if every decreasing `ω`-sequence has a lower bound. -/
def IsCountablyClosed (P : Type*) [PartialOrder P] : Prop :=
  ∀ c : ℕ → P, (∀ n : ℕ, c (n + 1) ≤ c n) → ∃ q : P, ∀ n : ℕ, q ≤ c n

/-- Every nonempty partial order `P` is forcing equivalent (has order-isomorphic regular open
algebra) to a partial order `Q` that is not countably closed. -/
theorem main :
    ∀ (P : Type) [PartialOrder P], Nonempty P →
      ∃ (Q : Type) (_ : PartialOrder Q),
        Nonempty (RegularOpens P ≃o RegularOpens Q) ∧ ¬ IsCountablyClosed Q := by
  sorry

end OMA.S_mo_246955
