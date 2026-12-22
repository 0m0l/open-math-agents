import Mathlib

/-!
# The downward Löwenheim-Skolem theorem

The question asks, on natural examples, how much stronger a property of logics is than the downward
Löwenheim-Skolem property, which the usual proof for first-order logic establishes via Skolemization.
Formalized here: the downward Löwenheim-Skolem theorem for first-order logic: if `s` is a set in an
`L`-structure `M` and `κ` is an infinite cardinal with `|s| ≤ κ`, `|L| ≤ κ` and `κ ≤ |M|`, then `M` has
an elementary substructure containing `s` of cardinality `κ`.

Source: https://mathoverflow.net/questions/452562
-/

namespace OMA.S_mo_452562

theorem main : ∀ (L : FirstOrder.Language.{0, 0}) (M : Type) [L.Structure M] (s : Set M) (κ : Cardinal.{0}),
    Cardinal.aleph0 ≤ κ → Cardinal.mk s ≤ κ → L.card ≤ κ → κ ≤ Cardinal.mk M →
    ∃ S : L.ElementarySubstructure M, s ⊆ (S : Set M) ∧ Cardinal.mk S = κ := by
  sorry

end OMA.S_mo_452562
