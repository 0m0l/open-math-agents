import Mathlib

/-!
# About Tarski's axioms A and A' (2): transitive sets
Source: https://mathoverflow.net/questions/30021

Both questions have negative answers. The same A-witness for a
transitive parameter can fail to be transitive and have a transitive
closure that fails powerset closure. The companion post
https://mathoverflow.net/questions/30020 supplies A1–A4 with the
non-equipotence correction in its answer. In ZFC a subset of smaller
cardinality is exactly a subset that is not equipotent to the whole set.
The construction uses finite stages of a seeded hierarchy, adapting the
seeded construction discussed at https://mathoverflow.net/a/28406.
-/

namespace OMA.S_mo_30021

def satisfiesA (x y : ZFSet) : Prop :=
  x ∈ y ∧
  (∀ z ∈ y, ∀ t : ZFSet, t ⊆ z → t ∈ y) ∧
  (∀ z ∈ y, z.powerset ∈ y) ∧
  (∀ z : ZFSet, z ⊆ y → z.card < y.card → z ∈ y)

def isTransitiveClosure (y t : ZFSet) : Prop :=
  t.IsTransitive ∧ y ⊆ t ∧ ∀ u : ZFSet, u.IsTransitive → y ⊆ u → t ⊆ u

theorem main : ∃ x y t : ZFSet,
    x.IsTransitive ∧ satisfiesA x y ∧ ¬ y.IsTransitive ∧
    isTransitiveClosure y t ∧ ∃ z ∈ t, z.powerset ∉ t := by
  sorry

end OMA.S_mo_30021
