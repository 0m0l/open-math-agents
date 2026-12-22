import FormalConjectures.Paper.WeaklyFirstCountable

-- Reduction WeaklyFirstCountable.existsWeaklyFirstCountableCompactNotFirstCountable.R1 of A weakly first countable compactum that is not first countable
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# A weakly first countable compactum that is not first countable: known under CH

* `H1` is Yakovlev's theorem (1976): under CH there is a compact Hausdorff space that is weakly
  first countable but not first countable. It is the sibling row
  `WeaklyFirstCountable.CH.existsWeaklyFirstCountableCompactNotFirstCountable` (with its `Fact`
  instance as a plain hypothesis) and has a merged proof
  (`proofs/WeaklyFirstCountable.CH.existsWeaklyFirstCountableCompactNotFirstCountable.lean`,
  PR 4322 by @minimumnz).
* `H2` is the existence when CH fails. This is Arhangel'skii's open problem: is there such a
  space in ZFC?
-/

namespace OMA.R_WeaklyFirstCountable_existsWeaklyFirstCountableCompactNotFirstCountable_R1

open Cardinal Ordinal

/-- Yakovlev's space under CH. -/
def H1 : Prop :=
  Cardinal.aleph.{0} 1 = Cardinal.continuum.{0} →
    ∃ (X : Type) (_ : TopologicalSpace X),
      WeaklyFirstCountable.WeaklyFirstCountableTopology X ∧ CompactSpace X ∧ T2Space X ∧
        ¬ FirstCountableTopology X

/-- The open part: such a space when CH fails. -/
def H2 : Prop :=
  Cardinal.aleph.{0} 1 ≠ Cardinal.continuum.{0} →
    ∃ (X : Type) (_ : TopologicalSpace X),
      WeaklyFirstCountable.WeaklyFirstCountableTopology X ∧ CompactSpace X ∧ T2Space X ∧
        ¬ FirstCountableTopology X

theorem main : H1 → H2 → type_of% @WeaklyFirstCountable.existsWeaklyFirstCountableCompactNotFirstCountable := by
  intro h1 h2
  by_cases h : Cardinal.aleph.{0} 1 = Cardinal.continuum.{0}
  · exact h1 h
  · exact h2 h

end OMA.R_WeaklyFirstCountable_existsWeaklyFirstCountableCompactNotFirstCountable_R1
