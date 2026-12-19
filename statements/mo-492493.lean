import Mathlib

/-!
# The Cartesian square of omega in Zermelo set theory without power set

Source: https://mathoverflow.net/questions/492493
Credit: @futurum-dev

Does Zermelo set theory without Power Set, Collection or Replacement fail to
prove the existence of ω × ω? Yes. The theorem asserts the existence of a
transitive countermodel with the actual von Neumann ω and Kuratowski pairing.
Transitivity gives extensionality and foundation from ambient membership.
The domain contains the empty set and ω, has pairing and union, and admits
separation even for arbitrary external predicates, hence for every formula.
-/

namespace OMA.S_mo_492493

noncomputable abbrev naturalNumbers : ZFSet.{0} := Ordinal.omega0.toZFSet

theorem main :
    ∃ M : Set ZFSet.{0},
      (∀ x ∈ M, ∀ y ∈ x, y ∈ M) ∧
      (∅ : ZFSet) ∈ M ∧ naturalNumbers ∈ M ∧
      (∀ x ∈ M, ∀ y ∈ M, ({x, y} : ZFSet) ∈ M) ∧
      (∀ x ∈ M, ZFSet.sUnion x ∈ M) ∧
      (∀ x ∈ M, ∀ P : ZFSet → Prop, ZFSet.sep P x ∈ M) ∧
      ZFSet.prod naturalNumbers naturalNumbers ∉ M := by
  sorry

end OMA.S_mo_492493
