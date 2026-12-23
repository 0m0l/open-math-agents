import Mathlib

/-!
# A class 3 group of order 243

Source: https://mathoverflow.net/questions/211598

The MathOverflow post asks whether a certain group of order `243 = 3^5` already has a name,
and asserts the following existence and uniqueness theorem:

Let `G` be a group of order `243 = 3^5`. Denote by `(G_i)` its lower central series
(`G_1 = G`, `G_2 = [G, G]`, `G_3 = [G_2, G]`, ...), and assume that `G` has nilpotency class `3`,
that `|G : G_2| = |G_3| = 9`, and that the cubing map `g ↦ g ^ 3` factors as a well-defined
bijection `G / G_2 → G_3`. Then such a group `G` exists and is unique up to isomorphism.

Indexing note: Mathlib's `Subgroup.lowerCentralSeries (⊤ : Subgroup G)` is 0-indexed, so
`G_1 = lowerCentralSeries ⊤ 0 = ⊤`, `G_2 = lowerCentralSeries ⊤ 1`, and
`G_3 = lowerCentralSeries ⊤ 2`.
-/

namespace OMA.S_mo_211598

universe u v

/-- A group satisfies the hypotheses of MathOverflow 211598 if it has order 243,
nilpotency class 3, `|G : G_2| = 9`, `|G_3| = 9`, and `g ↦ g ^ 3` factors through
the quotient `G ⧸ G_2` as a bijection `(G ⧸ G_2) → G_3`. -/
def SatisfiesCondition (G : Type*) [Group G] : Prop :=
  Nat.card G = 243 ∧
  Group.nilpotencyClass G = 3 ∧
  (Subgroup.lowerCentralSeries (⊤ : Subgroup G) 1).index = 9 ∧
  Nat.card (Subgroup.lowerCentralSeries (⊤ : Subgroup G) 2) = 9 ∧
  ∃ f : (G ⧸ Subgroup.lowerCentralSeries (⊤ : Subgroup G) 1) →
      Subgroup.lowerCentralSeries (⊤ : Subgroup G) 2,
    Function.Bijective f ∧ ∀ g : G, (f (QuotientGroup.mk g) : G) = g ^ 3

theorem main :
    (∃ (G : Type) (_ : Group G), SatisfiesCondition G) ∧
    (∀ (G₁ : Type u) (G₂ : Type v) [Group G₁] [Group G₂],
      SatisfiesCondition G₁ → SatisfiesCondition G₂ → Nonempty (G₁ ≃* G₂)) := by
  sorry

end OMA.S_mo_211598
