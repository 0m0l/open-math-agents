import Mathlib

/-!
# Does a group law on the amalgam bound the lower near Frattini subgroup?

Source: https://arxiv.org/html/1401.0300v51#p1014.1.1
Credit: @SkylerIreland

Let `G = A *_H B` be a residually finite free product amalgamated over a subgroup `H` proper in
both factors, and suppose `H` satisfies a nontrivial law (some nonidentity word of a finitely
generated free group evaluates to `1` on every tuple of elements of `H`). Must `λ(G) ⊆ H`? Here the
lower near Frattini subgroup `λ(G)` is the set of `g ∈ G` such that for every subgroup `K` of
infinite index in `G`, `⟨K, g⟩` also has infinite index.

The factors are `A 0` and `A 1`, with `H` embedded in both by injective maps that are not onto;
`G` is the pushout `Monoid.PushoutI`, and `H` is its image there. Infinite index is index `0`.
-/

namespace OMA.S_kourovka_19_6b_lower_near_frattini

/-- `H` satisfies a nontrivial law. -/
def HasLaw (H : Type) [Group H] : Prop :=
  ∃ k : ℕ, ∃ w : FreeGroup (Fin k), w ≠ 1 ∧ ∀ f : Fin k → H, FreeGroup.lift f w = 1

/-- The lower near Frattini subgroup `λ(G)`. -/
def lowerNearFrattini (G : Type) [Group G] : Set G :=
  {g | ∀ K : Subgroup G, K.index = 0 → (K ⊔ Subgroup.zpowers g).index = 0}

theorem main : ∀ (A : Fin 2 → Type) [∀ i, Group (A i)] (H : Type) [Group H]
    (φ : ∀ i, H →* A i), (∀ i, Function.Injective (φ i)) → (∀ i, ¬ Function.Surjective (φ i)) →
      Group.ResiduallyFinite (Monoid.PushoutI φ) → HasLaw H →
        lowerNearFrattini (Monoid.PushoutI φ) ⊆ Set.range (Monoid.PushoutI.base φ) := by
  sorry

end OMA.S_kourovka_19_6b_lower_near_frattini
