import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Subgroup.Simple

namespace OMA.S_mo_482882

/-- The center `Z(G₀)` of a subgroup `G₀ ≤ G`, viewed as a subgroup of `G`. -/
def centerSubgroup {G : Type} [Group G] (G₀ : Subgroup G) : Subgroup G :=
  (Subgroup.center G₀).map G₀.subtype

/-- Quasisimple (connected almost simple in the algebraic-group sense of Griess's
Proposition 2.18): `G` is perfect (`[G, G] = G`) and `G / Z(G)` is simple. -/
def IsQuasisimple (G : Type) [Group G] : Prop :=
  commutator G = ⊤ ∧ IsSimpleGroup (G ⧸ Subgroup.center G)

/-- Griess's definition of a nearly simple group with identity component `G₀ ◁ G`:
`G₀` is perfect, `C_G(G₀) = Z(G₀)`, and `G₀ / Z(G₀)` is simple. -/
def IsNearlySimple {G : Type} [Group G] (G₀ : Subgroup G) : Prop :=
  G₀.Normal ∧
  commutator G₀ = ⊤ ∧
  Subgroup.centralizer (G₀ : Set G) = centerSubgroup G₀ ∧
  IsSimpleGroup (G₀ ⧸ Subgroup.center G₀)

/-- Standard group-theoretic almost simple group: `G` contains a non-abelian simple
normal subgroup `S ◁ G` with trivial centralizer `C_G(S) = 1` (so `S ≤ G ≤ Aut(S)`). -/
def IsAlmostSimpleGroup (G : Type) [Group G] : Prop :=
  ∃ S : Subgroup G,
    S.Normal ∧
    IsSimpleGroup S ∧
    commutator S = ⊤ ∧
    Subgroup.centralizer (S : Set G) = ⊥

/-- Exact relationship between Griess's "nearly simple" groups, algebraic-group
connected "almost simple" (quasisimple) groups, and group-theoretic "almost simple"
groups:
1. When connected (`G₀ = ⊤`), Griess's `IsNearlySimple ⊤` is equivalent to
   `IsQuasisimple G` (`G` perfect and `G / Z(G)` simple).
2. When `G₀` is centerless (`Z(G₀) = ⊥`), `IsNearlySimple G₀` is equivalent to `G₀`
   being a non-abelian simple normal subgroup with `C_G(G₀) = ⊥` (making `G`
   group-theoretically almost simple with socle `G₀`).
3. For any Griess nearly simple pair `(G, G₀)`, `Z(G₀)` is normal in `G`,
   `Z(G) ≤ Z(G₀)`, and the quotient `G / Z(G₀)` is group-theoretically almost simple
   (via the commutator homomorphism `G₀ → Z(G₀)` killing `C_{G/Z(G₀)}(G₀/Z(G₀))`).
4. Every quasisimple group `G` is non-abelian and its central quotient `G / Z(G)` is
   group-theoretically almost simple. -/
theorem main :
    (∀ (G : Type) [Group G],
      IsNearlySimple (⊤ : Subgroup G) ↔ IsQuasisimple G) ∧
    (∀ (G : Type) [Group G] (G₀ : Subgroup G),
      Subgroup.center G₀ = ⊥ →
        (IsNearlySimple G₀ ↔
          G₀.Normal ∧ IsSimpleGroup G₀ ∧ commutator G₀ = ⊤ ∧
          Subgroup.centralizer (G₀ : Set G) = ⊥)) ∧
    (∀ (G : Type) [Group G] (G₀ : Subgroup G),
      IsNearlySimple G₀ →
        (centerSubgroup G₀).Normal ∧
        Subgroup.center G ≤ centerSubgroup G₀ ∧
        ∀ [hN : (centerSubgroup G₀).Normal],
          IsAlmostSimpleGroup (G ⧸ centerSubgroup G₀)) ∧
    (∀ (G : Type) [Group G],
      IsQuasisimple G →
        ¬ (∀ x y : G, x * y = y * x) ∧
        IsAlmostSimpleGroup (G ⧸ Subgroup.center G)) := by
  sorry

end OMA.S_mo_482882
