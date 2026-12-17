import Mathlib
/-! # Is there a reasonable notion of universal cover for schemes over arbitrary fields?
https://mathoverflow.net/questions/345511

In the Galois description at a geometric base point, pointed connected finite étale
covers are pointed transitive finite continuous π₁-sets. Use the regular quotients
by open normal finite-index subgroups as a pro-object. Pointed pro-morphisms to a
finite cover are stage maps modulo agreement after refinement.
-/
namespace OMA.S_mo_345511
structure Stage (G : Type*) [Group G] [TopologicalSpace G] where
  N : Subgroup G
  normal : N.Normal
  opened : IsOpen (N : Set G)
  finite : Finite (G ⧸ N)

def StageMap {G X : Type*} [Group G] [TopologicalSpace G] [MulAction G X]
    (S : Stage G) (x : X) := {f : G ⧸ S.N → X // f (QuotientGroup.mk 1) = x ∧
      ∀ g a : G, f (QuotientGroup.mk (g*a)) = g • f (QuotientGroup.mk a)}

theorem main : ∀ (G X : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Finite X] [MulAction G X] [TopologicalSpace X] [DiscreteTopology X]
    [ContinuousSMul G X] [MulAction.IsPretransitive G X] (x : X),
    (∃ S : Stage G, Nonempty (StageMap S x)) ∧
    ∀ (S T : Stage G) (f : StageMap S x) (h : StageMap T x),
      ∃ R : Stage G, R.N ≤ S.N ∧ R.N ≤ T.N ∧ ∀ a : G,
        f.val (QuotientGroup.mk a) = h.val (QuotientGroup.mk a) := by sorry
end OMA.S_mo_345511
