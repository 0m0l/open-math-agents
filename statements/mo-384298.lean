import Mathlib

/-!
# Two group-theoretic facts behind maximal group-subgroup subfactors

Source: https://mathoverflow.net/questions/384298 (question body). Discussing group-subgroup
subfactors, the asker uses two facts about finite groups:
(1) the intersection of a core-free maximal subgroup with an abelian normal subgroup is trivial;
(2) at prime degree, a transitive permutation group is always primitive.

Conventions: a maximal subgroup is a coatom of the subgroup lattice (`IsCoatom H`), core-free
means its normal core (the largest normal subgroup contained in it) is trivial, and an abelian
normal subgroup is a normal subgroup whose elements commute pairwise. A permutation group of
degree `p` is a group acting on a set `X` with `p` elements; transitive is
`MulAction.IsPretransitive` and primitive is `MulAction.IsPreprimitive` (no nontrivial blocks).

Credit: @yhay81

Not stated: the subfactor question itself (existence of finite-depth irreducible subfactors of
prime index that are not group-subgroup subfactors), and Izumi's characterization.
-/

namespace OMA.S_mo_384298

theorem main :
    (∀ (G : Type) [Group G] [Finite G] (H A : Subgroup G), IsCoatom H → H.normalCore = ⊥ →
      A.Normal → (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) → H ⊓ A = ⊥) ∧
    (∀ (G X : Type) [Group G] [MulAction G X], MulAction.IsPretransitive G X →
      (Nat.card X).Prime → MulAction.IsPreprimitive G X) := by
  sorry

end OMA.S_mo_384298
