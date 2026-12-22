import Mathlib

/-!
# Relation between ULA complexes and universally locally acyclic morphisms

Source: https://mathoverflow.net/questions/392872

The concrete question is whether every sheaf on the source of a universally locally
acyclic morphism of schemes is universally locally acyclic relative to that morphism.
The comment points to the Deligne definition in Stacks Project, Tag 0GJP.
We formalize the implication on identity morphisms, where a counterexample suffices
to disprove the general implication. We test its conclusion on étale sheaves of
Z/2Z-modules in degree zero and on the identity base change.

For an identity morphism the vanishing cycles fiber at a geometric point of the strict
localization is that geometric point itself. Its étale cohomology is concentrated in
degree zero. Thus the local acyclicity comparison for a sheaf in degree zero is the
stalk comparison from the closed geometric point to the geometric point of the strict
localization. A point of the strict localization over t is a compatible family of lifts
of t to the pointed étale neighborhoods of x. This family is a natural transformation
of geometric lift functors, written in Mathlib as a site point morphism from t to x.

Every base change of an identity is an identity. The premise therefore tests the
same stalk comparison for each constant cyclic coefficient sheaf at points where
its order is invertible, on every scheme mapping to the target. The conclusion
tests an arbitrary sheaf of Z/2Z-modules on a scheme where 2 is invertible.
-/

namespace OMA.S_mo_392872

open AlgebraicGeometry CategoryTheory

/-- Local acyclicity at a geometric point for a sheaf in degree zero over the identity. -/
def AtPoint {X : Scheme} {A : Type} [Ring A]
    (F : Sheaf X.smallEtaleTopology (ModuleCat A)) {K : Type} [Field K] [IsSepClosed K]
    (x : Spec (CommRingCat.of K) ⟶ X) : Prop :=
  ∀ (L : Type) [Field L] [IsSepClosed L] (t : Spec (CommRingCat.of L) ⟶ X)
    (s : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale x),
    IsIso (s.sheafFiber.app F)

/-- Universal local acyclicity of the identity as a morphism, using constant coefficients. -/
def IdentityULA (X : Scheme) : Prop :=
  ∀ (Y : Scheme) (_ : Y ⟶ X) (K : Type) [Field K] [IsSepClosed K]
    (x : Spec (CommRingCat.of K) ⟶ Y) (n : ℕ), 0 < n → IsUnit (n : K) →
    AtPoint ((constantSheaf Y.smallEtaleTopology (ModuleCat (ZMod n))).obj
      (ModuleCat.of (ZMod n) (ZMod n))) x

theorem main :
    ∀ (X : Scheme), IdentityULA X → (∀ p : X, IsUnit (2 : X.residueField p)) →
      ∀ (F : Sheaf X.smallEtaleTopology (ModuleCat (ZMod 2)))
        (K : Type) [Field K] [IsSepClosed K] (x : Spec (CommRingCat.of K) ⟶ X),
        AtPoint F x := by
  sorry

end OMA.S_mo_392872
