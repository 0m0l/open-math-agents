import Mathlib

/-!
# Connectedness of a p-divisible group

Source: https://mathoverflow.net/questions/439079

Let S be a scheme on which the prime p is locally nilpotent, and let G be
a p-divisible group over S. Is G connected if and only if the structure
map G[p] → S is radicial (universally injective)?

For a relative group over an arbitrary S, we use connectedness of every
geometric fiber of every torsion level. The equivalence below is stated
over any base scheme, so it also answers whether this equivalence
requires local nilpotence.

Tate's condition in Proposition 1 is connectedness of each total torsion
scheme over a complete Noetherian local ring. For example, over ℤₚ the
groups μ_(p^n) have connected special fibers and connected total spaces.
A nontrivial idempotent would split the finite coordinate algebra into
two nonzero finite modules, both nonzero modulo p by Nakayama. But μ_p
has p distinct points in its geometric generic fiber, so it is not
radicial over ℤₚ.
Reference: https://math.bu.edu/people/jsweinst/AWS/Files/TatePDivisibleGroups.pdf

The removal of the base hypothesis from Messing's Proposition II.4.4
has the following mathematical argument. If G[p] is radicial, a fiber
over a field of characteristic different from p is a local Artin
scheme with a rational identity. Its tangent space is zero because the
zero map [p] acts on the tangent space as multiplication by p. Its
maximal ideal is then zero by Nakayama. Thus the fiber has rank one.
On the open locus of positive height, p therefore vanishes in every
residue field and is locally nilpotent. Messing's proposition applies
there. On the complementary open locus of height zero, G is trivial.
Conversely the identity completion has only its identity over any
field, since a field has no nonzero nilpotents. This implies the
radicial condition if G equals its completion. A formal Lie group in
Messing's sense already equals its identity completion. The Lean
theorem below concerns the connectedness and radiciality equivalence.

References:
- https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/messing72.pdf
- https://stacks.math.columbia.edu/tag/0BF5

The levels are indexed by n ≥ 0, with level n representing G[p^n].
In particular level 0 is the trivial group and level 1 is G[p].
We use the torsion-level presentation by finite locally free commutative
group schemes of rank p^(n h) for a locally constant height h. We record
that for n ≤ m the inclusion of level n into level m is the kernel of
multiplication by p^n. This presentation includes disconnected bases and
height zero.
-/

namespace OMA.S_mo_439079

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj

universe u

/-- The identity section viewed as a morphism over S. -/
noncomputable def unitOver {S : Scheme.{u}} (G : CommGrp (Over S)) :
    Over.mk (𝟙 S) ⟶ G.X :=
  1

/-- Multiplication by a natural number m on a commutative group scheme. -/
noncomputable def multiplication {S : Scheme.{u}} (G : CommGrp (Over S)) (m : ℕ) :
    G.X ⟶ G.X :=
  (𝟙 G.X) ^ m

/-- The torsion levels of a p-divisible group. -/
structure PDivisibleGroup (p : ℕ) (S : Scheme.{u}) where
  levels : ℕ ⥤ CommGrp (Over S)
  height : S → ℕ
  locallyConstantHeight : IsLocallyConstant height
  finite : ∀ n, IsFinite (levels.obj n).X.hom
  flat : ∀ n, Flat (levels.obj n).X.hom
  finitePresentation : ∀ n, LocallyOfFinitePresentation (levels.obj n).X.hom
  rank : ∀ n s, (levels.obj n).X.hom.finrank s = p ^ (n * height s)
  killed : ∀ n, multiplication (levels.obj n) (p ^ n) = 1
  kernel : ∀ {n m : ℕ} (h : n ≤ m), IsPullback
    ((CommGrp.forget (Over S)).map (levels.map (homOfLE h))).left
    (levels.obj n).X.hom
    (multiplication (levels.obj m) (p ^ n)).left
    (unitOver (levels.obj m)).left

/-- Every torsion level has connected geometric fibers over S. -/
def PDivisibleGroup.IsConnected {p : ℕ} {S : Scheme.{u}} (G : PDivisibleGroup p S) : Prop :=
  ∀ n, GeometricallyConnected (G.levels.obj n).X.hom

theorem main : ∀ (p : ℕ) (_ : p.Prime) (S : Scheme.{u}) (G : PDivisibleGroup p S),
    G.IsConnected ↔ UniversallyInjective (G.levels.obj 1).X.hom := by
  sorry

end OMA.S_mo_439079
