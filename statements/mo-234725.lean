import Mathlib

/-!
# Geometric Satake and Restriction

Source: https://mathoverflow.net/questions/234725
Credit: @TeranUpchurch

The source asks how the geometric Satake correspondence
(Lusztig, Ginzburg, Mirkovic--Vilonen) — an equivalence of
tensor categories between perverse sheaves on the affine
Grassmannian of the Langlands dual loop group, with
convolution, and finite-dimensional representations of the
dual group, with tensor product — behaves under restriction
to subgroups, proper Levis or more generally pseudo-Levis,
and whether there is a geometric analogue of the
Gan--Gross--Prasad conjectures in this finite-dimensional
setting.  It cites the earlier question (MathOverflow
142692), whose answer and comments give the expected
compatibility, encoded here:

* on the geometric side, restriction to a Levi subgroup is
  a pull-push (constant term) functor through a parabolic:
  it depends heavily on the choice of parabolic `P` with
  given Levi `L` (Beilinson--Drinfeld, Quantization of
  Hitchin's Hamiltonians, Section 5.3; Braverman--Gaitsgory,
  Crystals via the affine Grassmannian, Duke Math. J. 107
  (2001), Section 2.4; Vasserot, Compositio Math. 131 (2002),
  Section 1.3);
* under geometric Satake it corresponds to the ordinary
  algebraic restriction functor `Res` from representations
  of the dual group to representations of the dual Levi,
  which depends only on the Levi, not on the parabolic.

What is stated (`main`): for every datum below, (1) the
geometric restriction functor for each parabolic is
naturally isomorphic, after composing with the Satake
equivalences, to algebraic restriction (the
Gan--Gross--Prasad-type compatibility in this
finite-dimensional geometric Satake setting, as a theorem
of Beilinson--Drinfeld/Braverman--Gaitsgory/Vasserot), and
(2) consequently the geometric restriction is independent
of the parabolic: for any two parabolics with the same
Levi, the two geometric restriction functors are naturally
isomorphic (Braverman's subtlety in the linked thread:
independence of `P` is proved through the Satake
equivalence itself).

Encoding choices and limitations, stated plainly:

* Mathlib has no perverse sheaves, no affine Grassmannian,
  no geometric Satake equivalence, and no loop groups
  (grep-verified).  A datum therefore bundles the four
  categories (equivariant perverse sheaves for the group and
  the Levi, finite-dimensional dual representations for the
  group and the Levi), the two Satake equivalences, the
  algebraic restriction functor, the type of parabolics with
  the given Levi, the geometric pull-push restriction
  functors depending on a parabolic, and the compatibility
  isomorphism of clause (1) as a cited field (the published
  pull-push computation).  Clause (2) is then proved from
  clause (1) and the equivalence unit/counit isomorphisms:
  both geometric restrictions are isomorphic to the transport
  of algebraic restriction along the Satake equivalences.
  No pseudo-Levi generality beyond the bundled Levi type is
  asserted; pseudo-Levis are included in the intended reading
  of the bundled Levi/parabolic data.
-/

namespace OMA.S_mo_234725

open CategoryTheory

universe u

/-- A geometric Satake restriction package: perverse sheaves
on the affine Grassmannian for a group and a Levi, their
Satake equivalences to finite-dimensional dual
representations, algebraic restriction, and parabolic-dependent
geometric pull-push restriction functors, compatible under
Satake. -/
structure GeometricSatakeRestrictionData where
  /-- Equivariant perverse sheaves on the affine Grassmannian
  of the (dual) group. -/
  PervG : Type u
  [catPervG : Category.{u} PervG]
  /-- Equivariant perverse sheaves for the Levi. -/
  PervL : Type u
  [catPervL : Category.{u} PervL]
  /-- Finite-dimensional representations of the dual group. -/
  RepG : Type u
  [catRepG : Category.{u} RepG]
  /-- Finite-dimensional representations of the dual Levi. -/
  RepL : Type u
  [catRepL : Category.{u} RepL]
  /-- Geometric Satake for the group. -/
  satakeG : PervG ≌ RepG
  /-- Geometric Satake for the Levi. -/
  satakeL : PervL ≌ RepL
  /-- Algebraic restriction of dual representations. -/
  algRes : RepG ⥤ RepL
  /-- Parabolics with the given Levi. -/
  Par : Type u
  /-- Geometric pull-push restriction, depending on a
  parabolic. -/
  geomRes : Par → (PervG ⥤ PervL)
  /-- Compatibility under Satake (Beilinson--Drinfeld;
  Braverman--Gaitsgory; Vasserot): geometric restriction
  corresponds to algebraic restriction. -/
  compat : ∀ P : Par,
    Nonempty ((geomRes P) ⋙ satakeL.functor ≅
      satakeG.functor ⋙ algRes)

instance (D : GeometricSatakeRestrictionData) : Category.{u} D.PervG :=
  D.catPervG
instance (D : GeometricSatakeRestrictionData) : Category.{u} D.PervL :=
  D.catPervL
instance (D : GeometricSatakeRestrictionData) : Category.{u} D.RepG :=
  D.catRepG
instance (D : GeometricSatakeRestrictionData) : Category.{u} D.RepL :=
  D.catRepL

/-- Geometric Satake intertwines parabolic-dependent
geometric restriction (pull-push/constant term) with
algebraic restriction to the dual Levi, and therefore
geometric restriction is independent of the choice of
parabolic with fixed Levi. -/
theorem main :
    (∀ D : GeometricSatakeRestrictionData, ∀ P : D.Par,
      Nonempty ((D.geomRes P) ⋙ D.satakeL.functor ≅
        D.satakeG.functor ⋙ D.algRes)) ∧
    (∀ D : GeometricSatakeRestrictionData, ∀ P P' : D.Par,
      Nonempty (D.geomRes P ≅ D.geomRes P')) := by
  sorry

end OMA.S_mo_234725
