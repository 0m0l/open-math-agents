import Mathlib

/-!
# Relative compactification of a Zariski locally trivial punctured-line bundle

Source: https://mathoverflow.net/questions/254248

For a regular map of smooth irreducible complex varieties which is a Zariski locally
trivial bundle with fiber the punctured affine line, does its total space identify
over the base with the complement of two sections in the projectivization of a
rank-two vector bundle? We assert that it does, without assuming a fiberwise action.

We use affine descent presentations. Over each nonempty affine base chart the total
space is the spectrum of the Laurent polynomial ring in one coordinate. The algebra
isomorphisms of the Laurent rings on overlaps are the pullbacks of the changes of
fiber coordinate. We record their restrictions, so the cocycle can be stated on any
open in a triple overlap. An affine trivializing cover exists by refinement of the
given Zariski cover. The base is separated, so intersections of affine charts are
affine. The input presents a smooth irreducible total space, since the charts are
products of nonempty opens of the smooth irreducible base with the punctured line
and their overlaps are nonempty.

The output presents the rank-two vector bundle as the direct sum of a line bundle
and a trivial line. The coordinate lines give the two disjoint sections of its
projectivization. On the complement the ratio of homogeneous coordinates has
transition given by the line bundle multiplier. An isomorphism of the punctured
bundles is given by compatible chart isomorphisms, here identity or inversion in
each chart. The compatibility is stated on the Laurent generator, which, together
with the base ring, determines the entire ring isomorphism.
-/

open AlgebraicGeometry CategoryTheory Opposite LaurentPolynomial

namespace OMA.S_mo_254248

noncomputable section

abbrev sections {Y : Scheme.{0}} (U : Y.Opens) := Γ(Y, U)

def restrict {Y : Scheme.{0}} {V U : Y.Opens} (h : V ≤ U) :
    sections U →+* sections V :=
  (Y.presheaf.map (homOfLE h).op).hom

def restrictLaurent {Y : Scheme.{0}} {V U : Y.Opens} (h : V ≤ U) :
    LaurentPolynomial (sections U) →+* LaurentPolynomial (sections V) :=
  AddMonoidAlgebra.mapRingHom ℤ (restrict h)

/-- A nonempty affine trivializing cover of the base. -/
structure AffineCharts (Y : Scheme.{0}) (I : Type) where
  U : I → Y.Opens
  affine : ∀ i, IsAffineOpen (U i)
  nonempty : ∀ i, Nonempty (U i)
  cover : ⨆ i, U i = ⊤

/-- Zariski descent data for the total space over the given affine charts.
The map indexed by i, j pulls coordinates from chart j back to chart i. -/
structure LaurentAtlas {Y : Scheme.{0}} {I : Type} (A : AffineCharts Y I) where
  transition (i j : I) (W : Y.Opens) (hi : W ≤ A.U i) (hj : W ≤ A.U j) :
    LaurentPolynomial (sections W) ≃ₐ[sections W] LaurentPolynomial (sections W)
  cocycle (i j k : I) (W : Y.Opens) (hi : W ≤ A.U i) (hj : W ≤ A.U j)
      (hk : W ≤ A.U k) (p : LaurentPolynomial (sections W)) :
    transition i j W hi hj (transition j k W hj hk p) = transition i k W hi hk p
  natural (i j : I) {V W : Y.Opens} (h : V ≤ W) (hi : W ≤ A.U i)
      (hj : W ≤ A.U j) (p : LaurentPolynomial (sections W)) :
    restrictLaurent h (transition i j W hi hj p) =
      transition i j V (h.trans hi) (h.trans hj) (restrictLaurent h p)

/-- Rank-two vector bundle descent data with transition matrices
diag(multiplier, 1). The first and second coordinate lines descend to sections
of the projectivization. -/
structure SplitRankTwo {Y : Scheme.{0}} {I : Type} (A : AffineCharts Y I) where
  multiplier (i j : I) (W : Y.Opens) (hi : W ≤ A.U i) (hj : W ≤ A.U j)
      (hW : Nonempty W) : (sections W)ˣ
  cocycle (i j k : I) (W : Y.Opens) (hi : W ≤ A.U i) (hj : W ≤ A.U j)
      (hk : W ≤ A.U k) (hW : Nonempty W) :
    multiplier i j W hi hj hW * multiplier j k W hj hk hW = multiplier i k W hi hk hW
  natural (i j : I) {V W : Y.Opens} (h : V ≤ W) (hi : W ≤ A.U i)
      (hj : W ≤ A.U j) (hV : Nonempty V) (hW : Nonempty W) :
    Units.map (restrict h).toMonoidHom (multiplier i j W hi hj hW) =
      multiplier i j V (h.trans hi) (h.trans hj) hV

/-- An isomorphism over the base to the complement of the two sections.
The Laurent generator of the projectivized chart pulls back to the old
coordinate or its inverse according to the sign at that chart. -/
def IsPuncturedProjectivization {Y : Scheme.{0}} {I : Type} {A : AffineCharts Y I}
    (X : LaurentAtlas A) (E : SplitRankTwo A) : Prop :=
  ∃ s : I → ℤ, (∀ i, s i = 1 ∨ s i = -1) ∧
    ∀ (i j : I) (W : Y.Opens) (hi : W ≤ A.U i) (hj : W ≤ A.U j) (hW : Nonempty W),
      X.transition i j W hi hj (T (s j)) =
        C (E.multiplier i j W hi hj hW : sections W) * T (s i)

theorem main : ∀ (Y : Scheme.{0}) [IsIntegral Y] [Y.IsSeparated] [CompactSpace Y]
    (y : Y ⟶ Spec (CommRingCat.of ℂ)) [Smooth y]
    (I : Type) (A : AffineCharts Y I) (X : LaurentAtlas A),
    ∃ E : SplitRankTwo A, IsPuncturedProjectivization X E := by
  sorry

end

end OMA.S_mo_254248
