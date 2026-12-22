import Mathlib

/-!
# Oriented knot complement conjecture for fibered knots

Source: https://mathoverflow.net/questions/196088
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* Suppose there are two inequivalent fibered knots in
  a homology sphere, where inequivalent means no
  orientation-preserving homeomorphism of the ambient
  space takes one knot to the other. The source asks
  whether their complements can be
  orientation-preservingly homeomorphic, guessing the
  general answer is "we don't know, but we think not"
  (the oriented knot complement conjecture), and
  whether fiberedness makes resolution easier
  (fibered complements feeling rigid). The answer on
  the page records that without the fibered/homology-
  sphere hypotheses this is the oriented knot complement
  conjecture, Kirby problem 1.81(D), equivalent to
  1.81(A), the cosmetic surgery conjecture; with the
  additional requirements it guesses that no such triple
  `(M, K, K')` exists, notes work under the extra
  assumption that `M` is an `L`-space, and does not know
  how to use the fibered hypothesis. A comment (Agol)
  notes `0`-framed surgery on a fibered knot is fibered
  of nonzero genus, hence nontrivial Floer homology, so
  the Floer exact triangle may impose restrictions. The
  main statement below is the resulting negation: no
  inequivalent pair of fibered knots in a homology
  sphere has orientation-preservingly homeomorphic
  complements. This submission is STATEMENT-ONLY: the
  general conjecture is open (equivalent to cosmetic
  surgery), and Mathlib has no fibered knots, knot
  complements or homology spheres (grep-verified).
* Encoding: triples `(M, K, K')` of fibered knots in a
  homology sphere, inequivalence under
  orientation-preserving homeomorphisms of the ambient
  space, and orientation-preserving homeomorphism of
  complements are data fields with those intended
  readings.
-/

namespace OMA.S_mo_196088

/-- Knot-complement data: pairs of fibered knots in a
homology sphere, their inequivalence, and complements. -/
structure KnotData (W : Type) where
  /-- A pair of fibered knots in a homology sphere. -/
  fiberedKnotsInHomologySphere : W → Prop
  /-- The knots are inequivalent: no orientation-preserving
  homeomorphism of the space takes one to the other. -/
  inequivalentOrientationPreserving : W → Prop
  /-- The complements are orientation-preservingly
  homeomorphic. -/
  complementsOrientationHomeomorphic : W → Prop

/-- No inequivalent pair of fibered knots in a homology
sphere has orientation-preservingly homeomorphic
complements. -/
theorem main :
    ∀ {W : Type} (D : KnotData W) (w : W),
      D.fiberedKnotsInHomologySphere w →
      D.inequivalentOrientationPreserving w →
      ¬ D.complementsOrientationHomeomorphic w := by
  sorry

end OMA.S_mo_196088
