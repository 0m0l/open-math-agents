import Mathlib

/-!
# Are isolated knots in tangles the same as ordinary knots?

Source: https://mathoverflow.net/questions/125170
Asked by shestipalov.
Credit: @evnsnclr

Does closing a properly embedded arc with fixed ends in a three-ball
induce a bijection from its relative isotopy classes to ordinary knot
types? In particular, can two distinct relative isotopy classes have the
same ordinary closure?

The sentence about an arc in a ball with ends fixed on the boundary is
modeled in the unit three-ball with two fixed antipodal boundary points.
The rest of the arc lies in the interior, as for the arc of a tangle in
the next sentence. Isotopy in the three-ball fixes its boundary pointwise.
Equivalently, the ambient isotopy in three-space fixes the complement of
the open ball pointwise. The arc has a direction from the first fixed
point to the second even though its parametrization is immaterial.

The sentence about gluing the ends is modeled by adjoining a fixed
unknotted polygonal arc outside the ball that meets the ball exactly at
the two ends. Ordinary knots are unparametrized embedded circles in
three-space, with no chosen orientation. This reads ordinary knot in
light of Budney's comment about losing the orientation from the open ends.
https://mathoverflow.net/questions/125170#comment322873_125170

Polygonal representatives implement the tame knot and tangle convention
used by the comments about Reidemeister moves and smooth embeddings.
https://mathoverflow.net/questions/125170#comment322832_125170
https://mathoverflow.net/questions/125170#comment322878_125170

The bijection is expressed on representatives. The first conjunct says
that closure preserves and reflects equivalence. The second says that
every ordinary knot type is represented.

The loss of orientation gives a nondegenerate test of injectivity. A
half-turn about the axis through (0, 0, 0) and (0, 2, 0) exchanges the ends
and preserves the exterior arc as a set. Applied to an arc whose oriented
closure is the non-invertible knot 8₁₇, it gives a second arc with the same
ordinary closure and the opposite orientation under the fixed-end convention.
Eisermann verifies non-invertibility by a finite colouring count in
Example 2.22 of https://msp.org/pjm/2007/231-2/pjm-v231-n2-p04-p.pdf.

Controls: exact rational coordinate checks for the straight diameter and
the arc bent through (0, 1/2, 0) compared their intersections with the
boundary and with the exterior closing arc. In both cases these were the
two endpoints, and the closed planar polygon had no self-intersections.
-/

namespace OMA.S_mo_125170

open Set

abbrev Space := EuclideanSpace ℝ (Fin 3)

def point (x y z : ℝ) : Space := WithLp.toLp 2 ![x, y, z]

def firstEnd : Space := point (-1) 0 0

def secondEnd : Space := point 1 0 0

def ball : Set Space := Metric.closedBall 0 1

def openBall : Set Space := Metric.ball 0 1

def IsPolygonal (s : Set Space) : Prop :=
  ∃ edges : Finset (Space × Space),
    s = ⋃ e ∈ edges, segment ℝ e.1 e.2

structure ProperArc where
  carrier : Set Space
  polygonal : IsPolygonal carrier
  intervalImage : ∃ f : unitInterval → Space,
    Topology.IsEmbedding f ∧ range f = carrier ∧ f 0 = firstEnd ∧ f 1 = secondEnd
  inBall : carrier ⊆ ball
  boundaryEnds : carrier ∩ openBallᶜ = {firstEnd, secondEnd}

structure OrdinaryKnot where
  carrier : Set Space
  polygonal : IsPolygonal carrier
  circleImage : ∃ f : Circle → Space, Topology.IsEmbedding f ∧ range f = carrier

def closingArc : Set Space :=
  segment ℝ firstEnd (point (-1) 2 0) ∪
  segment ℝ (point (-1) 2 0) (point 1 2 0) ∪
  segment ℝ (point 1 2 0) secondEnd

def closure (a : ProperArc) : Set Space := a.carrier ∪ closingArc

def AmbientIsotopic (fixed s t : Set Space) : Prop :=
  ∃ h : unitInterval → (Space ≃ₜ Space),
    Continuous (fun p : unitInterval × Space => h p.1 p.2) ∧
    Continuous (fun p : unitInterval × Space => (h p.1).symm p.2) ∧
    (∀ x, h 0 x = x) ∧
    (∀ u x, x ∈ fixed → h u x = x) ∧
    h 1 '' s = t

theorem main :
    (∀ a b : ProperArc,
      AmbientIsotopic ∅ (closure a) (closure b) ↔
        AmbientIsotopic openBallᶜ a.carrier b.carrier) ∧
    (∀ k : OrdinaryKnot, ∃ a : ProperArc, AmbientIsotopic ∅ (closure a) k.carrier) := by
  sorry

end OMA.S_mo_125170
