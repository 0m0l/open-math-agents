import Mathlib.Init

/-!
# Associativity of the hypotenuse operation in Tarski planes

Represent a distance by the endpoints of a segment. The hypotenuse relation
says that a right triangle realizes two leg lengths and a hypotenuse length.
Associativity says that the final segments from the two parenthesizations
are congruent.

Source: https://mathoverflow.net/questions/438613
Axioms: https://geocoq.github.io/GeoCoq/html/GeoCoq.Axioms.tarski_axioms.html
Petrunin's answer (https://mathoverflow.net/a/516957) points to Hjelmslev's
Beiträge zur nicht-Eudoxischen Geometrie I–II (1944), §3(2°), p. 5.
Hjelmslev states associativity and sketches a spatial argument.
https://gymarkiv.sdu.dk/MFM/kdvs/mfm%2020-29/mfm-21-5.pdf#page=5
Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_438613

universe u

/-- Tarski's seven neutral axioms with the lower and upper plane-dimension axioms. -/
structure TarskiPlane (Point : Type u) where
  bet : Point → Point → Point → Prop
  congruent : Point → Point → Point → Point → Prop
  congruenceReversal : ∀ a b, congruent a b b a
  congruenceTransitivity : ∀ a b c d e f,
    congruent a b c d → congruent a b e f → congruent c d e f
  congruenceIdentity : ∀ a b c, congruent a b c c → a = b
  segmentConstruction : ∀ a b c d,
    ∃ e, bet a b e ∧ congruent b e c d
  fiveSegments : ∀ a a' b b' c c' d d',
    congruent a b a' b' → congruent b c b' c' →
    congruent a d a' d' → congruent b d b' d' →
    bet a b c → bet a' b' c' → a ≠ b → congruent c d c' d'
  betweennessIdentity : ∀ a b, bet a b a → a = b
  innerPasch : ∀ a b c p q,
    bet a p c → bet b q c → ∃ x, bet p x b ∧ bet q x a
  lowerDimension : ∃ a b c, ¬ (bet a b c ∨ bet b c a ∨ bet c a b)
  upperDimension : ∀ a b c p q,
    p ≠ q → congruent a p a q → congruent b p b q → congruent c p c q →
    bet a b c ∨ bet b c a ∨ bet c a b

abbrev Segment (Point : Type u) := Point × Point

def CongruentSegments {Point : Type u} (plane : TarskiPlane Point)
    (s t : Segment Point) : Prop :=
  plane.congruent s.1 s.2 t.1 t.2

/-- Reflect the third point through the vertex. The first point is
equidistant from the third point and its reflection. -/
def RightAngle {Point : Type u} (plane : TarskiPlane Point)
    (a vertex c : Point) : Prop :=
  ∃ reflected : Point,
    plane.bet c vertex reflected ∧
    plane.congruent c vertex vertex reflected ∧
    plane.congruent a c a reflected

/-- The graph of the hypotenuse operation, expressed with segment representatives. -/
def Hypotenuse {Point : Type u} (plane : TarskiPlane Point)
    (leg1 leg2 diagonal : Segment Point) : Prop :=
  ∃ a vertex c : Point,
    RightAngle plane a vertex c ∧
    CongruentSegments plane leg1 (a, vertex) ∧
    CongruentSegments plane leg2 (vertex, c) ∧
    CongruentSegments plane diagonal (a, c)

theorem main :
    ∀ (Point : Type u) (plane : TarskiPlane Point) (a b c ab bc left right : Segment Point),
      Hypotenuse plane a b ab →
      Hypotenuse plane ab c left →
      Hypotenuse plane b c bc →
      Hypotenuse plane a bc right →
      CongruentSegments plane left right := by
  sorry

end OMA.S_mo_438613
