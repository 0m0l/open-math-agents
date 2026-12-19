import Mathlib.Logic.Basic

/-!
# Segment-circle and circle-circle axioms for Tarski planes

MathOverflow question by Taras Banakh. <https://mathoverflow.net/questions/432963>

A plane has the usual nine absolute-geometry axioms for Tarski's nonstrict betweenness
relation and segment congruence expressed in four endpoints. These are the three congruence axioms,
segment construction, five segments, betweenness identity, inner Pasch, and the lower and
upper dimension axioms. The dimension axioms fix dimension two. The Euclid and continuity
axioms are omitted, so the hypotheses cover the non-Euclidean case of interest as well.

The two circle axioms have the source's inclusive inside and outside conditions using
betweenness and segment congruence. Their variables range over all points, including the
endpoint coincidences permitted by the stated formulas.
-/

namespace OMA.S_mo_432963

structure IsTarskiPlane {P : Type*} (B : P → P → P → Prop) (C : P → P → P → P → Prop) : Prop where
  congruenceReversal : ∀ a b, C a b b a
  congruenceTransitivity : ∀ a b p q r s, C a b p q → C a b r s → C p q r s
  congruenceIdentity : ∀ a b c, C a b c c → a = b
  segmentConstruction : ∀ a b c q, ∃ x, B q a x ∧ C a x b c
  fiveSegments : ∀ a b c d a' b' c' d',
    a ≠ b → B a b c → B a' b' c' → C a b a' b' → C b c b' c' →
    C a d a' d' → C b d b' d' → C c d c' d'
  betweennessIdentity : ∀ a b, B a b a → a = b
  innerPasch : ∀ a b c p q, B a p c → B b q c → ∃ x, B p x b ∧ B q x a
  lowerDimension : ∃ a b c, ¬ B a b c ∧ ¬ B b c a ∧ ¬ B c a b
  upperDimension : ∀ a b c p q, p ≠ q → C a p a q → C b p b q → C c p c q →
    B a b c ∨ B b c a ∨ B c a b

def SegmentCircle {P : Type*} (B : P → P → P → Prop) (C : P → P → P → P → Prop) : Prop :=
  ∀ c r x y p q, B c x r → B c r y → C c p c x → C c q c y →
    ∃ z, B p z q ∧ C c z c r

def CircleCircle {P : Type*} (B : P → P → P → Prop) (C : P → P → P → P → Prop) : Prop :=
  ∀ a c r x y p q, B c x r → B c r y → C c p c x → C c q c y → C a p a q →
    ∃ z, C a z a p ∧ C c z c r

theorem main :
    ∀ (P : Type*) (B : P → P → P → Prop) (C : P → P → P → P → Prop),
      IsTarskiPlane B C → SegmentCircle B C → CircleCircle B C := by
  sorry

end OMA.S_mo_432963
