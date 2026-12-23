import Mathlib

/-!
# A jump operator for Borel equivalence relations

Source: https://mathoverflow.net/questions/198692
Credit: @bufoproover

For a Borel equivalence relation `E` on a standard Borel space `X`, its
Louveau jump `J E` relates two sequences in `X^ω` when their coordinates
are `E`-equivalent for all but finitely many indices. Here `ω` is the set
of natural numbers starting at zero, and sequence spaces and products
carry their product Borel structures. Cantor space `2^ω` is modeled by
Boolean sequences with discrete coordinates. The relation `E₀` on
Cantor space is eventual equality of bits, and `E₁` on sequences of
Cantor-space points is eventual equality of whole points.

A Borel reduction is a Borel measurable map that preserves and reflects
the relation on every pair of inputs. Strict reducibility means there is
a reduction in the stated direction and none in the reverse direction.
An immediate successor is strictly above the preceding relation with no
Borel equivalence relation strictly between them. An intermediate relation
may be on any standard Borel space and must be Borel as a subset of its
domain squared.

Is there a Borel equivalence relation strictly between `E₁` and `J E₀`?
More generally, does interleaving the two sequences of iterated jumps,
starting with equality on `ω` and equality on `2^ω` in that order, give
immediate successors at every step? The first jumps of these two
equalities are Borel bireducible with `E₀` and `E₁`, respectively.
The statement asserts that an intermediate relation exists and that
the immediate-successor pattern therefore fails.
-/

namespace OMA.S_mo_198692

abbrev CantorSpace := ℕ → Bool

def louveauJump {X : Type*} (E : X → X → Prop) (x y : ℕ → X) : Prop :=
  {n : ℕ | E (x n) (y n)} ∈ Filter.cofinite

def E0 : CantorSpace → CantorSpace → Prop :=
  louveauJump Eq

def E1 : (ℕ → CantorSpace) → (ℕ → CantorSpace) → Prop :=
  louveauJump Eq

def BorelReducible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  ∃ f : X → Y, Measurable f ∧ ∀ x y : X, E x y ↔ F (f x) (f y)

def StrictlyBorelReducible {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  BorelReducible E F ∧ ¬ BorelReducible F E

def HasIntermediate {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  ∃ (Z : Type) (mZ : MeasurableSpace Z),
    letI : MeasurableSpace Z := mZ
    StandardBorelSpace Z ∧
      ∃ R : Z → Z → Prop,
        Equivalence R ∧ MeasurableSet {p : Z × Z | R p.1 p.2} ∧
          StrictlyBorelReducible E R ∧ StrictlyBorelReducible R F

def IsImmediateSuccessor {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (E : X → X → Prop) (F : Y → Y → Prop) : Prop :=
  StrictlyBorelReducible E F ∧ ¬ HasIntermediate E F

def jumpCoversAt : ℕ → (X Y : Type) → MeasurableSpace X → MeasurableSpace Y →
    (X → X → Prop) → (Y → Y → Prop) → Prop
  | 0, X, Y, mX, mY, E, F =>
    letI : MeasurableSpace X := mX
    letI : MeasurableSpace Y := mY
    IsImmediateSuccessor E F ∧ IsImmediateSuccessor F (louveauJump E)
  | n + 1, X, Y, mX, mY, E, F =>
    letI : MeasurableSpace X := mX
    letI : MeasurableSpace Y := mY
    jumpCoversAt n (ℕ → X) (ℕ → Y) inferInstance inferInstance
      (louveauJump E) (louveauJump F)

theorem main :
    HasIntermediate E1 (louveauJump E0) ∧
      ¬ (∀ n : ℕ, jumpCoversAt n ℕ CantorSpace inferInstance inferInstance Eq Eq) := by
  sorry

end OMA.S_mo_198692
