import Mathlib

/-!
Source: https://mathoverflow.net/questions/143455

Van Wesep's claim: under ZF + AD, for each odd (n), the order type of the
boldface `Δ¹ₙ` Wadge hierarchy is strictly less than the projective ordinal
`δ¹ₙ₊₁`. The hierarchy here identifies a degree with its complementary
degree, as is usual when taking the order type of the Wadge hierarchy.

We formalize the argument from the standard inputs used under determinacy.
These are a complete co-projective set with a co-projective norm (first
periodicity at odd levels), boundedness of projection-class subsets in that norm,
and the Wadge game characterization and well-ordering of the Wadge levels.
The game input records the Borel reading of a play against a real-coded
strategy. The continuous-function coding input uses a total Borel evaluation
map, with arbitrary default outputs where evaluation of an invalid code fails.
These inputs avoid assuming full AD in Lean with classical choice.

The bound is on the actual degree order. A code consists of a norm
cut and a continuous preimage code. The order on these codes comes from
the Wadge games between the represented sets.
-/

namespace OMA.S_mo_143455

abbrev Baire := ℕ → ℕ

/-- Boldface projective classes with Borel sets at level zero. -/
def SigmaLevel (n : ℕ) {X : Type} [MeasurableSpace X] (p : X → Prop) : Prop :=
  match n with
  | 0 => MeasurableSet {x | p x}
  | k + 1 => ∃ q : X × Baire → Prop, SigmaLevel k q ∧ ∀ x, p x ↔ ∃ y, ¬ q (x, y)

def PiLevel (n : ℕ) {X : Type} [MeasurableSpace X] (p : X → Prop) : Prop :=
  SigmaLevel n (fun x => ¬ p x)

def DeltaLevel (n : ℕ) {X : Type} [MeasurableSpace X] (p : X → Prop) : Prop :=
  SigmaLevel n p ∧ PiLevel n p

def WadgeLE (A B : Baire → Prop) : Prop :=
  ∃ f : C(Baire, Baire), ∀ x, A x ↔ B (f x)

/-- The projective ordinal is the supremum of lengths of total
projective prewellorders. A surjection to an ordinal segment presents such an order. -/
noncomputable def projectiveOrdinal (n : ℕ) : Ordinal.{0} :=
  sSup {α | ∃ r : Baire → Set.Iio α, Function.Surjective r ∧
    DeltaLevel n (fun p : Baire × Baire => r p.1 ≤ r p.2)}

/-- Continuous completeness, the two norm comparisons, and strict boundedness. -/
structure CompleteNorm (n : ℕ) where
  U : Baire → Prop
  coanalytic : PiLevel n U
  rank : Baire → Ordinal.{0}
  belowPi : Baire × Baire → Prop
  belowSigma : Baire × Baire → Prop
  pi_class : PiLevel n belowPi
  sigma_class : SigmaLevel n belowSigma
  pi_spec : ∀ t, U t → ∀ x, belowPi (x, t) ↔ U x ∧ rank x < rank t
  sigma_spec : ∀ t, U t → ∀ x, belowSigma (x, t) ↔ U x ∧ rank x < rank t
  complete : ∀ A : Baire → Prop, PiLevel n A → WadgeLE A U
  bounded : ∀ A : Baire → Prop, SigmaLevel n A → (∀ x, A x → U x) →
    ∃ t, U t ∧ ∀ x, A x → rank x < rank t

structure ContinuousCodes where
  eval : Baire × Baire → Baire
  measurable_eval : Measurable eval
  codes : ∀ f : C(Baire, Baire), ∃ c, ∀ x, eval (c, x) = f x

/-- A real codes a strategy and a second real lists the opponent's moves.
The Borel maps read the two outputs and whether Player II produces an infinite output. -/
structure Plays where
  left : Baire × Baire → Baire
  right : Baire × Baire → Baire
  legal : Baire × Baire → Prop
  measurable_left : Measurable left
  measurable_right : Measurable right
  measurable_legal : MeasurableSet {p | legal p}

def Plays.win (P : Plays) (A B : Baire → Prop) (p : Baire × Baire) : Prop :=
  P.legal p ∧ (A (P.left p) ↔ B (P.right p))

/-- The Wadge game characterization for both players, using the same payoff rule. -/
structure WadgeGames (n : ℕ) where
  second : Plays
  first : Plays
  second_spec : ∀ A B : Baire → Prop, DeltaLevel n A → DeltaLevel n B →
    (WadgeLE A B ↔ ∃ s : Baire, ∀ m : Baire, second.win A B (s, m))
  first_spec : ∀ A B : Baire → Prop, DeltaLevel n A → DeltaLevel n B →
    (¬ WadgeLE A B ↔ ∃ s : Baire, ∀ m : Baire, ¬ first.win A B (s, m))

/-- The order type of Wadge levels, as a ranking onto an ordinal segment. -/
structure WadgeRanking (n : ℕ) (α : Ordinal.{0}) where
  rank : {A : Baire → Prop // DeltaLevel n A} → Set.Iio α
  onto : Function.Surjective rank
  compare : ∀ A B, rank A ≤ rank B ↔ WadgeLE A.val B.val ∨
    WadgeLE A.val (fun x => ¬ B.val x)

theorem main : ∀ (n : ℕ), Odd n → ∀ (α : Ordinal.{0}),
    CompleteNorm n → ContinuousCodes → WadgeGames n → WadgeRanking n α →
    α < projectiveOrdinal (n + 1) := by sorry

end OMA.S_mo_143455
