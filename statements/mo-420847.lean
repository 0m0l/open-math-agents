import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Finite.Defs
import Mathlib.Logic.ExistsUnique

/-!
# Anti-flag transitive infinite affine planes

Source: https://mathoverflow.net/questions/420847
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

We state the proposed answer in the comments to the question about infinite
planes. An anti-flag is a point and a line that do not meet. The proposed
Moufang coordinatization uses an alternative division ring, which includes
skew fields and nonsplit octonion algebras.
-/

namespace OMA.S_mo_420847

/-- The incidence axioms for an affine plane. -/
structure AffinePlane (P L : Type) (inc : P → L → Prop) : Prop where
  join (p q : P) : p ≠ q → ∃! l : L, inc p l ∧ inc q l
  parallel (p : P) (l : L) :
    ∃! m : L, inc p m ∧ (m = l ∨ ∀ q : P, ¬ (inc q m ∧ inc q l))
  linePoints (l : L) : ∃ p q : P, p ≠ q ∧ inc p l ∧ inc q l
  triangle : ∃ p q r : P, ∀ l : L, ¬ (inc p l ∧ inc q l ∧ inc r l)

/-- The full collineation group is transitive on nonincident point-line pairs. -/
def AntiflagTransitive (P L : Type) (inc : P → L → Prop) : Prop :=
  ∀ (p q : P) (l m : L), ¬ inc p l → ¬ inc q m →
    ∃ (e : P ≃ P) (f : L ≃ L), e p = q ∧ f l = m ∧
      ∀ (x : P) (a : L), inc x a ↔ inc (e x) (f a)

/-- In an alternative division ring both nonzero translations of multiplication are bijective. -/
def IsAlternativeDivisionRing (D : Type) [NonAssocRing D] : Prop :=
  (∀ a b : D, (a * a) * b = a * (a * b) ∧ (b * a) * a = b * (a * a)) ∧
  ∀ a : D, a ≠ 0 →
    Function.Bijective (fun x : D => a * x) ∧ Function.Bijective (fun x : D => x * a)

/-- Vertical lines are labeled by their x-coordinate. Other lines encode slope and intercept. -/
def coordinateIncidence (D : Type) [NonAssocRing D] (p : D × D) : D ⊕ (D × D) → Prop
  | .inl c => p.1 = c
  | .inr (m, b) => p.2 = p.1 * m + b

/-- An infinite antiflag-transitive affine plane admits a Moufang coordinatization. -/
theorem main :
    ∀ (P L : Type) [Infinite P] (inc : P → L → Prop),
      AffinePlane P L inc → AntiflagTransitive P L inc →
      ∃ (D : Type) (_ : NonAssocRing D) (_ : Nontrivial D),
        IsAlternativeDivisionRing D ∧
        ∃ (e : P ≃ D × D) (f : L ≃ D ⊕ (D × D)),
          ∀ (p : P) (l : L), inc p l ↔ coordinateIncidence D (e p) (f l) := by
  sorry

end OMA.S_mo_420847
