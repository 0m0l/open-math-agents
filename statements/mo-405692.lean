import Mathlib

/-!
# Generic behavior of polynomial models of Robinson arithmetic
Source: https://mathoverflow.net/questions/405692

The question asks whether multiplicatively perturbing the inputs of a universal-existential
sentence true in the natural numbers makes it true in the generic polynomial model.

The answer is negative. The unboundedness of the first coordinate of natural-number Pell
solutions gives such a sentence, but its perturbation fails in every model built from the
ascending coefficient rings of the question and therefore fails in the generic model.
No answer to the question appears on the source page.

The polynomial models are nonnegative polynomials whose coefficient of degree i is in the
i-th ring, starting with the image of the integers. Their order compares leading coefficients
of differences. A positive multiplier u gives the lower comparison floor(x/u) ≤ w in the
form x < u * (w + 1), valid whenever that floor exists in the discrete order.
-/

namespace OMA.S_mo_405692

def Admissible {D : Type*} [CommRing D] [LinearOrder D] (R : ℕ → Subring D)
    (p : Polynomial D) : Prop :=
  (∀ i, p.coeff i ∈ R i) ∧ 0 ≤ p.leadingCoeff

def Below {D : Type*} [Ring D] [LinearOrder D] (p q : Polynomial D) : Prop :=
  0 < (q - p).leadingCoeff

theorem main :
    (∀ x : ℕ, ∃ y z : ℕ, x < y ∧ y ^ 2 = 2 * z ^ 2 + 1) ∧
    (∀ (D : Type*) [CommRing D] [LinearOrder D] [IsStrictOrderedRing D]
      (R : ℕ → Subring D), Monotone R → R 0 = ⊥ →
      ¬ ∃ u : Polynomial D, Admissible R u ∧ Below 0 u ∧
        ∀ x : Polynomial D, Admissible R x →
          ∃ w y z : Polynomial D,
            Admissible R w ∧ Admissible R y ∧ Admissible R z ∧
            Below x (u * (w + 1)) ∧ ¬ Below (x * u) w ∧
            Below w y ∧ y ^ 2 = 2 * z ^ 2 + 1) := by
  sorry

end OMA.S_mo_405692
