import Mathlib

/-!
# Strange formula in arithmetic dynamic

Source: https://mathoverflow.net/questions/266783
Credit: @marcusbuffett
-/

namespace OMA.S_mo_266783

open scoped BigOperators

open MvPolynomial

/-- In characteristic two a square root is unique when it exists. This
relation specifies the transformed polynomial by the square of its
difference from the original polynomial, using coordinatewise division. -/
def transforms {K : Type*} [Field K] (p : Fin 2 → K)
    (f g : MvPolynomial (Fin 2) K) : Prop :=
  ∀ z : Fin 2 → K, (eval z g - eval z f) ^ 2 =
    eval (fun i => z i ^ 2 / p i) f * eval p f

/-- Alternately applying the two transformations can give a genuine
two-cycle. Neither polynomial in this cycle vanishes at both points. -/
theorem main :
    ∀ {K : Type*} [Field K] [CharP K 2] [IsAlgClosed K],
    ∃ (p q : Fin 2 → K) (f g : MvPolynomial (Fin 2) K),
      (∀ i, p i ≠ 0 ∧ q i ≠ 0) ∧ p ≠ q ∧ f ≠ g ∧
      transforms p f g ∧ transforms q g f ∧
      eval q f = 0 ∧ eval p g = 0 ∧ eval p f ≠ 0 ∧ eval q g ≠ 0 := by sorry

end OMA.S_mo_266783
