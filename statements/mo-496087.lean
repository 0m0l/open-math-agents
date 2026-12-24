import Mathlib

/-!
Source: https://mathoverflow.net/questions/496087
Credit: @Kay0k1

Periodic de Rham model for the K-theory part: a three-term complex folded modulo two has even cohomology H0 plus H2, expressed by explicit cycle representatives and a complete boundary criterion in a split model. No elliptic comparison.
-/

namespace OMA.S_mo_496087

theorem main :
  ∀ (A B C D E : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup D] [AddCommGroup E],
    let de := fun x : (A × B) × (D × E) => (x.1.2, (0 : C), (0 : D))
    let do₁ := fun y : B × C × D => (((0 : A), (0 : B)), (y.2.2, (0 : E)))
    ∀ x, de x = 0 → ∃! p : A × E, ∃ y, x = ((p.1, 0), (0, p.2)) + do₁ y := by
  sorry

end OMA.S_mo_496087
