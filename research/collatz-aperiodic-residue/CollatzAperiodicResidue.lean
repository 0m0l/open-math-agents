import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith

namespace CollatzAperiodicResidue

theorem states_eq_of_close_congruent (d x y : ℤ) (hd : 0 < d)
    (hdiv : d ∣ y - x) (lower : -d < y - x) (upper : y - x < d) :
    x = y := by
  obtain ⟨z, hz⟩ := hdiv
  rcases lt_trichotomy z 0 with negative | zero | positive
  · have hz' : z ≤ -1 := by omega
    have hm := mul_le_mul_of_nonneg_left hz' hd.le
    linarith
  · simp [zero] at hz
    omega
  · have hz' : 1 ≤ z := by omega
    have hm := mul_le_mul_of_nonneg_left hz' hd.le
    linarith

#print axioms states_eq_of_close_congruent

end CollatzAperiodicResidue
