import OMAStatements.S_mo_311517
import Mathlib

theorem OMA.W244.aux311517 (l p q x : ℤ) (hx : x ^ 2 + l * x + p * q = 0) :
    ((Int.sqrt (l ^ 2 - 4 * p * q) - l) / 2) ^ 2 + l * ((Int.sqrt (l ^ 2 - 4 * p * q) - l) / 2)
      + p * q = 0 := by
  have hd : l ^ 2 - 4 * p * q = (2 * x + l) * (2 * x + l) := by linear_combination -4 * hx
  rw [hd, Int.sqrt_eq]
  rcases Int.natAbs_eq (2 * x + l) with h | h
  · have h2 : (((2 * x + l).natAbs : ℤ) - l) / 2 = x := by
      rw [← h]; omega
    rw [h2]; exact hx
  · have h2 : (((2 * x + l).natAbs : ℤ) - l) / 2 = -x - l := by
      omega
    rw [h2]; linear_combination hx

theorem OMA.solution : type_of% @OMA.S_mo_311517.main := by
  intro a b c d e f g _ _ _ _ _ _ L P Q _ y z
  constructor
  · rintro ⟨x, hx⟩
    exact OMA.W244.aux311517 (L y z) (P y) (Q z) x hx
  · exact fun h => ⟨_, h⟩
