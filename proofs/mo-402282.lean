import OMAStatements.S_mo_402282
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402282.main := by
  rintro n hn ⟨k, rfl⟩ x y
  have hk : k ≠ 0 := by omega
  have hev : Even (4 * k) := ⟨2 * k, by ring⟩
  constructor
  · intro h
    have flt := (fermatLastTheoremFor_iff_rat.mp fermatLastTheoremFour)
    have key : x ^ k = 0 ∨ y ^ k = 0 := by
      by_contra hc
      rw [not_or] at hc
      apply flt (x ^ k) (y ^ k) 1 hc.1 hc.2 one_ne_zero
      rw [← pow_mul, ← pow_mul, mul_comm k, one_pow]
      exact h
    rcases key with hx | hy
    · have hx0 : x = 0 := (pow_eq_zero_iff hk).mp hx
      subst hx0
      rw [zero_pow (by omega), zero_add] at h
      left
      refine ⟨rfl, ?_⟩
      rcases (pow_eq_one_iff_of_ne_zero (by omega)).mp h with h' | h'
      · left; exact h'
      · right; exact h'.1
    · have hy0 : y = 0 := (pow_eq_zero_iff hk).mp hy
      subst hy0
      rw [zero_pow (by omega), add_zero] at h
      right
      refine ⟨rfl, ?_⟩
      rcases (pow_eq_one_iff_of_ne_zero (by omega)).mp h with h' | h'
      · left; exact h'
      · right; exact h'.1
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩) <;>
      simp [hev.neg_one_pow, zero_pow (show 4 * k ≠ 0 by omega)]
