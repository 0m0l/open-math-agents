import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H1_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R10.H2.R3.H1.R1.H1: a prime divisor p of 2^a + 1 has 2-adic valuation of
-- p + 1 at most 2.

/-!
If the valuation were at least 3, then `8 ∣ p + 1`, so `p % 8 = 7`. By the second supplement to quadratic
reciprocity `2` is then a square modulo `p`, say `2 = s * s`, and by the first supplement `-1` is not a square
modulo `p` (as `p % 4 = 3`). But `p ∣ 2 ^ a + 1` gives `-1 = 2 ^ a = s ^ a * s ^ a` in `ZMod p`, a contradiction.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H1_R1.H1 := by
  intro a p hp hdvd
  by_contra hlt
  have h3 : 3 ≤ (1 + p).factorization 2 := by omega
  have h8 : 2 ^ 3 ∣ 1 + p := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mpr h3
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr (by omega))
  have hneg : ¬ IsSquare (-1 : ZMod p) := fun h => (ZMod.exists_sq_eq_neg_one_iff.mp h) (by omega)
  have hz : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hz
  refine hneg ⟨s ^ a, ?_⟩
  rw [← mul_pow, ← hs]
  exact (eq_neg_of_add_eq_zero_left hz).symm
