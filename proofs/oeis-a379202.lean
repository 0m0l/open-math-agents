import OMAStatements.S_oeis_a379202
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open OMA.S_oeis_a379202 PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a379202.main := fun A hA0 _ hEq k hk => by
  let φ : PowerSeries ℤ →+* PowerSeries (ZMod 2) := map (Int.castRingHom (ZMod 2))
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h2p : (2 : PowerSeries (ZMod 2)) = 0 := by rw [← map_ofNat (C (R := ZMod 2)), h2z, map_zero]
  have hz : (Int.castRingHom (ZMod 2)) (coeff k A) = 0 := by
    have h := congrArg (Int.castRingHom (ZMod 2)) (hEq k (by omega))
    rw [if_neg (by omega), zero_add, map_sum] at h; rw [h]
    refine Finset.sum_eq_zero fun n _ => ?_
    have hu : IsUnit (1 + 2 * A ^ (n + 2)) := isUnit_iff_constantCoeff.mpr (by simp [map_add, map_mul, map_pow, hA0])
    have hi : φ (Ring.inverse (1 + 2 * A ^ (n + 2))) = 1 := by
      have hm := congrArg φ (Ring.mul_inverse_cancel _ hu)
      rwa [map_mul, map_add, map_one, map_mul, map_ofNat, h2p, zero_mul, add_zero, one_mul] at hm
    have ht : φ (A ^ (n + 1) * (A ^ n + 2) ^ (n + 1) + A ^ ((n + 1) ^ 2) * (Ring.inverse (1 + 2 * A ^ (n + 2))) ^ (n + 1)) = 0 := by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, map_add, map_pow, map_ofNat, h2p, add_zero, hi, one_pow, mul_one,
        ← pow_mul, ← pow_add, show (n + 1) + n * (n + 1) = (n + 1) ^ 2 by ring, ← two_mul, h2p, zero_mul]
    rw [← coeff_map, ht, map_zero]
  rcases Int.even_or_odd (coeff k A) with h | ⟨m, hm⟩
  · exact h
  · rw [hm, map_add, map_mul, map_one, show (Int.castRingHom (ZMod 2)) 2 = 0 from h2z, zero_mul, zero_add] at hz
    exact absurd hz (by decide)
