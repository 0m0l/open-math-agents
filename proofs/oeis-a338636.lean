import OMAStatements.S_oeis_a338636
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open PowerSeries OMA.S_oeis_a338636

theorem OMA.solution : type_of% @OMA.S_oeis_a338636.main := fun A hA0 ⟨R, hR0, hRk⟩ => by
  let φ : PowerSeries ℤ →+* PowerSeries (ZMod 8) := map (Int.castRingHom (ZMod 8))
  let a8 := φ A
  let r k := φ (R k)
  have ha8_0 : constantCoeff a8 = 1 := by
    dsimp only [a8, φ]; rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff, hA0, map_one]
  have ha8_eq : a8 = 1 + PowerSeries.X * r 0 := by
    have h := congrArg φ hR0; rw [map_sub, map_one, map_mul, map_X] at h; exact eq_add_of_sub_eq' h
  have hrk (k : ℕ) : r k * (a8 - PowerSeries.X * r (k + 1)) = 1 := by
    have h := congrArg φ (hRk k); rw [map_mul, map_sub, map_mul, map_mul, map_X, map_one] at h
    have hod : (((2 * k + 3) ^ 2 : ℕ) : ZMod 8) = 1 := by
      have hm : (2 * k + 3) % 8 = 1 ∨ (2 * k + 3) % 8 = 3 ∨ (2 * k + 3) % 8 = 5 ∨ (2 * k + 3) % 8 = 7 := by omega
      have : ((2 * k + 3) ^ 2) % 8 = 1 := by rw [sq, Nat.mul_mod]; rcases hm with h1 | h1 | h1 | h1 <;> rw [h1]
      rw [← ZMod.natCast_mod, this]; rfl
    rwa [show φ ((((2 * k + 3) ^ 2 : ℕ) : PowerSeries ℤ)) = 1 by rw [map_natCast, ← map_natCast (PowerSeries.C (R := ZMod 8)), hod, map_one], one_mul] at h
  have hrc (n k : ℕ) : coeff n (r k) = if n = 0 then 1 else 0 := by
    induction n using Nat.strong_induction_on generalizing k with
    | h n ih => cases n with
      | zero =>
        rw [if_pos rfl, coeff_zero_eq_constantCoeff]
        have h := congrArg constantCoeff (hrk k)
        rwa [map_mul, map_sub, map_mul, constantCoeff_X, zero_mul, sub_zero, ha8_0, mul_one, map_one] at h
      | succ m =>
        rw [if_neg (by omega)]
        have h := congrArg (coeff (m + 1)) (hrk k)
        rw [coeff_one, if_neg (by omega), coeff_mul,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (r k) * coeff j (a8 - PowerSeries.X * r (k + 1))),
          Finset.sum_range_succ] at h
        have hlow : ∑ i ∈ Finset.range (m + 1), coeff i (r k) * coeff (m + 1 - i) (a8 - PowerSeries.X * r (k + 1)) = 0 :=
          Finset.sum_eq_zero fun i hi => by
            rw [Finset.mem_range] at hi
            have hs : coeff (m + 1 - i) (a8 - PowerSeries.X * r (k + 1)) = 0 := by
              rw [map_sub, ← pow_one (PowerSeries.X : PowerSeries (ZMod 8)), coeff_X_pow_mul', if_pos (by omega)]
              have ha : coeff (m + 1 - i) a8 = coeff (m + 1 - i - 1) (r 0) := by
                rw [ha8_eq, map_add, coeff_one, if_neg (by omega), zero_add,
                  ← pow_one (PowerSeries.X : PowerSeries (ZMod 8)), coeff_X_pow_mul', if_pos (by omega)]
              rw [ha, ih (m + 1 - i - 1) (by omega) 0, ih (m + 1 - i - 1) (by omega) (k + 1), sub_self]
            rw [hs, mul_zero]
        rwa [hlow, zero_add, Nat.sub_self, coeff_zero_eq_constantCoeff, map_sub, map_mul, constantCoeff_X, zero_mul, sub_zero, ha8_0, mul_one] at h
  intro n hn
  have h0 : ((coeff n A : ℤ) : ZMod 8) = 0 := by
    rw [show ((coeff n A : ℤ) : ZMod 8) = coeff n a8 by dsimp only [a8, φ]; rw [coeff_map]; rfl,
      ha8_eq, map_add, coeff_one, if_neg (by omega), zero_add,
      ← pow_one (PowerSeries.X : PowerSeries (ZMod 8)), coeff_X_pow_mul', if_pos (by omega), hrc (n - 1) 0, if_neg (by omega)]
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp h0
