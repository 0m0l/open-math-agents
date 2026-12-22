import OMAStatements.S_mo_351133
import Mathlib.Tactic.Ring

namespace GetzlerFiniteIteration

open PowerSeries OMA.S_mo_351133

private theorem advance_constant (A u : Series) (hu : constantCoeff u = 0) :
    constantCoeff (advance A u) = 0 := by
  simp [advance, hu]

private theorem subst_congr_pow (A u v : Series) (hu : constantCoeff u = 0)
    (hv : constantCoeff v = 0) (k : ℕ)
    (h : (X : Series) ^ k ∣ u - v) :
    (X : Series) ^ k ∣ A.subst u - A.subst v := by
  apply X_pow_dvd_iff.mpr
  intro j hj
  rw [map_sub, coeff_subst' (HasSubst.of_constantCoeff_zero' hu),
    coeff_subst' (HasSubst.of_constantCoeff_zero' hv)]
  apply sub_eq_zero.mpr
  apply finsum_congr
  intro i
  congr 1
  exact sub_eq_zero.mp (by
    rw [← map_sub]
    exact X_pow_dvd_iff.mp (h.trans (sub_dvd_pow_sub_pow u v i)) j hj)

private theorem gain (A u v : Series) (hu : constantCoeff u = 0)
    (hv : constantCoeff v = 0) (k : ℕ)
    (h : (X : Series) ^ k ∣ u - v) :
    (X : Series) ^ (k + 1) ∣ advance A u - advance A v := by
  have hsum : (X : Series) ∣ u + v := by
    rw [← pow_one (X : Series), X_pow_dvd_iff]
    intro i hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hi)
    subst i
    simp [coeff_zero_eq_constantCoeff, hu, hv]
  have hvd : (X : Series) ∣ v := by
    rw [← pow_one (X : Series), X_pow_dvd_iff]
    intro i hi
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hi)
    subst i
    simpa [coeff_zero_eq_constantCoeff] using hv
  rw [advance, advance, add_sub_add_left_eq_sub]
  have split : u ^ 2 * A.subst u - v ^ 2 * A.subst v =
      (u - v) * (u + v) * A.subst u + (A.subst u - A.subst v) * v * v := by ring
  rw [split, pow_succ]
  apply dvd_add
  · exact dvd_mul_of_dvd_left (mul_dvd_mul h hsum) _
  · exact dvd_mul_of_dvd_left (mul_dvd_mul (subst_congr_pow A u v hu hv k h) hvd) _

private theorem approximate_constant (A : Series) :
    ∀ i, constantCoeff (approximate A i) = 0
  | 0 => by simp [approximate]
  | i + 1 => advance_constant A (approximate A i) (approximate_constant A i)

private theorem approximate_agrees (A T : Series) (hT : constantCoeff T = 0)
    (hfix : advance A T = T) : ∀ i, (X : Series) ^ i ∣ T - approximate A i
  | 0 => by simp
  | i + 1 => by
    rw [approximate, ← hfix]
    exact gain A T (approximate A i) hT (approximate_constant A i) i
      (approximate_agrees A T hT hfix i)

end GetzlerFiniteIteration

open PowerSeries OMA.S_mo_351133 in
theorem OMA.solution : type_of% @OMA.S_mo_351133.main := by
  intro A a₁ T hT hfix n
  have hd := GetzlerFiniteIteration.subst_congr_pow a₁ T (approximate A (n + 1)) hT
    (GetzlerFiniteIteration.approximate_constant A (n + 1)) (n + 1)
    (GetzlerFiniteIteration.approximate_agrees A T hT hfix (n + 1))
  have hz := X_pow_dvd_iff.mp hd n (Nat.lt_succ_self n)
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz)
