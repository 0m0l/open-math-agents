import OMAStatements.S_oeis_a177781
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic

open Finset PowerSeries OMA.S_oeis_a177781
open scoped PowerSeries

private lemma hanna {K : Type*} [Field K] [CharZero K] (q : K) :
    L q = X * seriesSum q (q - 1) ∧ (E q)⁻¹ = seriesSum q (-1) := by
  have ec : constantCoeff (E q) = 1 := by rw [← coeff_zero_eq_constantCoeff_apply, E, coeff_mk]; simp
  have ts (n : ℕ) : (n + 1).choose 2 = n.choose 2 + n := by rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have ta (n k : ℕ) : (n + k).choose 2 = n.choose 2 + n * k + k.choose 2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [show n + (k + 1) = n + k + 1 by omega, ts, ih, ts, Nat.mul_succ]; omega
  have ed : derivative K (E q) = rescale q (E q) := by
    ext k; rw [coeff_derivative, coeff_rescale, E, coeff_mk, coeff_mk, ts, Nat.factorial_succ, pow_add]; push_cast; field_simp
  have lc : L q * E q = X * rescale q (E q) := by
    rw [L, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [ec]), mul_one, ed]
  have pc (n : ℕ) : (∏ j ∈ range n, rescale (q ^ j) (L q)) * E q = C (q ^ n.choose 2) * X ^ n * rescale (q ^ n) (E q) := by
    induction n with
    | zero => simp [rescale_one]
    | succ n ih =>
      have h := congrArg (rescale (q ^ n)) lc
      simp only [map_mul, rescale_X, rescale_rescale] at h
      rw [prod_range_succ, mul_right_comm, ih, mul_assoc,
        show rescale (q ^ n) (E q) * rescale (q ^ n) (L q) = _ from (mul_comm ..).trans h,
        ts, pow_add, map_mul, pow_succ X, pow_succ' q]; ring
  have sd (c : K) (n : ℕ) : X ^ n ∣ summand q c n := by
    suffices h : X ^ n ∣ ∏ j ∈ range n, rescale (q ^ j) (L q) from h.trans (dvd_mul_left ..)
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ, pow_succ]; apply mul_dvd_mul ih
      rw [L, map_mul, map_mul, rescale_X]; exact (dvd_mul_left ..).trans ((dvd_mul_right ..).trans (dvd_mul_right ..))
  have tst (c : K) {k N : ℕ} (h : k ≤ N) : coeff k (seriesSum q c) = coeff k (∑ j ∈ range (N + 1), summand q c j) := by
    rw [seriesSum, coeff_mk, map_sum, map_sum]
    exact sum_subset (range_mono (by omega)) fun j _ hj =>
      X_pow_dvd_iff.mp (sd c j) k (by simp only [mem_range] at hj; omega)
  have tpc (c : K) (n : ℕ) : coeff n (seriesSum q c * E q) = ∑ j ∈ range (n + 1), coeff n (summand q c j * E q) := by
    rw [← map_sum, ← sum_mul, coeff_mul, coeff_mul]
    exact sum_congr rfl fun ⟨a, b⟩ hab => by
      have ab := mem_antidiagonal.mp hab
      rw [tst c (k := a) (N := n) (by change a + b = n at ab; omega)]
  have sc (c : K) {n j : ℕ} (hj : j ≤ n) : coeff n (summand q c j * E q) = q ^ n.choose 2 / (n.factorial : K) * (c ^ j * (n.choose j : K)) := by
    rw [summand, mul_assoc, pc, coeff_C_mul, show C (q ^ j.choose 2) * X ^ j * rescale (q ^ j) (E q) =
      C (q ^ j.choose 2) * (X ^ j * rescale (q ^ j) (E q)) by ring, coeff_C_mul, coeff_X_pow_mul', if_pos hj, coeff_rescale, E, coeff_mk]
    have tri : n.choose 2 = j.choose 2 + j * (n - j) + (n - j).choose 2 := by convert ta j (n - j) using 1; rw [Nat.add_sub_of_le hj]
    rw [tri, pow_add, pow_add, pow_mul, Nat.cast_choose K hj]
    field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero] <;> ring
  have tr (c : K) : seriesSum q c * E q = rescale (1 + c) (E q) := by
    ext n; rw [tpc, coeff_rescale, show coeff n (E q) = q ^ n.choose 2 / (n.factorial : K) from coeff_mk _ _,
      sum_congr rfl fun j hj => sc c (Nat.le_of_lt_succ (mem_range.mp hj)), ← mul_sum, add_comm (1 : K), add_pow]
    simp only [one_pow, mul_one]; ring
  have unit : E q ≠ 0 := fun h => by have eq := ec; rw [h, map_zero] at eq; exact zero_ne_one eq
  exact ⟨mul_right_cancel₀ unit <| by rw [lc, mul_assoc, tr, show (1 : K) + (q - 1) = q by ring],
    mul_right_cancel₀ unit <| by
      rw [PowerSeries.inv_mul_cancel _ (by simp [ec]), tr, add_neg_cancel]
      ext n; cases n <;> simp [coeff_rescale, E]⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a177781.main :=
  ⟨by simpa only [show (4 : ℚ) - 1 = 3 by norm_num] using hanna (4 : ℚ), fun _ _ _ q => hanna q⟩
