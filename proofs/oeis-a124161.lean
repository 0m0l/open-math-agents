import OMAStatements.S_oeis_a124161
import Mathlib

namespace A124161F

theorem zmod_zero : ∀ x : ZMod 120, x * (x - 1) * (x ^ 3 + 21 * x ^ 2 - 4 * x + 96) = 0 := by
  decide +kernel

theorem a_cast (n : ℕ) :
    (OMA.S_oeis_a124161.a n : ℚ) =
      (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) ^ 3 + 21 * (n : ℚ) ^ 2 - 4 * (n : ℚ) + 96) / 120 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [OMA.S_oeis_a124161.a]
  have h4 : 4 * n ≤ n ^ 3 + 21 * n ^ 2 := by nlinarith
  have hE : ((n * (n - 1) * (n ^ 3 + 21 * n ^ 2 - 4 * n + 96) : ℕ) : ℚ) =
      (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) ^ 3 + 21 * (n : ℚ) ^ 2 - 4 * (n : ℚ) + 96) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub h4, Nat.cast_sub hn]
    push_cast; ring
  have hZ : ((n * (n - 1) * (n ^ 3 + 21 * n ^ 2 - 4 * n + 96) : ℕ) : ZMod 120) = 0 := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub h4, Nat.cast_sub hn]
    push_cast
    exact zmod_zero _
  have hd : 120 ∣ n * (n - 1) * (n ^ 3 + 21 * n ^ 2 - 4 * n + 96) :=
    (ZMod.natCast_eq_zero_iff _ _).1 hZ
  unfold OMA.S_oeis_a124161.a
  rw [Nat.cast_div hd (by norm_num), hE]
  norm_num

theorem rec (n : ℕ) (hn : 5 < n) :
    (OMA.S_oeis_a124161.a n : ℤ) = 6 * OMA.S_oeis_a124161.a (n - 1) -
      15 * OMA.S_oeis_a124161.a (n - 2) + 20 * OMA.S_oeis_a124161.a (n - 3) -
      15 * OMA.S_oeis_a124161.a (n - 4) + 6 * OMA.S_oeis_a124161.a (n - 5) -
      OMA.S_oeis_a124161.a (n - 6) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have e1 : m + 6 - 1 = m + 5 := by omega
  have e2 : m + 6 - 2 = m + 4 := by omega
  have e3 : m + 6 - 3 = m + 3 := by omega
  have e4 : m + 6 - 4 = m + 2 := by omega
  have e5 : m + 6 - 5 = m + 1 := by omega
  have e6 : m + 6 - 6 = m := by omega
  rw [e1, e2, e3, e4, e5, e6]
  have : ((OMA.S_oeis_a124161.a (m + 6) : ℤ) : ℚ) = ((6 * OMA.S_oeis_a124161.a (m + 5) -
      15 * OMA.S_oeis_a124161.a (m + 4) + 20 * OMA.S_oeis_a124161.a (m + 3) -
      15 * OMA.S_oeis_a124161.a (m + 2) + 6 * OMA.S_oeis_a124161.a (m + 1) -
      OMA.S_oeis_a124161.a m : ℤ) : ℚ) := by
    push_cast
    simp only [a_cast]
    push_cast
    ring
  exact_mod_cast this

end A124161F

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a124161.main := by
  refine ⟨?_, A124161F.rec⟩
  have h6 : ((1 : PowerSeries ℚ) - X) ^ 6 =
      1 - C (6 : ℚ) * X ^ 1 + C (15 : ℚ) * X ^ 2 - C (20 : ℚ) * X ^ 3 + C (15 : ℚ) * X ^ 4 -
        C (6 : ℚ) * X ^ 5 + C (1 : ℚ) * X ^ 6 := by
    simp only [map_ofNat, map_one]; ring
  have hr : (X : PowerSeries ℚ) ^ 2 * (3 - 3 * X + 3 * X ^ 2 - 2 * X ^ 3) =
      C (3 : ℚ) * X ^ 2 - C (3 : ℚ) * X ^ 3 + C (3 : ℚ) * X ^ 4 - C (2 : ℚ) * X ^ 5 := by
    simp only [map_ofNat]; ring
  rw [h6, hr]
  ext n
  simp only [mul_add, mul_sub, mul_one, map_add, map_sub, mul_left_comm _ (C _), coeff_C_mul,
    coeff_mul_X_pow', coeff_mk]
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> simp [A124161F.a_cast] <;> norm_num
  · have hr := A124161F.rec n (by omega)
    have hq : ((OMA.S_oeis_a124161.a n : ℤ) : ℚ) = ((6 * OMA.S_oeis_a124161.a (n - 1) -
      15 * OMA.S_oeis_a124161.a (n - 2) + 20 * OMA.S_oeis_a124161.a (n - 3) -
      15 * OMA.S_oeis_a124161.a (n - 4) + 6 * OMA.S_oeis_a124161.a (n - 5) -
      OMA.S_oeis_a124161.a (n - 6) : ℤ) : ℚ) := by rw [hr]
    push_cast at hq
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show 4 ≤ n by omega,
      show 5 ≤ n by omega, show 6 ≤ n by omega, if_true,
      coeff_C, show n - 2 ≠ 0 by omega, show n - 3 ≠ 0 by omega, show n - 4 ≠ 0 by omega, show n - 5 ≠ 0 by omega, if_false, mul_zero, sub_zero]
    linarith
