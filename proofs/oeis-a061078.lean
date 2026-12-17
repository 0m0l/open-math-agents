import OMAStatements.S_oeis_a061078
import Mathlib

/-!
# OEIS A061078 (conjecture of Luca Onnis)

With `r = min (a - 1) b` and `N = 5 ^ a * 2 ^ b * p`, the number `2 * N` is a positive
multiple of `10 ^ (r + 1)`, while `2 * t <= 2 * fives r = (10 ^ (r + 1) - 10) / 9` for
`t <= fives r`.  A number at least `10 ^ k` whose decimal digits are all nonzero has
`m % 10 ^ k >= (10 ^ k - 1) / 9`, so `2 * N + 2 * t` has a zero digit and its digit product
vanishes.  Hence all the terms of index `N - 1, ..., N + j - 1` of the sum are zero.
-/

namespace OMA.A061078

open OMA.S_oeis_a061078

/-- If all decimal digits of `m >= 10 ^ k` are nonzero, the low `k` digits are at least
the repunit. -/
theorem low_ge : ∀ (k m : ℕ), 10 ^ k ≤ m → 0 ∉ Nat.digits 10 m →
    10 ^ k ≤ 9 * (m % 10 ^ k) + 1 := by
  intro k
  induction k with
  | zero => intro m _ _; simp
  | succ k ih =>
    intro m hm h
    have hk : 0 < (10 : ℕ) ^ k := by positivity
    rw [pow_succ] at hm
    rw [Nat.digits_def' (by norm_num) (by omega)] at h
    simp only [List.mem_cons, not_or] at h
    have htail := ih (m / 10) (by omega) h.2
    have hdigit := h.1
    rw [pow_succ', Nat.mod_mul]
    omega

theorem fives_closed (r : ℕ) : 9 * fives r + 5 = 5 * 10 ^ r := by
  induction r with
  | zero => simp [fives]
  | succ r ih =>
    simp only [fives, List.replicate_succ, Nat.ofDigits_cons, pow_succ] at ih ⊢
    omega

end OMA.A061078

open OMA.S_oeis_a061078 OMA.A061078 in
theorem OMA.solution : type_of% @OMA.S_oeis_a061078.main := by
  intro a b p ha h2 _ j hj
  have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; exact h2 (dvd_zero 2))
  generalize hr : min (a - 1) b = r at hj
  have hN : 0 < 5 ^ a * 2 ^ b * p := by positivity
  generalize hNe : 5 ^ a * 2 ^ b * p = N at hN
  have hdvd : 10 ^ (r + 1) ∣ 2 * N := by
    have e : 2 * N = 5 ^ a * 2 ^ (b + 1) * p := by rw [← hNe]; ring
    have e10 : (10 : ℕ) ^ (r + 1) = 5 ^ (r + 1) * 2 ^ (r + 1) := by
      rw [← mul_pow]; norm_num
    rw [e, e10]
    exact (mul_dvd_mul (pow_dvd_pow 5 (by omega)) (pow_dvd_pow 2 (by omega))).mul_right p
  have hle := Nat.le_of_dvd (by omega) hdvd
  have hf := fives_closed r
  unfold partialSum
  rw [show N + j = N - 1 + (j + 1) by omega, Finset.sum_range_add, Nat.add_eq_left]
  apply Finset.sum_eq_zero
  intro x hx
  rw [Finset.mem_range] at hx
  rw [show 2 * (N - 1 + x + 1) = 2 * N + 2 * x by omega]
  by_contra h
  have hlow := low_ge (r + 1) (2 * N + 2 * x) (by omega)
    (fun hmem => h (List.prod_eq_zero hmem))
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod, pow_succ] at hlow
  have hrem := Nat.mod_le (2 * x) (10 ^ r * 10)
  omega
