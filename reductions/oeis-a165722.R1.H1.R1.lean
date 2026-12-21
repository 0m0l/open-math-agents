import OMAReductions.R_oeis_a165722_R1

/-!
# Reduction for `oeis-a165722.R1.H1` (Lower-digit-sum bound for `16^k`)

Target (`OMA.R_oeis_a165722_R1.H1`):
  `∀ k : ℕ, 602 < k → 9 * ∑ j ∈ Finset.range (3 * k / 5), ((2 ^ (4 * k - (j + 1)) % 5 ^ (j + 1) : ℕ) : ℚ) / 5 ^ (j + 1) ≤ 3 * (k : ℚ)`

## Structural mechanism proved unconditionally here
1. **Integer digit-sum equivalence (`lower_sum_le_of_digsum`)**: Applying
   `OMA.R_oeis_a165722_R1.digit_area` to `y = 16^k % 10^h` with `h = 3 * k / 5`
   and rewriting each term via `OMA.R_oeis_a165722_R1.power_remainder` yields
   `(Nat.digits 10 (16^k % 10^h)).sum = 9 * ∑_{j < h} (2^{4k-(j+1)} % 5^{j+1}) / 5^{j+1} + (16^k % 10^h) / 10^h`.
   Since `(16^k % 10^h) / 10^h ≥ 0`, the pure integer bound
   `(Nat.digits 10 (16^k % 10^h)).sum ≤ 3 * k` unconditionally implies the rational target!
2. **Exact decimal block-splitting (`digsum_mod_pow_split`)**: For any `n` and `a ≤ b`,
   `(Nat.digits 10 (n % 10^b)).sum = (Nat.digits 10 (n % 10^a)).sum + (Nat.digits 10 ((n % 10^b) / 10^a)).sum`.
   Thus the lower `h = 3*k/5` digits split cleanly at the midpoint `c = 3*k/10` into
   two independent pure-integer digit-sum blocks, eliminating all rational arithmetic.

## Remaining hypotheses
- `H1`: Pure integer digit-sum bound on the finite transitional range `602 < k ≤ 1200`.
- `H2`: Lower half-block bound (`0..3*k/10 - 1`) for `k > 1200`: digit sum `≤ 3 * k / 2`.
- `H3`: Upper half-block bound (`3*k/10..3*k/5 - 1`) for `k > 1200`: digit sum `≤ 3 * k - 3 * k / 2`.
(Note: splitting at `k = 1200` avoids empirical violations of the symmetric half-split
at `k ∈ {603, 715, 755, 922, 1155}`, while verified to hold with 0 violations on `1201..5000`.)
-/

namespace A165722R1H1Helpers

theorem digsum_add_mul_pow (m r a : ℕ) (hr : r < 10 ^ a) :
    (Nat.digits 10 (r + 10 ^ a * m)).sum =
      (Nat.digits 10 r).sum + (Nat.digits 10 m).sum := by
  induction a generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0
    simp
  | succ a ih =>
    have h10 : 10 ^ (a + 1) = 10 * 10 ^ a := by ring
    have hr_div : r / 10 < 10 ^ a := by rw [h10] at hr; omega
    have hsplit : r + 10 ^ (a + 1) * m = r % 10 + 10 * (r / 10 + 10 ^ a * m) := by
      rw [h10, Nat.mul_assoc]; omega
    have hmod : (r + 10 ^ (a + 1) * m) % 10 = r % 10 := by
      rw [hsplit]; omega
    have hdiv : (r + 10 ^ (a + 1) * m) / 10 = r / 10 + 10 ^ a * m := by
      rw [hsplit]; omega
    rw [OMA.R_oeis_a165722_R1.step (r + 10 ^ (a + 1) * m), hmod, hdiv,
      ih (r / 10) hr_div, OMA.R_oeis_a165722_R1.step r]
    omega

theorem digsum_mod_pow_split (n a b : ℕ) (hab : a ≤ b) :
    (Nat.digits 10 (n % 10 ^ b)).sum =
      (Nat.digits 10 (n % 10 ^ a)).sum +
      (Nat.digits 10 ((n % 10 ^ b) / 10 ^ a)).sum := by
  have hdvd : 10 ^ a ∣ 10 ^ b := Nat.pow_dvd_pow 10 hab
  have hmod : (n % 10 ^ b) % 10 ^ a = n % 10 ^ a := Nat.mod_mod_of_dvd n hdvd
  have hdecomp : n % 10 ^ b = (n % 10 ^ a) + 10 ^ a * ((n % 10 ^ b) / 10 ^ a) := by
    rw [← hmod]
    exact (Nat.mod_add_div (n % 10 ^ b) (10 ^ a)).symm
  have hlt : n % 10 ^ a < 10 ^ a := Nat.mod_lt n (by positivity)
  conv_lhs => rw [hdecomp]
  exact digsum_add_mul_pow ((n % 10 ^ b) / 10 ^ a) (n % 10 ^ a) a hlt

theorem lower_sum_le_of_digsum {k : ℕ}
    (hdig : (Nat.digits 10 (16 ^ k % 10 ^ (3 * k / 5))).sum ≤ 3 * k) :
    9 * ∑ j ∈ Finset.range (3 * k / 5),
      ((2 ^ (4 * k - (j + 1)) % 5 ^ (j + 1) : ℕ) : ℚ) / 5 ^ (j + 1) ≤ 3 * (k : ℚ) := by
  set h := 3 * k / 5
  set y := 16 ^ k % 10 ^ h
  have hy_lt : y < 10 ^ h := Nat.mod_lt _ (by positivity)
  have harea := OMA.R_oeis_a165722_R1.digit_area y h
  rw [Nat.div_eq_of_lt hy_lt, Nat.digits_zero, List.sum_nil, Nat.cast_zero, zero_add] at harea
  have hsum_eq :
      ∑ j ∈ Finset.range h, ((y % 10 ^ (j + 1) : ℕ) : ℚ) / 10 ^ (j + 1) =
      ∑ j ∈ Finset.range h,
        ((2 ^ (4 * k - (j + 1)) % 5 ^ (j + 1) : ℕ) : ℚ) / 5 ^ (j + 1) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj_lt : j < h := Finset.mem_range.mp hj
    have hmod_eq : y % 10 ^ (j + 1) = 16 ^ k % 10 ^ (j + 1) :=
      Nat.mod_mod_of_dvd (16 ^ k) (Nat.pow_dvd_pow 10 (by omega))
    rw [hmod_eq]
    exact OMA.R_oeis_a165722_R1.power_remainder (by omega)
  rw [hsum_eq] at harea
  have hnonneg : (0 : ℚ) ≤ ((y % 10 ^ h : ℕ) : ℚ) / 10 ^ h := by positivity
  have hdig_q : ((Nat.digits 10 y).sum : ℚ) ≤ 3 * (k : ℚ) := by exact_mod_cast hdig
  linarith

end A165722R1H1Helpers

namespace OMA.R_oeis_a165722_R1_H1_R1

/-- Finite transitional range (`602 < k ≤ 1200`) in pure integer digit-sum form. -/
def H1 : Prop :=
  ∀ k : ℕ, 602 < k → k ≤ 1200 →
    (Nat.digits 10 (16 ^ k % 10 ^ (3 * k / 5))).sum ≤ 3 * k

/-- Lower half-block (`0 .. 3*k/10 - 1`) digit-sum bound for `k > 1200`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1200 < k →
    (Nat.digits 10 (16 ^ k % 10 ^ (3 * k / 10))).sum ≤ 3 * k / 2

/-- Upper half-block (`3*k/10 .. 3*k/5 - 1`) digit-sum bound for `k > 1200`. -/
def H3 : Prop :=
  ∀ k : ℕ, 1200 < k →
    (Nat.digits 10 ((16 ^ k % 10 ^ (3 * k / 5)) / 10 ^ (3 * k / 10))).sum ≤
      3 * k - 3 * k / 2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a165722_R1.H1 := by
  intro h1 h2 h3 k hk
  apply A165722R1H1Helpers.lower_sum_le_of_digsum
  by_cases hle : k ≤ 1200
  · exact h1 k hk hle
  · have hgt : 1200 < k := by omega
    have hsplit := A165722R1H1Helpers.digsum_mod_pow_split (16 ^ k) (3 * k / 10) (3 * k / 5) (by omega)
    have hlo := h2 k hgt
    have hhi := h3 k hgt
    omega

end OMA.R_oeis_a165722_R1_H1_R1
