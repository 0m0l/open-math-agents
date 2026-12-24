import OMAReductions.R_oeis_a230121_R1

/-!
# Reduction for `oeis-a230121.R1.H1` (Triangular-sum 3-partitions for `n ≡ 0 mod 5`)

Target (`OMA.R_oeis_a230121_R1.H1`):
  `∀ n : ℕ, n % 5 = 0 → 5 < n → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ T(x) + T(y) + T(z) = T(t)`

## Structural mechanism proved unconditionally here
1. **Infinite 2-parameter quadratic-divisor family (`of_quad_dvd`)**:
   For every `m ≥ 1` and `k ≥ 1` with `¬ (m = 1 ∧ k = 1)`, setting
     `x = k * m - 1`, `y = k * (m + 3)`, `z = k * (m^2 + 3*m + 4) + 1`, `t = k * (m^2 + 3*m + 5) + 1`
   gives `x + y + z = k * (m^2 + 5*m + 7)` and `T(x) + T(y) + T(z) = T(t)`.
   This unconditionally discharges EVERY `n` divisible by `m^2 + 5*m + 7` for any `m ≥ 1`
   (including `13 ∣ n`, `21 ∣ n`, `31 ∣ n`, `43 ∣ n`, `57 ∣ n`, `73 ∣ n`, ...).
2. **Exact witness for `n = 10` (`case_10`)**: `(x, y, z, t) = (1, 3, 6, 7)` since `1 + 6 + 21 = 28`.
3. **Shift-divisor family for `n + 1` and `n + 2` (`of_mul_11_sub_1`, `of_mul_11_sub_2`)**:
   - `11 ∣ n + 1` (`n = 11*k - 1, k ≥ 1`): `(2*k - 1, 3*k, 6*k, 7*k)`.
   - `11 ∣ n + 2` (`n = 11*k - 2, k ≥ 1`): `(2*k, 3*k - 1, 6*k - 1, 7*k - 1)`.

## Remaining hypotheses
- `H1`: Remaining even multiples of 5 (`n % 10 = 0`, `n > 10`) not covered by `m^2 + 5*m + 7 ∣ n`, `11 ∣ n + 1`, or `11 ∣ n + 2`.
- `H2`: Remaining odd multiples of 5 (`n % 10 = 5`, `n > 5`) not covered by `m^2 + 5*m + 7 ∣ n`, `11 ∣ n + 1`, or `11 ∣ n + 2`.
-/

namespace A230121R1H1Helpers

theorem of_quad_dvd (n m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) (hmk : ¬ (m = 1 ∧ k = 1))
    (hn : n = k * (m ^ 2 + 5 * m + 7)) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  have hkm : 2 ≤ k * m := by
    by_cases hm1 : m = 1
    · subst hm1
      have hk2 : 2 ≤ k := by omega
      nlinarith
    · have hm2 : 2 ≤ m := by omega
      simpa using Nat.mul_le_mul hk hm2
  refine ⟨k * m - 1, k * (m + 3), k * (m ^ 2 + 3 * m + 4) + 1, k * (m ^ 2 + 3 * m + 5) + 1,
    ?_, ?_, ?_, ?_, OMA.R_oeis_a230121_R1.tri_sum _ _ _ _ ?_⟩
  · omega
  · exact (Nat.sub_le (k * m) 1).trans (Nat.mul_le_mul_left k (by omega))
  · nlinarith
  · subst hn
    zify [show 1 ≤ k * m by omega]
    ring
  · zify [show 1 ≤ k * m by omega]
    ring

theorem of_mod11_10 (n : ℕ) (h11 : n % 11 = 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  obtain ⟨k, hk1, rfl⟩ : ∃ k, 1 ≤ k ∧ n = 11 * k - 1 := ⟨n / 11 + 1, by omega, by omega⟩
  refine ⟨2 * k - 1, 3 * k, 6 * k, 7 * k, by omega, by omega, by omega, by omega,
    OMA.R_oeis_a230121_R1.tri_sum _ _ _ _ ?_⟩
  zify [show 1 ≤ 2 * k by omega]
  ring

theorem of_mod11_9 (n : ℕ) (h11 : n % 11 = 9) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  obtain ⟨k, hk1, rfl⟩ : ∃ k, 1 ≤ k ∧ n = 11 * k - 2 := ⟨n / 11 + 1, by omega, by omega⟩
  refine ⟨2 * k, 3 * k - 1, 6 * k - 1, 7 * k - 1, by omega, by omega, by omega, by omega,
    OMA.R_oeis_a230121_R1.tri_sum _ _ _ _ ?_⟩
  zify [show 1 ≤ 3 * k by omega, show 1 ≤ 6 * k by omega, show 1 ≤ 7 * k by omega]
  ring

theorem case_10 :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 10 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨1, 3, 6, 7, by decide, by decide, by decide, by decide, by decide⟩

end A230121R1H1Helpers

namespace OMA.R_oeis_a230121_R1_H1_R1

/-- Remaining even multiples of 5 (`n % 10 = 0`, `10 < n`) avoiding `m^2 + 5*m + 7 ∣ n`
and `n % 11 ∈ {9, 10}`. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 10 = 0 → 10 < n →
    (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) →
    n % 11 ≠ 9 → n % 11 ≠ 10 →
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

/-- Remaining odd multiples of 5 (`n % 10 = 5`, `5 < n`) avoiding `m^2 + 5*m + 7 ∣ n`
and `n % 11 ∈ {9, 10}`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 10 = 5 → 5 < n →
    (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) →
    n % 11 ≠ 9 → n % 11 ≠ 10 →
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

theorem main : H1 → H2 → OMA.R_oeis_a230121_R1.H1 := by
  intro h1 h2 n h5 hgt
  by_cases h10 : n = 10
  · subst h10
    exact A230121R1H1Helpers.case_10
  · by_cases hquad : ∃ m : ℕ, 1 ≤ m ∧ m ^ 2 + 5 * m + 7 ∣ n
    · obtain ⟨m, hm, k, hk⟩ := hquad
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have : k = 0 := by omega
        subst this
        simp at hk
        omega
      have hmk : ¬ (m = 1 ∧ k = 1) := by
        rintro ⟨rfl, rfl⟩
        norm_num at hk
        omega
      exact A230121R1H1Helpers.of_quad_dvd n m k hm hk1 hmk (by rw [hk]; ring)
    · push Not at hquad
      by_cases h11_9 : n % 11 = 9
      · exact A230121R1H1Helpers.of_mod11_9 n h11_9
      · by_cases h11_10 : n % 11 = 10
        · exact A230121R1H1Helpers.of_mod11_10 n h11_10
        · by_cases heven : n % 10 = 0
          · exact h1 n heven (by omega) hquad h11_9 h11_10
          · exact h2 n (by omega) hgt hquad h11_9 h11_10

end OMA.R_oeis_a230121_R1_H1_R1
