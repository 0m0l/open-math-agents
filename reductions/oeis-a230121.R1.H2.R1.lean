import OMAReductions.R_oeis_a230121_R1

/-!
# Reduction for `oeis-a230121.R1.H2` (Triangular-sum 3-partitions for `n ≡ 2 mod 5`)

Target (`OMA.R_oeis_a230121_R1.H2`):
  `∀ n : ℕ, n % 5 = 2 → 12 < n → ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧ T(x) + T(y) + T(z) = T(t)`

## Structural mechanism proved unconditionally here
We discharge FOUR infinite congruence classes plus the infinite 2-parameter quadratic-divisor
family unconditionally via closed-form algebraic witnesses verified by `tri_sum` + `ring`:
1. **`n ≡ 2 (mod 11)` (`mod11_two`)**: `n = 11*k + 2` (`k ≥ 1`) → `(2*k, 3*k, 6*k + 2, 7*k + 2)`.
2. **`n ≡ 2 (mod 13)` (`mod13_two`)**: `n = 13*k + 2` (`k ≥ 1`) → `(k, 4*k, 8*k + 2, 9*k + 2)`.
3. **`n ≡ 9 (mod 11)` (`mod11_nine`)**: `n = 11*k - 2` (`k ≥ 1`) → `(2*k, 3*k - 1, 6*k - 1, 7*k - 1)`.
4. **`n ≡ 10 (mod 11)` (`mod11_ten`)**: `n = 11*k - 1` (`k ≥ 1`) → `(2*k - 1, 3*k, 6*k, 7*k)`.
5. **Infinite quadratic-divisor family (`of_quad_dvd`)**: `n = k * (m^2 + 5*m + 7)` (`m ≥ 1, k ≥ 1, n ≠ 13`)
   → `(k*m - 1, k*(m + 3), k*(m^2 + 3*m + 4) + 1, k*(m^2 + 3*m + 5) + 1)`.
6. **Small base case `n = 17` (`case_17`)**: `(x, y, z, t) = (3, 5, 9, 11)` since `3 + 5 + 9 = 17` and `6 + 15 + 45 = 66 = T(11)`.

## Remaining hypotheses
- `H1`: Remaining even `n ≡ 2 (mod 10)` (`12 < n`) avoiding `n % 11 ∈ {2, 9, 10}`, `n % 13 = 2`, and `m^2 + 5*m + 7 ∣ n`.
- `H2`: Remaining odd `n ≡ 7 (mod 10)` (`17 < n`) avoiding `n % 11 ∈ {2, 9, 10}`, `n % 13 = 2`, and `m^2 + 5*m + 7 ∣ n`.
-/

namespace A230121R1H2Helpers

theorem mod11_two (n : ℕ) (h11 : n % 11 = 2) (hlo : 12 < n) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 11 * k + 2 := ⟨n / 11, by omega⟩
  exact ⟨2 * k, 3 * k, 6 * k + 2, 7 * k + 2, by omega, by omega, by omega, by omega,
    OMA.R_oeis_a230121_R1.tri_sum _ _ _ _ (by ring)⟩

theorem mod13_two (n : ℕ) (h13 : n % 13 = 2) (hlo : 12 < n) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 13 * k + 2 := ⟨n / 13, by omega⟩
  exact ⟨k, 4 * k, 8 * k + 2, 9 * k + 2, by omega, by omega, by omega, by omega,
    OMA.R_oeis_a230121_R1.tri_sum _ _ _ _ (by ring)⟩

theorem mod11_nine (n : ℕ) (h11 : n % 11 = 9) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  obtain ⟨k, hk1, rfl⟩ : ∃ k, 1 ≤ k ∧ n = 11 * k - 2 := ⟨n / 11 + 1, by omega, by omega⟩
  refine ⟨2 * k, 3 * k - 1, 6 * k - 1, 7 * k - 1, by omega, by omega, by omega, by omega,
    OMA.R_oeis_a230121_R1.tri_sum _ _ _ _ ?_⟩
  zify [show 1 ≤ 3 * k by omega, show 1 ≤ 6 * k by omega, show 1 ≤ 7 * k by omega]
  ring

theorem mod11_ten (n : ℕ) (h11 : n % 11 = 10) :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 := by
  obtain ⟨k, hk1, rfl⟩ : ∃ k, 1 ≤ k ∧ n = 11 * k - 1 := ⟨n / 11 + 1, by omega, by omega⟩
  refine ⟨2 * k - 1, 3 * k, 6 * k, 7 * k, by omega, by omega, by omega, by omega,
    OMA.R_oeis_a230121_R1.tri_sum _ _ _ _ ?_⟩
  zify [show 1 ≤ 2 * k by omega]
  ring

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
      simpa using (Nat.mul_le_mul hk hm2)
  refine ⟨k * m - 1, k * (m + 3), k * (m ^ 2 + 3 * m + 4) + 1, k * (m ^ 2 + 3 * m + 5) + 1,
    ?_, ?_, ?_, ?_, OMA.R_oeis_a230121_R1.tri_sum _ _ _ _ ?_⟩
  · omega
  · have hle : k * m ≤ k * (m + 3) := Nat.mul_le_mul_left k (by omega)
    omega
  · nlinarith
  · subst hn
    zify [show 1 ≤ k * m by omega]
    ring
  · zify [show 1 ≤ k * m by omega]
    ring

theorem case_17 :
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = 17 ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2 :=
  ⟨3, 5, 9, 11, by decide, by decide, by decide, by decide, by decide⟩

end A230121R1H2Helpers

namespace OMA.R_oeis_a230121_R1_H2_R1

/-- Remaining even `n ≡ 2 (mod 10)` (`12 < n`) avoiding the discharged congruence and quadratic-divisor families. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 10 = 2 → 12 < n →
    n % 11 ≠ 2 → n % 11 ≠ 9 → n % 11 ≠ 10 → n % 13 ≠ 2 →
    (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) →
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

/-- Remaining odd `n ≡ 7 (mod 10)` (`17 < n`) avoiding the discharged congruence and quadratic-divisor families. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 10 = 7 → 17 < n →
    n % 11 ≠ 2 → n % 11 ≠ 9 → n % 11 ≠ 10 → n % 13 ≠ 2 →
    (∀ m : ℕ, 1 ≤ m → ¬ (m ^ 2 + 5 * m + 7 ∣ n)) →
    ∃ x y z t : ℕ, 0 < x ∧ x ≤ y ∧ y ≤ z ∧ x + y + z = n ∧
      x * (x + 1) / 2 + y * (y + 1) / 2 + z * (z + 1) / 2 = t * (t + 1) / 2

theorem main : H1 → H2 → OMA.R_oeis_a230121_R1.H2 := by
  intro h1 h2 n h5 hgt
  by_cases h17 : n = 17
  · subst h17
    exact A230121R1H2Helpers.case_17
  · by_cases h11_2 : n % 11 = 2
    · exact A230121R1H2Helpers.mod11_two n h11_2 hgt
    · by_cases h11_9 : n % 11 = 9
      · exact A230121R1H2Helpers.mod11_nine n h11_9
      · by_cases h11_10 : n % 11 = 10
        · exact A230121R1H2Helpers.mod11_ten n h11_10
        · by_cases h13_2 : n % 13 = 2
          · exact A230121R1H2Helpers.mod13_two n h13_2 hgt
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
              exact A230121R1H2Helpers.of_quad_dvd n m k hm hk1 hmk (by rw [hk]; ring)
            · push Not at hquad
              by_cases heven : n % 10 = 2
              · exact h1 n heven hgt h11_2 h11_9 h11_10 h13_2 hquad
              · exact h2 n (by omega) (by omega) h11_2 h11_9 h11_10 h13_2 hquad

end OMA.R_oeis_a230121_R1_H2_R1
