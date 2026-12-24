import OMAStatements.S_oeis_a266004

/-!
# A266004: weighted descent and factor pairs

Source: Zhi-Wei Sun, https://oeis.org/A266004.

Multiplying the input by a twelfth power preserves representability.
We also remove the family with y = t² + u² and z = t y. In particular,
u = 1 and x = t cover every 2 t² + 1.

For the remaining inputs use the square just above y. Since t² = y + h,
the product (t y - z)(t y + z) must be x⁴ + n + h y². Each subproblem
asks for a divisor pair with the right sum. Separate even and odd n,
which have different parity conditions on the product.
-/

namespace OMA.R_oeis_a266004_R1

/-- Factor pairs for the remaining even inputs. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n % 2 = 0 →
    (∀ m : ℕ, 1 < m → ¬ m ^ 12 ∣ n) →
    (∀ u t x : ℕ, (u * (t ^ 2 + u ^ 2)) ^ 2 ≠ x ^ 4 + n) →
    ∃ x y t h r s : ℕ, y + h = t ^ 2 ∧ h < 2 * t ∧ r ≤ s ∧
      r + s = 2 * (t * y) ∧ r * s = x ^ 4 + n + h * y ^ 2

/-- Factor pairs for the remaining odd inputs. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → n % 2 = 1 →
    (∀ m : ℕ, 1 < m → ¬ m ^ 12 ∣ n) →
    (∀ u t x : ℕ, (u * (t ^ 2 + u ^ 2)) ^ 2 ≠ x ^ 4 + n) →
    ∃ x y t h r s : ℕ, y + h = t ^ 2 ∧ h < 2 * t ∧ r ≤ s ∧
      r + s = 2 * (t * y) ∧ r * s = x ^ 4 + n + h * y ^ 2

/-- Witnesses for the first hundred inputs, checked by kernel reduction. -/
lemma initial (n : ℕ) (hn : 0 < n) (hu : n ≤ 100) :
    ∃ x y z : ℕ, y ^ 3 = x ^ 4 + z ^ 2 + n := by
  interval_cases n
  · exact ⟨0, 1, 0, by decide⟩
  · exact ⟨0, 3, 5, by decide⟩
  · exact ⟨1, 2, 2, by decide⟩
  · exact ⟨0, 2, 2, by decide⟩
  · exact ⟨4, 13, 44, by decide⟩
  · exact ⟨1, 2, 1, by decide⟩
  · exact ⟨0, 2, 1, by decide⟩
  · exact ⟨0, 2, 0, by decide⟩
  · exact ⟨2, 5, 10, by decide⟩
  · exact ⟨1, 3, 4, by decide⟩
  · exact ⟨0, 3, 4, by decide⟩
  · exact ⟨2, 4, 6, by decide⟩
  · exact ⟨7, 15, 31, by decide⟩
  · exact ⟨1, 4, 7, by decide⟩
  · exact ⟨0, 4, 7, by decide⟩
  · exact ⟨10, 33, 161, by decide⟩
  · exact ⟨1, 3, 3, by decide⟩
  · exact ⟨0, 3, 3, by decide⟩
  · exact ⟨3, 5, 5, by decide⟩
  · exact ⟨0, 6, 14, by decide⟩
  · exact ⟨11, 31, 123, by decide⟩
  · exact ⟨1, 3, 2, by decide⟩
  · exact ⟨0, 3, 2, by decide⟩
  · exact ⟨1, 5, 10, by decide⟩
  · exact ⟨1, 3, 1, by decide⟩
  · exact ⟨0, 3, 1, by decide⟩
  · exact ⟨0, 3, 0, by decide⟩
  · exact ⟨0, 4, 6, by decide⟩
  · exact ⟨2, 21, 96, by decide⟩
  · exact ⟨5, 11, 26, by decide⟩
  · exact ⟨2, 6, 13, by decide⟩
  · exact ⟨2, 4, 4, by decide⟩
  · exact ⟨4, 17, 68, by decide⟩
  · exact ⟨1, 11, 36, by decide⟩
  · exact ⟨3, 5, 3, by decide⟩
  · exact ⟨4, 98, 970, by decide⟩
  · exact ⟨3, 7, 15, by decide⟩
  · exact ⟨1, 4, 5, by decide⟩
  · exact ⟨0, 4, 5, by decide⟩
  · exact ⟨3, 5, 2, by decide⟩
  · exact ⟨39, 147, 929, by decide⟩
  · exact ⟨4, 19, 81, by decide⟩
  · exact ⟨1, 5, 9, by decide⟩
  · exact ⟨2, 4, 2, by decide⟩
  · exact ⟨2, 5, 8, by decide⟩
  · exact ⟨1, 6, 13, by decide⟩
  · exact ⟨1, 4, 4, by decide⟩
  · exact ⟨0, 4, 4, by decide⟩
  · exact ⟨0, 65, 524, by decide⟩
  · exact ⟨78, 1011, 31565, by decide⟩
  · exact ⟨4, 7, 6, by decide⟩
  · exact ⟨1, 9, 26, by decide⟩
  · exact ⟨1, 7, 17, by decide⟩
  · exact ⟨1, 4, 3, by decide⟩
  · exact ⟨0, 4, 3, by decide⟩
  · exact ⟨2, 6, 12, by decide⟩
  · exact ⟨17, 59, 349, by decide⟩
  · exact ⟨3, 47, 322, by decide⟩
  · exact ⟨1, 4, 2, by decide⟩
  · exact ⟨0, 4, 2, by decide⟩
  · exact ⟨0, 5, 8, by decide⟩
  · exact ⟨1, 4, 1, by decide⟩
  · exact ⟨0, 4, 1, by decide⟩
  · exact ⟨0, 4, 0, by decide⟩
  · exact ⟨2, 13, 46, by decide⟩
  · exact ⟨3, 7, 14, by decide⟩
  · exact ⟨7, 18, 58, by decide⟩
  · exact ⟨5, 9, 6, by decide⟩
  · exact ⟨3, 175, 2315, by decide⟩
  · exact ⟨1, 8, 21, by decide⟩
  · exact ⟨1, 6, 12, by decide⟩
  · exact ⟨0, 6, 12, by decide⟩
  · exact ⟨2, 5, 6, by decide⟩
  · exact ⟨7, 15, 30, by decide⟩
  · exact ⟨1, 5, 7, by decide⟩
  · exact ⟨0, 5, 7, by decide⟩
  · exact ⟨5, 103, 1045, by decide⟩
  · exact ⟨4, 7, 3, by decide⟩
  · exact ⟨2, 6, 11, by decide⟩
  · exact ⟨1, 13, 46, by decide⟩
  · exact ⟨5, 11, 25, by decide⟩
  · exact ⟨1, 27, 140, by decide⟩
  · exact ⟨4, 7, 2, by decide⟩
  · exact ⟨2, 5, 5, by decide⟩
  · exact ⟨77, 375, 4193, by decide⟩
  · exact ⟨3, 6, 7, by decide⟩
  · exact ⟨0, 7, 16, by decide⟩
  · exact ⟨1, 5, 6, by decide⟩
  · exact ⟨0, 5, 6, by decide⟩
  · exact ⟨2, 11, 35, by decide⟩
  · exact ⟨3, 13, 45, by decide⟩
  · exact ⟨4, 13, 43, by decide⟩
  · exact ⟨2, 5, 4, by decide⟩
  · exact ⟨1, 6, 11, by decide⟩
  · exact ⟨0, 6, 11, by decide⟩
  · exact ⟨2, 8, 20, by decide⟩
  · exact ⟨80, 413, 5430, by decide⟩
  · exact ⟨52, 379, 6865, by decide⟩
  · exact ⟨1, 5, 5, by decide⟩
  · exact ⟨0, 5, 5, by decide⟩

lemma from_pair (n x y t h r s : ℕ) (ht : y + h = t ^ 2)
    (hrs : r ≤ s) (hs : r + s = 2 * (t * y))
    (hp : r * s = x ^ 4 + n + h * y ^ 2) :
    ∃ x y z : ℕ, y ^ 3 = x ^ 4 + z ^ 2 + n := by
  let z := t * y - r
  have ha : z + r = t * y := by dsimp [z]; omega
  have hb : s = (z + r) + z := by omega
  refine ⟨x, y, z, ?_⟩
  suffices he : y ^ 3 + h * y ^ 2 = x ^ 4 + z ^ 2 + n + h * y ^ 2 from Nat.add_right_cancel he
  calc
    y ^ 3 + h * y ^ 2 = (y + h) * y ^ 2 := by ring
    _ = (t * y) ^ 2 := by rw [ht]; ring
    _ = r * s + z ^ 2 := by rw [hb, ← ha]; ring
    _ = x ^ 4 + z ^ 2 + n + h * y ^ 2 := by rw [hp]; ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a266004.main := by
  intro evenInput oddInput n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 100
    · exact initial n hn hsmall
    by_cases hfree : ∀ m : ℕ, 1 < m → ¬ m ^ 12 ∣ n
    · by_cases hf : ∀ u t x : ℕ, (u * (t ^ 2 + u ^ 2)) ^ 2 ≠ x ^ 4 + n
      · have pair : ∃ x y t h r s : ℕ, y + h = t ^ 2 ∧ h < 2 * t ∧ r ≤ s ∧
            r + s = 2 * (t * y) ∧ r * s = x ^ 4 + n + h * y ^ 2 := by
          rcases Nat.mod_two_eq_zero_or_one n with he | ho
          · exact evenInput n (by omega) he hfree hf
          · exact oddInput n (by omega) ho hfree hf
        obtain ⟨x, y, t, h, r, s, ht, _, hrs, hs, hp⟩ := pair
        exact from_pair n x y t h r s ht hrs hs hp
      push Not at hf
      obtain ⟨u, t, x, he⟩ := hf
      refine ⟨x, t ^ 2 + u ^ 2, t * (t ^ 2 + u ^ 2), ?_⟩
      rw [add_right_comm, ← he]
      ring
    push Not at hfree
    obtain ⟨m, hm, k, hk⟩ := hfree
    have hkpos : 0 < k := by
      by_contra! h
      rw [show k = 0 by omega, mul_zero] at hk
      omega
    have hklt : k < n := by
      rw [hk]
      exact lt_mul_of_one_lt_left hkpos (Nat.one_lt_pow (by decide) hm)
    obtain ⟨x, y, z, he⟩ := ih k hklt hkpos
    refine ⟨m ^ 3 * x, m ^ 4 * y, m ^ 6 * z, ?_⟩
    rw [mul_pow, he, hk]
    ring

end OMA.R_oeis_a266004_R1
