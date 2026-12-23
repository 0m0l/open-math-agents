import OMAStatements.S_oeis_a301697
import Mathlib

/-!
# A301697: the closed form follows from the generating function

Write the g.f. as `N / D`. Let `f 0 = 1` and `f n = (32 n - 3 A010892 (n - 1) + A049347 (n - 1)) / 6`
for `n ≥ 1`. Comparing coefficients shows `(∑ f n x^n) * D = N`, so `f` is the coefficient
sequence of `N / D`. For large `n` the comparison uses `A (k + 2) = A (k + 1) - A k` for the
period-6 sequence `A010892` and `B (k + 2) = - B (k + 1) - B k` for the period-3 sequence `A049347`.
-/

open PowerSeries

theorem OMA.A301697_rec6 (k : ℕ) : OMA.S_oeis_a301697.A010892 (k + 2) =
    OMA.S_oeis_a301697.A010892 (k + 1) - OMA.S_oeis_a301697.A010892 k := by
  unfold OMA.S_oeis_a301697.A010892
  have h := Nat.mod_lt k (show 0 < 6 by norm_num)
  have h1 : (k + 1) % 6 = (k % 6 + 1) % 6 := by omega
  have h2 : (k + 2) % 6 = (k % 6 + 2) % 6 := by omega
  rw [h1, h2]
  generalize k % 6 = r at h
  interval_cases r <;> simp

theorem OMA.A301697_rec3 (k : ℕ) : OMA.S_oeis_a301697.A049347 (k + 2) =
    - OMA.S_oeis_a301697.A049347 (k + 1) - OMA.S_oeis_a301697.A049347 k := by
  unfold OMA.S_oeis_a301697.A049347
  have h := Nat.mod_lt k (show 0 < 3 by norm_num)
  have h1 : (k + 1) % 3 = (k % 3 + 1) % 3 := by omega
  have h2 : (k + 2) % 3 = (k % 3 + 2) % 3 := by omega
  rw [h1, h2]
  generalize k % 3 = r at h
  interval_cases r <;> simp

/-- The coefficient sequence: the constant term, then the closed form. -/
def OMA.f301697 (n : ℕ) : ℚ :=
  if n = 0 then 1
  else (32 * (n : ℚ) - 3 * (OMA.S_oeis_a301697.A010892 (n - 1) : ℚ)
    + (OMA.S_oeis_a301697.A049347 (n - 1) : ℚ)) / 6

theorem OMA.mk301697 :
    PowerSeries.mk OMA.f301697 *
        (X ^ 6 - 2 * X ^ 5 + 2 * X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 2 * X + 1 : ℚ⟦X⟧) =
      (X ^ 6 + 3 * X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 2 * X ^ 2 + 3 * X + 1 : ℚ⟦X⟧) := by
  have e3 : (3 : ℚ⟦X⟧) = C (3 : ℚ) := (map_ofNat C 3).symm
  have e4 : (4 : ℚ⟦X⟧) = C (4 : ℚ) := (map_ofNat C 4).symm
  have e2 : (2 : ℚ⟦X⟧) = C (2 : ℚ) := (map_ofNat C 2).symm
  have e : PowerSeries.mk OMA.f301697 *
        (X ^ 6 - 2 * X ^ 5 + 2 * X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 2 * X + 1 : ℚ⟦X⟧) =
      PowerSeries.mk OMA.f301697 * X ^ 6 - C (2 : ℚ) * (PowerSeries.mk OMA.f301697 * X ^ 5)
        + C (2 : ℚ) * (PowerSeries.mk OMA.f301697 * X ^ 4)
        - C (2 : ℚ) * (PowerSeries.mk OMA.f301697 * X ^ 3)
        + C (2 : ℚ) * (PowerSeries.mk OMA.f301697 * X ^ 2)
        - C (2 : ℚ) * (PowerSeries.mk OMA.f301697 * X ^ 1)
        + PowerSeries.mk OMA.f301697 := by
    rw [← e2]
    ring
  have eN : (X ^ 6 + 3 * X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 2 * X ^ 2 + 3 * X + 1 : ℚ⟦X⟧) =
      X ^ 6 + C (3 : ℚ) * X ^ 5 + C (2 : ℚ) * X ^ 4 + C (4 : ℚ) * X ^ 3 + C (2 : ℚ) * X ^ 2
        + C (3 : ℚ) * X ^ 1 + 1 := by
    rw [← e2, ← e3, ← e4]
    ring
  rw [e, eN]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mk, coeff_mul_X_pow', coeff_one, coeff_X_pow,
    coeff_C]
  rcases Nat.lt_or_ge n 7 with hn | hn
  · interval_cases n <;>
      simp [OMA.f301697, OMA.S_oeis_a301697.A010892, OMA.S_oeis_a301697.A049347] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
    have := OMA.A301697_rec6 m; have := OMA.A301697_rec6 (m + 1); have := OMA.A301697_rec6 (m + 3)
    have := OMA.A301697_rec6 (m + 4); have := OMA.A301697_rec3 m; have := OMA.A301697_rec3 (m + 1)
    have := OMA.A301697_rec3 (m + 2); have := OMA.A301697_rec3 (m + 3); have := OMA.A301697_rec3 (m + 4)
    simp only [add_assoc, Nat.reduceAdd] at *
    simp [OMA.f301697]
    qify at *
    linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a301697.main := by
  intro n hn
  have hD : constantCoeff
      (X ^ 6 - 2 * X ^ 5 + 2 * X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 2 * X + 1 : ℚ⟦X⟧) ≠ 0 := by simp
  have key : (X ^ 6 + 3 * X ^ 5 + 2 * X ^ 4 + 4 * X ^ 3 + 2 * X ^ 2 + 3 * X + 1 : ℚ⟦X⟧) *
      (X ^ 6 - 2 * X ^ 5 + 2 * X ^ 4 - 2 * X ^ 3 + 2 * X ^ 2 - 2 * X + 1)⁻¹ =
        PowerSeries.mk OMA.f301697 := by
    rw [← OMA.mk301697, mul_assoc, PowerSeries.mul_inv_cancel _ hD, mul_one]
  unfold OMA.S_oeis_a301697.a
  rw [key, coeff_mk, OMA.f301697, if_neg hn.ne']
  ring
