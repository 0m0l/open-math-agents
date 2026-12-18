import OMAReductions.R_oeis_a104977_R1

open OMA.S_oeis_a104977 PowerSeries

private theorem cf_constantCoeff (m k : ℕ) : constantCoeff (cf m k) = 1 := by
  cases k <;> simp [cf]

private theorem inverse_difference {f g : PowerSeries ℚ}
    (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0) :
    f⁻¹ - g⁻¹ = g⁻¹ * (g - f) * f⁻¹ := by
  symm
  calc
    g⁻¹ * (g - f) * f⁻¹ = (g⁻¹ * g) * f⁻¹ - g⁻¹ * (f * f⁻¹) := by ring
    _ = f⁻¹ - g⁻¹ := by rw [PowerSeries.inv_mul_cancel _ hg, PowerSeries.mul_inv_cancel _ hf, one_mul, mul_one]

/-- One continued-fraction layer raises the order of the difference by one. -/
private theorem cf_difference (n m k : ℕ) (h : n ≤ k) :
    (X : PowerSeries ℚ) ^ (n + 1) ∣ cf m k - cf m n := by
  induction n generalizing m k with
  | zero =>
      rw [pow_one, X_dvd_iff]
      simp [cf_constantCoeff]
  | succ n ih =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      obtain ⟨q, hq⟩ := ih (m + 1) k (by omega)
      refine ⟨-(C (b m) * (cf (m + 1) n)⁻¹ * q * (cf (m + 1) k)⁻¹), ?_⟩
      simp only [cf, add_sub_add_left_eq_sub, ← mul_sub]
      rw [inverse_difference (by simp [cf_constantCoeff]) (by simp [cf_constantCoeff])]
      rw [← neg_sub (cf (m + 1) k) (cf (m + 1) n), hq]
      rw [pow_succ]
      ring

theorem OMA.solution : OMA.R_oeis_a104977_R1.H2 := by
  intro n m k h
  have hz := X_pow_dvd_iff.mp (cf_difference n m k h) n (Nat.lt_succ_self n)
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz)
