import OMAReductions.R_Green66_green_66_R1_H2_R1

-- Step H1 of reduction Green66.green_66.R1.H2.R1 (reductions/Green66.green_66.R1.H2.R1.lean)
-- Credit: @julianibarz

/-! Transfer the natural fourth-power gap bound to real intervals. -/

open Filter

namespace OMA.Green66FourthPower

theorem fourth_root_pow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

end OMA.Green66FourthPower

theorem OMA.solution : OMA.R_Green66_green_66_R1_H2_R1.H1 := by
  intro improve C _ hC
  obtain ⟨B, hB⟩ := eventually_atTop.mp hC
  let k : ℕ := ⌊C⌋₊ + 1
  have hk : C ≤ (k : ℝ) := by
    simpa [k] using (Nat.lt_floor_add_one C).le
  have hweak : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
      ∃ n : ℕ, Green66.IsSumOfTwoSquares n ∧ n ≤ M ∧ (M - n) ^ 4 ≤ k ^ 4 * M := by
    refine ⟨⌊B⌋₊ + 1, fun M hM => ?_⟩
    have hBM : B ≤ (M : ℝ) := (Nat.lt_floor_add_one B).le.trans (by exact_mod_cast hM)
    obtain ⟨n, hn, hlow, hupp⟩ := hB (M : ℝ) hBM
    have hnM : n ≤ M := by exact_mod_cast hupp
    refine ⟨n, hn, hnM, ?_⟩
    have hM₀ : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hroot₀ := Real.rpow_nonneg hM₀ (1 / 4 : ℝ)
    have hgap : (M : ℝ) - (n : ℝ) ≤ (k : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) := by
      have hwidth := mul_le_mul_of_nonneg_right hk hroot₀
      linarith
    have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hupp) hgap 4
    rw [mul_pow, OMA.Green66FourthPower.fourth_root_pow hM₀, ← Nat.cast_sub hnM] at hpow
    exact_mod_cast hpow
  obtain ⟨M₁, hM₁⟩ := improve k (by simp [k]) hweak
  filter_upwards [eventually_ge_atTop (M₁ : ℝ)] with X hX
  have hX₀ : 0 ≤ X := (Nat.cast_nonneg M₁).trans hX
  let M : ℕ := ⌊X⌋₊
  have hMX : (M : ℝ) ≤ X := Nat.floor_le hX₀
  have hXM : X < (M : ℝ) + 1 := Nat.lt_floor_add_one X
  obtain ⟨n, hn, hnM, hgap⟩ := hM₁ M (Nat.le_floor hX)
  have hgap_real :
      (10000 : ℝ) * ((M : ℝ) + 1 - (n : ℝ)) ^ 4 ≤ (M : ℝ) := by
    have hnM' : n ≤ M + 1 := hnM.trans (Nat.le_succ M)
    have hcast : (10000 : ℝ) * (↑(M + 1 - n) : ℝ) ^ 4 ≤ (M : ℝ) := by
      exact_mod_cast hgap
    simpa only [Nat.cast_sub hnM', Nat.cast_add, Nat.cast_one] using hcast
  have hpow : (10 * ((M : ℝ) + 1 - (n : ℝ))) ^ 4 ≤ (X ^ (1 / 4 : ℝ)) ^ 4 := by
    rw [mul_pow, OMA.Green66FourthPower.fourth_root_pow hX₀]
    norm_num
    exact hgap_real.trans hMX
  have hroot := le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0)
    (Real.rpow_nonneg hX₀ (1 / 4 : ℝ)) hpow
  have hn_cast : (n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnM
  exact ⟨n, hn, by linarith, hn_cast.trans hMX⟩
