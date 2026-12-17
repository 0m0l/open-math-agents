import OMAReductions.R_Erdos604_erdos_604_variants_average_R1_H2_R1
import Mathlib

/-!
# Step `Erdos604.erdos_604.variants.average.R1.H2.R1.H1`

Squaring: `M √(log n) < n` gives `M² log n < n²`, and taking square roots of
`n² ≤ K log n D²` gives `n ≤ √K √(log n) D`. Take the constant `√K`.
-/

theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_average_R1_H2_R1.H1 := by
  rintro ⟨K, N, hK, hN, h⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK0, Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩⟩
  intro A hA M hM hMs
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_trans hN hn)
  have hlog : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hsq : (M : ℝ) ^ 2 * Real.log n < (n : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ (M : ℝ) * Real.sqrt (Real.log n) := by positivity
    have h1 := pow_lt_pow_left₀ hMs h0 (by norm_num : (2 : ℕ) ≠ 0)
    rw [mul_pow, Real.sq_sqrt hlog] at h1
    exact h1
  have hmain := h n hn A hA hM hsq
  set D : ℝ := ((A.sup (distinctDistancesFrom A) : ℕ) : ℝ)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have e : Real.sqrt ((K : ℝ) * Real.log n * D ^ 2) = Real.sqrt K * Real.sqrt (Real.log n) * D := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hD]
  have h2 : Real.sqrt ((n : ℝ) ^ 2) ≤ Real.sqrt ((K : ℝ) * Real.log n * D ^ 2) :=
    Real.sqrt_le_sqrt hmain
  rw [Real.sqrt_sq (by positivity), e] at h2
  exact h2
