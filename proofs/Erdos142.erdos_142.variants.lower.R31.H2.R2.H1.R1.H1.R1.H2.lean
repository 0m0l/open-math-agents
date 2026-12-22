import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1_H1_R1

open Filter
open scoped Topology Real

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R2_H1_R1_H1_R1.H2 := by
  intro c ε hc hε
  set k : ℕ := ⌈(3 : ℝ) / ε⌉₊
  have hk_ge : (3 : ℝ) ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp (Nat.le_ceil _)
  have htend_u : Tendsto (fun x : ℝ => c * x ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).const_mul_atTop hc
  have hlim : Tendsto (fun x : ℝ => (c * x ^ ε) ^ k * Real.exp (-(c * x ^ ε))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp htend_u
  have hck_pos : 0 < c ^ k := pow_pos hc k
  have hlim2 : Tendsto (fun x : ℝ => x ^ ((k : ℝ) * ε) * Real.exp (-c * x ^ ε)) atTop (𝓝 0) := by
    have hscaled : Tendsto (fun x : ℝ => (c ^ k)⁻¹ * ((c * x ^ ε) ^ k * Real.exp (-(c * x ^ ε)))) atTop (𝓝 0) := by
      simpa using hlim.const_mul (c ^ k)⁻¹
    refine hscaled.congr' ?_
    refine eventually_atTop.mpr ⟨1, fun x hx => ?_⟩
    dsimp only
    rw [mul_pow, ← Real.rpow_natCast (x ^ ε) k, ← Real.rpow_mul (by linarith : (0 : ℝ) ≤ x),
      mul_comm ε (k : ℝ), neg_mul]
    field_simp [hck_pos.ne']
  obtain ⟨X, hX⟩ := eventually_atTop.mp (hlim2.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  set X₀ : ℝ := max X 1
  refine ⟨max 8 ((X₀ + 1) ^ 3), by positivity, fun x hx => ?_⟩
  by_cases hxX : X₀ ≤ x
  · have hxX' : X ≤ x := le_trans (le_max_left _ _) hxX
    have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hxX
    have h1 := (hX x hxX').le
    have hpow : x ^ (3 : ℕ) ≤ x ^ ((k : ℝ) * ε) := by
      rw [← Real.rpow_natCast x 3]
      exact Real.rpow_le_rpow_of_exponent_le hx1 hk_ge
    have hcub : (x + 1) ^ 3 ≤ 8 * x ^ (3 : ℕ) := by
      have : x + 1 ≤ 2 * x := by linarith
      have := pow_le_pow_left₀ (by linarith) this 3
      linarith
    calc Real.exp (-c * x ^ ε) * (x + 1) ^ 3
        ≤ Real.exp (-c * x ^ ε) * (8 * x ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_left hcub (Real.exp_pos _).le
      _ = 8 * (x ^ (3 : ℕ) * Real.exp (-c * x ^ ε)) := by ring
      _ ≤ 8 * (x ^ ((k : ℝ) * ε) * Real.exp (-c * x ^ ε)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) (by norm_num)
      _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 8 := mul_one 8
      _ ≤ max 8 ((X₀ + 1) ^ 3) := le_max_left _ _
  · push Not at hxX
    have hexp_le1 : Real.exp (-c * x ^ ε) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ x ^ ε := Real.rpow_nonneg hx ε
      nlinarith
    have hcub : (x + 1) ^ 3 ≤ (X₀ + 1) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    calc Real.exp (-c * x ^ ε) * (x + 1) ^ 3
        ≤ 1 * (X₀ + 1) ^ 3 := mul_le_mul hexp_le1 hcub (by positivity) (by norm_num)
      _ = (X₀ + 1) ^ 3 := one_mul _
      _ ≤ max 8 ((X₀ + 1) ^ 3) := le_max_right _ _
