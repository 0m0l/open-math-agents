import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R1

open Filter
open scoped Topology Real

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R1_H1_R1.H2 := by
  intro c ε hc hε
  set k : ℕ := ⌈(4 : ℝ) / ε⌉₊
  have hk_ge : (4 : ℝ) ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp (Nat.le_ceil _)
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
  have hsum_inv : Summable (fun j : ℕ => 4 / ((j : ℝ) ^ 2)) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left 4 |>.congr fun j => by ring
  refine Summable.of_nonneg_of_le (fun j => by positivity) ?_ (hsum_inv.add (summable_of_ne_finset_zero (s := Finset.range (max ⌈X⌉₊ 1)) (f := fun j => if j < max ⌈X⌉₊ 1 then ((j : ℝ) + 1) ^ 2 * Real.exp (-c * (j : ℝ) ^ ε) else 0) (fun j hj => if_neg (by simpa using hj))))
  intro j
  by_cases hj : j < max ⌈X⌉₊ 1
  · rw [if_pos hj]
    have h1 : (0 : ℝ) ≤ 4 / ((j : ℝ) ^ 2) := by positivity
    linarith
  · rw [if_neg hj, add_zero]
    push Not at hj
    have hjX : X ≤ (j : ℝ) := le_trans (Nat.le_ceil X) (by exact_mod_cast le_trans (le_max_left _ _) hj)
    have hj1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith
    have hbound : (j : ℝ) ^ (4 : ℕ) * Real.exp (-c * (j : ℝ) ^ ε) ≤ 1 := by
      have h1 := (hX (j : ℝ) hjX).le
      have hpow : (j : ℝ) ^ (4 : ℕ) ≤ (j : ℝ) ^ ((k : ℝ) * ε) := by
        rw [← Real.rpow_natCast (j : ℝ) 4]
        exact Real.rpow_le_rpow_of_exponent_le hj1 hk_ge
      exact le_trans (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) h1
    have hsq : ((j : ℝ) + 1) ^ 2 ≤ 4 * (j : ℝ) ^ 2 := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    calc ((j : ℝ) + 1) ^ 2 * Real.exp (-c * (j : ℝ) ^ ε) * (j : ℝ) ^ 2
        ≤ (4 * (j : ℝ) ^ 2) * Real.exp (-c * (j : ℝ) ^ ε) * (j : ℝ) ^ 2 := by
          gcongr
      _ = 4 * ((j : ℝ) ^ (4 : ℕ) * Real.exp (-c * (j : ℝ) ^ ε)) := by ring
      _ ≤ 4 * 1 := mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ = 4 := mul_one 4
