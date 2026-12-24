import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H2_R3_H2_R1_H1_R1

/-! Choose e = (1 - s) / (2 s), so that s (1 + e) = (1 + s) / 2 < 1, and take
m = ceil ((log q) ^ (1 + e)). Then m b > q for every b > q / (log q) ^ (1 + e), while
C m ^ s is at most 2 C (log q) ^ ((1 + s) / 2), which is below log q once
(log q) ^ ((1 - s) / 2) exceeds 2 C. -/

open Real Filter

namespace OMA.Daily20261221

theorem scales : OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R3_H2_R1_H1_R1.H2 := by
  intro s hs hs1
  set e : ℝ := (1 - s) / (2 * s) with he_def
  have he : 0 < e := div_pos (by linarith) (by linarith)
  have hexp : (1 + e) * s = (1 + s) / 2 := by
    rw [he_def]
    field_simp
    ring
  refine ⟨e, he, ?_⟩
  intro C hC M
  have hL : Tendsto (fun q : ℕ => Real.log (q : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := hL.eventually_ge_atTop (max 1 (M : ℝ))
  have h2 := ((tendsto_rpow_atTop (by linarith : (0 : ℝ) < (1 - s) / 2)).comp hL).eventually_gt_atTop
    (2 * C)
  filter_upwards [h1, h2] with q hq1 hq2
  have hq2' : 2 * C < Real.log (q : ℝ) ^ ((1 - s) / 2) := hq2
  set L : ℝ := Real.log (q : ℝ) with hL_def
  have L1 : 1 ≤ L := le_trans (le_max_left _ _) hq1
  have LM : (M : ℝ) ≤ L := le_trans (le_max_right _ _) hq1
  have L0 : 0 < L := by linarith
  set x : ℝ := L ^ (1 + e) with hx_def
  have hx : L ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le L1 (by linarith : (1 : ℝ) ≤ 1 + e)
    rwa [Real.rpow_one] at this
  have x1 : 1 ≤ x := le_trans L1 hx
  have x0 : 0 < x := by linarith
  have hceil_lo : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  have hceil_hi : (⌈x⌉₊ : ℝ) ≤ 2 * x := by
    have := Nat.ceil_lt_add_one x0.le
    linarith
  refine ⟨⌈x⌉₊, ?_, ?_, ?_⟩
  · have : (M : ℝ) ≤ (⌈x⌉₊ : ℝ) := le_trans LM (le_trans hx hceil_lo)
    exact_mod_cast this
  · have hm0 : (0 : ℝ) ≤ (⌈x⌉₊ : ℝ) := Nat.cast_nonneg _
    have hpow1 : (⌈x⌉₊ : ℝ) ^ s ≤ (2 * x) ^ s := Real.rpow_le_rpow hm0 hceil_hi hs.le
    have hpow2 : (2 * x) ^ s = (2 : ℝ) ^ s * x ^ s := Real.mul_rpow (by norm_num) x0.le
    have hpow3 : x ^ s = L ^ ((1 + s) / 2) := by
      rw [hx_def, ← Real.rpow_mul L0.le, hexp]
    have h2s : (2 : ℝ) ^ s ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hs1.le
      rwa [Real.rpow_one] at this
    have hLs : 0 < L ^ ((1 + s) / 2) := Real.rpow_pos_of_pos L0 _
    have hsplit : L = L ^ ((1 - s) / 2) * L ^ ((1 + s) / 2) := by
      rw [← Real.rpow_add L0]
      have : (1 - s) / 2 + (1 + s) / 2 = 1 := by ring
      rw [this, Real.rpow_one]
    have hmain : 2 * C * L ^ ((1 + s) / 2) < L := by
      have hmul := mul_lt_mul_of_pos_right hq2' hLs
      linarith [hmul, hsplit]
    have hbound : (⌈x⌉₊ : ℝ) ^ s ≤ 2 * L ^ ((1 + s) / 2) := by
      calc (⌈x⌉₊ : ℝ) ^ s ≤ (2 : ℝ) ^ s * x ^ s := hpow2 ▸ hpow1
        _ = (2 : ℝ) ^ s * L ^ ((1 + s) / 2) := by rw [hpow3]
        _ ≤ 2 * L ^ ((1 + s) / 2) := mul_le_mul_of_nonneg_right h2s hLs.le
    calc C * (⌈x⌉₊ : ℝ) ^ s ≤ C * (2 * L ^ ((1 + s) / 2)) :=
          mul_le_mul_of_nonneg_left hbound hC.le
      _ = 2 * C * L ^ ((1 + s) / 2) := by ring
      _ < L := hmain
  · intro b hb
    have hb' : (q : ℝ) / x < (b : ℝ) := hb
    have hqx : (q : ℝ) < (b : ℝ) * x := by
      rw [div_lt_iff₀ x0] at hb'
      exact hb'
    have hb0 : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
    have : (q : ℝ) < ((⌈x⌉₊ * b : ℕ) : ℝ) := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hceil_lo hb0]
    have : q < ⌈x⌉₊ * b := by exact_mod_cast this
    omega

end OMA.Daily20261221

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H2_R3_H2_R1_H1_R1.H2 :=
  OMA.Daily20261221.scales
