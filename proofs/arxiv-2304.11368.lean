import OMAStatements.S_arxiv_2304_11368
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_11368.main := by
  intro k σ β hσ hβ
  have hσ0 : 0 < σ := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hK0 : 0 < 2 * σ / β := by positivity
  refine ⟨2 ^ σ * (max 1 (2 * σ / β)) ^ σ, by positivity, ?_⟩
  intro m ε hm hε hε2 i ρ x hi hρ0 hρσ hx
  simp only [OMA.S_arxiv_2304_11368.fineNode, Set.mem_Icc] at hx ⊢
  push_cast at hε2 hx ⊢
  have hM2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hiM : (i : ℝ) + 2 ≤ m := by exact_mod_cast hi
  have hM0 : (0 : ℝ) < m := by linarith
  have hε1 : ε ≤ 1 / 4 := by
    have : (2 * (m : ℝ))⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      linarith
    linarith
  set u := 1 - (1 - ε) * ((i : ℝ) + 1) / m with hu
  set w := 1 - (1 - ε) * (i : ℝ) / m with hw
  have hwu : w = u + (1 - ε) / m := by
    rw [hu, hw]
    ring
  have hu1 : 1 / (m : ℝ) ≤ u := by
    rw [hu, div_le_iff₀ hM0, sub_mul, div_mul_cancel₀ _ hM0.ne']
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    nlinarith
  have hupos : 0 < u := lt_of_lt_of_le (by positivity) hu1
  have hule : u ≤ 1 := by
    rw [hu]
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have : 0 ≤ (1 - ε) * ((i : ℝ) + 1) / m := by
      apply div_nonneg _ hM0.le
      apply mul_nonneg <;> linarith
    linarith
  have hw2 : w ≤ 2 * u := by
    have : (1 - ε) / (m : ℝ) ≤ 1 / m := by
      apply div_le_div_of_nonneg_right _ hM0.le
      linarith
    rw [hwu]
    linarith
  have hwpos : 0 < w := by
    rw [hwu]
    have : 0 ≤ (1 - ε) / (m : ℝ) := div_nonneg (by linarith) hM0.le
    linarith
  set q := ε * (2 * (m : ℝ))⁻¹ with hq
  have hq0 : 0 < q := by positivity
  set D := -(σ * ε / β) * Real.log u - -(σ * ε / β) * Real.log w with hDdef
  have hD : D ≤ (2 * σ / β) * q / u := by
    have e1 : D = (σ * ε / β) * Real.log (w / u) := by
      rw [hDdef, Real.log_div hwpos.ne' hupos.ne']
      ring
    have hl := Real.log_le_sub_one_of_pos (div_pos hwpos hupos)
    rw [e1]
    calc (σ * ε / β) * Real.log (w / u) ≤ (σ * ε / β) * (w / u - 1) :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (σ * ε / β) * ((1 - ε) / m / u) := by
          rw [hwu]
          field_simp
          ring
      _ ≤ (σ * ε / β) * (1 / m / u) := by
          gcongr
          linarith
      _ = (2 * σ / β) * q / u := by
          rw [hq]
          field_simp
  have hD0 : 0 ≤ D := by
    rw [hDdef]
    linarith [hx.1, hx.2]
  have hE : Real.exp (-β * x / ε) ≤ w ^ σ := by
    rw [Real.rpow_def_of_pos hwpos]
    apply Real.exp_le_exp.mpr
    have hx1 : -(σ * ε / β) * Real.log w ≤ x := hx.1
    have h3 : -(σ * ε) * Real.log w ≤ β * x := by
      have := mul_le_mul_of_nonneg_left hx1 hβ.le
      rwa [show β * (-(σ * ε / β) * Real.log w) = -(σ * ε) * Real.log w by field_simp] at this
    rw [div_le_iff₀ hε]
    nlinarith
  have hKmax : (2 * σ / β) ^ ρ ≤ (max 1 (2 * σ / β)) ^ σ := by
    calc (2 * σ / β) ^ ρ ≤ (max 1 (2 * σ / β)) ^ ρ :=
          Real.rpow_le_rpow hK0.le (le_max_right _ _) hρ0
      _ ≤ (max 1 (2 * σ / β)) ^ σ :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hρσ
  have hu_pow : u ^ (σ - ρ) ≤ 1 := Real.rpow_le_one hupos.le hule (by linarith)
  calc D ^ ρ * Real.exp (-β * x / ε)
      ≤ ((2 * σ / β) * q / u) ^ ρ * (2 * u) ^ σ := by
        apply mul_le_mul (Real.rpow_le_rpow hD0 hD hρ0)
          (hE.trans (Real.rpow_le_rpow hwpos.le hw2 hσ0.le)) (Real.exp_pos _).le
          (Real.rpow_nonneg (by positivity) _)
    _ = (2 * σ / β) ^ ρ * q ^ ρ * 2 ^ σ * (u ^ σ / u ^ ρ) := by
        rw [Real.div_rpow (by positivity) hupos.le, Real.mul_rpow hK0.le hq0.le,
          Real.mul_rpow (by norm_num) hupos.le]
        field_simp
    _ = (2 * σ / β) ^ ρ * q ^ ρ * 2 ^ σ * u ^ (σ - ρ) := by
        rw [Real.rpow_sub hupos]
    _ ≤ (max 1 (2 * σ / β)) ^ σ * q ^ ρ * 2 ^ σ * 1 := by
        gcongr
    _ = 2 ^ σ * (max 1 (2 * σ / β)) ^ σ * ε ^ ρ * (2 * (m : ℝ))⁻¹ ^ ρ := by
        rw [hq, Real.mul_rpow hε.le (by positivity)]
        ring
