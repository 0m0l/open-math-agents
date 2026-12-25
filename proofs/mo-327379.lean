import OMAStatements.S_mo_327379

open OMA.S_mo_327379
open Filter

theorem OMA.solution : type_of% @OMA.S_mo_327379.main := by
  classical
  intro X Y Z W _ _ _ _ _ _ _ _ τ J D henergy hcompact hcompat
  have ehrling : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ x : X, ‖τ x‖ ≤ ε * ‖x‖ + c * ‖J x‖ := by
    intro ε hε
    by_contra h
    have bad (n : ℕ) : ∃ x : X, ε * ‖x‖ + ((n : ℝ) + 1) * ‖J x‖ < ‖τ x‖ := by
      by_contra! bound
      exact h ⟨(n : ℝ) + 1, by positivity, bound⟩
    choose x hx using bad
    have hxpos (n : ℕ) : 0 < ‖x n‖ := by
      by_contra! hn
      have hz : ‖x n‖ = 0 := le_antisymm hn (norm_nonneg _)
      have ht := τ.le_opNorm (x n)
      have hj : 0 ≤ ((n : ℝ) + 1) * ‖J (x n)‖ := by positivity
      rw [hz, mul_zero] at ht
      have hb := hx n
      rw [hz, mul_zero, zero_add] at hb
      exact (not_lt_of_ge (ht.trans hj)) hb
    let u (n : ℕ) : X := ‖x n‖⁻¹ • x n
    have hu (n : ℕ) : ‖u n‖ = 1 := by
      exact (norm_smul_of_nonneg (inv_nonneg.mpr (hxpos n).le) (x n)).trans
        (inv_mul_cancel₀ (hxpos n).ne')
    have hub (n : ℕ) : ‖u n‖ ≤ 1 := (hu n).le
    have hscaled (n : ℕ) : ε + ((n : ℝ) + 1) * ‖J (u n)‖ < ‖τ (u n)‖ := by
      calc
        ε + ((n : ℝ) + 1) * ‖J (u n)‖ =
            ε * ‖u n‖ + ((n : ℝ) + 1) * ‖J (u n)‖ := by rw [hu n, mul_one]
        _ < ‖τ (u n)‖ := by
          simp only [u, map_smul, norm_smul_of_nonneg (inv_nonneg.mpr (hxpos n).le)]
          calc
            _ = ‖x n‖⁻¹ * (ε * ‖x n‖ + ((n : ℝ) + 1) * ‖J (x n)‖) := by ring
            _ < _ := mul_lt_mul_of_pos_left (hx n) (inv_pos.mpr (hxpos n))
    have hJ : Tendsto (fun n => J (u n)) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨N, hN⟩ := exists_nat_gt (‖τ‖ / δ)
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_zero_right]
      have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hlarge : ‖τ‖ < δ * ((n : ℝ) + 1) := by
        have hmul := (div_lt_iff₀ hδ).mp hN
        nlinarith only [hmul, mul_nonneg hδ.le (sub_nonneg.mpr hcast), hδ]
      have hsmall : ((n : ℝ) + 1) * ‖J (u n)‖ < ‖τ‖ := by
        have hc := (hscaled n).trans_le (τ.unit_le_opNorm (u n) (hub n))
        linarith
      apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ (n : ℝ) + 1)
      simpa only [mul_comm δ] using hsmall.trans hlarge
    obtain ⟨φ, y, hφ, hτ⟩ := hcompact u hub
    have hy := hcompat (fun n => u (φ n)) y (fun n => hub (φ n)) (hJ.comp hφ.tendsto_atTop) hτ
    rw [hy, Metric.tendsto_atTop] at hτ
    obtain ⟨N, hN⟩ := hτ ε hε
    have ht := hN N le_rfl
    rw [dist_zero_right] at ht
    have hj : 0 ≤ ((φ N : ℝ) + 1) * ‖J (u (φ N))‖ := by positivity
    linarith only [ht, hscaled (φ N), hj]
  refine ⟨ehrling, ?_⟩
  intro C hC
  let e : ℝ := 1 / (2 * C + 2)
  have hd : 0 < 2 * C + 2 := by positivity
  have he : 0 < e := by dsimp [e]; positivity
  have he₁ : e ≤ 1 := (div_le_one₀ hd).2 (by linarith)
  have he₂ : 2 * C * e ≤ 1 := by
    have hdiv : (2 * C) / (2 * C + 2) ≤ 1 := (div_le_one₀ hd).2 (by linarith)
    simpa only [e, mul_one_div] using hdiv
  have hcoef : 2 * C * e ^ 2 ≤ 1 := by
    calc
      _ = (2 * C * e) * e := by ring
      _ ≤ 1 * 1 := mul_le_mul he₂ he₁ he.le zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨c, hc, hbound⟩ := ehrling e he
  refine ⟨1 + 2 * C * c ^ 2, by positivity, fun x => ?_⟩
  have hsquare := pow_le_pow_left₀ (norm_nonneg _) (hbound x) 2
  have hsum : (e * ‖x‖ + c * ‖J x‖) ^ 2 ≤
      2 * (e * ‖x‖) ^ 2 + 2 * (c * ‖J x‖) ^ 2 := by
    nlinarith only [sq_nonneg (e * ‖x‖ - c * ‖J x‖)]
  calc
    C * ‖τ x‖ ^ 2 - ‖D x‖ ^ 2 ≤
        (2 * C * e ^ 2) * ‖x‖ ^ 2 + (2 * C * c ^ 2) * ‖J x‖ ^ 2 - ‖D x‖ ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_left (hsquare.trans hsum) hC.le]
    _ ≤ (1 + 2 * C * c ^ 2) * ‖J x‖ ^ 2 := by
      nlinarith only [henergy x, mul_le_mul_of_nonneg_right hcoef (sq_nonneg ‖x‖)]
