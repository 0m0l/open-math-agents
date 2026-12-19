import OMAStatements.S_mo_369225

open MeasureTheory Filter Topology OMA.S_mo_369225

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369225.main) := by
  rintro ⟨p, hp, Φ, hΦ⟩
  have hμ : μ Set.univ = 1 := by
    simp [μ, Real.volume_Icc]
  let _ : IsFiniteMeasure μ := ⟨by simp [hμ]⟩
  let oneMem : MemLp (fun _ : ℝ => (1 : ℝ)) p μ := memLp_const 1
  let e : Lp ℝ p μ := oneMem.toLp (fun _ => 1)
  have he : ∀ᵐ x ∂μ, e x = 1 := oneMem.coeFn_toLp
  have hzero : ∀ᵐ x ∂μ, (0 : Lp ℝ p μ) x = 0 := Lp.coeFn_zero ℝ p μ
  have he_ne : e ≠ 0 := by
    intro h
    have hFalse : ∀ᵐ x : ℝ ∂μ, False := by
      filter_upwards [he, hzero] with x hx hzx
      rw [h, hzx] at hx
      exact zero_ne_one hx
    simpa [hμ] using ae_iff.mp hFalse
  have hΦzero : (0 : Lp ℝ p μ) = Φ e := by
    apply hΦ (fun _ => e) (fun _ => 0) e 0
    · refine ⟨max ‖e‖ 1, fun _ => ⟨le_max_left _ _, ?_⟩⟩
      filter_upwards [he] with x hx
      simp [hx]
    · intro n
      filter_upwards [he, hzero] with x hx hzx
      calc
        (0 : Lp ℝ p μ) x = 0 := hzx
        _ = e x * Real.sign (e x - 1) := by rw [hx, sub_self, Real.sign_zero, mul_zero]
    · intro φ
      exact tendsto_const_nhds
    · intro φ
      exact tendsto_const_nhds
  let d (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)
  let u (n : ℕ) : Lp ℝ p μ := d n • e
  have hd_pos (n : ℕ) : 1 < d n := by
    dsimp [d]
    exact lt_add_of_pos_right _ (by positivity)
  have hd_le (n : ℕ) : d n ≤ 2 := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hdiv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    dsimp [d]
    linarith
  have hu (n : ℕ) : ∀ᵐ x ∂μ, u n x = d n := by
    filter_upwards [Lp.coeFn_smul (d n) e, he] with x hx hex
    simpa [hex, smul_eq_mul] using hx
  have hlim : Tendsto u atTop (𝓝 e) := by
    have hd : Tendsto d atTop (𝓝 (1 : ℝ)) := by
      simpa [d] using tendsto_const_nhds.add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) :
          Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0))
    simpa only [u, one_smul] using hd.smul
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => e) atTop (𝓝 e))
  have hweak : WeakTendsto u e := fun φ => (φ.continuous.tendsto e).comp hlim
  have hΦone : e = Φ e := by
    apply hΦ u u e e
    · refine ⟨max (2 * ‖e‖) 2, fun n => ⟨?_, ?_⟩⟩
      · have hnonneg : 0 ≤ d n := le_trans zero_le_one (hd_pos n).le
        rw [show u n = d n • e from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
        exact (mul_le_mul_of_nonneg_right (hd_le n) (norm_nonneg _)).trans (le_max_left _ _)
      · filter_upwards [hu n] with x hx
        rw [hx, abs_of_pos (zero_lt_one.trans (hd_pos n))]
        exact (hd_le n).trans (le_max_right _ _)
    · intro n
      filter_upwards [hu n] with x hx
      rw [hx, Real.sign_of_pos (sub_pos.mpr (hd_pos n)), mul_one]
    · exact hweak
    · exact hweak
  exact he_ne (hΦone.trans hΦzero.symm)
