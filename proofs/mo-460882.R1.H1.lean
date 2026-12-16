import OMAReductions.R_mo_460882_R1

-- Step mo-460882.R1.H1: hypothesis H1 of reduction mo-460882.R1
-- Credit: @scipher888

open MeasureTheory Metric Filter Topology OMA.S_mo_460882

theorem OMA.solution : OMA.R_mo_460882_R1.H1 := by
  intro X hX R t hR ht ht'
  rcases hX with ⟨hXmeas, hXdens⟩
  have hdim : Module.finrank ℝ P2 = 2 := finrank_euclideanSpace_fin
  have hv1_pos : (0 : ℝ) < volume.real (ball (0 : P2) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos volume (0 : P2) one_pos).ne'
      measure_ball_lt_top.ne
  have hv_ball : ∀ ρ : ℝ, 0 < ρ →
      volume.real (ball (0 : P2) ρ) = ρ ^ 2 * volume.real (ball (0 : P2) 1) := by
    intro ρ hρ
    rw [measureReal_def, measureReal_def, Measure.addHaar_ball volume (0 : P2) hρ.le, hdim,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg ρ)]
  let s : ℝ := (t + 1 / 2) / 2
  have hts : t < s := by dsimp [s]; linarith
  have hs12 : s < 1 / 2 := by dsimp [s]; linarith
  have hlim_ratio : Tendsto (fun r : ℝ => t * (1 + R / r) ^ 2) atTop (𝓝 t) := by
    have h0 : Tendsto (fun r : ℝ => R / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h1 : Tendsto (fun r : ℝ => 1 + R / r) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add h0
    have h2 : Tendsto (fun r : ℝ => t * (1 + R / r) ^ 2) atTop (𝓝 (t * (1 + 0) ^ 2)) :=
      tendsto_const_nhds.mul (h1.pow 2)
    simpa using h2
  have hev1 : ∀ᶠ r : ℝ in atTop, 0 < r := eventually_gt_atTop 0
  have hev2 : ∀ᶠ r : ℝ in atTop, t * (1 + R / r) ^ 2 < s :=
    hlim_ratio.eventually (gt_mem_nhds hts)
  have hev3 : ∀ᶠ r : ℝ in atTop,
      s < (volume (X ∩ ball (0 : P2) r)).toReal / (volume (ball (0 : P2) r)).toReal :=
    hXdens.eventually (lt_mem_nhds hs12)
  obtain ⟨r, hr_pos, hr_ratio, hr_dens⟩ := (hev1.and (hev2.and hev3)).exists
  have hvr_pos : 0 < volume.real (ball (0 : P2) r) := by
    rw [hv_ball r hr_pos]
    positivity
  have hvrR : volume.real (ball (0 : P2) (r + R)) =
      (1 + R / r) ^ 2 * volume.real (ball (0 : P2) r) := by
    rw [hv_ball (r + R) (by linarith), hv_ball r hr_pos]
    have hr0 : r ≠ 0 := hr_pos.ne'
    field_simp
  have hlt_A : t * volume.real (ball (0 : P2) (r + R)) < volume.real (X ∩ ball (0 : P2) r) := by
    have h1 : s * volume.real (ball (0 : P2) r) < volume.real (X ∩ ball (0 : P2) r) := by
      rw [measureReal_def] at hvr_pos
      rw [measureReal_def, measureReal_def]
      exact (lt_div_iff₀ hvr_pos).mp hr_dens
    have h2 : t * volume.real (ball (0 : P2) (r + R)) < s * volume.real (ball (0 : P2) r) := by
      rw [hvrR, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hr_ratio hvr_pos
    linarith
  set A : Set P2 := X ∩ ball (0 : P2) r
  have hAmeas : MeasurableSet A := hXmeas.inter measurableSet_ball
  have hAfin : volume A ≠ ⊤ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono Set.inter_subset_right)
  set δ : ℝ := volume.real A - t * volume.real (ball (0 : P2) (r + R))
  have hδ_pos : 0 < δ := sub_pos.mpr hlt_A
  obtain ⟨C, hCA, hCcomp, hCdiff⟩ :=
    hAmeas.exists_isCompact_sdiff_lt hAfin (ENNReal.ofReal_pos.mpr hδ_pos).ne'
  refine ⟨r, C, hCcomp, hCA, ?_⟩
  have hCfin : volume C ≠ ⊤ := ne_top_of_le_ne_top hAfin (measure_mono hCA)
  have hdiff_fin : volume (A \ C) ≠ ⊤ := ne_top_of_le_ne_top hAfin (measure_mono Set.sdiff_subset)
  have hA_eq : volume.real A = volume.real C + volume.real (A \ C) := by
    have hvol : volume C + volume (A \ C) = volume A := by
      simpa [Set.inter_eq_right.mpr hCA] using measure_inter_add_sdiff A hCcomp.measurableSet
    rw [measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add hCfin hdiff_fin, hvol]
  have hdiff_lt : volume.real (A \ C) < δ := by
    rw [measureReal_def]
    exact (ENNReal.toReal_lt_toReal hdiff_fin ENNReal.ofReal_ne_top).mpr hCdiff |>.trans_eq
      (ENNReal.toReal_ofReal hδ_pos.le)
  linarith
