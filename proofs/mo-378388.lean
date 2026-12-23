import OMAStatements.S_mo_378388

open MeasureTheory Set Filter

private lemma hilbertTransform_indicator_ge (x : ℝ) (hx : 2 < x) :
    1 / (Real.pi * x) ≤
      OMA.S_mo_378388.hilbertTransform (Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ))) x := by
  let f : ℝ → ℝ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ))
  have hconst : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (∫ t in {t : ℝ | ε < |x - t|}, f t / (x - t)) =
      (∫ t in Set.Icc (-1 : ℝ) 1, (1 : ℝ) / (x - t)) := by
    have hmem : Set.Ioo (0 : ℝ) (x - 1) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Ioo_mem_nhdsGT (by linarith)
    filter_upwards [hmem] with ε hε
    have hsub : Set.Icc (-1 : ℝ) 1 ⊆ {t : ℝ | ε < |x - t|} := by
      intro t ht
      change ε < |x - t|
      rw [abs_of_pos (by linarith [ht.2])]
      linarith [ht.2, hε.2]
    have h1 : ∀ t, f t / (x - t) = (Set.Icc (-1 : ℝ) 1).indicator (fun t => (1 : ℝ) / (x - t)) t := by
      intro t
      by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1 <;> simp [f, ht]
    simp_rw [h1]
    rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub]
  have hlim : Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun ε => ∫ t in {t : ℝ | ε < |x - t|}, f t / (x - t)) =
      ∫ t in Set.Icc (-1 : ℝ) 1, (1 : ℝ) / (x - t) := by
    exact (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm)).limUnder_eq
  unfold OMA.S_mo_378388.hilbertTransform
  change (1 / Real.pi) * Filter.limUnder (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun ε => ∫ t in {t : ℝ | ε < |x - t|}, f t / (x - t)) ≥ 1 / (Real.pi * x)
  rw [hlim]
  have hint1 : IntegrableOn (fun t : ℝ => (1 : ℝ) / (x - t)) (Set.Icc (-1 : ℝ) 1) := by
    refine ContinuousOn.integrableOn_Icc ?_
    intro t ht
    refine ContinuousWithinAt.div continuousWithinAt_const
      (continuousWithinAt_const.sub continuousWithinAt_id) ?_
    linarith [ht.2]
  have hint2 : IntegrableOn (fun _ : ℝ => (1 : ℝ) / (x + 1)) (Set.Icc (-1 : ℝ) 1) :=
    continuousOn_const.integrableOn_Icc
  have hle : ∫ t in Set.Icc (-1 : ℝ) 1, (1 : ℝ) / (x + 1) ≤
      ∫ t in Set.Icc (-1 : ℝ) 1, (1 : ℝ) / (x - t) := by
    refine setIntegral_mono_on hint2 hint1 measurableSet_Icc ?_
    intro t ht
    exact one_div_le_one_div_of_le (by linarith [ht.2]) (by linarith [ht.1])
  have hval : ∫ t in Set.Icc (-1 : ℝ) 1, (1 : ℝ) / (x + 1) = 2 / (x + 1) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
    ring
  rw [hval] at hle
  have h2 : 1 / x ≤ 2 / (x + 1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  have h3 : 1 / x ≤ ∫ t in Set.Icc (-1 : ℝ) 1, (1 : ℝ) / (x - t) := le_trans h2 hle
  have hpi : 0 < Real.pi := Real.pi_pos
  calc 1 / (Real.pi * x) = (1 / Real.pi) * (1 / x) := by ring
    _ ≤ (1 / Real.pi) * ∫ t in Set.Icc (-1 : ℝ) 1, (1 : ℝ) / (x - t) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)

theorem OMA.solution : type_of% @OMA.S_mo_378388.main := by
  intro δ hδ
  let f : ℝ → ℝ := Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ => (1 : ℝ))
  refine ⟨f, ?_, ?_⟩
  · have heq : (fun x : ℝ => (f x) ^ 2 * (1 + x ^ 2) ^ δ) =
        (Set.Icc (-1 : ℝ) 1).indicator (fun x : ℝ => (1 + x ^ 2) ^ δ) := by
      ext x
      by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1 <;> simp [f, hx]
    rw [heq]
    have hcont : Continuous (fun x : ℝ => (1 + x ^ 2) ^ δ) := by
      refine Continuous.rpow_const (by fun_prop) (fun x => Or.inl ?_)
      positivity
    exact hcont.integrableOn_Icc.integrable_indicator measurableSet_Icc
  · intro hint
    have hint_Ioi : IntegrableOn (fun x : ℝ => (OMA.S_mo_378388.hilbertTransform f x) ^ 2 * (1 + x ^ 2) ^ δ)
        (Set.Ioi (2 : ℝ)) := hint.integrableOn
    have hinv_int : IntegrableOn (fun x : ℝ => (1 / Real.pi ^ 2) * x ^ (-1 : ℝ)) (Set.Ioi (2 : ℝ)) := by
      refine hint_Ioi.mono' ?_ ?_
      · exact (measurable_const.mul (measurable_id.pow_const (-1 : ℝ))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have hx2 : 2 < x := hx
        have hH : 1 / (Real.pi * x) ≤ OMA.S_mo_378388.hilbertTransform f x :=
          hilbertTransform_indicator_ge x hx2
        have hH2 : (1 / (Real.pi * x)) ^ 2 ≤ (OMA.S_mo_378388.hilbertTransform f x) ^ 2 := by
          nlinarith [Real.pi_pos, show (0 : ℝ) < 1 / (Real.pi * x) by positivity]
        have hw : x ≤ (1 + x ^ 2) ^ δ := by
          have h1 : (1 : ℝ) ≤ 1 + x ^ 2 := by nlinarith
          have h2 : (1 + x ^ 2) ^ (1 / 2 : ℝ) ≤ (1 + x ^ 2) ^ δ :=
            Real.rpow_le_rpow_of_exponent_le h1 hδ
          have h3 : x ≤ (1 + x ^ 2) ^ (1 / 2 : ℝ) := by
            rw [← Real.sqrt_eq_rpow]
            have hx0 : 0 ≤ x := by linarith
            exact le_trans (le_of_eq (Real.sqrt_sq hx0).symm) (Real.sqrt_le_sqrt (by nlinarith))
          exact le_trans h3 h2
        rw [Real.norm_of_nonneg (by positivity)]
        have hmul : (1 / (Real.pi * x)) ^ 2 * x ≤
            (OMA.S_mo_378388.hilbertTransform f x) ^ 2 * (1 + x ^ 2) ^ δ :=
          mul_le_mul hH2 hw (by linarith) (by positivity)
        have hsimp : (1 / Real.pi ^ 2) * x ^ (-1 : ℝ) = (1 / (Real.pi * x)) ^ 2 * x := by
          rw [Real.rpow_neg_one]
          have hx0 : x ≠ 0 := by linarith
          have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp
        linarith
    have hinv_int2 : IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Set.Ioi (2 : ℝ)) := by
      have h := hinv_int.const_mul (Real.pi ^ 2)
      have heq : (fun x : ℝ => Real.pi ^ 2 * ((1 / Real.pi ^ 2) * x ^ (-1 : ℝ))) =
          (fun x : ℝ => x ^ (-1 : ℝ)) := by
        ext x
        have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
        field_simp
      rwa [heq] at h
    have hnot : ¬ IntegrableOn (fun x : ℝ => x ^ (-1 : ℝ)) (Set.Ioi (2 : ℝ)) := by
      rw [integrableOn_Ioi_rpow_iff (by norm_num : (0 : ℝ) < 2)]
      norm_num
    exact hnot hinv_int2
