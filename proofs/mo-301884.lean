import OMAStatements.S_mo_301884
import Mathlib

private lemma integrableOn_rpow_Ioc_zero_one {α : ℝ} (hα : -1 < α) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ t ^ α) (Set.Ioc 0 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  exact intervalIntegral.intervalIntegrable_rpow' hα

private lemma integrableOn_cpow_Ioc_zero_one {w : ℂ} (hw : -1 < w.re) :
    MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ w) (Set.Ioc 0 1) := by
  have hdom := integrableOn_rpow_Ioc_zero_one hw
  have hmeas : MeasureTheory.AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ w)
      (MeasureTheory.volume.restrict (Set.Ioc 0 1)) := by
    refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc)
    intro t ht
    have hpos : 0 < t := ht.1
    exact (Complex.continuousAt_ofReal_cpow_const t w (Or.inr (ne_of_gt hpos))).continuousWithinAt
  refine hdom.mono' hmeas ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
  rw [Complex.norm_cpow_eq_rpow_re_of_pos ht.1]

private lemma integral_cpow_Ioc_zero_one {w : ℂ} (hw : -1 < w.re) :
    (∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ w) = (w + 1)⁻¹ := by
  have hint := integrableOn_cpow_Ioc_zero_one hw
  have hε : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      (∫ t in Set.Ioc ε 1, (t : ℂ) ^ w) = ((1 : ℂ) - (ε : ℂ) ^ (w + 1)) / (w + 1) := by
    intro ε hε
    rw [← intervalIntegral.integral_of_le (le_of_lt hε.2)]
    have hw_ne : w ≠ -1 := by
      intro h; rw [h] at hw; norm_num at hw
    have hnot : (0 : ℝ) ∉ Set.uIcc ε 1 := by
      rw [Set.uIcc_of_le (le_of_lt hε.2)]
      intro h0; linarith [h0.1, hε.1]
    have hd : ∀ t ∈ Set.uIcc ε 1,
        HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (w + 1) / (w + 1)) ((t : ℂ) ^ w) t := by
      intro t ht
      rw [Set.uIcc_of_le (le_of_lt hε.2)] at ht
      have hpos : 0 < t := lt_of_lt_of_le hε.1 ht.1
      have hw1 : w + 1 ≠ 0 := by intro h; apply hw_ne; linear_combination h
      have hc := hasDerivAt_ofReal_cpow_const (ne_of_gt hpos) hw1
      have hdiv := hc.div_const (w + 1)
      have heq : (w + 1) * (t : ℂ) ^ (w + 1 - 1) / (w + 1) = (t : ℂ) ^ w := by
        rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hw1]
      exact heq ▸ hdiv
    have hci : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ w) (Set.uIcc ε 1) := by
      intro t ht
      rw [Set.uIcc_of_le (le_of_lt hε.2)] at ht
      have hpos : 0 < t := lt_of_lt_of_le hε.1 ht.1
      exact (Complex.continuousAt_ofReal_cpow_const t w (Or.inr (ne_of_gt hpos))).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci.intervalIntegrable]
    simp only [Complex.ofReal_one, Complex.one_cpow, sub_div]
  have htend_lhs : Filter.Tendsto (fun n : ℕ ↦ ∫ t in Set.Ioc ((n + 2 : ℝ)⁻¹) 1, (t : ℂ) ^ w)
      Filter.atTop (nhds (∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ w)) := by
    have heq : ∀ n : ℕ, ∫ t in Set.Ioc ((n + 2 : ℝ)⁻¹) 1, (t : ℂ) ^ w =
        ∫ t in Set.Ioc (0 : ℝ) 1, Set.indicator (Set.Ioc ((n + 2 : ℝ)⁻¹) 1) (fun x : ℝ ↦ (x : ℂ) ^ w) t := by
      intro n
      have hsub : Set.Ioc ((n + 2 : ℝ)⁻¹) 1 ⊆ Set.Ioc (0 : ℝ) 1 :=
        fun t ht ↦ ⟨lt_trans (by positivity) ht.1, ht.2⟩
      rw [MeasureTheory.integral_indicator measurableSet_Ioc,
        MeasureTheory.Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
    simp_rw [heq]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun t : ℝ ↦ ‖(t : ℂ) ^ w‖) ?_ ?_ ?_ ?_
    · intro n
      exact hint.aestronglyMeasurable.indicator measurableSet_Ioc
    · exact hint.norm
    · intro n
      filter_upwards with t
      by_cases ht : t ∈ Set.Ioc ((n + 2 : ℝ)⁻¹) 1
      · simp [ht]
      · simp [ht, norm_nonneg]
    · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
      have hev : ∀ᶠ n : ℕ in Filter.atTop, t ∈ Set.Ioc ((n + 2 : ℝ)⁻¹) 1 := by
        obtain ⟨N, hN⟩ := exists_nat_gt t⁻¹
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ⟨?_, ht.2⟩⟩
        have h1 : t⁻¹ < (n + 2 : ℝ) := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        exact (inv_lt_comm₀ (show (0 : ℝ) < (n : ℝ) + 2 by positivity) ht.1).mpr h1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with n hn
      simp [hn]
  have htend_rhs : Filter.Tendsto (fun n : ℕ ↦ ((1 : ℂ) - (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ (w + 1)) / (w + 1))
      Filter.atTop (nhds ((w + 1)⁻¹)) := by
    have h0 : Filter.Tendsto (fun n : ℕ ↦ (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ (w + 1)) Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm (a := fun n : ℕ ↦ ((n + 2 : ℝ)⁻¹) ^ (w + 1).re) (fun n ↦ ?_) ?_
      · rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
      · have hpos : 0 < (w + 1).re := by simp [Complex.add_re]; linarith
        have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ)⁻¹)) Filter.atTop (nhds 0) := by
          have := tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right Filter.atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
          simpa [Function.comp_def] using this
        have hcont : Filter.Tendsto (fun x : ℝ ↦ x ^ (w + 1).re) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          have := (Real.continuousAt_rpow_const 0 (w + 1).re (Or.inr hpos.le)).tendsto
          rw [Real.zero_rpow (ne_of_gt hpos)] at this
          exact this.mono_left nhdsWithin_le_nhds
        have hin : Filter.Tendsto (fun n : ℕ ↦ ((n + 2 : ℝ)⁻¹)) Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv
            (Filter.Eventually.of_forall fun n ↦ by show 0 < (n + 2 : ℝ)⁻¹; positivity)
        exact hcont.comp hin
    have := ((tendsto_const_nhds (x := (1 : ℂ))).sub h0).div_const (w + 1)
    simpa [one_div] using this
  have hcongr : (fun n : ℕ ↦ ∫ t in Set.Ioc ((n + 2 : ℝ)⁻¹) 1, (t : ℂ) ^ w) =
      (fun n : ℕ ↦ ((1 : ℂ) - (((n + 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ (w + 1)) / (w + 1)) := by
    funext n
    apply hε
    exact ⟨by positivity, by
      rw [inv_lt_one_iff₀]; right; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  rw [hcongr] at htend_lhs
  exact tendsto_nhds_unique htend_lhs htend_rhs

private lemma continuousOn_cpow_Ioi {s : ℂ} :
    MeasureTheory.AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (s - 2))
      (MeasureTheory.volume.restrict (Set.Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro t ht
  exact (Complex.continuousAt_ofReal_cpow_const t (s - 2) (Or.inr (ne_of_gt ht))).continuousWithinAt

theorem OMA.solution : type_of% @OMA.S_mo_301884.main := by
  intro N C lam hlam_inj mu sigmaHi B hlam_mu hlam_hi hmu_hi a0 r ha0_m hr_m hdecomp hr_bd htail
  dsimp only
  set H : ℂ → ℂ := fun s ↦
    (∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 2) * r t) +
    (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s - 2) * a0 t)
  have hint_r : ∀ s : ℂ, 1 - mu < s.re →
      MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 2) * r t) (Set.Ioc 0 1) := by
    intro s hs
    have hdom := (integrableOn_rpow_Ioc_zero_one (show -1 < s.re - 2 + mu by linarith)).const_mul B
    have hmeas : MeasureTheory.AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (s - 2) * r t)
        (MeasureTheory.volume.restrict (Set.Ioc 0 1)) := by
      have hm1 : MeasureTheory.AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (s - 2))
          (MeasureTheory.volume.restrict (Set.Ioc 0 1)) :=
        continuousOn_cpow_Ioi.mono_measure (MeasureTheory.Measure.restrict_mono (fun t ht ↦ ht.1) le_rfl)
      exact hm1.mul hr_m
    refine hdom.mono' hmeas ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
    have hre : (s - 2).re = s.re - 2 := by simp
    rw [hre]
    calc t ^ (s.re - 2) * ‖r t‖ ≤ t ^ (s.re - 2) * (B * t ^ mu) :=
          mul_le_mul_of_nonneg_left (hr_bd t ht) (Real.rpow_nonneg (le_of_lt ht.1) _)
      _ = B * (t ^ (s.re - 2) * t ^ mu) := by ring
      _ = B * t ^ (s.re - 2 + mu) := by rw [← Real.rpow_add ht.1]
  have hint_tail : ∀ s : ℂ, s.re ≤ sigmaHi →
      MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 2) * a0 t) (Set.Ioi 1) := by
    intro s hs
    have hm1 : MeasureTheory.AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (s - 2))
        (MeasureTheory.volume.restrict (Set.Ioi 1)) :=
      continuousOn_cpow_Ioi.mono_measure (MeasureTheory.Measure.restrict_mono (show Set.Ioi (1 : ℝ) ⊆ Set.Ioi 0 from fun _ ht ↦ Set.mem_Ioi.mpr (lt_trans one_pos ht)) le_rfl)
    have hm2 : MeasureTheory.AEStronglyMeasurable a0 (MeasureTheory.volume.restrict (Set.Ioi 1)) :=
      ha0_m.mono_measure (MeasureTheory.Measure.restrict_mono (show Set.Ioi (1 : ℝ) ⊆ Set.Ioi 0 from fun _ ht ↦ Set.mem_Ioi.mpr (lt_trans one_pos ht)) le_rfl)
    refine htail.mono' (hm1.mul hm2) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 ≤ t := le_of_lt ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans one_pos ht)]
    have hre : (s - 2).re = s.re - 2 := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)) (norm_nonneg _)
  have hpart1 : ∀ s : ℂ, 1 - mu < s.re → s.re < sigmaHi → (∀ j : Fin N, 1 - lam j < s.re) →
      MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 2) * a0 t) (Set.Ioi 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 2) * a0 t) =
        (∑ j : Fin N, C j / (s - (1 - (lam j : ℂ)))) + H s ∧
      (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 2) * a0 t) =
        (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * ((t : ℂ)⁻¹ * a0 t)) := by
    intro s hs_mu hs_hi hs_lam
    have hsplit_set : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ht; by_cases h1 : t ≤ 1; exact Or.inl ⟨ht, h1⟩; exact Or.inr (lt_of_not_ge h1)
      · rintro (⟨ht, _⟩ | ht); exact ht; exact lt_trans one_pos ht
    have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
      Set.disjoint_left.mpr fun t ht1 ht2 ↦ not_lt_of_ge ht1.2 ht2
    have hterm_int : ∀ j : Fin N,
        MeasureTheory.IntegrableOn (fun t : ℝ ↦ C j * (t : ℂ) ^ (s - 2 + (lam j : ℂ))) (Set.Ioc 0 1) :=
      fun j ↦ (integrableOn_cpow_Ioc_zero_one (by
        simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofNat]
        linarith [hs_lam j])).const_mul (C j)
    have hsum_int : MeasureTheory.IntegrableOn
        (fun t : ℝ ↦ ∑ j : Fin N, C j * (t : ℂ) ^ (s - 2 + (lam j : ℂ))) (Set.Ioc 0 1) :=
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ hterm_int j
    have hloc_eq : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 2) * a0 t)
        (fun t : ℝ ↦ (∑ j : Fin N, C j * (t : ℂ) ^ (s - 2 + (lam j : ℂ))) + (t : ℂ) ^ (s - 2) * r t)
        (Set.Ioc 0 1) := fun t ht ↦ by
      simp only [hdecomp t ht, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (t : ℂ) ^ (s - 2) * (C j * (t : ℂ) ^ (lam j : ℂ)) =
        C j * ((t : ℂ) ^ (s - 2) * (t : ℂ) ^ (lam j : ℂ)) by ring]
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1))]
    have hIoc_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 2) * a0 t) (Set.Ioc 0 1) :=
      (hsum_int.add (hint_r s hs_mu)).congr_fun hloc_eq.symm measurableSet_Ioc
    have hIoi1_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 2) * a0 t) (Set.Ioi 1) :=
      hint_tail s (le_of_lt hs_hi)
    have hfull_int : MeasureTheory.IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 2) * a0 t) (Set.Ioi 0) := by
      rw [hsplit_set]
      exact hIoc_int.union hIoi1_int
    have hval_eq : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 2) * a0 t) =
        (∑ j : Fin N, C j / (s - (1 - (lam j : ℂ)))) + H s := by
      rw [hsplit_set, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hIoc_int hIoi1_int]
      have hIoc_val : (∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 2) * a0 t) =
          (∑ j : Fin N, C j / (s - (1 - (lam j : ℂ)))) +
          (∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 2) * r t) := by
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hloc_eq,
          MeasureTheory.integral_add hsum_int (hint_r s hs_mu),
          MeasureTheory.integral_finsetSum _ fun j _ ↦ hterm_int j]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [MeasureTheory.integral_const_mul, integral_cpow_Ioc_zero_one (by
          simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofNat]
          linarith [hs_lam j])]
        rw [div_eq_mul_inv]
        congr 2; ring
      rw [hIoc_val, add_assoc]
    have hmellin_eq : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 2) * a0 t) =
        (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * ((t : ℂ)⁻¹ * a0 t)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
      rw [← mul_assoc]
      congr 1
      rw [show (t : ℂ)⁻¹ = (t : ℂ) ^ (-1 : ℂ) from (Complex.cpow_neg_one (t : ℂ)).symm]
      rw [← Complex.cpow_add _ _ ht_ne]
      congr 1; ring
    exact ⟨hfull_int, hval_eq, hmellin_eq⟩
  have hcont : ∀ s0 : ℂ, 1 - mu < s0.re → s0.re < sigmaHi → ContinuousAt H s0 := by
    intro s0 hs0_mu hs0_hi
    set σLo : ℝ := (1 - mu + s0.re) / 2
    have hσLo : σLo = (1 - mu + s0.re) / 2 := rfl
    have hlo_lt : σLo < s0.re := by linarith
    have hlo_mu : 1 - mu < σLo := by linarith
    have hball_mem : ∀ᶠ s : ℂ in nhds s0, σLo < s.re ∧ s.re < sigmaHi := by
      have h1 : ∀ᶠ s : ℂ in nhds s0, σLo < s.re :=
        Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds hlo_lt)
      have h2 : ∀ᶠ s : ℂ in nhds s0, s.re < sigmaHi :=
        Complex.continuous_re.continuousAt.eventually (Iio_mem_nhds hs0_hi)
      exact h1.and h2
    have hc1 : ContinuousAt (fun s : ℂ ↦ ∫ t in Set.Ioc (0 : ℝ) 1, (t : ℂ) ^ (s - 2) * r t) s0 := by
      refine MeasureTheory.continuousAt_of_dominated (bound := fun t : ℝ ↦ B * t ^ (σLo - 2 + mu)) ?_ ?_ ?_ ?_
      · exact Filter.Eventually.of_forall fun s ↦
          (continuousOn_cpow_Ioi.mono_measure (MeasureTheory.Measure.restrict_mono (fun t ht ↦ ht.1) le_rfl)).mul hr_m
      · filter_upwards [hball_mem] with s hs
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht.1]
        have hre : (s - 2).re = s.re - 2 := by simp
        rw [hre]
        have hle_t : t ^ (s.re - 2) ≤ t ^ (σLo - 2) :=
          Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith [hs.1])
        calc t ^ (s.re - 2) * ‖r t‖ ≤ t ^ (σLo - 2) * (B * t ^ mu) :=
              mul_le_mul hle_t (hr_bd t ht) (norm_nonneg _) (Real.rpow_nonneg (le_of_lt ht.1) _)
          _ = B * (t ^ (σLo - 2) * t ^ mu) := by ring
          _ = B * t ^ (σLo - 2 + mu) := by rw [← Real.rpow_add ht.1]
      · exact (integrableOn_rpow_Ioc_zero_one (by linarith)).const_mul B
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with t ht
        have hc_exp : ContinuousAt (fun s : ℂ ↦ (t : ℂ) ^ (s - 2)) s0 := by
          have := continuousAt_const_cpow (b := s0 - 2)
            (Complex.ofReal_ne_zero.mpr (ne_of_gt ht.1))
          exact ContinuousAt.comp (f := fun s : ℂ ↦ s - 2) this (continuous_id.sub continuous_const).continuousAt
        exact hc_exp.mul_const (r t)
    have hc2 : ContinuousAt (fun s : ℂ ↦ ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (s - 2) * a0 t) s0 := by
      refine MeasureTheory.continuousAt_of_dominated (bound := fun t : ℝ ↦ t ^ (sigmaHi - 2) * ‖a0 t‖) ?_ ?_ htail ?_
      · exact Filter.Eventually.of_forall fun s ↦
          (continuousOn_cpow_Ioi.mono_measure (MeasureTheory.Measure.restrict_mono (show Set.Ioi (1 : ℝ) ⊆ Set.Ioi 0 from fun _ ht ↦ Set.mem_Ioi.mpr (lt_trans one_pos ht)) le_rfl)).mul
            (ha0_m.mono_measure (MeasureTheory.Measure.restrict_mono (show Set.Ioi (1 : ℝ) ⊆ Set.Ioi 0 from fun _ ht ↦ Set.mem_Ioi.mpr (lt_trans one_pos ht)) le_rfl))
      · filter_upwards [hball_mem] with s hs
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans one_pos ht)]
        have hre : (s - 2).re = s.re - 2 := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (le_of_lt ht) (by linarith [hs.2])) (norm_nonneg _)
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with t ht
        have hc_exp : ContinuousAt (fun s : ℂ ↦ (t : ℂ) ^ (s - 2)) s0 := by
          have := continuousAt_const_cpow (b := s0 - 2)
            (Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_trans one_pos ht)))
          exact ContinuousAt.comp (f := fun s : ℂ ↦ s - 2) this (continuous_id.sub continuous_const).continuousAt
        exact hc_exp.mul_const (a0 t)
    exact hc1.add hc2
  have hres : ∀ j0 : Fin N, Filter.Tendsto
      (fun s : ℂ ↦ (s - (1 - (lam j0 : ℂ))) *
        ((∑ j : Fin N, C j / (s - (1 - (lam j : ℂ)))) + H s))
      (nhdsWithin (1 - (lam j0 : ℂ)) {1 - (lam j0 : ℂ)}ᶜ)
      (nhds (C j0)) := by
    intro j0
    set s0 : ℂ := 1 - (lam j0 : ℂ)
    have hsum_t : Filter.Tendsto
        (fun s : ℂ ↦ ∑ j : Fin N, (s - s0) * (C j / (s - (1 - (lam j : ℂ)))))
        (nhdsWithin s0 {s0}ᶜ) (nhds (C j0)) := by
      have hterm_t : ∀ j : Fin N, Filter.Tendsto
          (fun s : ℂ ↦ (s - s0) * (C j / (s - (1 - (lam j : ℂ)))))
          (nhdsWithin s0 {s0}ᶜ) (nhds (if j = j0 then C j0 else 0)) := fun j ↦ by
        by_cases hj : j = j0
        · subst hj
          simp only [↓reduceIte]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hne : s - s0 ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hs)
          exact (mul_div_cancel₀ (C j) hne).symm
        · simp only [hj, ↓reduceIte]
          have hden_ne : s0 - (1 - (lam j : ℂ)) ≠ 0 := by
            intro h0
            apply hj
            apply hlam_inj
            have : (lam j : ℂ) = (lam j0 : ℂ) := by linear_combination h0
            exact Complex.ofReal_injective this
          have hcont_t : ContinuousAt (fun s : ℂ ↦ (s - s0) * (C j / (s - (1 - (lam j : ℂ))))) s0 :=
            (continuousAt_id.sub continuousAt_const).mul
              (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hden_ne)
          simpa using hcont_t.tendsto.mono_left nhdsWithin_le_nhds
      have hfin := tendsto_finsetSum Finset.univ fun j _ ↦ hterm_t j
      simpa using hfin
    have hH_t : Filter.Tendsto (fun s : ℂ ↦ (s - s0) * H s)
        (nhdsWithin s0 {s0}ᶜ) (nhds 0) := by
      have hre0 : s0.re = 1 - lam j0 := by simp [s0]
      have hcH : ContinuousAt H s0 := hcont s0 (by rw [hre0]; linarith [hlam_mu j0]) (by rw [hre0]; exact hlam_hi j0)
      have hc_mul : ContinuousAt (fun s : ℂ ↦ (s - s0) * H s) s0 :=
        (continuousAt_id.sub continuousAt_const).mul hcH
      simpa using hc_mul.tendsto.mono_left nhdsWithin_le_nhds
    have hadd := hsum_t.add hH_t
    rw [add_zero] at hadd
    refine hadd.congr fun s ↦ ?_
    dsimp only [H]
    rw [← Finset.mul_sum]
    ring
  exact ⟨hpart1, hcont, hres⟩
