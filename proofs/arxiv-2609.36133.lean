import OMAStatements.S_arxiv_2609_36133

open Set MeasureTheory
open scoped ENNReal

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2609_36133.main) := by
  intro hmain
  let G : Set OMA.S_arxiv_2609_36133.Plane := OMA.S_arxiv_2609_36133.unitDisc \ {(0 : ℂ)}
  have hG_open : IsOpen G := Metric.isOpen_ball.sdiff isClosed_singleton
  have hG_bdd : Bornology.IsBounded G := Metric.isBounded_ball.subset sdiff_subset
  have h_vol_disc : volume OMA.S_arxiv_2609_36133.unitDisc = 1 := by
    rw [OMA.S_arxiv_2609_36133.unitDisc, Complex.volume_ball]
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg zero_le_one hpi.le)]
    have hpi_eq : (↑NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
      rw [ENNReal.ofReal_eq_coe_nnreal hpi.le]
      congr 1
    rw [hpi_eq, ← ENNReal.ofReal_mul (div_nonneg zero_le_one hpi.le), div_mul_cancel₀ 1 hpi.ne',
      ENNReal.ofReal_one]
  have hG_vol : volume G = 1 := by
    rw [measure_sdiff_null (measure_singleton 0), h_vol_disc]
  have h_cost_eq : ∀ Ω : ℝ → Set ℂ,
      OMA.S_arxiv_2609_36133.cost G Ω = OMA.S_arxiv_2609_36133.cost OMA.S_arxiv_2609_36133.unitDisc Ω := by
    intro Ω
    refine lintegral_congr (fun t => ?_)
    apply le_antisymm
    · exact measure_mono (inter_subset_inter_left _ sdiff_subset)
    · have hsub : OMA.S_arxiv_2609_36133.unitDisc ∩ frontier (Ω t) ⊆
          (G ∩ frontier (Ω t)) ∪ {(0 : ℂ)} := by
        rintro z ⟨hz1, hz2⟩
        by_cases hz0 : z = 0
        · right; exact hz0
        · left; exact ⟨⟨hz1, hz0⟩, hz2⟩
      have h0 : Measure.hausdorffMeasure 1 ({(0 : ℂ)} : Set ℂ) = 0 := by
        have : NullSingletonClass (Measure.hausdorffMeasure (1 : ℝ) : Measure ℂ) :=
          Measure.nullSingletonClass_hausdorff ℂ (by norm_num)
        exact measure_singleton (0 : ℂ)
      calc Measure.hausdorffMeasure 1 (OMA.S_arxiv_2609_36133.unitDisc ∩ frontier (Ω t))
          ≤ Measure.hausdorffMeasure 1 ((G ∩ frontier (Ω t)) ∪ {(0 : ℂ)}) := measure_mono hsub
        _ ≤ Measure.hausdorffMeasure 1 (G ∩ frontier (Ω t)) +
            Measure.hausdorffMeasure 1 ({(0 : ℂ)} : Set ℂ) := measure_union_le _ _
        _ = Measure.hausdorffMeasure 1 (G ∩ frontier (Ω t)) := by rw [h0, add_zero]
  have h_slicing_val : OMA.S_arxiv_2609_36133.slicingValue G =
      OMA.S_arxiv_2609_36133.slicingValue OMA.S_arxiv_2609_36133.unitDisc := by
    apply le_antisymm
    · apply le_sInf
      rintro c ⟨Ω, hΩ, rfl⟩
      let Ω' : ℝ → Set ℂ := fun t => Ω t \ {(0 : ℂ)}
      have hΩ' : OMA.S_arxiv_2609_36133.Slicing G Ω' := by
        refine ⟨fun t ht => ?_, fun s hs t ht hst => ?_⟩
        · obtain ⟨hsub, hmeas, hvol⟩ := hΩ.1 t ht
          refine ⟨sdiff_subset_sdiff_left hsub, hmeas.diff (measurableSet_singleton 0), ?_⟩
          rw [measure_sdiff_null (measure_singleton 0), hvol]
        · exact sdiff_subset_sdiff_left (hΩ.2 s hs t ht hst)
      have hcost_le : OMA.S_arxiv_2609_36133.cost G Ω' ≤
          OMA.S_arxiv_2609_36133.cost OMA.S_arxiv_2609_36133.unitDisc Ω := by
        refine lintegral_mono (fun t => measure_mono ?_)
        rintro z ⟨⟨hz1, hz0⟩, hz_cl, hz_int⟩
        refine ⟨hz1, closure_mono sdiff_subset hz_cl, fun hz_int2 => hz_int ?_⟩
        have h_open : IsOpen (interior (Ω t) ∩ {(0 : ℂ)}ᶜ) :=
          isOpen_interior.inter isClosed_singleton.isOpen_compl
        have h_sub : interior (Ω t) ∩ {(0 : ℂ)}ᶜ ⊆ Ω t \ {(0 : ℂ)} := by
          rintro w ⟨hw1, hw2⟩
          exact ⟨interior_subset hw1, hw2⟩
        exact h_open.subset_interior_iff.mpr h_sub ⟨hz_int2, hz0⟩
      exact le_trans (sInf_le ⟨Ω', hΩ', rfl⟩) hcost_le
    · apply le_sInf
      rintro c ⟨Ω, hΩ, rfl⟩
      have hΩ_disc : OMA.S_arxiv_2609_36133.Slicing OMA.S_arxiv_2609_36133.unitDisc Ω := by
        refine ⟨fun t ht => ?_, hΩ.2⟩
        obtain ⟨hsub, hmeas, hvol⟩ := hΩ.1 t ht
        exact ⟨hsub.trans sdiff_subset, hmeas, hvol⟩
      rw [h_cost_eq Ω]
      exact sInf_le ⟨Ω, hΩ_disc, rfl⟩
  have h_not_disc : ¬ OMA.S_arxiv_2609_36133.IsDisc G := by
    rintro ⟨c, r, hr, hG_eq⟩
    let R : ℝ := Real.sqrt (1 / Real.pi)
    have hR : 0 < R := Real.sqrt_pos.mpr (div_pos one_pos Real.pi_pos)
    let x : ℂ := ((R / 2 : ℝ) : ℂ)
    let y : ℂ := ((-(R / 2) : ℝ) : ℂ)
    have hx : x ∈ G := by
      refine ⟨?_, ?_⟩
      · rw [OMA.S_arxiv_2609_36133.unitDisc, Metric.mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        linarith
      · simp [x, hR.ne']
    have hy : y ∈ G := by
      refine ⟨?_, ?_⟩
      · rw [OMA.S_arxiv_2609_36133.unitDisc, Metric.mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonpos (by linarith)]
        linarith
      · simp [y, hR.ne']
    rw [hG_eq] at hx hy
    have h_mid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ Metric.ball c r :=
      (convex_ball c r) hx hy (by norm_num) (by norm_num) (by norm_num)
    have h_zero : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = 0 := by
      simp only [x, y, Complex.real_smul]
      push_cast
      ring
    rw [h_zero, ← hG_eq] at h_mid
    exact h_mid.2 rfl
  have h_res := hmain G hG_open hG_bdd hG_vol
  exact h_not_disc (h_res.2.2.mp h_slicing_val)
