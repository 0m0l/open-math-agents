import OMAStatements.S_arxiv_2209_07352
open OMA.S_arxiv_2209_07352
open scoped ContDiff Interval
open Set MeasureTheory Filter

lemma oma_ftc_filters {I : Set ℝ} (hI : I.OrdConnected) {z : ℝ} (hz : z ∈ I) :
    intervalIntegral.FTCFilter z (nhdsWithin z I) (nhdsWithin z I) := by
  let : (nhdsWithin z I).IsMeasurablyGenerated :=
    hI.measurableSet.nhdsWithin_isMeasurablyGenerated z
  let : TendstoIxxClass Ioc (nhdsWithin z I) (nhdsWithin z I) := by
    apply TendstoIxxClass.mk
    rw [tendsto_smallSets_iff]
    intro s hs
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hs
    have hb : Metric.ball z ε ∩ I ∈ nhdsWithin z I :=
      Metric.mem_nhdsWithin_iff.mpr ⟨ε, hε, Subset.rfl⟩
    filter_upwards [prod_mem_prod hb hb] with p hp
    intro x hx
    apply hsub
    have hball := (convex_ball z ε).ordConnected
    exact ⟨hball.out hp.1.1 hp.2.1 ⟨hx.1.le, hx.2⟩,
      hI.out hp.1.2 hp.2.2 ⟨hx.1.le, hx.2⟩⟩
  exact intervalIntegral.FTCFilter.mk (pure_le_nhdsWithin hz) nhdsWithin_le_nhds

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_07352.main := by
  classical
  intro B I hI h0 V hV
  by_cases hne : I.Nonempty
  · obtain ⟨a, ha⟩ := hne
    let F : ℝ → ℝ := fun x => V x * x ^ B
    let P : ℝ → ℝ := fun x => ∫ t in a..x, F t
    have hF : ContDiffOn ℝ ∞ F I := hV.mul (contDiff_id.pow B).contDiffOn
    have hD : ∀ z ∈ I, HasDerivWithinAt P (F z) I z := by
      intro z hz
      have hC := hF.continuousOn
      have hi : IntervalIntegrable F volume a z :=
        (hC.mono (hI.uIcc_subset ha hz)).intervalIntegrable
      let _ := oma_ftc_filters hI hz
      exact intervalIntegral.integral_hasDerivWithinAt_right hi
        ⟨I, self_mem_nhdsWithin, hC.aestronglyMeasurable hI.measurableSet⟩ (hC z hz)
    have hP : ContDiffOn ℝ ∞ P I := by
      by_cases hs : I.Subsingleton
      · exact (contDiff_const (c := P a)).contDiffOn.congr
          (fun x hx => congrArg P (hs hx ha))
      · obtain ⟨u, hu, v, hv, huv⟩ := Set.not_subsingleton_iff.mp hs
        have hInt : (interior I).Nonempty := by
          have hlt : min u v < max u v := min_lt_max.mpr huv
          obtain ⟨w, hw₁, hw₂⟩ := exists_between hlt
          have hsub : Ioo (min u v) (max u v) ⊆ I :=
            Ioo_subset_Icc_self.trans (hI.uIcc_subset hu hv)
          exact ⟨w, interior_maximal hsub isOpen_Ioo ⟨hw₁, hw₂⟩⟩
        have hU : UniqueDiffOn ℝ I := uniqueDiffOn_convex hI.convex hInt
        have hEq : ∀ z ∈ I, derivWithin P I z = F z :=
          fun z hz => (hD z hz).derivWithin (hU z hz)
        apply contDiffOn_infty.mpr
        intro n
        cases n with
        | zero =>
            exact contDiffOn_zero.mpr (fun z hz => (hD z hz).continuousWithinAt)
        | succ n =>
            rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hU]
            exact ⟨fun z hz => (hD z hz).differentiableWithinAt, by simp,
              (contDiffOn_infty.mp hF n).congr hEq⟩
    have hpow : ∀ z ∈ I, z ^ (B + 1) ≠ 0 :=
      fun z hz => pow_ne_zero _ (fun h => h0 (h ▸ hz))
    refine ⟨fun x => P x / x ^ (B + 1),
      hP.div (contDiff_id.pow (B + 1)).contDiffOn hpow, ?_⟩
    intro z hz
    have he : ∀ x ∈ I, P x / x ^ (B + 1) * x ^ (B + 1) = P x :=
      fun x hx => div_mul_cancel₀ _ (hpow x hx)
    exact (hD z hz).congr he (he z hz)
  · refine ⟨fun _ => 0, contDiff_const.contDiffOn, ?_⟩
    intro z hz
    exact (hne ⟨z, hz⟩).elim
