import OMAStatements.S_mo_336283

/-! Choose measurable, countably valued approximations with geometrically summable errors in L². Their pointwise limits give jointly measurable representatives, and the measures of bad sections give the two events. -/
open Set Filter TopologicalSpace MeasureTheory
open scoped Topology ENNReal
private lemma section_event {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] (u : Ω × X → ℝ) (hu : Measurable u) (s : Set ℝ) (hs : MeasurableSet s) :
    MeasurableSet {ω | ∀ᵐ x ∂μ, u (ω,x) ∈ s} := by
  have hm := measurable_measure_prodMk_left (ν := μ) (hu hs.compl)
  exact measurableSet_eq_fun hm measurable_const

theorem OMA.solution : type_of% @OMA.S_mo_336283.main := by
  classical
  intro Ω X _ _ μ _ _ U hU
  let : MeasurableSpace (Lp ℝ 2 μ) := borel _
  have : BorelSpace (Lp ℝ 2 μ) := ⟨rfl⟩
  let v := denseSeq (Lp ℝ 2 μ)
  have near (n : ℕ) (ω : Ω) : ∃ j, dist (U ω) (v j) < (1/2 : ℝ)^n :=
    Metric.denseRange_iff.mp (denseRange_denseSeq _) _ _ (by positivity)
  let index (n : ℕ) (ω : Ω) := Nat.find (near n ω)
  have hindex (n : ℕ) : Measurable (index n) :=
    measurable_find (near n) (fun _ => measurableSet_lt (hU.dist measurable_const) measurable_const)
  let app (n : ℕ) (p : Ω × X) := v (index n p.1) p.2
  have happ (n : ℕ) : Measurable (app n) := by
    have hh : Measurable (fun p : ℕ × X => v p.1 p.2) :=
      measurable_from_prod_countable_right (fun j => (Lp.stronglyMeasurable (v j)).measurable)
    exact hh.comp (((hindex n).comp measurable_fst).prodMk measurable_snd)
  let u (p : Ω × X) := limUnder atTop (fun n => app n p)
  have hu : Measurable u := (StronglyMeasurable.limUnder (fun n => (happ n).stronglyMeasurable)).measurable
  have same (ω : Ω) : (fun x => u (ω,x)) =ᵐ[μ] U ω := by
    let err (n : ℕ) := v (index n ω) - U ω
    have hbound (n : ℕ) : ‖err n‖ ≤ (1/2 : ℝ)^n := by
      simpa only [err, ← dist_eq_norm, dist_comm] using (Nat.find_spec (near n ω)).le
    have hsum : Summable (fun n => ‖err n‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    have ha := summable_norm_of_tsum_eLpNorm_ne_top (p := 2) (by norm_num)
      (fun n => Lp.aestronglyMeasurable (err n))
      (by simpa only [← Lp.enorm_def] using tsum_enorm_ne_top_iff_summable_norm.mpr hsum)
    have hb : ∀ᵐ x ∂μ, ∀ n, err n x = app n (ω,x) - U ω x :=
      ae_all_iff.mpr (fun n => Lp.coeFn_sub _ _)
    filter_upwards [ha,hb] with x hx he
    apply Filter.Tendsto.limUnder_eq
    apply tendsto_sub_nhds_zero_iff.mp
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [← he] using hx.tendsto_atTop_zero
  refine ⟨⟨u,hu,same⟩, ?_, ?_⟩
  · convert section_event μ u hu (Ici 0) measurableSet_Ici using 1
    ext ω
    exact eventually_congr ((same ω).mono (fun _ h => by simp [h]))
  · intro c
    convert section_event μ u hu (Iio c) measurableSet_Iio using 1
    ext ω
    exact eventually_congr ((same ω).mono (fun _ h => by simp [h]))
