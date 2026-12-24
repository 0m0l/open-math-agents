import OMAStatements.S_mo_478684

open OMA.S_mo_478684
open Filter MeasureTheory Set
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_478684.main := by
  classical
  intro Ω X mΩ tX μ hμ U paths x β hU hx hβ hae
  let S : ℝ → Set Ω := fun t => {ω | ENNReal.ofReal t < exitTime U (paths ω)}
  have hanti : Antitone S := by
    intro a b hab ω hω
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hab) hω
  let q : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hqpos (n : ℕ) : 0 < q n := by
    dsimp [q]
    positivity
  have hqanti : Antitone q := by
    intro n m hnm
    dsimp [q]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  have hmono : Monotone (fun n => S (q n)) := fun _ _ h => hanti (hqanti h)
  have hall : (⋃ n, S (q n)) ∈ ae μ := by
    filter_upwards [hae] with ω hω
    have hcont : Tendsto (paths ω) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      rw [← hω.1]
      exact hω.2.mono Ioi_subset_Ici_self
    have hev : (paths ω ⁻¹' U) ∈ 𝓝[>] (0 : ℝ) :=
      hcont (hU.mem_nhds hx)
    obtain ⟨d, hd, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hev
    have hdpos : 0 < d := hd
    have hexit : ENNReal.ofReal d ≤ exitTime U (paths ω) := by
      unfold exitTime
      apply le_sInf
      rintro _ ⟨t, ht, rfl⟩
      apply ENNReal.ofReal_le_ofReal
      by_contra! htd
      rcases eq_or_lt_of_le ht.1 with heq | hpos
      · exact ht.2 (by simpa [← heq, hω.1] using hx)
      · exact ht.2 (hsub ⟨hpos, htd⟩)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hdpos
    apply mem_iUnion.mpr
    refine ⟨n, ?_⟩
    exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hdpos).mpr hn) hexit
  have hfull : μ (⋃ n, S (q n)) = 1 := by
    rw [measure_congr (eventuallyEq_univ.mpr hall), measure_univ]
  have hsup : (⨆ n, μ (S (q n))) = 1 := by
    rw [← hmono.measure_iUnion (μ := μ)]
    exact hfull
  have hlim : Tendsto (fun t => μ (S t)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      rw [← hsup, lt_iSup_iff] at ha
      obtain ⟨n, hn⟩ := ha
      filter_upwards [Ioo_mem_nhdsGT (hqpos n)] with t ht
      exact lt_of_lt_of_le hn (measure_mono (hanti ht.2.le))
    · intro a ha
      exact Filter.Eventually.of_forall fun t =>
        lt_of_le_of_lt (by simpa using measure_mono (μ := μ) (subset_univ (S t))) ha
  have hsurv : Tendsto (survival μ U paths) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    unfold survival
    simpa [S, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim
  have hpow : Tendsto (fun ε : ℝ => ε ^ β) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : ContinuousWithinAt (fun ε : ℝ => ε ^ β) (Ioi 0) 0 :=
      (Real.continuousAt_rpow_const 0 β (Or.inr hβ.le)).continuousWithinAt
    simpa only [Real.zero_rpow hβ.ne'] using h.tendsto
  have hpow' : Tendsto (fun ε : ℝ => ε ^ β) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hpow, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact Real.rpow_pos_of_pos hε β
  have hlog : Tendsto (fun ε : ℝ => Real.log (survival μ U paths (ε ^ β)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp (hsurv.comp hpow')
  have hscaled : Tendsto (scaledLogSurvival μ U paths β) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    unfold scaledLogSurvival
    simpa using hpow.mul hlog
  refine ⟨hsurv, hscaled, ?_⟩
  rintro ⟨C, hC, hlimC⟩
  have heq := tendsto_nhds_unique hscaled hlimC
  linarith
