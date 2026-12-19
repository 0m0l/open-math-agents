import OMAStatements.S_mo_228950

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OMA.R_mo_228950_R1

def H1 : Prop :=
  ∀ {m : ℝ → ℝ}, Measurable m → (∀ y, 0 < m y) →
    (∀ a b : ℝ, IntegrableOn m (Set.Icc a b)) →
    ∃ (ψ φ : ℝ → ℝ) (cPlus cMinus : ℝ) (pR qR : ℝ → ℝ → ℝ),
      (∀ y, 0 < ψ y) ∧ (∀ y, 0 < φ y) ∧ ψ 0 * φ 1 < ψ 1 * φ 0 ∧
      0 ≤ cPlus ∧ 0 ≤ cMinus ∧
      (cPlus = 0 ↔ (∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal (y * m y)) = ∞) ∧
      (cMinus = 0 ↔ (∫⁻ y in Set.Iio (-1 : ℝ), ENNReal.ofReal ((-y) * m y)) = ∞) ∧
      (∀ R : ℝ, 0 < R →
        (ContinuousOn (pR R) (Set.Icc (-R) R) ∧
          (∃ α β : ℝ, ∀ y ∈ Set.Icc (-R) R, pR R y = α + β * (y - (-R)) + 2 * ∫ z in (-R)..y, (y - z) * m z * pR R z) ∧
          pR R (-R) = 0 ∧ pR R R = 1 ∧ ∀ y ∈ Set.Icc (-R) R, 0 ≤ pR R y ∧ pR R y ≤ 1) ∧
        (ContinuousOn (qR R) (Set.Icc (-R) R) ∧
          (∃ α β : ℝ, ∀ y ∈ Set.Icc (-R) R, qR R y = α + β * (y - (-R)) + 2 * ∫ z in (-R)..y, (y - z) * m z * qR R z) ∧
          qR R (-R) = 1 ∧ qR R R = 0 ∧ ∀ y ∈ Set.Icc (-R) R, 0 ≤ qR R y ∧ qR R y ≤ 1)) ∧
      (∀ x : ℝ, Tendsto (fun R : ℝ => R * pR R x) atTop (𝓝 (cPlus * ψ x)) ∧
        Tendsto (fun R : ℝ => R * qR R x) atTop (𝓝 (cMinus * φ x)))

def H2 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (σ : ℝ → ℝ),
    IsBrownianReal B P → (∀ r, Measurable (B r)) →
    (∀ ω, Continuous (fun r => B r ω)) →
    Measurable σ → (∀ y, σ y ≠ 0) →
    (∀ a b : ℝ, IntegrableOn (fun y => (σ y ^ 2)⁻¹) (Set.Icc a b)) →
    ∀ x : ℝ,
      let clk := OMA.S_mo_228950.clock B σ x
      let Y := OMA.S_mo_228950.diffusion B σ x
      let T : ℝ≥0 → Ω → ℝ≥0 := fun t ω => sInf {u : ℝ≥0 | (t : ℝ≥0∞) ≤ clk ω u}
      let ex : ℝ → Ω → ℝ≥0∞ := fun R ω => sInf {v : ℝ≥0∞ | ∃ r : ℝ≥0, v = (r : ℝ≥0∞) ∧ (x + B r ω ≤ -R ∨ R ≤ x + B r ω)}
      (∃ K1 K2 : ℝ, 0 ≤ K1 ∧ 0 ≤ K2 ∧ ∀ t : ℝ≥0, Integrable (Y t) P ∧ ∫ ω, |Y t ω| ∂P ≤ K1 + K2 * (t : ℝ)) ∧
      (∀ u : ℝ≥0, AEMeasurable (T u) P) ∧
      AEStronglyMeasurable (fun p : ℝ × Ω => Real.exp (-p.1) * Y p.1.toNNReal p.2) ((volume.restrict (Set.Ioi (0 : ℝ))).prod P) ∧
      (∀ᵐ ω ∂P, (∀ u : ℝ≥0, clk ω u < ∞) ∧ (∀ t : ℝ≥0, clk ω (T t ω) = (t : ℝ≥0∞)) ∧
        T 0 ω = 0 ∧ Tendsto (fun u => clk ω u) atTop (𝓝 ∞)) ∧
      ∀ R : ℝ, |x| < R →
        (∀ᵐ ω ∂P, ex R ω < ∞) ∧ Measurable (ex R) ∧ Measurable (fun ω => clk ω (ex R ω).toNNReal) ∧
        ∀ s t : ℝ≥0, s ≤ t → ∀ E : Set Ω, @MeasurableSet Ω (OMA.S_mo_228950.history Y s) E →
          (∫ ω in E, (x + B (min (T t ω) (ex R ω).toNNReal) ω) ∂P) =
            ∫ ω in E, (x + B (min (T s ω) (ex R ω).toNNReal) ω) ∂P

def H3 : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ) (σ : ℝ → ℝ),
    IsBrownianReal B P → (∀ r, Measurable (B r)) →
    (∀ ω, Continuous (fun r => B r ω)) →
    Measurable σ → (∀ y, σ y ≠ 0) →
    (∀ a b : ℝ, IntegrableOn (fun y => (σ y ^ 2)⁻¹) (Set.Icc a b)) →
    ∀ (x R : ℝ), |x| < R →
      let clk := OMA.S_mo_228950.clock B σ x
      let τ : Ω → ℝ≥0 := fun ω => (sInf {v : ℝ≥0∞ | ∃ r : ℝ≥0, v = (r : ℝ≥0∞) ∧ (x + B r ω ≤ -R ∨ R ≤ x + B r ω)}).toNNReal
      ∀ (p q : ℝ → ℝ),
        ContinuousOn p (Set.Icc (-R) R) →
        (∃ α β : ℝ, ∀ y ∈ Set.Icc (-R) R, p y = α + β * (y - (-R)) + 2 * ∫ z in (-R)..y, (y - z) * (σ z ^ 2)⁻¹ * p z) →
        p (-R) = 0 → p R = 1 →
        ContinuousOn q (Set.Icc (-R) R) →
        (∃ α β : ℝ, ∀ y ∈ Set.Icc (-R) R, q y = α + β * (y - (-R)) + 2 * ∫ z in (-R)..y, (y - z) * (σ z ^ 2)⁻¹ * q z) →
        q (-R) = 1 → q R = 0 →
        (∫ ω, Real.exp (-(clk ω (τ ω)).toReal) ∂P) = p x + q x ∧
        (∫ ω, (∫ r in (0 : ℝ)..(clk ω (τ ω)).toReal,
            Real.exp (-r) * OMA.S_mo_228950.diffusion B σ x r.toNNReal ω) ∂P) =
          x - (R * p x - R * q x)

section

private lemma exit_Icc_of_le {Ω : Type*} {B : ℝ≥0 → Ω → ℝ}
    (hB_cont : ∀ ω, Continuous (fun r => B r ω)) {x R : ℝ} {ω : Ω}
    (h0 : -R ≤ x + B 0 ω ∧ x + B 0 ω ≤ R) {r : ℝ≥0}
    (hr : (r : ℝ≥0∞) ≤ sInf {v : ℝ≥0∞ | ∃ s : ℝ≥0, v = (s : ℝ≥0∞) ∧ (x + B s ω ≤ -R ∨ R ≤ x + B s ω)}) :
    -R ≤ x + B r ω ∧ x + B r ω ≤ R := by
  by_contra hnot
  have hlt : x + B r ω < -R ∨ R < x + B r ω := by
    by_cases h1 : -R ≤ x + B r ω
    · exact Or.inr (lt_of_not_ge fun h2 => hnot ⟨h1, h2⟩)
    · exact Or.inl (lt_of_not_ge h1)
  have hcont : Continuous (fun s : ℝ≥0 => x + B s ω) := continuous_const.add (hB_cont ω)
  rcases hlt with hL | hR'
  · have hmem : (-R : ℝ) ∈ Set.Icc (x + B r ω) (x + B 0 ω) := ⟨hL.le, h0.1⟩
    obtain ⟨s, ⟨_, hsr⟩, hs_eq⟩ := intermediate_value_Icc' (bot_le : (0 : ℝ≥0) ≤ r) hcont.continuousOn hmem
    have hs_lt : s < r := lt_of_le_of_ne hsr fun h => by rw [h] at hs_eq; linarith
    have hs_ge : (r : ℝ≥0∞) ≤ (s : ℝ≥0∞) := le_trans hr (sInf_le ⟨s, rfl, Or.inl hs_eq.le⟩)
    exact not_lt_of_ge (ENNReal.coe_le_coe.mp hs_ge) hs_lt
  · have hmem : R ∈ Set.Icc (x + B 0 ω) (x + B r ω) := ⟨h0.2, hR'.le⟩
    obtain ⟨s, ⟨_, hsr⟩, hs_eq⟩ := intermediate_value_Icc (bot_le : (0 : ℝ≥0) ≤ r) hcont.continuousOn hmem
    have hs_lt : s < r := lt_of_le_of_ne hsr fun h => by rw [h] at hs_eq; linarith
    have hs_ge : (r : ℝ≥0∞) ≤ (s : ℝ≥0∞) := le_trans hr (sInf_le ⟨s, rfl, Or.inr hs_eq.ge⟩)
    exact not_lt_of_ge (ENNReal.coe_le_coe.mp hs_ge) hs_lt

private lemma measurable_B_uncurry_r1 {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ}
    (hB_meas : ∀ t, Measurable (B t)) (hB_cont : ∀ ω, Continuous (fun t => B t ω)) :
    Measurable (fun p : ℝ × Ω => B p.1.toNNReal p.2) := by
  let approx : ℕ → ℝ × Ω → ℝ := fun n p =>
    B ((⌊max p.1 0 * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1)).toNNReal p.2
  have h_approx_meas : ∀ n, Measurable (approx n) := fun n => by
    refine measurable_of_isClosed fun S hS => ?_
    let idx : ℝ → ℕ := fun r => ⌊max r 0 * ((n : ℝ) + 1)⌋₊
    have hidx_meas : Measurable idx :=
      Nat.measurable_floor.comp ((measurable_id.max measurable_const).mul measurable_const)
    have hEq : approx n ⁻¹' S =
        ⋃ k : ℕ, (idx ⁻¹' {k}) ×ˢ (B (((k : ℝ) / ((n : ℝ) + 1)).toNNReal) ⁻¹' S) := by
      ext ⟨r, ω⟩
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨idx r, rfl, h⟩, fun ⟨k, hk, h⟩ => by
        change B ((idx r : ℝ) / ((n : ℝ) + 1)).toNNReal ω ∈ S; rwa [hk]⟩
    rw [hEq]
    exact MeasurableSet.iUnion fun k =>
      (hidx_meas (measurableSet_singleton k)).prod (hB_meas _ hS.measurableSet)
  refine measurable_of_tendsto_metrizable h_approx_meas (tendsto_pi_nhds.mpr fun ⟨r, ω⟩ => ?_)
  have harg : Tendsto (fun n : ℕ => ((⌊max r 0 * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1)).toNNReal)
      atTop (𝓝 r.toNNReal) := by
    have hreal : Tendsto (fun n : ℕ => (⌊max r 0 * ((n : ℝ) + 1)⌋₊ : ℝ) / ((n : ℝ) + 1))
        atTop (𝓝 (max r 0)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (show Tendsto (fun n : ℕ => max r 0 - 1 / ((n : ℝ) + 1)) atTop (𝓝 (max r 0)) by
          simpa using (tendsto_const_nhds (x := max r 0)).sub tendsto_one_div_add_atTop_nhds_zero_nat)
        tendsto_const_nhds
        (Filter.Eventually.of_forall fun n => by
          have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          have hlt := Nat.sub_one_lt_floor (max r 0 * ((n : ℝ) + 1))
          rw [le_div_iff₀ hn]; linarith [mul_div_cancel₀ (1 : ℝ) hn.ne'])
        (Filter.Eventually.of_forall fun n => by
          have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          exact (div_le_iff₀ hn).mpr (Nat.floor_le (mul_nonneg (le_max_right r 0) hn.le)))
    have hmax : (max r 0).toNNReal = r.toNNReal := by ext; simp
    rw [← hmax]
    exact continuous_real_toNNReal.continuousAt.tendsto.comp hreal
  exact (hB_cont ω).continuousAt.tendsto.comp harg

private lemma isMartingale_type0 (h1 : H1) (h2 : H2) (h3 : H3)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ r, Measurable (B r))
    (hB_cont : ∀ ω, Continuous (fun r => B r ω))
    (hσ_meas : Measurable σ) (hσ_ne : ∀ y, σ y ≠ 0)
    (hσ_loc : ∀ a b : ℝ, IntegrableOn (fun y => (σ y ^ 2)⁻¹) (Set.Icc a b))
    (hNeg : (∫⁻ y in Set.Iio (-1 : ℝ), ENNReal.ofReal (|y| / σ y ^ 2)) = ∞)
    (hPos : (∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal (|y| / σ y ^ 2)) = ∞)
    (x : ℝ) :
    OMA.S_mo_228950.IsMartingaleInHistory P (OMA.S_mo_228950.diffusion B σ x) := by
  let m : ℝ → ℝ := fun y => (σ y ^ 2)⁻¹
  have hm_meas : Measurable m := (hσ_meas.pow_const 2).inv
  have hm_pos : ∀ y, 0 < m y := fun y => inv_pos.mpr (sq_pos_of_ne_zero (hσ_ne y))
  have hPos_eq : (∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal (y * m y)) = ∞ := by
    rw [← hPos]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    rw [abs_of_pos (lt_trans zero_lt_one (Set.mem_Ioi.mp hy)), div_eq_mul_inv]
  have hNeg_eq : (∫⁻ y in Set.Iio (-1 : ℝ), ENNReal.ofReal ((-y) * m y)) = ∞ := by
    rw [← hNeg]
    refine setLIntegral_congr_fun measurableSet_Iio fun y hy => ?_
    rw [abs_of_neg (lt_trans (Set.mem_Iio.mp hy) (by norm_num)), div_eq_mul_inv]
  obtain ⟨ψ, φ, cPlus, cMinus, pR, qR, _, _, _, _, _, hcPlus_iff, hcMinus_iff, hpqR, hLim⟩ :=
    h1 hm_meas hm_pos hσ_loc
  have hcPlus0 : cPlus = 0 := hcPlus_iff.mpr hPos_eq
  have hcMinus0 : cMinus = 0 := hcMinus_iff.mpr hNeg_eq
  have hRp_zero : Tendsto (fun R : ℝ => R * pR R x) atTop (𝓝 0) := by simpa [hcPlus0] using (hLim x).1
  have hRq_zero : Tendsto (fun R : ℝ => R * qR R x) atTop (𝓝 0) := by simpa [hcMinus0] using (hLim x).2
  obtain ⟨⟨_, _, _, _, hint_diff⟩, hT_aem, _, hclk_ae, hR_props⟩ :=
    h2 Ω P B σ hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
  refine ⟨fun u => (hint_diff u).1, fun s t hst E hE => ?_⟩
  let Rseq : ℕ → ℝ := fun k => |x| + 2 + (k : ℝ)
  have hRseq_gt : ∀ k, |x| < Rseq k := fun k => by dsimp only [Rseq]; linarith
  have hRseq_pos : ∀ k, 0 < Rseq k := fun k => lt_of_le_of_lt (abs_nonneg x) (hRseq_gt k)
  have hRseq_top : Tendsto Rseq atTop atTop :=
    tendsto_atTop_add_const_left atTop (|x| + 2) tendsto_natCast_atTop_atTop
  have hB0_ae : ∀ᵐ ω ∂P, B 0 ω = 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  let T : ℝ≥0 → Ω → ℝ≥0 := fun u ω => sInf {v : ℝ≥0 | (u : ℝ≥0∞) ≤ OMA.S_mo_228950.clock B σ x ω v}
  let ex : ℝ → Ω → ℝ≥0∞ := fun R ω => sInf {v : ℝ≥0∞ | ∃ r : ℝ≥0, v = (r : ℝ≥0∞) ∧ (x + B r ω ≤ -R ∨ R ≤ x + B r ω)}
  have hconv_u : ∀ u : ℝ≥0,
      Tendsto (fun k : ℕ => ∫ ω in E, (x + B (min (T u ω) (ex (Rseq k) ω).toNNReal) ω) ∂P) atTop
        (𝓝 (∫ ω in E, OMA.S_mo_228950.diffusion B σ x u ω ∂P)) := by
    intro u
    have hYu_int : Integrable (OMA.S_mo_228950.diffusion B σ x u) P := (hint_diff u).1
    let τk : ℕ → Ω → ℝ≥0 := fun k ω => (ex (Rseq k) ω).toNNReal
    let Yk : ℕ → Ω → ℝ := fun k ω => x + B (min (T u ω) (τk k ω)) ω
    have hfin_k : ∀ k, ∀ᵐ ω ∂P, ex (Rseq k) ω < ∞ := fun k => (hR_props (Rseq k) (hRseq_gt k)).1
    have hfin_all : ∀ᵐ ω ∂P, ∀ k, ex (Rseq k) ω < ∞ := ae_all_iff.mpr hfin_k
    have hYk_int : ∀ k, Integrable (Yk k) P := fun k => by
      have hmin_m : AEMeasurable (fun ω => min (T u ω) (τk k ω)) P :=
        (hT_aem u).min (ENNReal.measurable_toNNReal.comp (hR_props (Rseq k) (hRseq_gt k)).2.1).aemeasurable
      have hX_m : AEMeasurable (Yk k) P := by
        have h1' := (measurable_B_uncurry_r1 hB_meas hB_cont).comp_aemeasurable
          ((NNReal.continuous_coe.measurable.comp_aemeasurable hmin_m).prodMk aemeasurable_id)
        simpa [Yk, Function.comp_def, ← NNReal.coe_min, Real.toNNReal_coe] using h1'.const_add x
      refine Integrable.of_bound hX_m.aestronglyMeasurable (Rseq k) ?_
      filter_upwards [hB0_ae, hfin_k k] with ω hω0 hfin
      have h0 : -Rseq k ≤ x + B 0 ω ∧ x + B 0 ω ≤ Rseq k := by
        rw [hω0, add_zero]; exact ⟨by linarith [neg_abs_le x, hRseq_gt k], by linarith [le_abs_self x, hRseq_gt k]⟩
      have hle : ((min (T u ω) (τk k ω) : ℝ≥0) : ℝ≥0∞) ≤ ex (Rseq k) ω :=
        le_trans (ENNReal.coe_le_coe.mpr (min_le_right _ _)) (by dsimp only [τk]; rw [ENNReal.coe_toNNReal hfin.ne])
      rw [Real.norm_eq_abs]; exact abs_le.mpr (exit_Icc_of_le hB_cont h0 hle)
    let tailInd : ℕ → Ω → ℝ := fun k ω =>
      Set.indicator {ω' | τk k ω' < T u ω'} (fun ω' => |OMA.S_mo_228950.diffusion B σ x u ω'|) ω
    have htail_int : ∀ k, Integrable (tailInd k) P := fun k => by
      have htc_m := hT_aem u
      let tcM := htc_m.mk (T u)
      have hm_set : MeasurableSet {ω' | τk k ω' < tcM ω'} :=
        measurableSet_lt (ENNReal.measurable_toNNReal.comp (hR_props (Rseq k) (hRseq_gt k)).2.1) htc_m.measurable_mk
      have hae : Set.indicator {ω' | τk k ω' < tcM ω'} (fun ω' => |OMA.S_mo_228950.diffusion B σ x u ω'|) =ᵐ[P] tailInd k :=
        htc_m.ae_eq_mk.mono fun ω hω => by
          dsimp only [tailInd, tcM]
          by_cases h : τk k ω < T u ω
          · rw [Set.indicator_of_mem (show ω ∈ ({ω' | τk k ω' < _} : Set Ω) from by change τk k ω < _; rwa [← hω]),
              Set.indicator_of_mem (show ω ∈ ({ω' | τk k ω' < _} : Set Ω) from h)]
          · rw [Set.indicator_of_notMem (show ω ∉ ({ω' | τk k ω' < _} : Set Ω) from by change ¬ τk k ω < _; rwa [← hω]),
              Set.indicator_of_notMem (show ω ∉ ({ω' | τk k ω' < _} : Set Ω) from h)]
      exact (hYu_int.abs.indicator hm_set).congr hae
    have htail_tend : Tendsto (fun k : ℕ => ∫ ω, tailInd k ω ∂P) atTop (𝓝 0) := by
      have hzero : (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂P := by simp
      rw [hzero]
      refine tendsto_integral_of_dominated_convergence (fun ω => |OMA.S_mo_228950.diffusion B σ x u ω|)
        (fun k => (htail_int k).aestronglyMeasurable) hYu_int.abs ?_ ?_
      · intro k
        refine ae_of_all _ fun ω => ?_
        dsimp only [tailInd]; rw [Real.norm_eq_abs]
        by_cases h : τk k ω < T u ω
        · rw [Set.indicator_of_mem (show ω ∈ ({ω' | τk k ω' < T u ω'} : Set Ω) from h), abs_abs]
        · rw [Set.indicator_of_notMem (show ω ∉ ({ω' | τk k ω' < T u ω'} : Set Ω) from h), abs_zero]; exact abs_nonneg _
      · filter_upwards [hfin_all] with ω hfin
        obtain ⟨Mb, hMb⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T u ω)).exists_bound_of_continuousOn (hB_cont ω).continuousOn
        let k0 : ℕ := Nat.ceil (max Mb 0) + 1
        refine tendsto_atTop_of_eventually_const (i₀ := k0) fun k hk => ?_
        have htc_le_ex : (T u ω : ℝ≥0∞) ≤ ex (Rseq k) ω := by
          refine le_sInf ?_
          rintro _ ⟨r, rfl, hr⟩
          by_contra hlt; push Not at hlt
          have hBr : |B r ω| ≤ Mb := by simpa [Real.norm_eq_abs] using hMb r ⟨bot_le, (ENNReal.coe_lt_coe.mp hlt).le⟩
          have hRk_big : |x| + Mb < Rseq k := by
            have h1' : Mb ≤ (k0 : ℝ) - 1 := by
              have : Mb ≤ (Nat.ceil (max Mb 0) : ℝ) := le_trans (le_max_left Mb 0) (Nat.le_ceil _)
              dsimp only [k0]; push_cast; linarith
            have h2' : (k0 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
            dsimp only [Rseq]; linarith
          rcases hr with ha | hb
          · linarith [neg_abs_le x, neg_abs_le (B r ω)]
          · linarith [le_abs_self x, le_abs_self (B r ω)]
        have hle_nn : T u ω ≤ τk k ω := by
          dsimp only [τk]; rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (hfin k).ne]; exact htc_le_ex
        exact Set.indicator_of_notMem (show ω ∉ ({ω' | τk k ω' < T u ω'} : Set Ω) from not_lt.mpr hle_nn) _
    have hdist_le : ∀ k,
        |(∫ ω in E, Yk k ω ∂P) - ∫ ω in E, OMA.S_mo_228950.diffusion B σ x u ω ∂P| ≤
          Real.exp (u : ℝ) * (Rseq k * pR (Rseq k) x + Rseq k * qR (Rseq k) x) + ∫ ω, tailInd k ω ∂P := by
      intro k
      have hpq := hpqR (Rseq k) (hRseq_pos k)
      have hexp_eq : (∫ ω, Real.exp (-(OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal) ∂P) = pR (Rseq k) x + qR (Rseq k) x :=
        (h3 Ω P B σ hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x (Rseq k) (hRseq_gt k)
          (pR (Rseq k)) (qR (Rseq k)) hpq.1.1 hpq.1.2.1 hpq.1.2.2.1 hpq.1.2.2.2.1
          hpq.2.1 hpq.2.2.1 hpq.2.2.2.1 hpq.2.2.2.2.1).1
      have hexp_int : Integrable (fun ω => Real.exp (-(OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal)) P :=
        Integrable.of_bound
          (Real.continuous_exp.measurable.comp
            (ENNReal.measurable_toReal.comp (hR_props (Rseq k) (hRseq_gt k)).2.2.1).neg).aestronglyMeasurable
          1 (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr ENNReal.toReal_nonneg))
      have hpt : ∀ᵐ ω ∂P,
          |Yk k ω - OMA.S_mo_228950.diffusion B σ x u ω| ≤
            Real.exp (u : ℝ) * Rseq k * Real.exp (-(OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal) + tailInd k ω := by
        filter_upwards [hB0_ae, hfin_k k, hclk_ae] with ω hω0 hfin hclkω
        by_cases hlt : τk k ω < T u ω
        · have h0 : -Rseq k ≤ x + B 0 ω ∧ x + B 0 ω ≤ Rseq k := by
            rw [hω0, add_zero]; exact ⟨by linarith [neg_abs_le x, hRseq_gt k], by linarith [le_abs_self x, hRseq_gt k]⟩
          have hIcc := exit_Icc_of_le hB_cont h0 (r := min (T u ω) (τk k ω))
            (le_trans (ENNReal.coe_le_coe.mpr (min_le_right _ _)) (by dsimp only [τk]; rw [ENNReal.coe_toNNReal hfin.ne]))
          have hYk_le : |Yk k ω| ≤ Rseq k := abs_le.mpr hIcc
          have hclk_le_u : (OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal ≤ (u : ℝ) := by
            have hle : OMA.S_mo_228950.clock B σ x ω (τk k ω) ≤ OMA.S_mo_228950.clock B σ x ω (T u ω) :=
              lintegral_mono' (Measure.restrict_mono (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hlt.le)) le_rfl) le_rfl
            rw [hclkω.2.1 u] at hle
            simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hle
          have h1_le : 1 ≤ Real.exp (u : ℝ) * Real.exp (-(OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]; linarith
          have hR_le : Rseq k ≤ Real.exp (u : ℝ) * Rseq k * Real.exp (-(OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal) := by
            have := mul_le_mul_of_nonneg_left h1_le (hRseq_pos k).le; linarith
          have ht_eq : tailInd k ω = |OMA.S_mo_228950.diffusion B σ x u ω| :=
            Set.indicator_of_mem (show ω ∈ ({ω' | τk k ω' < T u ω'} : Set Ω) from hlt) _
          rw [ht_eq]
          calc |Yk k ω - OMA.S_mo_228950.diffusion B σ x u ω|
              ≤ |Yk k ω| + |OMA.S_mo_228950.diffusion B σ x u ω| := abs_sub _ _
            _ ≤ Real.exp (u : ℝ) * Rseq k * Real.exp (-(OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal) +
                |OMA.S_mo_228950.diffusion B σ x u ω| := add_le_add (le_trans hYk_le hR_le) le_rfl
        · push Not at hlt
          have hEq : Yk k ω = OMA.S_mo_228950.diffusion B σ x u ω := by
            dsimp only [Yk, OMA.S_mo_228950.diffusion]; rw [min_eq_left hlt]
          rw [hEq, sub_self, abs_zero]
          have ht0 : tailInd k ω = 0 :=
            Set.indicator_of_notMem (show ω ∉ ({ω' | τk k ω' < T u ω'} : Set Ω) from not_lt.mpr hlt) _
          rw [ht0, add_zero]; positivity
      rw [← integral_sub (hYk_int k).integrableOn hYu_int.integrableOn]
      calc |∫ ω in E, (Yk k ω - OMA.S_mo_228950.diffusion B σ x u ω) ∂P|
          ≤ ∫ ω in E, |Yk k ω - OMA.S_mo_228950.diffusion B σ x u ω| ∂P := abs_integral_le_integral_abs
        _ ≤ ∫ ω, |Yk k ω - OMA.S_mo_228950.diffusion B σ x u ω| ∂P :=
            setIntegral_le_integral ((hYk_int k).sub hYu_int).abs (ae_of_all _ fun _ => abs_nonneg _)
        _ ≤ ∫ ω, (Real.exp (u : ℝ) * Rseq k * Real.exp (-(OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal) + tailInd k ω) ∂P :=
            integral_mono_ae ((hYk_int k).sub hYu_int).abs ((hexp_int.const_mul _).add (htail_int k)) hpt
        _ = Real.exp (u : ℝ) * Rseq k * (∫ ω, Real.exp (-(OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal) ∂P) + ∫ ω, tailInd k ω ∂P := by
            rw [integral_add (hexp_int.const_mul _) (htail_int k), integral_const_mul]
        _ = Real.exp (u : ℝ) * (Rseq k * pR (Rseq k) x + Rseq k * qR (Rseq k) x) + ∫ ω, tailInd k ω ∂P := by
            rw [hexp_eq]; ring
    have hbound_zero : Tendsto (fun k : ℕ =>
        Real.exp (u : ℝ) * (Rseq k * pR (Rseq k) x + Rseq k * qR (Rseq k) x) + ∫ ω, tailInd k ω ∂P) atTop (𝓝 0) := by
      simpa using (((hRp_zero.comp hRseq_top).add (hRq_zero.comp hRseq_top)).const_mul (Real.exp (u : ℝ))).add htail_tend
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hbound_zero) ε hε
    refine ⟨K, fun k hk => ?_⟩
    have hK' := hK k hk
    rw [Real.dist_eq, sub_zero] at hK'
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hdist_le k) (lt_of_le_of_lt (le_abs_self _) hK')
  have h1' := hconv_u t
  have h2' := hconv_u s
  have hEq_k : ∀ k : ℕ,
      (∫ ω in E, (x + B (min (T t ω) (ex (Rseq k) ω).toNNReal) ω) ∂P) =
        ∫ ω in E, (x + B (min (T s ω) (ex (Rseq k) ω).toNNReal) ω) ∂P :=
    fun k => (hR_props (Rseq k) (hRseq_gt k)).2.2.2 s t hst E hE
  simp_rw [hEq_k] at h1'
  exact tendsto_nhds_unique h1' h2'

private lemma divergent_tails_type0 (h1 : H1) (h2 : H2) (h3 : H3)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} {σ : ℝ → ℝ}
    (hB : IsBrownianReal B P) (hB_meas : ∀ r, Measurable (B r))
    (hB_cont : ∀ ω, Continuous (fun r => B r ω))
    (hσ_meas : Measurable σ) (hσ_ne : ∀ y, σ y ≠ 0)
    (hσ_loc : ∀ a b : ℝ, IntegrableOn (fun y => (σ y ^ 2)⁻¹) (Set.Icc a b))
    (hMart : ∀ x : ℝ, OMA.S_mo_228950.IsMartingaleInHistory P (OMA.S_mo_228950.diffusion B σ x)) :
    (∫⁻ y in Set.Iio (-1 : ℝ), ENNReal.ofReal (|y| / σ y ^ 2)) = ∞ ∧
    (∫⁻ y in Set.Ioi (1 : ℝ), ENNReal.ofReal (|y| / σ y ^ 2)) = ∞ := by
  let m : ℝ → ℝ := fun y => (σ y ^ 2)⁻¹
  have hm_meas : Measurable m := (hσ_meas.pow_const 2).inv
  have hm_pos : ∀ y, 0 < m y := fun y => inv_pos.mpr (sq_pos_of_ne_zero (hσ_ne y))
  obtain ⟨ψ, φ, cPlus, cMinus, pR, qR, _, hφ_pos, h_indep, _, _, hcPlus_iff, hcMinus_iff, hpqR, hLim⟩ :=
    h1 hm_meas hm_pos hσ_loc
  have hB0_ae : ∀ᵐ ω ∂P, B 0 ω = 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hrel : ∀ x : ℝ, cPlus * ψ x = cMinus * φ x := by
    intro x
    obtain ⟨⟨K1, K2, hK1_nn, hK2_nn, hlin⟩, _, hF_asm, hclk_ae, hR_props⟩ :=
      h2 Ω P B σ hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x
    have hexp_x : ∀ t : ℝ≥0, (∫ ω, OMA.S_mo_228950.diffusion B σ x t ω ∂P) = x := by
      intro t
      have h1' := (hMart x).2 0 t bot_le Set.univ MeasurableSet.univ
      simp only [Measure.restrict_univ] at h1'
      have h0 : (∫ ω, OMA.S_mo_228950.diffusion B σ x 0 ω ∂P) = x := by
        have hae : OMA.S_mo_228950.diffusion B σ x 0 =ᵐ[P] fun _ => x := by
          filter_upwards [hB0_ae, hclk_ae] with ω hω0 hclkω
          dsimp only [OMA.S_mo_228950.diffusion]; rw [hclkω.2.2.1, hω0, add_zero]
        rw [integral_congr_ae hae, integral_const]; simp
      rw [h1', h0]
    let μt : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    let F : ℝ × Ω → ℝ := fun p => Real.exp (-p.1) * OMA.S_mo_228950.diffusion B σ x p.1.toNNReal p.2
    have hF_int : Integrable F (μt.prod P) := by
      refine ⟨hF_asm, ?_⟩
      rw [HasFiniteIntegral]; simp_rw [← ofReal_norm]
      rw [lintegral_prod (fun p => ENNReal.ofReal ‖F p‖)
        (ENNReal.measurable_ofReal.comp_aemeasurable hF_asm.norm.aemeasurable)]
      have hinner_le : ∀ r : ℝ, 0 < r →
          (∫⁻ ω, ENNReal.ofReal ‖F (r, ω)‖ ∂P) ≤ ENNReal.ofReal ((K1 + 2 * K2) * Real.exp (-(1 / 2 : ℝ) * r)) := by
        intro r hr
        have hEq1 : (∫⁻ ω, ENNReal.ofReal ‖F (r, ω)‖ ∂P) =
            ENNReal.ofReal (Real.exp (-r)) * ∫⁻ ω, ENNReal.ofReal |OMA.S_mo_228950.diffusion B σ x r.toNNReal ω| ∂P := by
          have hpt : ∀ ω, ENNReal.ofReal ‖F (r, ω)‖ =
              ENNReal.ofReal (Real.exp (-r)) * ENNReal.ofReal |OMA.S_mo_228950.diffusion B σ x r.toNNReal ω| := fun ω => by
            dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), ENNReal.ofReal_mul (Real.exp_pos _).le]
          simp_rw [hpt]; exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        have hEq2 : (∫⁻ ω, ENNReal.ofReal |OMA.S_mo_228950.diffusion B σ x r.toNNReal ω| ∂P) =
            ENNReal.ofReal (∫ ω, |OMA.S_mo_228950.diffusion B σ x r.toNNReal ω| ∂P) :=
          (ofReal_integral_eq_lintegral_ofReal (hlin r.toNNReal).1.abs (ae_of_all _ fun _ => abs_nonneg _)).symm
        rw [hEq1, hEq2, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        refine ENNReal.ofReal_le_ofReal ?_
        have hbound := (hlin r.toNNReal).2
        rw [Real.coe_toNNReal r hr.le] at hbound
        have hr_exp : r ≤ 2 * Real.exp ((1 / 2 : ℝ) * r) := by
          have := Real.add_one_le_exp ((1 / 2 : ℝ) * r); linarith
        have hexp_id : Real.exp (-r) * Real.exp ((1 / 2 : ℝ) * r) = Real.exp (-(1 / 2 : ℝ) * r) := by
          rw [← Real.exp_add]; congr 1; ring
        have h1' : Real.exp (-r) * K1 ≤ K1 * Real.exp (-(1 / 2 : ℝ) * r) := by
          have hle : Real.exp (-r) ≤ Real.exp (-(1 / 2 : ℝ) * r) := Real.exp_le_exp.mpr (by linarith)
          nlinarith
        have h2' : Real.exp (-r) * (K2 * r) ≤ 2 * K2 * Real.exp (-(1 / 2 : ℝ) * r) := by
          have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr_exp hK2_nn) (Real.exp_pos (-r)).le
          calc Real.exp (-r) * (K2 * r) ≤ Real.exp (-r) * (K2 * (2 * Real.exp ((1 / 2 : ℝ) * r))) := hmul
            _ = 2 * K2 * (Real.exp (-r) * Real.exp ((1 / 2 : ℝ) * r)) := by ring
            _ = 2 * K2 * Real.exp (-(1 / 2 : ℝ) * r) := by rw [hexp_id]
        calc Real.exp (-r) * ∫ ω, |OMA.S_mo_228950.diffusion B σ x r.toNNReal ω| ∂P
            ≤ Real.exp (-r) * (K1 + K2 * r) := mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
          _ = Real.exp (-r) * K1 + Real.exp (-r) * (K2 * r) := by ring
          _ ≤ (K1 + 2 * K2) * Real.exp (-(1 / 2 : ℝ) * r) := by linarith
      have hint_exp : IntegrableOn (fun r : ℝ => (K1 + 2 * K2) * Real.exp (-(1 / 2 : ℝ) * r)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul (K1 + 2 * K2)
      calc (∫⁻ r, ∫⁻ ω, ENNReal.ofReal ‖F (r, ω)‖ ∂P ∂μt)
          ≤ ∫⁻ r, ENNReal.ofReal ((K1 + 2 * K2) * Real.exp (-(1 / 2 : ℝ) * r)) ∂μt :=
            lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => hinner_le r (Set.mem_Ioi.mp hr))
        _ = ENNReal.ofReal (∫ r in Set.Ioi (0 : ℝ), (K1 + 2 * K2) * Real.exp (-(1 / 2 : ℝ) * r)) :=
            (ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ => by positivity)).symm
        _ < ∞ := ENNReal.ofReal_lt_top
    have hFubini : (∫ ω, (∫ r in Set.Ioi (0 : ℝ), Real.exp (-r) * OMA.S_mo_228950.diffusion B σ x r.toNNReal ω) ∂P) = x := by
      have hF_uncurry : Integrable (Function.uncurry fun r ω => Real.exp (-r) * OMA.S_mo_228950.diffusion B σ x r.toNNReal ω) (μt.prod P) := hF_int
      have hswap := integral_integral_swap hF_uncurry
      dsimp only [μt] at hswap
      rw [← hswap]
      have hinner : ∀ r : ℝ, (∫ ω, Real.exp (-r) * OMA.S_mo_228950.diffusion B σ x r.toNNReal ω ∂P) = Real.exp (-r) * x := fun r => by
        rw [integral_const_mul, hexp_x]
      simp_rw [hinner, integral_mul_const]
      rw [integral_exp_neg_Ioi_zero, one_mul]
    let Rseq : ℕ → ℝ := fun k => |x| + 2 + (k : ℝ)
    have hRseq_gt : ∀ k, |x| < Rseq k := fun k => by dsimp only [Rseq]; linarith
    have hRseq_pos : ∀ k, 0 < Rseq k := fun k => lt_of_le_of_lt (abs_nonneg x) (hRseq_gt k)
    have hRseq_top : Tendsto Rseq atTop atTop :=
      tendsto_atTop_add_const_left atTop (|x| + 2) tendsto_natCast_atTop_atTop
    let ex : ℝ → Ω → ℝ≥0∞ := fun R ω => sInf {v : ℝ≥0∞ | ∃ r : ℝ≥0, v = (r : ℝ≥0∞) ∧ (x + B r ω ≤ -R ∨ R ≤ x + B r ω)}
    let τk : ℕ → Ω → ℝ≥0 := fun k ω => (ex (Rseq k) ω).toNNReal
    have hfin_k : ∀ k, ∀ᵐ ω ∂P, ex (Rseq k) ω < ∞ := fun k => (hR_props (Rseq k) (hRseq_gt k)).1
    have hfin_all : ∀ᵐ ω ∂P, ∀ k, ex (Rseq k) ω < ∞ := ae_all_iff.mpr hfin_k
    have hLap_k : ∀ k : ℕ,
        (∫ ω, (∫ r in (0 : ℝ)..(OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal,
            Real.exp (-r) * OMA.S_mo_228950.diffusion B σ x r.toNNReal ω) ∂P) =
          x - (Rseq k * pR (Rseq k) x - Rseq k * qR (Rseq k) x) := fun k => by
      have hpq := hpqR (Rseq k) (hRseq_pos k)
      exact (h3 Ω P B σ hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc x (Rseq k) (hRseq_gt k)
        (pR (Rseq k)) (qR (Rseq k)) hpq.1.1 hpq.1.2.1 hpq.1.2.2.1 hpq.1.2.2.2.1
        hpq.2.1 hpq.2.2.1 hpq.2.2.2.1 hpq.2.2.2.2.1).2
    have hLap_tend : Tendsto (fun k : ℕ =>
        ∫ ω, (∫ r in (0 : ℝ)..(OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal,
          Real.exp (-r) * OMA.S_mo_228950.diffusion B σ x r.toNNReal ω) ∂P) atTop (𝓝 x) := by
      suffices h : Tendsto (fun k : ℕ =>
          ∫ ω, (∫ r in (0 : ℝ)..(OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal,
            Real.exp (-r) * OMA.S_mo_228950.diffusion B σ x r.toNNReal ω) ∂P) atTop
          (𝓝 (∫ ω, (∫ r in Set.Ioi (0 : ℝ), Real.exp (-r) * OMA.S_mo_228950.diffusion B σ x r.toNNReal ω) ∂P)) by
        rwa [hFubini] at h
      have hdom_int : Integrable (fun ω => ∫ r in Set.Ioi (0 : ℝ), |Real.exp (-r) * OMA.S_mo_228950.diffusion B σ x r.toNNReal ω|) P :=
        hF_int.norm.integral_prod_right.congr (ae_of_all _ fun ω => by dsimp only [F, μt]; simp_rw [Real.norm_eq_abs])
      have hslice_int_ae : ∀ᵐ ω ∂P, Integrable (fun r => Real.exp (-r) * OMA.S_mo_228950.diffusion B σ x r.toNNReal ω) μt :=
        hF_int.prod_left_ae
      refine tendsto_integral_of_dominated_convergence
        (fun ω => ∫ r in Set.Ioi (0 : ℝ), |Real.exp (-r) * OMA.S_mo_228950.diffusion B σ x r.toNNReal ω|) ?_ hdom_int ?_ ?_
      · intro k
        let S : Set (ℝ × Ω) := {p : ℝ × Ω | p.1 ∈ Set.Ioc (0 : ℝ) (OMA.S_mo_228950.clock B σ x p.2 (τk k p.2)).toReal}
        have hS_m : MeasurableSet S :=
          (measurableSet_lt measurable_const measurable_fst).inter
            (measurableSet_le measurable_fst
              ((ENNReal.measurable_toReal.comp (hR_props (Rseq k) (hRseq_gt k)).2.2.1).comp measurable_snd))
        have hrew : (fun ω => ∫ r in (0 : ℝ)..(OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal,
              Real.exp (-r) * OMA.S_mo_228950.diffusion B σ x r.toNNReal ω) =
            fun ω => ∫ r, Set.indicator S F (r, ω) ∂μt := by
          funext ω
          rw [intervalIntegral.integral_of_le ENNReal.toReal_nonneg]
          dsimp only [μt]
          rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
          refine integral_congr_ae (ae_of_all _ fun r => ?_); dsimp only [F]
          by_cases hr : r ∈ Set.Ioc (0 : ℝ) (OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal
          · rw [Set.indicator_of_mem hr, Set.indicator_of_mem (Set.mem_Ioi.mpr hr.1),
              Set.indicator_of_mem (show (r, ω) ∈ S from hr)]
          · rw [Set.indicator_of_notMem hr]
            by_cases hr0 : 0 < r
            · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr0), Set.indicator_of_notMem (show (r, ω) ∉ S from hr)]
            · rw [Set.indicator_of_notMem (show r ∉ Set.Ioi (0 : ℝ) from hr0)]
        rw [hrew]
        exact ((hF_asm.indicator hS_m).comp_quasiMeasurePreserving
          (Measure.measurePreserving_swap (μ := P) (ν := μt)).quasiMeasurePreserving).integral_prod_right'
      · intro k
        filter_upwards [hslice_int_ae] with ω hω_int
        rw [Real.norm_eq_abs, intervalIntegral.integral_of_le ENNReal.toReal_nonneg]
        calc |∫ r in Set.Ioc (0 : ℝ) (OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal,
              Real.exp (-r) * OMA.S_mo_228950.diffusion B σ x r.toNNReal ω|
            ≤ ∫ r in Set.Ioc (0 : ℝ) (OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal,
              |Real.exp (-r) * OMA.S_mo_228950.diffusion B σ x r.toNNReal ω| := abs_integral_le_integral_abs
          _ ≤ ∫ r in Set.Ioi (0 : ℝ), |Real.exp (-r) * OMA.S_mo_228950.diffusion B σ x r.toNNReal ω| :=
              setIntegral_mono_set hω_int.abs (ae_of_all _ fun _ => abs_nonneg _)
                (ae_of_all _ fun r hr => Set.mem_Ioi.mpr hr.1)
      · filter_upwards [hslice_int_ae, hclk_ae, hfin_all] with ω hω_int hclkω hfin
        have hτ_top : Tendsto (fun k => τk k ω) atTop atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro U
          obtain ⟨Mb, hMb⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := U)).exists_bound_of_continuousOn (hB_cont ω).continuousOn
          let k0 : ℕ := Nat.ceil (max Mb 0) + 1
          refine ⟨k0, fun k hk => ?_⟩
          have hU_le : (U : ℝ≥0∞) ≤ ex (Rseq k) ω := by
            refine le_sInf ?_
            rintro _ ⟨r, rfl, hr⟩
            by_contra hlt; push Not at hlt
            have hBr : |B r ω| ≤ Mb := by simpa [Real.norm_eq_abs] using hMb r ⟨bot_le, (ENNReal.coe_lt_coe.mp hlt).le⟩
            have hRk_big : |x| + Mb < Rseq k := by
              have h1' : Mb ≤ (k0 : ℝ) - 1 := by
                have : Mb ≤ (Nat.ceil (max Mb 0) : ℝ) := le_trans (le_max_left Mb 0) (Nat.le_ceil _)
                dsimp only [k0]; push_cast; linarith
              have h2' : (k0 : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
              dsimp only [Rseq]; linarith
            rcases hr with ha | hb
            · linarith [neg_abs_le x, neg_abs_le (B r ω)]
            · linarith [le_abs_self x, le_abs_self (B r ω)]
          dsimp only [τk]; rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (hfin k).ne]; exact hU_le
        have hA_top : Tendsto (fun k => (OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal) atTop atTop := by
          rw [Filter.tendsto_atTop_atTop]
          intro M
          have hmem : Set.Ioi (ENNReal.ofReal (max M 0)) ∈ 𝓝 (∞ : ℝ≥0∞) := Ioi_mem_nhds ENNReal.ofReal_lt_top
          obtain ⟨U, hU⟩ := Filter.eventually_atTop.mp (hclkω.2.2.2 hmem)
          obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hτ_top (Filter.Ici_mem_atTop U))
          refine ⟨K, fun k hk => ?_⟩
          have h1' := ENNReal.toReal_mono (hclkω.1 (τk k ω)).ne (hU _ (hK k hk)).le
          rw [ENNReal.toReal_ofReal (le_max_right M 0)] at h1'
          exact le_trans (le_max_left M 0) h1'
        have hrew : (fun k => ∫ r in (0 : ℝ)..(OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal,
              Real.exp (-r) * OMA.S_mo_228950.diffusion B σ x r.toNNReal ω) =
            fun k => ∫ r, Set.indicator (Set.Iic (OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal)
              (fun r => Real.exp (-r) * OMA.S_mo_228950.diffusion B σ x r.toNNReal ω) r ∂μt := by
          funext k
          rw [intervalIntegral.integral_of_le ENNReal.toReal_nonneg]
          dsimp only [μt]
          rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
          congr 2; ext r; simp [Set.mem_Ioc, Set.mem_Iic, Set.mem_Ioi, and_comm]
        rw [hrew]
        refine tendsto_integral_of_dominated_convergence
          (fun r => |Real.exp (-r) * OMA.S_mo_228950.diffusion B σ x r.toNNReal ω|)
          (fun k => hω_int.aestronglyMeasurable.indicator measurableSet_Iic) hω_int.abs
          (fun k => ae_of_all _ fun r => by
            rw [Real.norm_eq_abs]
            by_cases h : r ≤ (OMA.S_mo_228950.clock B σ x ω (τk k ω)).toReal
            · rw [Set.indicator_of_mem (show r ∈ Set.Iic _ from h)]
            · rw [Set.indicator_of_notMem (show r ∉ Set.Iic _ from h), abs_zero]; exact abs_nonneg _)
          (ae_of_all _ fun r => by
            obtain ⟨K, hK⟩ := (Filter.tendsto_atTop_atTop.mp hA_top) r
            refine tendsto_atTop_of_eventually_const (i₀ := K) fun k hk => ?_
            exact Set.indicator_of_mem (show r ∈ Set.Iic _ from hK k hk) _)
    have hRHS_lim : Tendsto (fun k : ℕ => x - (Rseq k * pR (Rseq k) x - Rseq k * qR (Rseq k) x)) atTop
        (𝓝 (x - (cPlus * ψ x - cMinus * φ x))) :=
      tendsto_const_nhds.sub (((hLim x).1.comp hRseq_top).sub ((hLim x).2.comp hRseq_top))
    simp_rw [hLap_k] at hLap_tend
    have hEq_lim : x = x - (cPlus * ψ x - cMinus * φ x) := tendsto_nhds_unique hLap_tend hRHS_lim
    linarith
  have h0 := hrel 0
  have h1' := hrel 1
  have hdet : cPlus * (ψ 0 * φ 1 - ψ 1 * φ 0) = 0 := by
    calc cPlus * (ψ 0 * φ 1 - ψ 1 * φ 0)
        = (cPlus * ψ 0) * φ 1 - (cPlus * ψ 1) * φ 0 := by ring
      _ = (cMinus * φ 0) * φ 1 - (cMinus * φ 1) * φ 0 := by rw [h0, h1']
      _ = 0 := by ring
  have hcPlus0 : cPlus = 0 := (mul_eq_zero.mp hdet).resolve_right (by linarith [h_indep])
  have hcMinus0 : cMinus = 0 := by
    have h := hrel 0; rw [hcPlus0, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (hφ_pos 0).ne'
  refine ⟨?_, ?_⟩
  · rw [← hcMinus_iff.mp hcMinus0]
    refine setLIntegral_congr_fun measurableSet_Iio fun y hy => ?_
    rw [abs_of_neg (lt_trans (Set.mem_Iio.mp hy) (by norm_num)), div_eq_mul_inv]
  · rw [← hcPlus_iff.mp hcPlus0]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    rw [abs_of_pos (lt_trans zero_lt_one (Set.mem_Ioi.mp hy)), div_eq_mul_inv]

private lemma pushforward_martingale_aux {Ω Ω0 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω0]
    {P : Measure Ω} [IsProbabilityMeasure P] {Φ : Ω → Ω0} (hΦ_meas : Measurable Φ)
    {B : ℝ≥0 → Ω → ℝ} {B0 : ℝ≥0 → Ω0 → ℝ} {σ : ℝ → ℝ} {x : ℝ}
    (hcomp : ∀ r ω, B r ω = B0 r (Φ ω))
    (hint0 : ∀ t : ℝ≥0, Integrable (OMA.S_mo_228950.diffusion B0 σ x t) (P.map Φ)) :
    OMA.S_mo_228950.IsMartingaleInHistory P (OMA.S_mo_228950.diffusion B σ x) ↔
      OMA.S_mo_228950.IsMartingaleInHistory (P.map Φ) (OMA.S_mo_228950.diffusion B0 σ x) := by
  let P0 : Measure Ω0 := P.map Φ
  have hdiff_comp : ∀ t : ℝ≥0, OMA.S_mo_228950.diffusion B σ x t = (OMA.S_mo_228950.diffusion B0 σ x t) ∘ Φ := by
    intro t; funext ω; unfold OMA.S_mo_228950.diffusion OMA.S_mo_228950.clock
    simp_rw [hcomp]; rfl
  have hhist_eq : ∀ s : ℝ≥0,
      OMA.S_mo_228950.history (OMA.S_mo_228950.diffusion B σ x) s =
        MeasurableSpace.comap Φ (OMA.S_mo_228950.history (OMA.S_mo_228950.diffusion B0 σ x) s) := by
    intro s
    unfold OMA.S_mo_228950.history
    rw [MeasurableSpace.comap_iSup]
    refine iSup_congr fun ⟨r, _⟩ => ?_
    rw [MeasurableSpace.comap_comp, hdiff_comp r]
  have hnull0 : ∀ s : ℝ≥0, ∀ E0 : Set Ω0,
      @MeasurableSet Ω0 (OMA.S_mo_228950.history (OMA.S_mo_228950.diffusion B0 σ x) s) E0 →
      NullMeasurableSet E0 P0 := by
    intro s E0 hE0
    let 𝒩 : MeasurableSpace Ω0 :=
      { MeasurableSet' := fun D => NullMeasurableSet D P0
        measurableSet_empty := MeasurableSet.empty.nullMeasurableSet
        measurableSet_compl := fun _ h => h.compl
        measurableSet_iUnion := fun _ h => NullMeasurableSet.iUnion h }
    suffices hle : OMA.S_mo_228950.history (OMA.S_mo_228950.diffusion B0 σ x) s ≤ 𝒩 from hle E0 hE0
    refine iSup_le fun ⟨r, _⟩ => ?_
    rintro D ⟨S, hS_m, rfl⟩
    exact ((hint0 r).aestronglyMeasurable.aemeasurable.nullMeasurable) hS_m
  have hsetInt_eq : ∀ (s t : ℝ≥0) (E0 : Set Ω0),
      @MeasurableSet Ω0 (OMA.S_mo_228950.history (OMA.S_mo_228950.diffusion B0 σ x) s) E0 →
      (∫ ω in Φ ⁻¹' E0, OMA.S_mo_228950.diffusion B σ x t ω ∂P) =
        ∫ f in E0, OMA.S_mo_228950.diffusion B0 σ x t f ∂P0 := by
    intro s t E0 hE0
    obtain ⟨T, hT_m, hT_ae⟩ := hnull0 s E0 hE0
    let D : Set Ω0 := (E0 \ T) ∪ (T \ E0)
    have hD_zero0 : P0 D = 0 := by
      have h12 := ae_eq_set.mp hT_ae
      have hle : P0 D ≤ P0 (E0 \ T) + P0 (T \ E0) := measure_union_le _ _
      rw [h12.1, h12.2, add_zero] at hle
      exact le_antisymm hle bot_le
    let N : Set Ω0 := toMeasurable P0 D
    have hN_m : MeasurableSet N := measurableSet_toMeasurable P0 D
    have hN_zero0 : P0 N = 0 := by rw [measure_toMeasurable]; exact hD_zero0
    have hN_zero : P (Φ ⁻¹' N) = 0 := by rw [← Measure.map_apply hΦ_meas hN_m]; exact hN_zero0
    have hT_pre_ae : (Φ ⁻¹' E0 : Set Ω) =ᵐ[P] (Φ ⁻¹' T : Set Ω) := by
      have hcompl : ∀ᵐ ω ∂P, ω ∉ Φ ⁻¹' N := by
        rw [ae_iff]
        have heq : {ω | ¬ ω ∉ Φ ⁻¹' N} = Φ ⁻¹' N := by ext ω; simp
        rw [heq]; exact hN_zero
      filter_upwards [hcompl] with ω hω
      change (ω ∈ Φ ⁻¹' E0) = (ω ∈ Φ ⁻¹' T)
      refine propext ⟨fun h0 => ?_, fun h1' => ?_⟩
      · by_contra h1'; exact hω (subset_toMeasurable P0 D (Or.inl ⟨h0, h1'⟩))
      · by_contra h0; exact hω (subset_toMeasurable P0 D (Or.inr ⟨h1', h0⟩))
    have hEq_m : (∫ ω in Φ ⁻¹' T, OMA.S_mo_228950.diffusion B σ x t ω ∂P) =
        ∫ f in T, OMA.S_mo_228950.diffusion B0 σ x t f ∂P0 := by
      simp_rw [hdiff_comp t, Function.comp_apply]
      exact (setIntegral_map hT_m (hint0 t).aestronglyMeasurable hΦ_meas.aemeasurable).symm
    rw [setIntegral_congr_set hT_pre_ae, hEq_m, setIntegral_congr_set hT_ae.symm]
  have hint_B : ∀ t : ℝ≥0, Integrable (OMA.S_mo_228950.diffusion B σ x t) P := fun t => by
    rw [hdiff_comp t]
    exact (integrable_map_measure (hint0 t).aestronglyMeasurable hΦ_meas.aemeasurable).mp (hint0 t)
  constructor
  · intro hM
    refine ⟨hint0, fun s t hst E0 hE0 => ?_⟩
    rw [← hsetInt_eq s t E0 hE0, ← hsetInt_eq s s E0 hE0]
    have hpre : @MeasurableSet Ω (OMA.S_mo_228950.history (OMA.S_mo_228950.diffusion B σ x) s) (Φ ⁻¹' E0) := by
      rw [hhist_eq s]; exact ⟨E0, hE0, rfl⟩
    exact hM.2 s t hst (Φ ⁻¹' E0) hpre
  · intro hM0
    refine ⟨hint_B, fun s t hst E hE => ?_⟩
    rw [hhist_eq s] at hE
    obtain ⟨E0, hE0, rfl⟩ := hE
    rw [hsetInt_eq s t E0 hE0, hsetInt_eq s s E0 hE0]
    exact hM0.2 s t hst E0 hE0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_228950.main := by
  intro h1 h2 h3 Ω mΩ P _ B σ hB hB_meas hB_cont hσ_meas hσ_ne hσ_loc
  let m0 : MeasurableSpace C(ℝ≥0, ℝ) := ⨆ r : ℝ≥0, MeasurableSpace.comap (fun f : C(ℝ≥0, ℝ) => f r) inferInstance
  let Φ : Ω → C(ℝ≥0, ℝ) := fun ω => ⟨fun r => B r ω, hB_cont ω⟩
  let P0 : @Measure C(ℝ≥0, ℝ) m0 := @Measure.map Ω C(ℝ≥0, ℝ) mΩ m0 Φ P
  let B0 : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ := fun r f => f r
  have hΦ_meas : @Measurable Ω C(ℝ≥0, ℝ) mΩ m0 Φ := by
    rw [@measurable_iff_comap_le Ω C(ℝ≥0, ℝ) mΩ m0 Φ]
    dsimp only [m0]
    rw [MeasurableSpace.comap_iSup]
    refine iSup_le fun r => ?_
    rw [MeasurableSpace.comap_comp]
    exact (hB_meas r).comap_le
  have hP0_prob : @IsProbabilityMeasure C(ℝ≥0, ℝ) m0 P0 :=
    @Measure.isProbabilityMeasure_map Ω C(ℝ≥0, ℝ) mΩ m0 P _ Φ hΦ_meas.aemeasurable
  have hB0_meas : ∀ r, @Measurable C(ℝ≥0, ℝ) ℝ m0 _ (B0 r) := fun r =>
    Measurable.of_comap_le (le_iSup (fun s : ℝ≥0 => MeasurableSpace.comap (fun f : C(ℝ≥0, ℝ) => f s) inferInstance) r)
  have hB0_cont : ∀ f : C(ℝ≥0, ℝ), Continuous (fun r => B0 r f) := fun f => f.continuous
  have hB0 : @IsBrownianReal C(ℝ≥0, ℝ) m0 B0 P0 := by
    refine ⟨⟨fun I => ?_⟩, ae_of_all _ hB0_cont⟩
    have hmI : @Measurable C(ℝ≥0, ℝ) (I → ℝ) m0 _ (fun f => I.restrict (fun t => B0 t f)) :=
      measurable_pi_lambda _ fun t => hB0_meas t.val
    refine ⟨hmI.aemeasurable, ?_⟩
    rw [@Measure.map_map Ω C(ℝ≥0, ℝ) (I → ℝ) mΩ m0 _ P _ Φ hmI hΦ_meas]
    exact (hB.toIsPreBrownianReal.hasLaw I).map_eq
  have hiff : ∀ x : ℝ, OMA.S_mo_228950.IsMartingaleInHistory P (OMA.S_mo_228950.diffusion B σ x) ↔
      @OMA.S_mo_228950.IsMartingaleInHistory C(ℝ≥0, ℝ) m0 P0 (OMA.S_mo_228950.diffusion B0 σ x) := fun x => by
    obtain ⟨⟨_, _, _, _, hint0⟩, _, _, _, _⟩ :=
      @h2 C(ℝ≥0, ℝ) m0 P0 hP0_prob B0 σ hB0 hB0_meas hB0_cont hσ_meas hσ_ne hσ_loc x
    exact @pushforward_martingale_aux Ω C(ℝ≥0, ℝ) mΩ m0 P _ Φ hΦ_meas B B0 σ x (fun _ _ => rfl) (fun t => (hint0 t).1)
  constructor
  · intro hM
    exact @divergent_tails_type0 h1 h2 h3 C(ℝ≥0, ℝ) m0 P0 hP0_prob B0 σ hB0 hB0_meas hB0_cont hσ_meas hσ_ne hσ_loc
      (fun x => (hiff x).mp (hM x))
  · rintro ⟨hNeg, hPos⟩ x
    exact (hiff x).mpr (@isMartingale_type0 h1 h2 h3 C(ℝ≥0, ℝ) m0 P0 hP0_prob B0 σ hB0 hB0_meas hB0_cont hσ_meas hσ_ne hσ_loc hNeg hPos x)

end

end OMA.R_mo_228950_R1
