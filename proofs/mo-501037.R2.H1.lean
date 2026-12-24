import OMAReductions.R_mo_501037_R2

-- Step mo-501037.R2.H1: hypothesis H1 of reduction mo-501037.R2
-- Credit: @ywb10150011
-- Formalized Kadec-Pelczynski alternative for L_p(0,1), 1 < p < 2.


section KadecPelczynski

open MeasureTheory Filter Topology OMA.S_mo_501037
open scoped ENNReal

private noncomputable abbrev μ01 : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private noncomputable def sgnR (y : ℝ) : ℝ := if 0 ≤ y then 1 else -1

private lemma measurable_sgnR : Measurable sgnR :=
  measurable_const.ite (measurableSet_Ici) measurable_const

private lemma abs_sgnR (y : ℝ) : |sgnR y| = 1 := by
  unfold sgnR; split_ifs <;> norm_num

private lemma sgnR_mul_abs_rpow_mul {p : ℝ} (hp : 1 < p) (y : ℝ) :
    y * (sgnR y * |y| ^ (p - 1)) = |y| ^ p := by
  by_cases hy : 0 ≤ y
  · simp only [sgnR, hy, ↓reduceIte, one_mul, abs_of_nonneg hy]
    by_cases h0 : y = 0
    · simp [h0, Real.zero_rpow (by linarith : p ≠ 0)]
    · have hpos : 0 < y := lt_of_le_of_ne hy (Ne.symm h0)
      calc y * y ^ (p - 1) = y ^ (1 : ℝ) * y ^ (p - 1) := by rw [Real.rpow_one]
        _ = y ^ (1 + (p - 1)) := (Real.rpow_add hpos 1 (p - 1)).symm
        _ = y ^ p := by ring_nf
  · push Not at hy
    simp only [sgnR, not_le.mpr hy, ↓reduceIte, neg_one_mul, abs_of_neg hy]
    have hpos : 0 < -y := neg_pos.mpr hy
    calc y * -((-y) ^ (p - 1)) = (-y) * (-y) ^ (p - 1) := by ring
      _ = (-y) ^ (1 : ℝ) * (-y) ^ (p - 1) := by rw [Real.rpow_one]
      _ = (-y) ^ (1 + (p - 1)) := (Real.rpow_add hpos 1 (p - 1)).symm
      _ = (-y) ^ p := by ring_nf

private lemma holderConj_of_gt_one {p : ℝ} (hp : 1 < p) : p.HolderConjugate (p / (p - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨hp, ?_⟩
  have h1 : p ≠ 0 := by linarith
  have h2 : p - 1 ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

private lemma ofReal_ne_zero_of_pos {p : ℝ} (hp : 0 < p) : ENNReal.ofReal p ≠ 0 :=
  (ENNReal.ofReal_pos.mpr hp).ne'

private lemma enorm_rpow_eq_ofReal_abs_rpow {p : ℝ} (hp : 0 ≤ p) (y : ℝ) :
    ‖y‖ₑ ^ p = ENNReal.ofReal (|y| ^ p) := by
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg y) hp]

private lemma integrable_abs_rpow_of_memLp {p : ℝ} (hp : 0 < p) {f : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ01) :
    Integrable (fun t => |f t| ^ p) μ01 := by
  have h := hf.integrable_norm_rpow (ofReal_ne_zero_of_pos hp) ENNReal.ofReal_ne_top
  simpa [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using h

private lemma norm_rpow_eq_lintegral {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 0 < p)
    (x : Lp01 p) {f : ℝ → ℝ} (hxf : (x : ℝ → ℝ) =ᵐ[μ01] f) :
    ENNReal.ofReal (‖x‖ ^ p) = ∫⁻ t, ENNReal.ofReal (|f t| ^ p) ∂μ01 := by
  have hp0 : ENNReal.ofReal p ≠ 0 := ofReal_ne_zero_of_pos hp
  have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htp : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hlt : eLpNorm (x : ℝ → ℝ) (ENNReal.ofReal p) μ01 ≠ ∞ :=
    (Lp.memLp x).eLpNorm_ne_top
  rw [Lp.norm_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
    ENNReal.ofReal_toReal hlt, eLpNorm_congr_ae hxf,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hpt, htp]
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  refine lintegral_congr fun t => enorm_rpow_eq_ofReal_abs_rpow hp.le (f t)

private lemma norm_rpow_eq_integral {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 0 < p)
    (x : Lp01 p) {f : ℝ → ℝ} (hxf : (x : ℝ → ℝ) =ᵐ[μ01] f) :
    ‖x‖ ^ p = ∫ t, |f t| ^ p ∂μ01 := by
  have hmem : MemLp f (ENNReal.ofReal p) μ01 := (Lp.memLp x).ae_eq hxf
  have hint : Integrable (fun t => |f t| ^ p) μ01 := integrable_abs_rpow_of_memLp hp hmem
  have hnn : 0 ≤ᵐ[μ01] fun t => |f t| ^ p :=
    Eventually.of_forall fun t => Real.rpow_nonneg (abs_nonneg _) _
  rw [integral_eq_lintegral_of_nonneg_ae hnn hint.aestronglyMeasurable,
    ← norm_rpow_eq_lintegral hp x hxf,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg x) p)]

private lemma indicator_abs_rpow {p : ℝ} (hp : 0 < p) (S : Set ℝ) (f : ℝ → ℝ) (t : ℝ) :
    |S.indicator f t| ^ p = S.indicator (fun t => |f t| ^ p) t := by
  by_cases ht : t ∈ S
  · simp [ht]
  · simp [ht, Real.zero_rpow hp.ne']

private lemma exists_delta_setIntegral_lt {h : ℝ → ℝ}
    (hm : Measurable h) (hnn : ∀ t, 0 ≤ h t) (hint : Integrable h μ01)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ E : Set ℝ, MeasurableSet E → (μ01 E).toReal < δ →
      ∫ t in E, h t ∂μ01 < ε := by
  let g : ℕ → ℝ → ℝ := fun K t => if h t ≤ (K : ℝ) then 0 else h t
  have hg_meas : ∀ K, AEStronglyMeasurable (g K) μ01 := fun K =>
    (measurable_const.ite (hm measurableSet_Iic) hm).aestronglyMeasurable
  have hg_bound : ∀ K, ∀ᵐ t ∂μ01, ‖g K t‖ ≤ h t := fun K =>
    Eventually.of_forall fun t => by
      dsimp only [g]
      split_ifs
      · simp [hnn t]
      · rw [Real.norm_of_nonneg (hnn t)]
  have hg_lim : ∀ᵐ t ∂μ01, Tendsto (fun K : ℕ => g K t) atTop (nhds 0) :=
    Eventually.of_forall fun t => by
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (h t)) fun K hK => ?_
      dsimp only [g]
      rw [if_pos (le_trans (Nat.le_ceil (h t)) (Nat.cast_le.mpr hK))]
  have htend : Tendsto (fun K : ℕ => ∫ t, g K t ∂μ01) atTop (nhds (∫ _t, (0 : ℝ) ∂μ01)) :=
    tendsto_integral_of_dominated_convergence h hg_meas hint hg_bound hg_lim
  rw [integral_zero] at htend
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htend (ε / 2) hhalf)
  have hK_lt : ∫ t, g K t ∂μ01 < ε / 2 := by
    have := hK K le_rfl
    rw [Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have hK1_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  refine ⟨ε / (2 * ((K : ℝ) + 1)), by positivity, fun E hE hμE => ?_⟩
  have hpt : ∀ t, E.indicator h t ≤ E.indicator (fun _ => (K : ℝ) + 1) t + g K t := fun t => by
    by_cases ht : t ∈ E
    · simp only [Set.indicator_of_mem ht, g]
      split_ifs with hle
      · linarith
      · linarith
    · simp only [Set.indicator_of_notMem ht, zero_add, g]
      split_ifs
      · exact le_rfl
      · exact hnn t
  have hgK_int : Integrable (g K) μ01 :=
    hint.mono' (hg_meas K) (hg_bound K)
  have hconst_int : Integrable (E.indicator (fun _ : ℝ => (K : ℝ) + 1)) μ01 :=
    (integrable_const ((K : ℝ) + 1)).indicator hE
  rw [← integral_indicator hE]
  calc ∫ t, E.indicator h t ∂μ01
      ≤ ∫ t, (E.indicator (fun _ => (K : ℝ) + 1) t + g K t) ∂μ01 :=
        integral_mono (hint.indicator hE) (hconst_int.add hgK_int) hpt
    _ = (∫ t, E.indicator (fun _ => (K : ℝ) + 1) t ∂μ01) + ∫ t, g K t ∂μ01 :=
        integral_add hconst_int hgK_int
    _ = (μ01 E).toReal * ((K : ℝ) + 1) + ∫ t, g K t ∂μ01 := by
        rw [integral_indicator hE, setIntegral_const, smul_eq_mul, Measure.real]
    _ < (ε / (2 * ((K : ℝ) + 1))) * ((K : ℝ) + 1) + ε / 2 := by
        gcongr
    _ = ε := by field_simp [hK1_pos.ne']; ring

private lemma exists_seq_norm_one_integral_lt {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (M : Submodule ℝ (Lp01 p))
    (hnot : ¬ ∃ C : ℝ, ∀ x : M, ‖x‖ ≤ C * ∫ t in Set.Ioo (0 : ℝ) 1, |(x : Lp01 p) t|) :
    ∃ x : ℕ → M, (∀ n, ‖x n‖ = 1) ∧ ∀ n, ∫ t, |(x n : Lp01 p) t| ∂μ01 < 1 / ((n : ℝ) + 1) := by
  have hall : ∀ n : ℕ, ∃ x : M, ‖x‖ = 1 ∧ ∫ t, |(x : Lp01 p) t| ∂μ01 < 1 / ((n : ℝ) + 1) := by
    intro n
    push Not at hnot
    obtain ⟨y, hy⟩ := hnot ((n : ℝ) + 1)
    have hnn : 0 ≤ ∫ t, |(y : Lp01 p) t| ∂μ01 :=
      integral_nonneg fun _ => abs_nonneg _
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt (mul_nonneg hn1.le hnn) hy
    refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy_pos.ne']
    · have hcoe : ((‖y‖⁻¹ • y : M) : Lp01 p) =ᵐ[μ01] fun t => ‖y‖⁻¹ * (y : Lp01 p) t :=
        Lp.coeFn_smul ‖y‖⁻¹ (y : Lp01 p)
      have habs : (fun t => |((‖y‖⁻¹ • y : M) : Lp01 p) t|) =ᵐ[μ01]
          fun t => ‖y‖⁻¹ * |(y : Lp01 p) t| :=
        hcoe.mono fun t ht => by
          dsimp only at ht ⊢
          rw [ht, abs_mul, abs_of_nonneg (inv_nonneg.mpr hy_pos.le)]
      rw [integral_congr_ae habs, integral_const_mul]
      have hdiv : ‖y‖⁻¹ * ∫ t, |(y : Lp01 p) t| ∂μ01 =
          (∫ t, |(y : Lp01 p) t| ∂μ01) / ‖y‖ := by rw [inv_mul_eq_div]
      rw [hdiv, div_lt_div_iff₀ hy_pos hn1]
      linarith
  choose x hx1 hx2 using hall
  exact ⟨x, hx1, hx2⟩

private lemma tail_bounds {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (u : Lp01 p) {f : ℝ → ℝ} (huf : (u : ℝ → ℝ) =ᵐ[μ01] f) (hm : Measurable f)
    {η : ℝ} (hη : ∫ t, |f t| ∂μ01 < η) :
    let B := {t : ℝ | 1 < |f t|}
    MeasurableSet B ∧ (μ01 B).toReal < η ∧ ∫ t in Bᶜ, |f t| ^ p ∂μ01 < η := by
  have hmem : MemLp f (ENNReal.ofReal p) μ01 := (Lp.memLp u).ae_eq huf
  have hint1 : Integrable (fun t => |f t|) μ01 :=
    (hmem.integrable (Fact.out : 1 ≤ ENNReal.ofReal p)).norm
  have hintp : Integrable (fun t => |f t| ^ p) μ01 := integrable_abs_rpow_of_memLp (by linarith) hmem
  intro B
  have hB : MeasurableSet B := measurableSet_lt measurable_const hm.abs
  refine ⟨hB, ?_, ?_⟩
  · have hsub : B ⊆ {t : ℝ | 1 ≤ |f t|} := fun t ht => le_of_lt (show 1 < |f t| from ht)
    have hmarkov : 1 * μ01.real {t : ℝ | 1 ≤ |f t|} ≤ ∫ t, |f t| ∂μ01 :=
      mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) hint1 1
    have hle : (μ01 B).toReal ≤ μ01.real {t : ℝ | 1 ≤ |f t|} := by
      simp only [Measure.real]
      exact ENNReal.toReal_mono (measure_ne_top μ01 _) (measure_mono hsub)
    linarith
  · have hpt : ∀ t, Bᶜ.indicator (fun t => |f t| ^ p) t ≤ |f t| := fun t => by
      by_cases ht : t ∈ Bᶜ
      · rw [Set.indicator_of_mem ht]
        have hle1 : |f t| ≤ 1 := not_lt.mp ht
        by_cases h0 : |f t| = 0
        · simp [h0, Real.zero_rpow (by linarith : p ≠ 0)]
        · have hpos : 0 < |f t| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
          calc |f t| ^ p ≤ |f t| ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hpos hle1 hp.le
            _ = |f t| := Real.rpow_one _
      · rw [Set.indicator_of_notMem ht]; exact abs_nonneg _
    rw [← integral_indicator hB.compl]
    exact lt_of_le_of_lt (integral_mono (hintp.indicator hB.compl) hint1 hpt) hη

private theorem kadec_pelczynski : OMA.R_mo_501037_R2.H1 := by
  intro p hpFact hp1 hp2 M hM hnot
  have hp0 : 0 < p := by linarith
  have hp0' : ENNReal.ofReal p ≠ 0 := ofReal_ne_zero_of_pos hp0
  have hpt' : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have htp : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  let q : ℝ := p / (p - 1)
  have hpq : p.HolderConjugate q := holderConj_of_gt_one hp1
  have hq1 : 1 < q := hpq.symm.lt
  have hq0 : 0 < q := by linarith
  have hpq_mul : (p - 1) * q = p := by
    dsimp only [q]
    have hne : p - 1 ≠ 0 := by linarith
    field_simp [hne]
  -- Step 1: Normalized sequence with L1 norm -> 0
  obtain ⟨x, hx_norm, hx_L1⟩ := exists_seq_norm_one_integral_lt M hnot
  let f : ℕ → ℝ → ℝ := fun n => (Lp.aestronglyMeasurable (x n : Lp01 p)).mk (x n : Lp01 p)
  have hf_sm : ∀ n, StronglyMeasurable (f n) := fun n =>
    (Lp.aestronglyMeasurable (x n : Lp01 p)).stronglyMeasurable_mk
  have hf_m : ∀ n, Measurable (f n) := fun n => (hf_sm n).measurable
  have hxf : ∀ n, ((x n : Lp01 p) : ℝ → ℝ) =ᵐ[μ01] f n := fun n =>
    (Lp.aestronglyMeasurable (x n : Lp01 p)).ae_eq_mk
  have hf_mem : ∀ n, MemLp (f n) (ENNReal.ofReal p) μ01 := fun n =>
    (Lp.memLp (x n : Lp01 p)).ae_eq (hxf n)
  have hf_intp : ∀ n, Integrable (fun t => |f n t| ^ p) μ01 := fun n =>
    integrable_abs_rpow_of_memLp hp0 (hf_mem n)
  let B : ℕ → Set ℝ := fun n => {t : ℝ | 1 < |f n t|}
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n =>
    measurableSet_lt measurable_const (hf_m n).abs
  have hB_bounds : ∀ n, (μ01 (B n)).toReal < 1 / ((n : ℝ) + 1) ∧
      ∫ t in (B n)ᶜ, |f n t| ^ p ∂μ01 < 1 / ((n : ℝ) + 1) := by
    intro n
    have hL1 : ∫ t, |f n t| ∂μ01 < 1 / ((n : ℝ) + 1) := by
      have hae : (fun t => |((x n : Lp01 p) : ℝ → ℝ) t|) =ᵐ[μ01] fun t => |f n t| :=
        (hxf n).mono fun t ht => by dsimp only; rw [ht]
      rw [← integral_congr_ae hae]
      exact hx_L1 n
    exact (tail_bounds hp1 (x n : Lp01 p) (hxf n) (hf_m n) hL1).2
  -- Step 2: Gliding-hump subsequence
  let e : ℕ → ℝ := fun k => (1 / 1024 : ℝ) * (1 / 4 : ℝ) ^ k
  let r : ℕ → ℝ := fun k => (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ k
  have he_pos : ∀ k, 0 < e k := fun k => by positivity
  have hr_pos : ∀ k, 0 < r k := fun k => by positivity
  have hr_le_one : ∀ k, r k ≤ 1 := fun k => by
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [r]; linarith
  have hstep : ∀ (k : ℕ) (prev : Fin k → ℕ),
      ∃ m : ℕ, 1 / ((m : ℝ) + 1) < e k ∧
        ∀ j : Fin k, ∫ t in B m, |f (prev j) t| ^ p ∂μ01 < e k := by
    intro k prev
    have hdel : ∀ j : Fin k, ∃ δ : ℝ, 0 < δ ∧
        ∀ E : Set ℝ, MeasurableSet E → (μ01 E).toReal < δ →
          ∫ t in E, |f (prev j) t| ^ p ∂μ01 < e k := fun j =>
      exists_delta_setIntegral_lt ((hf_m (prev j)).abs.pow_const p)
        (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (hf_intp (prev j)) (he_pos k)
    choose δ hδ_pos hδ_lt using hdel
    have hex_δ : ∃ d : ℝ, 0 < d ∧ d ≤ e k ∧ ∀ j : Fin k, d ≤ δ j := by
      cases k with
      | zero => exact ⟨e 0, he_pos 0, le_rfl, fun j => Fin.elim0 j⟩
      | succ k' =>
        let s : Finset ℝ := insert (e (k' + 1)) (Finset.univ.image δ)
        have hsne : s.Nonempty := Finset.insert_nonempty _ _
        refine ⟨s.min' hsne, ?_, Finset.min'_le _ _ (Finset.mem_insert_self _ _), fun j => ?_⟩
        · have hmem := Finset.min'_mem s hsne
          rcases Finset.mem_insert.mp hmem with h | h
          · rw [h]; exact he_pos (k' + 1)
          · rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
            rw [← hj]
            exact hδ_pos j
        · exact Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem δ (Finset.mem_univ j)))
    obtain ⟨d, hd_pos, hd_le_e, hd_le_δ⟩ := hex_δ
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hd_pos
    refine ⟨m, lt_of_lt_of_le hm hd_le_e, fun j => ?_⟩
    exact hδ_lt j (B m) (hB_meas m) (lt_of_lt_of_le (lt_trans (hB_bounds m).1 hm) (hd_le_δ j))
  let next : (k : ℕ) → (Fin k → ℕ) → ℕ := fun k prev => Classical.choose (hstep k prev)
  have hnext : ∀ (k : ℕ) (prev : Fin k → ℕ),
      1 / ((next k prev : ℝ) + 1) < e k ∧
        ∀ j : Fin k, ∫ t in B (next k prev), |f (prev j) t| ^ p ∂μ01 < e k :=
    fun k prev => Classical.choose_spec (hstep k prev)
  let seq : (k : ℕ) → Fin k → ℕ :=
    Nat.rec Fin.elim0 (fun k prev => Fin.snoc prev (next k prev))
  let idx : ℕ → ℕ := fun k => next k (seq k)
  have hseq_eq : ∀ (k : ℕ) (j : Fin k), seq k j = idx j.1 := by
    intro k
    induction k with
    | zero => intro j; exact Fin.elim0 j
    | succ k ih =>
      intro j
      refine Fin.lastCases ?_ ?_ j
      · simp only [seq, Fin.snoc_last, Fin.val_last, idx]
      · intro i
        simp only [seq, Fin.snoc_castSucc, Fin.val_castSucc]
        exact ih i
  have hidx_self : ∀ k, 1 / ((idx k : ℝ) + 1) < e k := fun k => (hnext k (seq k)).1
  have hidx_pair : ∀ j k, j < k → ∫ t in B (idx k), |f (idx j) t| ^ p ∂μ01 < e k := by
    intro j k hjk
    have := (hnext k (seq k)).2 ⟨j, hjk⟩
    rwa [hseq_eq k ⟨j, hjk⟩] at this
  let u : ℕ → M := fun k => x (idx k)
  let g : ℕ → ℝ → ℝ := fun k => f (idx k)
  let E : ℕ → Set ℝ := fun k => B (idx k)
  let A : ℕ → Set ℝ := fun k => E k \ ⋃ m : ℕ, E (k + 1 + m)
  have hE_meas : ∀ k, MeasurableSet (E k) := fun k => hB_meas (idx k)
  have hA_meas : ∀ k, MeasurableSet (A k) := fun k =>
    (hE_meas k).diff (MeasurableSet.iUnion fun m => hE_meas (k + 1 + m))
  have hA_disj : Pairwise (Function.onFun Disjoint A) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    intro t htj htk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have heq : j + 1 + (k - j - 1) = k := by omega
      have hmem : t ∈ E (j + 1 + (k - j - 1)) := by rw [heq]; exact htk.1
      exact htj.2 (Set.mem_iUnion.mpr ⟨k - j - 1, hmem⟩)
    · have heq : k + 1 + (j - k - 1) = j := by omega
      have hmem : t ∈ E (k + 1 + (j - k - 1)) := by rw [heq]; exact htj.1
      exact htk.2 (Set.mem_iUnion.mpr ⟨j - k - 1, hmem⟩)
  have hg_m : ∀ k, Measurable (g k) := fun k => hf_m (idx k)
  have hug : ∀ k, ((u k : Lp01 p) : ℝ → ℝ) =ᵐ[μ01] g k := fun k => hxf (idx k)
  have hg_mem : ∀ k, MemLp (g k) (ENNReal.ofReal p) μ01 := fun k => hf_mem (idx k)
  have hg_intp : ∀ k, Integrable (fun t => |g k t| ^ p) μ01 := fun k => hf_intp (idx k)
  -- Step 3: Truncations v k and remainders w k
  let v : ℕ → Lp01 p := fun k => MemLp.toLp ((A k).indicator (g k)) ((hg_mem k).indicator (hA_meas k))
  let w : ℕ → Lp01 p := fun k => (u k : Lp01 p) - v k
  have hv_ae : ∀ k, ((v k : Lp01 p) : ℝ → ℝ) =ᵐ[μ01] (A k).indicator (g k) := fun k =>
    MemLp.coeFn_toLp _
  have hw_ae : ∀ k, ((w k : Lp01 p) : ℝ → ℝ) =ᵐ[μ01] (A k)ᶜ.indicator (g k) := fun k => by
    filter_upwards [Lp.coeFn_sub (u k : Lp01 p) (v k), hug k, hv_ae k] with t hsub hu hv
    rw [hsub, Pi.sub_apply, hu, hv]
    by_cases ht : t ∈ A k <;> simp [ht]
  have hv_norm_rpow : ∀ k, ‖v k‖ ^ p = ∫ t in A k, |g k t| ^ p ∂μ01 := by
    intro k
    rw [norm_rpow_eq_integral hp0 (v k) (hv_ae k)]
    simp_rw [indicator_abs_rpow hp0 (A k) (g k)]
    exact integral_indicator (hA_meas k)
  have hw_norm_rpow : ∀ k, ‖w k‖ ^ p = ∫ t in (A k)ᶜ, |g k t| ^ p ∂μ01 := by
    intro k
    rw [norm_rpow_eq_integral hp0 (w k) (hw_ae k)]
    simp_rw [indicator_abs_rpow hp0 (A k)ᶜ (g k)]
    exact integral_indicator (hA_meas k).compl
  have hw_le_r : ∀ k, ‖w k‖ ≤ r k := by
    intro k
    have hcompl : (A k)ᶜ ⊆ (E k)ᶜ ∪ ⋃ m : ℕ, E (k + 1 + m) := by
      intro t ht
      by_cases hE : t ∈ E k
      · right
        by_contra hU
        exact ht ⟨hE, hU⟩
      · left; exact hE
    have hnn_g : 0 ≤ᵐ[μ01] fun t => |g k t| ^ p :=
      Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _
    have hlint_le : ∫⁻ t in (A k)ᶜ, ENNReal.ofReal (|g k t| ^ p) ∂μ01 ≤
        ENNReal.ofReal (e k) + ∑' m : ℕ, ENNReal.ofReal (e (k + 1 + m)) := by
      calc ∫⁻ t in (A k)ᶜ, ENNReal.ofReal (|g k t| ^ p) ∂μ01
          ≤ ∫⁻ t in (E k)ᶜ ∪ ⋃ m : ℕ, E (k + 1 + m), ENNReal.ofReal (|g k t| ^ p) ∂μ01 :=
            lintegral_mono_set hcompl
        _ ≤ (∫⁻ t in (E k)ᶜ, ENNReal.ofReal (|g k t| ^ p) ∂μ01) +
            ∫⁻ t in ⋃ m : ℕ, E (k + 1 + m), ENNReal.ofReal (|g k t| ^ p) ∂μ01 :=
            lintegral_union_le _ _ _
        _ ≤ (∫⁻ t in (E k)ᶜ, ENNReal.ofReal (|g k t| ^ p) ∂μ01) +
            ∑' m : ℕ, ∫⁻ t in E (k + 1 + m), ENNReal.ofReal (|g k t| ^ p) ∂μ01 :=
            add_le_add_right (lintegral_iUnion_le _ _) _
        _ ≤ ENNReal.ofReal (e k) + ∑' m : ℕ, ENNReal.ofReal (e (k + 1 + m)) := by
            refine add_le_add ?_ (ENNReal.tsum_le_tsum fun m => ?_)
            · have hlt : ∫ t in (E k)ᶜ, |g k t| ^ p ∂μ01 < e k :=
                lt_trans (hB_bounds (idx k)).2 (hidx_self k)
              rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hnn_g)
                (hg_intp k).aestronglyMeasurable.restrict] at hlt
              have hfin : ∫⁻ t in (E k)ᶜ, ENNReal.ofReal (|g k t| ^ p) ∂μ01 ≠ ∞ := by
                have := (hg_intp k).integrableOn (s := (E k)ᶜ)
                have h := this.hasFiniteIntegral
                rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_ae hnn_g)] at h
                exact h.ne
              calc ∫⁻ t in (E k)ᶜ, ENNReal.ofReal (|g k t| ^ p) ∂μ01
                  = ENNReal.ofReal (∫⁻ t in (E k)ᶜ, ENNReal.ofReal (|g k t| ^ p) ∂μ01).toReal :=
                    (ENNReal.ofReal_toReal hfin).symm
                _ ≤ ENNReal.ofReal (e k) := ENNReal.ofReal_le_ofReal hlt.le
            · have hlt : ∫ t in E (k + 1 + m), |g k t| ^ p ∂μ01 < e (k + 1 + m) :=
                hidx_pair k (k + 1 + m) (by omega)
              rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hnn_g)
                (hg_intp k).aestronglyMeasurable.restrict] at hlt
              have hfin : ∫⁻ t in E (k + 1 + m), ENNReal.ofReal (|g k t| ^ p) ∂μ01 ≠ ∞ := by
                have := (hg_intp k).integrableOn (s := E (k + 1 + m))
                have h := this.hasFiniteIntegral
                rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_ae hnn_g)] at h
                exact h.ne
              calc ∫⁻ t in E (k + 1 + m), ENNReal.ofReal (|g k t| ^ p) ∂μ01
                  = ENNReal.ofReal (∫⁻ t in E (k + 1 + m), ENNReal.ofReal (|g k t| ^ p) ∂μ01).toReal :=
                    (ENNReal.ofReal_toReal hfin).symm
                _ ≤ ENNReal.ofReal (e (k + 1 + m)) := ENNReal.ofReal_le_ofReal hlt.le
    have hsum_e : Summable fun m : ℕ => e (k + 1 + m) := by
      have heq : (fun m : ℕ => e (k + 1 + m)) = fun m => (e k * (1 / 4 : ℝ)) * (1 / 4 : ℝ) ^ m := by
        ext m; dsimp only [e]; ring
      rw [heq]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htsum_eq : ∑' m : ℕ, e (k + 1 + m) = (1 / 3 : ℝ) * e k := by
      have heq : (fun m : ℕ => e (k + 1 + m)) = fun m => (e k * (1 / 4 : ℝ)) * (1 / 4 : ℝ) ^ m := by
        ext m; dsimp only [e]; ring
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    have hofReal_sum : ENNReal.ofReal (e k) + ∑' m : ℕ, ENNReal.ofReal (e (k + 1 + m)) =
        ENNReal.ofReal ((4 / 3 : ℝ) * e k) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => (he_pos _).le) hsum_e,
        ← ENNReal.ofReal_add (he_pos k).le (tsum_nonneg fun m => (he_pos _).le), htsum_eq]
      congr 1; ring
    have hle_rp : ‖w k‖ ^ p ≤ (r k) ^ p := by
      have h1 : ‖w k‖ ^ p ≤ (4 / 3 : ℝ) * e k := by
        have hfin : ∫⁻ t in (A k)ᶜ, ENNReal.ofReal (|g k t| ^ p) ∂μ01 ≠ ∞ := by
          have := (hg_intp k).integrableOn (s := (A k)ᶜ)
          have h := this.hasFiniteIntegral
          rw [hasFiniteIntegral_iff_ofReal (ae_restrict_of_ae hnn_g)] at h
          exact h.ne
        rw [hw_norm_rpow, integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hnn_g)
          (hg_intp k).aestronglyMeasurable.restrict]
        have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hlint_le.trans_eq hofReal_sum)
        rwa [ENNReal.toReal_ofReal (by positivity)] at h2
      have h2 : (4 / 3 : ℝ) * e k ≤ (r k) ^ 2 := by
        dsimp only [e, r]
        have hsq : ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) k]
      have h3 : (r k) ^ (2 : ℝ) ≤ (r k) ^ p :=
        Real.rpow_le_rpow_of_exponent_ge (hr_pos k) (hr_le_one k) hp2.le
      rw [Real.rpow_two] at h3
      exact h1.trans (h2.trans h3)
    have := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hle_rp (one_div_nonneg.mpr hp0.le)
    simpa [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (hr_pos k).le, hp0.ne'] using this
  have hr_le_16 : ∀ k, r k ≤ 1 / 16 := fun k => by
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    dsimp only [r]; linarith
  have hv_ge_half : ∀ k, (1 / 2 : ℝ) ≤ ‖v k‖ := by
    intro k
    have h1 : ‖(u k : Lp01 p)‖ = 1 := hx_norm (idx k)
    have htri : ‖(u k : Lp01 p)‖ ≤ ‖v k‖ + ‖w k‖ := by
      have : (u k : Lp01 p) = v k + w k := by dsimp only [w]; abel
      rw [this]; exact norm_add_le _ _
    linarith [hw_le_r k, hr_le_16 k]
  have hv_pos : ∀ k, 0 < ‖v k‖ := fun k => lt_of_lt_of_le (by norm_num) (hv_ge_half k)
  have hv_le_one : ∀ k, ‖v k‖ ≤ 1 := by
    intro k
    have h1 : ‖(u k : Lp01 p)‖ = 1 := hx_norm (idx k)
    have hle : ‖v k‖ ^ p ≤ ‖(u k : Lp01 p)‖ ^ p := by
      rw [hv_norm_rpow k, norm_rpow_eq_integral hp0 (u k : Lp01 p) (hug k)]
      exact setIntegral_le_integral (hg_intp k) (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    rw [h1, Real.one_rpow] at hle
    have := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hle (one_div_nonneg.mpr hp0.le)
    simpa [← Real.rpow_mul (norm_nonneg _), hp0.ne'] using this
  -- Step 4: Disjoint-support synthesis T0 : lp ->L[R] Lp01 p
  have hfin_sum_norm : ∀ (s : Finset ℕ) (c : ℕ → ℝ),
      ‖∑ k ∈ s, c k • v k‖ ^ p = ∑ k ∈ s, |c k| ^ p * ‖v k‖ ^ p := by
    intro s c
    have hsum_ae : ((∑ k ∈ s, c k • v k : Lp01 p) : ℝ → ℝ) =ᵐ[μ01]
        fun t => ∑ k ∈ s, c k * (A k).indicator (g k) t := by
      induction s using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact Lp.coeFn_zero ℝ (ENNReal.ofReal p) μ01
      | cons a s ha ih =>
        simp only [Finset.sum_cons]
        filter_upwards [Lp.coeFn_add (c a • v a) (∑ k ∈ s, c k • v k),
          Lp.coeFn_smul (c a) (v a), hv_ae a, ih] with t hadd hsmul hva hih
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hva, hih]
    have hpt : ∀ t, |∑ k ∈ s, c k * (A k).indicator (g k) t| ^ p =
        ∑ k ∈ s, |c k| ^ p * (A k).indicator (fun t => |g k t| ^ p) t := by
      intro t
      by_cases hex : ∃ k ∈ s, t ∈ A k
      · obtain ⟨k₀, hk₀s, hk₀t⟩ := hex
        have hother : ∀ k ∈ s, k ≠ k₀ → t ∉ A k := fun k _ hne hkt =>
          (Set.disjoint_left.mp (hA_disj hne) hkt hk₀t)
        rw [Finset.sum_eq_single k₀ (fun k hks hne => by simp [hother k hks hne])
            (fun h => absurd hk₀s h),
          Finset.sum_eq_single k₀ (fun k hks hne => by simp [hother k hks hne])
            (fun h => absurd hk₀s h)]
        simp only [Set.indicator_of_mem hk₀t, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
      · push Not at hex
        have hzero : ∀ k ∈ s, t ∉ A k := hex
        have hL : ∑ k ∈ s, c k * (A k).indicator (g k) t = 0 :=
          Finset.sum_eq_zero fun k hks => by simp [hzero k hks]
        have hR : ∑ k ∈ s, |c k| ^ p * (A k).indicator (fun t => |g k t| ^ p) t = 0 :=
          Finset.sum_eq_zero fun k hks => by simp [hzero k hks]
        rw [hL, hR, abs_zero, Real.zero_rpow hp0.ne']
    rw [norm_rpow_eq_integral hp0 _ hsum_ae]
    simp_rw [hpt]
    rw [integral_finsetSum s fun k _ => ((hg_intp k).indicator (hA_meas k)).const_mul _]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul, integral_indicator (hA_meas k), hv_norm_rpow k]
  have hfin_sum_le : ∀ (s : Finset ℕ) (c : ℕ → ℝ),
      ‖∑ k ∈ s, c k • v k‖ ^ p ≤ ∑ k ∈ s, |c k| ^ p := by
    intro s c
    rw [hfin_sum_norm s c]
    refine Finset.sum_le_sum fun k _ => ?_
    have hv1 : ‖v k‖ ^ p ≤ 1 := by
      simpa using Real.rpow_le_rpow (norm_nonneg _) (hv_le_one k) hp0.le
    calc |c k| ^ p * ‖v k‖ ^ p ≤ |c k| ^ p * 1 :=
          mul_le_mul_of_nonneg_left hv1 (Real.rpow_nonneg (abs_nonneg _) _)
      _ = |c k| ^ p := mul_one _
  have hT_summable : ∀ a : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p),
      ∃ z : Lp01 p, HasSum (fun k => a k • v k) z ∧ ‖z‖ ≤ ‖a‖ := by
    intro a
    have ha_sum : Summable fun k => |a k| ^ p := by
      have h := (lp.memℓp a).summable (by rwa [htp])
      simpa [htp, Real.norm_eq_abs] using h
    have ha_norm_p : ∑' k, |a k| ^ p = ‖a‖ ^ p := by
      have h := lp.norm_eq_tsum_rpow (by rwa [htp]) a
      rw [htp] at h
      have hnn : 0 ≤ ∑' k, ‖a k‖ ^ p := tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
      have hpow : ‖a‖ ^ p = ∑' k, ‖a k‖ ^ p := by
        rw [h, ← Real.rpow_mul hnn, one_div_mul_cancel hp0.ne', Real.rpow_one]
      simpa [Real.norm_eq_abs] using hpow.symm
    have hnorm_le_fin : ∀ s : Finset ℕ, ‖∑ k ∈ s, a k • v k‖ ≤ (∑ k ∈ s, |a k| ^ p) ^ (1 / p) := by
      intro s
      have := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) (hfin_sum_le s a)
        (one_div_nonneg.mpr hp0.le)
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one] at this
      exact this
    have hcauchy : CauchySeq fun N : ℕ => ∑ k ∈ Finset.range N, a k • v k := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hcs : CauchySeq fun N : ℕ => ∑ k ∈ Finset.range N, |a k| ^ p :=
        ha_sum.hasSum.tendsto_sum_nat.cauchySeq
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcs (ε ^ p) (Real.rpow_pos_of_pos hε p)
      refine ⟨N, fun m hm n hn => ?_⟩
      wlog hmn : m ≤ n generalizing m n
      · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
      rw [dist_eq_norm]
      have hsub : (∑ k ∈ Finset.range m, a k • v k) - ∑ k ∈ Finset.range n, a k • v k =
          -(∑ k ∈ Finset.Ico m n, a k • v k) := by
        have := Finset.sum_range_add_sum_Ico (fun k => a k • v k) hmn
        rw [← this]; abel
      rw [hsub, norm_neg]
      have htail : ∑ k ∈ Finset.Ico m n, |a k| ^ p < ε ^ p := by
        have hd := hN n hn m hm
        rw [Real.dist_eq] at hd
        have heq : (∑ k ∈ Finset.range n, |a k| ^ p) - ∑ k ∈ Finset.range m, |a k| ^ p =
            ∑ k ∈ Finset.Ico m n, |a k| ^ p := by
          have := Finset.sum_range_add_sum_Ico (fun k => |a k| ^ p) hmn
          linarith
        rw [heq] at hd
        exact lt_of_le_of_lt (le_abs_self _) hd
      calc ‖∑ k ∈ Finset.Ico m n, a k • v k‖
          ≤ (∑ k ∈ Finset.Ico m n, |a k| ^ p) ^ (1 / p) := hnorm_le_fin _
        _ < (ε ^ p) ^ (1 / p) := Real.rpow_lt_rpow
            (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) htail (one_div_pos.mpr hp0)
        _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hhs : HasSum (fun k => a k • v k) z := by
      rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
      intro ε hε
      have hε2 : 0 < ε / 2 := half_pos hε
      obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hz (ε / 2) hε2
      have hcs : CauchySeq fun N : ℕ => ∑ k ∈ Finset.range N, |a k| ^ p :=
        ha_sum.hasSum.tendsto_sum_nat.cauchySeq
      have htail_eps : ∀ N : ℕ, ∃ M ≥ N, ∀ s : Finset ℕ, Finset.range M ⊆ s →
          ∑ k ∈ s \ Finset.range M, |a k| ^ p < (ε / 2) ^ p := by
        intro N
        have ht := ha_sum.tendsto_sum_tsum_nat
        obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp ht ((ε / 2) ^ p) (Real.rpow_pos_of_pos hε2 p))
        refine ⟨max N M, le_max_left _ _, fun s hs => ?_⟩
        have hM' := hM (max N M) (le_max_right _ _)
        rw [Real.dist_eq] at hM'
        have hsub : (∑ k ∈ s, |a k| ^ p) - ∑ k ∈ Finset.range (max N M), |a k| ^ p =
            ∑ k ∈ s \ Finset.range (max N M), |a k| ^ p := by
          rw [← Finset.sum_sdiff hs]; ring
        have hle_tsum : ∑ k ∈ s, |a k| ^ p ≤ ∑' k, |a k| ^ p :=
          ha_sum.sum_le_tsum s fun _ _ => Real.rpow_nonneg (abs_nonneg _) _
        rw [← hsub]
        have : ∑' k, |a k| ^ p - ∑ k ∈ Finset.range (max N M), |a k| ^ p < (ε / 2) ^ p := by
          rw [abs_sub_comm] at hM'
          exact lt_of_le_of_lt (le_abs_self _) hM'
        linarith
      obtain ⟨N2, hN2_ge, hN2⟩ := htail_eps N1
      refine ⟨Finset.range N2, fun s hs => ?_⟩
      rw [dist_eq_norm]
      have hsplit : ∑ k ∈ s, a k • v k - z =
          (∑ k ∈ s \ Finset.range N2, a k • v k) + (∑ k ∈ Finset.range N2, a k • v k - z) := by
        rw [← Finset.sum_sdiff hs]; abel
      rw [hsplit]
      have hb1 : ‖∑ k ∈ s \ Finset.range N2, a k • v k‖ < ε / 2 := by
        calc ‖∑ k ∈ s \ Finset.range N2, a k • v k‖
            ≤ (∑ k ∈ s \ Finset.range N2, |a k| ^ p) ^ (1 / p) := hnorm_le_fin _
          _ < ((ε / 2) ^ p) ^ (1 / p) := Real.rpow_lt_rpow
              (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (hN2 s hs)
              (one_div_pos.mpr hp0)
          _ = ε / 2 := by rw [← Real.rpow_mul hε2.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
      have hb2 : ‖∑ k ∈ Finset.range N2, a k • v k - z‖ < ε / 2 := by
        simpa [dist_eq_norm] using hN1 N2 hN2_ge
      calc ‖(∑ k ∈ s \ Finset.range N2, a k • v k) + (∑ k ∈ Finset.range N2, a k • v k - z)‖
          ≤ ‖∑ k ∈ s \ Finset.range N2, a k • v k‖ + ‖∑ k ∈ Finset.range N2, a k • v k - z‖ :=
            norm_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hb1 hb2
        _ = ε := add_halves ε
    have hnorm_z : ‖z‖ ≤ ‖a‖ := by
      refine le_of_tendsto hz.norm (Eventually.of_forall fun N => ?_)
      calc ‖∑ k ∈ Finset.range N, a k • v k‖
          ≤ (∑ k ∈ Finset.range N, |a k| ^ p) ^ (1 / p) := hnorm_le_fin _
        _ ≤ (∑' k, |a k| ^ p) ^ (1 / p) := Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
            (ha_sum.sum_le_tsum _ fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
            (one_div_nonneg.mpr hp0.le)
        _ = ‖a‖ := by
            rw [ha_norm_p, ← Real.rpow_mul (norm_nonneg a), mul_one_div_cancel hp0.ne', Real.rpow_one]
    exact ⟨z, hhs, hnorm_z⟩
  let T0_fun : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) → Lp01 p :=
    fun a => Classical.choose (hT_summable a)
  have hT0_hs : ∀ a, HasSum (fun k => a k • v k) (T0_fun a) :=
    fun a => (Classical.choose_spec (hT_summable a)).1
  have hT0_norm : ∀ a, ‖T0_fun a‖ ≤ 1 * ‖a‖ :=
    fun a => by simpa using (Classical.choose_spec (hT_summable a)).2
  let T0 : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ] Lp01 p :=
    LinearMap.mkContinuous
      { toFun := T0_fun
        map_add' := fun a b => by
          have h1 : HasSum (fun k => (a + b) k • v k) (T0_fun a + T0_fun b) := by
            simpa [add_smul] using (hT0_hs a).add (hT0_hs b)
          exact (hT0_hs (a + b)).unique h1
        map_smul' := fun c a => by
          have h1 : HasSum (fun k => (c • a) k • v k) (c • T0_fun a) := by
            simpa [mul_smul] using (hT0_hs a).const_smul c
          exact (hT0_hs (c • a)).unique h1 }
      1 hT0_norm
  -- Step 5: Perturbation D : lp ->L[R] Lp01 p and synthesis S0 : lp ->L[R] M
  have hr_sum : Summable r := by
    dsimp only [r]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hr_tsum : ∑' k, r k = (1 / 8 : ℝ) := by
    dsimp only [r]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hD_summable : ∀ a : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p),
      Summable fun k => a k • w k := by
    intro a
    refine Summable.of_norm_bounded (g := fun k => ‖a‖ * r k) (hr_sum.mul_left ‖a‖) fun k => ?_
    rw [norm_smul]
    exact mul_le_mul (lp.norm_apply_le_norm hp0' a k) (hw_le_r k) (norm_nonneg _) (norm_nonneg _)
  let D : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ] Lp01 p :=
    LinearMap.mkContinuous
      { toFun := fun a => ∑' k, a k • w k
        map_add' := fun a b => by
          have := (hD_summable a).hasSum.add (hD_summable b).hasSum
          simpa [add_smul] using this.tsum_eq
        map_smul' := fun c a => by
          have := (hD_summable a).hasSum.const_smul c
          simpa [mul_smul] using this.tsum_eq }
      (1 / 8)
      (fun a => by
        refine le_of_tendsto (hD_summable a).hasSum.tendsto_sum_nat.norm (Eventually.of_forall fun N => ?_)
        calc ‖∑ k ∈ Finset.range N, a k • w k‖
            ≤ ∑ k ∈ Finset.range N, ‖a k • w k‖ := norm_sum_le _ _
          _ ≤ ∑ k ∈ Finset.range N, ‖a‖ * r k := Finset.sum_le_sum fun k _ => by
              rw [norm_smul]
              exact mul_le_mul (lp.norm_apply_le_norm hp0' a k) (hw_le_r k) (norm_nonneg _) (norm_nonneg _)
          _ = ‖a‖ * ∑ k ∈ Finset.range N, r k := (Finset.mul_sum _ _ _).symm
          _ ≤ ‖a‖ * ∑' k, r k := mul_le_mul_of_nonneg_left
              (hr_sum.sum_le_tsum _ fun _ _ => (hr_pos _).le) (norm_nonneg _)
          _ = (1 / 8) * ‖a‖ := by rw [hr_tsum]; ring)
  let SLp : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ] Lp01 p := T0 + D
  have hSLp_mem : ∀ a, SLp a ∈ M := by
    intro a
    have hhs : HasSum (fun k => a k • (u k : Lp01 p)) (SLp a) := by
      have := (hT0_hs a).add (hD_summable a).hasSum
      refine this.congr_fun fun k => ?_
      dsimp only [w]; rw [← smul_add]; congr 1; abel
    have hmem_partial : ∀ s : Finset ℕ, (∑ k ∈ s, a k • (u k : Lp01 p)) ∈ M := fun s =>
      M.sum_mem fun k _ => M.smul_mem (a k) (u k).2
    exact hM.mem_of_tendsto hhs.tendsto_sum_nat (Eventually.of_forall fun N => hmem_partial _)
  let S0 : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ] M := SLp.codRestrict M hSLp_mem
  -- Step 6: Holder dual projection P0 : Lp01 p ->L[R] lp
  let h : ℕ → ℝ → ℝ := fun k =>
    (A k).indicator (fun t => sgnR (g k t) * |g k t| ^ (p - 1) / ‖v k‖ ^ p)
  have hh_m : ∀ k, Measurable (h k) := fun k =>
    (((measurable_sgnR.comp (hg_m k)).mul ((hg_m k).abs.pow_const (p - 1))).div_const _).indicator (hA_meas k)
  have hh_abs_q : ∀ k t, |h k t| ^ q = (A k).indicator (fun t => |g k t| ^ p / ‖v k‖ ^ (p * q)) t := by
    intro k t
    by_cases ht : t ∈ A k
    · simp only [h, Set.indicator_of_mem ht]
      have hv_pp : 0 < ‖v k‖ ^ p := Real.rpow_pos_of_pos (hv_pos k) p
      rw [abs_div, abs_mul, abs_sgnR, one_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        abs_of_pos hv_pp, Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _) hv_pp.le,
        ← Real.rpow_mul (abs_nonneg _), hpq_mul, ← Real.rpow_mul (norm_nonneg _)]
    · simp only [h, Set.indicator_of_notMem ht, abs_zero, Real.zero_rpow hq0.ne']
  have hh_intq : ∀ k, Integrable (fun t => |h k t| ^ q) μ01 := fun k => by
    simp_rw [hh_abs_q k]
    exact ((hg_intp k).div_const _).indicator (hA_meas k)
  have hh_norm_q : ∀ k, (∫ t, |h k t| ^ q ∂μ01) ^ (1 / q) = ‖v k‖⁻¹ := by
    intro k
    have hint_eq : ∫ t, |h k t| ^ q ∂μ01 = ‖v k‖ ^ p / ‖v k‖ ^ (p * q) := by
      simp_rw [hh_abs_q k]
      rw [integral_indicator (hA_meas k), integral_div, hv_norm_rpow k]
    rw [hint_eq, ← Real.rpow_sub (hv_pos k)]
    have hexp : p - p * q = -q := by
      dsimp only [q]
      have hne : p - 1 ≠ 0 := by linarith
      field_simp [hne]
      ring
    rw [hexp, ← Real.rpow_mul (hv_pos k).le]
    have : -q * (1 / q) = -1 := by field_simp [hq0.ne']
    rw [this, Real.rpow_neg_one]
  have hh_memq : ∀ k, MemLp (h k) (ENNReal.ofReal q) μ01 := by
    intro k
    have hq0' : ENNReal.ofReal q ≠ 0 := ofReal_ne_zero_of_pos hq0
    have hqt' : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
    refine ⟨(hh_m k).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top hq0' hqt', ENNReal.toReal_ofReal hq0.le]
    have := (hh_intq k).hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _)] at this
    simpa [enorm_rpow_eq_ofReal_abs_rpow hq0.le] using this
  have hprod_int : ∀ (φ : Lp01 p) (k : ℕ), Integrable (fun t => (φ : ℝ → ℝ) t * h k t) μ01 := by
    intro φ k
    have hht : (ENNReal.ofReal p).HolderTriple (ENNReal.ofReal q) 1 := by
      constructor
      rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
        ← ENNReal.ofReal_add (inv_nonneg.mpr hp0.le) (inv_nonneg.mpr hq0.le),
        hpq.inv_add_inv_eq_one, ENNReal.ofReal_one, inv_one]
    have := (Lp.memLp φ).integrable_mul (hh_memq k)
    exact this
  have hcoord_rpow_le : ∀ (φ : Lp01 p) (k : ℕ),
      |∫ t, (φ : ℝ → ℝ) t * h k t ∂μ01| ^ p ≤ 2 ^ p * ∫ t in A k, |(φ : ℝ → ℝ) t| ^ p ∂μ01 := by
    intro φ k
    have hφ_mem : MemLp (fun t => (A k).indicator (fun t => |(φ : ℝ → ℝ) t|) t) (ENNReal.ofReal p) μ01 :=
      (Lp.memLp φ).norm.indicator (hA_meas k)
    have hh_abs_mem : MemLp (fun t => |h k t|) (ENNReal.ofReal q) μ01 := (hh_memq k).norm
    have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (Eventually.of_forall fun t => Set.indicator_nonneg (fun _ _ => abs_nonneg _) t)
      (Eventually.of_forall fun t => abs_nonneg (h k t))
      hφ_mem hh_abs_mem
    have hmul_eq : ∀ t, |(φ : ℝ → ℝ) t * h k t| =
        (A k).indicator (fun t => |(φ : ℝ → ℝ) t|) t * |h k t| := by
      intro t
      by_cases ht : t ∈ A k
      · simp [ht, abs_mul]
      · simp [h, ht]
    have h1 : |∫ t, (φ : ℝ → ℝ) t * h k t ∂μ01| ≤
        2 * (∫ t in A k, |(φ : ℝ → ℝ) t| ^ p ∂μ01) ^ (1 / p) := by
      calc |∫ t, (φ : ℝ → ℝ) t * h k t ∂μ01|
          ≤ ∫ t, |(φ : ℝ → ℝ) t * h k t| ∂μ01 := abs_integral_le_integral_abs
        _ = ∫ t, (A k).indicator (fun t => |(φ : ℝ → ℝ) t|) t * |h k t| ∂μ01 := by simp_rw [hmul_eq]
        _ ≤ (∫ t, ((A k).indicator (fun t => |(φ : ℝ → ℝ) t|) t) ^ p ∂μ01) ^ (1 / p) *
            (∫ t, |h k t| ^ q ∂μ01) ^ (1 / q) := hholder
        _ = (∫ t in A k, |(φ : ℝ → ℝ) t| ^ p ∂μ01) ^ (1 / p) * ‖v k‖⁻¹ := by
            rw [hh_norm_q k]
            congr 2
            have heq : (fun t => ((A k).indicator (fun t => |(φ : ℝ → ℝ) t|) t) ^ p) =
                (A k).indicator (fun t => |(φ : ℝ → ℝ) t| ^ p) := by
              ext t; by_cases ht : t ∈ A k <;> simp [ht, Real.zero_rpow hp0.ne']
            rw [heq, integral_indicator (hA_meas k)]
        _ ≤ (∫ t in A k, |(φ : ℝ → ℝ) t| ^ p ∂μ01) ^ (1 / p) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg
              (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) _)
            calc ‖v k‖⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (hv_ge_half k)
              _ = 2 := by norm_num
        _ = 2 * (∫ t in A k, |(φ : ℝ → ℝ) t| ^ p ∂μ01) ^ (1 / p) := mul_comm _ _
    have hnn_int : 0 ≤ ∫ t in A k, |(φ : ℝ → ℝ) t| ^ p ∂μ01 :=
      integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
    calc |∫ t, (φ : ℝ → ℝ) t * h k t ∂μ01| ^ p
        ≤ (2 * (∫ t in A k, |(φ : ℝ → ℝ) t| ^ p ∂μ01) ^ (1 / p)) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) h1 hp0.le
      _ = 2 ^ p * ∫ t in A k, |(φ : ℝ → ℝ) t| ^ p ∂μ01 := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hnn_int _),
            ← Real.rpow_mul hnn_int, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hP_sum_bound : ∀ (φ : Lp01 p) (N : ℕ),
      ∑ k ∈ Finset.range N, |∫ t, (φ : ℝ → ℝ) t * h k t ∂μ01| ^ p ≤ (2 * ‖φ‖) ^ p := by
    intro φ N
    have hφ_intp : Integrable (fun t => |(φ : ℝ → ℝ) t| ^ p) μ01 :=
      integrable_abs_rpow_of_memLp hp0 (Lp.memLp φ)
    calc ∑ k ∈ Finset.range N, |∫ t, (φ : ℝ → ℝ) t * h k t ∂μ01| ^ p
        ≤ ∑ k ∈ Finset.range N, 2 ^ p * ∫ t in A k, |(φ : ℝ → ℝ) t| ^ p ∂μ01 :=
          Finset.sum_le_sum fun k _ => hcoord_rpow_le φ k
      _ = 2 ^ p * ∑ k ∈ Finset.range N, ∫ t in A k, |(φ : ℝ → ℝ) t| ^ p ∂μ01 :=
          (Finset.mul_sum _ _ _).symm
      _ = 2 ^ p * ∫ t in ⋃ k ∈ Finset.range N, A k, |(φ : ℝ → ℝ) t| ^ p ∂μ01 := by
          congr 1
          rw [integral_biUnion_finset (Finset.range N) (fun k _ => hA_meas k)
            (hA_disj.set_pairwise _) (fun k _ => hφ_intp.integrableOn)]
      _ ≤ 2 ^ p * ∫ t, |(φ : ℝ → ℝ) t| ^ p ∂μ01 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hφ_intp (Eventually.of_forall fun _ => Real.rpow_nonneg (abs_nonneg _) _))
            (Real.rpow_nonneg (by norm_num) _)
      _ = (2 * ‖φ‖) ^ p := by
          rw [← norm_rpow_eq_integral hp0 φ EventuallyEq.rfl, Real.mul_rpow (by norm_num) (norm_nonneg _)]
  have hP_mem : ∀ φ : Lp01 p,
      Memℓp (fun k => ∫ t, (φ : ℝ → ℝ) t * h k t ∂μ01) (ENNReal.ofReal p) := by
    intro φ
    refine memℓp_gen ?_
    rw [htp]
    simpa [Real.norm_eq_abs] using
      summable_of_sum_range_le (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (hP_sum_bound φ)
  let P0_fun : Lp01 p → lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) :=
    fun φ => ⟨fun k => ∫ t, (φ : ℝ → ℝ) t * h k t ∂μ01, hP_mem φ⟩
  let P0 : Lp01 p →L[ℝ] lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) :=
    LinearMap.mkContinuous
      { toFun := P0_fun
        map_add' := fun φ ψ => by
          ext k
          change ∫ t, ((φ + ψ : Lp01 p) : ℝ → ℝ) t * h k t ∂μ01 =
            (∫ t, (φ : ℝ → ℝ) t * h k t ∂μ01) + ∫ t, (ψ : ℝ → ℝ) t * h k t ∂μ01
          have hae : (fun t => ((φ + ψ : Lp01 p) : ℝ → ℝ) t * h k t) =ᵐ[μ01]
              fun t => (φ : ℝ → ℝ) t * h k t + (ψ : ℝ → ℝ) t * h k t :=
            (Lp.coeFn_add φ ψ).mono fun t ht => by dsimp only at ht ⊢; rw [ht, Pi.add_apply, add_mul]
          rw [integral_congr_ae hae, integral_add (hprod_int φ k) (hprod_int ψ k)]
        map_smul' := fun c φ => by
          ext k
          change ∫ t, ((c • φ : Lp01 p) : ℝ → ℝ) t * h k t ∂μ01 =
            c * ∫ t, (φ : ℝ → ℝ) t * h k t ∂μ01
          have hae : (fun t => ((c • φ : Lp01 p) : ℝ → ℝ) t * h k t) =ᵐ[μ01]
              fun t => c * ((φ : ℝ → ℝ) t * h k t) :=
            (Lp.coeFn_smul c φ).mono fun t ht => by dsimp only at ht ⊢; rw [ht, Pi.smul_apply, smul_eq_mul, mul_assoc]
          rw [integral_congr_ae hae, integral_const_mul] }
      2
      (fun φ => by
        have hsum : Summable fun k => |∫ t, (φ : ℝ → ℝ) t * h k t ∂μ01| ^ p :=
          summable_of_sum_range_le (fun _ => Real.rpow_nonneg (abs_nonneg _) _) (hP_sum_bound φ)
        have htsum_le : ∑' k, |∫ t, (φ : ℝ → ℝ) t * h k t ∂μ01| ^ p ≤ (2 * ‖φ‖) ^ p :=
          hsum.tsum_le_of_sum_range_le (hP_sum_bound φ)
        have heq := lp.norm_eq_tsum_rpow (by rwa [htp]) (P0_fun φ)
        rw [htp] at heq
        change ‖P0_fun φ‖ ≤ 2 * ‖φ‖
        rw [heq]
        calc (∑' k, ‖∫ t, (φ : ℝ → ℝ) t * h k t ∂μ01‖ ^ p) ^ (1 / p)
            ≤ ((2 * ‖φ‖) ^ p) ^ (1 / p) := by
              simpa [Real.norm_eq_abs] using Real.rpow_le_rpow
                (tsum_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _) htsum_le
                (one_div_nonneg.mpr hp0.le)
          _ = 2 * ‖φ‖ := by
              rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one])
  -- Step 7: P0 (v j) k = δ_{jk} and P0 ∘ T0 = id
  have hP0_v : ∀ j k, (P0 (v j)) k = if j = k then 1 else 0 := by
    intro j k
    change ∫ t, ((v j : Lp01 p) : ℝ → ℝ) t * h k t ∂μ01 = if j = k then 1 else 0
    have hae : (fun t => ((v j : Lp01 p) : ℝ → ℝ) t * h k t) =ᵐ[μ01]
        fun t => (A j).indicator (g j) t * h k t :=
      (hv_ae j).mono fun t ht => by dsimp only; rw [ht]
    rw [integral_congr_ae hae]
    by_cases hjk : j = k
    · subst hjk
      rw [if_pos rfl]
      have heq : (fun t => (A j).indicator (g j) t * h j t) =
          (A j).indicator (fun t => |g j t| ^ p / ‖v j‖ ^ p) := by
        ext t
        by_cases ht : t ∈ A j
        · simp only [h, Set.indicator_of_mem ht]
          rw [mul_div_assoc', sgnR_mul_abs_rpow_mul hp1]
        · simp [h, ht]
      rw [heq, integral_indicator (hA_meas j), integral_div, ← hv_norm_rpow j,
        div_self (Real.rpow_pos_of_pos (hv_pos j) p).ne']
    · rw [if_neg hjk]
      have hzero : ∀ t, (A j).indicator (g j) t * h k t = 0 := fun t => by
        by_cases ht : t ∈ A j
        · have hnotk : t ∉ A k := Set.disjoint_left.mp (hA_disj hjk) ht
          simp [h, hnotk]
        · simp [ht]
      simp_rw [hzero, integral_zero]
  have hP0_T0 : P0.comp T0 = ContinuousLinearMap.id ℝ _ := by
    ext a k
    have hcont : Continuous (fun φ : Lp01 p => (lp.evalCLM ℝ (fun _ : ℕ => ℝ) (ENNReal.ofReal p) k) (P0 φ)) :=
      ((lp.evalCLM ℝ (fun _ : ℕ => ℝ) (ENNReal.ofReal p) k).comp P0).continuous
    have h1 := (hT0_hs a).map
      ((lp.evalCLM ℝ (fun _ : ℕ => ℝ) (ENNReal.ofReal p) k).comp P0).toAddMonoidHom hcont
    have h1' : HasSum (fun j => if j = k then a k else 0) ((P0 (T0 a)) k) := by
      refine h1.congr_fun fun j => ?_
      change (if j = k then a k else 0) = (P0 (a j • v j)) k
      rw [map_smul]
      change (if j = k then a k else 0) = a j * (P0 (v j)) k
      rw [hP0_v j k]
      by_cases hjk : j = k <;> simp [hjk]
    exact h1'.unique (hasSum_ite_eq k (a k))
  -- Step 8: Neumann series inversion of P0 ∘ SLp = id + P0 ∘ D
  have hnorm_P0D : ‖-(P0.comp D)‖ < 1 := by
    have hP0_op : ‖P0‖ ≤ 2 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
    have hD_op : ‖D‖ ≤ 1 / 8 := LinearMap.mkContinuous_norm_le _ (by norm_num) _
    rw [norm_neg]
    calc ‖P0.comp D‖ ≤ ‖P0‖ * ‖D‖ := ContinuousLinearMap.opNorm_comp_le P0 D
      _ ≤ 2 * (1 / 8) := mul_le_mul hP0_op hD_op (norm_nonneg _) (by norm_num)
      _ < 1 := by norm_num
  let U : (lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ] lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p))ˣ :=
    Units.oneSub (-(P0.comp D)) hnorm_P0D
  have hU_eq : U.val = P0.comp SLp := by
    change (1 : lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p) →L[ℝ] lp (fun _ : ℕ => ℝ) (ENNReal.ofReal p)) -
      (-(P0.comp D)) = P0.comp (T0 + D)
    rw [sub_neg_eq_add, ContinuousLinearMap.comp_add, hP0_T0]
    rfl
  refine ⟨S0, U.inv.comp (P0.comp M.subtypeL), fun a => ?_⟩
  change U.inv (P0 (SLp a)) = a
  have h1 : U.inv (U.val a) = a := by
    change (U.inv * U.val) a = a
    rw [U.inv_val]; rfl
  rwa [hU_eq] at h1

end KadecPelczynski

theorem OMA.solution : OMA.R_mo_501037_R2.H1 := kadec_pelczynski
