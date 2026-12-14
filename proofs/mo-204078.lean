import OMAStatements.S_mo_204078

open MeasureTheory Filter Topology
open scoped NNReal

namespace OMA.P_mo_204078

private lemma isStronglyProgressive_of_rightContinuous
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {ω_proc : ℝ≥0 → Ω → ℝ}
    (hω_adap : StronglyAdapted F ω_proc)
    (hω_rc : ∀ ω (t : ℝ≥0), ContinuousWithinAt (fun s => ω_proc s ω) (Set.Ici t) t) :
    IsStronglyProgressive F ω_proc := by
  intro t
  let q : ℕ → ℝ≥0 → ℝ≥0 := fun n s =>
    if s = t then t else ⟨min (t : ℝ) (((Nat.floor ((s : ℝ) * 2 ^ n) + 1 : ℕ) : ℝ) / 2 ^ n),
      le_min t.2 (by positivity)⟩
  have hq_ge : ∀ n (s : ℝ≥0), s ≤ t → s ≤ q n s := fun n s hst => by
    by_cases hs : s = t
    · simp [q, hs]
    · simp only [q, hs, ↓reduceIte]
      change (s : ℝ) ≤ min (t : ℝ) _
      refine le_min hst ?_
      have h2 : (0 : ℝ) < 2 ^ n := by positivity
      rw [le_div_iff₀ h2, Nat.cast_add, Nat.cast_one]
      exact (Nat.lt_floor_add_one ((s : ℝ) * 2 ^ n)).le
  have hq_tend : ∀ s : Set.Iic t, Tendsto (fun n => q n s.1) atTop (𝓝[≥] s.1) := by
    intro ⟨s, hst⟩
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n => hq_ge n s hst⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [NNReal.dist_eq]
    change |(q n s : ℝ) - s| < ε
    have h1 : (s : ℝ) ≤ (q n s : ℝ) := hq_ge n s hst
    have h2 : (q n s : ℝ) ≤ (s : ℝ) + 1 / (2 ^ n : ℝ) := by
      by_cases hs : s = t
      · simp only [q, hs, ↓reduceIte, le_add_iff_nonneg_right]; positivity
      · simp only [q, hs, ↓reduceIte]
        refine (min_le_right _ _).trans ?_
        have hfl : ((Nat.floor ((s : ℝ) * 2 ^ n) : ℕ) : ℝ) ≤ (s : ℝ) * 2 ^ n :=
          Nat.floor_le (by positivity)
        have hpos : (0 : ℝ) < 2 ^ n := by positivity
        have h3 : ((Nat.floor ((s : ℝ) * 2 ^ n) : ℕ) : ℝ) / 2 ^ n ≤ s := (div_le_iff₀ hpos).mpr hfl
        rw [Nat.cast_add, Nat.cast_one, add_div]
        linarith
    have hpow : (1 : ℝ) / 2 ^ n < ε := by
      have hle : (n : ℝ) + 1 ≤ (2 ^ n : ℝ) := by
        exact_mod_cast Nat.lt_two_pow_self (n := n)
      have hdiv : (1 : ℝ) / 2 ^ n ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (le_trans (by exact_mod_cast Nat.add_le_add_right hn 1) hle)
      exact hdiv.trans_lt hN
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith
  let step : ℕ → Set.Iic t × Ω → ℝ := fun n p => ω_proc (q n p.1.1) p.2
  have hstep_meas : ∀ n, StronglyMeasurable[Subtype.instMeasurableSpace.prod (F t)] (step n) := by
    intro n
    let K := Nat.floor ((t : ℝ) * 2 ^ n) + 1
    have hstep_eq : step n = fun p =>
        if p.1.1 = t then ω_proc t p.2
        else Finset.sum (Finset.range K) fun k =>
          if Nat.floor ((p.1.1 : ℝ) * 2 ^ n) = k then
            ω_proc ⟨min (t : ℝ) (((k + 1 : ℕ) : ℝ) / 2 ^ n), le_min t.2 (by positivity)⟩ p.2
          else 0 := by
      ext ⟨⟨s, hst⟩, ω⟩
      by_cases hs : s = t
      · simp [step, q, hs]
      · have hlt : Nat.floor ((s : ℝ) * 2 ^ n) < K :=
          Nat.lt_succ_of_le (Nat.floor_mono (by gcongr; exact hst))
        simp only [step, q, hs, ↓reduceIte]
        rw [Finset.sum_eq_single (Nat.floor ((s : ℝ) * 2 ^ n))]
        · simp [Nat.cast_add, Nat.cast_one]
        · intro k _ hk; simp [hk.symm]
        · intro hk; exact absurd (Finset.mem_range.mpr hlt) hk
    rw [hstep_eq]
    refine StronglyMeasurable.ite
      ((measurableSet_singleton t).preimage (measurable_subtype_coe.comp measurable_fst))
      ((hω_adap.stronglyMeasurable_le le_rfl).comp_measurable measurable_snd) ?_
    have hsum_eq : (fun p : Set.Iic t × Ω => Finset.sum (Finset.range K) fun k =>
        if Nat.floor ((p.1.1 : ℝ) * 2 ^ n) = k then
          ω_proc ⟨min (t : ℝ) (((k + 1 : ℕ) : ℝ) / 2 ^ n), le_min t.2 (by positivity)⟩ p.2
        else 0) = Finset.sum (Finset.range K) fun k p =>
        if Nat.floor ((p.1.1 : ℝ) * 2 ^ n) = k then
          ω_proc ⟨min (t : ℝ) (((k + 1 : ℕ) : ℝ) / 2 ^ n), le_min t.2 (by positivity)⟩ p.2
        else 0 := by ext p; simp
    rw [hsum_eq]
    refine Finset.stronglyMeasurable_sum _ fun k _ => StronglyMeasurable.ite ?_ ?_ stronglyMeasurable_const
    · let : MeasurableSpace Ω := F t
      have hm : Measurable (fun p : Set.Iic t × Ω => Nat.floor ((p.1.1 : ℝ) * 2 ^ n)) :=
        Nat.measurable_floor.comp ((NNReal.continuous_coe.comp continuous_subtype_val).measurable.mul_const
          (2 ^ n : ℝ) |>.comp measurable_fst)
      exact (measurableSet_singleton k).preimage hm
    · have hle : (⟨min (t : ℝ) (((k + 1 : ℕ) : ℝ) / 2 ^ n), le_min t.2 (by positivity)⟩ : ℝ≥0) ≤ t :=
        Subtype.mk_le_mk.mpr (min_le_left _ _)
      exact (hω_adap.stronglyMeasurable_le hle).comp_measurable measurable_snd
  refine stronglyMeasurable_of_tendsto atTop hstep_meas ?_
  rw [tendsto_pi_nhds]
  intro ⟨s, ω⟩
  exact (hω_rc ω s.1).tendsto.comp (hq_tend s)

private lemma intervalIntegrable_of_isStronglyProgressive_bdd
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {M : ℝ} {g : ℝ≥0 → Ω → ℝ} (hg_prog : IsStronglyProgressive F g) (hg_bdd : ∀ s ω, |g s ω| ≤ M)
    (ω : Ω) (a b : ℝ) :
    IntervalIntegrable (fun s => g s.toNNReal ω) volume a b := by
  let T : ℝ≥0 := (max a b).toNNReal
  let trunc : ℝ → Set.Iic T := fun s => ⟨min s.toNNReal T, Set.mem_Iic.mpr (min_le_right _ _)⟩
  let h_trunc : ℝ → ℝ := fun s => g (trunc s) ω
  have hm_map : Measurable trunc :=
    ((continuous_real_toNNReal).min continuous_const).measurable.subtype_mk
  have hsm : StronglyMeasurable h_trunc :=
    ((hg_prog T).comp_measurable (hm_map.prodMk measurable_const))
  have hint_trunc : IntervalIntegrable h_trunc volume a b :=
    (intervalIntegrable_const (c := M)).mono_fun' hsm.aestronglyMeasurable
      (Eventually.of_forall fun s => by simpa [h_trunc, Real.norm_eq_abs] using hg_bdd _ ω)
  refine hint_trunc.congr fun s hs => ?_
  have hsle : s ≤ max a b := by
    rcases le_total a b with hab | hba
    · rw [Set.uIoc_of_le hab] at hs; exact hs.2.trans (le_max_right a b)
    · rw [Set.uIoc_of_ge hba] at hs; exact hs.2.trans (le_max_left a b)
  simp only [h_trunc, trunc]
  rw [min_eq_left (Real.toNNReal_mono hsle)]

private lemma isStronglyProgressive_integral
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    (x₀ M : ℝ) {g : ℝ≥0 → Ω → ℝ} (hg_prog : IsStronglyProgressive F g) (hg_bdd : ∀ s ω, |g s ω| ≤ M) :
    let u : ℝ≥0 → Ω → ℝ := fun t ω => x₀ + ∫ s in (0 : ℝ)..(t : ℝ), g s.toNNReal ω
    IsStronglyProgressive F u ∧
      (∀ ω t₁ t₂, |u t₁ ω - u t₂ ω| ≤ M * |(t₁ : ℝ) - (t₂ : ℝ)|) ∧
      (∀ ω, Continuous fun t => u t ω) := by
  intro u
  have hg_int : ∀ ω (a b : ℝ), IntervalIntegrable (fun s => g s.toNNReal ω) volume a b :=
    intervalIntegrable_of_isStronglyProgressive_bdd hg_prog hg_bdd
  have h_lip : ∀ ω t₁ t₂, |u t₁ ω - u t₂ ω| ≤ M * |(t₁ : ℝ) - (t₂ : ℝ)| := by
    intro ω t₁ t₂
    dsimp [u]
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_interval_sub_left (hg_int ω 0 t₁) (hg_int ω 0 t₂)]
    simpa [abs_sub_comm] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (t₂ : ℝ)) (b := (t₁ : ℝ)) (f := fun s => g s.toNNReal ω) (C := M)
      fun x _ => by simpa using hg_bdd _ ω
  have h_cont : ∀ ω, Continuous fun t => u t ω := fun ω =>
    continuous_const.add ((intervalIntegral.continuous_primitive (hg_int ω) 0).comp NNReal.continuous_coe)
  have h_adap : StronglyAdapted F u := by
    intro t
    refine stronglyMeasurable_const.add ?_
    let μ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) (t : ℝ))
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp)
    let mapT : ℝ × Ω → Set.Iic t := fun p => ⟨min p.1.toNNReal t, Set.mem_Iic.mpr (min_le_right _ _)⟩
    let H : ℝ × Ω → ℝ := fun p => if p.1 ∈ Set.Icc (0 : ℝ) (t : ℝ) then g (mapT p) p.2 else 0
    have hH_sm : @StronglyMeasurable (ℝ × Ω) ℝ _ (MeasurableSpace.prod inferInstance (F t)) H := by
      letI : MeasurableSpace Ω := F t
      refine StronglyMeasurable.ite (measurableSet_Icc.preimage measurable_fst) ?_ stronglyMeasurable_const
      have hm_s : Measurable mapT :=
        ((continuous_real_toNNReal.measurable.comp measurable_fst).min measurable_const).subtype_mk
      exact (hg_prog t).comp_measurable (hm_s.prodMk measurable_snd)
    have heq : (fun ω => ∫ s in (0 : ℝ)..(t : ℝ), g s.toNNReal ω) = fun ω => ∫ s, H (s, ω) ∂μ := by
      ext ω; rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
      simp [H, mapT, hs.1.le, hs.2, min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hs.2)]
    rw [heq]
    letI : MeasurableSpace Ω := F t
    exact hH_sm.integral_prod_left'
  exact ⟨h_adap.isStronglyProgressive_of_continuous h_cont, h_lip, h_cont⟩

private noncomputable def mcShane (b : ℝ → ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  (⨆ z : ℝ, b z - (n + 1 : ℝ) * |y - z|) + 1 / (n + 1 : ℝ)

private lemma mcShane_bddAbove {b : ℝ → ℝ} {M : ℝ} (hb : ∀ z, |b z| ≤ M) (n : ℕ) (y : ℝ) :
    BddAbove (Set.range fun z : ℝ => b z - (n + 1 : ℝ) * |y - z|) :=
  ⟨M, Set.forall_mem_range.mpr fun z =>
    sub_le_self _ (mul_nonneg (by positivity) (abs_nonneg _)) |>.trans (le_abs_self _ |>.trans (hb z))⟩

private lemma mcShane_bdd {b : ℝ → ℝ} {M : ℝ} (hb : ∀ z, |b z| ≤ M) (n : ℕ) (y : ℝ) :
    |mcShane b n y| ≤ M + 1 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  have hle : mcShane b n y ≤ M + 1 := by
    refine add_le_add (ciSup_le fun z => ?_) (div_le_one_of_le₀ (by linarith) (by positivity))
    exact sub_le_self _ (mul_nonneg (by positivity) (abs_nonneg _)) |>.trans ((le_abs_self _).trans (hb z))
  have hge : -(M + 1) ≤ mcShane b n y := by
    have hz : b y ≤ ⨆ z : ℝ, b z - (n + 1 : ℝ) * |y - z| := by
      simpa using le_ciSup (mcShane_bddAbove hb n y) y
    have hby : -(M + 1) ≤ b y := by linarith [(abs_le.mp (hb y)).1]
    exact hby.trans (hz.trans (le_add_of_nonneg_right (by positivity)))
  exact abs_le.mpr ⟨hge, hle⟩

private lemma mcShane_lip {b : ℝ → ℝ} {M : ℝ} (hb : ∀ z, |b z| ≤ M) (n : ℕ) (y₁ y₂ : ℝ) :
    |mcShane b n y₁ - mcShane b n y₂| ≤ (n + 1 : ℝ) * |y₁ - y₂| := by
  have h1 : ∀ u v : ℝ, mcShane b n u - mcShane b n v ≤ (n + 1 : ℝ) * |u - v| := fun u v => by
    have hsup : (⨆ z : ℝ, b z - (n + 1 : ℝ) * |u - z|) ≤
        (⨆ z : ℝ, b z - (n + 1 : ℝ) * |v - z|) + (n + 1 : ℝ) * |u - v| := by
      refine ciSup_le fun z => ?_
      have htri : |v - z| - |u - z| ≤ |u - v| := by
        have := abs_sub_le v u z
        linarith [abs_sub_comm u v]
      have hle : b z - (n + 1 : ℝ) * |u - z| ≤ b z - (n + 1 : ℝ) * |v - z| + (n + 1 : ℝ) * |u - v| := by
        nlinarith [show (0 : ℝ) ≤ n + 1 by positivity]
      linarith [le_ciSup (mcShane_bddAbove hb n v) z]
    dsimp [mcShane]; linarith
  exact abs_le.mpr ⟨by have := h1 y₂ y₁; rw [abs_sub_comm] at this; linarith, h1 y₁ y₂⟩

private lemma mcShane_cont {b : ℝ → ℝ} {M : ℝ} (hb : ∀ z, |b z| ≤ M) (n : ℕ) :
    Continuous (mcShane b n) :=
  Metric.continuous_iff.mpr fun x ε hε =>
    ⟨ε / (n + 1 : ℝ), div_pos hε (by positivity), fun y hy => by
      rw [Real.dist_eq, lt_div_iff₀ (show (0 : ℝ) < n + 1 by positivity)] at hy
      rw [Real.dist_eq]
      exact (mcShane_lip hb n y x).trans_lt (by linarith)⟩

private lemma mcShane_antitone_gap {b : ℝ → ℝ} {M : ℝ} (hb : ∀ z, |b z| ≤ M) (n : ℕ) (y : ℝ) :
    mcShane b (n + 1) y + (1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)) ≤ mcShane b n y := by
  have hsup : (⨆ z : ℝ, b z - ((n + 1 : ℕ) + 1 : ℝ) * |y - z|) ≤ ⨆ z : ℝ, b z - (n + 1 : ℝ) * |y - z| := by
    refine ciSup_mono (mcShane_bddAbove hb n y) fun z => ?_
    push_cast
    nlinarith [abs_nonneg (y - z)]
  dsimp [mcShane]
  have hcast : (((n + 1 : ℕ) : ℝ) + 1) = (n : ℝ) + 2 := by push_cast; ring
  rw [hcast]
  have hsup' : (⨆ z : ℝ, b z - ((n : ℝ) + 2) * |y - z|) ≤ ⨆ z : ℝ, b z - ((n : ℝ) + 1) * |y - z| := by
    simpa [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hsup
  linarith

private lemma mcShane_tendsto {b : ℝ → ℝ} {M : ℝ} (hb_cont : Continuous b) (hb : ∀ z, |b z| ≤ M)
    {y : ℕ → ℝ} {y₀ : ℝ} (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun n => mcShane b n (y n)) atTop (𝓝 (b y₀)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (hb_cont.continuousAt (x := y₀)) (ε / 3) (by positivity)
  rw [Metric.tendsto_atTop] at hy
  obtain ⟨N₁, hN₁⟩ := hy (δ / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (max (3 / ε) (4 * M / δ))
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hyn : |y n - y₀| < δ / 2 := by simpa [Real.dist_eq] using hN₁ n ((le_max_left _ _).trans hn)
  have hN₂_lt : max (3 / ε) (4 * M / δ) < (n : ℝ) := hN₂.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hinv : 1 / ((n : ℝ) + 1) < ε / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have := (div_lt_iff₀ hε).mp ((lt_of_le_of_lt (le_max_left _ _) hN₂_lt).trans (lt_add_one _)); linarith
  have hM2 : 2 * M ≤ ((n : ℝ) + 1) * (δ / 2) := by
    have := (div_lt_iff₀ hδ).mp ((lt_of_le_of_lt (le_max_right _ _) hN₂_lt).trans (lt_add_one _)); linarith
  have hby : |b (y n) - b y₀| < ε / 3 := hcont (by simpa [Real.dist_eq] using hyn.trans (half_lt_self hδ))
  have hlo : b y₀ - ε < mcShane b n (y n) := by
    have h1 : b (y n) ≤ ⨆ z : ℝ, b z - (n + 1 : ℝ) * |y n - z| := by
      simpa using le_ciSup (mcShane_bddAbove hb n (y n)) (y n)
    dsimp [mcShane]; linarith [(abs_lt.mp hby).1, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hhi : mcShane b n (y n) < b y₀ + ε := by
    have hsup : (⨆ z : ℝ, b z - (n + 1 : ℝ) * |y n - z|) ≤ b y₀ + ε / 3 := by
      refine ciSup_le fun z => ?_
      by_cases hz : |y n - z| < δ / 2
      · have hzy : dist z y₀ < δ := by
          rw [Real.dist_eq]
          calc |z - y₀| = |(z - y n) + (y n - y₀)| := by ring_nf
            _ ≤ |z - y n| + |y n - y₀| := abs_add_le _ _
            _ < δ / 2 + δ / 2 := add_lt_add (by rwa [abs_sub_comm]) hyn
            _ = δ := add_halves δ
        linarith [(abs_lt.mp (hcont hzy)).2, show (0 : ℝ) ≤ (n + 1 : ℝ) * |y n - z| by positivity]
      · push Not at hz
        have hmul : 2 * M ≤ (n + 1 : ℝ) * |y n - z| := hM2.trans (mul_le_mul_of_nonneg_left hz (by positivity))
        linarith [(le_abs_self _).trans (hb z), (abs_le.mp (hb y₀)).1]
    dsimp [mcShane]; linarith
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma cont_of_lip {M : ℝ} (hM : 0 ≤ M) {f : ℝ≥0 → ℝ}
    (hf : ∀ t₁ t₂, |f t₁ - f t₂| ≤ M * |(t₁ : ℝ) - (t₂ : ℝ)|) : Continuous f :=
  Metric.continuous_iff.mpr fun t ε hε =>
    ⟨ε / (M + 1), div_pos hε (by positivity), fun s hs => by
      have h1 : |(s : ℝ) - (t : ℝ)| < ε / (M + 1) := by simpa [NNReal.dist_eq, Real.dist_eq] using hs
      rw [Real.dist_eq]
      calc |f s - f t| ≤ M * |(s : ℝ) - (t : ℝ)| := hf s t
        _ < (M + 1) * (ε / (M + 1)) := by nlinarith [abs_nonneg ((s : ℝ) - (t : ℝ))]
        _ = ε := mul_div_cancel₀ ε (by positivity)⟩

private lemma mcShane_int {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {ω_proc : ℝ≥0 → Ω → ℝ} (hω : IsStronglyProgressive F ω_proc)
    {b : ℝ → ℝ} {M : ℝ} (hb : ∀ z, |b z| ≤ M) (n : ℕ)
    {u : ℝ≥0 → Ω → ℝ} (hu : IsStronglyProgressive F u) (ω : Ω) (a b' : ℝ) :
    IntervalIntegrable (fun s => mcShane b n (u s.toNNReal ω + ω_proc s.toNNReal ω)) volume a b' :=
  intervalIntegrable_of_isStronglyProgressive_bdd
    (g := fun s ω => mcShane b n (u s ω + ω_proc s ω))
    (fun τ => (mcShane_cont hb n).comp_stronglyMeasurable ((hu τ).add (hω τ)))
    (fun _s _ω => mcShane_bdd hb n _) ω a b'

private noncomputable def picard {Ω : Type*} (ω_proc : ℝ≥0 → Ω → ℝ) (x₀ : ℝ) (b : ℝ → ℝ) (n : ℕ) :
    ℕ → ℝ≥0 → Ω → ℝ
  | 0 => fun _ _ => x₀
  | k + 1 => fun t ω => x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
      mcShane b n (picard ω_proc x₀ b n k s.toNNReal ω + ω_proc s.toNNReal ω)

end OMA.P_mo_204078

theorem OMA.solution : type_of% @OMA.S_mo_204078.main := by
  intro Ω m ω_proc hω_meas hω_rc _hω_ll x₀ b hb_cont ⟨M, hb_bdd⟩
  let F := Filtration.natural ω_proc hω_meas
  have hω_prog : IsStronglyProgressive F ω_proc :=
    OMA.P_mo_204078.isStronglyProgressive_of_rightContinuous (Filtration.stronglyAdapted_natural hω_meas) hω_rc
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb_bdd 0)
  let M₁ : ℝ := M + 1
  have hM₁ : 0 ≤ M₁ := by positivity
  let P : ℕ → ℕ → ℝ≥0 → Ω → ℝ := fun n => OMA.P_mo_204078.picard ω_proc x₀ b n
  have hP_prog : ∀ n k, IsStronglyProgressive F (P n k) ∧
      (∀ ω t₁ t₂, |P n k t₁ ω - P n k t₂ ω| ≤ M₁ * |(t₁ : ℝ) - (t₂ : ℝ)|) ∧
      (∀ ω, Continuous fun t => P n k t ω) := by
    intro n k
    induction k with
    | zero =>
      refine ⟨fun _ => stronglyMeasurable_const, fun _ _ _ => by simp [P, OMA.P_mo_204078.picard]; positivity,
        fun _ => by simp [P, OMA.P_mo_204078.picard]; exact continuous_const⟩
    | succ k ih =>
      have hg_prog : IsStronglyProgressive F fun s ω => OMA.P_mo_204078.mcShane b n (P n k s ω + ω_proc s ω) :=
        fun t => (OMA.P_mo_204078.mcShane_cont hb_bdd n).comp_stronglyMeasurable ((ih.1 t).add (hω_prog t))
      simpa [P, OMA.P_mo_204078.picard] using
        OMA.P_mo_204078.isStronglyProgressive_integral x₀ M₁ hg_prog
          fun s ω => OMA.P_mo_204078.mcShane_bdd hb_bdd n _
  have hP_diff : ∀ n k (t : ℝ≥0) ω,
      |P n (k + 1) t ω - P n k t ω| ≤ M₁ * ((n + 1 : ℝ) ^ k * (t : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
    intro n k
    induction k with
    | zero =>
      intro t ω
      have h0 : P n 0 t ω = P n 1 0 ω := by simp [P, OMA.P_mo_204078.picard]
      simpa [h0] using (hP_prog n 1).2.1 ω t 0
    | succ k ih =>
      intro t ω
      have hg₁_int := OMA.P_mo_204078.mcShane_int hω_prog hb_bdd n (hP_prog n (k + 1)).1 ω 0 t
      have hg₀_int := OMA.P_mo_204078.mcShane_int hω_prog hb_bdd n (hP_prog n k).1 ω 0 t
      let f : ℝ → ℝ := fun s =>
        OMA.P_mo_204078.mcShane b n (P n (k + 1) s.toNNReal ω + ω_proc s.toNNReal ω) -
        OMA.P_mo_204078.mcShane b n (P n k s.toNNReal ω + ω_proc s.toNNReal ω)
      have hsub : P n (k + 2) t ω - P n (k + 1) t ω = ∫ s in (0 : ℝ)..(t : ℝ), f s := by
        have hp2 : P n (k + 2) t ω = x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
            OMA.P_mo_204078.mcShane b n (P n (k + 1) s.toNNReal ω + ω_proc s.toNNReal ω) := rfl
        have hp1 : P n (k + 1) t ω = x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
            OMA.P_mo_204078.mcShane b n (P n k s.toNNReal ω + ω_proc s.toNNReal ω) := rfl
        rw [hp2, hp1, add_sub_add_left_eq_sub, intervalIntegral.integral_sub hg₁_int hg₀_int]
      rw [hsub]
      let c : ℝ := M₁ * (n + 1 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)
      have hpow_int : IntervalIntegrable (fun s : ℝ => c * s ^ (k + 1)) volume 0 (t : ℝ) :=
        (continuous_const.mul (continuous_pow (k + 1))).intervalIntegrable 0 t
      have hmono : ∫ s in (0 : ℝ)..(t : ℝ), |f s| ≤ ∫ s in (0 : ℝ)..(t : ℝ), c * s ^ (k + 1) := by
        refine intervalIntegral.integral_mono_on t.2 (hg₁_int.sub hg₀_int).abs hpow_int fun s hs => ?_
        have hlip := OMA.P_mo_204078.mcShane_lip hb_bdd n
          (P n (k + 1) s.toNNReal ω + ω_proc s.toNNReal ω) (P n k s.toNNReal ω + ω_proc s.toNNReal ω)
        rw [add_sub_add_right_eq_sub] at hlip
        have hih := ih s.toNNReal ω
        rw [Real.coe_toNNReal s hs.1] at hih
        calc |f s| ≤ (n + 1 : ℝ) * |P n (k + 1) s.toNNReal ω - P n k s.toNNReal ω| := hlip
          _ ≤ (n + 1 : ℝ) * (M₁ * ((n + 1 : ℝ) ^ k * s ^ (k + 1) / ((k + 1).factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left hih (by positivity)
          _ = c * s ^ (k + 1) := by dsimp [c]; ring
      have hnorm : |∫ s in (0 : ℝ)..(t : ℝ), f s| ≤ ∫ s in (0 : ℝ)..(t : ℝ), |f s| := by
        simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (a := (0 : ℝ)) (b := (t : ℝ)) (f := f) t.2
      refine hnorm.trans (hmono.trans_eq ?_)
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp only [zero_pow (Nat.succ_ne_zero _), sub_zero]
      have hfac : ((k + 2 : ℕ) : ℝ) * ((k + 1).factorial : ℝ) = ((k + 2).factorial : ℝ) := by
        exact_mod_cast (Nat.factorial_succ (k + 1)).symm
      have hk2 : ((k + 1 : ℕ) : ℝ) + 1 = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
      dsimp [c]; rw [hk2]; field_simp; rw [← hfac]; ring
  let x_n : ℕ → ℝ≥0 → Ω → ℝ := fun n t ω => limUnder atTop fun k => P n k t ω
  have hx_n_tend : ∀ n t ω, Tendsto (fun k => P n k t ω) atTop (𝓝 (x_n n t ω)) := fun n t ω =>
    tendsto_nhds_limUnder <| cauchySeq_tendsto_of_complete <| cauchySeq_of_dist_le_of_summable
      (fun k => M₁ * ((n + 1 : ℝ) ^ k * (t : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ)))
      (fun k => by rw [Real.dist_eq, abs_sub_comm]; exact hP_diff n k t ω)
      (Summable.of_nonneg_of_le (fun k => by positivity) (fun k => by
        have hfac : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_le (Nat.le_succ k)
        calc M₁ * ((n + 1 : ℝ) ^ k * (t : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ))
            ≤ M₁ * ((n + 1 : ℝ) ^ k * (t : ℝ) ^ (k + 1) / (k.factorial : ℝ)) := by gcongr
          _ = M₁ * (t : ℝ) * (((n + 1 : ℝ) * (t : ℝ)) ^ k / (k.factorial : ℝ)) := by rw [mul_pow, pow_succ]; ring)
        ((Real.summable_pow_div_factorial ((n + 1 : ℝ) * (t : ℝ))).mul_left (M₁ * (t : ℝ))))
  have hx_n_lip : ∀ n ω t₁ t₂, |x_n n t₁ ω - x_n n t₂ ω| ≤ M₁ * |(t₁ : ℝ) - (t₂ : ℝ)| := fun n ω t₁ t₂ =>
    le_of_tendsto ((hx_n_tend n t₁ ω).sub (hx_n_tend n t₂ ω) |>.abs)
      (Eventually.of_forall fun k => (hP_prog n k).2.1 ω t₁ t₂)
  have hx_n_cont : ∀ n ω, Continuous fun t => x_n n t ω := fun n ω => OMA.P_mo_204078.cont_of_lip hM₁ (hx_n_lip n ω)
  have hx_n_prog : ∀ n, IsStronglyProgressive F (x_n n) := fun n =>
    isStronglyProgressive_of_tendsto (fun k => (hP_prog n k).1)
      (tendsto_pi_nhds.mpr fun t => tendsto_pi_nhds.mpr fun ω => hx_n_tend n t ω)
  have hx_n_zero : ∀ n ω, x_n n 0 ω = x₀ := fun n ω => by
    have h0 : ∀ k, P n k 0 ω = x₀ := fun k => by cases k <;> simp [P, OMA.P_mo_204078.picard]
    exact tendsto_nhds_unique (hx_n_tend n 0 ω) (by simp [h0])
  have hx_n_eq : ∀ n ω (t : ℝ≥0), x_n n t ω = x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
      OMA.P_mo_204078.mcShane b n (x_n n s.toNNReal ω + ω_proc s.toNNReal ω) := fun n ω t => by
    have h_int_tend : Tendsto (fun k => x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
        OMA.P_mo_204078.mcShane b n (P n k s.toNNReal ω + ω_proc s.toNNReal ω))
        atTop (𝓝 (x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
          OMA.P_mo_204078.mcShane b n (x_n n s.toNNReal ω + ω_proc s.toNNReal ω))) :=
      tendsto_const_nhds.add (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M₁)
        (Eventually.of_forall fun k =>
          (OMA.P_mo_204078.mcShane_int hω_prog hb_bdd n (hP_prog n k).1 ω 0 t).def'.aestronglyMeasurable)
        (Eventually.of_forall fun _ => Eventually.of_forall fun _ _ => by
          simpa [Real.norm_eq_abs] using OMA.P_mo_204078.mcShane_bdd hb_bdd n _)
        intervalIntegrable_const
        (Eventually.of_forall fun s _ => (OMA.P_mo_204078.mcShane_cont hb_bdd n).continuousAt.tendsto.comp
          ((hx_n_tend n s.toNNReal ω).add tendsto_const_nhds)))
    exact tendsto_nhds_unique ((hx_n_tend n t ω).comp (tendsto_add_atTop_nat 1)) h_int_tend
  have hx_n_anti : ∀ n t ω, x_n (n + 1) t ω ≤ x_n n t ω := by
    intro n t ω; by_contra hlt; push Not at hlt
    let A : Set ℝ≥0 := { s : ℝ≥0 | s ≤ t ∧ x_n (n + 1) s ω ≤ x_n n s ω }
    have hτ_mem : sSup A ∈ A :=
      (isClosed_Iic.inter (isClosed_le (hx_n_cont (n + 1) ω) (hx_n_cont n ω))).csSup_mem
        ⟨0, t.2, show x_n (n + 1) 0 ω ≤ x_n n 0 ω by rw [hx_n_zero, hx_n_zero]⟩ ⟨t, fun _ hs => hs.1⟩
    set τ : ℝ≥0 := sSup A
    have hτ_lt : τ < t := lt_of_le_of_ne hτ_mem.1 fun heq => by have := hτ_mem.2; rw [heq] at this; linarith
    have hτ_gt : ∀ s : ℝ≥0, τ < s → s ≤ t → x_n n s ω < x_n (n + 1) s ω := fun s hτs hst => by
      by_contra hle; push Not at hle; exact hτs.not_ge (le_csSup ⟨t, fun _ hs => hs.1⟩ ⟨hst, hle⟩)
    let gap : ℝ := 1 / (n + 1 : ℝ) - 1 / (n + 2 : ℝ)
    have hgap : 0 < gap := by
      dsimp [gap]; rw [sub_pos, one_div_lt_one_div (by positivity) (by positivity)]; linarith
    have hτ_eq : x_n (n + 1) τ ω = x_n n τ ω := by
      refine le_antisymm hτ_mem.2 ?_
      let seq : ℕ → ℝ≥0 := fun k => τ + ⟨min ((t : ℝ) - (τ : ℝ)) (1 / ((k : ℝ) + 1)),
        le_min (sub_nonneg.mpr hτ_lt.le) (by positivity)⟩
      have hseq_tend : Tendsto seq atTop (𝓝 τ) := by
        rw [← NNReal.tendsto_coe]
        have h1 : Tendsto (fun k : ℕ => (τ : ℝ) + min ((t : ℝ) - (τ : ℝ)) (1 / ((k : ℝ) + 1)))
            atTop (𝓝 ((τ : ℝ) + min ((t : ℝ) - (τ : ℝ)) 0)) :=
          tendsto_const_nhds.add (tendsto_const_nhds.min tendsto_one_div_add_atTop_nhds_zero_nat)
        rw [min_eq_right (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hτ_lt.le)), add_zero] at h1
        exact h1
      exact le_of_tendsto_of_tendsto ((hx_n_cont n ω).continuousAt.tendsto.comp hseq_tend)
        ((hx_n_cont (n + 1) ω).continuousAt.tendsto.comp hseq_tend)
        (Eventually.of_forall fun k => (hτ_gt (seq k)
          (lt_add_of_pos_right τ (Subtype.mk_lt_mk.mpr (lt_min (sub_pos.mpr hτ_lt) (by positivity))))
          (by change (τ : ℝ) + min ((t : ℝ) - (τ : ℝ)) (1 / ((k : ℝ) + 1)) ≤ (t : ℝ)
              linarith [min_le_left ((t : ℝ) - (τ : ℝ)) (1 / ((k : ℝ) + 1))])).le)
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp
      (((hx_n_cont (n + 1) ω).sub (hx_n_cont n ω)).continuousAt (x := τ)) (gap / (2 * (n + 1 : ℝ))) (by positivity)
    let u : ℝ≥0 := τ + ⟨min (((t : ℝ) - (τ : ℝ)) / 2) (δ / 2),
      le_min (by linarith [show (τ : ℝ) < t from hτ_lt]) (by positivity)⟩
    have hτu : τ < u := lt_add_of_pos_right τ (Subtype.mk_lt_mk.mpr
      (lt_min (by linarith [show (τ : ℝ) < t from hτ_lt]) (by positivity)))
    have hut : u ≤ t := by
      change (τ : ℝ) + min (((t : ℝ) - (τ : ℝ)) / 2) (δ / 2) ≤ (t : ℝ)
      linarith [min_le_left (((t : ℝ) - (τ : ℝ)) / 2) (δ / 2)]
    have h_mono_int : ∫ s in (τ : ℝ)..(u : ℝ),
        OMA.P_mo_204078.mcShane b (n + 1) (x_n (n + 1) s.toNNReal ω + ω_proc s.toNNReal ω) ≤
        ∫ s in (τ : ℝ)..(u : ℝ),
        OMA.P_mo_204078.mcShane b n (x_n n s.toNNReal ω + ω_proc s.toNNReal ω) := by
      refine intervalIntegral.integral_mono_on hτu.le
        (OMA.P_mo_204078.mcShane_int hω_prog hb_bdd (n + 1) (hx_n_prog (n + 1)) ω τ u)
        (OMA.P_mo_204078.mcShane_int hω_prog hb_bdd n (hx_n_prog n) ω τ u) fun s hs => ?_
      have hsτ : dist s.toNNReal τ < δ := by
        rw [NNReal.dist_eq, Real.coe_toNNReal s (τ.2.trans hs.1), abs_of_nonneg (sub_nonneg.mpr hs.1)]
        have huτ : (u : ℝ) - (τ : ℝ) ≤ δ / 2 := by
          change (τ : ℝ) + min (((t : ℝ) - (τ : ℝ)) / 2) (δ / 2) - (τ : ℝ) ≤ δ / 2
          linarith [min_le_right (((t : ℝ) - (τ : ℝ)) / 2) (δ / 2)]
        linarith [hs.2]
      have hdiff_s : |x_n (n + 1) s.toNNReal ω - x_n n s.toNNReal ω| < gap / (2 * (n + 1 : ℝ)) := by
        simpa [Real.dist_eq, hτ_eq] using hδ_lt hsτ
      have hgap_s := OMA.P_mo_204078.mcShane_antitone_gap hb_bdd n (x_n (n + 1) s.toNNReal ω + ω_proc s.toNNReal ω)
      have hlip_s := OMA.P_mo_204078.mcShane_lip hb_bdd n
        (x_n (n + 1) s.toNNReal ω + ω_proc s.toNNReal ω) (x_n n s.toNNReal ω + ω_proc s.toNNReal ω)
      rw [add_sub_add_right_eq_sub] at hlip_s
      have hmul : (n + 1 : ℝ) * |x_n (n + 1) s.toNNReal ω - x_n n s.toNNReal ω| < gap / 2 := by
        have := mul_lt_mul_of_pos_left hdiff_s (show (0 : ℝ) < n + 1 by positivity)
        have hsimp : (n + 1 : ℝ) * (gap / (2 * (n + 1 : ℝ))) = gap / 2 := by field_simp
        linarith
      linarith [(abs_le.mp hlip_s).2]
    have hd1 : x_n (n + 1) u ω - x_n (n + 1) τ ω = ∫ s in (τ : ℝ)..(u : ℝ),
        OMA.P_mo_204078.mcShane b (n + 1) (x_n (n + 1) s.toNNReal ω + ω_proc s.toNNReal ω) := by
      rw [hx_n_eq (n + 1) ω u, hx_n_eq (n + 1) ω τ, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left
          (OMA.P_mo_204078.mcShane_int hω_prog hb_bdd (n + 1) (hx_n_prog (n + 1)) ω 0 u)
          (OMA.P_mo_204078.mcShane_int hω_prog hb_bdd (n + 1) (hx_n_prog (n + 1)) ω 0 τ)]
    have hd0 : x_n n u ω - x_n n τ ω = ∫ s in (τ : ℝ)..(u : ℝ),
        OMA.P_mo_204078.mcShane b n (x_n n s.toNNReal ω + ω_proc s.toNNReal ω) := by
      rw [hx_n_eq n ω u, hx_n_eq n ω τ, add_sub_add_left_eq_sub,
        intervalIntegral.integral_interval_sub_left
          (OMA.P_mo_204078.mcShane_int hω_prog hb_bdd n (hx_n_prog n) ω 0 u)
          (OMA.P_mo_204078.mcShane_int hω_prog hb_bdd n (hx_n_prog n) ω 0 τ)]
    exact absurd (hτ_gt u hτu hut) (not_lt.mpr (by linarith))
  let x : ℝ≥0 → Ω → ℝ := fun t ω => ⨅ n : ℕ, x_n n t ω
  have hx_tend : ∀ t ω, Tendsto (fun n => x_n n t ω) atTop (𝓝 (x t ω)) := fun t ω =>
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => hx_n_anti n t ω)
      ⟨x₀ - M₁ * (t : ℝ), Set.forall_mem_range.mpr fun n => by
        have hlip0 := hx_n_lip n ω t 0
        rw [hx_n_zero, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg t)] at hlip0
        linarith [(abs_le.mp hlip0).1]⟩
  have hx_cont : ∀ ω, Continuous fun t => x t ω := fun ω =>
    OMA.P_mo_204078.cont_of_lip hM₁ fun t₁ t₂ =>
      le_of_tendsto ((hx_tend t₁ ω).sub (hx_tend t₂ ω) |>.abs) (Eventually.of_forall fun n => hx_n_lip n ω t₁ t₂)
  have hx_prog : IsStronglyProgressive F x :=
    isStronglyProgressive_of_tendsto hx_n_prog
      (tendsto_pi_nhds.mpr fun t => tendsto_pi_nhds.mpr fun ω => hx_tend t ω)
  refine ⟨x, hx_prog.stronglyAdapted.adapted, hx_cont, fun ω t => ?_⟩
  have h_int_tend : Tendsto (fun n => x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
      OMA.P_mo_204078.mcShane b n (x_n n s.toNNReal ω + ω_proc s.toNNReal ω))
      atTop (𝓝 (x₀ + ∫ s in (0 : ℝ)..(t : ℝ), b (x s.toNNReal ω + ω_proc s.toNNReal ω))) :=
    tendsto_const_nhds.add (intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M₁)
      (Eventually.of_forall fun n =>
        (OMA.P_mo_204078.mcShane_int hω_prog hb_bdd n (hx_n_prog n) ω 0 t).def'.aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun _ _ => by
        simpa [Real.norm_eq_abs] using OMA.P_mo_204078.mcShane_bdd hb_bdd n _)
      intervalIntegrable_const
      (Eventually.of_forall fun s _ =>
        OMA.P_mo_204078.mcShane_tendsto hb_cont hb_bdd ((hx_tend s.toNNReal ω).add tendsto_const_nhds)))
  have h_eq_n : (fun n => x₀ + ∫ s in (0 : ℝ)..(t : ℝ),
      OMA.P_mo_204078.mcShane b n (x_n n s.toNNReal ω + ω_proc s.toNNReal ω)) = fun n => x_n n t ω :=
    funext fun n => (hx_n_eq n ω t).symm
  rw [h_eq_n] at h_int_tend
  exact tendsto_nhds_unique (hx_tend t ω) h_int_tend

