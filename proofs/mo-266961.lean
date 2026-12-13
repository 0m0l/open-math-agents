import OMAStatements.S_mo_266961

namespace OMA.P_mo_266961

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

private noncomputable def AN {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (N : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t = 0 then 0 else
    (3 / ((N + 1 : ℕ) : ℝ)) *
      ∑ k ∈ Finset.range (N + 1), B (((k + 1 : ℕ) : ℝ≥0) * t / ((N + 1 : ℕ) : ℝ≥0)) ω

private noncomputable def A {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  EReal.toReal (limsup (fun N : ℕ => (AN B N t ω : EReal)) atTop)

private noncomputable def W {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  -B t ω + A B t ω

private noncomputable def covAB (s t : ℝ≥0) : ℝ :=
  if s = 0 then 0 else if s ≤ t then (3 / 2 : ℝ) * s else 3 * t - (3 / 2 : ℝ) * (t : ℝ) ^ 2 / s

private noncomputable def covAA (s t : ℝ≥0) : ℝ :=
  if s = 0 ∨ t = 0 then 0
  else if s ≤ t then (9 / 2 : ℝ) * s - (3 / 2 : ℝ) * (s : ℝ) ^ 2 / t
  else (9 / 2 : ℝ) * t - (3 / 2 : ℝ) * (t : ℝ) ^ 2 / s

/-! ### Part 1: 1D Riemann sums and exact integrals of `min` -/

private lemma riemannSum_sub_integral_le {f : ℝ → ℝ} {T M : ℝ} (hT : 0 < T) (N : ℕ)
    (hf : ContinuousOn f (Set.Icc 0 T))
    (hM : ∀ k ∈ Finset.range (N + 1), ∀ u ∈ Set.Icc ((k : ℝ) * T / (N + 1)) (((k + 1 : ℕ) : ℝ) * T / (N + 1)),
      |f u - f (((k + 1 : ℕ) : ℝ) * T / (N + 1))| ≤ M) :
    |(1 / ((N + 1 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.range (N + 1), f (((k + 1 : ℕ) : ℝ) * T / (N + 1)) -
      (1 / T) * ∫ u in (0 : ℝ)..T, f u| ≤ M := by
  have hNpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  let a : ℕ → ℝ := fun k => (k : ℝ) * T / (N + 1 : ℕ)
  have ha_mem : ∀ k ≤ N + 1, a k ∈ Set.Icc 0 T := fun k hk => by
    constructor
    · positivity
    · dsimp [a]
      rw [div_le_iff₀ hNpos]
      have hk' : (k : ℝ) ≤ (N + 1 : ℕ) := by exact_mod_cast hk
      nlinarith
  have hint : ∀ k < N + 1, IntervalIntegrable f volume (a k) (a (k + 1)) := fun k hk => by
    apply ContinuousOn.intervalIntegrable
    refine hf.mono ?_
    rw [Set.uIcc_of_le]
    · exact Set.Icc_subset_Icc (ha_mem k (by omega)).1 (ha_mem (k + 1) (by omega)).2
    · dsimp [a]; gcongr; exact_mod_cast Nat.le_succ k
  have hsplit : ∫ u in (0 : ℝ)..T, f u = ∑ k ∈ Finset.range (N + 1), ∫ u in a k..a (k + 1), f u := by
    have h0 : a 0 = 0 := by simp [a]
    have h1 : a (N + 1) = T := by
      dsimp [a]
      field_simp [hNpos.ne']
    rw [← h0, ← h1]
    exact (intervalIntegral.sum_integral_adjacent_intervals hint).symm
  have hstep : ∀ k : ℕ, a (k + 1) - a k = T / (N + 1 : ℕ) := fun k => by
    dsimp [a]; push_cast; ring
  have hdiff : (1 / ((N + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.range (N + 1), f (a (k + 1)) -
      (1 / T) * ∫ u in (0 : ℝ)..T, f u =
      (1 / T) * ∑ k ∈ Finset.range (N + 1),
        ∫ u in a k..a (k + 1), (f (a (k + 1)) - f u) := by
    rw [hsplit]
    have hconst : ∀ k ∈ Finset.range (N + 1),
        ∫ u in a k..a (k + 1), (f (a (k + 1)) - f u) =
          (T / (N + 1 : ℕ)) * f (a (k + 1)) - ∫ u in a k..a (k + 1), f u := fun k hk => by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hint k (Finset.mem_range.mp hk)),
        intervalIntegral.integral_const, smul_eq_mul, hstep k]
    rw [Finset.sum_congr rfl hconst, Finset.sum_sub_distrib, ← Finset.mul_sum]
    field_simp [hT.ne', hNpos.ne']
  have hterm : ∀ k ∈ Finset.range (N + 1),
      |∫ u in a k..a (k + 1), (f (a (k + 1)) - f u)| ≤ (T / (N + 1 : ℕ)) * M := fun k hk => by
    have hle : a k ≤ a (k + 1) := by dsimp [a]; gcongr; exact_mod_cast Nat.le_succ k
    have hbound : ∀ u ∈ Set.Ioc (a k) (a (k + 1)), ‖f (a (k + 1)) - f u‖ ≤ M := fun u hu => by
      rw [Real.norm_eq_abs, abs_sub_comm]
      simpa [a] using hM k hk u ⟨le_of_lt (by simpa [a] using hu.1), by simpa [a] using hu.2⟩
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k) (b := a (k + 1))
      (f := fun u => f (a (k + 1)) - f u) (C := M) (fun u hu => by
        rw [Set.uIoc_of_le hle] at hu; exact hbound u hu)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), hstep k] at this
    linarith
  have h1 : |(1 / ((N + 1 : ℕ) : ℝ)) *
      ∑ k ∈ Finset.range (N + 1), f (((k + 1 : ℕ) : ℝ) * T / (N + 1)) -
      (1 / T) * ∫ u in (0 : ℝ)..T, f u| =
      (1 / T) * |∑ k ∈ Finset.range (N + 1), ∫ u in a k..a (k + 1), (f (a (k + 1)) - f u)| := by
    have ha' : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * T / (N + 1) = a (k + 1) := fun k => by
      simp [a]
    simp_rw [ha']
    rw [hdiff, abs_mul, abs_of_pos (one_div_pos.mpr hT)]
  rw [h1]
  calc (1 / T) * |∑ k ∈ Finset.range (N + 1), ∫ u in a k..a (k + 1), (f (a (k + 1)) - f u)|
      ≤ (1 / T) * ∑ k ∈ Finset.range (N + 1), |∫ u in a k..a (k + 1), (f (a (k + 1)) - f u)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (1 / T) * ∑ _k ∈ Finset.range (N + 1), ((T / (N + 1 : ℕ)) * M) := by
        gcongr with k hk; exact hterm k hk
    _ = M := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hT.ne', hNpos.ne']

private lemma tendsto_riemannSum_avg {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf : ContinuousOn f (Set.Icc 0 T)) :
    Tendsto (fun N : ℕ =>
      (1 / ((N + 1 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.range (N + 1), f (((k + 1 : ℕ) : ℝ) * T / (N + 1)))
      atTop (nhds ((1 / T) * ∫ u in (0 : ℝ)..T, f u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_spec⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (T / δ)
  refine ⟨N₀, fun N hN => ?_⟩
  rw [Real.dist_eq]
  have hstep_lt : T / ((N + 1 : ℕ) : ℝ) < δ := by
    have hN1 : (N₀ : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hN
    have hgt : T / δ < ((N + 1 : ℕ) : ℝ) := lt_trans hN₀ hN1
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hgt
    linarith
  have hle := riemannSum_sub_integral_le hT N hf (M := ε / 2) (fun k hk u hu => by
    have hk' : k < N + 1 := Finset.mem_range.mp hk
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hNcast : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; rfl
    have h1 : u ∈ Set.Icc 0 T := by
      refine ⟨le_trans (by positivity) hu.1, le_trans hu.2 ?_⟩
      rw [div_le_iff₀ hNpos]
      have : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by rw [← hNcast]; exact_mod_cast hk'
      nlinarith
    have h2 : (((k + 1 : ℕ) : ℝ) * T / ((N : ℝ) + 1)) ∈ Set.Icc 0 T := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hNpos]
      have : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by rw [← hNcast]; exact_mod_cast hk'
      nlinarith
    have hdist : dist u (((k + 1 : ℕ) : ℝ) * T / ((N : ℝ) + 1)) < δ := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2)]
      have hdiff : ((k + 1 : ℕ) : ℝ) * T / ((N : ℝ) + 1) - (k : ℝ) * T / ((N : ℝ) + 1) =
          T / ((N + 1 : ℕ) : ℝ) := by rw [hNcast]; push_cast; ring
      linarith [hu.1]
    exact le_of_lt (by simpa [Real.dist_eq] using hδ_spec u h1 _ h2 hdist))
  linarith

private lemma integral_min_eq (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ u in (0 : ℝ)..s, min u t =
      if s ≤ t then s ^ 2 / 2 else t * s - t ^ 2 / 2 := by
  split_ifs with hst
  · have hcongr : Set.EqOn (fun u => min u t) id (Set.uIcc 0 s) := fun u hu => by
      rw [Set.uIcc_of_le hs] at hu
      exact min_eq_left (le_trans hu.2 hst)
    rw [intervalIntegral.integral_congr hcongr]
    simp
  · push Not at hst
    have h1 : ∫ u in (0 : ℝ)..t, min u t = t ^ 2 / 2 := by
      have hcongr : Set.EqOn (fun u => min u t) id (Set.uIcc 0 t) := fun u hu => by
        rw [Set.uIcc_of_le ht] at hu
        exact min_eq_left hu.2
      rw [intervalIntegral.integral_congr hcongr]
      simp
    have h2 : ∫ u in t..s, min u t = t * (s - t) := by
      have hcongr : Set.EqOn (fun u => min u t) (fun _ => t) (Set.uIcc t s) := fun u hu => by
        rw [Set.uIcc_of_le (le_of_lt hst)] at hu
        exact min_eq_right hu.1
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (b := t) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), h1, h2]
    ring

private lemma integral_covAB_eq (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t) :
    (9 / (s * t)) * ∫ u in (0 : ℝ)..s, (∫ v in (0 : ℝ)..t, min u v) =
      (9 / 2 : ℝ) * s - (3 / 2 : ℝ) * s ^ 2 / t := by
  have hcongr : Set.EqOn (fun u => ∫ v in (0 : ℝ)..t, min u v)
      (fun u => u * t - u ^ 2 / 2) (Set.uIcc 0 s) := fun u hu => by
    rw [Set.uIcc_of_le (le_of_lt hs)] at hu
    dsimp only
    have hmin : (fun v => min u v) = (fun v => min v u) := funext fun v => min_comm u v
    rw [hmin, integral_min_eq t u (le_of_lt ht) hu.1]
    split_ifs with htu
    · have : u = t := le_antisymm (le_trans hu.2 hst) htu
      subst this; ring
    · ring
  rw [intervalIntegral.integral_congr hcongr]
  have hint : ∫ u in (0 : ℝ)..s, (u * t - u ^ 2 / 2) = s ^ 2 * t / 2 - s ^ 3 / 6 := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_div]
    simp
    ring
  rw [hint]
  field_simp [hs.ne', ht.ne']
  ring

/-! ### Part 2: Adaptedness, pointwise convergence, and path continuity of `W` -/

private lemma measurable_AN {Ω : Type*} {m : MeasurableSpace Ω}
    (B : ℝ≥0 → Ω → ℝ) (hBm : ∀ t, StronglyMeasurable (B t)) (N : ℕ) (t : ℝ≥0) :
    Measurable[Filtration.natural B hBm t] (AN B N t) := by
  unfold AN
  split_ifs with ht
  · exact measurable_const
  · apply Measurable.const_mul
    refine Finset.measurable_sum _ fun k hk => ?_
    have hk' : k + 1 ≤ N + 1 := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    let s : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) * t / ((N + 1 : ℕ) : ℝ≥0)
    have hst : s ≤ t := by
      dsimp [s]
      rw [div_le_iff₀ (by positivity)]
      calc ((k + 1 : ℕ) : ℝ≥0) * t ≤ ((N + 1 : ℕ) : ℝ≥0) * t := by gcongr
        _ = t * ((N + 1 : ℕ) : ℝ≥0) := mul_comm _ _
    have hm1 : Measurable[MeasurableSpace.comap (B s) inferInstance] (B s) :=
      comap_measurable (B s)
    have hle : MeasurableSpace.comap (B s) inferInstance ≤ Filtration.natural B hBm t :=
      le_iSup₂ (f := fun j (_ : j ≤ t) => MeasurableSpace.comap (B j) inferInstance) s hst
    exact hm1.mono hle le_rfl

private lemma adapted_W {Ω : Type*} {m : MeasurableSpace Ω}
    (B : ℝ≥0 → Ω → ℝ) (hBm : ∀ t, StronglyMeasurable (B t)) :
    Adapted (Filtration.natural B hBm) (W B) := by
  intro t
  have hBt : Measurable[Filtration.natural B hBm t] (B t) :=
    (comap_measurable (B t)).mono
      (le_iSup₂ (f := fun j (_ : j ≤ t) => MeasurableSpace.comap (B j) inferInstance) t le_rfl) le_rfl
  have hAt : Measurable[Filtration.natural B hBm t] (A B t) := by
    unfold A
    refine Measurable.ereal_toReal ?_
    exact Measurable.limsup fun N => continuous_coe_real_ereal.measurable.comp
      (measurable_AN B hBm N t)
  exact hBt.neg.add hAt

private lemma tendsto_AN_of_continuous {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) {ω : Ω}
    (hcont : Continuous (B · ω)) (t : ℝ≥0) :
    Tendsto (fun N : ℕ => AN B N t ω) atTop
      (nhds (if t = 0 then 0 else (3 / (t : ℝ)) * ∫ u in (0 : ℝ)..(t : ℝ), B u.toNNReal ω)) := by
  by_cases ht : t = 0
  · simp [AN, ht]
  · simp only [AN, ht, ↓reduceIte]
    have htpos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    have hf : ContinuousOn (fun u : ℝ => B u.toNNReal ω) (Set.Icc 0 (t : ℝ)) :=
      (hcont.comp continuous_real_toNNReal).continuousOn
    have hlim := (tendsto_riemannSum_avg htpos hf).const_mul 3
    have hrhs : 3 * ((1 / (t : ℝ)) * ∫ u in (0 : ℝ)..(t : ℝ), B u.toNNReal ω) =
        (3 / (t : ℝ)) * ∫ u in (0 : ℝ)..(t : ℝ), B u.toNNReal ω := by ring
    rw [hrhs] at hlim
    refine hlim.congr fun N => ?_
    have hcoeff : 3 * (1 / ((N + 1 : ℕ) : ℝ)) = 3 / ((N + 1 : ℕ) : ℝ) := by ring
    rw [← mul_assoc, hcoeff]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ (by positivity)]
    simp

private lemma A_eq_of_continuous {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) {ω : Ω}
    (hcont : Continuous (B · ω)) (t : ℝ≥0) :
    A B t ω = if t = 0 then 0 else (3 / (t : ℝ)) * ∫ u in (0 : ℝ)..(t : ℝ), B u.toNNReal ω := by
  have hlim := tendsto_AN_of_continuous B hcont t
  have hlimE : Tendsto (fun N : ℕ => (AN B N t ω : EReal)) atTop
      (nhds ((if t = 0 then 0 else (3 / (t : ℝ)) * ∫ u in (0 : ℝ)..(t : ℝ), B u.toNNReal ω : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hlim
  simp [A, hlimE.limsup_eq]

private lemma continuous_W_of_continuous {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) {ω : Ω}
    (hcont : Continuous (B · ω)) (h0 : B 0 ω = 0) :
    Continuous (W B · ω) := by
  have hA : Continuous (A B · ω) := by
    rw [continuous_iff_continuousAt]
    intro t
    have heq : (A B · ω) = fun s : ℝ≥0 =>
        if s = 0 then 0 else (3 / (s : ℝ)) * ∫ u in (0 : ℝ)..(s : ℝ), B u.toNNReal ω :=
      funext (A_eq_of_continuous B hcont)
    rw [heq]
    by_cases ht : t = 0
    · subst ht
      rw [ContinuousAt, if_pos rfl, Metric.tendsto_nhds_nhds]
      intro ε hε
      have h0cont := hcont.continuousAt (x := 0)
      rw [Metric.continuousAt_iff, h0] at h0cont
      obtain ⟨δ, hδ, hδ_spec⟩ := h0cont (ε / 4) (by positivity)
      refine ⟨δ, hδ, fun s hs => ?_⟩
      rw [Real.dist_eq, sub_zero]
      by_cases hs0 : s = 0
      · simp [hs0, hε]
      · simp only [hs0, ↓reduceIte]
        have hspos : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs0)
        have hbd : ∀ u ∈ Set.Ioc (0 : ℝ) (s : ℝ), ‖B u.toNNReal ω‖ ≤ ε / 4 := fun u hu => by
          have hdu : dist u.toNNReal (0 : ℝ≥0) < δ := by
            rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, Real.coe_toNNReal _ (le_of_lt hu.1),
              abs_of_pos hu.1]
            have : |(s : ℝ)| < δ := by simpa [NNReal.dist_eq] using hs
            rw [abs_of_pos hspos] at this
            exact lt_of_le_of_lt hu.2 this
          have := hδ_spec hdu
          rw [Real.dist_eq, sub_zero] at this
          exact le_of_lt (by simpa [Real.norm_eq_abs] using this)
        have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (s : ℝ))
          (f := fun u => B u.toNNReal ω) (C := ε / 4) (fun u hu => by
            rw [Set.uIoc_of_le (le_of_lt hspos)] at hu; exact hbd u hu)
        rw [Real.norm_eq_abs, sub_zero, abs_of_pos hspos] at hint_le
        rw [abs_mul, abs_of_pos (div_pos (by norm_num) hspos)]
        calc (3 / (s : ℝ)) * |∫ u in (0 : ℝ)..(s : ℝ), B u.toNNReal ω|
            ≤ (3 / (s : ℝ)) * (ε / 4 * (s : ℝ)) := by gcongr
          _ = 3 * ε / 4 := by field_simp [hspos.ne']
          _ < ε := by linarith
    · have hne : ∀ᶠ s in 𝓝 t, s ≠ 0 := isOpen_ne.mem_nhds ht
      have hcongr : (fun s : ℝ≥0 =>
          if s = 0 then 0 else (3 / (s : ℝ)) * ∫ u in (0 : ℝ)..(s : ℝ), B u.toNNReal ω) =ᶠ[𝓝 t]
          (fun s : ℝ≥0 => (3 / (s : ℝ)) * ∫ u in (0 : ℝ)..(s : ℝ), B u.toNNReal ω) :=
        hne.mono fun s hs => if_neg hs
      rw [continuousAt_congr hcongr]
      have hprim : Continuous (fun x : ℝ => ∫ u in (0 : ℝ)..x, B u.toNNReal ω) :=
        intervalIntegral.continuous_primitive (fun a b =>
          (hcont.comp continuous_real_toNNReal).intervalIntegrable a b) 0
      have htR : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr ht
      exact ContinuousAt.mul (ContinuousAt.div continuousAt_const NNReal.continuous_coe.continuousAt htR)
        (hprim.continuousAt.comp NNReal.continuous_coe.continuousAt)
  exact hcont.neg.add hA

/-! ### Part 3: Gaussian limit theorem via characteristic functions -/

private lemma hasLaw_gaussianReal_of_tendsto_ae {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {XN : ℕ → Ω → ℝ} {X : Ω → ℝ} {v : ℝ}
    (hG : ∀ N, HasGaussianLaw (XN N) P)
    (hmean : ∀ N, P[XN N] = 0)
    (hXm : AEMeasurable X P)
    (htend : ∀ᵐ ω ∂P, Tendsto (fun N => XN N ω) atTop (nhds (X ω)))
    (hvar : Tendsto (fun N => Var[XN N; P]) atTop (nhds v)) :
    HasLaw X (gaussianReal 0 v.toNNReal) P := by
  have hv_nonneg : 0 ≤ v := ge_of_tendsto hvar (Eventually.of_forall fun N => variance_nonneg _ _)
  refine ⟨hXm, ?_⟩
  apply Measure.ext_of_charFun
  ext ξ
  have hLHS : Tendsto (fun N => charFun (P.map (XN N)) ξ) atTop (nhds (charFun (P.map X) ξ)) := by
    have hcf : ∀ (Y : Ω → ℝ), AEMeasurable Y P →
        charFun (P.map Y) ξ = ∫ ω, Complex.exp (↑(ξ * Y ω) * Complex.I) ∂P := fun Y hYm => by
      rw [charFun_apply_real, integral_map hYm (by fun_prop)]
      congr 1; ext ω; push_cast; ring_nf
    simp_rw [fun N => hcf (XN N) (hG N).aemeasurable, hcf X hXm]
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun N => by
        have := (hG N).aemeasurable
        fun_prop)
      (integrable_const 1)
      (fun N => Eventually.of_forall fun ω => by
        rw [Complex.norm_exp_ofReal_mul_I])
      ?_
    filter_upwards [htend] with ω hω
    have hc : Continuous (fun r : ℝ => Complex.exp (↑(ξ * r) * Complex.I)) := by fun_prop
    exact hc.continuousAt.tendsto.comp hω
  have hRHS : Tendsto (fun N => charFun (P.map (XN N)) ξ) atTop
      (nhds (charFun (gaussianReal 0 v.toNNReal) ξ)) := by
    have hN : ∀ N, charFun (P.map (XN N)) ξ =
        Complex.exp (-(↑(Var[XN N; P]) * (ξ : ℂ) ^ 2 / 2)) := fun N => by
      rw [(hG N).map_eq_gaussianReal, hmean N, charFun_gaussianReal]
      simp [Real.coe_toNNReal _ (variance_nonneg _ _)]
    simp_rw [hN]
    rw [charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Real.coe_toNNReal _ hv_nonneg]
    have hc : Continuous (fun r : ℝ => Complex.exp (-(↑r * (ξ : ℂ) ^ 2 / 2))) := by fun_prop
    exact hc.continuousAt.tendsto.comp hvar
  exact tendsto_nhds_unique hLHS hRHS

/-! ### Part 4: Covariance limits for `(AN, B)` -/

private lemma hasGaussianLaw_AN_B_comb {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    {k : ℕ} (a b : Fin k → ℝ) (t : Fin k → ℝ≥0) (N : ℕ) :
    HasGaussianLaw (fun ω => ∑ i : Fin k, (a i * AN B N (t i) ω + b i * B (t i) ω)) P := by
  let term : Fin k ⊕ (Fin k × Fin (N + 1)) → Ω → ℝ :=
    Sum.elim (fun i ω => b i * B (t i) ω)
      (fun p ω => (if t p.1 = 0 then 0 else a p.1 * (3 / ((N + 1 : ℕ) : ℝ))) *
        B (((p.2.1 + 1 : ℕ) : ℝ≥0) * t p.1 / ((N + 1 : ℕ) : ℝ≥0)) ω)
  let ts : Fin k ⊕ (Fin k × Fin (N + 1)) → ℝ≥0 :=
    Sum.elim t (fun p => ((p.2.1 + 1 : ℕ) : ℝ≥0) * t p.1 / ((N + 1 : ℕ) : ℝ≥0))
  let cs : Fin k ⊕ (Fin k × Fin (N + 1)) → ℝ :=
    Sum.elim b (fun p => if t p.1 = 0 then 0 else a p.1 * (3 / ((N + 1 : ℕ) : ℝ)))
  have hgp : IsGaussianProcess (fun j ω => cs j * B (ts j) ω) P :=
    (hB.isGaussianProcess.comp_right ts).smul cs
  have hsum := hgp.hasGaussianLaw_fun_sum (I := Finset.univ)
  refine hsum.congr (Eventually.of_forall fun ω => ?_)
  simp only [Fintype.sum_sum_type, cs, ts, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.sum_add_distrib, add_comm]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold AN
  split_ifs with ht
  · simp
  · dsimp only
    rw [← mul_assoc, ← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]

private lemma integral_AN {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (N : ℕ) (t : ℝ≥0) :
    P[AN B N t] = 0 := by
  unfold AN
  split_ifs with ht
  · simp
  · rw [integral_const_mul, integral_finsetSum]
    · simp [hB.integral_eval]
    · intro k _; exact hB.integrable_eval _

private lemma memLp_two_AN {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (N : ℕ) (t : ℝ≥0) :
    MemLp (AN B N t) 2 P := by
  unfold AN
  split_ifs with ht
  · exact memLp_const 0
  · refine MemLp.const_mul ?_ _
    exact memLp_finsetSum _ fun k _ => (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two

private lemma cov_AN_B_eq {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (N : ℕ) (s t : ℝ≥0) :
    cov[AN B N s, B t; P] =
      if s = 0 then 0 else
        (3 / ((N + 1 : ℕ) : ℝ)) *
          ∑ k ∈ Finset.range (N + 1), min ((((k + 1 : ℕ) : ℝ) * s) / (N + 1)) (t : ℝ) := by
  unfold AN
  split_ifs with hs
  · simp [covariance_const_left]
  · rw [covariance_const_mul_left]
    congr 1
    have hsum : (fun ω => ∑ k ∈ Finset.range (N + 1),
        B (((k + 1 : ℕ) : ℝ≥0) * s / ((N + 1 : ℕ) : ℝ≥0)) ω) =
        fun ω => ∑ k : Fin (N + 1), B (((k.1 + 1 : ℕ) : ℝ≥0) * s / ((N + 1 : ℕ) : ℝ≥0)) ω := by
      ext ω; exact (Fin.sum_univ_eq_sum_range _ _).symm
    rw [hsum, covariance_fun_sum_left
      (fun k => (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two)
      (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two]
    rw [Fin.sum_univ_eq_sum_range (fun k => cov[B (((k + 1 : ℕ) : ℝ≥0) * s / ((N + 1 : ℕ) : ℝ≥0)), B t; P])]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hB.covariance_eval]
    push_cast; rfl

private lemma tendsto_cov_AN_B {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (s t : ℝ≥0) :
    Tendsto (fun N => cov[AN B N s, B t; P]) atTop (nhds (covAB s t)) := by
  simp_rw [cov_AN_B_eq hB]
  by_cases hs : s = 0
  · simp [hs, covAB]
  · simp only [hs, ↓reduceIte]
    have hspos : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
    have hlim := (tendsto_riemannSum_avg hspos (f := fun u : ℝ => min u (t : ℝ))
      (by fun_prop)).const_mul 3
    have hrhs : 3 * ((1 / (s : ℝ)) * ∫ u in (0 : ℝ)..(s : ℝ), min u (t : ℝ)) = covAB s t := by
      rw [integral_min_eq (s : ℝ) (t : ℝ) (le_of_lt hspos) t.coe_nonneg]
      simp only [covAB, hs, ↓reduceIte]
      by_cases hst : s ≤ t
      · have hst' : (s : ℝ) ≤ (t : ℝ) := hst
        simp only [hst, hst', ↓reduceIte]; field_simp [hspos.ne']
      · have hst' : ¬ (s : ℝ) ≤ (t : ℝ) := fun h => hst (NNReal.coe_le_coe.mp h)
        simp only [hst, hst', ↓reduceIte]; field_simp [hspos.ne']
    rw [hrhs] at hlim
    exact hlim.congr fun N => by ring

private lemma tendsto_cov_AN_AN {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (s t : ℝ≥0) :
    Tendsto (fun N => cov[AN B N s, AN B N t; P]) atTop (nhds (covAA s t)) := by
  wlog hst : s ≤ t generalizing s t
  · have hcomm : ∀ N, cov[AN B N s, AN B N t; P] = cov[AN B N t, AN B N s; P] :=
      fun N => covariance_comm _ _
    simp_rw [hcomm]
    have hsym : covAA s t = covAA t s := by
      unfold covAA
      by_cases hs : s = 0
      · simp [hs]
      by_cases ht : t = 0
      · simp [ht]
      simp only [hs, ht, or_self, ↓reduceIte]
      have hts : t ≤ s := le_of_not_ge hst
      simp [hst, hts]
    rw [hsym]
    exact this t s (le_of_not_ge hst)
  by_cases hs : s = 0
  · subst hs
    simp only [covAA, true_or, ↓reduceIte]
    have h0 : ∀ N, cov[AN B N 0, AN B N t; P] = 0 := fun N => by
      have : AN B N 0 = fun _ => 0 := by ext ω; simp [AN]
      rw [this, covariance_const_left]
    simp_rw [h0]
    exact tendsto_const_nhds
  have ht : t ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hs) hst)
  have hspos : (0 : ℝ) < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs)
  have htpos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
  let F : ℝ → ℝ := fun u => (1 / (t : ℝ)) * ∫ v in (0 : ℝ)..(t : ℝ), min u v
  have hF_eq : ∀ u ∈ Set.Icc (0 : ℝ) (s : ℝ), F u = u - u ^ 2 / (2 * t) := fun u hu => by
    dsimp [F]
    have hmin : (fun v => min u v) = (fun v => min v u) := funext fun v => min_comm u v
    rw [hmin, integral_min_eq (t : ℝ) u (le_of_lt htpos) hu.1]
    split_ifs with htu
    · have : u = t := le_antisymm (le_trans hu.2 hst) htu
      subst this; field_simp [htpos.ne']; ring
    · field_simp [htpos.ne']
  have hF_cont : ContinuousOn F (Set.Icc 0 (s : ℝ)) :=
    (ContinuousOn.sub continuousOn_id ((continuousOn_pow 2).div_const _)).congr hF_eq
  have hlimF := (tendsto_riemannSum_avg hspos hF_cont).const_mul 9
  have hrhsF : 9 * ((1 / (s : ℝ)) * ∫ u in (0 : ℝ)..(s : ℝ), F u) = covAA s t := by
    have := integral_covAB_eq (s : ℝ) (t : ℝ) hspos htpos hst
    simp only [covAA, hs, ht, or_self, hst, ↓reduceIte]
    rw [← this]
    dsimp [F]
    rw [intervalIntegral.integral_const_mul]
    field_simp [hspos.ne', htpos.ne']
  rw [hrhsF] at hlimF
  have hdiff_zero : Tendsto (fun N : ℕ => cov[AN B N s, AN B N t; P] -
      9 * ((1 / ((N + 1 : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range (N + 1), F (((j + 1 : ℕ) : ℝ) * s / (N + 1)))) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (9 * (t : ℝ) / ε)
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have hcov_eq : cov[AN B N s, AN B N t; P] =
        9 * ((1 / ((N + 1 : ℕ) : ℝ)) *
          ∑ j ∈ Finset.range (N + 1),
            ((1 / ((N + 1 : ℕ) : ℝ)) *
              ∑ k ∈ Finset.range (N + 1),
                min (((j + 1 : ℕ) : ℝ) * s / (N + 1)) (((k + 1 : ℕ) : ℝ) * t / (N + 1)))) := by
      have hANs : AN B N s = fun ω => (3 / ((N + 1 : ℕ) : ℝ)) *
          ∑ j : Fin (N + 1), B (((j.1 + 1 : ℕ) : ℝ≥0) * s / ((N + 1 : ℕ) : ℝ≥0)) ω := by
        ext ω; simp only [AN, hs, ↓reduceIte]; rw [Fin.sum_univ_eq_sum_range (fun k => B (((k + 1 : ℕ) : ℝ≥0) * s / ((N + 1 : ℕ) : ℝ≥0)) ω)]
      have hANt : AN B N t = fun ω => (3 / ((N + 1 : ℕ) : ℝ)) *
          ∑ k : Fin (N + 1), B (((k.1 + 1 : ℕ) : ℝ≥0) * t / ((N + 1 : ℕ) : ℝ≥0)) ω := by
        ext ω; simp only [AN, ht, ↓reduceIte]; rw [Fin.sum_univ_eq_sum_range (fun k => B (((k + 1 : ℕ) : ℝ≥0) * t / ((N + 1 : ℕ) : ℝ≥0)) ω)]
      rw [hANs, hANt, covariance_const_mul_left, covariance_const_mul_right,
        covariance_fun_sum_left
          (fun j => (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two)
          (memLp_finsetSum _ fun k _ => (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two)]
      have hinner_cov : ∀ j : Fin (N + 1),
          cov[B (((j.1 + 1 : ℕ) : ℝ≥0) * s / ((N + 1 : ℕ) : ℝ≥0)),
              fun ω => ∑ k : Fin (N + 1), B (((k.1 + 1 : ℕ) : ℝ≥0) * t / ((N + 1 : ℕ) : ℝ≥0)) ω; P] =
          ∑ k ∈ Finset.range (N + 1),
            min (((j.1 + 1 : ℕ) : ℝ) * s / (N + 1)) (((k + 1 : ℕ) : ℝ) * t / (N + 1)) := fun j => by
        rw [covariance_fun_sum_right
          (fun k => (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two)
          (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two]
        rw [Fin.sum_univ_eq_sum_range (fun k => cov[B (((j.1 + 1 : ℕ) : ℝ≥0) * s / ((N + 1 : ℕ) : ℝ≥0)),
          B (((k + 1 : ℕ) : ℝ≥0) * t / ((N + 1 : ℕ) : ℝ≥0)); P])]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hB.covariance_eval]; push_cast; rfl
      simp_rw [hinner_cov]
      rw [Fin.sum_univ_eq_sum_range (fun j => ∑ k ∈ Finset.range (N + 1),
        min (((j + 1 : ℕ) : ℝ) * s / (N + 1)) (((k + 1 : ℕ) : ℝ) * t / (N + 1)))]
      rw [← Finset.mul_sum]
      ring
    rw [hcov_eq, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 9), abs_of_pos (by positivity)]
    have hinner : ∀ j ∈ Finset.range (N + 1),
        |(1 / ((N + 1 : ℕ) : ℝ)) *
            ∑ k ∈ Finset.range (N + 1),
              min (((j + 1 : ℕ) : ℝ) * s / (N + 1)) (((k + 1 : ℕ) : ℝ) * t / (N + 1)) -
          F (((j + 1 : ℕ) : ℝ) * s / (N + 1))| ≤ (t : ℝ) / ((N + 1 : ℕ) : ℝ) := fun j _ => by
      refine riemannSum_sub_integral_le htpos N (f := fun v => min (((j + 1 : ℕ) : ℝ) * s / (N + 1)) v)
        (by fun_prop) (fun k _ u hu => ?_)
      have hlip : ∀ a x y : ℝ, |min a x - min a y| ≤ |x - y| := fun a x y => by
        rcases le_total a x with hax | hxa <;> rcases le_total a y with hay | hya
        · simp [min_eq_left hax, min_eq_left hay]
        · rw [min_eq_left hax, min_eq_right hya, abs_of_nonneg (by linarith),
            abs_of_nonneg (by linarith)]; linarith
        · rw [min_eq_right hxa, min_eq_left hay, abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)]; linarith
        · rw [min_eq_right hxa, min_eq_right hya]
      calc |min (((j + 1 : ℕ) : ℝ) * s / (N + 1)) u -
            min (((j + 1 : ℕ) : ℝ) * s / (N + 1)) (((k + 1 : ℕ) : ℝ) * t / (N + 1))|
          ≤ |u - (((k + 1 : ℕ) : ℝ) * t / (N + 1))| := hlip _ _ _
        _ ≤ (t : ℝ) / ((N + 1 : ℕ) : ℝ) := by
            rw [abs_of_nonpos (sub_nonpos.mpr hu.2)]
            have : ((k + 1 : ℕ) : ℝ) * t / (N + 1) - (k : ℝ) * t / (N + 1) =
                (t : ℝ) / (N + 1 : ℕ) := by push_cast; ring
            linarith [hu.1]
    have hsum_le : |∑ j ∈ Finset.range (N + 1),
        ((1 / ((N + 1 : ℕ) : ℝ)) *
            ∑ k ∈ Finset.range (N + 1),
              min (((j + 1 : ℕ) : ℝ) * s / (N + 1)) (((k + 1 : ℕ) : ℝ) * t / (N + 1)) -
          F (((j + 1 : ℕ) : ℝ) * s / (N + 1)))| ≤ (t : ℝ) := by
      calc _ ≤ ∑ j ∈ Finset.range (N + 1),
            |(1 / ((N + 1 : ℕ) : ℝ)) *
              ∑ k ∈ Finset.range (N + 1),
                min (((j + 1 : ℕ) : ℝ) * s / (N + 1)) (((k + 1 : ℕ) : ℝ) * t / (N + 1)) -
              F (((j + 1 : ℕ) : ℝ) * s / (N + 1))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range (N + 1), ((t : ℝ) / ((N + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hinner
        _ = (t : ℝ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            field_simp [Nat.cast_add_one_ne_zero N]
    calc 9 * (1 / ((N + 1 : ℕ) : ℝ) * |∑ j ∈ Finset.range (N + 1), _|)
        ≤ 9 * (1 / ((N + 1 : ℕ) : ℝ) * (t : ℝ)) := by gcongr
      _ = 9 * (t : ℝ) / ((N + 1 : ℕ) : ℝ) := by ring
      _ < ε := by
          have hN1 : (N₀ : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hN
          have hgt : 9 * (t : ℝ) / ε < ((N + 1 : ℕ) : ℝ) := lt_trans hN₀ hN1
          rw [div_lt_iff₀ (by positivity)]
          rw [div_lt_iff₀ hε] at hgt
          linarith
  have := hdiff_zero.add hlimF
  simpa using this

/-! ### Part 5: Master linear-combination law for `(A, B)` -/

private noncomputable def quadAB {k : ℕ} (a b : Fin k → ℝ) (t : Fin k → ℝ≥0) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k,
    (a i * a j * covAA (t i) (t j) + a i * b j * covAB (t i) (t j) +
      b i * a j * covAB (t j) (t i) + b i * b j * min (t i : ℝ) (t j : ℝ))

private lemma hasLaw_comb_AB {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hBm : ∀ t, StronglyMeasurable (B t)) (hB : IsBrownianReal B P)
    {k : ℕ} (a b : Fin k → ℝ) (t : Fin k → ℝ≥0) :
    HasLaw (fun ω => ∑ i : Fin k, (a i * A B (t i) ω + b i * B (t i) ω))
      (gaussianReal 0 (quadAB a b t).toNNReal) P := by
  let XN : ℕ → Ω → ℝ := fun N ω => ∑ i : Fin k, (a i * AN B N (t i) ω + b i * B (t i) ω)
  have hG : ∀ N, HasGaussianLaw (XN N) P := hasGaussianLaw_AN_B_comb hB a b t
  have hmean : ∀ N, P[XN N] = 0 := fun N => by
    dsimp [XN]
    rw [integral_finsetSum]
    · refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_add ((memLp_two_AN hB N (t i)).integrable one_le_two |>.const_mul _)
        ((hB.integrable_eval (t i)).const_mul _),
        integral_const_mul, integral_const_mul, integral_AN hB, hB.integral_eval]
      ring
    · intro i _
      exact ((memLp_two_AN hB N (t i)).integrable one_le_two |>.const_mul _).add
        ((hB.integrable_eval (t i)).const_mul _)
  have hXm : AEMeasurable (fun ω => ∑ i : Fin k, (a i * A B (t i) ω + b i * B (t i) ω)) P := by
    refine Finset.aemeasurable_fun_sum _ fun i _ => ?_
    have hAi : Measurable (A B (t i)) := by
      have h1 : Measurable (W B (t i)) :=
        ((adapted_W B hBm) (t i)).mono ((Filtration.natural B hBm).le (t i)) le_rfl
      have heq : A B (t i) = fun ω => W B (t i) ω + B (t i) ω := by ext ω; simp [W]
      rw [heq]; exact h1.add (hBm (t i)).measurable
    exact (hAi.const_mul (a i)).aemeasurable.add ((hBm (t i)).measurable.const_mul (b i)).aemeasurable
  have htend : ∀ᵐ ω ∂P, Tendsto (fun N => XN N ω) atTop
      (nhds (∑ i : Fin k, (a i * A B (t i) ω + b i * B (t i) ω))) := by
    filter_upwards [hB.cont] with ω hcont
    refine tendsto_finsetSum _ fun i _ => ?_
    refine Tendsto.add (Tendsto.const_mul (a i) ?_) tendsto_const_nhds
    rw [A_eq_of_continuous B hcont (t i)]
    exact tendsto_AN_of_continuous B hcont (t i)
  have hvar : Tendsto (fun N => Var[XN N; P]) atTop (nhds (quadAB a b t)) := by
    have hvar_eq : ∀ N, Var[XN N; P] = ∑ i : Fin k, ∑ j : Fin k,
        (a i * a j * cov[AN B N (t i), AN B N (t j); P] +
          a i * b j * cov[AN B N (t i), B (t j); P] +
          b i * a j * cov[AN B N (t j), B (t i); P] +
          b i * b j * min (t i : ℝ) (t j : ℝ)) := fun N => by
      rw [← covariance_self (hG N).aemeasurable]
      have hterm : ∀ i : Fin k, MemLp (fun ω => a i * AN B N (t i) ω + b i * B (t i) ω) 2 P :=
        fun i => ((memLp_two_AN hB N (t i)).const_mul _).add
          ((hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two.const_mul _)
      dsimp [XN]
      rw [covariance_fun_sum_left hterm (memLp_finsetSum _ fun j _ => hterm j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [covariance_fun_sum_right hterm (hterm i)]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 := (memLp_two_AN hB N (t i)).const_mul (a i)
      have h2 := (hB.isGaussianProcess.hasGaussianLaw_eval (t i)).memLp_two.const_mul (b i)
      have h3 := (memLp_two_AN hB N (t j)).const_mul (a j)
      have h4 := (hB.isGaussianProcess.hasGaussianLaw_eval (t j)).memLp_two.const_mul (b j)
      change cov[(fun ω => a i * AN B N (t i) ω) + (fun ω => b i * B (t i) ω),
        (fun ω => a j * AN B N (t j) ω) + (fun ω => b j * B (t j) ω); P] = _
      rw [covariance_add_left h1 h2 (h3.add h4),
        covariance_add_right h1 h3 h4, covariance_add_right h2 h3 h4,
        covariance_const_mul_left, covariance_const_mul_right,
        covariance_const_mul_left, covariance_const_mul_right,
        covariance_const_mul_left, covariance_const_mul_right,
        covariance_const_mul_left, covariance_const_mul_right,
        covariance_comm (B (t i)) (AN B N (t j)), hB.covariance_eval]
      push_cast; ring
    simp_rw [hvar_eq]
    unfold quadAB
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact ((((tendsto_cov_AN_AN hB (t i) (t j)).const_mul _).add
      ((tendsto_cov_AN_B hB (t i) (t j)).const_mul _)).add
      ((tendsto_cov_AN_B hB (t j) (t i)).const_mul _)).add tendsto_const_nhds
  exact hasLaw_gaussianReal_of_tendsto_ae hG hmean hXm htend hvar

private lemma covW_eval (s t : ℝ≥0) :
    covAA s t - covAB s t - covAB t s + min (s : ℝ) (t : ℝ) = min (s : ℝ) (t : ℝ) := by
  wlog hst : s ≤ t generalizing s t
  · rw [min_comm (s : ℝ) (t : ℝ)]
    have hsym : covAA s t = covAA t s := by
      unfold covAA
      by_cases hs : s = 0
      · simp [hs]
      by_cases ht : t = 0
      · simp [ht]
      simp [hs, ht, hst, le_of_not_ge hst]
    rw [hsym]
    have := this t s (le_of_not_ge hst)
    linarith
  by_cases hs : s = 0
  · subst hs; simp [covAA, covAB]
  have ht : t ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hs) hst)
  have htpos : (t : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr ht
  simp only [covAA, covAB, hs, ht, or_self, hst, ↓reduceIte]
  split_ifs with hts
  · have : s = t := le_antisymm hst hts
    subst this; field_simp [htpos]; ring
  · field_simp [htpos]; ring

/-! ### Part 6: `W` is a Brownian motion, different from `B`, not an `ℱ^B`-martingale -/

private lemma isBrownianReal_W {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hBm : ∀ t, StronglyMeasurable (B t)) (hB : IsBrownianReal B P) :
    IsBrownianReal (W B) P := by
  have hW_comb : ∀ {k : ℕ} (c : Fin k → ℝ) (t : Fin k → ℝ≥0),
      HasLaw (fun ω => ∑ i : Fin k, c i * W B (t i) ω)
        (gaussianReal 0 (quadAB c (-c) t).toNNReal) P := fun c t => by
    have := hasLaw_comb_AB hBm hB c (-c) t
    convert this using 1
    ext ω; refine Finset.sum_congr rfl fun i _ => ?_; simp [W]; ring
  have hgp : IsGaussianProcess (W B) P := ⟨fun I => by
    have hmeas : Measurable (fun ω => I.restrict (W B · ω)) :=
      measurable_pi_lambda _ fun i =>
        ((adapted_W B hBm) i).mono ((Filtration.natural B hBm).le i) le_rfl
    have hG : IsGaussian (P.map (fun ω => I.restrict (W B · ω))) := by
      refine isGaussian_of_map_eq_gaussianReal fun L => ?_
      let e := Fintype.equivFin I
      let c : Fin (Fintype.card I) → ℝ := fun k => L (Pi.single (e.symm k) 1)
      let t : Fin (Fintype.card I) → ℝ≥0 := fun k => (e.symm k).1
      refine ⟨0, (quadAB c (-c) t).toNNReal, ?_⟩
      rw [Measure.map_map L.continuous.measurable hmeas]
      have hL : (L ∘ fun ω => I.restrict (W B · ω)) = fun ω => ∑ k, c k * W B (t k) ω := by
        ext ω
        simp only [Function.comp_apply]
        have hdecomp : I.restrict (W B · ω) = ∑ i : I, (W B i ω) • Pi.single i (1 : ℝ) := by
          ext j; simp [Pi.single_apply]
        conv_lhs => rw [hdecomp]
        rw [map_sum]
        simp_rw [map_smul, smul_eq_mul]
        rw [← e.symm.sum_comp]
        refine Finset.sum_congr rfl fun k _ => mul_comm _ _
      rw [hL]
      exact (hW_comb c t).map_eq
    exact ⟨hG⟩⟩
  have hmean : ∀ t, P[W B t] = 0 := fun t => by
    have h1 := hW_comb (k := 1) (fun _ => 1) (fun _ => t)
    simpa [integral_id_gaussianReal] using h1.integral_eq
  have hvarW : ∀ t, Var[W B t; P] = (t : ℝ) := fun t => by
    have h1 := hW_comb (k := 1) (fun _ => 1) (fun _ => t)
    have hq : quadAB (k := 1) (fun _ => 1) (-(fun _ => 1)) (fun _ => t) = (t : ℝ) := by
      have := covW_eval t t
      simp only [quadAB, Fin.sum_univ_one, Pi.neg_apply]
      linarith [min_self (t : ℝ)]
    have hv := h1.variance_eq
    simp only [Fin.sum_univ_one, one_mul, variance_id_gaussianReal] at hv
    rw [hq, Real.coe_toNNReal _ t.coe_nonneg] at hv
    exact hv
  have hcovW : ∀ s t, s ≤ t → cov[W B s, W B t; P] = (s : ℝ) := fun s t hst => by
    have h1 := hW_comb (k := 2) ![1, 1] ![s, t]
    have hq : quadAB ![1, 1] (-![1, 1]) ![s, t] = (s : ℝ) + (t : ℝ) + 2 * (s : ℝ) := by
      have hss := covW_eval s s
      have htt := covW_eval t t
      have hst' := covW_eval s t
      have hts' := covW_eval t s
      simp only [quadAB, Fin.sum_univ_two, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        min_self, min_eq_left (NNReal.coe_le_coe.mpr hst),
        min_eq_right (NNReal.coe_le_coe.mpr hst)] at hss htt hst' hts' ⊢
      linarith
    have hv := h1.variance_eq
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul,
      variance_id_gaussianReal] at hv
    rw [hq, Real.coe_toNNReal _ (by positivity)] at hv
    have hadd := variance_fun_add (hgp.hasGaussianLaw_eval s).memLp_two
      (hgp.hasGaussianLaw_eval t).memLp_two
    rw [hvarW s, hvarW t] at hadd
    linarith
  exact ⟨hgp.isPreBrownianReal_of_covariance hmean hcovW, by
    filter_upwards [hB.cont, hB.eval_zero_ae_eq_zero] with ω hc h0
    exact continuous_W_of_continuous B hc h0⟩

private lemma W_ne_ae_B {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hBm : ∀ t, StronglyMeasurable (B t)) (hB : IsBrownianReal B P) :
    ¬ (W B 1 =ᵐ[P] B 1) := by
  intro hae
  have hlaw := hasLaw_comb_AB hBm hB (k := 1) (fun _ => 1) (fun _ => -2) (fun _ => 1)
  have hq : quadAB (k := 1) (fun _ => 1) (fun _ => -2) (fun _ => 1) = 1 := by
    simp [quadAB, covAA, covAB]; norm_num
  have hv := hlaw.variance_eq
  rw [hq] at hv
  simp only [Fin.sum_univ_one, one_mul, variance_id_gaussianReal, Real.coe_toNNReal _ zero_le_one] at hv
  have hzero : (fun ω => A B 1 ω + -2 * B 1 ω) =ᵐ[P] (fun _ => (0 : ℝ)) := by
    filter_upwards [hae] with ω hω
    have : -B 1 ω + A B 1 ω = B 1 ω := hω
    linarith
  have hv0 : Var[fun _ : Ω => (0 : ℝ); P] = 0 := by
    rw [variance_eq_sub (memLp_const 0)]; simp
  rw [variance_congr hzero, hv0] at hv
  norm_num at hv

private lemma not_martingale_W {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hBm : ∀ t, StronglyMeasurable (B t)) (hB : IsBrownianReal B P)
    (hW : IsBrownianReal (W B) P) :
    ¬ Martingale (W B) (Filtration.natural B hBm) P := by
  intro hM
  let s : ℝ≥0 := ⟨1 / 2, by norm_num⟩
  have hs_pos : (0 : ℝ≥0) < s := NNReal.coe_pos.mp (by change (0 : ℝ) < 1 / 2; norm_num)
  have hle : s ≤ 1 := by change (1 / 2 : ℝ) ≤ 1; norm_num
  have hcond : P[W B 1 | Filtration.natural B hBm s] =ᵐ[P] W B s := hM.condExp_ae_eq hle
  have hBs_meas : StronglyMeasurable[Filtration.natural B hBm s] (B s) :=
    ((comap_measurable (B s)).mono
      (le_iSup₂ (f := fun j (_ : j ≤ s) => MeasurableSpace.comap (B j) inferInstance) s le_rfl) le_rfl).stronglyMeasurable
  have hW1_L2 := (hW.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two
  have hWs_L2 := (hW.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hBs_L2 := (hB.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hint_prod : Integrable (fun ω => W B 1 ω * B s ω) P := hW1_L2.integrable_mul hBs_L2
  have hint_eq : ∫ ω, W B 1 ω * B s ω ∂P = ∫ ω, W B s ω * B s ω ∂P := by
    have hpull := condExp_mul_of_stronglyMeasurable_right hBs_meas hint_prod (hW.integrable_eval 1)
    calc ∫ ω, W B 1 ω * B s ω ∂P
        = ∫ ω, P[fun ω => W B 1 ω * B s ω | Filtration.natural B hBm s] ω ∂P :=
          (integral_condExp ((Filtration.natural B hBm).le s)).symm
      _ = ∫ ω, P[W B 1 | Filtration.natural B hBm s] ω * B s ω ∂P := integral_congr_ae hpull
      _ = ∫ ω, W B s ω * B s ω ∂P := integral_congr_ae (hcond.mono fun ω hω => by simp [hω])
  have hcov_eq : cov[W B 1, B s; P] = cov[W B s, B s; P] := by
    rw [covariance_eq_sub hW1_L2 hBs_L2, covariance_eq_sub hWs_L2 hBs_L2,
      hW.integral_eval 1, hW.integral_eval s, hB.integral_eval s]
    simpa using hint_eq
  have hcov_val : ∀ t : ℝ≥0, s ≤ t → cov[W B t, B s; P] = covAB t s - (s : ℝ) := fun t hst => by
    have hlaw := hasLaw_comb_AB hBm hB (k := 2) ![1, 0] ![-1, 1] ![t, s]
    have hvar_add := variance_fun_add (hW.isGaussianProcess.hasGaussianLaw_eval t).memLp_two hBs_L2
    have hsum_eq : (fun ω => ∑ i : Fin 2, (![1, 0] i * A B (![t, s] i) ω + ![-1, 1] i * B (![t, s] i) ω)) =
        fun ω => W B t ω + B s ω := by
      ext ω; simp [Fin.sum_univ_two, W]; ring
    have hv := hlaw.variance_eq
    rw [hsum_eq, variance_id_gaussianReal] at hv
    have hq : quadAB ![1, 0] ![-1, 1] ![t, s] = (t : ℝ) + (s : ℝ) + 2 * (covAB t s - (s : ℝ)) := by
      have htt := covW_eval t t
      simp only [quadAB, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        min_self, min_eq_right (NNReal.coe_le_coe.mpr hst),
        min_eq_left (NNReal.coe_le_coe.mpr hst)] at htt ⊢
      linarith
    have hnn : 0 ≤ quadAB ![1, 0] ![-1, 1] ![t, s] := by
      have : 0 ≤ Var[fun ω => W B t ω + B s ω; P] := variance_nonneg _ _
      rw [hv] at this
      by_contra hlt
      push Not at hlt
      have : (quadAB ![1, 0] ![-1, 1] ![t, s]).toNNReal = 0 := Real.toNNReal_of_nonpos (le_of_lt hlt)
      -- Instead note `quadAB` is the limit of variances ≥ 0, or directly:
      have hst_ne : t ≠ 0 := ne_of_gt (lt_of_lt_of_le hs_pos hst)
      have h1 : (t : ℝ) + (s : ℝ) + 2 * (covAB t s - (s : ℝ)) ≥ 0 := by
        simp only [covAB, hst_ne, ↓reduceIte]
        split_ifs with hts
        · have : t = s := le_antisymm hts hst; subst this; linarith [s.coe_nonneg]
        · have htpos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hst_ne)
          have : (t : ℝ) - (s : ℝ) ≥ 0 := sub_nonneg.mpr hst
          have hsq : ((t : ℝ) - 3 * (s : ℝ)) ^ 2 ≥ 0 := sq_nonneg _
          have : (t : ℝ) * ((t : ℝ) + (s : ℝ) + 2 * (3 * (s : ℝ) - 3 / 2 * (s : ℝ) ^ 2 / (t : ℝ) - (s : ℝ))) =
              (t : ℝ) ^ 2 + 5 * (t : ℝ) * (s : ℝ) - 3 * (s : ℝ) ^ 2 := by
            field_simp [htpos.ne']; ring
          have hpos2 : 0 ≤ (t : ℝ) ^ 2 + 5 * (t : ℝ) * (s : ℝ) - 3 * (s : ℝ) ^ 2 := by nlinarith
          nlinarith
      linarith
    rw [Real.coe_toNNReal _ hnn, hq] at hv
    have hWt : Var[W B t; P] = (t : ℝ) := by
      rw [← covariance_self (hW.isGaussianProcess.hasGaussianLaw_eval t).aemeasurable,
        hW.covariance_eval]; simp
    have hBs : Var[B s; P] = (s : ℝ) := by
      rw [← covariance_self (hB.isGaussianProcess.hasGaussianLaw_eval s).aemeasurable,
        hB.covariance_eval]; simp
    rw [hWt, hBs] at hvar_add
    linarith
  rw [hcov_val 1 hle, hcov_val s le_rfl] at hcov_eq
  have h1 : covAB 1 s = 9 / 8 := by
    simp only [covAB, one_ne_zero, ↓reduceIte]
    have hnot : ¬ (1 : ℝ≥0) ≤ s := by change ¬ (1 : ℝ) ≤ 1 / 2; norm_num
    simp only [hnot, ↓reduceIte]
    change 3 * (1 / 2 : ℝ) - 3 / 2 * (1 / 2 : ℝ) ^ 2 / 1 = 9 / 8
    norm_num
  have h2 : covAB s s = 3 / 4 := by
    have hsne : s ≠ 0 := ne_of_gt hs_pos
    simp only [covAB, hsne, le_rfl, ↓reduceIte]
    change 3 / 2 * (1 / 2 : ℝ) = 3 / 4
    norm_num
  linarith

/-! ### Part 7: Joint quadratic covariation `[W, B]_1 = -1` -/

private lemma integrable_pow_four_of_memLp_four {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} {Z : Ω → ℝ} (hZ : MemLp Z 4 P) :
    Integrable (fun ω => (Z ω) ^ 4) P := by
  have h1 := hZ.integrable_norm_rpow (by norm_num) (by simp)
  have htoReal : (4 : ℝ≥0∞).toReal = ((4 : ℕ) : ℝ) := by simp
  have heq : (fun ω => ‖Z ω‖ ^ (4 : ℝ≥0∞).toReal) = fun ω => (Z ω) ^ 4 := by
    ext ω
    rw [htoReal, Real.rpow_natCast, Real.norm_eq_abs]
    have : |Z ω| ^ 4 = (|Z ω| ^ 2) ^ 2 := by ring
    rw [this, sq_abs]; ring
  rwa [heq] at h1

private lemma integral_sq_sub_sq_gaussianReal {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {v : ℝ≥0}
    (hZ : HasLaw Z (gaussianReal 0 v) P) :
    ∫ ω, ((Z ω) ^ 2 - (v : ℝ)) ^ 2 ∂P ≤
      (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1) * (v : ℝ) ^ 2 := by
  have hmap : gaussianReal 0 v = (gaussianReal 0 1).map (fun x : ℝ => Real.sqrt v * x) := by
    rw [gaussianReal_map_const_mul]
    simp [mul_zero, Real.sq_sqrt v.coe_nonneg]
  have h4 : ∫ ω, (Z ω) ^ 4 ∂P = (v : ℝ) ^ 2 * ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 := by
    change ∫ ω, ((fun x : ℝ => x ^ 4) ∘ Z) ω ∂P = _
    rw [hZ.integral_comp (by fun_prop : Measurable (fun x : ℝ => x ^ 4)).aestronglyMeasurable, hmap,
      integral_map (by fun_prop) (by fun_prop)]
    have hpow : ∀ x : ℝ, (Real.sqrt v * x) ^ 4 = (v : ℝ) ^ 2 * x ^ 4 := fun x => by
      have : (Real.sqrt v) ^ 4 = ((Real.sqrt v) ^ 2) ^ 2 := by ring
      rw [mul_pow, this, Real.sq_sqrt v.coe_nonneg]
    simp_rw [hpow]
    rw [integral_const_mul]
  have h2 : ∫ ω, (Z ω) ^ 2 ∂P = (v : ℝ) := by
    have hv := hZ.variance_eq
    have hm := hZ.integral_eq
    rw [variance_id_gaussianReal] at hv
    rw [integral_id_gaussianReal] at hm
    rw [variance_eq_sub hZ.hasGaussianLaw.memLp_two, hm] at hv
    simpa using hv
  have hZ4 : Integrable (fun ω => (Z ω) ^ 4) P :=
    integrable_pow_four_of_memLp_four (hZ.hasGaussianLaw.memLp (p := 4) (by simp))
  have hZ2 : Integrable (fun ω => (Z ω) ^ 2) P := hZ.hasGaussianLaw.memLp_two.integrable_sq
  have hexp : ∫ ω, ((Z ω) ^ 2 - (v : ℝ)) ^ 2 ∂P =
      (∫ ω, (Z ω) ^ 4 ∂P) - 2 * (v : ℝ) * (∫ ω, (Z ω) ^ 2 ∂P) + (v : ℝ) ^ 2 := by
    have h1 : (fun ω => ((Z ω) ^ 2 - (v : ℝ)) ^ 2) =
        fun ω => ((Z ω) ^ 4 - 2 * (v : ℝ) * (Z ω) ^ 2) + (v : ℝ) ^ 2 := by ext ω; ring
    have hsub_int : Integrable (fun ω => (Z ω) ^ 4 - 2 * (v : ℝ) * (Z ω) ^ 2) P :=
      hZ4.sub (hZ2.const_mul _)
    rw [h1, integral_add hsub_int (integrable_const _),
      integral_sub hZ4 (hZ2.const_mul _), integral_const_mul, integral_const, probReal_univ,
      one_smul]
  rw [hexp, h4, h2]
  nlinarith

private lemma fin_sum_sub_prefix {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∀ m (hm : m ≤ n),
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < m), (f k.succ - f k.castSucc) =
        f ⟨m, Nat.lt_succ_of_le hm⟩ - f 0 := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hset : Finset.univ.filter (fun k : Fin n => k.1 < m + 1) =
        insert ⟨m, hm⟩ (Finset.univ.filter (fun k : Fin n => k.1 < m)) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨m, hm⟩ : Fin n) ∉ Finset.univ.filter (fun k : Fin n => k.1 < m) := by simp
    rw [hset, Finset.sum_insert hnot, ih (Nat.le_of_succ_le hm)]
    change (f ⟨m + 1, Nat.lt_succ_of_le hm⟩ - f ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩) +
      (f ⟨m, Nat.lt_succ_of_le (Nat.le_of_succ_le hm)⟩ - f 0) = _
    ring

private lemma quad_covar_W_B {Ω : Type*} {m : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}
    (hBm : ∀ t, StronglyMeasurable (B t)) (hB : IsBrownianReal B P)
    (hW : IsBrownianReal (W B) P) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (t : Fin (n + 1) → ℝ≥0),
        t 0 = 0 → t (Fin.last n) = 1 → Monotone t →
        (∀ k : Fin n, (t k.succ : ℝ) - (t k.castSucc : ℝ) ≤ δ) →
        ∫ ω, |∑ k : Fin n,
          (W B (t k.succ) ω - W B (t k.castSucc) ω) *
          (B (t k.succ) ω - B (t k.castSucc) ω) - (-1)| ∂P ≤ ε := by
  let C : ℝ := max 1 (∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  intro ε hε
  let δ : ℝ := min (ε ^ 2 / (4 * C)) (ε ^ 4 / 576)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ, fun n t ht0 ht1 hmono hmesh => ?_⟩
  let dB : Fin n → Ω → ℝ := fun k ω => B (t k.succ) ω - B (t k.castSucc) ω
  let dA : Fin n → Ω → ℝ := fun k ω => A B (t k.succ) ω - A B (t k.castSucc) ω
  let dt : Fin n → ℝ≥0 := fun k => t k.succ - t k.castSucc
  have hdt_coe : ∀ k : Fin n, (dt k : ℝ) = (t k.succ : ℝ) - (t k.castSucc : ℝ) := fun k =>
    NNReal.coe_sub (hmono k.castSucc_le_succ)
  have hsum_dt : ∑ k : Fin n, (dt k : ℝ) = 1 := by
    simp_rw [hdt_coe]
    have hfilt : Finset.univ.filter (fun k : Fin n => k.1 < n) = Finset.univ := by
      ext k; simp [k.2]
    have htel := fin_sum_sub_prefix (fun i : Fin (n + 1) => (t i : ℝ)) n le_rfl
    rw [hfilt] at htel
    have hlast : (⟨n, Nat.lt_succ_of_le le_rfl⟩ : Fin (n + 1)) = Fin.last n := rfl
    rw [htel, hlast, ht0, ht1]
    norm_num
  have hsplit_sum : ∀ ω,
      ∑ k : Fin n, (W B (t k.succ) ω - W B (t k.castSucc) ω) * dB k ω - (-1) =
        (1 - ∑ k : Fin n, (dB k ω) ^ 2) + ∑ k : Fin n, dA k ω * dB k ω := fun ω => by
    have : ∀ k : Fin n, (W B (t k.succ) ω - W B (t k.castSucc) ω) * dB k ω =
        -(dB k ω) ^ 2 + dA k ω * dB k ω := fun k => by
      simp only [W, dA, dB]; ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  have hdB_law : ∀ k : Fin n, HasLaw (dB k) (gaussianReal 0 (dt k)) P := fun k => by
    have hG := hB.isGaussianProcess.hasGaussianLaw_fun_sub (s := t k.succ) (t := t k.castSucc)
    have hm : P[dB k] = 0 := by
      dsimp [dB]
      rw [integral_sub (hB.integrable_eval _) (hB.integrable_eval _),
        hB.integral_eval, hB.integral_eval, sub_self]
    have hv : Var[dB k; P] = (dt k : ℝ) := by
      dsimp [dB]
      rw [variance_fun_sub (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two
        (hB.isGaussianProcess.hasGaussianLaw_eval _).memLp_two,
        ← covariance_self (hB.isGaussianProcess.hasGaussianLaw_eval _).aemeasurable,
        ← covariance_self (hB.isGaussianProcess.hasGaussianLaw_eval _).aemeasurable,
        hB.covariance_eval, hB.covariance_eval, hB.covariance_eval, min_self, min_self,
        min_eq_right (hmono k.castSucc_le_succ), hdt_coe]
      ring
    refine ⟨hG.aemeasurable, ?_⟩
    change Measure.map (fun ω => B (t k.succ) ω - B (t k.castSucc) ω) P = gaussianReal 0 (dt k)
    rw [hG.map_eq_gaussianReal, hm, hv, Real.toNNReal_coe]
  have hdA_L2 : ∀ k : Fin n, MemLp (dA k) 2 P ∧ ∫ ω, (dA k ω) ^ 2 ∂P =
      if t k.succ = 0 then 0 else 3 * ((dt k : ℝ) ^ 2 / (t k.succ : ℝ)) := fun k => by
    have hlaw := hasLaw_comb_AB hBm hB (k := 2) ![1, -1] ![0, 0] ![t k.succ, t k.castSucc]
    have heq : (fun ω => ∑ i : Fin 2, (![1, -1] i * A B (![t k.succ, t k.castSucc] i) ω +
        ![0, 0] i * B (![t k.succ, t k.castSucc] i) ω)) = dA k := by
      ext ω; simp [dA, Fin.sum_univ_two]; ring
    rw [heq] at hlaw
    have hq : quadAB ![1, -1] ![0, 0] ![t k.succ, t k.castSucc] =
        if t k.succ = 0 then 0 else 3 * ((dt k : ℝ) ^ 2 / (t k.succ : ℝ)) := by
      have hle := hmono k.castSucc_le_succ
      simp only [quadAB, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, zero_mul, add_zero]
      by_cases h1 : t k.succ = 0
      · have h0 : t k.castSucc = 0 := le_antisymm (h1 ▸ hle) bot_le
        simp [h1, h0, covAA]
      · simp only [h1, ↓reduceIte]
        have h1pos : (t k.succ : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr h1
        by_cases h0 : t k.castSucc = 0
        · simp only [covAA, h1, h0, true_or, or_true, or_self, le_rfl, ↓reduceIte, hdt_coe,
            NNReal.coe_zero, sub_zero]
          field_simp [h1pos]; ring
        · simp only [covAA, h1, h0, or_self, le_rfl, hle, ↓reduceIte, hdt_coe]
          split_ifs with hrev
          · have : t k.succ = t k.castSucc := le_antisymm hrev hle
            rw [this]; field_simp [h1pos]; ring
          · field_simp [h1pos]; ring
    have hq_nn : 0 ≤ quadAB ![1, -1] ![0, 0] ![t k.succ, t k.castSucc] := by
      rw [hq]; split_ifs <;> positivity
    refine ⟨hlaw.hasGaussianLaw.memLp_two, ?_⟩
    have hv := hlaw.variance_eq
    have hm := hlaw.integral_eq
    rw [variance_id_gaussianReal, Real.coe_toNNReal _ hq_nn, hq] at hv
    rw [integral_id_gaussianReal] at hm
    rw [variance_eq_sub hlaw.hasGaussianLaw.memLp_two, hm] at hv
    simpa using hv
  have hdB_L2 : ∀ k : Fin n, MemLp (dB k) 2 P := fun k => (hdB_law k).hasGaussianLaw.memLp_two
  -- Bound 1: `∫ |1 - ∑ (dB k)^2| ≤ ε / 2`
  have hB_bound : ∫ ω, |1 - ∑ k : Fin n, (dB k ω) ^ 2| ∂P ≤ ε / 2 := by
    let Y : Fin n → Ω → ℝ := fun k ω => (dB k ω) ^ 2 - (dt k : ℝ)
    have hY_L2 : ∀ k : Fin n, MemLp (Y k) 2 P := fun k => by
      have h4 := integrable_pow_four_of_memLp_four ((hdB_law k).hasGaussianLaw.memLp (p := 4) (by simp))
      have hsq : MemLp (fun ω => (dB k ω) ^ 2) 2 P := by
        change MemLp (dB k ^ 2) 2 P
        rw [memLp_two_iff_integrable_sq ((hdB_L2 k).aestronglyMeasurable.pow 2)]
        have hpow : (fun ω => ((dB k ^ 2) ω) ^ 2) = fun ω => (dB k ω) ^ 4 := by ext ω; simp; ring
        rwa [hpow]
      exact hsq.sub (memLp_const _)
    have hY_mean : ∀ k : Fin n, P[Y k] = 0 := fun k => by
      dsimp [Y]
      rw [integral_sub (hdB_L2 k).integrable_sq (integrable_const _), integral_const,
        probReal_univ, one_smul]
      have hv := (hdB_law k).variance_eq
      have hm := (hdB_law k).integral_eq
      rw [variance_id_gaussianReal] at hv
      rw [integral_id_gaussianReal] at hm
      rw [variance_eq_sub (hdB_L2 k), hm] at hv
      simp only [Pi.pow_apply] at hv
      linarith
    have hind : iIndepFun Y P :=
      (hB.hasIndepIncrements n t hmono).comp (fun k x => x ^ 2 - (dt k : ℝ)) (fun _ => by fun_prop)
    have hL2_sum : ∫ ω, (∑ k : Fin n, Y k ω) ^ 2 ∂P = ∑ k : Fin n, ∫ ω, (Y k ω) ^ 2 ∂P := by
      have hvar_sum : Var[fun ω => ∑ k : Fin n, Y k ω; P] = ∑ k : Fin n, Var[Y k; P] := by
        have hsum_eq : (fun ω => ∑ k : Fin n, Y k ω) = ∑ k : Fin n, Y k := by ext ω; simp
        rw [hsum_eq, IndepFun.variance_sum (s := Finset.univ)
          (fun k _ => hY_L2 k)
          (fun i _ j _ hij => hind.indepFun hij)]
      have hmean_sum : P[fun ω => ∑ k : Fin n, Y k ω] = 0 := by
        rw [integral_finsetSum _ fun k _ => (hY_L2 k).integrable one_le_two]
        simp [hY_mean]
      rw [variance_eq_sub (memLp_finsetSum _ fun k _ => hY_L2 k), hmean_sum] at hvar_sum
      simp_rw [variance_eq_sub (hY_L2 _), hY_mean] at hvar_sum
      simpa using hvar_sum
    have hL2_le : ∫ ω, (∑ k : Fin n, Y k ω) ^ 2 ∂P ≤ C * δ := by
      rw [hL2_sum]
      calc ∑ k : Fin n, ∫ ω, (Y k ω) ^ 2 ∂P
          ≤ ∑ k : Fin n, (C * (dt k : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            exact le_trans (integral_sq_sub_sq_gaussianReal (hdB_law k))
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
        _ ≤ ∑ k : Fin n, (C * δ * (dt k : ℝ)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hk : (dt k : ℝ) ≤ δ := by rw [hdt_coe]; exact hmesh k
            have h0 : 0 ≤ (dt k : ℝ) := (dt k).coe_nonneg
            have h1 : (dt k : ℝ) ^ 2 ≤ δ * (dt k : ℝ) := by nlinarith
            have h2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hCpos)
            linarith
        _ = C * δ := by rw [← Finset.mul_sum, hsum_dt, mul_one]
    have hS_eq : (fun ω => |1 - ∑ k : Fin n, (dB k ω) ^ 2|) =
        fun ω => |∑ k : Fin n, Y k ω| := by
      ext ω; rw [← hsum_dt]; simp only [Y, Finset.sum_sub_distrib]; rw [abs_sub_comm]
    rw [hS_eq]
    have hmem_abs : MemLp (fun ω => |∑ k : Fin n, Y k ω|) (ENNReal.ofReal 2) P := by
      rw [ENNReal.ofReal_ofNat]
      exact (memLp_finsetSum (Finset.univ : Finset (Fin n)) fun k _ => hY_L2 k).abs
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) (Real.HolderConjugate.two_two)
      (Eventually.of_forall fun ω => abs_nonneg (∑ k : Fin n, Y k ω))
      (Eventually.of_forall fun _ => zero_le_one)
      hmem_abs (memLp_const (1 : ℝ))
    simp only [mul_one, Real.rpow_two, sq_abs, one_pow, integral_const, probReal_univ, one_smul] at hcs
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_one, mul_one] at hcs
    calc ∫ ω, |∑ k : Fin n, Y k ω| ∂P
        ≤ Real.sqrt (∫ ω, (∑ k : Fin n, Y k ω) ^ 2 ∂P) := hcs
      _ ≤ Real.sqrt (C * δ) := Real.sqrt_le_sqrt hL2_le
      _ ≤ ε / 2 := by
          rw [Real.sqrt_le_left (by positivity)]
          have hδ1 : δ ≤ ε ^ 2 / (4 * C) := min_le_left _ _
          have : C * δ ≤ C * (ε ^ 2 / (4 * C)) := mul_le_mul_of_nonneg_left hδ1 (le_of_lt hCpos)
          have h4C : C * (ε ^ 2 / (4 * C)) = (ε / 2) ^ 2 := by field_simp [hCpos.ne']; ring
          linarith
  -- Bound 2: `∫ |∑ dA k * dB k| ≤ ε / 2`
  have hA_bound : ∫ ω, |∑ k : Fin n, dA k ω * dB k ω| ∂P ≤ ε / 2 := by
    have hsum_dA : ∑ k : Fin n, ∫ ω, (dA k ω) ^ 2 ∂P ≤ 6 * Real.sqrt δ := by
      let η : ℝ := Real.sqrt δ
      have hη : 0 < η := Real.sqrt_pos.mpr hδ
      have hle_sum : ∑ k : Fin n, ∫ ω, (dA k ω) ^ 2 ∂P ≤
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => (t k.succ : ℝ) ≤ η), 3 * (dt k : ℝ) +
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => η < (t k.succ : ℝ)),
            (3 * δ / η) * (dt k : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => (t k.succ : ℝ) ≤ η)]
        simp only [not_le]
        refine add_le_add (Finset.sum_le_sum fun k hk => ?_) (Finset.sum_le_sum fun k hk => ?_)
        · rw [(hdA_L2 k).2]
          split_ifs with h0
          · positivity
          · have htpos : 0 < (t k.succ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr h0)
            have hdt_le : (dt k : ℝ) ≤ (t k.succ : ℝ) := by
              rw [hdt_coe]; linarith [(t k.castSucc).coe_nonneg]
            have : (dt k : ℝ) ^ 2 / (t k.succ : ℝ) ≤ (dt k : ℝ) := by
              rw [div_le_iff₀ htpos]; nlinarith [(dt k).coe_nonneg]
            linarith
        · rw [(hdA_L2 k).2]
          have hgt : η < (t k.succ : ℝ) := (Finset.mem_filter.mp hk).2
          have h0 : t k.succ ≠ 0 := NNReal.coe_ne_zero.mp (ne_of_gt (lt_trans hη hgt))
          simp only [h0, ↓reduceIte]
          have hdt_le : (dt k : ℝ) ≤ δ := by rw [hdt_coe]; exact hmesh k
          have htpos : 0 < (t k.succ : ℝ) := lt_trans hη hgt
          have hdiv : (dt k : ℝ) ^ 2 / (t k.succ : ℝ) ≤ (δ / η) * (dt k : ℝ) := by
            rw [div_le_iff₀ htpos]
            have h1 : (dt k : ℝ) * η ≤ δ * (t k.succ : ℝ) := by nlinarith [(dt k).coe_nonneg]
            have h2 : (δ / η) * (dt k : ℝ) * (t k.succ : ℝ) = (δ * (t k.succ : ℝ) / η) * (dt k : ℝ) := by ring
            rw [h2, ← mul_div_right_comm, le_div_iff₀ hη]
            nlinarith [(dt k).coe_nonneg]
          have h3 := mul_le_mul_of_nonneg_left hdiv (by norm_num : (0 : ℝ) ≤ 3)
          have h3eq : 3 * ((δ / η) * (dt k : ℝ)) = 3 * δ / η * (dt k : ℝ) := by ring
          linarith
      have hpart1 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => (t k.succ : ℝ) ≤ η),
          (dt k : ℝ) ≤ η := by
        by_cases hne : (Finset.univ.filter (fun k : Fin n => (t k.succ : ℝ) ≤ η)).Nonempty
        · let kmax := (Finset.univ.filter (fun k : Fin n => (t k.succ : ℝ) ≤ η)).max' hne
          have hkmax_mem : kmax ∈ Finset.univ.filter (fun k : Fin n => (t k.succ : ℝ) ≤ η) :=
            Finset.max'_mem _ hne
          have hsub : Finset.univ.filter (fun k : Fin n => (t k.succ : ℝ) ≤ η) ⊆
              Finset.univ.filter (fun k : Fin n => k.1 < kmax.1 + 1) := fun k hk =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_of_le (Finset.le_max' _ k hk)⟩
          calc _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.1 < kmax.1 + 1), (dt k : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => (dt k).coe_nonneg)
            _ = (t kmax.succ : ℝ) := by
                simp_rw [hdt_coe]
                rw [fin_sum_sub_prefix (fun i : Fin (n + 1) => (t i : ℝ)) (kmax.1 + 1) kmax.2,
                  ht0, NNReal.coe_zero, sub_zero]
                rfl
            _ ≤ η := (Finset.mem_filter.mp hkmax_mem).2
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
          exact le_of_lt hη
      have hpart2 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => η < (t k.succ : ℝ)),
          (dt k : ℝ) ≤ 1 := by
        rw [← hsum_dt]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun k _ _ => (dt k).coe_nonneg)
      calc ∑ k : Fin n, ∫ ω, (dA k ω) ^ 2 ∂P
          ≤ 3 * ∑ k ∈ Finset.univ.filter (fun k : Fin n => (t k.succ : ℝ) ≤ η), (dt k : ℝ) +
            (3 * δ / η) * ∑ k ∈ Finset.univ.filter (fun k : Fin n => η < (t k.succ : ℝ)), (dt k : ℝ) := by
              rw [Finset.mul_sum, Finset.mul_sum]; exact hle_sum
        _ ≤ 3 * η + (3 * δ / η) * 1 := by gcongr
        _ = 6 * Real.sqrt δ := by
            have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt (le_of_lt hδ)
            dsimp [η]; field_simp [hη.ne']; linarith
    have hint_k : ∀ k : Fin n, Integrable (fun ω => |dA k ω * dB k ω|) P := fun k =>
      ((hdA_L2 k).1.integrable_mul (hdB_L2 k)).abs
    have htri : ∫ ω, |∑ k : Fin n, dA k ω * dB k ω| ∂P ≤
        ∑ k : Fin n, ∫ ω, |dA k ω * dB k ω| ∂P := by
      rw [← integral_finsetSum _ fun k _ => hint_k k]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        (integrable_finsetSum _ fun k _ => hint_k k)
        (Eventually.of_forall fun ω => Finset.abs_sum_le_sum_abs _ _)
    have hcs_k : ∀ k : Fin n, ∫ ω, |dA k ω * dB k ω| ∂P ≤
        Real.sqrt (∫ ω, (dA k ω) ^ 2 ∂P) * Real.sqrt (dt k : ℝ) := fun k => by
      have hAabs : MemLp (fun ω => |dA k ω|) (ENNReal.ofReal 2) P := by
        rw [ENNReal.ofReal_ofNat]; exact (hdA_L2 k).1.abs
      have hBabs : MemLp (fun ω => |dB k ω|) (ENNReal.ofReal 2) P := by
        rw [ENNReal.ofReal_ofNat]; exact (hdB_L2 k).abs
      have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) Real.HolderConjugate.two_two
        (Eventually.of_forall fun ω => abs_nonneg (dA k ω))
        (Eventually.of_forall fun ω => abs_nonneg (dB k ω))
        hAabs hBabs
      simp only [← abs_mul, Real.rpow_two, sq_abs] at hcs
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hcs
      have hB2 : ∫ ω, (dB k ω) ^ 2 ∂P = (dt k : ℝ) := by
        have hv := (hdB_law k).variance_eq
        have hm := (hdB_law k).integral_eq
        rw [variance_id_gaussianReal] at hv
        rw [integral_id_gaussianReal] at hm
        rw [variance_eq_sub (hdB_L2 k), hm] at hv
        simpa using hv
      rwa [hB2] at hcs
    have hcs_sum : (∑ k : Fin n, Real.sqrt (∫ ω, (dA k ω) ^ 2 ∂P) * Real.sqrt (dt k : ℝ)) ^ 2 ≤
        (∑ k : Fin n, ∫ ω, (dA k ω) ^ 2 ∂P) * ∑ k : Fin n, (dt k : ℝ) := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k : Fin n => Real.sqrt (∫ ω, (dA k ω) ^ 2 ∂P))
        (fun k : Fin n => Real.sqrt (dt k : ℝ))
      have hsq1 : ∀ k : Fin n, (Real.sqrt (∫ ω, (dA k ω) ^ 2 ∂P)) ^ 2 = ∫ ω, (dA k ω) ^ 2 ∂P :=
        fun k => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
      have hsq2 : ∀ k : Fin n, (Real.sqrt (dt k : ℝ)) ^ 2 = (dt k : ℝ) :=
        fun k => Real.sq_sqrt (dt k).coe_nonneg
      simp_rw [hsq1, hsq2] at h1
      exact h1
    rw [hsum_dt, mul_one] at hcs_sum
    calc ∫ ω, |∑ k : Fin n, dA k ω * dB k ω| ∂P
        ≤ ∑ k : Fin n, Real.sqrt (∫ ω, (dA k ω) ^ 2 ∂P) * Real.sqrt (dt k : ℝ) :=
          le_trans htri (Finset.sum_le_sum fun k _ => hcs_k k)
      _ ≤ Real.sqrt (6 * Real.sqrt δ) := by
          rw [← Real.sqrt_sq (Finset.sum_nonneg fun k _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
          exact Real.sqrt_le_sqrt (le_trans hcs_sum hsum_dA)
      _ ≤ ε / 2 := by
          rw [Real.sqrt_le_left (by positivity)]
          have hδ2 : δ ≤ ε ^ 4 / 576 := min_le_right _ _
          have hsqrt : Real.sqrt δ ≤ ε ^ 2 / 24 := by
            rw [Real.sqrt_le_left (by positivity)]
            linarith [show (ε ^ 2 / 24) ^ 2 = ε ^ 4 / 576 by ring]
          nlinarith
  have hint_B : Integrable (fun ω => |1 - ∑ k : Fin n, (dB k ω) ^ 2|) P :=
    ((integrable_const 1).sub (integrable_finsetSum _ fun k _ => (hdB_L2 k).integrable_sq)).abs
  have hint_A : Integrable (fun ω => |∑ k : Fin n, dA k ω * dB k ω|) P :=
    (integrable_finsetSum _ fun k _ => (hdA_L2 k).1.integrable_mul (hdB_L2 k)).abs
  calc ∫ ω, |∑ k : Fin n, (W B (t k.succ) ω - W B (t k.castSucc) ω) *
          (B (t k.succ) ω - B (t k.castSucc) ω) - (-1)| ∂P
      ≤ ∫ ω, (|1 - ∑ k : Fin n, (dB k ω) ^ 2| + |∑ k : Fin n, dA k ω * dB k ω|) ∂P := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
          (hint_B.add hint_A) (Eventually.of_forall fun ω => ?_)
        dsimp only
        rw [hsplit_sum ω]; exact abs_add_le _ _
    _ = (∫ ω, |1 - ∑ k : Fin n, (dB k ω) ^ 2| ∂P) +
        ∫ ω, |∑ k : Fin n, dA k ω * dB k ω| ∂P := integral_add hint_B hint_A
    _ ≤ ε / 2 + ε / 2 := add_le_add hB_bound hA_bound
    _ = ε := add_halves ε

end OMA.P_mo_266961

theorem OMA.solution : type_of% @OMA.S_mo_266961.main := by
  intro Ω m P _ B hBm hB
  have hW := OMA.P_mo_266961.isBrownianReal_W hBm hB
  refine ⟨OMA.P_mo_266961.W B, hW, ⟨1, OMA.P_mo_266961.W_ne_ae_B hBm hB⟩,
    OMA.P_mo_266961.adapted_W B hBm, OMA.P_mo_266961.not_martingale_W hBm hB hW,
    -1, by norm_num, OMA.P_mo_266961.quad_covar_W_B hBm hB hW⟩
