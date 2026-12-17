import OMAStatements.S_mo_206067

/-!
# Almost-everywhere initial convergence of heat kernels

Source: https://mathoverflow.net/questions/206067

On a bounded open set `Ω ⊆ Point d`, `μ = volume.restrict Ω` is finite, so any
`f ∈ L²(μ)` is integrable on `Ω` and its zero extension `Ω.indicator f` is integrable
with respect to `volume`. By Besicovitch's Lebesgue differentiation theorem, almost
every `x ∈ Ω` is a Lebesgue point of `f` where `∫ y, K t x y ∂μ → 1` as `t → 0⁺`.
At any such `x`, splitting the domain into dyadic shells `2^j √t` inside a small
ball `closedBall x δ ⊆ Ω` and the outer region `Ω \ closedBall x δ` yields
`∫ y, K t x y * f y ∂μ → f x`.
-/

namespace OMA.P_mo_206067

open Filter MeasureTheory Metric
open scoped Topology

abbrev Point (d : ℕ) := OMA.S_mo_206067.Point d

private lemma isFiniteMeasure_restrict_of_isBounded {d : ℕ} (Ω : Set (Point d))
    (hbd : Bornology.IsBounded Ω) :
    IsFiniteMeasure (volume.restrict Ω) := by
  rcases hbd.subset_closedBall (0 : Point d) with ⟨R, hR⟩
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact lt_of_le_of_lt (measure_mono hR) measure_closedBall_lt_top

private lemma unitBall_vol_pos (d : ℕ) :
    0 < (volume : Measure (Point d)).real (Metric.ball 0 1) := by
  have hpos : 0 < (volume : Measure (Point d)) (Metric.ball (0 : Point d) 1) :=
    Metric.isOpen_ball.measure_pos volume ⟨(0 : Point d), Metric.mem_ball_self zero_lt_one⟩
  have hlt : (volume : Measure (Point d)) (Metric.ball (0 : Point d) 1) < ⊤ :=
    measure_ball_lt_top
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

private lemma closedBall_vol_real {d : ℕ} (x : Point d) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (Point d)).real (Metric.closedBall x r) =
      (volume : Measure (Point d)).real (Metric.ball 0 1) * r ^ d := by
  have hhaar := MeasureTheory.Measure.addHaar_closedBall (volume : Measure (Point d)) x hr.le
  have hfin : Module.finrank ℝ (Point d) = d := finrank_euclideanSpace_fin
  rw [hfin] at hhaar
  simp only [Measure.real_def, hhaar, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr.le d)]
  ring

private lemma gaussian_shell_summable (d : ℕ) (c : ℝ) (hc : 0 < c) :
    Summable fun k : ℕ => ((2 : ℝ) ^ d) ^ k * Real.exp (-((4 : ℝ) ^ k / c)) := by
  have hpow : ∃ K₀ : ℕ, 2 * (2 : ℝ) ^ d ≤ (2 : ℝ) ^ K₀ / c := by
    have htend : Tendsto (fun k : ℕ => (2 : ℝ) ^ k) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    have htend' : Tendsto (fun k : ℕ => (2 : ℝ) ^ k / c) atTop atTop :=
      htend.atTop_div_const hc
    rcases (Filter.eventually_atTop.mp (htend'.eventually_ge_atTop (2 * (2 : ℝ) ^ d))) with
      ⟨K₀, hK₀⟩
    exact ⟨K₀, hK₀ K₀ le_rfl⟩
  rcases hpow with ⟨K₀, hK₀⟩
  have hmaj : ∀ k : ℕ, K₀ ≤ k →
      ((2 : ℝ) ^ d) ^ k * Real.exp (-((4 : ℝ) ^ k / c)) ≤ ((1 / 2 : ℝ)) ^ k := by
    intro k hk
    have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have h2k : (2 : ℝ) ^ K₀ ≤ (2 : ℝ) ^ k := by
      gcongr
      norm_num
    have h4k : (k : ℝ) * (2 * (2 : ℝ) ^ d) ≤ (4 : ℝ) ^ k / c := by
      have hdiv : 2 * (2 : ℝ) ^ d ≤ (2 : ℝ) ^ k / c := hK₀.trans (div_le_div_of_nonneg_right h2k hc.le)
      calc (k : ℝ) * (2 * (2 : ℝ) ^ d)
          ≤ (k : ℝ) * ((2 : ℝ) ^ k / c) := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg k)
        _ ≤ (2 : ℝ) ^ k * ((2 : ℝ) ^ k / c) := by gcongr
        _ = (4 : ℝ) ^ k / c := by
            have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
              rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
            rw [h4, mul_div_assoc]
    have hexp_ge : (2 * (2 : ℝ) ^ d) ^ k ≤ Real.exp ((4 : ℝ) ^ k / c) := by
      have h1 : 2 * (2 : ℝ) ^ d ≤ Real.exp (2 * (2 : ℝ) ^ d) := by
        linarith [Real.add_one_le_exp (2 * (2 : ℝ) ^ d)]
      calc (2 * (2 : ℝ) ^ d) ^ k
          ≤ (Real.exp (2 * (2 : ℝ) ^ d)) ^ k :=
            pow_le_pow_left₀ (by positivity) h1 k
        _ = Real.exp ((k : ℝ) * (2 * (2 : ℝ) ^ d)) := (Real.exp_nat_mul _ k).symm
        _ ≤ Real.exp ((4 : ℝ) ^ k / c) := Real.exp_le_exp.mpr h4k
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc ((2 : ℝ) ^ d) ^ k
        = (1 / 2 : ℝ) ^ k * (2 * (2 : ℝ) ^ d) ^ k := by
            rw [← mul_pow]
            congr 1
            ring
      _ ≤ (1 / 2 : ℝ) ^ k * Real.exp ((4 : ℝ) ^ k / c) :=
            mul_le_mul_of_nonneg_left hexp_ge (by positivity)
  have hsum_half : Summable fun k : ℕ => ((1 / 2 : ℝ)) ^ k :=
    summable_geometric_two
  rw [← summable_nat_add_iff K₀]
  exact Summable.of_nonneg_of_le
    (g := fun k : ℕ => ((2 : ℝ) ^ d) ^ (k + K₀) * Real.exp (-((4 : ℝ) ^ (k + K₀) / c)))
    (f := fun k : ℕ => ((1 / 2 : ℝ)) ^ (k + K₀))
    (fun _ => by positivity)
    (fun k => hmaj (k + K₀) (Nat.le_add_left K₀ k))
    ((summable_nat_add_iff K₀).mpr hsum_half)

private lemma outer_kernel_tendsto_zero (d : ℕ) (C c δ : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hδ : 0 < δ) :
    Tendsto (fun t : ℝ => C / Real.rpow t ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (c * t)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let a : ℝ := δ ^ 2 / c
  have ha : 0 < a := div_pos (sq_pos_of_pos hδ) hc
  let B : ℝ := C * ((d + 1).factorial : ℝ) / a ^ (d + 1)
  have hB : 0 ≤ B := by positivity
  have hlin : Tendsto (fun t : ℝ => B * t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).const_mul B)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlin ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    exact mul_nonneg (div_nonneg hC.le (Real.rpow_nonneg ht_pos.le _)) (Real.exp_pos _).le
  · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one)] with t ht
    rcases ht with ⟨ht_pos, ht_le⟩
    have hrpow_le : (Real.rpow t ((d : ℝ) / 2))⁻¹ ≤ (t⁻¹) ^ d := by
      have h1 : t ^ d ≤ Real.rpow t ((d : ℝ) / 2) := by
        rw [← Real.rpow_natCast t d]
        refine Real.rpow_le_rpow_of_exponent_ge ht_pos ht_le.le ?_
        linarith
      have ht_pow_pos : 0 < t ^ d := pow_pos ht_pos d
      rw [inv_pow]
      exact inv_anti₀ ht_pow_pos h1
    have hexp_ge : (a / t) ^ (d + 1) / ((d + 1).factorial : ℝ) ≤ Real.exp (a / t) := by
      have hnonneg : 0 ≤ a / t := div_nonneg ha.le ht_pos.le
      exact Real.pow_div_factorial_le_exp (a / t) hnonneg (d + 1)
    have hmain : C * (t⁻¹) ^ d * Real.exp (-(a / t)) ≤ B * t := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      have hpow_eq : C * (t⁻¹) ^ d = B * t * ((a / t) ^ (d + 1) / ((d + 1).factorial : ℝ)) := by
        have ht_ne : t ≠ 0 := ht_pos.ne'
        have ha_ne : a ≠ 0 := ha.ne'
        have hfac_ne : ((d + 1).factorial : ℝ) ≠ 0 := by positivity
        simp only [B, div_pow, pow_succ]
        field_simp [ht_ne, ha_ne, hfac_ne]
        simp [ht_ne]
      calc C * (t⁻¹) ^ d
          = B * t * ((a / t) ^ (d + 1) / ((d + 1).factorial : ℝ)) := hpow_eq
        _ ≤ B * t * Real.exp (a / t) :=
            mul_le_mul_of_nonneg_left hexp_ge (mul_nonneg hB ht_pos.le)
    have heq_exp : -δ ^ 2 / (c * t) = -(a / t) := by
      simp only [a]
      ring
    rw [heq_exp, div_eq_mul_inv]
    calc C * (Real.rpow t ((d : ℝ) / 2))⁻¹ * Real.exp (-(a / t))
        ≤ C * (t⁻¹) ^ d * Real.exp (-(a / t)) := by
            gcongr
      _ ≤ B * t := hmain

private lemma prove_main :
    ∀ (d : ℕ) (Ω : Set (Point d)), 0 < d → IsOpen Ω → Bornology.IsBounded Ω →
      let μ := volume.restrict Ω
      ∀ (K : ℝ → Point d → Point d → ℝ) (C c : ℝ), 0 < C → 0 < c →
        (∀ t x, 0 < t → x ∈ Ω → Measurable (K t x)) →
        (∀ t x y, 0 < t → t ≤ 1 → x ∈ Ω → y ∈ Ω →
          0 ≤ K t x y ∧
          K t x y ≤ C / Real.rpow t ((d : ℝ) / 2) *
            Real.exp (-‖x - y‖ ^ 2 / (c * t))) →
        (∀ᵐ x ∂μ, Tendsto (fun t => ∫ y, K t x y ∂μ) (𝓝[>] (0 : ℝ)) (𝓝 1)) →
        ∀ f : Point d → ℝ, MemLp f 2 μ →
          ∀ᵐ x ∂μ, Tendsto (fun t => ∫ y, K t x y * f y ∂μ)
            (𝓝[>] (0 : ℝ)) (𝓝 (f x)) := by
  intro d Ω _hd hΩ hbd μ K C c hC hc hK_meas hK_bound hK_mass f hf
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict_of_isBounded Ω hbd
  have hf1 : MemLp f 1 μ := hf.mono_exponent one_le_two
  have hf_int : Integrable f μ := memLp_one_iff_integrable.mp hf1
  let f₀ : Point d → ℝ := Ω.indicator f
  have hf₀_int : Integrable f₀ volume :=
    (integrable_indicator_iff hΩ.measurableSet).mpr hf_int
  have hlebesgue_vol : ∀ᵐ x ∂(volume : Measure (Point d)),
      Tendsto (fun r => ⨍ y in Metric.closedBall x r, ‖f₀ y - f₀ x‖ ∂volume)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hae := (Besicovitch.vitaliFamily (volume : Measure (Point d))).ae_tendsto_average_norm_sub
      hf₀_int.locallyIntegrable
    filter_upwards [hae] with x hx
    exact hx.comp (Besicovitch.tendsto_filterAt (volume : Measure (Point d)) x)
  have hlebesgue : ∀ᵐ x ∂μ,
      Tendsto (fun r => ⨍ y in Metric.closedBall x r, |f₀ y - f₀ x| ∂volume)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using ae_restrict_of_ae hlebesgue_vol
  have hmem : ∀ᵐ x ∂μ, x ∈ Ω := ae_restrict_mem hΩ.measurableSet
  filter_upwards [hmem, hK_mass, hlebesgue] with x hxΩ hx_mass hx_leb
  rw [Metric.tendsto_nhds]
  intro ε hε
  let S : ℝ := ∑' k : ℕ, ((2 : ℝ) ^ d) ^ k * Real.exp (-((4 : ℝ) ^ k / c))
  have hS_sum : Summable fun k : ℕ => ((2 : ℝ) ^ d) ^ k * Real.exp (-((4 : ℝ) ^ k / c)) :=
    gaussian_shell_summable d c hc
  have hS_nn : 0 ≤ S := tsum_nonneg fun k => by positivity
  let M_const : ℝ := C * (1 + (2 : ℝ) ^ d * S)
  have hM_pos : 0 < M_const := by positivity
  let η : ℝ := ε / (3 * M_const)
  have hη_pos : 0 < η := by positivity
  let V₁ : ℝ := (volume : Measure (Point d)).real (Metric.ball 0 1)
  have hV₁_pos : 0 < V₁ := unitBall_vol_pos d
  have hηV : 0 < η / V₁ := div_pos hη_pos hV₁_pos
  have hx_leb_lt : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      dist (⨍ y in Metric.closedBall x r, |f₀ y - f₀ x| ∂volume) 0 < η / V₁ :=
    (Metric.tendsto_nhds.mp hx_leb) (η / V₁) hηV
  rcases Metric.mem_nhdsWithin_iff.mp hx_leb_lt with ⟨δ₀, hδ₀_pos, hδ₀⟩
  let δ₁ : ℝ := δ₀ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hδ₀_pos
  rcases Metric.isOpen_iff.mp hΩ x hxΩ with ⟨δ₂, hδ₂_pos, hδ₂⟩
  let δ : ℝ := min (δ₁ / 2) (δ₂ / 4)
  have hδ_pos : 0 < δ := by positivity
  have h2δ_le_1 : 2 * δ ≤ δ₁ := by
    have : δ ≤ δ₁ / 2 := min_le_left _ _
    linarith
  have h2δ_lt_2 : 2 * δ < δ₂ := by
    have : δ ≤ δ₂ / 4 := min_le_right _ _
    linarith
  have hball_sub_Ω : ∀ r : ℝ, r ≤ 2 * δ → Metric.closedBall x r ⊆ Ω := by
    intro r hr y hy
    apply hδ₂
    simp only [Metric.mem_ball]
    simp only [Metric.mem_closedBall] at hy
    linarith
  have hshell_int_le : ∀ r : ℝ, 0 < r → r ≤ 2 * δ →
      (∫ y in Metric.closedBall x r, |f y - f x| ∂μ) ≤ η * r ^ d := by
    intro r hr_pos hr_le
    have hr_ball : r ∈ Metric.ball (0 : ℝ) δ₀ ∩ Set.Ioi 0 := by
      refine ⟨?_, hr_pos⟩
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
      linarith [hr_le, h2δ_le_1, show δ₁ = δ₀ / 2 from rfl]
    have havg : ⨍ y in Metric.closedBall x r, |f₀ y - f₀ x| ∂volume < η / V₁ := by
      have hdist : dist (⨍ y in Metric.closedBall x r, |f₀ y - f₀ x| ∂volume) 0 < η / V₁ :=
        hδ₀ hr_ball
      have havg_nn : 0 ≤ ⨍ y in Metric.closedBall x r, |f₀ y - f₀ x| ∂volume := by
        rw [MeasureTheory.setAverage_eq, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun _ => abs_nonneg _)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg havg_nn] at hdist
    have hsub : Metric.closedBall x r ⊆ Ω := hball_sub_Ω r hr_le
    have hrestrict : μ.restrict (Metric.closedBall x r) = volume.restrict (Metric.closedBall x r) := by
      simp only [μ]
      rw [Measure.restrict_restrict measurableSet_closedBall, Set.inter_eq_self_of_subset_left hsub]
    have hf₀_eq_x : f₀ x = f x := Set.indicator_of_mem hxΩ f
    have hf₀_ae : Set.EqOn (fun y => |f y - f x|) (fun y => |f₀ y - f₀ x|) (Metric.closedBall x r) := by
      intro y hy
      have hyΩ : y ∈ Ω := hsub hy
      dsimp only [f₀]
      rw [Set.indicator_of_mem hyΩ f, Set.indicator_of_mem hxΩ f]
    have hint_eq : (∫ y in Metric.closedBall x r, |f y - f x| ∂μ) =
        ∫ y in Metric.closedBall x r, |f₀ y - f₀ x| ∂volume := by
      rw [hrestrict]
      exact setIntegral_congr_fun measurableSet_closedBall hf₀_ae
    rw [hint_eq]
    have hvol_eq : (volume : Measure (Point d)).real (Metric.closedBall x r) = V₁ * r ^ d :=
      closedBall_vol_real x hr_pos
    have hvol_pos : 0 < (volume : Measure (Point d)).real (Metric.closedBall x r) := by
      rw [hvol_eq]
      positivity
    have havg_eq : (⨍ y in Metric.closedBall x r, |f₀ y - f₀ x| ∂volume) =
        ((volume : Measure (Point d)).real (Metric.closedBall x r))⁻¹ *
          ∫ y in Metric.closedBall x r, |f₀ y - f₀ x| ∂volume := by
      rw [MeasureTheory.setAverage_eq, smul_eq_mul]
    rw [havg_eq, inv_mul_lt_iff₀ hvol_pos] at havg
    calc (∫ y in Metric.closedBall x r, |f₀ y - f₀ x| ∂volume)
        ≤ (volume : Measure (Point d)).real (Metric.closedBall x r) * (η / V₁) := havg.le
      _ = η * r ^ d := by
          rw [hvol_eq]
          field_simp [hV₁_pos.ne']
  have hdiff_int : Integrable (fun y => |f y - f x|) μ :=
    (hf_int.sub (integrable_const (f x))).abs
  let I_f := ∫ y, |f y - f x| ∂μ
  have hI_f_nn : 0 ≤ I_f := integral_nonneg fun y => abs_nonneg _
  have hmass_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), |(∫ y, K t x y ∂μ) - 1| * |f x| < ε / 3 := by
    have hmul : Tendsto (fun t => ((∫ y, K t x y ∂μ) - 1) * |f x|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hsub : Tendsto (fun t => (∫ y, K t x y ∂μ) - 1) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hx_mass.sub_const (1 : ℝ)
      simpa using hsub.mul_const |f x|
    have hlt := (Metric.tendsto_nhds.mp hmul) (ε / 3) (by positivity)
    filter_upwards [hlt] with t ht
    simpa [Real.dist_eq, abs_mul, abs_abs] using ht
  have hout_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      C / Real.rpow t ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (c * t)) * I_f < ε / 3 := by
    have hmul : Tendsto
        (fun t : ℝ => C / Real.rpow t ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (c * t)) * I_f)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (outer_kernel_tendsto_zero d C c δ hC hc hδ_pos).mul_const I_f
    have hlt := (Metric.tendsto_nhds.mp hmul) (ε / 3) (by positivity)
    filter_upwards [hlt, self_mem_nhdsWithin] with t ht ht_pos
    have hnn : 0 ≤ C / Real.rpow t ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (c * t)) * I_f :=
      mul_nonneg (mul_nonneg (div_nonneg hC.le (Real.rpow_nonneg ht_pos.le _)) (Real.exp_pos _).le)
        hI_f_nn
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using ht
  have hsmall_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo (0 : ℝ) (min 1 (δ ^ 2)) :=
    Ioo_mem_nhdsGT (lt_min zero_lt_one (sq_pos_of_pos hδ_pos))
  filter_upwards [hmass_ev, hout_ev, hsmall_ev] with t hm_t ho_t ⟨ht_pos, ht_min⟩
  have ht_le_1 : t ≤ 1 := ht_min.le.trans (min_le_left _ _)
  have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
  have hsqt_le_δ : Real.sqrt t ≤ δ := by
    rw [← Real.sqrt_sq hδ_pos.le]
    exact Real.sqrt_le_sqrt (ht_min.le.trans (min_le_right _ _))
  have hK_x_meas : Measurable (K t x) := hK_meas t x ht_pos hxΩ
  let M_t : ℝ := C / Real.rpow t ((d : ℝ) / 2)
  have hM_t_nn : 0 ≤ M_t := div_nonneg hC.le (Real.rpow_nonneg ht_pos.le _)
  have hK_x_nn_ae : ∀ᵐ y ∂μ, 0 ≤ K t x y := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    exact (hK_bound t x y ht_pos ht_le_1 hxΩ hy).1
  have hK_x_le_ae : ∀ᵐ y ∂μ, K t x y ≤ M_t := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hy
    have hb := (hK_bound t x y ht_pos ht_le_1 hxΩ hy).2
    have hexp_le : Real.exp (-‖x - y‖ ^ 2 / (c * t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      apply div_nonpos_of_nonpos_of_nonneg
      · exact neg_nonpos.mpr (sq_nonneg _)
      · exact mul_nonneg hc.le ht_pos.le
    calc K t x y
        ≤ M_t * Real.exp (-‖x - y‖ ^ 2 / (c * t)) := hb
      _ ≤ M_t * 1 := mul_le_mul_of_nonneg_left hexp_le hM_t_nn
      _ = M_t := mul_one _
  have hK_x_int : Integrable (K t x) μ := by
    refine Integrable.of_bound hK_x_meas.aestronglyMeasurable M_t ?_
    filter_upwards [hK_x_nn_ae, hK_x_le_ae] with y h1 h2
    rw [Real.norm_of_nonneg h1]
    exact h2
  have hKf_int : Integrable (fun y => K t x y * f y) μ := by
    refine (hf_int.norm.const_mul M_t).mono
      (hK_x_meas.aestronglyMeasurable.mul hf_int.aestronglyMeasurable) ?_
    filter_upwards [hK_x_nn_ae, hK_x_le_ae] with y h1 h2
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg hM_t_nn, abs_abs]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have hKsub_int : Integrable (fun y => K t x y * |f y - f x|) μ := by
    refine (hdiff_int.norm.const_mul M_t).mono
      (hK_x_meas.aestronglyMeasurable.mul hdiff_int.aestronglyMeasurable) ?_
    filter_upwards [hK_x_nn_ae, hK_x_le_ae] with y h1 h2
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg h1, abs_of_nonneg hM_t_nn, abs_abs]
    exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have hmain_split : |∫ y, K t x y * f y ∂μ - f x| ≤
      (∫ y, K t x y * |f y - f x| ∂μ) + |(∫ y, K t x y ∂μ) - 1| * |f x| := by
    have hdecomp : (∫ y, K t x y * f y ∂μ) - f x =
        (∫ y, K t x y * (f y - f x) ∂μ) + ((∫ y, K t x y ∂μ) - 1) * f x := by
      have hsub : (∫ y, K t x y * (f y - f x) ∂μ) =
          (∫ y, K t x y * f y ∂μ) - (∫ y, K t x y ∂μ) * f x := by
        have hid : (fun y => K t x y * (f y - f x)) = fun y => K t x y * f y - K t x y * f x := by
          ext y
          ring
        rw [hid, integral_sub hKf_int (hK_x_int.mul_const (f x)), integral_mul_const]
      rw [hsub]
      ring
    have habs_int : |∫ y, K t x y * (f y - f x) ∂μ| ≤ ∫ y, K t x y * |f y - f x| ∂μ := by
      calc |∫ y, K t x y * (f y - f x) ∂μ|
          = ‖∫ y, K t x y * (f y - f x) ∂μ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ y, ‖K t x y * (f y - f x)‖ ∂μ := norm_integral_le_integral_norm _
        _ = ∫ y, K t x y * |f y - f x| ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hK_x_nn_ae] with y hy
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hy]
    calc |∫ y, K t x y * f y ∂μ - f x|
        = |(∫ y, K t x y * (f y - f x) ∂μ) + ((∫ y, K t x y ∂μ) - 1) * f x| := by rw [hdecomp]
      _ ≤ |∫ y, K t x y * (f y - f x) ∂μ| + |((∫ y, K t x y ∂μ) - 1) * f x| := abs_add_le _ _
      _ ≤ (∫ y, K t x y * |f y - f x| ∂μ) + |(∫ y, K t x y ∂μ) - 1| * |f x| := by
          rw [abs_mul]
          exact add_le_add habs_int le_rfl
  have houter_bound : (∫ y in (Metric.closedBall x δ)ᶜ, K t x y * |f y - f x| ∂μ) ≤
      C / Real.rpow t ((d : ℝ) / 2) * Real.exp (-δ ^ 2 / (c * t)) * I_f := by
    let g_out : Point d → ℝ := fun y => M_t * Real.exp (-δ ^ 2 / (c * t)) * |f y - f x|
    have hg_out_int : Integrable g_out μ := hdiff_int.const_mul _
    calc (∫ y in (Metric.closedBall x δ)ᶜ, K t x y * |f y - f x| ∂μ)
        ≤ ∫ y in (Metric.closedBall x δ)ᶜ, g_out y ∂μ := by
          refine setIntegral_mono_ae_restrict (hKsub_int.integrableOn) (hg_out_int.integrableOn) ?_
          change ∀ᵐ y ∂μ.restrict (Metric.closedBall x δ)ᶜ, K t x y * |f y - f x| ≤ g_out y
          rw [ae_restrict_iff' measurableSet_closedBall.compl]
          filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hyΩ hy_out
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le, dist_comm y x] at hy_out
          have hb := (hK_bound t x y ht_pos ht_le_1 hxΩ hyΩ).2
          have hexp : Real.exp (-‖x - y‖ ^ 2 / (c * t)) ≤ Real.exp (-δ ^ 2 / (c * t)) := by
            rw [Real.exp_le_exp]
            apply div_le_div_of_nonneg_right _ (mul_nonneg hc.le ht_pos.le)
            rw [neg_le_neg_iff]
            exact pow_le_pow_left₀ hδ_pos.le hy_out.le 2
          have hle_K : K t x y ≤ M_t * Real.exp (-δ ^ 2 / (c * t)) :=
            hb.trans (mul_le_mul_of_nonneg_left hexp hM_t_nn)
          exact mul_le_mul_of_nonneg_right hle_K (abs_nonneg _)
      _ ≤ ∫ y, g_out y ∂μ := by
          refine setIntegral_le_integral hg_out_int (Eventually.of_forall fun y => ?_)
          dsimp [g_out]
          exact mul_nonneg (mul_nonneg hM_t_nn (Real.exp_pos _).le) (abs_nonneg _)
      _ = M_t * Real.exp (-δ ^ 2 / (c * t)) * I_f := by
          dsimp [g_out, I_f]
          rw [integral_const_mul]
  have hinner_bound : (∫ y in Metric.closedBall x δ, K t x y * |f y - f x| ∂μ) ≤ ε / 3 := by
    have hex_J : ∃ J : ℕ, δ < (2 : ℝ) ^ J * Real.sqrt t := by
      have htend : Tendsto (fun j : ℕ => (2 : ℝ) ^ j * Real.sqrt t) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hsqt_pos
      rcases (Filter.eventually_atTop.mp (htend.eventually_ge_atTop (δ + 1))) with ⟨J, hJ⟩
      exact ⟨J, by linarith [hJ J le_rfl]⟩
    classical
    let J := Nat.find hex_J
    have hJ_gt : δ < (2 : ℝ) ^ J * Real.sqrt t := Nat.find_spec hex_J
    have hJ_pos : 0 < J := by
      by_contra h0
      have hJ0 : J = 0 := Nat.eq_zero_of_not_pos h0
      rw [hJ0, pow_zero, one_mul] at hJ_gt
      linarith
    have hJ_prev : (2 : ℝ) ^ (J - 1) * Real.sqrt t ≤ δ := by
      have hlt : J - 1 < J := Nat.sub_lt hJ_pos zero_lt_one
      exact le_of_not_gt (Nat.find_min hex_J hlt)
    have hJ_2δ : (2 : ℝ) ^ J * Real.sqrt t ≤ 2 * δ := by
      have hpow : (2 : ℝ) ^ J = 2 * (2 : ℝ) ^ (J - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hJ_pos, pow_succ']
      rw [hpow, mul_assoc]
      linarith
    let A0 : Set (Point d) := Metric.closedBall x (Real.sqrt t)
    let A : ℕ → Set (Point d) := fun k =>
      Metric.closedBall x ((2 : ℝ) ^ (k + 1) * Real.sqrt t) \
        Metric.closedBall x ((2 : ℝ) ^ k * Real.sqrt t)
    have hcover : Metric.closedBall x δ ⊆
        A0 ∪ ⋃ k ∈ Finset.range J, A k := by
      intro y hy
      by_cases hy0 : dist y x ≤ Real.sqrt t
      · exact Or.inl hy0
      · refine Or.inr ?_
        have hex_k : ∃ k : ℕ, dist y x ≤ (2 : ℝ) ^ (k + 1) * Real.sqrt t := by
          refine ⟨J - 1, ?_⟩
          rw [Nat.sub_add_cancel hJ_pos]
          simp only [Metric.mem_closedBall] at hy
          exact hy.trans hJ_gt.le
        let k := Nat.find hex_k
        have hk_le : dist y x ≤ (2 : ℝ) ^ (k + 1) * Real.sqrt t := Nat.find_spec hex_k
        have hk_gt : (2 : ℝ) ^ k * Real.sqrt t < dist y x := by
          by_cases hk0 : k = 0
          · rw [hk0, pow_zero, one_mul]
            exact lt_of_not_ge hy0
          · have hmin := Nat.find_min hex_k (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one)
            have hidx : Nat.find hex_k - 1 + 1 = k :=
              Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)
            rw [hidx] at hmin
            exact lt_of_not_ge hmin
        have hk_lt_J : k < J := by
          have hk_le' : k ≤ J - 1 := Nat.find_min' hex_k (by
            rw [Nat.sub_add_cancel hJ_pos]
            simp only [Metric.mem_closedBall] at hy
            exact hy.trans hJ_gt.le)
          omega
        refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hk_lt_J, ?_⟩⟩
        exact ⟨hk_le, not_le.mpr hk_gt⟩
    let g_in : Point d → ℝ := fun y => max (K t x y) 0 * |f y - f x|
    have hg_in_nn : ∀ y, 0 ≤ g_in y := fun y => mul_nonneg (le_max_right _ _) (abs_nonneg _)
    have hg_in_ae : (fun y => K t x y * |f y - f x|) =ᵐ[μ] g_in := by
      filter_upwards [hK_x_nn_ae] with y hy
      simp [g_in, max_eq_left hy]
    have hg_in_int : Integrable g_in μ := hKsub_int.congr hg_in_ae
    have hsplit_ind : ∀ y : Point d,
        (Metric.closedBall x δ).indicator g_in y ≤
          A0.indicator g_in y + ∑ k ∈ Finset.range J, (A k).indicator g_in y := by
      intro y
      by_cases hy : y ∈ Metric.closedBall x δ
      · rw [Set.indicator_of_mem hy]
        rcases hcover hy with hy0 | hyA
        · rw [Set.indicator_of_mem hy0]
          have hsum_nn : 0 ≤ ∑ k ∈ Finset.range J, (A k).indicator g_in y :=
            Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => hg_in_nn _) _
          linarith
        · rcases Set.mem_iUnion.mp hyA with ⟨k, hk⟩
          rcases Set.mem_iUnion.mp hk with ⟨hk_mem, hyk⟩
          have hk_le : (A k).indicator g_in y ≤
              ∑ j ∈ Finset.range J, (A j).indicator g_in y :=
            Finset.single_le_sum (fun j _ => Set.indicator_nonneg (fun _ _ => hg_in_nn _) _) hk_mem
          rw [Set.indicator_of_mem hyk] at hk_le
          have hA0_nn : 0 ≤ A0.indicator g_in y := Set.indicator_nonneg (fun _ _ => hg_in_nn _) _
          linarith
      · rw [Set.indicator_of_notMem hy]
        refine add_nonneg (Set.indicator_nonneg (fun _ _ => hg_in_nn _) _) ?_
        exact Finset.sum_nonneg fun k _ => Set.indicator_nonneg (fun _ _ => hg_in_nn _) _
    have hint_mono : (∫ y in Metric.closedBall x δ, K t x y * |f y - f x| ∂μ) ≤
        (∫ y in A0, K t x y * |f y - f x| ∂μ) +
          ∑ k ∈ Finset.range J, ∫ y in A k, K t x y * |f y - f x| ∂μ := by
      have hcongr : ∀ s : Set (Point d), MeasurableSet s →
          (∫ y in s, K t x y * |f y - f x| ∂μ) = ∫ y, s.indicator g_in y ∂μ := by
        intro s hs
        rw [integral_indicator hs]
        exact integral_congr_ae hg_in_ae.restrict
      rw [hcongr _ measurableSet_closedBall, hcongr A0 measurableSet_closedBall]
      simp_rw [fun k => hcongr (A k) (measurableSet_closedBall.diff measurableSet_closedBall)]
      have hint_ind0 : Integrable (A0.indicator g_in) μ :=
        hg_in_int.indicator measurableSet_closedBall
      have hint_indk : ∀ k ∈ Finset.range J, Integrable ((A k).indicator g_in) μ := fun k _ =>
        hg_in_int.indicator (measurableSet_closedBall.diff measurableSet_closedBall)
      have hint_sum : Integrable (fun y => ∑ k ∈ Finset.range J, (A k).indicator g_in y) μ :=
        integrable_finsetSum (Finset.range J) hint_indk
      calc (∫ y, (Metric.closedBall x δ).indicator g_in y ∂μ)
          ≤ ∫ y, A0.indicator g_in y + ∑ k ∈ Finset.range J, (A k).indicator g_in y ∂μ :=
            integral_mono (hg_in_int.indicator measurableSet_closedBall)
              (hint_ind0.add hint_sum) hsplit_ind
        _ = (∫ y, A0.indicator g_in y ∂μ) +
              ∫ y, ∑ k ∈ Finset.range J, (A k).indicator g_in y ∂μ :=
            integral_add hint_ind0 hint_sum
        _ = (∫ y, A0.indicator g_in y ∂μ) +
              ∑ k ∈ Finset.range J, ∫ y, (A k).indicator g_in y ∂μ := by
            rw [integral_finsetSum (Finset.range J) hint_indk]
    have hrpow_sqrt : (Real.sqrt t) ^ d = Real.rpow t ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (t ^ ((1 : ℝ) / 2)) d,
        ← Real.rpow_mul ht_pos.le]
      congr 1
      ring
    have hrpow_pos : 0 < Real.rpow t ((d : ℝ) / 2) := Real.rpow_pos_of_pos ht_pos _
    have hA0_bound : (∫ y in A0, K t x y * |f y - f x| ∂μ) ≤ C * η := by
      calc (∫ y in A0, K t x y * |f y - f x| ∂μ)
          ≤ ∫ y in A0, M_t * |f y - f x| ∂μ := by
            refine setIntegral_mono_ae_restrict hKsub_int.integrableOn
              (hdiff_int.const_mul M_t).integrableOn ?_
            change ∀ᵐ y ∂μ.restrict A0, K t x y * |f y - f x| ≤ M_t * |f y - f x|
            rw [ae_restrict_iff' measurableSet_closedBall]
            filter_upwards [hK_x_le_ae] with y hy _
            exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
        _ = M_t * ∫ y in A0, |f y - f x| ∂μ := integral_const_mul M_t _
        _ ≤ M_t * (η * (Real.sqrt t) ^ d) := by
            refine mul_le_mul_of_nonneg_left ?_ hM_t_nn
            exact hshell_int_le (Real.sqrt t) hsqt_pos (hsqt_le_δ.trans (by linarith))
        _ = C * η := by
            rw [hrpow_sqrt]
            simp only [M_t]
            field_simp [hrpow_pos.ne']
    have hAk_bound : ∀ k ∈ Finset.range J,
        (∫ y in A k, K t x y * |f y - f x| ∂μ) ≤
          η * C * (2 : ℝ) ^ d * (((2 : ℝ) ^ d) ^ k * Real.exp (-((4 : ℝ) ^ k / c))) := by
      intro k hk
      have hk_lt : k < J := Finset.mem_range.mp hk
      have hk1_le : (2 : ℝ) ^ (k + 1) * Real.sqrt t ≤ 2 * δ := by
        have hpow_le : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ J := by
          gcongr
          · norm_num
          · omega
        exact (mul_le_mul_of_nonneg_right hpow_le hsqt_pos.le).trans hJ_2δ
      have hAk_meas : MeasurableSet (A k) :=
        measurableSet_closedBall.diff measurableSet_closedBall
      let M_k : ℝ := M_t * Real.exp (-((4 : ℝ) ^ k / c))
      have hM_k_nn : 0 ≤ M_k := mul_nonneg hM_t_nn (Real.exp_pos _).le
      calc (∫ y in A k, K t x y * |f y - f x| ∂μ)
          ≤ ∫ y in A k, M_k * |f y - f x| ∂μ := by
            refine setIntegral_mono_ae_restrict hKsub_int.integrableOn
              (hdiff_int.const_mul M_k).integrableOn ?_
            change ∀ᵐ y ∂μ.restrict (A k), K t x y * |f y - f x| ≤ M_k * |f y - f x|
            rw [ae_restrict_iff' hAk_meas]
            filter_upwards [ae_restrict_mem hΩ.measurableSet] with y hyΩ hyAk
            have hy_gt : (2 : ℝ) ^ k * Real.sqrt t < ‖x - y‖ := by
              have hnot := hyAk.2
              simp only [Metric.mem_closedBall, not_le, dist_comm y x] at hnot
              simpa [dist_eq_norm] using hnot
            have hb := (hK_bound t x y ht_pos ht_le_1 hxΩ hyΩ).2
            have hexp_le : Real.exp (-‖x - y‖ ^ 2 / (c * t)) ≤ Real.exp (-((4 : ℝ) ^ k / c)) := by
              rw [Real.exp_le_exp]
              have hsq_ge : (4 : ℝ) ^ k * t ≤ ‖x - y‖ ^ 2 := by
                have hpow4 : ((2 : ℝ) ^ k * Real.sqrt t) ^ 2 = (4 : ℝ) ^ k * t := by
                  rw [mul_pow, Real.sq_sqrt ht_pos.le, ← pow_mul, mul_comm k 2, pow_mul]
                  norm_num
                rw [← hpow4]
                exact pow_le_pow_left₀ (by positivity) hy_gt.le 2
              have hneg : -‖x - y‖ ^ 2 / (c * t) ≤ -((4 : ℝ) ^ k * t) / (c * t) := by
                apply div_le_div_of_nonneg_right (neg_le_neg hsq_ge) (mul_nonneg hc.le ht_pos.le)
              have heq_ct : -((4 : ℝ) ^ k * t) / (c * t) = -((4 : ℝ) ^ k / c) := by
                field_simp [ht_pos.ne', hc.ne']
              exact hneg.trans_eq heq_ct
            exact mul_le_mul_of_nonneg_right
              (hb.trans (mul_le_mul_of_nonneg_left hexp_le hM_t_nn)) (abs_nonneg _)
        _ = M_k * ∫ y in A k, |f y - f x| ∂μ := integral_const_mul M_k _
        _ ≤ M_k * ∫ y in Metric.closedBall x ((2 : ℝ) ^ (k + 1) * Real.sqrt t), |f y - f x| ∂μ := by
            refine mul_le_mul_of_nonneg_left ?_ hM_k_nn
            exact setIntegral_mono_set hdiff_int.integrableOn
              (Eventually.of_forall fun y => abs_nonneg _)
              (Set.sdiff_subset.eventuallyLE)
        _ ≤ M_k * (η * ((2 : ℝ) ^ (k + 1) * Real.sqrt t) ^ d) := by
            refine mul_le_mul_of_nonneg_left ?_ hM_k_nn
            exact hshell_int_le ((2 : ℝ) ^ (k + 1) * Real.sqrt t) (by positivity) hk1_le
        _ = η * C * (2 : ℝ) ^ d * (((2 : ℝ) ^ d) ^ k * Real.exp (-((4 : ℝ) ^ k / c))) := by
            rw [mul_pow, hrpow_sqrt, pow_succ', mul_pow, ← pow_mul, mul_comm k d, pow_mul]
            simp only [M_k, M_t]
            field_simp [hrpow_pos.ne']
    have hsum_shells : (∑ k ∈ Finset.range J, ∫ y in A k, K t x y * |f y - f x| ∂μ) ≤
        η * C * (2 : ℝ) ^ d * S := by
      calc (∑ k ∈ Finset.range J, ∫ y in A k, K t x y * |f y - f x| ∂μ)
          ≤ ∑ k ∈ Finset.range J,
              η * C * (2 : ℝ) ^ d * (((2 : ℝ) ^ d) ^ k * Real.exp (-((4 : ℝ) ^ k / c))) :=
            Finset.sum_le_sum hAk_bound
        _ = η * C * (2 : ℝ) ^ d *
              ∑ k ∈ Finset.range J, ((2 : ℝ) ^ d) ^ k * Real.exp (-((4 : ℝ) ^ k / c)) := by
            rw [← Finset.mul_sum]
        _ ≤ η * C * (2 : ℝ) ^ d * S := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact hS_sum.sum_le_tsum (Finset.range J) (fun k _ => by positivity)
    calc (∫ y in Metric.closedBall x δ, K t x y * |f y - f x| ∂μ)
        ≤ C * η + η * C * (2 : ℝ) ^ d * S := hint_mono.trans (add_le_add hA0_bound hsum_shells)
      _ = η * M_const := by simp only [M_const]; ring
      _ = ε / 3 := by simp only [η]; field_simp [hM_pos.ne']
  have htotal : (∫ y, K t x y * |f y - f x| ∂μ) ≤ 2 * (ε / 3) := by
    have hadd := integral_add_compl
      (measurableSet_closedBall : MeasurableSet (Metric.closedBall x δ)) hKsub_int
    linarith
  have hres : |∫ y, K t x y * f y ∂μ - f x| < ε := by
    linarith
  simpa [Real.dist_eq] using hres

end OMA.P_mo_206067

/-- Proves almost-everywhere pointwise convergence of `∫ y, K t x y * f y ∂(volume.restrict Ω)`
to `f x` as `t → 0⁺` for `f ∈ L²(Ω)` via Besicovitch Lebesgue differentiation, dyadic Gaussian
shells inside `closedBall x δ ⊆ Ω`, and exponential tail decay outside `closedBall x δ`. -/
theorem OMA.solution : type_of% @OMA.S_mo_206067.main :=
  OMA.P_mo_206067.prove_main
