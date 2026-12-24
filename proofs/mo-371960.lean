import OMAStatements.S_mo_371960

open Filter MeasureTheory Set OMA.S_mo_371960
open scoped Topology ENNReal BigOperators

namespace MO371960
/-- If `μ` is a probability measure on `ℝ` with `μ.support ⊆ {0}`, then `μ = Measure.dirac 0`. -/
lemma eq_dirac_zero_of_support_subset {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hsupp : μ.support ⊆ ({0} : Set ℝ)) : μ = Measure.dirac 0 := by
  have hcompl : μ ({0} : Set ℝ)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr hsupp) Measure.measure_compl_support
  have hzero : μ ({0} : Set ℝ) = 1 := by
    have h1 := measure_add_measure_compl (μ := μ) (s := ({0} : Set ℝ)) (measurableSet_singleton 0)
    rw [hcompl, add_zero, measure_univ] at h1
    exact h1
  ext s hs
  by_cases h0 : (0 : ℝ) ∈ s
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_mem h0]
    have hsub : ({0} : Set ℝ) ⊆ s := Set.singleton_subset_iff.mpr h0
    have hle : μ s ≤ 1 := by simpa [measure_univ] using measure_mono (Set.subset_univ s) (μ := μ)
    have hge : 1 ≤ μ s := by rw [← hzero]; exact measure_mono hsub
    exact le_antisymm hle hge
  · rw [Measure.dirac_apply' _ hs, Set.indicator_of_notMem h0]
    have hsub : s ⊆ ({0} : Set ℝ)ᶜ := Set.subset_compl_singleton_iff.mpr h0
    exact measure_mono_null hsub hcompl

/-- Support of `Measure.dirac 0` is contained in `{0}`. -/
lemma support_dirac_zero_subset : (Measure.dirac (0 : ℝ)).support ⊆ {0} := by
  intro x hx
  by_contra hne
  have hmem : ({0} : Set ℝ)ᶜ ∈ 𝓝 x := isClosed_singleton.isOpen_compl.mem_nhds hne
  rw [Measure.mem_support_iff] at hx
  have hfreq : ∃ u ⊆ ({0} : Set ℝ)ᶜ, 0 < Measure.dirac (0 : ℝ) u := by
    have := hx.and_eventually (Filter.eventually_smallSets.mpr ⟨({0} : Set ℝ)ᶜ, hmem, fun t ht => ht⟩)
    rcases this.exists with ⟨u, hu1, hu2⟩
    exact ⟨u, hu2, hu1⟩
  rcases hfreq with ⟨u, hu, hpos⟩
  have hzero : Measure.dirac (0 : ℝ) u = 0 := by
    refine le_antisymm ?_ zero_le
    calc Measure.dirac (0 : ℝ) u
        ≤ Measure.dirac (0 : ℝ) ({0} : Set ℝ)ᶜ := measure_mono hu
      _ = 0 := by simp [Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet]
  exact hpos.ne' hzero

/-- Case `s = 0`: `A = {0}` has Fourier, Hausdorff, and Minkowski dimension `0`. -/
theorem case_zero :
    ∃ A : Set ℝ, HasFourierDimension A 0 ∧ dimH A = ENNReal.ofReal 0 ∧
      HasMinkowskiDimension A 0 := by
  refine ⟨{0}, ?_, ?_, ?_⟩
  · refine ⟨measurableSet_singleton 0, ?_, ?_⟩
    · intro t ht
      rcases ht with ⟨⟨ht0, _⟩, μ, hprob, hsupp, hO⟩
      have hμ : μ = Measure.dirac 0 := @eq_dirac_zero_of_support_subset μ hprob hsupp
      by_contra hgt
      push Not at hgt
      rw [Asymptotics.isBigO_iff] at hO
      rcases hO with ⟨C, hC⟩
      rw [Filter.Eventually, Filter.mem_cocompact] at hC
      rcases hC with ⟨K, hK, hCK⟩
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
      set ξ : ℝ := max (max (|R| + 2) 2) ((max C 1 + 1) ^ (2 / t) + 1)
      have hξ_pos : 0 < ξ := by
        have : (2 : ℝ) ≤ ξ := le_trans (le_max_right _ _) (le_max_left _ _)
        linarith
      have hξ_notin : ξ ∉ K := by
        intro hmem
        have hdist := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos hξ_pos] at hdist
        have : |R| + 2 ≤ ξ := le_trans (le_max_left _ _) (le_max_left _ _)
        linarith [le_abs_self R]
      have hineq : ‖charFun μ ξ‖ ≤ C * ‖|ξ| ^ (-t / 2)‖ := hCK hξ_notin
      rw [hμ, charFun_dirac] at hineq
      simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, norm_one] at hineq
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_of_pos hξ_pos] at hineq
      have hC_pos : 0 < max C 1 + 1 := by positivity
      have hξ_gt : (max C 1 + 1) ^ (2 / t) < ξ := by
        have : (max C 1 + 1) ^ (2 / t) + 1 ≤ ξ := le_max_right _ _
        linarith
      have hpow_gt : max C 1 + 1 < ξ ^ (t / 2) := by
        have h1 : ((max C 1 + 1) ^ (2 / t)) ^ (t / 2) < ξ ^ (t / 2) :=
          Real.rpow_lt_rpow (Real.rpow_nonneg hC_pos.le _) hξ_gt (by positivity)
        rw [← Real.rpow_mul hC_pos.le] at h1
        have hmul : (2 / t) * (t / 2) = 1 := by field_simp
        rw [hmul, Real.rpow_one] at h1
        exact h1
      have hξ_neg_pow : ξ ^ (-t / 2) = (ξ ^ (t / 2))⁻¹ := by
        rw [show -t / 2 = -(t / 2) by ring, Real.rpow_neg hξ_pos.le]
      rw [hξ_neg_pow] at hineq
      have hden_pos : 0 < ξ ^ (t / 2) := Real.rpow_pos_of_pos hξ_pos _
      have hmul_ineq : ξ ^ (t / 2) ≤ C := by
        have := mul_le_mul_of_nonneg_right hineq hden_pos.le
        rwa [one_mul, inv_mul_cancel_right₀ hden_pos.ne'] at this
      linarith [le_max_left C 1]
    · intro b hb
      apply hb
      refine ⟨⟨le_rfl, zero_le_one⟩, Measure.dirac 0, inferInstance, support_dirac_zero_subset, ?_⟩
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards with ξ
      rw [charFun_dirac]
      simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero, norm_one,
        neg_zero, zero_div, Real.rpow_zero, one_mul, le_refl]
  · simp [dimH_singleton]
  · refine ⟨Set.singleton_nonempty 0, Bornology.isBounded_singleton, ?_⟩
    have hvol : ∀ r ∈ Ioo (0 : ℝ) 1,
        1 - Real.log ((volume (Metric.thickening r ({0} : Set ℝ))).toReal) / Real.log r =
          -(Real.log 2 / Real.log r) := by
      intro r hr
      rw [Metric.thickening_singleton, Real.ball_eq_Ioo, zero_sub, zero_add, Real.volume_Ioo,
        show r - -r = 2 * r by ring, ENNReal.toReal_ofReal (by linarith [hr.1]),
        Real.log_mul (by norm_num) hr.1.ne']
      have hlogr : Real.log r ≠ 0 := ne_of_lt (Real.log_neg hr.1 hr.2)
      field_simp
      ring
    have hlim : Tendsto (fun r : ℝ => -(Real.log 2 / Real.log r))
        (nhdsWithin (0 : ℝ) (Ioo 0 1)) (𝓝 0) := by
      have hlog : Tendsto Real.log (nhdsWithin (0 : ℝ) (Ioo 0 1)) atBot :=
        Real.tendsto_log_nhdsGT_zero.mono_left (nhdsWithin_mono 0 (fun x hx => hx.1))
      have hinv : Tendsto (fun r : ℝ => (Real.log r)⁻¹)
          (nhdsWithin (0 : ℝ) (Ioo 0 1)) (𝓝 0) :=
        tendsto_inv_atBot_zero.comp hlog
      have hmul := (tendsto_const_nhds (x := Real.log 2)).mul hinv
      simpa [div_eq_mul_inv] using hmul.neg
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hvol r hr).symm

/-- Thickening of `[0, 1]` by `r > 0` is `(-r, 1 + r)`. -/
lemma thickening_Icc_zero_one {r : ℝ} (hr : 0 < r) :
    Metric.thickening r (Icc (0 : ℝ) 1) = Ioo (-r) (1 + r) := by
  ext x
  simp only [Metric.mem_thickening_iff, mem_Icc, mem_Ioo, Real.dist_eq]
  constructor
  · rintro ⟨y, ⟨hy0, hy1⟩, hxy⟩
    rw [abs_lt] at hxy
    constructor <;> linarith
  · rintro ⟨hx0, hx1⟩
    by_cases h0 : x < 0
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [sub_zero, abs_lt]
      constructor <;> linarith
    · by_cases h1 : 1 < x
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        rw [abs_lt]
        constructor <;> linarith
      · refine ⟨x, ⟨not_lt.mp h0, not_lt.mp h1⟩, ?_⟩
        simpa using hr

/-- Case `s = 1`: `A = [0, 1]` has Fourier, Hausdorff, and Minkowski dimension `1`. -/
theorem case_one :
    ∃ A : Set ℝ, HasFourierDimension A 1 ∧ dimH A = ENNReal.ofReal 1 ∧
      HasMinkowskiDimension A 1 := by
  refine ⟨Icc (0 : ℝ) 1, ?_, ?_, ?_⟩
  · refine ⟨measurableSet_Icc, ?_, ?_⟩
    · intro t ht
      exact ht.1.2
    · intro b hb
      apply hb
      set μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
      have hprob : IsProbabilityMeasure μ := by
        constructor
        simp [μ, Real.volume_Icc]
      have hsupp : μ.support ⊆ Icc (0 : ℝ) 1 := by
        intro x hx
        have := Measure.support_restrict_subset hx
        simpa [closure_Icc] using this.1
      refine ⟨⟨zero_le_one, le_rfl⟩, μ, hprob, hsupp, ?_⟩
      refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
      rw [Filter.Eventually, Filter.mem_cocompact]
      refine ⟨Icc (-1 : ℝ) 1, isCompact_Icc, fun ξ hξ => ?_⟩
      change ‖charFun μ ξ‖ ≤ 2 * ‖|ξ| ^ (-(1 : ℝ) / 2)‖
      have hξ_gt1 : 1 < |ξ| := by
        by_contra hle
        push Not at hle
        exact hξ (abs_le.mp hle)
      have hξ_ne : ξ ≠ 0 := by
        intro h0; subst h0; simp at hξ_gt1; linarith
      have hcf : charFun μ ξ = ∫ x in (0 : ℝ)..1, Complex.exp (↑ξ * ↑x * Complex.I) := by
        rw [charFun_apply_real, intervalIntegral.integral_of_le zero_le_one]
        exact MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm
      have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ => Complex.exp (↑ξ * ↑t * Complex.I) / (↑ξ * Complex.I))
            (Complex.exp (↑ξ * ↑x * Complex.I)) x := by
        intro x _
        have h1 : HasDerivAt (fun t : ℝ => (↑ξ : ℂ) * (↑t : ℂ) * Complex.I)
            ((↑ξ : ℂ) * Complex.I) x := by
          have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
          have := (h0.const_mul (ξ : ℂ)).mul_const Complex.I
          simpa [mul_assoc] using this
        have h2 := h1.cexp
        have h3 := h2.div_const ((↑ξ : ℂ) * Complex.I)
        have hne : (↑ξ : ℂ) * Complex.I ≠ 0 :=
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hξ_ne) Complex.I_ne_zero
        rw [mul_div_cancel_right₀ _ hne] at h3
        exact h3
      have hcont : IntervalIntegrable (fun x : ℝ => Complex.exp (↑ξ * ↑x * Complex.I)) volume 0 1 :=
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
      have heval : charFun μ ξ =
          (Complex.exp ((↑ξ : ℂ) * Complex.I) - 1) / ((↑ξ : ℂ) * Complex.I) := by
        rw [hcf, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont]
        simp [sub_div]
      rw [heval, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      have hnum : ‖Complex.exp ((↑ξ : ℂ) * Complex.I) - 1‖ ≤ 2 := by
        calc ‖Complex.exp ((↑ξ : ℂ) * Complex.I) - 1‖
            ≤ ‖Complex.exp ((↑ξ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 1 + 1 := by simp [Complex.norm_exp_ofReal_mul_I]
          _ = 2 := by norm_num
      have hpow_le : |ξ|⁻¹ ≤ |ξ| ^ (-(1 : ℝ) / 2) := by
        have hpos : (0 : ℝ) < |ξ| := by linarith
        rw [← Real.rpow_neg_one |ξ|]
        exact Real.rpow_le_rpow_of_exponent_le hξ_gt1.le (by norm_num)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), div_eq_mul_inv]
      calc ‖Complex.exp ((↑ξ : ℂ) * Complex.I) - 1‖ * |ξ|⁻¹
          ≤ 2 * |ξ|⁻¹ := mul_le_mul_of_nonneg_right hnum (inv_nonneg.mpr (abs_nonneg _))
        _ ≤ 2 * |ξ| ^ (-(1 : ℝ) / 2) := mul_le_mul_of_nonneg_left hpow_le (by norm_num)
  · have hmeas : μH[(1 : NNReal)] (Icc (0 : ℝ) 1) = 1 := by
      simp [hausdorffMeasure_real, Real.volume_Icc]
    have hle : dimH (Icc (0 : ℝ) 1) ≤ (1 : NNReal) :=
      dimH_le_of_hausdorffMeasure_ne_top (by rw [hmeas]; exact ENNReal.one_ne_top)
    have hge : ((1 : NNReal) : ℝ≥0∞) ≤ dimH (Icc (0 : ℝ) 1) :=
      le_dimH_of_hausdorffMeasure_ne_zero (by rw [hmeas]; exact one_ne_zero)
    simpa using le_antisymm hle hge
  · refine ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩, isCompact_Icc.isBounded, ?_⟩
    have hvol : ∀ r ∈ Ioo (0 : ℝ) 1,
        1 - Real.log ((volume (Metric.thickening r (Icc (0 : ℝ) 1))).toReal) / Real.log r =
          1 - Real.log (1 + 2 * r) / Real.log r := by
      intro r hr
      rw [thickening_Icc_zero_one hr.1, Real.volume_Ioo,
        show (1 + r) - -r = 1 + 2 * r by ring,
        ENNReal.toReal_ofReal (by linarith [hr.1])]
    have hnum : Tendsto (fun r : ℝ => Real.log (1 + 2 * r))
        (nhdsWithin (0 : ℝ) (Ioo 0 1)) (𝓝 0) := by
      have h1 : Tendsto (fun r : ℝ => 1 + 2 * r) (nhdsWithin (0 : ℝ) (Ioo 0 1)) (𝓝 1) := by
        have hc : Continuous (fun r : ℝ => 1 + 2 * r) := by fun_prop
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      rw [Real.log_one] at h2
      exact h2
    have hinv : Tendsto (fun r : ℝ => (Real.log r)⁻¹)
        (nhdsWithin (0 : ℝ) (Ioo 0 1)) (𝓝 0) :=
      tendsto_inv_atBot_zero.comp
        (Real.tendsto_log_nhdsGT_zero.mono_left (nhdsWithin_mono 0 (fun x hx => hx.1)))
    have hlim : Tendsto (fun r : ℝ => 1 - Real.log (1 + 2 * r) / Real.log r)
        (nhdsWithin (0 : ℝ) (Ioo 0 1)) (𝓝 1) := by
      have hmul : Tendsto (fun r : ℝ => Real.log (1 + 2 * r) * (Real.log r)⁻¹)
          (nhdsWithin (0 : ℝ) (Ioo 0 1)) (𝓝 0) := by
        simpa using hnum.mul hinv
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).sub hmul
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hvol r hr).symm

end MO371960

namespace MO371960

/-! ### Part 1: Sturmian level counts -/

/-- Level exponent `E s k = ⌊k * s⌋`. -/
noncomputable def levelExp (s : ℝ) (k : ℕ) : ℕ :=
  Nat.floor ((k : ℝ) * s)

/-- Number of kept dyadic intervals at level `k`. -/
noncomputable def levelCard (s : ℝ) (k : ℕ) : ℕ :=
  2 ^ levelExp s k

lemma levelExp_zero (s : ℝ) : levelExp s 0 = 0 := by
  simp [levelExp]

lemma levelExp_le_mul {s : ℝ} (hs0 : 0 ≤ s) (k : ℕ) :
    (levelExp s k : ℝ) ≤ (k : ℝ) * s :=
  Nat.floor_le (by positivity)

lemma mul_sub_one_lt_levelExp {s : ℝ} (hs0 : 0 ≤ s) (k : ℕ) :
    (k : ℝ) * s - 1 < (levelExp s k : ℝ) := by
  have _ := hs0
  unfold levelExp
  have h := Nat.lt_floor_add_one ((k : ℝ) * s)
  linarith

lemma levelExp_le_self {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) :
    levelExp s k ≤ k := by
  have h1 : (levelExp s k : ℝ) ≤ (k : ℝ) := by
    calc (levelExp s k : ℝ) ≤ (k : ℝ) * s := levelExp_le_mul hs0 k
      _ ≤ (k : ℝ) * 1 := mul_le_mul_of_nonneg_left hs1 (Nat.cast_nonneg k)
      _ = (k : ℝ) := mul_one _
  exact_mod_cast h1

lemma levelExp_step {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) :
    levelExp s (k + 1) = levelExp s k ∨ levelExp s (k + 1) = levelExp s k + 1 := by
  have hlo : levelExp s k ≤ levelExp s (k + 1) := by
    apply Nat.floor_mono
    push_cast
    linarith
  have hhi : levelExp s (k + 1) ≤ levelExp s k + 1 := by
    have hlt : ((k + 1 : ℕ) : ℝ) * s < (levelExp s k : ℝ) + 2 := by
      have := mul_sub_one_lt_levelExp hs0.le k
      push_cast
      linarith
    have hle : (levelExp s (k + 1) : ℝ) < (levelExp s k : ℝ) + 2 :=
      lt_of_le_of_lt (levelExp_le_mul hs0.le (k + 1)) hlt
    have hnat : levelExp s (k + 1) < levelExp s k + 2 := by exact_mod_cast hle
    omega
  omega

lemma levelCard_pos (s : ℝ) (k : ℕ) : 0 < levelCard s k :=
  pow_pos (by norm_num) _

lemma levelCard_le_two_pow {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (k : ℕ) :
    levelCard s k ≤ 2 ^ k :=
  Nat.pow_le_pow_right (by norm_num) (levelExp_le_self hs0 hs1 k)

lemma levelCard_real_le {s : ℝ} (hs0 : 0 ≤ s) (k : ℕ) :
    (levelCard s k : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) * s) := by
  rw [levelCard, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (levelExp_le_mul hs0 k)

lemma half_rpow_lt_levelCard_real {s : ℝ} (hs0 : 0 ≤ s) (k : ℕ) :
    (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * s) < (levelCard s k : ℝ) := by
  rw [levelCard, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  have h1 : (2 : ℝ) ^ ((k : ℝ) * s - 1) < (2 : ℝ) ^ (levelExp s k : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (mul_sub_one_lt_levelExp hs0 k)
  have h2 : (2 : ℝ) ^ ((k : ℝ) * s - 1) = (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * s) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one]
    ring
  linarith

/-! ### Part 2: Finite Rademacher Hoeffding inequality -/

def signBool (b : Bool) : ℝ := if b then 1 else -1

lemma cosh_le_exp_sq_half (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  suffices hnonneg : ∀ t : ℝ, 0 ≤ t → Real.cosh t * Real.exp (-(t ^ 2 / 2)) ≤ 1 by
    have h0 : Real.cosh |x| * Real.exp (-(|x| ^ 2 / 2)) ≤ 1 := hnonneg |x| (abs_nonneg x)
    rw [Real.cosh_abs, sq_abs] at h0
    have hpos : 0 < Real.exp (x ^ 2 / 2) := Real.exp_pos _
    have := mul_le_mul_of_nonneg_right h0 hpos.le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at this
  intro t ht
  have hsinh : ∀ u : ℝ, 0 ≤ u → Real.sinh u ≤ u * Real.cosh u := by
    intro u hu
    let f : ℝ → ℝ := fun y => y * Real.cosh y - Real.sinh y
    have hmono : MonotoneOn f (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
      · exact ((differentiable_id.mul Real.differentiable_cosh).sub
          Real.differentiable_sinh).differentiableOn
      · intro y hy
        have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
        have hd : HasDerivAt f (y * Real.sinh y) y := by
          have h1 := (hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)
          have h2 := h1.sub (Real.hasDerivAt_sinh y)
          exact h2.congr_deriv (by simp only [id]; ring)
        rw [hd.deriv]
        exact mul_nonneg hy0 (Real.sinh_nonneg_iff.mpr hy0)
    have h0 : f 0 ≤ f u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
    simp only [f, zero_mul, Real.sinh_zero, sub_zero] at h0
    linarith
  let g : ℝ → ℝ := fun y => Real.cosh y * Real.exp (-(y ^ 2 / 2))
  have hanti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_cosh.mul (by fun_prop)).continuousOn
    · exact (Real.differentiable_cosh.mul (by fun_prop)).differentiableOn
    · intro y hy
      have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
      have hd_exp : HasDerivAt (fun z : ℝ => Real.exp (-(z ^ 2 / 2)))
          (Real.exp (-(y ^ 2 / 2)) * (-y)) y := by
        have hsq : HasDerivAt (fun z : ℝ => -(z ^ 2 / 2)) (-y) y := by
          have h0 := ((hasDerivAt_pow 2 y).div_const (2 : ℝ)).neg
          exact h0.congr_deriv (by ring)
        simpa using hsq.exp
      have hd : HasDerivAt g ((Real.sinh y - y * Real.cosh y) * Real.exp (-(y ^ 2 / 2))) y := by
        have hprod := (Real.hasDerivAt_cosh y).mul hd_exp
        exact hprod.congr_deriv (by ring)
      rw [hd.deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsinh y hy0)) (Real.exp_pos _).le
  have h0 : g t ≤ g 0 := hanti (Set.mem_Ici.mpr le_rfl) ht ht
  simpa [g] using h0

lemma rademacher_mgf_sum {S : Finset ℕ} (c : ℕ → ℝ) (hc : ∀ a ∈ S, |c a| ≤ 1) (lam : ℝ) :
    (∑ f : S → Bool, Real.exp (lam * ∑ a : S, signBool (f a) * c a.1))
      ≤ (Fintype.card (S → Bool) : ℝ) * Real.exp ((S.card : ℝ) * lam ^ 2 / 2) := by
  have hrewrite :
      (∑ f : S → Bool, Real.exp (lam * ∑ a : S, signBool (f a) * c a.1)) =
        ∏ a : S, (∑ b : Bool, Real.exp (lam * (signBool b * c a.1))) := by
    calc (∑ f : S → Bool, Real.exp (lam * ∑ a : S, signBool (f a) * c a.1))
        = ∑ f : S → Bool, ∏ a : S, Real.exp (lam * (signBool (f a) * c a.1)) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [Finset.mul_sum, Real.exp_sum]
      _ = ∏ a : S, (∑ b : Bool, Real.exp (lam * (signBool b * c a.1))) :=
            (Fintype.prod_sum (fun (a : S) (b : Bool) =>
              Real.exp (lam * (signBool b * c a.1)))).symm
  rw [hrewrite]
  have hterm : ∀ a : S,
      (∑ b : Bool, Real.exp (lam * (signBool b * c a.1))) ≤ 2 * Real.exp (lam ^ 2 / 2) := by
    intro a
    have hsum : (∑ b : Bool, Real.exp (lam * (signBool b * c a.1))) =
        2 * Real.cosh (lam * c a.1) := by
      rw [Fintype.sum_bool, Real.cosh_eq]
      simp only [signBool, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, mul_neg]
      ring
    rw [hsum]
    have hc1 : (lam * c a.1) ^ 2 / 2 ≤ lam ^ 2 / 2 := by
      have habs := abs_le.mp (hc a.1 a.2)
      have hsq : (c a.1) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg lam]
    calc 2 * Real.cosh (lam * c a.1)
        ≤ 2 * Real.exp ((lam * c a.1) ^ 2 / 2) := by
            linarith [cosh_le_exp_sq_half (lam * c a.1)]
      _ ≤ 2 * Real.exp (lam ^ 2 / 2) := by
            linarith [Real.exp_le_exp.mpr hc1]
  have hprod : (∏ a : S, (∑ b : Bool, Real.exp (lam * (signBool b * c a.1)))) ≤
      ∏ _a : S, (2 * Real.exp (lam ^ 2 / 2)) := by
    refine Finset.prod_le_prod (fun a _ => ?_) (fun a _ => hterm a)
    exact Finset.sum_nonneg fun b _ => (Real.exp_pos _).le
  refine hprod.trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, mul_pow, ← Real.exp_nat_mul]
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Nat.cast_pow, Nat.cast_ofNat]
  refine le_of_eq ?_
  congr 2
  ring

lemma rademacher_tail_real_pos {S : Finset ℕ} (c : ℕ → ℝ) (hc : ∀ a ∈ S, |c a| ≤ 1)
    {η : ℝ} (hη : 0 ≤ η) :
    ((Finset.univ.filter fun f : S → Bool =>
        η * (S.card : ℝ) ≤ ∑ a : S, signBool (f a) * c a.1).card : ℝ)
      ≤ (Fintype.card (S → Bool) : ℝ) * Real.exp (-((S.card : ℝ) * η ^ 2 / 2)) := by
  set A := Finset.univ.filter fun f : S → Bool =>
    η * (S.card : ℝ) ≤ ∑ a : S, signBool (f a) * c a.1
  have h1 : (A.card : ℝ) * Real.exp (η * (η * (S.card : ℝ)))
      ≤ ∑ f ∈ A, Real.exp (η * ∑ a : S, signBool (f a) * c a.1) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun f hf => ?_
    have hmem : η * (S.card : ℝ) ≤ ∑ a : S, signBool (f a) * c a.1 :=
      (Finset.mem_filter.mp hf).2
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmem hη)
  have h2 : ∑ f ∈ A, Real.exp (η * ∑ a : S, signBool (f a) * c a.1)
      ≤ ∑ f : S → Bool, Real.exp (η * ∑ a : S, signBool (f a) * c a.1) :=
    Finset.sum_le_univ_sum_of_nonneg fun f => (Real.exp_pos _).le
  have h3 := (h1.trans h2).trans (rademacher_mgf_sum c hc η)
  have hpos : 0 < Real.exp (-(η * (η * (S.card : ℝ)))) := Real.exp_pos _
  have h4 := mul_le_mul_of_nonneg_right h3 hpos.le
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h4
  rw [mul_assoc, ← Real.exp_add] at h4
  refine h4.trans (le_of_eq ?_)
  congr 2
  ring

lemma rademacher_tail_complex {S : Finset ℕ} (θ : ℕ → ℝ) {η : ℝ} (hη : 0 ≤ η) :
    ((Finset.univ.filter fun f : S → Bool =>
        η * (S.card : ℝ) ≤
          ‖∑ a : S, (signBool (f a) : ℂ) * Complex.exp ((θ a.1 : ℂ) * Complex.I)‖).card : ℝ)
      ≤ 4 * (Fintype.card (S → Bool) : ℝ) * Real.exp (-((S.card : ℝ) * η ^ 2 / 8)) := by
  let cr : ℕ → ℝ := fun a => Real.cos (θ a)
  let ci : ℕ → ℝ := fun a => Real.sin (θ a)
  have hcr : ∀ a ∈ S, |cr a| ≤ 1 := fun a _ => Real.abs_cos_le_one _
  have hci : ∀ a ∈ S, |ci a| ≤ 1 := fun a _ => Real.abs_sin_le_one _
  have hcr_neg : ∀ a ∈ S, |-cr a| ≤ 1 := fun a ha => by rw [abs_neg]; exact hcr a ha
  have hci_neg : ∀ a ∈ S, |-ci a| ≤ 1 := fun a ha => by rw [abs_neg]; exact hci a ha
  set A1 := Finset.univ.filter fun f : S → Bool =>
    (η / 2) * (S.card : ℝ) ≤ ∑ a : S, signBool (f a) * cr a.1
  set A2 := Finset.univ.filter fun f : S → Bool =>
    (η / 2) * (S.card : ℝ) ≤ ∑ a : S, signBool (f a) * (-cr a.1)
  set A3 := Finset.univ.filter fun f : S → Bool =>
    (η / 2) * (S.card : ℝ) ≤ ∑ a : S, signBool (f a) * ci a.1
  set A4 := Finset.univ.filter fun f : S → Bool =>
    (η / 2) * (S.card : ℝ) ≤ ∑ a : S, signBool (f a) * (-ci a.1)
  set B := Finset.univ.filter fun f : S → Bool =>
    η * (S.card : ℝ) ≤
      ‖∑ a : S, (signBool (f a) : ℂ) * Complex.exp ((θ a.1 : ℂ) * Complex.I)‖
  have hsub : B ⊆ ((A1 ∪ A2) ∪ (A3 ∪ A4)) := by
    intro f hf
    have hnorm : η * (S.card : ℝ) ≤
        ‖∑ a : S, (signBool (f a) : ℂ) * Complex.exp ((θ a.1 : ℂ) * Complex.I)‖ :=
      (Finset.mem_filter.mp hf).2
    set z : ℂ := ∑ a : S, (signBool (f a) : ℂ) * Complex.exp ((θ a.1 : ℂ) * Complex.I)
    have hre : z.re = ∑ a : S, signBool (f a) * cr a.1 := by
      simp [z, cr, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have him : z.im = ∑ a : S, signBool (f a) * ci a.1 := by
      simp [z, ci, Complex.exp_mul_I, Complex.sin_ofReal_re, Complex.cos_ofReal_im]
    have hnorm_le : ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    have hcases : (η / 2) * (S.card : ℝ) ≤ |z.re| ∨ (η / 2) * (S.card : ℝ) ≤ |z.im| := by
      by_contra h
      push Not at h
      linarith
    rcases hcases with h1 | h2
    · rw [le_abs] at h1
      rcases h1 with h1a | h1b
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩))
      · refine Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
        have hneg : ∑ a : S, signBool (f a) * (-cr a.1) = -z.re := by
          rw [hre, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
        linarith
    · rw [le_abs] at h2
      rcases h2 with h2a | h2b
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩))
      · refine Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
        have hneg : ∑ a : S, signBool (f a) * (-ci a.1) = -z.im := by
          rw [him, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun a _ => by ring
        linarith
  have hcard_le : (B.card : ℝ) ≤ (A1.card : ℝ) + (A2.card : ℝ) + (A3.card : ℝ) + (A4.card : ℝ) := by
    have hc1 : B.card ≤ ((A1 ∪ A2) ∪ (A3 ∪ A4)).card := Finset.card_le_card hsub
    have hc2 : ((A1 ∪ A2) ∪ (A3 ∪ A4)).card ≤ (A1 ∪ A2).card + (A3 ∪ A4).card :=
      Finset.card_union_le _ _
    have hc3 : (A1 ∪ A2).card ≤ A1.card + A2.card := Finset.card_union_le _ _
    have hc4 : (A3 ∪ A4).card ≤ A3.card + A4.card := Finset.card_union_le _ _
    have : B.card ≤ A1.card + A2.card + A3.card + A4.card := by omega
    exact_mod_cast this
  have hη2 : 0 ≤ η / 2 := by linarith
  have hb1 := rademacher_tail_real_pos cr hcr hη2
  have hb2 := rademacher_tail_real_pos (fun a => -cr a) hcr_neg hη2
  have hb3 := rademacher_tail_real_pos ci hci hη2
  have hb4 := rademacher_tail_real_pos (fun a => -ci a) hci_neg hη2
  have hexp : -((S.card : ℝ) * (η / 2) ^ 2 / 2) = -((S.card : ℝ) * η ^ 2 / 8) := by ring
  rw [hexp] at hb1 hb2 hb3 hb4
  linarith

/-- Deterministic existence of good signs for level `k` and interval set `S` (`1 ≤ |S| ≤ 2^k`). -/
lemma exists_good_signs (k : ℕ) (S : Finset ℕ) (hpos : 0 < S.card) (hle : S.card ≤ 2 ^ k) :
    ∃ f : S → Bool,
      ∀ j ∈ Finset.Icc (-((4 ^ k * S.card : ℕ) : ℤ)) ((4 ^ k * S.card : ℕ) : ℤ),
        ‖∑ a : S, (signBool (f a) : ℂ) *
            Complex.exp ((((j : ℝ) / (S.card : ℝ)) * ((a.1 : ℝ) / (2 : ℝ) ^ k) : ℂ) * Complex.I)‖
          < Real.sqrt (8 * (4 * (k : ℝ) + 6) / (S.card : ℝ)) * (S.card : ℝ) := by
  set J : Finset ℤ := Finset.Icc (-((4 ^ k * S.card : ℕ) : ℤ)) ((4 ^ k * S.card : ℕ) : ℤ)
  set η : ℝ := Real.sqrt (8 * (4 * (k : ℝ) + 6) / (S.card : ℝ))
  have hη_nonneg : 0 ≤ η := Real.sqrt_nonneg _
  have hSc_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hpos
  have hη_sq : (S.card : ℝ) * η ^ 2 / 8 = 4 * (k : ℝ) + 6 := by
    rw [Real.sq_sqrt (by positivity)]
    field_simp [hSc_pos.ne']
  let Bad : ℤ → Finset (S → Bool) := fun j =>
    Finset.univ.filter fun f : S → Bool =>
      η * (S.card : ℝ) ≤
        ‖∑ a : S, (signBool (f a) : ℂ) *
          Complex.exp ((((j : ℝ) / (S.card : ℝ)) * ((a.1 : ℝ) / (2 : ℝ) ^ k) : ℂ) * Complex.I)‖
  set AllBad : Finset (S → Bool) := J.biUnion Bad
  have hAllBad_le : (AllBad.card : ℝ) ≤
      (J.card : ℝ) * (4 * (Fintype.card (S → Bool) : ℝ) * Real.exp (-(4 * (k : ℝ) + 6))) := by
    have h1 : AllBad.card ≤ ∑ j ∈ J, (Bad j).card := Finset.card_biUnion_le
    have h2 : (AllBad.card : ℝ) ≤ ∑ j ∈ J, ((Bad j).card : ℝ) := by exact_mod_cast h1
    refine h2.trans ?_
    have h3 : ∀ j ∈ J, ((Bad j).card : ℝ) ≤
        4 * (Fintype.card (S → Bool) : ℝ) * Real.exp (-(4 * (k : ℝ) + 6)) := by
      intro j _
      have hb := rademacher_tail_complex (S := S)
        (fun a => ((j : ℝ) / (S.card : ℝ)) * ((a : ℝ) / (2 : ℝ) ^ k)) hη_nonneg
      rw [hη_sq] at hb
      have hBad_eq : Bad j = Finset.univ.filter fun f : S → Bool =>
          η * (S.card : ℝ) ≤
            ‖∑ a : S, (signBool (f a) : ℂ) *
              Complex.exp ((((j : ℝ) / (S.card : ℝ) * ((a.1 : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)‖ := by
        ext f
        simp only [Bad, Finset.mem_filter, Finset.mem_univ, true_and,
          Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast,
          Complex.ofReal_intCast, Complex.ofReal_ofNat]
      rw [hBad_eq]
      exact hb
    calc ∑ j ∈ J, ((Bad j).card : ℝ)
        ≤ ∑ _j ∈ J, (4 * (Fintype.card (S → Bool) : ℝ) * Real.exp (-(4 * (k : ℝ) + 6))) :=
            Finset.sum_le_sum h3
      _ = (J.card : ℝ) * (4 * (Fintype.card (S → Bool) : ℝ) * Real.exp (-(4 * (k : ℝ) + 6))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have hJ_card : (J.card : ℝ) ≤ 3 * (8 : ℝ) ^ k := by
    have hc : J.card = 2 * (4 ^ k * S.card) + 1 := by
      simp only [J, Int.card_Icc]
      omega
    have hle1 : 2 * (4 ^ k * S.card) + 1 ≤ 3 * 8 ^ k := by
      have hpow : 4 ^ k * S.card ≤ 4 ^ k * 2 ^ k := Nat.mul_le_mul_left _ hle
      have h8 : 4 ^ k * 2 ^ k = 8 ^ k := by rw [← mul_pow]; norm_num
      have h8pos : 1 ≤ 8 ^ k := Nat.one_le_pow k 8 (by norm_num)
      omega
    exact_mod_cast (hc.le.trans hle1)
  have hexp_bound : 12 * (8 : ℝ) ^ k * Real.exp (-(4 * (k : ℝ) + 6)) < 1 := by
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have he4 : (16 : ℝ) < Real.exp 4 := by
      have h4 : (2 : ℝ) ^ 4 < (Real.exp 1) ^ 4 := by gcongr
      rw [← Real.exp_nat_mul] at h4
      norm_num at h4 ⊢
      exact h4
    have he6 : (64 : ℝ) < Real.exp 6 := by
      have h6 : (2 : ℝ) ^ 6 < (Real.exp 1) ^ 6 := by gcongr
      rw [← Real.exp_nat_mul] at h6
      norm_num at h6 ⊢
      exact h6
    have hfactor : Real.exp (-(4 * (k : ℝ) + 6)) = (Real.exp (-4)) ^ k * Real.exp (-6) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring
    rw [hfactor]
    have hpow_le : ((8 : ℝ) * Real.exp (-4)) ^ k ≤ 1 := by
      apply pow_le_one₀
      · positivity
      · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos 4)]
        linarith
    have h12 : 12 * Real.exp (-6) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos 6)]
      linarith
    calc 12 * (8 : ℝ) ^ k * ((Real.exp (-4)) ^ k * Real.exp (-6))
        = (12 * Real.exp (-6)) * ((8 : ℝ) * Real.exp (-4)) ^ k := by rw [mul_pow]; ring
      _ ≤ (12 * Real.exp (-6)) * 1 :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ < 1 := by linarith
  have hcard_lt : AllBad.card < Fintype.card (S → Bool) := by
    have hFpos : (0 : ℝ) < (Fintype.card (S → Bool) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := S → Bool)
    have hlt_real : (AllBad.card : ℝ) < (Fintype.card (S → Bool) : ℝ) := by
      calc (AllBad.card : ℝ)
          ≤ (J.card : ℝ) * (4 * (Fintype.card (S → Bool) : ℝ) * Real.exp (-(4 * (k : ℝ) + 6))) :=
              hAllBad_le
        _ ≤ (3 * (8 : ℝ) ^ k) * (4 * (Fintype.card (S → Bool) : ℝ) * Real.exp (-(4 * (k : ℝ) + 6))) := by
              gcongr
        _ = (12 * (8 : ℝ) ^ k * Real.exp (-(4 * (k : ℝ) + 6))) * (Fintype.card (S → Bool) : ℝ) := by
              ring
        _ < 1 * (Fintype.card (S → Bool) : ℝ) := mul_lt_mul_of_pos_right hexp_bound hFpos
        _ = (Fintype.card (S → Bool) : ℝ) := one_mul _
    exact_mod_cast hlt_real
  have hne : (Finset.univ \ AllBad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : (Finset.univ : Finset (S → Bool)) ⊆ AllBad := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    omega
  rcases hne with ⟨f, hf⟩
  have hf_not : f ∉ AllBad := (Finset.mem_sdiff.mp hf).2
  refine ⟨f, fun j hj => ?_⟩
  by_contra hge
  push Not at hge
  exact hf_not (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩⟩)

/-! ### Part 3: Recursive Sturmian random Cantor sets -/

noncomputable def chosenSign (k : ℕ) (S : Finset ℕ) (a : ℕ) : Bool := by
  classical
  exact if h : 0 < S.card ∧ S.card ≤ 2 ^ k then
    if ha : a ∈ S then Classical.choose (exists_good_signs k S h.1 h.2) ⟨a, ha⟩ else false
  else false

noncomputable def cantorStep (s : ℝ) (k : ℕ) (S : Finset ℕ) : Finset ℕ := by
  classical
  exact if levelExp s (k + 1) = levelExp s k + 1 then
    S.biUnion fun a => ({2 * a, 2 * a + 1} : Finset ℕ)
  else
    S.image fun a => 2 * a + if chosenSign k S a then 1 else 0

noncomputable def cantorSet (s : ℝ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => cantorStep s k (cantorSet s k)

lemma cantorSet_zero (s : ℝ) : cantorSet s 0 = {0} := rfl

lemma cantorSet_succ (s : ℝ) (k : ℕ) :
    cantorSet s (k + 1) = cantorStep s k (cantorSet s k) := rfl

lemma cantorSet_subset_lt (s : ℝ) (k : ℕ) :
    ∀ a ∈ cantorSet s k, a < 2 ^ k := by
  induction k with
  | zero =>
      intro a ha
      simp [cantorSet] at ha
      omega
  | succ k ih =>
      intro b hb
      rw [cantorSet_succ, cantorStep] at hb
      split_ifs at hb with hstep
      · rcases Finset.mem_biUnion.mp hb with ⟨a, ha, hba⟩
        have ha' := ih a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at hba
        rcases hba with rfl | rfl <;> omega
      · rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
        have ha' := ih a ha
        split_ifs <;> omega

lemma cantorSet_card {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) :
    (cantorSet s k).card = levelCard s k := by
  induction k with
  | zero =>
      simp [cantorSet, levelCard, levelExp_zero]
  | succ k ih =>
      rw [cantorSet_succ, cantorStep]
      split_ifs with hstep
      · have hdisj : Set.PairwiseDisjoint (cantorSet s k : Set ℕ)
            (fun a => ({2 * a, 2 * a + 1} : Finset ℕ)) := by
          intro a _ b _ hab
          change Disjoint ({2 * a, 2 * a + 1} : Finset ℕ) ({2 * b, 2 * b + 1} : Finset ℕ)
          rw [Finset.disjoint_left]
          intro x hxa hxb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxb
          omega
        rw [Finset.card_biUnion hdisj]
        have hpair : ∀ a ∈ cantorSet s k, ({2 * a, 2 * a + 1} : Finset ℕ).card = 2 := by
          intro a _
          rw [Finset.card_pair]
          omega
        rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, ih,
          levelCard, levelCard, hstep, pow_succ]
      · have hstep0 : levelExp s (k + 1) = levelExp s k :=
          (levelExp_step hs0 hs1 k).resolve_right hstep
        have hinj : Set.InjOn (fun a => 2 * a + if chosenSign k (cantorSet s k) a then 1 else 0)
            (cantorSet s k : Set ℕ) := by
          intro a _ b _ hab
          dsimp only at hab
          split_ifs at hab <;> omega
        rw [Finset.card_image_of_injOn hinj, ih, levelCard, levelCard, hstep0]

lemma cantorSet_parent (s : ℝ) (k : ℕ) {b : ℕ} (hb : b ∈ cantorSet s (k + 1)) :
    b / 2 ∈ cantorSet s k := by
  rw [cantorSet_succ, cantorStep] at hb
  split_ifs at hb with hstep
  · rcases Finset.mem_biUnion.mp hb with ⟨a, ha, hba⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hba
    rcases hba with rfl | rfl
    · simpa using ha
    · have : (2 * a + 1) / 2 = a := by omega
      rwa [this]
  · rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩
    have : (2 * a + if chosenSign k (cantorSet s k) a then 1 else 0) / 2 = a := by
      split_ifs <;> omega
    rwa [this]

/-- Dyadic closed interval `[a / 2^k, (a + 1) / 2^k]`. -/
def dyadicIcc (k a : ℕ) : Set ℝ :=
  Icc ((a : ℝ) / (2 : ℝ) ^ k) (((a : ℝ) + 1) / (2 : ℝ) ^ k)

/-- Level-`k` union of kept closed dyadic intervals. -/
noncomputable def levelSet (s : ℝ) (k : ℕ) : Set ℝ :=
  ⋃ a ∈ cantorSet s k, dyadicIcc k a

/-- The Cantor set `A = ⋂ k, levelSet s k`. -/
noncomputable def cantorA (s : ℝ) : Set ℝ :=
  ⋂ k : ℕ, levelSet s k

lemma dyadicIcc_succ_subset (k b : ℕ) :
    dyadicIcc (k + 1) b ⊆ dyadicIcc k (b / 2) := by
  intro x hx
  rcases hx with ⟨hx1, hx2⟩
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hdiv : 2 * (b / 2) ≤ b ∧ b ≤ 2 * (b / 2) + 1 := by omega
  have hdiv1 : (2 : ℝ) * ((b / 2 : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hdiv.1
  have hdiv2 : (b : ℝ) ≤ (2 : ℝ) * ((b / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv.2
  rw [pow_succ] at hx1 hx2
  constructor
  · have : ((b / 2 : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ (b : ℝ) / ((2 : ℝ) ^ k * 2) := by
      rw [div_le_div_iff₀ h2k (by positivity)]
      linarith [mul_le_mul_of_nonneg_left hdiv1 h2k.le]
    linarith
  · have : ((b : ℝ) + 1) / ((2 : ℝ) ^ k * 2) ≤ (((b / 2 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ k := by
      rw [div_le_div_iff₀ (by positivity) h2k]
      linarith [mul_le_mul_of_nonneg_left hdiv2 h2k.le]
    linarith

lemma levelSet_antitone (s : ℝ) : Antitone (levelSet s) := by
  refine antitone_nat_of_succ_le fun k x hx => ?_
  simp only [levelSet, mem_iUnion] at hx ⊢
  rcases hx with ⟨b, hb, hxb⟩
  exact ⟨b / 2, cantorSet_parent s k hb, dyadicIcc_succ_subset k b hxb⟩

lemma levelSet_isCompact (s : ℝ) (k : ℕ) : IsCompact (levelSet s k) := by
  exact (cantorSet s k).isCompact_biUnion fun a _ => isCompact_Icc

lemma levelSet_isClosed (s : ℝ) (k : ℕ) : IsClosed (levelSet s k) :=
  (levelSet_isCompact s k).isClosed

lemma levelSet_nonempty {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) :
    (levelSet s k).Nonempty := by
  have hcard : 0 < (cantorSet s k).card := by
    rw [cantorSet_card hs0 hs1]; exact levelCard_pos s k
  rcases Finset.card_pos.mp hcard with ⟨a, ha⟩
  refine ⟨(a : ℝ) / (2 : ℝ) ^ k, ?_⟩
  simp only [levelSet, mem_iUnion]
  refine ⟨a, ha, left_mem_Icc.mpr ?_⟩
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_le_div_iff_of_pos_right h2k]
  linarith

lemma cantorA_isClosed (s : ℝ) : IsClosed (cantorA s) :=
  isClosed_iInter (levelSet_isClosed s)

lemma cantorA_measurableSet (s : ℝ) : MeasurableSet (cantorA s) :=
  (cantorA_isClosed s).measurableSet

lemma cantorA_subset_Icc (s : ℝ) : cantorA s ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  have h0 : x ∈ levelSet s 0 := Set.mem_iInter.mp hx 0
  simpa [levelSet, cantorSet, dyadicIcc] using h0

lemma cantorA_isBounded (s : ℝ) : Bornology.IsBounded (cantorA s) :=
  isCompact_Icc.isBounded.subset (cantorA_subset_Icc s)

lemma cantorA_nonempty {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : (cantorA s).Nonempty :=
  IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (levelSet s) (fun k => levelSet_antitone s (Nat.le_succ k))
    (levelSet_nonempty hs0 hs1) (levelSet_isCompact s 0) (levelSet_isClosed s)

/-! ### Part 4: Piecewise-linear CDFs and limit Stieltjes measure -/

/-- Unit linear ramp on `[u, v]` (equal to `0` for `x ≤ u`, `1` for `v ≤ x`). -/
noncomputable def ramp (u v x : ℝ) : ℝ :=
  max 0 (min 1 ((x - u) / (v - u)))

lemma ramp_nonneg (u v x : ℝ) : 0 ≤ ramp u v x := le_max_left _ _

lemma ramp_le_one (u v x : ℝ) : ramp u v x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma ramp_eq_zero_of_le {u v x : ℝ} (huv : u < v) (hx : x ≤ u) : ramp u v x = 0 := by
  have hdiv : (x - u) / (v - u) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [ramp, min_eq_right (hdiv.trans zero_le_one), max_eq_left hdiv]

lemma ramp_eq_one_of_le {u v x : ℝ} (huv : u < v) (hx : v ≤ x) : ramp u v x = 1 := by
  have hdiv : 1 ≤ (x - u) / (v - u) := (one_le_div (by linarith)).mpr (by linarith)
  simp [ramp, min_eq_left hdiv]

lemma ramp_mono {u v : ℝ} (huv : u < v) : Monotone (ramp u v) := by
  intro x y hxy
  unfold ramp
  apply max_le_max_left
  apply min_le_min_left
  exact div_le_div_of_nonneg_right (by linarith) (by linarith)

lemma ramp_continuous (u v : ℝ) : Continuous (ramp u v) := by
  unfold ramp
  fun_prop

/-- Piecewise-linear CDF of the level-`k` uniform measure on `levelSet s k`. -/
noncomputable def cdfLevel (s : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  (1 / (levelCard s k : ℝ)) *
    ∑ a ∈ cantorSet s k, ramp ((a : ℝ) / (2 : ℝ) ^ k) (((a : ℝ) + 1) / (2 : ℝ) ^ k) x

lemma cdfLevel_continuous (s : ℝ) (k : ℕ) : Continuous (cdfLevel s k) := by
  unfold cdfLevel
  exact continuous_const.mul (continuous_finsetSum _ fun a _ => ramp_continuous _ _)

lemma cdfLevel_mono (s : ℝ) (k : ℕ) : Monotone (cdfLevel s k) := by
  intro x y hxy
  unfold cdfLevel
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun a _ => ramp_mono ?_ hxy
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_lt_div_iff_of_pos_right h2k]
  linarith

lemma cdfLevel_eq_zero_of_le {s : ℝ} {k : ℕ} {x : ℝ} (hx : x ≤ 0) :
    cdfLevel s k x = 0 := by
  unfold cdfLevel
  have hsum : ∑ a ∈ cantorSet s k,
      ramp ((a : ℝ) / (2 : ℝ) ^ k) (((a : ℝ) + 1) / (2 : ℝ) ^ k) x = 0 := by
    refine Finset.sum_eq_zero fun a _ => ramp_eq_zero_of_le ?_ ?_
    · have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rw [div_lt_div_iff_of_pos_right h2k]; linarith
    · exact hx.trans (by positivity)
  rw [hsum, mul_zero]

lemma cdfLevel_eq_one_of_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {k : ℕ} {x : ℝ} (hx : 1 ≤ x) :
    cdfLevel s k x = 1 := by
  unfold cdfLevel
  have hsum : ∑ a ∈ cantorSet s k,
      ramp ((a : ℝ) / (2 : ℝ) ^ k) (((a : ℝ) + 1) / (2 : ℝ) ^ k) x = (levelCard s k : ℝ) := by
    have h1 : ∀ a ∈ cantorSet s k,
        ramp ((a : ℝ) / (2 : ℝ) ^ k) (((a : ℝ) + 1) / (2 : ℝ) ^ k) x = 1 := by
      intro a ha
      refine ramp_eq_one_of_le ?_ ?_
      · have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        rw [div_lt_div_iff_of_pos_right h2k]; linarith
      · have ha' : a + 1 ≤ 2 ^ k := cantorSet_subset_lt s k a ha
        have hle1 : ((a : ℝ) + 1) / (2 : ℝ) ^ k ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact_mod_cast ha'
        exact hle1.trans hx
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      cantorSet_card hs0 hs1]
  have hpos : (levelCard s k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (levelCard_pos s k).ne'
  rw [hsum]
  field_simp [hpos]

lemma cdfLevel_dyadic (s : ℝ) (k m : ℕ) :
    cdfLevel s k ((m : ℝ) / (2 : ℝ) ^ k) =
      (((cantorSet s k).filter fun a => a < m).card : ℝ) / (levelCard s k : ℝ) := by
  unfold cdfLevel
  rw [one_div, inv_mul_eq_div]
  congr 1
  have hterm : ∀ a ∈ cantorSet s k,
      ramp ((a : ℝ) / (2 : ℝ) ^ k) (((a : ℝ) + 1) / (2 : ℝ) ^ k) ((m : ℝ) / (2 : ℝ) ^ k) =
        if a < m then 1 else 0 := by
    intro a _
    have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have huv : (a : ℝ) / (2 : ℝ) ^ k < ((a : ℝ) + 1) / (2 : ℝ) ^ k := by
      rw [div_lt_div_iff_of_pos_right h2k]; linarith
    split_ifs with ham
    · refine ramp_eq_one_of_le huv ?_
      rw [div_le_div_iff_of_pos_right h2k]
      exact_mod_cast ham
    · refine ramp_eq_zero_of_le huv ?_
      rw [div_le_div_iff_of_pos_right h2k]
      exact_mod_cast Nat.le_of_not_lt ham
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole]

lemma cdfLevel_succ_dyadic {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k m : ℕ) :
    cdfLevel s (k + 1) ((m : ℝ) / (2 : ℝ) ^ k) = cdfLevel s k ((m : ℝ) / (2 : ℝ) ^ k) := by
  have heq : (m : ℝ) / (2 : ℝ) ^ k = ((2 * m : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1) := by
    push_cast [pow_succ]
    ring
  rw [heq, cdfLevel_dyadic, ← heq, cdfLevel_dyadic]
  rw [cantorSet_succ, cantorStep]
  split_ifs with hstep
  · have hfilt : ((cantorSet s k).biUnion fun a => ({2 * a, 2 * a + 1} : Finset ℕ)).filter
        (fun b => b < 2 * m) =
        ((cantorSet s k).filter fun a => a < m).biUnion fun a => ({2 * a, 2 * a + 1} : Finset ℕ) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, ha, rfl | rfl⟩, hb⟩
        · exact ⟨a, ⟨ha, by omega⟩, Or.inl rfl⟩
        · exact ⟨a, ⟨ha, by omega⟩, Or.inr rfl⟩
      · rintro ⟨a, ⟨ha, ham⟩, rfl | rfl⟩
        · exact ⟨⟨a, ha, Or.inl rfl⟩, by omega⟩
        · exact ⟨⟨a, ha, Or.inr rfl⟩, by omega⟩
    rw [hfilt]
    have hdisj : Set.PairwiseDisjoint (((cantorSet s k).filter fun a => a < m) : Set ℕ)
        (fun a => ({2 * a, 2 * a + 1} : Finset ℕ)) := by
      intro a _ b _ hab
      change Disjoint ({2 * a, 2 * a + 1} : Finset ℕ) ({2 * b, 2 * b + 1} : Finset ℕ)
      rw [Finset.disjoint_left]
      intro x hxa hxb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxb
      omega
    rw [Finset.card_biUnion hdisj]
    have hpair : ∀ a ∈ (cantorSet s k).filter (fun a => a < m),
        ({2 * a, 2 * a + 1} : Finset ℕ).card = 2 := by
      intro a _; rw [Finset.card_pair]; omega
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, levelCard, levelCard, hstep,
      pow_succ]
    push_cast
    have hne : (2 : ℝ) ^ levelExp s k ≠ 0 := by positivity
    field_simp [hne]
  · have hstep0 : levelExp s (k + 1) = levelExp s k :=
      (levelExp_step hs0 hs1 k).resolve_right hstep
    have hfilt : ((cantorSet s k).image
        (fun a => 2 * a + if chosenSign k (cantorSet s k) a then 1 else 0)).filter
        (fun b => b < 2 * m) =
        ((cantorSet s k).filter fun a => a < m).image
          (fun a => 2 * a + if chosenSign k (cantorSet s k) a then 1 else 0) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hb⟩
        refine ⟨a, ⟨ha, ?_⟩, rfl⟩
        split_ifs at hb <;> omega
      · rintro ⟨a, ⟨ha, ham⟩, rfl⟩
        refine ⟨⟨a, ha, rfl⟩, ?_⟩
        split_ifs <;> omega
    rw [hfilt]
    have hinj : Set.InjOn (fun a => 2 * a + if chosenSign k (cantorSet s k) a then 1 else 0)
        (((cantorSet s k).filter fun a => a < m) : Set ℕ) := by
      intro a _ b _ hab
      dsimp only at hab
      split_ifs at hab <;> omega
    rw [Finset.card_image_of_injOn hinj, levelCard, levelCard, hstep0]

lemma cdfLevel_dyadic_const {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k m : ℕ) :
    ∀ n ≥ k, cdfLevel s n ((m : ℝ) / (2 : ℝ) ^ k) = cdfLevel s k ((m : ℝ) / (2 : ℝ) ^ k) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hkn ih =>
      have hrewrite : (m : ℝ) / (2 : ℝ) ^ k = ((m * 2 ^ (n - k) : ℕ) : ℝ) / (2 : ℝ) ^ n := by
        push_cast
        have : (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ (n - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkn]
        rw [this]
        have h1 : (2 : ℝ) ^ k ≠ 0 := by positivity
        have h2 : (2 : ℝ) ^ (n - k) ≠ 0 := by positivity
        field_simp [h1, h2]
      rw [hrewrite, cdfLevel_succ_dyadic hs0 hs1, ← hrewrite, ih]

lemma abs_cdfLevel_succ_sub_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) (x : ℝ) :
    |cdfLevel s (k + 1) x - cdfLevel s k x| ≤ 1 / (levelCard s k : ℝ) := by
  by_cases hx0 : x ≤ 0
  · rw [cdfLevel_eq_zero_of_le hx0, cdfLevel_eq_zero_of_le hx0, sub_self, abs_zero]
    positivity
  push Not at hx0
  by_cases hx1 : 1 ≤ x
  · rw [cdfLevel_eq_one_of_le hs0 hs1 hx1, cdfLevel_eq_one_of_le hs0 hs1 hx1, sub_self, abs_zero]
    positivity
  push Not at hx1
  set m : ℕ := Nat.floor (x * (2 : ℝ) ^ k)
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hm_lo : (m : ℝ) / (2 : ℝ) ^ k ≤ x := by
    rw [div_le_iff₀ h2k]
    exact Nat.floor_le (by positivity)
  have hm_hi : x ≤ ((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
    rw [le_div_iff₀ h2k]
    have := (Nat.lt_floor_add_one (x * (2 : ℝ) ^ k)).le
    push_cast
    linarith
  have hk_lo : cdfLevel s k ((m : ℝ) / (2 : ℝ) ^ k) ≤ cdfLevel s k x := cdfLevel_mono s k hm_lo
  have hk_hi : cdfLevel s k x ≤ cdfLevel s k (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) :=
    cdfLevel_mono s k hm_hi
  have hk1_lo : cdfLevel s k ((m : ℝ) / (2 : ℝ) ^ k) ≤ cdfLevel s (k + 1) x := by
    rw [← cdfLevel_succ_dyadic hs0 hs1 k m]; exact cdfLevel_mono s (k + 1) hm_lo
  have hk1_hi : cdfLevel s (k + 1) x ≤ cdfLevel s k (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) := by
    rw [← cdfLevel_succ_dyadic hs0 hs1 k (m + 1)]; exact cdfLevel_mono s (k + 1) hm_hi
  have hdiff : cdfLevel s k (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) -
      cdfLevel s k ((m : ℝ) / (2 : ℝ) ^ k) ≤ 1 / (levelCard s k : ℝ) := by
    rw [cdfLevel_dyadic, cdfLevel_dyadic, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hsub : ((cantorSet s k).filter fun a => a < m + 1) ⊆
        insert m ((cantorSet s k).filter fun a => a < m) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_insert] at ha ⊢
      by_cases ham : a = m
      · exact Or.inl ham
      · exact Or.inr ⟨ha.1, by omega⟩
    have hcard : ((cantorSet s k).filter fun a => a < m + 1).card ≤
        ((cantorSet s k).filter fun a => a < m).card + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have hcardR : (((cantorSet s k).filter fun a => a < m + 1).card : ℝ) ≤
        (((cantorSet s k).filter fun a => a < m).card : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  rw [abs_le]
  constructor <;> linarith

lemma cdfLevel_cauchy_geom {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) (x : ℝ) :
    dist (cdfLevel s k x) (cdfLevel s (k + 1) x) ≤ 2 * ((2 : ℝ) ^ (-s)) ^ k := by
  rw [Real.dist_eq, abs_sub_comm]
  refine (abs_cdfLevel_succ_sub_le hs0 hs1 k x).trans ?_
  have hcard : (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * s) < (levelCard s k : ℝ) :=
    half_rpow_lt_levelCard_real hs0.le k
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * s) := by positivity
  have hinv : 1 / (levelCard s k : ℝ) ≤ 1 / ((1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * s)) :=
    one_div_le_one_div_of_le hpos hcard.le
  refine hinv.trans (le_of_eq ?_)
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) k, ← Real.rpow_mul (by norm_num)]
  rw [show -s * (k : ℝ) = -((k : ℝ) * s) by ring, Real.rpow_neg (by norm_num)]
  field_simp

/-- Uniform limit CDF `F(x) = lim_{k → ∞} cdfLevel s k x`. -/
noncomputable def cdfLim (s : ℝ) (x : ℝ) : ℝ :=
  limUnder atTop fun k => cdfLevel s k x

lemma tendsto_cdfLevel {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (x : ℝ) :
    Tendsto (fun k => cdfLevel s k x) atTop (𝓝 (cdfLim s x)) := by
  have hr : (2 : ℝ) ^ (-s) < 1 := by
    have : (2 : ℝ) ^ (-s) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    simpa using this
  have hcauchy : CauchySeq (fun k => cdfLevel s k x) :=
    cauchySeq_of_le_geometric ((2 : ℝ) ^ (-s)) 2 hr (fun k => cdfLevel_cauchy_geom hs0 hs1 k x)
  exact hcauchy.tendsto_limUnder

lemma tendstoUniformly_cdfLevel {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    TendstoUniformly (fun k => cdfLevel s k) (cdfLim s) atTop := by
  set r : ℝ := (2 : ℝ) ^ (-s)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have : (2 : ℝ) ^ (-s) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    simpa [r] using this
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hgeom : Tendsto (fun N : ℕ => 2 * r ^ N / (1 - r)) atTop (𝓝 0) := by
    have h1 := tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1
    simpa using ((tendsto_const_nhds (x := (2 : ℝ))).mul h1).div_const (1 - r)
  rcases (hgeom.eventually (gt_mem_nhds hε)).exists_forall_of_atTop with ⟨N, hN⟩
  filter_upwards [Filter.eventually_ge_atTop N] with n hn x
  have hdist : dist (cdfLevel s n x) (cdfLim s x) ≤ 2 * r ^ n / (1 - r) :=
    dist_le_of_le_geometric_of_tendsto r 2 hr1
      (fun k => cdfLevel_cauchy_geom hs0 hs1 k x) (tendsto_cdfLevel hs0 hs1 x) n
  rw [dist_comm]
  exact lt_of_le_of_lt hdist (hN n hn)

lemma cdfLim_continuous {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : Continuous (cdfLim s) :=
  (tendstoUniformly_cdfLevel hs0 hs1).continuous (Eventually.of_forall (cdfLevel_continuous s)).frequently

lemma cdfLim_mono {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : Monotone (cdfLim s) := by
  intro x y hxy
  exact le_of_tendsto_of_tendsto (tendsto_cdfLevel hs0 hs1 x) (tendsto_cdfLevel hs0 hs1 y)
    (Eventually.of_forall fun k => cdfLevel_mono s k hxy)

lemma cdfLim_eq_zero_of_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {x : ℝ} (hx : x ≤ 0) :
    cdfLim s x = 0 := by
  exact tendsto_nhds_unique (tendsto_cdfLevel hs0 hs1 x)
    (by simp [cdfLevel_eq_zero_of_le hx])

lemma cdfLim_eq_one_of_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {x : ℝ} (hx : 1 ≤ x) :
    cdfLim s x = 1 := by
  exact tendsto_nhds_unique (tendsto_cdfLevel hs0 hs1 x)
    (by simp [cdfLevel_eq_one_of_le hs0 hs1 hx])

lemma cdfLim_dyadic {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k m : ℕ) :
    cdfLim s ((m : ℝ) / (2 : ℝ) ^ k) = cdfLevel s k ((m : ℝ) / (2 : ℝ) ^ k) := by
  refine tendsto_nhds_unique (tendsto_cdfLevel hs0 hs1 _) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop k] with n hn
  exact (cdfLevel_dyadic_const hs0 hs1 k m n hn).symm

/-- Stieltjes function associated to `cdfLim s`. -/
noncomputable def stieltjesLim {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : StieltjesFunction ℝ where
  toFun := cdfLim s
  mono' := cdfLim_mono hs0 hs1
  right_continuous' := fun _ => (cdfLim_continuous hs0 hs1).continuousAt.continuousWithinAt

/-- Borel probability measure supported on `cantorA s`. -/
noncomputable def cantorMeasure {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : Measure ℝ :=
  (stieltjesLim hs0 hs1).measure

lemma cantorMeasure_isProb {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    IsProbabilityMeasure (cantorMeasure hs0 hs1) := by
  constructor
  have hbot : Tendsto (stieltjesLim hs0 hs1) atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_le_atBot (0 : ℝ)] with x hx
    exact (cdfLim_eq_zero_of_le hs0 hs1 hx).symm
  have htop : Tendsto (stieltjesLim hs0 hs1) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact (cdfLim_eq_one_of_le hs0 hs1 hx).symm
  rw [cantorMeasure, (stieltjesLim hs0 hs1).measure_univ hbot htop]
  simp

lemma cantorMeasure_Icc {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (u v : ℝ) :
    cantorMeasure hs0 hs1 (Icc u v) = ENNReal.ofReal (cdfLim s v - cdfLim s u) := by
  rw [cantorMeasure, StieltjesFunction.measure_Icc]
  have hcoe : (stieltjesLim hs0 hs1 : ℝ → ℝ) = cdfLim s := rfl
  rw [hcoe]
  have hleft : Function.leftLim (cdfLim s) u = cdfLim s u :=
    ((cdfLim_continuous hs0 hs1).continuousAt.continuousWithinAt (s := Iic u)).leftLim_eq
  rw [hleft]

lemma cantorMeasure_Ioc {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (u v : ℝ) :
    cantorMeasure hs0 hs1 (Ioc u v) = ENNReal.ofReal (cdfLim s v - cdfLim s u) := by
  rw [cantorMeasure, StieltjesFunction.measure_Ioc]
  rfl

lemma cantorMeasure_dyadic {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k a : ℕ) :
    cantorMeasure hs0 hs1 (dyadicIcc k a) =
      if a ∈ cantorSet s k then ENNReal.ofReal (1 / (levelCard s k : ℝ)) else 0 := by
  rw [dyadicIcc, cantorMeasure_Icc hs0 hs1]
  have h1 : ((a : ℝ) + 1) / (2 : ℝ) ^ k = ((a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k := by push_cast; rfl
  rw [h1, cdfLim_dyadic hs0 hs1, cdfLim_dyadic hs0 hs1, cdfLevel_dyadic, cdfLevel_dyadic, ← sub_div]
  split_ifs with ha
  · have hfilt : ((cantorSet s k).filter fun x => x < a + 1) =
        insert a ((cantorSet s k).filter fun x => x < a) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hlt⟩
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr ⟨hx, by omega⟩
      · rintro (rfl | ⟨hx, hlt⟩)
        · exact ⟨ha, by omega⟩
        · exact ⟨hx, by omega⟩
    have hnot : a ∉ (cantorSet s k).filter fun x => x < a := by simp
    rw [hfilt, Finset.card_insert_of_notMem hnot]
    push_cast
    ring_nf
  · have hfilt : ((cantorSet s k).filter fun x => x < a + 1) =
        (cantorSet s k).filter fun x => x < a := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hlt⟩
        refine ⟨hx, ?_⟩
        by_contra hge
        have hxa : x = a := by omega
        subst hxa
        exact ha hx
      · rintro ⟨hx, hlt⟩
        exact ⟨hx, by omega⟩
    rw [hfilt, sub_self, zero_div, ENNReal.ofReal_zero]

lemma cantorMeasure_support_subset {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (cantorMeasure hs0 hs1).support ⊆ cantorA s := by
  intro x hx
  rw [cantorA, mem_iInter]
  intro k
  by_contra hnot
  have hopen : IsOpen (levelSet s k)ᶜ := (levelSet_isClosed s k).isOpen_compl
  rcases Metric.isOpen_iff.mp hopen x hnot with ⟨δ, hδ, hball⟩
  have hconst : ∀ n ≥ k, cdfLevel s n (x + δ / 2) = cdfLevel s n (x - δ / 2) := by
    intro n hn
    unfold cdfLevel
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have hdisj : Disjoint (dyadicIcc n a) (Metric.ball x δ) := by
      rw [Set.disjoint_left]
      intro y hy1 hy2
      have hyn : y ∈ levelSet s n := Set.mem_iUnion₂.mpr ⟨a, ha, hy1⟩
      exact hball hy2 (levelSet_antitone s hn hyn)
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have huv : (a : ℝ) / (2 : ℝ) ^ n < ((a : ℝ) + 1) / (2 : ℝ) ^ n := by
      rw [div_lt_div_iff_of_pos_right h2n]; linarith
    by_cases hlt : ((a : ℝ) + 1) / (2 : ℝ) ^ n ≤ x - δ / 2
    · rw [ramp_eq_one_of_le huv (by linarith), ramp_eq_one_of_le huv hlt]
    · push Not at hlt
      have hge : x + δ / 2 ≤ (a : ℝ) / (2 : ℝ) ^ n := by
        by_contra hlt2
        push Not at hlt2
        have hmid : max (x - δ / 2) ((a : ℝ) / (2 : ℝ) ^ n) ∈
            dyadicIcc n a ∩ Metric.ball x δ := by
          refine ⟨⟨le_max_right _ _, max_le hlt.le huv.le⟩, ?_⟩
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          constructor
          · linarith [le_max_left (x - δ / 2) ((a : ℝ) / (2 : ℝ) ^ n)]
          · have : max (x - δ / 2) ((a : ℝ) / (2 : ℝ) ^ n) < x + δ / 2 :=
              max_lt (by linarith) hlt2
            linarith
        exact Set.disjoint_left.mp hdisj hmid.1 hmid.2
      rw [ramp_eq_zero_of_le huv hge, ramp_eq_zero_of_le huv (by linarith)]
  have hlim_eq : cdfLim s (x + δ / 2) = cdfLim s (x - δ / 2) := by
    refine tendsto_nhds_unique (tendsto_cdfLevel hs0 hs1 (x + δ / 2)) ?_
    refine (tendsto_cdfLevel hs0 hs1 (x - δ / 2)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k] with n hn
    exact (hconst n hn).symm
  have hmeas0 : cantorMeasure hs0 hs1 (Metric.ball x (δ / 2)) = 0 := by
    refine le_antisymm ?_ zero_le
    calc cantorMeasure hs0 hs1 (Metric.ball x (δ / 2))
        ≤ cantorMeasure hs0 hs1 (Icc (x - δ / 2) (x + δ / 2)) := by
            refine measure_mono fun y hy => ?_
            rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
            exact ⟨by linarith, by linarith⟩
      _ = ENNReal.ofReal (cdfLim s (x + δ / 2) - cdfLim s (x - δ / 2)) :=
            cantorMeasure_Icc hs0 hs1 _ _
      _ = 0 := by rw [hlim_eq, sub_self, ENNReal.ofReal_zero]
  rw [Measure.mem_support_iff] at hx
  have hmem : Metric.ball x (δ / 2) ∈ 𝓝 x := Metric.ball_mem_nhds x (by linarith)
  have hfreq := hx.and_eventually
    (Filter.eventually_smallSets.mpr ⟨Metric.ball x (δ / 2), hmem, fun u hu => hu⟩)
  rcases hfreq.exists with ⟨u, hu_pos, hu_sub⟩
  have : cantorMeasure hs0 hs1 u = 0 := measure_mono_null hu_sub hmeas0
  exact hu_pos.ne' this

end MO371960

/-! ### Part 5: Dyadic scales, Mass Distribution, Hausdorff & Minkowski Dimension, and Fourier Upper Bound -/

namespace MO371960

lemma exists_dyadic_scale {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ k : ℕ, (1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ r ∧ r < (1 : ℝ) / (2 : ℝ) ^ k := by
  have hex : ∃ n : ℕ, (1 : ℝ) / (2 : ℝ) ^ n ≤ r := by
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / r)
    refine ⟨n, ?_⟩
    have hpow : (n : ℝ) < (2 : ℝ) ^ n := by
      have := Nat.lt_two_pow_self (n := n)
      exact_mod_cast this
    have h1 : 1 / r < (2 : ℝ) ^ n := hn.trans hpow
    rw [div_lt_iff₀ hr0] at h1
    rw [div_le_iff₀ (by positivity)]
    linarith
  classical
  let m := Nat.find hex
  have hm : (1 : ℝ) / (2 : ℝ) ^ m ≤ r := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra h0
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos h0
    rw [hm0, pow_zero, div_one] at hm
    linarith
  refine ⟨m - 1, ?_, ?_⟩
  · have hsucc : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
    rwa [hsucc]
  · have hlt : m - 1 < m := Nat.sub_lt hm_pos Nat.one_pos
    exact not_le.mp (Nat.find_min hex hlt)

lemma cdfLim_dyadic_step_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k m : ℕ) :
    cdfLim s (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) - cdfLim s ((m : ℝ) / (2 : ℝ) ^ k) ≤
      1 / (levelCard s k : ℝ) := by
  rw [cdfLim_dyadic hs0 hs1, cdfLim_dyadic hs0 hs1, cdfLevel_dyadic, cdfLevel_dyadic, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub : ((cantorSet s k).filter fun a => a < m + 1) ⊆
      insert m ((cantorSet s k).filter fun a => a < m) := by
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_insert] at ha ⊢
    by_cases ham : a = m
    · exact Or.inl ham
    · exact Or.inr ⟨ha.1, by omega⟩
  have hcard : ((cantorSet s k).filter fun a => a < m + 1).card ≤
      ((cantorSet s k).filter fun a => a < m).card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hcardR : (((cantorSet s k).filter fun a => a < m + 1).card : ℝ) ≤
      (((cantorSet s k).filter fun a => a < m).card : ℝ) + 1 := by exact_mod_cast hcard
  linarith

/-- Mass distribution upper bound on closed intervals of length `< 1`. -/
lemma cantorMeasure_Icc_le_rpow {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {u v : ℝ} (huv : u ≤ v) (hlen : v - u < 1) :
    cantorMeasure hs0 hs1 (Icc u v) ≤ ENNReal.ofReal (8 * (v - u) ^ s) := by
  rw [cantorMeasure_Icc hs0 hs1]
  refine ENNReal.ofReal_le_ofReal ?_
  by_cases heq : u = v
  · subst heq
    simp only [sub_self]
    positivity
  have hpos : 0 < v - u := sub_pos.mpr (lt_of_le_of_ne huv heq)
  -- Clamp endpoints to [0, 1] without decreasing cdfLim v - cdfLim u
  set u' : ℝ := max 0 u
  set v' : ℝ := min 1 v
  have hclamp : cdfLim s v - cdfLim s u ≤ cdfLim s v' - cdfLim s u' := by
    have hu_eq : cdfLim s u' = cdfLim s u := by
      by_cases hu0 : u ≤ 0
      · simp [u', max_eq_left hu0, cdfLim_eq_zero_of_le hs0 hs1 hu0,
          cdfLim_eq_zero_of_le hs0 hs1 le_rfl]
      · push Not at hu0
        simp [u', max_eq_right hu0.le]
    have hv_eq : cdfLim s v' = cdfLim s v := by
      by_cases hv1 : 1 ≤ v
      · simp [v', min_eq_left hv1, cdfLim_eq_one_of_le hs0 hs1 hv1,
          cdfLim_eq_one_of_le hs0 hs1 le_rfl]
      · push Not at hv1
        simp [v', min_eq_right hv1.le]
    rw [hu_eq, hv_eq]
  refine hclamp.trans ?_
  by_cases hord : v' ≤ u'
  · have hle0 : cdfLim s v' - cdfLim s u' ≤ 0 :=
      sub_nonpos.mpr (cdfLim_mono hs0 hs1 hord)
    exact hle0.trans (by positivity)
  push Not at hord
  obtain ⟨k, hlo, hhi⟩ := exists_dyadic_scale hpos hlen
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hu'0 : 0 ≤ u' := le_max_left _ _
  set m : ℕ := Nat.floor (u' * (2 : ℝ) ^ k)
  have hm_lo : (m : ℝ) / (2 : ℝ) ^ k ≤ u' := by
    rw [div_le_iff₀ h2k]
    exact Nat.floor_le (by positivity)
  have hv'_sub_u' : v' - u' ≤ v - u := by
    have : v' ≤ v := min_le_right _ _
    have : u ≤ u' := le_max_right _ _
    linarith
  have hm_hi : v' ≤ ((m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
    have h1 : u' * (2 : ℝ) ^ k < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (v' - u') * (2 : ℝ) ^ k < 1 := by
      have := mul_lt_mul_of_pos_right (lt_of_le_of_lt hv'_sub_u' hhi) h2k
      rwa [one_div, inv_mul_cancel₀ h2k.ne'] at this
    rw [le_div_iff₀ h2k]
    push_cast
    linarith
  have hstep_bound : cdfLim s v' - cdfLim s u' ≤ 2 / (levelCard s k : ℝ) := by
    have hmono1 : cdfLim s ((m : ℝ) / (2 : ℝ) ^ k) ≤ cdfLim s u' := cdfLim_mono hs0 hs1 hm_lo
    have hmono2 : cdfLim s v' ≤ cdfLim s (((m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ k) :=
      cdfLim_mono hs0 hs1 hm_hi
    have hs1' := cdfLim_dyadic_step_le hs0 hs1 k m
    have hs2' : cdfLim s (((m + 2 : ℕ) : ℝ) / (2 : ℝ) ^ k) -
        cdfLim s (((m + 1 : ℕ) : ℝ) / (2 : ℝ) ^ k) ≤ 1 / (levelCard s k : ℝ) := by
      simpa [Nat.add_assoc] using cdfLim_dyadic_step_le hs0 hs1 k (m + 1)
    have h2div : 1 / (levelCard s k : ℝ) + 1 / (levelCard s k : ℝ) = 2 / (levelCard s k : ℝ) := by
      ring
    linarith
  refine hstep_bound.trans ?_
  have hcard : (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * s) < (levelCard s k : ℝ) :=
    half_rpow_lt_levelCard_real hs0.le k
  have hpos_card : (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * s) := by positivity
  have h1 : 2 / (levelCard s k : ℝ) ≤ 4 / (2 : ℝ) ^ ((k : ℝ) * s) := by
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (levelCard_pos s k)) (by positivity)]
    linarith
  have h2s : (2 : ℝ) ^ s ≤ 2 := by
    calc (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1.le
      _ = 2 := Real.rpow_one 2
  have h2 : 4 / (2 : ℝ) ^ ((k : ℝ) * s) ≤ 8 * ((1 : ℝ) / (2 : ℝ) ^ (k + 1)) ^ s := by
    rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) (k + 1),
      ← Real.rpow_mul (by norm_num)]
    have hexp : ((k + 1 : ℕ) : ℝ) * s = (k : ℝ) * s + s := by push_cast; ring
    rw [hexp, Real.rpow_add (by norm_num), mul_inv, div_eq_mul_inv]
    have hpos_r : 0 < ((2 : ℝ) ^ ((k : ℝ) * s))⁻¹ := by positivity
    have h4 : 4 ≤ 8 * ((2 : ℝ) ^ s)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    calc 4 * ((2 : ℝ) ^ ((k : ℝ) * s))⁻¹
        ≤ (8 * ((2 : ℝ) ^ s)⁻¹) * ((2 : ℝ) ^ ((k : ℝ) * s))⁻¹ :=
            mul_le_mul_of_nonneg_right h4 hpos_r.le
      _ = 8 * (((2 : ℝ) ^ ((k : ℝ) * s))⁻¹ * ((2 : ℝ) ^ s)⁻¹) := by ring
  have h3 : 8 * ((1 : ℝ) / (2 : ℝ) ^ (k + 1)) ^ s ≤ 8 * (v - u) ^ s := by
    gcongr
  exact (h1.trans h2).trans h3

/-- Mass distribution bound for arbitrary sets of small diameter (`ediam B ≤ 1/2`). -/
lemma cantorMeasure_le_of_ediam {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {B : Set ℝ} (hd : Metric.ediam B ≤ ENNReal.ofReal (1 / 2)) :
    ((1 / 8 : ℝ≥0∞) • cantorMeasure hs0 hs1) B ≤ Metric.ediam B ^ s := by
  by_cases hempty : B = ∅
  · subst hempty; simp
  have hne : B.Nonempty := Set.nonempty_iff_ne_empty.mpr hempty
  have hne_top : Metric.ediam B ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd
  set d : ℝ := (Metric.ediam B).toReal
  have hd_nonneg : 0 ≤ d := ENNReal.toReal_nonneg
  have hd_le_half : d ≤ 1 / 2 := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hd
    rwa [ENNReal.toReal_ofReal (by norm_num)] at this
  rcases hne with ⟨x0, hx0⟩
  have hbdd_above : BddAbove B := by
    refine ⟨x0 + d, fun y hy => ?_⟩
    have hdist : dist y x0 ≤ d := by
      simpa [edist_dist, ENNReal.toReal_ofReal dist_nonneg, d] using
        ENNReal.toReal_mono hne_top (Metric.edist_le_ediam_of_mem hy hx0)
    rw [Real.dist_eq] at hdist
    linarith [(abs_le.mp hdist).2]
  have hbdd_below : BddBelow B := by
    refine ⟨x0 - d, fun y hy => ?_⟩
    have hdist : dist y x0 ≤ d := by
      simpa [edist_dist, ENNReal.toReal_ofReal dist_nonneg, d] using
        ENNReal.toReal_mono hne_top (Metric.edist_le_ediam_of_mem hy hx0)
    rw [Real.dist_eq] at hdist
    linarith [(abs_le.mp hdist).1]
  set u : ℝ := sInf B
  set v : ℝ := sSup B
  have hsub : B ⊆ Icc u v := fun y hy => ⟨csInf_le hbdd_below hy, le_csSup hbdd_above hy⟩
  have huv : u ≤ v := (csInf_le hbdd_below hx0).trans (le_csSup hbdd_above hx0)
  have hv_sub_u : v - u ≤ d := by
    have h1 : ∀ y ∈ B, ∀ z ∈ B, y - z ≤ d := by
      intro y hy z hz
      have hdist : dist y z ≤ d := by
        simpa [edist_dist, ENNReal.toReal_ofReal dist_nonneg, d] using
          ENNReal.toReal_mono hne_top (Metric.edist_le_ediam_of_mem hy hz)
      rw [Real.dist_eq] at hdist
      exact (abs_le.mp hdist).2
    have h2 : ∀ z ∈ B, v - z ≤ d := by
      intro z hz
      have : v ≤ z + d := csSup_le ⟨x0, hx0⟩ fun y hy => by linarith [h1 y hy z hz]
      linarith
    have h3 : v - d ≤ u := le_csInf ⟨x0, hx0⟩ fun z hz => by linarith [h2 z hz]
    linarith
  have hmeas_le : cantorMeasure hs0 hs1 B ≤ ENNReal.ofReal (8 * d ^ s) := by
    calc cantorMeasure hs0 hs1 B
        ≤ cantorMeasure hs0 hs1 (Icc u v) := measure_mono hsub
      _ ≤ ENNReal.ofReal (8 * (v - u) ^ s) :=
            cantorMeasure_Icc_le_rpow hs0 hs1 huv (by linarith)
      _ ≤ ENNReal.ofReal (8 * d ^ s) := by
            refine ENNReal.ofReal_le_ofReal ?_
            gcongr
  have hsmul : ((1 / 8 : ℝ≥0∞) • cantorMeasure hs0 hs1) B =
      (1 / 8 : ℝ≥0∞) * cantorMeasure hs0 hs1 B := rfl
  rw [hsmul]
  have h8 : (1 / 8 : ℝ≥0∞) * ENNReal.ofReal (8 * d ^ s) = ENNReal.ofReal (d ^ s) := by
    rw [ENNReal.ofReal_mul (by norm_num), ← mul_assoc]
    have h18 : (1 / 8 : ℝ≥0∞) * ENNReal.ofReal 8 = 1 := by
      rw [show (ENNReal.ofReal 8 : ℝ≥0∞) = 8 by norm_num]
      rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    rw [h18, one_mul]
  calc (1 / 8 : ℝ≥0∞) * cantorMeasure hs0 hs1 B
      ≤ (1 / 8 : ℝ≥0∞) * ENNReal.ofReal (8 * d ^ s) := by gcongr
    _ = ENNReal.ofReal (d ^ s) := h8
    _ = Metric.ediam B ^ s := by
          rw [← ENNReal.ofReal_toReal hne_top, ← ENNReal.ofReal_rpow_of_nonneg hd_nonneg hs0.le]

/-- Exact Hausdorff dimension of `cantorA s`: `dimH (cantorA s) = ENNReal.ofReal s`. -/
theorem cantorA_dimH {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    dimH (cantorA s) = ENNReal.ofReal s := by
  have hprob : IsProbabilityMeasure (cantorMeasure hs0 hs1) := cantorMeasure_isProb hs0 hs1
  have hle_meas : (1 / 8 : ℝ≥0∞) • cantorMeasure hs0 hs1 ≤ μH[s] := by
    rw [Measure.hausdorffMeasure]
    exact Measure.le_mkMetric (fun r => r ^ s) ((1 / 8 : ℝ≥0∞) • cantorMeasure hs0 hs1)
      (ENNReal.ofReal (1 / 2)) (ENNReal.ofReal_pos.mpr (by norm_num))
      (fun B hB => cantorMeasure_le_of_ediam hs0 hs1 hB)
  have hmeas_A : cantorMeasure hs0 hs1 (cantorA s) = 1 := by
    have hcompl : cantorMeasure hs0 hs1 (cantorA s)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr (cantorMeasure_support_subset hs0 hs1))
        Measure.measure_compl_support
    have h1 := measure_add_measure_compl (μ := cantorMeasure hs0 hs1) (cantorA_measurableSet s)
    rw [hcompl, add_zero, measure_univ] at h1
    exact h1
  have hH_ne_zero : μH[s] (cantorA s) ≠ 0 := by
    intro h0
    have hle := hle_meas (cantorA s)
    change (1 / 8 : ℝ≥0∞) * cantorMeasure hs0 hs1 (cantorA s) ≤ μH[s] (cantorA s) at hle
    rw [hmeas_A, mul_one, h0] at hle
    have hpos : (0 : ℝ≥0∞) < 1 / 8 := by simp
    exact not_lt_of_ge hle hpos
  have hH_le_one : μH[s] (cantorA s) ≤ 1 := by
    rw [Measure.hausdorffMeasure]
    have hrad : Tendsto (fun k : ℕ => ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ k)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.continuous_ofReal.tendsto 0 |>.comp ?_
      simpa [one_div, inv_pow] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hcov := Measure.mkMetric_le_liminf_tsum (X := ℝ)
      (s := cantorA s) (r := fun k : ℕ => ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ k)) hrad
      (ι := fun k => {a : ℕ // a ∈ cantorSet s k})
      (t := fun k a => dyadicIcc k a.1)
      (Eventually.of_forall fun k a => by
        rw [dyadicIcc, Real.ediam_Icc]
        have : ((a.1 : ℝ) + 1) / (2 : ℝ) ^ k - (a.1 : ℝ) / (2 : ℝ) ^ k = (1 : ℝ) / (2 : ℝ) ^ k := by
          ring
        rw [this])
      (Eventually.of_forall fun k x hx => by
        have hxk := Set.mem_iInter.mp hx k
        simp only [levelSet, mem_iUnion] at hxk ⊢
        rcases hxk with ⟨a, ha, hxa⟩
        exact ⟨⟨a, ha⟩, hxa⟩)
      (fun r => r ^ s)
    refine hcov.trans ?_
    have hterm_le : ∀ k : ℕ,
        (∑' a : {a : ℕ // a ∈ cantorSet s k}, (Metric.ediam (dyadicIcc k a.1)) ^ s) ≤ 1 := by
      intro k
      rw [tsum_fintype]
      have hed : ∀ a : {a : ℕ // a ∈ cantorSet s k},
          (Metric.ediam (dyadicIcc k a.1)) ^ s = ENNReal.ofReal (((1 : ℝ) / (2 : ℝ) ^ k) ^ s) := by
        intro a
        rw [dyadicIcc, Real.ediam_Icc,
          show ((a.1 : ℝ) + 1) / (2 : ℝ) ^ k - (a.1 : ℝ) / (2 : ℝ) ^ k = (1 : ℝ) / (2 : ℝ) ^ k by ring,
          ← ENNReal.ofReal_rpow_of_nonneg (by positivity) hs0.le]
      simp only [hed, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        cantorSet_card hs0 hs1, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ((1 : ℝ) / (2 : ℝ) ^ k) ^ s = ((2 : ℝ) ^ ((k : ℝ) * s))⁻¹ := by
        rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul (by norm_num)]
      rw [h1, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact levelCard_real_le hs0.le k
    exact Filter.liminf_le_of_le (by isBoundedDefault) fun b hb =>
      let ⟨k, hk1, hk2⟩ := (hb.and (Eventually.of_forall hterm_le)).exists
      hk1.trans hk2
  have hH_ne_top : μH[s] (cantorA s) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hH_le_one
  let sNN : NNReal := ⟨s, hs0.le⟩
  have hsNN_eq : (sNN : ℝ) = s := rfl
  have hsNN_enn : (sNN : ℝ≥0∞) = ENNReal.ofReal s := (ENNReal.ofReal_eq_coe_nnreal hs0.le).symm
  have hge : (sNN : ℝ≥0∞) ≤ dimH (cantorA s) :=
    le_dimH_of_hausdorffMeasure_ne_zero (by simpa [hsNN_eq] using hH_ne_zero)
  have hle : dimH (cantorA s) ≤ (sNN : ℝ≥0∞) :=
    dimH_le_of_hausdorffMeasure_ne_top (by simpa [hsNN_eq] using hH_ne_top)
  rw [← hsNN_enn]
  exact le_antisymm hle hge

/-- Upper bound on the Lebesgue measure of `Metric.thickening r (cantorA s)`. -/
lemma volume_thickening_cantorA_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    volume (Metric.thickening r (cantorA s)) ≤ ENNReal.ofReal (4 * r ^ (1 - s)) := by
  obtain ⟨k, hlo, hhi⟩ := exists_dyadic_scale hr0 (by linarith)
  have hsub : Metric.thickening r (cantorA s) ⊆
      ⋃ a ∈ cantorSet s k, Ioo ((a : ℝ) / (2 : ℝ) ^ k - r) (((a : ℝ) + 1) / (2 : ℝ) ^ k + r) := by
    intro x hx
    rw [Metric.mem_thickening_iff] at hx
    rcases hx with ⟨y, hyA, hxy⟩
    have hyk : y ∈ levelSet s k := Set.mem_iInter.mp hyA k
    simp only [levelSet, mem_iUnion] at hyk ⊢
    rcases hyk with ⟨a, ha, hya1, hya2⟩
    refine ⟨a, ha, ?_, ?_⟩
    · rw [Real.dist_eq, abs_lt] at hxy; linarith
    · rw [Real.dist_eq, abs_lt] at hxy; linarith
  have h1 : volume (Metric.thickening r (cantorA s)) ≤
      ∑ a ∈ cantorSet s k, volume (Ioo ((a : ℝ) / (2 : ℝ) ^ k - r) (((a : ℝ) + 1) / (2 : ℝ) ^ k + r)) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  have hterm : ∀ a ∈ cantorSet s k,
      volume (Ioo ((a : ℝ) / (2 : ℝ) ^ k - r) (((a : ℝ) + 1) / (2 : ℝ) ^ k + r)) ≤
        ENNReal.ofReal (4 * r) := by
    intro a _
    rw [Real.volume_Ioo]
    refine ENNReal.ofReal_le_ofReal ?_
    have hlen : ((a : ℝ) + 1) / (2 : ℝ) ^ k + r - ((a : ℝ) / (2 : ℝ) ^ k - r) =
        (1 : ℝ) / (2 : ℝ) ^ k + 2 * r := by ring
    rw [hlen]
    have h2k : (1 : ℝ) / (2 : ℝ) ^ k ≤ 2 * r := by
      have : (1 : ℝ) / (2 : ℝ) ^ (k + 1) = (1 / 2) * ((1 : ℝ) / (2 : ℝ) ^ k) := by
        rw [pow_succ]; ring
      linarith
    linarith
  refine h1.trans ?_
  calc ∑ a ∈ cantorSet s k, volume (Ioo ((a : ℝ) / (2 : ℝ) ^ k - r) (((a : ℝ) + 1) / (2 : ℝ) ^ k + r))
      ≤ ∑ _a ∈ cantorSet s k, ENNReal.ofReal (4 * r) := Finset.sum_le_sum hterm
    _ = (levelCard s k : ℝ≥0∞) * ENNReal.ofReal (4 * r) := by
          rw [Finset.sum_const, cantorSet_card hs0 hs1, nsmul_eq_mul]
    _ = ENNReal.ofReal ((levelCard s k : ℝ) * (4 * r)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ ENNReal.ofReal (4 * r ^ (1 - s)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h2k_le : (2 : ℝ) ^ k ≤ r⁻¹ := by
            rw [le_inv_comm₀ (by positivity) hr0, ← one_div]
            exact hhi.le
          have hcard_le : (levelCard s k : ℝ) ≤ r ^ (-s) := by
            calc (levelCard s k : ℝ)
                ≤ (2 : ℝ) ^ ((k : ℝ) * s) := levelCard_real_le hs0.le k
              _ = ((2 : ℝ) ^ k) ^ s := by rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num)]
              _ ≤ (r⁻¹) ^ s := Real.rpow_le_rpow (by positivity) h2k_le hs0.le
              _ = r ^ (-s) := by rw [Real.inv_rpow hr0.le, Real.rpow_neg hr0.le]
          have hr_split : r ^ (1 - s) = r ^ (-s) * r := by
            rw [sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_one, mul_comm]
          rw [hr_split]
          nlinarith

/-- Lower bound on the Lebesgue measure of `Metric.thickening r (cantorA s)` via Tonelli. -/
lemma volume_thickening_cantorA_ge {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1 / 2) :
    ENNReal.ofReal ((1 / 8 : ℝ) * r ^ (1 - s)) ≤ volume (Metric.thickening r (cantorA s)) := by
  set μ := cantorMeasure hs0 hs1
  have hprob : IsProbabilityMeasure μ := cantorMeasure_isProb hs0 hs1
  let E : Set (ℝ × ℝ) := {p | dist p.1 p.2 < r}
  have hE_meas : MeasurableSet E :=
    isOpen_lt continuous_dist continuous_const |>.measurableSet
  let g : ℝ → ℝ → ℝ≥0∞ := fun x y => E.indicator 1 (x, y)
  have hg_meas : Measurable (Function.uncurry g) :=
    measurable_const.indicator hE_meas
  have hswap : (∫⁻ x, ∫⁻ y, g x y ∂μ) = ∫⁻ y, ∫⁻ x, g x y ∂volume ∂μ :=
    lintegral_lintegral_swap hg_meas.aemeasurable
  have hrhs : (∫⁻ y, ∫⁻ x, g x y ∂volume ∂μ) = ENNReal.ofReal (2 * r) := by
    have hinner : ∀ y : ℝ, (∫⁻ x, g x y ∂volume) = ENNReal.ofReal (2 * r) := by
      intro y
      have hset : (fun x => g x y) = (Metric.ball y r).indicator 1 := by
        ext x
        simp [g, E, Set.indicator, Metric.mem_ball, dist_comm]
      rw [hset, lintegral_indicator_one Metric.isOpen_ball.measurableSet,
        Real.ball_eq_Ioo, Real.volume_Ioo]
      congr 1; ring
    simp [hinner, measure_univ]
  have hmeas_A_compl : μ (cantorA s)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr (cantorMeasure_support_subset hs0 hs1))
      Measure.measure_compl_support
  have hinner_le : ∀ x : ℝ, (∫⁻ y, g x y ∂μ) ≤
      (Metric.thickening r (cantorA s)).indicator (fun _ => ENNReal.ofReal (16 * r ^ s)) x := by
    intro x
    by_cases hx : x ∈ Metric.thickening r (cantorA s)
    · rw [Set.indicator_of_mem hx]
      have hset : (fun y => g x y) = (Metric.ball x r).indicator 1 := by
        ext y
        simp [g, E, Set.indicator, Metric.mem_ball, dist_comm]
      rw [hset, lintegral_indicator_one Metric.isOpen_ball.measurableSet]
      have hball_sub : Metric.ball x r ⊆ Icc (x - r) (x + r) := fun y hy => by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
        exact ⟨by linarith, by linarith⟩
      calc μ (Metric.ball x r)
          ≤ μ (Icc (x - r) (x + r)) := measure_mono hball_sub
        _ ≤ ENNReal.ofReal (8 * ((x + r) - (x - r)) ^ s) :=
              cantorMeasure_Icc_le_rpow hs0 hs1 (by linarith) (by linarith)
        _ ≤ ENNReal.ofReal (16 * r ^ s) := by
              refine ENNReal.ofReal_le_ofReal ?_
              rw [show (x + r) - (x - r) = 2 * r by ring,
                Real.mul_rpow (by norm_num) hr0.le]
              have h2s : (2 : ℝ) ^ s ≤ 2 := by
                calc (2 : ℝ) ^ s ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) hs1.le
                  _ = 2 := Real.rpow_one 2
              nlinarith [Real.rpow_nonneg hr0.le s]
    · rw [Set.indicator_of_notMem hx]
      have hdisj : Metric.ball x r ⊆ (cantorA s)ᶜ := by
        intro y hy hyA
        exact hx (Metric.mem_thickening_iff.mpr ⟨y, hyA, by simpa [dist_comm] using hy⟩)
      have hset : (fun y => g x y) = (Metric.ball x r).indicator 1 := by
        ext y
        simp [g, E, Set.indicator, Metric.mem_ball, dist_comm]
      rw [hset, lintegral_indicator_one Metric.isOpen_ball.measurableSet,
        measure_mono_null hdisj hmeas_A_compl]
  have hlhs_le : (∫⁻ x, ∫⁻ y, g x y ∂μ) ≤
      ENNReal.ofReal (16 * r ^ s) * volume (Metric.thickening r (cantorA s)) := by
    calc (∫⁻ x, ∫⁻ y, g x y ∂μ)
        ≤ ∫⁻ x, (Metric.thickening r (cantorA s)).indicator
            (fun _ => ENNReal.ofReal (16 * r ^ s)) x :=
          lintegral_mono hinner_le
      _ = ENNReal.ofReal (16 * r ^ s) * volume (Metric.thickening r (cantorA s)) := by
          rw [lintegral_indicator_const Metric.isOpen_thickening.measurableSet]
  have hineq : ENNReal.ofReal (2 * r) ≤
      ENNReal.ofReal (16 * r ^ s) * volume (Metric.thickening r (cantorA s)) := by
    rw [← hrhs, ← hswap]
    exact hlhs_le
  have hpos16 : ENNReal.ofReal (16 * r ^ s) ≠ 0 := by
    exact (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hfin16 : ENNReal.ofReal (16 * r ^ s) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hdiv : (ENNReal.ofReal (16 * r ^ s))⁻¹ * ENNReal.ofReal (2 * r) ≤
      volume (Metric.thickening r (cantorA s)) := by
    have : (ENNReal.ofReal (16 * r ^ s))⁻¹ * ENNReal.ofReal (2 * r) ≤
        (ENNReal.ofReal (16 * r ^ s))⁻¹ *
          (ENNReal.ofReal (16 * r ^ s) * volume (Metric.thickening r (cantorA s))) := by
      gcongr
    rwa [← mul_assoc, ENNReal.inv_mul_cancel hpos16 hfin16, one_mul] at this
  refine le_trans ?_ hdiv
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hr_eq : (16 * r ^ s)⁻¹ * (2 * r) = (1 / 8 : ℝ) * r ^ (1 - s) := by
    rw [sub_eq_add_neg, Real.rpow_add hr0, Real.rpow_one, Real.rpow_neg hr0.le]
    field_simp
    ring
  linarith

/-- Exact Minkowski dimension of `cantorA s`: `HasMinkowskiDimension (cantorA s) s`. -/
theorem cantorA_minkowski {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasMinkowskiDimension (cantorA s) s := by
  refine ⟨cantorA_nonempty hs0 hs1, cantorA_isBounded s, ?_⟩
  have hlo : Tendsto (fun r : ℝ => s + Real.log 8 / Real.log r)
      (nhdsWithin (0 : ℝ) (Ioo 0 1)) (𝓝 s) := by
    have hinv : Tendsto (fun r : ℝ => (Real.log r)⁻¹)
        (nhdsWithin (0 : ℝ) (Ioo 0 1)) (𝓝 0) :=
      tendsto_inv_atBot_zero.comp
        (Real.tendsto_log_nhdsGT_zero.mono_left (nhdsWithin_mono 0 (fun x hx => hx.1)))
    have hmul : Tendsto (fun r : ℝ => Real.log 8 * (Real.log r)⁻¹)
        (nhdsWithin (0 : ℝ) (Ioo 0 1)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Real.log 8)).mul hinv
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := s)).add hmul
  have hhi : Tendsto (fun r : ℝ => s - Real.log 4 / Real.log r)
      (nhdsWithin (0 : ℝ) (Ioo 0 1)) (𝓝 s) := by
    have hinv : Tendsto (fun r : ℝ => (Real.log r)⁻¹)
        (nhdsWithin (0 : ℝ) (Ioo 0 1)) (𝓝 0) :=
      tendsto_inv_atBot_zero.comp
        (Real.tendsto_log_nhdsGT_zero.mono_left (nhdsWithin_mono 0 (fun x hx => hx.1)))
    have hmul : Tendsto (fun r : ℝ => Real.log 4 * (Real.log r)⁻¹)
        (nhdsWithin (0 : ℝ) (Ioo 0 1)) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Real.log 4)).mul hinv
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := s)).sub hmul
  have hev : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioo 0 1), r ∈ Ioo (0 : ℝ) (1 / 2) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with r hr1 hr2
    exact ⟨hr1.1, hr2⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [hev] with r hr
    have hr0 : 0 < r := hr.1
    have hr1 : r < 1 / 2 := hr.2
    have hlogr : Real.log r < 0 := Real.log_neg hr0 (by linarith)
    have hvol_le := volume_thickening_cantorA_le hs0 hs1 hr0 hr1
    have hvol_ge := volume_thickening_cantorA_ge hs0 hs1 hr0 hr1
    have hvol_ne_top : volume (Metric.thickening r (cantorA s)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol_le
    have hto_ge : (1 / 8 : ℝ) * r ^ (1 - s) ≤ (volume (Metric.thickening r (cantorA s))).toReal := by
      have := ENNReal.toReal_mono hvol_ne_top hvol_ge
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hlog_ge : -Real.log 8 + (1 - s) * Real.log r ≤
        Real.log (volume (Metric.thickening r (cantorA s))).toReal := by
      calc -Real.log 8 + (1 - s) * Real.log r
          = Real.log (1 / 8) + Real.log (r ^ (1 - s)) := by
              rw [one_div, Real.log_inv, Real.log_rpow hr0]
        _ = Real.log ((1 / 8 : ℝ) * r ^ (1 - s)) :=
              (Real.log_mul (by norm_num) (by positivity)).symm
        _ ≤ Real.log (volume (Metric.thickening r (cantorA s))).toReal :=
              Real.log_le_log (by positivity) hto_ge
    have hdiv_le : Real.log (volume (Metric.thickening r (cantorA s))).toReal / Real.log r ≤
        (-Real.log 8 + (1 - s) * Real.log r) / Real.log r := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right hlog_ge (inv_nonpos.mpr hlogr.le)
    have hsimp : (-Real.log 8 + (1 - s) * Real.log r) / Real.log r =
        -(Real.log 8 / Real.log r) + (1 - s) := by
      rw [add_div, neg_div, mul_div_cancel_right₀ _ hlogr.ne]
    linarith
  · filter_upwards [hev] with r hr
    have hr0 : 0 < r := hr.1
    have hr1 : r < 1 / 2 := hr.2
    have hlogr : Real.log r < 0 := Real.log_neg hr0 (by linarith)
    have hvol_le := volume_thickening_cantorA_le hs0 hs1 hr0 hr1
    have hvol_ge := volume_thickening_cantorA_ge hs0 hs1 hr0 hr1
    have hvol_ne_top : volume (Metric.thickening r (cantorA s)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvol_le
    have hto_pos : 0 < (volume (Metric.thickening r (cantorA s))).toReal := by
      have h1 := ENNReal.toReal_mono hvol_ne_top hvol_ge
      rw [ENNReal.toReal_ofReal (by positivity)] at h1
      have : (0 : ℝ) < (1 / 8 : ℝ) * r ^ (1 - s) := by positivity
      linarith
    have hto_le : (volume (Metric.thickening r (cantorA s))).toReal ≤ 4 * r ^ (1 - s) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    have hlog_le : Real.log (volume (Metric.thickening r (cantorA s))).toReal ≤
        Real.log 4 + (1 - s) * Real.log r := by
      calc Real.log (volume (Metric.thickening r (cantorA s))).toReal
          ≤ Real.log (4 * r ^ (1 - s)) := Real.log_le_log hto_pos hto_le
        _ = Real.log 4 + Real.log (r ^ (1 - s)) := Real.log_mul (by norm_num) (by positivity)
        _ = Real.log 4 + (1 - s) * Real.log r := by rw [Real.log_rpow hr0]
    have hdiv_ge : (Real.log 4 + (1 - s) * Real.log r) / Real.log r ≤
        Real.log (volume (Metric.thickening r (cantorA s))).toReal / Real.log r := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonpos_right hlog_le (inv_nonpos.mpr hlogr.le)
    have hsimp : (Real.log 4 + (1 - s) * Real.log r) / Real.log r =
        Real.log 4 / Real.log r + (1 - s) := by
      rw [add_div, mul_div_cancel_right₀ _ hlogr.ne]
    linarith

/-! ### Part 6: Gaussian-kernel Fourier dimension upper bound (`t ≤ s`) -/

/-- Exact complex Gaussian Fourier identity for real `δ > 0` and `z : ℝ`. -/
lemma cexp_neg_sq_eq_fourier {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    ((Real.exp (-(z ^ 2 / (2 * δ ^ 2))) : ℝ) : ℂ) =
      ((δ / Real.sqrt (2 * Real.pi) : ℝ) : ℂ) *
        ∫ ξ : ℝ, Complex.exp (Complex.I * (z : ℂ) * (ξ : ℂ)) *
          ((Real.exp (-(δ ^ 2 / 2) * ξ ^ 2) : ℝ) : ℂ) := by
  set b : ℂ := ((δ ^ 2 / 2 : ℝ) : ℂ)
  have hb : 0 < b.re := by simp only [b, Complex.ofReal_re]; positivity
  have hfg := fourierIntegral_gaussian hb (z : ℂ)
  have hintegrand : (fun ξ : ℝ => Complex.exp (Complex.I * (z : ℂ) * (ξ : ℂ)) *
        Complex.exp (-b * (ξ : ℂ) ^ 2)) =
      (fun ξ : ℝ => Complex.exp (Complex.I * (z : ℂ) * (ξ : ℂ)) *
        ((Real.exp (-(δ ^ 2 / 2) * ξ ^ 2) : ℝ) : ℂ)) := by
    ext ξ
    congr 1
    rw [Complex.ofReal_exp]
    congr 1
    simp [b]
  rw [hintegrand] at hfg
  have hsqrt : ((Real.pi : ℂ) / b) ^ ((1 : ℂ) / 2) = ((Real.sqrt (2 * Real.pi) / δ : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / b = ((2 * Real.pi / δ ^ 2 : ℝ) : ℂ) := by
      simp only [b, ← Complex.ofReal_div]
      congr 1
      field_simp [hδ.ne']
    rw [hdiv, show (1 : ℂ) / 2 = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by positivity), Real.sqrt_sq hδ.le]
  have hexp : Complex.exp (-(z : ℂ) ^ 2 / (4 * b)) =
      ((Real.exp (-(z ^ 2 / (2 * δ ^ 2))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    simp only [b]
    push_cast
    field_simp [hδ.ne']
    ring
  rw [hsqrt, hexp] at hfg
  rw [hfg, ← mul_assoc, ← Complex.ofReal_mul]
  have hcancel : (δ / Real.sqrt (2 * Real.pi)) * (Real.sqrt (2 * Real.pi) / δ) = 1 := by
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hδ.ne', hpi]
  rw [hcancel, Complex.ofReal_one, one_mul]

/-- Gaussian energy identity: `∬ exp(-(x-y)²/(2δ²)) dμ' dμ' = (δ/√(2π)) ∫ ‖charFun μ' ξ‖² exp(-δ²ξ²/2) dξ`. -/
lemma gaussian_energy_eq_fourier {μ' : Measure ℝ} [IsProbabilityMeasure μ']
    {δ : ℝ} (hδ : 0 < δ) :
    (∫ p : ℝ × ℝ, Real.exp (-((p.1 - p.2) ^ 2 / (2 * δ ^ 2))) ∂(μ'.prod μ')) =
      (δ / Real.sqrt (2 * Real.pi)) *
        ∫ ξ : ℝ, ‖charFun μ' ξ‖ ^ 2 * Real.exp (-(δ ^ 2 / 2) * ξ ^ 2) := by
  let c : ℝ := δ / Real.sqrt (2 * Real.pi)
  let G : (ℝ × ℝ) → ℝ → ℂ := fun p ξ =>
    Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * (ξ : ℂ)) *
      ((Real.exp (-(δ ^ 2 / 2) * ξ ^ 2) : ℝ) : ℂ)
  have hG_norm : ∀ p ξ, ‖G p ξ‖ = Real.exp (-(δ ^ 2 / 2) * ξ ^ 2) := by
    intro p ξ
    simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    have h1 : ‖Complex.exp (Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * (ξ : ℂ))‖ = 1 := by
      have : Complex.I * ((p.1 - p.2 : ℝ) : ℂ) * (ξ : ℂ) = (((p.1 - p.2) * ξ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [h1, one_mul]
  have hgauss_int : Integrable (fun ξ : ℝ => Real.exp (-(δ ^ 2 / 2) * ξ ^ 2)) volume := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq (by positivity : 0 < δ ^ 2 / 2)
  have hG_int : Integrable (Function.uncurry G) ((μ'.prod μ').prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry G) ((μ'.prod μ').prod volume) :=
      (Continuous.aestronglyMeasurable (by unfold Function.uncurry G; fun_prop))
    have hdom : Integrable (fun q : (ℝ × ℝ) × ℝ => Real.exp (-(δ ^ 2 / 2) * q.2 ^ 2))
        ((μ'.prod μ').prod volume) := by
      have h1 : Integrable (fun _ : ℝ × ℝ => (1 : ℝ)) (μ'.prod μ') := integrable_const 1
      simpa using h1.mul_prod hgauss_int
    refine hdom.mono' hmeas (Eventually.of_forall fun q => ?_)
    simpa [Function.uncurry] using (hG_norm q.1 q.2).le
  have hswap := MeasureTheory.integral_integral_swap hG_int
  have hprod_eval : ∀ ξ : ℝ,
      (∫ p : ℝ × ℝ, G p ξ ∂(μ'.prod μ')) =
        ((‖charFun μ' ξ‖ ^ 2 * Real.exp (-(δ ^ 2 / 2) * ξ ^ 2) : ℝ) : ℂ) := by
    intro ξ
    have hsplit : (fun p : ℝ × ℝ => G p ξ) =
        fun p : ℝ × ℝ =>
          (Complex.exp ((ξ : ℂ) * (p.1 : ℂ) * Complex.I) *
            Complex.exp ((-ξ : ℂ) * (p.2 : ℂ) * Complex.I)) *
            ((Real.exp (-(δ ^ 2 / 2) * ξ ^ 2) : ℝ) : ℂ) := by
      ext p
      simp only [G]
      congr 1
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hsplit, integral_mul_const]
    have hmul := MeasureTheory.integral_prod_mul (μ := μ') (ν := μ')
      (fun x : ℝ => Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I))
      (fun y : ℝ => Complex.exp ((-ξ : ℂ) * (y : ℂ) * Complex.I))
    rw [hmul]
    have hcf1 : (∫ x : ℝ, Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) ∂μ') = charFun μ' ξ :=
      (charFun_apply_real ξ).symm
    have hcf2 : (∫ y : ℝ, Complex.exp ((-ξ : ℂ) * (y : ℂ) * Complex.I) ∂μ') =
        starRingEnd ℂ (charFun μ' ξ) := by
      rw [charFun_apply_real, ← integral_conj]
      congr 1
      ext y
      rw [← Complex.exp_conj]
      simp [mul_comm]
    rw [hcf1, hcf2, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  have hcomplex :
      ((∫ p : ℝ × ℝ, Real.exp (-((p.1 - p.2) ^ 2 / (2 * δ ^ 2))) ∂(μ'.prod μ') : ℝ) : ℂ) =
        ((c * ∫ ξ : ℝ, ‖charFun μ' ξ‖ ^ 2 * Real.exp (-(δ ^ 2 / 2) * ξ ^ 2) : ℝ) : ℂ) := by
    calc ((∫ p : ℝ × ℝ, Real.exp (-((p.1 - p.2) ^ 2 / (2 * δ ^ 2))) ∂(μ'.prod μ') : ℝ) : ℂ)
        = ∫ p : ℝ × ℝ, ((Real.exp (-((p.1 - p.2) ^ 2 / (2 * δ ^ 2))) : ℝ) : ℂ) ∂(μ'.prod μ') :=
            (integral_ofReal).symm
      _ = ∫ p : ℝ × ℝ, (c : ℂ) * (∫ ξ : ℝ, G p ξ) ∂(μ'.prod μ') := by
            refine integral_congr_ae (Eventually.of_forall fun p => ?_)
            exact cexp_neg_sq_eq_fourier hδ (p.1 - p.2)
      _ = (c : ℂ) * ∫ p : ℝ × ℝ, (∫ ξ : ℝ, G p ξ) ∂(μ'.prod μ') := integral_const_mul _ _
      _ = (c : ℂ) * ∫ ξ : ℝ, (∫ p : ℝ × ℝ, G p ξ ∂(μ'.prod μ')) := by rw [hswap]
      _ = (c : ℂ) * ∫ ξ : ℝ, ((‖charFun μ' ξ‖ ^ 2 * Real.exp (-(δ ^ 2 / 2) * ξ ^ 2) : ℝ) : ℂ) := by
            congr 1
            exact integral_congr_ae (Eventually.of_forall hprod_eval)
      _ = ((c * ∫ ξ : ℝ, ‖charFun μ' ξ‖ ^ 2 * Real.exp (-(δ ^ 2 / 2) * ξ ^ 2) : ℝ) : ℂ) := by
            rw [Complex.ofReal_mul]
            congr 1
            exact integral_ofReal
  exact Complex.ofReal_injective hcomplex

/-- Integrability of `|u| ^ (-t') * exp(-u^2 / 2)` for `0 < t' < 1`. -/
lemma integrable_rpow_mul_gauss {t' : ℝ} (ht0 : 0 < t') (ht1 : t' < 1) :
    Integrable (fun u : ℝ => |u| ^ (-t') * Real.exp (-(u ^ 2 / 2))) volume := by
  have hmeas : AEStronglyMeasurable (fun u : ℝ => |u| ^ (-t') * Real.exp (-(u ^ 2 / 2))) volume :=
    ((measurable_id.abs.pow_const (-t')).mul (by fun_prop)).aestronglyMeasurable
  have hsplit : IntegrableOn (fun u : ℝ => |u| ^ (-t') * Real.exp (-(u ^ 2 / 2))) (Icc (-1 : ℝ) 1) volume ∧
      IntegrableOn (fun u : ℝ => |u| ^ (-t') * Real.exp (-(u ^ 2 / 2))) (Icc (-1 : ℝ) 1)ᶜ volume := by
    constructor
    · have hint_rpow : IntegrableOn (fun u : ℝ => |u| ^ (-t')) (Icc (-1 : ℝ) 1) volume := by
        have hpos_int : IntervalIntegrable (fun u : ℝ => u ^ (-t')) volume 0 1 :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        have hIoc1 : IntegrableOn (fun u : ℝ => |u| ^ (-t')) (Ioc (0 : ℝ) 1) volume := by
          have h1 : IntegrableOn (fun u : ℝ => u ^ (-t')) (Ioc (0 : ℝ) 1) volume :=
            (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hpos_int
          refine h1.congr_fun (fun u hu => by rw [abs_of_pos hu.1]) measurableSet_Ioc
        have hIoc2 : IntegrableOn (fun u : ℝ => |u| ^ (-t')) (Ioc (-1 : ℝ) 0) volume := by
          have hcomp : IntegrableOn (fun u : ℝ => |-u| ^ (-t')) (Ioo (0 : ℝ) 1) volume := by
            simpa [abs_neg] using hIoc1.mono_set Ioo_subset_Ioc_self
          have hmap := hcomp.comp_neg
          have hset : (-Ioo (0 : ℝ) 1 : Set ℝ) = Ioo (-1 : ℝ) 0 := by simp [Set.neg_Ioo]
          rw [hset] at hmap
          have hae : (Ioc (-1 : ℝ) 0 : Set ℝ) =ᵐ[volume] Ioo (-1 : ℝ) 0 := Ioo_ae_eq_Ioc.symm
          exact (hmap.congr_set_ae hae).congr_fun (fun u _ => by simp) measurableSet_Ioc
        have hunion : IntegrableOn (fun u : ℝ => |u| ^ (-t')) (Ioc (-1 : ℝ) 0 ∪ Ioc (0 : ℝ) 1) volume :=
          hIoc2.union hIoc1
        have heq : Ioc (-1 : ℝ) 0 ∪ Ioc (0 : ℝ) 1 = Ioc (-1 : ℝ) 1 :=
          Set.Ioc_union_Ioc_eq_Ioc (by norm_num) zero_le_one
        rw [heq] at hunion
        exact hunion.congr_set_ae Ioc_ae_eq_Icc.symm
      refine hint_rpow.mono' hmeas.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u _
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)]
      have hexp1 : Real.exp (-(u ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u])
      calc |u| ^ (-t') * Real.exp (-(u ^ 2 / 2))
          ≤ |u| ^ (-t') * 1 := mul_le_mul_of_nonneg_left hexp1 (Real.rpow_nonneg (abs_nonneg _) _)
        _ = |u| ^ (-t') := mul_one _
    · have hgauss : IntegrableOn (fun u : ℝ => Real.exp (-(u ^ 2 / 2))) (Icc (-1 : ℝ) 1)ᶜ volume := by
        have h0 : Integrable (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) volume :=
          integrable_exp_neg_mul_sq (by norm_num)
        exact (h0.congr (Eventually.of_forall fun u => by ring_nf)).integrableOn
      refine hgauss.mono' hmeas.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with u hu
      have hu1 : 1 ≤ |u| := by
        by_contra hlt
        push Not at hlt
        exact hu (abs_le.mp hlt.le)
      have hrpow1 : |u| ^ (-t') ≤ 1 := by
        rw [Real.rpow_neg (abs_nonneg _), inv_le_one₀ (Real.rpow_pos_of_pos (by linarith) _)]
        exact Real.one_le_rpow hu1 ht0.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le)]
      calc |u| ^ (-t') * Real.exp (-(u ^ 2 / 2))
          ≤ 1 * Real.exp (-(u ^ 2 / 2)) := mul_le_mul_of_nonneg_right hrpow1 (Real.exp_pos _).le
        _ = Real.exp (-(u ^ 2 / 2)) := one_mul _
  rw [← integrableOn_univ, ← Set.union_compl_self (Icc (-1 : ℝ) 1)]
  exact hsplit.1.union hsplit.2

/-- Fourier dimension upper bound: every probability measure supported on `cantorA s`
with `|charFun μ' ξ| = O(|ξ| ^ (-t/2))` satisfies `t ≤ s`. -/
theorem cantorA_fourier_upper {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {μ' : Measure ℝ} [IsProbabilityMeasure μ']
    (hsupp : μ'.support ⊆ cantorA s)
    (hO : Asymptotics.IsBigO (cocompact ℝ) (charFun μ') (fun ξ : ℝ => |ξ| ^ (-t / 2))) :
    t ≤ s := by
  by_contra hgt
  push Not at hgt
  let t' : ℝ := (s + t) / 2
  have ht'_gt_s : s < t' := by dsimp [t']; linarith
  have ht'_lt_t : t' < t := by dsimp [t']; linarith
  have ht'_pos : 0 < t' := by linarith
  have ht'_lt_one : t' < 1 := by linarith [ht.2]
  -- Extract uniform bound ‖charFun μ' ξ‖ ^ 2 ≤ C₀ * |ξ| ^ (-t') for all ξ ≠ 0
  rw [Asymptotics.isBigO_iff] at hO
  rcases hO with ⟨C, hC⟩
  rw [Filter.Eventually, Filter.mem_cocompact] at hC
  rcases hC with ⟨K, hK, hCK⟩
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  set R : ℝ := max (|R0| + 1) 1
  have hR_ge1 : 1 ≤ R := le_max_right _ _
  have hR_pos : 0 < R := by linarith
  set C0 : ℝ := max (R ^ t') ((max C 0) ^ 2)
  have hC0_nonneg : 0 ≤ C0 := le_trans (Real.rpow_nonneg hR_pos.le _) (le_max_left _ _)
  have hcf_le_one : ∀ ξ : ℝ, ‖charFun μ' ξ‖ ≤ 1 := by
    intro ξ
    rw [charFun_apply_real]
    calc ‖∫ x : ℝ, Complex.exp (↑ξ * ↑x * Complex.I) ∂μ'‖
        ≤ ∫ x : ℝ, ‖Complex.exp (↑ξ * ↑x * Complex.I)‖ ∂μ' := norm_integral_le_integral_norm _
      _ = ∫ _x : ℝ, (1 : ℝ) ∂μ' := by
            congr 1; ext x
            have : (ξ : ℂ) * (x : ℂ) * Complex.I = ((ξ * x : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
      _ = 1 := by simp
  have hcf_sq_bound : ∀ ξ : ℝ, ξ ≠ 0 → ‖charFun μ' ξ‖ ^ 2 ≤ C0 * |ξ| ^ (-t') := by
    intro ξ hξ0
    have habs_pos : 0 < |ξ| := abs_pos.mpr hξ0
    by_cases hbig : R < |ξ|
    · have hnotin : ξ ∉ K := by
        intro hmem
        have hd := hR0 hmem
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hd
        have : |R0| + 1 ≤ R := le_max_left _ _
        linarith [le_abs_self R0]
      have hineq : ‖charFun μ' ξ‖ ≤ C * ‖|ξ| ^ (-t / 2)‖ := hCK hnotin
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg habs_pos.le _)] at hineq
      have hC_le : C ≤ max C 0 := le_max_left _ _
      have h1 : ‖charFun μ' ξ‖ ≤ max C 0 * |ξ| ^ (-t' / 2) := by
        have hpow : |ξ| ^ (-t / 2) ≤ |ξ| ^ (-t' / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        calc ‖charFun μ' ξ‖
            ≤ C * |ξ| ^ (-t / 2) := hineq
          _ ≤ max C 0 * |ξ| ^ (-t / 2) :=
                mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg habs_pos.le _)
          _ ≤ max C 0 * |ξ| ^ (-t' / 2) :=
                mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
      have hsq : ‖charFun μ' ξ‖ ^ 2 ≤ (max C 0 * |ξ| ^ (-t' / 2)) ^ 2 := by
        have hnonneg_r : 0 ≤ max C 0 * |ξ| ^ (-t' / 2) :=
          mul_nonneg (le_max_right C 0) (Real.rpow_nonneg habs_pos.le _)
        exact sq_le_sq' (by linarith [norm_nonneg (charFun μ' ξ)]) h1
      rw [mul_pow, ← Real.rpow_natCast (|ξ| ^ (-t' / 2)) 2, ← Real.rpow_mul habs_pos.le,
        show (-t' / 2) * (2 : ℕ) = -t' by push_cast; ring] at hsq
      exact hsq.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg habs_pos.le _))
    · push Not at hbig
      have h1 : 1 ≤ R ^ t' * |ξ| ^ (-t') := by
        rw [Real.rpow_neg habs_pos.le, ← div_eq_mul_inv,
          one_le_div (Real.rpow_pos_of_pos habs_pos _)]
        exact Real.rpow_le_rpow habs_pos.le hbig ht'_pos.le
      have hsq1 : ‖charFun μ' ξ‖ ^ 2 ≤ 1 := by
        have := hcf_le_one ξ
        nlinarith [norm_nonneg (charFun μ' ξ)]
      exact (hsq1.trans h1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg habs_pos.le _))
  -- Compare lower and upper bounds on Gaussian energy I_k for all k
  set J : ℝ := ∫ u : ℝ, |u| ^ (-t') * Real.exp (-(u ^ 2 / 2))
  have hJ_int : Integrable (fun u : ℝ => |u| ^ (-t') * Real.exp (-(u ^ 2 / 2))) volume :=
    integrable_rpow_mul_gauss ht'_pos ht'_lt_one
  have hJ_nonneg : 0 ≤ J :=
    integral_nonneg fun u => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_pos _).le
  have hkey : ∀ k : ℕ,
      (1 / (2 * Real.exp (1 / 2))) * (2 : ℝ) ^ (-((k : ℝ) * s)) ≤
        (C0 * J / Real.sqrt (2 * Real.pi)) * (2 : ℝ) ^ (-((k : ℝ) * t')) := by
    intro k
    set δ : ℝ := (1 : ℝ) / (2 : ℝ) ^ k
    have hδ : 0 < δ := by positivity
    -- Lower bound on Gaussian energy I_k
    have hlow : (1 / (2 * Real.exp (1 / 2))) * (2 : ℝ) ^ (-((k : ℝ) * s)) ≤
        ∫ p : ℝ × ℝ, Real.exp (-((p.1 - p.2) ^ 2 / (2 * δ ^ 2))) ∂(μ'.prod μ') := by
      have hcompl : μ' (levelSet s k)ᶜ = 0 := by
        have hsub : cantorA s ⊆ levelSet s k := fun x hx => Set.mem_iInter.mp hx k
        exact measure_mono_null (Set.compl_subset_compl.mpr (hsupp.trans hsub))
          Measure.measure_compl_support
      have hlevel_one : μ' (levelSet s k) = 1 := by
        have h1 := measure_add_measure_compl (μ := μ') (levelSet_isClosed s k).measurableSet
        rw [hcompl, add_zero, measure_univ] at h1
        exact h1
      have hsum_ge1 : (1 : ℝ) ≤ ∑ a ∈ cantorSet s k, (μ' (dyadicIcc k a)).toReal := by
        have h1 : (1 : ℝ≥0∞) ≤ ∑ a ∈ cantorSet s k, μ' (dyadicIcc k a) := by
          rw [← hlevel_one]
          exact measure_biUnion_finset_le _ _
        have hfin : ∀ a ∈ cantorSet s k, μ' (dyadicIcc k a) ≠ ⊤ := fun a _ => measure_ne_top _ _
        have h2 := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) h1
        rw [ENNReal.toReal_one, ENNReal.toReal_sum hfin] at h2
        exact h2
      have hcs : (1 : ℝ) / (levelCard s k : ℝ) ≤
          ∑ a ∈ cantorSet s k, ((μ' (dyadicIcc k a)).toReal) ^ 2 := by
        have hsq := sq_sum_le_card_mul_sum_sq (s := cantorSet s k)
          (f := fun a => (μ' (dyadicIcc k a)).toReal)
        rw [cantorSet_card hs0 hs1] at hsq
        have h1sq : (1 : ℝ) ≤ (∑ a ∈ cantorSet s k, (μ' (dyadicIcc k a)).toReal) ^ 2 := by
          nlinarith
        rw [div_le_iff₀ (Nat.cast_pos.mpr (levelCard_pos s k))]
        linarith
      have hcard_inv : (2 : ℝ) ^ (-((k : ℝ) * s)) ≤ (1 : ℝ) / (levelCard s k : ℝ) := by
        rw [Real.rpow_neg (by norm_num), ← one_div]
        exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (levelCard_pos s k))
          (levelCard_real_le hs0.le k)
      have hprod_sum : ∑ a ∈ cantorSet s k, ((μ' (dyadicIcc k a)).toReal) ^ 2 =
          ∫ p : ℝ × ℝ, (∑ a ∈ cantorSet s k,
            (dyadicIcc k a ×ˢ dyadicIcc k a).indicator (fun _ => (1 : ℝ)) p) ∂(μ'.prod μ') := by
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun a _ => ?_
          have hmeas_sq : MeasurableSet (dyadicIcc k a ×ˢ dyadicIcc k a) :=
            measurableSet_Icc.prod measurableSet_Icc
          rw [integral_indicator_const (1 : ℝ) hmeas_sq,
            Measure.real, Measure.prod_prod, ENNReal.toReal_mul, smul_eq_mul, mul_one, sq]
        · intro a _
          exact (integrable_const (1 : ℝ)).indicator (measurableSet_Icc.prod measurableSet_Icc)
      have hpt : ∀ p : ℝ × ℝ,
          (∑ a ∈ cantorSet s k,
            (dyadicIcc k a ×ˢ dyadicIcc k a).indicator (fun _ => (1 : ℝ)) p) ≤
            (2 * Real.exp (1 / 2)) * Real.exp (-((p.1 - p.2) ^ 2 / (2 * δ ^ 2))) := by
        intro p
        classical
        set hits := (cantorSet s k).filter fun a => p ∈ dyadicIcc k a ×ˢ dyadicIcc k a
        have hsum_hits : (∑ a ∈ cantorSet s k,
            (dyadicIcc k a ×ˢ dyadicIcc k a).indicator (fun _ => (1 : ℝ)) p) =
            (hits.card : ℝ) := by
          have hite : ∀ a,
              (dyadicIcc k a ×ˢ dyadicIcc k a).indicator (fun _ => (1 : ℝ)) p =
              if p ∈ dyadicIcc k a ×ˢ dyadicIcc k a then (1 : ℝ) else 0 := fun a =>
            Set.indicator_apply _ _ _
          simp only [hite, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          rfl
        rw [hsum_hits]
        by_cases hempty : hits = ∅
        · rw [hempty, Finset.card_empty, Nat.cast_zero]; positivity
        have hne : hits.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
        rcases hne with ⟨a0, ha0⟩
        have hp_in : p.1 ∈ dyadicIcc k a0 ∧ p.2 ∈ dyadicIcc k a0 := (Finset.mem_filter.mp ha0).2
        have hdiff_le : |p.1 - p.2| ≤ δ := by
          rcases hp_in with ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
          rw [abs_le]
          have hlen : ((a0 : ℝ) + 1) / (2 : ℝ) ^ k - (a0 : ℝ) / (2 : ℝ) ^ k = δ := by
            simp only [δ]; ring
          constructor <;> linarith
        have hexp_ge : 1 ≤ Real.exp (1 / 2) * Real.exp (-((p.1 - p.2) ^ 2 / (2 * δ ^ 2))) := by
          rw [← Real.exp_add, Real.one_le_exp_iff]
          have hsq : (p.1 - p.2) ^ 2 ≤ δ ^ 2 := by
            have habs := abs_le.mp hdiff_le
            nlinarith
          have hdiv : (p.1 - p.2) ^ 2 / (2 * δ ^ 2) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          linarith
        have hcard_le2 : hits.card ≤ 2 := by
          -- Any two elements a, b ∈ hits satisfy |a - b| ≤ 1, so hits ⊆ {a_min, a_min + 1}
          have hclose : ∀ a ∈ hits, ∀ b ∈ hits, a ≤ b + 1 := by
            intro a ha b hb
            have hp1a : (a : ℝ) / (2 : ℝ) ^ k ≤ p.1 := (Finset.mem_filter.mp ha).2.1.1
            have hp1b : p.1 ≤ ((b : ℝ) + 1) / (2 : ℝ) ^ k := (Finset.mem_filter.mp hb).2.1.2
            have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
            have hleR : (a : ℝ) ≤ (b : ℝ) + 1 :=
              (div_le_div_iff_of_pos_right h2k).mp (hp1a.trans hp1b)
            exact_mod_cast hleR
          let m := hits.min' ⟨a0, ha0⟩
          have hm : m ∈ hits := hits.min'_mem ⟨a0, ha0⟩
          have hsub : hits ⊆ ({m, m + 1} : Finset ℕ) := by
            intro a ha
            have h1 : m ≤ a := hits.min'_le a ha
            have h2 : a ≤ m + 1 := hclose a ha m hm
            simp only [Finset.mem_insert, Finset.mem_singleton]
            omega
          exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
        have hcardR : (hits.card : ℝ) ≤ 2 := by exact_mod_cast hcard_le2
        calc (hits.card : ℝ) ≤ 2 * 1 := by linarith
          _ ≤ 2 * (Real.exp (1 / 2) * Real.exp (-((p.1 - p.2) ^ 2 / (2 * δ ^ 2)))) :=
                mul_le_mul_of_nonneg_left hexp_ge (by norm_num)
          _ = (2 * Real.exp (1 / 2)) * Real.exp (-((p.1 - p.2) ^ 2 / (2 * δ ^ 2))) := by ring
      have hint_lhs : Integrable (fun p : ℝ × ℝ => ∑ a ∈ cantorSet s k,
          (dyadicIcc k a ×ˢ dyadicIcc k a).indicator (fun _ => (1 : ℝ)) p) (μ'.prod μ') :=
        integrable_finsetSum _ fun a _ =>
          (integrable_const (1 : ℝ)).indicator (measurableSet_Icc.prod measurableSet_Icc)
      have hint_rhs : Integrable (fun p : ℝ × ℝ =>
          Real.exp (-((p.1 - p.2) ^ 2 / (2 * δ ^ 2)))) (μ'.prod μ') := by
        refine (integrable_const (1 : ℝ)).mono'
          (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun p => ?_)
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (by
          rw [neg_nonpos]; positivity)
      have hint_le : (2 : ℝ) ^ (-((k : ℝ) * s)) ≤
          (2 * Real.exp (1 / 2)) *
            ∫ p : ℝ × ℝ, Real.exp (-((p.1 - p.2) ^ 2 / (2 * δ ^ 2))) ∂(μ'.prod μ') := by
        calc (2 : ℝ) ^ (-((k : ℝ) * s))
            ≤ (1 : ℝ) / (levelCard s k : ℝ) := hcard_inv
          _ ≤ ∑ a ∈ cantorSet s k, ((μ' (dyadicIcc k a)).toReal) ^ 2 := hcs
          _ = ∫ p : ℝ × ℝ, (∑ a ∈ cantorSet s k,
                (dyadicIcc k a ×ˢ dyadicIcc k a).indicator (fun _ => (1 : ℝ)) p) ∂(μ'.prod μ') :=
                hprod_sum
          _ ≤ ∫ p : ℝ × ℝ, ((2 * Real.exp (1 / 2)) *
                Real.exp (-((p.1 - p.2) ^ 2 / (2 * δ ^ 2)))) ∂(μ'.prod μ') :=
                integral_mono hint_lhs (hint_rhs.const_mul _) hpt
          _ = (2 * Real.exp (1 / 2)) *
                ∫ p : ℝ × ℝ, Real.exp (-((p.1 - p.2) ^ 2 / (2 * δ ^ 2))) ∂(μ'.prod μ') :=
                integral_const_mul _ _
      rw [one_div, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      linarith
    -- Upper bound on Gaussian energy I_k via Fourier identity + scaling u = δ * ξ
    have hup : (∫ p : ℝ × ℝ, Real.exp (-((p.1 - p.2) ^ 2 / (2 * δ ^ 2))) ∂(μ'.prod μ')) ≤
        (C0 * J / Real.sqrt (2 * Real.pi)) * (2 : ℝ) ^ (-((k : ℝ) * t')) := by
      rw [gaussian_energy_eq_fourier hδ]
      have hscale_int : (∫ ξ : ℝ, |ξ| ^ (-t') * Real.exp (-(δ ^ 2 / 2) * ξ ^ 2)) =
          δ ^ (t' - 1) * J := by
        have hrew : (fun ξ : ℝ => |ξ| ^ (-t') * Real.exp (-(δ ^ 2 / 2) * ξ ^ 2)) =
            fun ξ : ℝ => δ ^ t' * (|δ * ξ| ^ (-t') * Real.exp (-((δ * ξ) ^ 2 / 2))) := by
          ext ξ
          rw [abs_mul, abs_of_pos hδ, Real.mul_rpow hδ.le (abs_nonneg _), ← mul_assoc,
            ← mul_assoc, ← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero, one_mul]
          congr 2
          ring
        rw [hrew, integral_const_mul, Measure.integral_comp_mul_left
          (fun u : ℝ => |u| ^ (-t') * Real.exp (-(u ^ 2 / 2))) δ]
        rw [abs_of_pos (inv_pos.mpr hδ), smul_eq_mul, ← mul_assoc]
        congr 1
        rw [sub_eq_add_neg, Real.rpow_add hδ, Real.rpow_neg_one]
      have hint_l : Integrable (fun ξ : ℝ => ‖charFun μ' ξ‖ ^ 2 * Real.exp (-(δ ^ 2 / 2) * ξ ^ 2))
          volume := by
        have hgauss : Integrable (fun ξ : ℝ => Real.exp (-(δ ^ 2 / 2) * ξ ^ 2)) volume := by
          simpa [neg_mul] using integrable_exp_neg_mul_sq (by positivity : 0 < δ ^ 2 / 2)
        refine hgauss.mono' ?_ (Eventually.of_forall fun ξ => ?_)
        · have hcf_meas : AEStronglyMeasurable (charFun μ') volume :=
            (continuous_charFun (μ := μ')).aestronglyMeasurable
          exact (hcf_meas.norm.pow 2).mul (Continuous.aestronglyMeasurable (by fun_prop))
        · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
          have h1 : ‖charFun μ' ξ‖ ^ 2 ≤ 1 := by
            have := hcf_le_one ξ; nlinarith [norm_nonneg (charFun μ' ξ)]
          calc ‖charFun μ' ξ‖ ^ 2 * Real.exp (-(δ ^ 2 / 2) * ξ ^ 2)
              ≤ 1 * Real.exp (-(δ ^ 2 / 2) * ξ ^ 2) :=
                  mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
            _ = Real.exp (-(δ ^ 2 / 2) * ξ ^ 2) := one_mul _
      have hint_r : Integrable (fun ξ : ℝ => C0 * (|ξ| ^ (-t') * Real.exp (-(δ ^ 2 / 2) * ξ ^ 2)))
          volume := by
        have hrew : (fun ξ : ℝ => |ξ| ^ (-t') * Real.exp (-(δ ^ 2 / 2) * ξ ^ 2)) =
            fun ξ : ℝ => δ ^ t' * (|δ * ξ| ^ (-t') * Real.exp (-((δ * ξ) ^ 2 / 2))) := by
          ext ξ
          rw [abs_mul, abs_of_pos hδ, Real.mul_rpow hδ.le (abs_nonneg _), ← mul_assoc,
            ← mul_assoc, ← Real.rpow_add hδ, add_neg_cancel, Real.rpow_zero, one_mul]
          congr 2; ring
        have hbase : Integrable (fun ξ : ℝ => |ξ| ^ (-t') * Real.exp (-(δ ^ 2 / 2) * ξ ^ 2)) volume := by
          rw [hrew]
          exact (hJ_int.comp_mul_left' hδ.ne').const_mul (δ ^ t')
        exact hbase.const_mul C0
      have hae : ∀ᵐ ξ ∂volume,
          ‖charFun μ' ξ‖ ^ 2 * Real.exp (-(δ ^ 2 / 2) * ξ ^ 2) ≤
            C0 * (|ξ| ^ (-t') * Real.exp (-(δ ^ 2 / 2) * ξ ^ 2)) := by
        have hne0 : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by
          rw [ae_iff]
          simp
        filter_upwards [hne0] with ξ hξ0
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hcf_sq_bound ξ hξ0) (Real.exp_pos _).le
      have hmono := integral_mono_ae hint_l hint_r hae
      rw [integral_const_mul, hscale_int] at hmono
      have hδ_pow : δ * δ ^ (t' - 1) = (2 : ℝ) ^ (-((k : ℝ) * t')) := by
        have h1 : δ * δ ^ (t' - 1) = δ ^ t' := by
          calc δ * δ ^ (t' - 1) = δ ^ (1 : ℝ) * δ ^ (t' - 1) := by rw [Real.rpow_one]
            _ = δ ^ (1 + (t' - 1)) := (Real.rpow_add hδ 1 (t' - 1)).symm
            _ = δ ^ t' := by ring_nf
        rw [h1]
        simp only [δ, one_div]
        rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
      calc (δ / Real.sqrt (2 * Real.pi)) *
            ∫ ξ : ℝ, ‖charFun μ' ξ‖ ^ 2 * Real.exp (-(δ ^ 2 / 2) * ξ ^ 2)
          ≤ (δ / Real.sqrt (2 * Real.pi)) * (C0 * (δ ^ (t' - 1) * J)) :=
              mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = (C0 * J / Real.sqrt (2 * Real.pi)) * (δ * δ ^ (t' - 1)) := by ring
        _ = (C0 * J / Real.sqrt (2 * Real.pi)) * (2 : ℝ) ^ (-((k : ℝ) * t')) := by rw [hδ_pow]
    exact hlow.trans hup
  -- Contradiction as k → ∞ since t' - s > 0
  set Aconst : ℝ := (C0 * J / Real.sqrt (2 * Real.pi)) * (2 * Real.exp (1 / 2))
  have hbound : ∀ k : ℕ, (2 : ℝ) ^ ((k : ℝ) * (t' - s)) ≤ Aconst := by
    intro k
    have hk := hkey k
    have hpos_e : 0 < 2 * Real.exp (1 / 2) := by positivity
    have hpos_p : 0 < (2 : ℝ) ^ ((k : ℝ) * t') := by positivity
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hpos_e.le) hpos_p.le
    have hcancel_l : (2 * Real.exp (1 / 2)) * ((1 / (2 * Real.exp (1 / 2))) *
        (2 : ℝ) ^ (-((k : ℝ) * s))) * (2 : ℝ) ^ ((k : ℝ) * t') =
        (2 : ℝ) ^ ((k : ℝ) * (t' - s)) := by
      have hmul_e : (2 * Real.exp (1 / 2)) * (1 / (2 * Real.exp (1 / 2))) = 1 := by
        field_simp [hpos_e.ne']
      rw [← mul_assoc, hmul_e, one_mul, ← Real.rpow_add (by norm_num)]
      congr 1; ring
    have hcancel_r : (2 * Real.exp (1 / 2)) *
        ((C0 * J / Real.sqrt (2 * Real.pi)) * (2 : ℝ) ^ (-((k : ℝ) * t'))) *
        (2 : ℝ) ^ ((k : ℝ) * t') = Aconst := by
      have hmul_p : (2 : ℝ) ^ (-((k : ℝ) * t')) * (2 : ℝ) ^ ((k : ℝ) * t') = 1 := by
        rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
      calc (2 * Real.exp (1 / 2)) *
            ((C0 * J / Real.sqrt (2 * Real.pi)) * (2 : ℝ) ^ (-((k : ℝ) * t'))) *
            (2 : ℝ) ^ ((k : ℝ) * t')
          = Aconst * ((2 : ℝ) ^ (-((k : ℝ) * t')) * (2 : ℝ) ^ ((k : ℝ) * t')) := by
              simp only [Aconst]; ring
        _ = Aconst := by rw [hmul_p, mul_one]
    linarith
  have hgrow : Tendsto (fun k : ℕ => (2 : ℝ) ^ ((k : ℝ) * (t' - s))) atTop atTop := by
    have hb1 : 1 < (2 : ℝ) ^ (t' - s) := by
      have : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ (t' - s) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
      simpa using this
    have hpow := tendsto_pow_atTop_atTop_of_one_lt hb1
    refine hpow.congr fun k => ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (t' - s)) k, ← Real.rpow_mul (by norm_num), mul_comm]
  rcases (hgrow.eventually (Filter.eventually_gt_atTop Aconst)).exists with ⟨k, hk⟩
  exact not_lt_of_ge (hbound k) hk

end MO371960


/-! ### Part 7: Salem Fourier Decay Lower Bound (`t < s ⇒ charFun μ =O[cocompact] |ξ|^(-t/2)`) -/

namespace MO371960

/-- Complex exponential 1-Lipschitz bound on `ℝ`: `‖e^{iu} - 1‖ ≤ |u|`. -/
lemma norm_cexp_I_sub_one_le (u : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ≤ |u| := by
  have h1 : Complex.exp ((u : ℂ) * Complex.I) - 1 =
      ∫ t in (0 : ℝ)..u, Complex.I * Complex.exp ((t : ℂ) * Complex.I) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) u,
        HasDerivAt (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I))
          (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
      intro t _
      have h0 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h1 := (h0.mul_const Complex.I).cexp
      exact h1.congr_deriv (by ring)
    have hcont : IntervalIntegrable (fun t : ℝ => Complex.I * Complex.exp ((t : ℂ) * Complex.I))
        volume 0 u := Continuous.intervalIntegrable (by fun_prop) 0 u
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont]
    simp
  rw [h1]
  have hbound : ∀ t ∈ uIoc (0 : ℝ) u, ‖Complex.I * Complex.exp ((t : ℂ) * Complex.I)‖ ≤ 1 := by
    intro t _
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I]
  have := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  simpa using this

lemma norm_cexp_I_sub_le (u v : ℝ) :
    ‖Complex.exp ((u : ℂ) * Complex.I) - Complex.exp ((v : ℂ) * Complex.I)‖ ≤ |u - v| := by
  have hfac : Complex.exp ((u : ℂ) * Complex.I) - Complex.exp ((v : ℂ) * Complex.I) =
      Complex.exp ((v : ℂ) * Complex.I) * (Complex.exp (((u - v : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact norm_cexp_I_sub_one_le (u - v)

/-- Interval Fourier kernel `Φ(u) = ∫_0^1 e^{i u t} dt`. -/
noncomputable def phiKer (u : ℝ) : ℂ :=
  if u = 0 then 1 else (Complex.exp ((u : ℂ) * Complex.I) - 1) / ((u : ℂ) * Complex.I)

lemma phiKer_eq_integral (u : ℝ) :
    phiKer u = ∫ t in (0 : ℝ)..1, Complex.exp ((u : ℂ) * (t : ℂ) * Complex.I) := by
  by_cases hu : u = 0
  · subst hu
    simp [phiKer]
  · simp only [phiKer, hu, ↓reduceIte]
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) / ((u : ℂ) * Complex.I))
          (Complex.exp ((u : ℂ) * (t : ℂ) * Complex.I)) t := by
      intro t _
      have h0 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h1 : HasDerivAt (fun x : ℝ => (u : ℂ) * (x : ℂ) * Complex.I) ((u : ℂ) * Complex.I) t := by
        have := (h0.const_mul (u : ℂ)).mul_const Complex.I
        simpa [mul_assoc] using this
      have h2 := h1.cexp.div_const ((u : ℂ) * Complex.I)
      have hne : (u : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero
      rw [mul_div_cancel_right₀ _ hne] at h2
      exact h2
    have hcont : IntervalIntegrable (fun t : ℝ => Complex.exp ((u : ℂ) * (t : ℂ) * Complex.I))
        volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont]
    simp [sub_div]

lemma norm_phiKer_le_one (u : ℝ) : ‖phiKer u‖ ≤ 1 := by
  rw [phiKer_eq_integral]
  have hbound : ∀ t ∈ uIoc (0 : ℝ) 1, ‖Complex.exp ((u : ℂ) * (t : ℂ) * Complex.I)‖ ≤ 1 := by
    intro t _
    have : (u : ℂ) * (t : ℂ) * Complex.I = ((u * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

lemma norm_phiKer_le_two_div {u : ℝ} (hu : u ≠ 0) : ‖phiKer u‖ ≤ 2 / |u| := by
  simp only [phiKer, hu, ↓reduceIte, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_I, mul_one]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg u)
  calc ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖
      ≤ ‖Complex.exp ((u : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 1 + 1 := by simp [Complex.norm_exp_ofReal_mul_I]
    _ = 2 := by norm_num

lemma norm_phiKer_sub_one_le (u : ℝ) : ‖phiKer u - 1‖ ≤ |u| := by
  rw [phiKer_eq_integral]
  have h1 : (1 : ℂ) = ∫ _t in (0 : ℝ)..1, (1 : ℂ) := by simp
  conv_lhs => rw [h1]
  rw [← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) 0 1)
    (Continuous.intervalIntegrable continuous_const 0 1)]
  have hbound : ∀ t ∈ uIoc (0 : ℝ) 1,
      ‖Complex.exp ((u : ℂ) * (t : ℂ) * Complex.I) - 1‖ ≤ |u| := by
    intro t ht
    rw [uIoc_of_le zero_le_one] at ht
    have hrew : (u : ℂ) * (t : ℂ) * Complex.I = ((u * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hrew]
    calc ‖Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) - 1‖
        ≤ |u * t| := norm_cexp_I_sub_one_le (u * t)
      _ = |u| * |t| := abs_mul u t
      _ ≤ |u| * 1 := mul_le_mul_of_nonneg_left (by rw [abs_of_pos ht.1]; exact ht.2) (abs_nonneg u)
      _ = |u| := mul_one _
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

lemma phiKer_two_mul (u : ℝ) :
    phiKer (2 * u) = phiKer u * ((1 + Complex.exp ((u : ℂ) * Complex.I)) / 2) := by
  by_cases hu : u = 0
  · subst hu; norm_num [phiKer]
  · have h2u : 2 * u ≠ 0 := mul_ne_zero (by norm_num) hu
    simp only [phiKer, hu, h2u, ↓reduceIte]
    have hne : (u : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hu) Complex.I_ne_zero
    have hexp2 : Complex.exp (((2 * u : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((u : ℂ) * Complex.I) * Complex.exp ((u : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hexp2]
    push_cast
    field_simp [hne]
    ring

/-- Algebraic level-`k` characteristic function. -/
noncomputable def cfLevel (s : ℝ) (k : ℕ) (ξ : ℝ) : ℂ :=
  phiKer (ξ / (2 : ℝ) ^ k) *
    (((1 / (levelCard s k : ℝ) : ℝ) : ℂ) *
      ∑ a ∈ cantorSet s k, Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I))

/-- Dyadic Riemann sum approximating `charFun (cantorMeasure hs0 hs1) ξ`. -/
noncomputable def riemSum (s : ℝ) (k : ℕ) (ξ : ℝ) : ℂ :=
  (((1 / (levelCard s k : ℝ) : ℝ) : ℂ) *
    ∑ a ∈ cantorSet s k, Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I))

/-- Exact step identity for `cfLevel s (k + 1) ξ - cfLevel s k ξ`. -/
lemma cfLevel_step_eq_zero {s : ℝ} (k : ℕ) (hstep : levelExp s (k + 1) = levelExp s k + 1)
    (ξ : ℝ) : cfLevel s (k + 1) ξ = cfLevel s k ξ := by
  unfold cfLevel
  have h2u : ξ / (2 : ℝ) ^ k = 2 * (ξ / (2 : ℝ) ^ (k + 1)) := by
    rw [pow_succ]; ring
  rw [h2u, phiKer_two_mul, mul_assoc]
  congr 1
  rw [cantorSet_succ, cantorStep, if_pos hstep]
  have hdisj : Set.PairwiseDisjoint (cantorSet s k : Set ℕ)
      (fun a => ({2 * a, 2 * a + 1} : Finset ℕ)) := by
    intro a _ b _ hab
    change Disjoint ({2 * a, 2 * a + 1} : Finset ℕ) ({2 * b, 2 * b + 1} : Finset ℕ)
    rw [Finset.disjoint_left]
    intro x hxa hxb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxa hxb
    omega
  rw [Finset.sum_biUnion hdisj]
  have hpair_sum : ∀ a ∈ cantorSet s k,
      (∑ b ∈ ({2 * a, 2 * a + 1} : Finset ℕ),
        Complex.exp (((ξ * ((b : ℝ) / (2 : ℝ) ^ (k + 1)) : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I) *
          (1 + Complex.exp (((ξ / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * Complex.I)) := by
    intro a _
    rw [Finset.sum_pair (by omega : 2 * a ≠ 2 * a + 1)]
    have h1 : ξ * (((2 * a : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) = ξ * ((a : ℝ) / (2 : ℝ) ^ k) := by
      push_cast [pow_succ]; ring
    have h2 : ξ * (((2 * a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) =
        ξ * ((a : ℝ) / (2 : ℝ) ^ k) + ξ / (2 : ℝ) ^ (k + 1) := by
      push_cast [pow_succ]; ring
    rw [h1, h2, Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  rw [Finset.sum_congr rfl hpair_sum, ← Finset.sum_mul]
  have hcard_eq : (levelCard s (k + 1) : ℝ) = 2 * (levelCard s k : ℝ) := by
    simp only [levelCard, hstep, pow_succ]
    push_cast; ring
  rw [hcard_eq]
  push_cast
  ring

lemma cfLevel_step_diff {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ)
    (hstep : levelExp s (k + 1) ≠ levelExp s k + 1) (ξ : ℝ) :
    cfLevel s (k + 1) ξ - cfLevel s k ξ =
      phiKer (ξ / (2 : ℝ) ^ (k + 1)) *
        ((Complex.exp (((ξ / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * Complex.I) - 1) / 2) *
        (((1 / (levelCard s k : ℝ) : ℝ) : ℂ) *
          ∑ a ∈ cantorSet s k,
            (signBool (chosenSign k (cantorSet s k) a) : ℂ) *
              Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)) := by
  have hstep0 : levelExp s (k + 1) = levelExp s k :=
    (levelExp_step hs0 hs1 k).resolve_right hstep
  have hcard_eq : levelCard s (k + 1) = levelCard s k := by
    simp [levelCard, hstep0]
  unfold cfLevel
  have h2u : ξ / (2 : ℝ) ^ k = 2 * (ξ / (2 : ℝ) ^ (k + 1)) := by
    rw [pow_succ]; ring
  rw [h2u, phiKer_two_mul, hcard_eq, cantorSet_succ, cantorStep, if_neg hstep]
  have hinj : Set.InjOn (fun a => 2 * a + if chosenSign k (cantorSet s k) a then 1 else 0)
      (cantorSet s k : Set ℕ) := by
    intro a _ b _ hab
    dsimp only at hab
    split_ifs at hab <;> omega
  rw [Finset.sum_image hinj]
  set u : ℝ := ξ / (2 : ℝ) ^ (k + 1)
  have hterm : ∀ a ∈ cantorSet s k,
      Complex.exp (((ξ * (((2 * a + if chosenSign k (cantorSet s k) a then 1 else 0 : ℕ) : ℝ) /
          (2 : ℝ) ^ (k + 1)) : ℝ) : ℂ) * Complex.I) -
        ((1 + Complex.exp ((u : ℂ) * Complex.I)) / 2) *
          Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I) =
      ((Complex.exp ((u : ℂ) * Complex.I) - 1) / 2) *
        ((signBool (chosenSign k (cantorSet s k) a) : ℂ) *
          Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)) := by
    intro a _
    cases hc : chosenSign k (cantorSet s k) a
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, signBool]
      have harg : ξ * (((2 * a : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) = ξ * ((a : ℝ) / (2 : ℝ) ^ k) := by
        push_cast [pow_succ]; ring
      rw [harg]
      push_cast
      ring
    · simp only [↓reduceIte, signBool]
      have harg : ξ * (((2 * a + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (k + 1)) =
          ξ * ((a : ℝ) / (2 : ℝ) ^ k) + u := by
        simp only [u]; push_cast [pow_succ]; ring
      rw [harg, Complex.ofReal_add, add_mul, Complex.exp_add]
      push_cast
      ring
  have hdiff_sum :
      (∑ a ∈ cantorSet s k,
        Complex.exp (((ξ * (((2 * a + if chosenSign k (cantorSet s k) a then 1 else 0 : ℕ) : ℝ) /
          (2 : ℝ) ^ (k + 1)) : ℝ) : ℂ) * Complex.I)) -
      ((1 + Complex.exp ((u : ℂ) * Complex.I)) / 2) *
        (∑ a ∈ cantorSet s k, Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)) =
      ((Complex.exp ((u : ℂ) * Complex.I) - 1) / 2) *
        ∑ a ∈ cantorSet s k,
          (signBool (chosenSign k (cantorSet s k) a) : ℂ) *
            Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  have hcomb :
      phiKer u * (((1 / (levelCard s k : ℝ) : ℝ) : ℂ) *
        ∑ a ∈ cantorSet s k,
          Complex.exp (((ξ * (((2 * a + if chosenSign k (cantorSet s k) a then 1 else 0 : ℕ) : ℝ) /
            (2 : ℝ) ^ (k + 1)) : ℝ) : ℂ) * Complex.I)) -
      phiKer u * ((1 + Complex.exp ((u : ℂ) * Complex.I)) / 2) *
        (((1 / (levelCard s k : ℝ) : ℝ) : ℂ) *
          ∑ a ∈ cantorSet s k, Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)) =
      phiKer u * (((1 / (levelCard s k : ℝ) : ℝ) : ℂ) *
        ((∑ a ∈ cantorSet s k,
          Complex.exp (((ξ * (((2 * a + if chosenSign k (cantorSet s k) a then 1 else 0 : ℕ) : ℝ) /
            (2 : ℝ) ^ (k + 1)) : ℝ) : ℂ) * Complex.I)) -
         ((1 + Complex.exp ((u : ℂ) * Complex.I)) / 2) *
          (∑ a ∈ cantorSet s k,
            Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)))) := by
    ring
  rw [hcomb, hdiff_sum]
  ring

/-- Convergence `cfLevel s k ξ → charFun (cantorMeasure hs0 hs1) ξ` via dyadic Riemann sums. -/
lemma norm_charFun_sub_cfLevel_le {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ) (ξ : ℝ) :
    ‖charFun (cantorMeasure hs0 hs1) ξ - cfLevel s k ξ‖ ≤ 2 * |ξ| / (2 : ℝ) ^ k := by
  set μ := cantorMeasure hs0 hs1
  have hprob : IsProbabilityMeasure μ := cantorMeasure_isProb hs0 hs1
  -- Step 1: ‖cfLevel s k ξ - riemSum s k ξ‖ ≤ |ξ| / 2^k
  have h1 : ‖cfLevel s k ξ - riemSum s k ξ‖ ≤ |ξ| / (2 : ℝ) ^ k := by
    have hrew : cfLevel s k ξ - riemSum s k ξ = (phiKer (ξ / (2 : ℝ) ^ k) - 1) * riemSum s k ξ := by
      unfold cfLevel riemSum; ring
    rw [hrew, norm_mul]
    have hriem_le : ‖riemSum s k ξ‖ ≤ 1 := by
      unfold riemSum
      have hNpos : (0 : ℝ) < (levelCard s k : ℝ) := Nat.cast_pos.mpr (levelCard_pos s k)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hNpos)]
      have hnorm1 : ∀ a ∈ cantorSet s k,
          ‖Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)‖ = 1 :=
        fun a _ => Complex.norm_exp_ofReal_mul_I _
      calc (1 / (levelCard s k : ℝ)) *
            ‖∑ a ∈ cantorSet s k, Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)‖
          ≤ (1 / (levelCard s k : ℝ)) *
            ∑ a ∈ cantorSet s k, ‖Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (one_div_pos.mpr hNpos).le
        _ = (1 / (levelCard s k : ℝ)) * (levelCard s k : ℝ) := by
              rw [Finset.sum_congr rfl hnorm1, Finset.sum_const, cantorSet_card hs0 hs1,
                nsmul_eq_mul, mul_one]
        _ = 1 := by
              field_simp [hNpos.ne']
    have hphi := norm_phiKer_sub_one_le (ξ / (2 : ℝ) ^ k)
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)] at hphi
    calc ‖phiKer (ξ / (2 : ℝ) ^ k) - 1‖ * ‖riemSum s k ξ‖
        ≤ (|ξ| / (2 : ℝ) ^ k) * 1 := mul_le_mul hphi hriem_le (norm_nonneg _) (by positivity)
      _ = |ξ| / (2 : ℝ) ^ k := mul_one _
  -- Step 2: ‖charFun μ ξ - riemSum s k ξ‖ ≤ |ξ| / 2^k
  have h2 : ‖charFun μ ξ - riemSum s k ξ‖ ≤ |ξ| / (2 : ℝ) ^ k := by
    let dyadIoc : ℕ → Set ℝ := fun a => Ioc ((a : ℝ) / (2 : ℝ) ^ k) (((a : ℝ) + 1) / (2 : ℝ) ^ k)
    have hdisj : Set.PairwiseDisjoint (cantorSet s k : Set ℕ) dyadIoc := by
      intro a _ b _ hab
      change Disjoint (dyadIoc a) (dyadIoc b)
      rw [Set.disjoint_left]
      intro x hxa hxb
      rcases hxa with ⟨hxa1, hxa2⟩
      rcases hxb with ⟨hxb1, hxb2⟩
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · have hle : ((a : ℝ) + 1) / (2 : ℝ) ^ k ≤ (b : ℝ) / (2 : ℝ) ^ k := by
          rw [div_le_div_iff_of_pos_right h2k]; exact_mod_cast hlt
        linarith
      · have hle : ((b : ℝ) + 1) / (2 : ℝ) ^ k ≤ (a : ℝ) / (2 : ℝ) ^ k := by
          rw [div_le_div_iff_of_pos_right h2k]; exact_mod_cast hgt
        linarith
    have hmeas_ioc : ∀ a ∈ cantorSet s k,
        μ (dyadIoc a) = ENNReal.ofReal (1 / (levelCard s k : ℝ)) := by
      intro a ha
      have heq : μ (dyadIoc a) = μ (dyadicIcc k a) := by
        dsimp only [dyadIoc]
        rw [dyadicIcc, cantorMeasure_Ioc hs0 hs1, cantorMeasure_Icc hs0 hs1]
      rw [heq, cantorMeasure_dyadic hs0 hs1, if_pos ha]
    have hunion_meas : μ (⋃ a ∈ cantorSet s k, dyadIoc a) = 1 := by
      rw [measure_biUnion_finset hdisj (fun _ _ => measurableSet_Ioc)]
      rw [Finset.sum_congr rfl hmeas_ioc, Finset.sum_const, cantorSet_card hs0 hs1, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      have hne : (levelCard s k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (levelCard_pos s k).ne'
      rw [show (levelCard s k : ℝ) * (1 / (levelCard s k : ℝ)) = 1 by field_simp [hne],
        ENNReal.ofReal_one]
    have hcompl_zero : μ (⋃ a ∈ cantorSet s k, dyadIoc a)ᶜ = 0 := by
      have h1 := measure_add_measure_compl (μ := μ) (s := ⋃ a ∈ cantorSet s k, dyadIoc a)
        (Finset.measurableSet_biUnion (cantorSet s k) fun _ _ => measurableSet_Ioc)
      rw [hunion_meas, measure_univ] at h1
      have hne : (1 : ℝ≥0∞) ≠ ⊤ := ENNReal.one_ne_top
      have h2 := ENNReal.add_right_inj hne |>.mp (by simpa using h1)
      rw [Set.compl_iUnion₂]
      exact h2
    have hcf_split : charFun μ ξ =
        ∑ a ∈ cantorSet s k, ∫ x in dyadIoc a, Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) ∂μ := by
      rw [charFun_apply_real]
      have hae_univ : (⋃ a ∈ cantorSet s k, dyadIoc a : Set ℝ) =ᵐ[μ] Set.univ := by
        rw [ae_eq_univ]
        exact hcompl_zero
      rw [← setIntegral_univ, ← setIntegral_congr_set hae_univ]
      exact integral_biUnion_finset (cantorSet s k) (fun _ _ => measurableSet_Ioc) hdisj
        fun a _ => by
          refine (integrable_const (1 : ℝ)).mono'
            (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
          have : (ξ : ℂ) * (x : ℂ) * Complex.I = ((ξ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
    have hriem_split : riemSum s k ξ =
        ∑ a ∈ cantorSet s k, ∫ _x in dyadIoc a,
          Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I) ∂μ := by
      unfold riemSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [setIntegral_const, Measure.real, hmeas_ioc a ha, ENNReal.toReal_ofReal (by positivity)]
      simp [Complex.real_smul]
    rw [hcf_split, hriem_split, ← Finset.sum_sub_distrib]
    calc ‖∑ a ∈ cantorSet s k,
            ((∫ x in dyadIoc a, Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) ∂μ) -
             (∫ _x in dyadIoc a,
                Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I) ∂μ))‖
        ≤ ∑ a ∈ cantorSet s k,
            ‖(∫ x in dyadIoc a, Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) ∂μ) -
             (∫ _x in dyadIoc a,
                Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I) ∂μ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _a ∈ cantorSet s k, ((1 / (levelCard s k : ℝ)) * (|ξ| / (2 : ℝ) ^ k)) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hint1 : IntegrableOn (fun x : ℝ => Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I))
              (dyadIoc a) μ := by
            refine (integrable_const (1 : ℝ)).mono'
              (Continuous.aestronglyMeasurable (by fun_prop)) (Eventually.of_forall fun x => ?_)
            have : (ξ : ℂ) * (x : ℂ) * Complex.I = ((ξ * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          have hint2 : IntegrableOn (fun _x : ℝ =>
              Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I))
              (dyadIoc a) μ := integrableOn_const
          rw [← integral_sub hint1 hint2]
          have hpt : ∀ x ∈ dyadIoc a,
              ‖Complex.exp ((ξ : ℂ) * (x : ℂ) * Complex.I) -
                Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)‖ ≤
              |ξ| / (2 : ℝ) ^ k := by
            intro x hx
            have hrew : (ξ : ℂ) * (x : ℂ) * Complex.I = ((ξ * x : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [hrew]
            refine (norm_cexp_I_sub_le (ξ * x) (ξ * ((a : ℝ) / (2 : ℝ) ^ k))).trans ?_
            rw [← mul_sub, abs_mul, abs_of_pos (sub_pos.mpr hx.1)]
            have hdx : x - (a : ℝ) / (2 : ℝ) ^ k ≤ 1 / (2 : ℝ) ^ k := by
              have := hx.2
              have hlen : ((a : ℝ) + 1) / (2 : ℝ) ^ k - (a : ℝ) / (2 : ℝ) ^ k = 1 / (2 : ℝ) ^ k := by ring
              linarith
            calc |ξ| * (x - (a : ℝ) / (2 : ℝ) ^ k)
                ≤ |ξ| * (1 / (2 : ℝ) ^ k) := mul_le_mul_of_nonneg_left hdx (abs_nonneg ξ)
              _ = |ξ| / (2 : ℝ) ^ k := by ring
          have hbound := norm_setIntegral_le_of_norm_le_const (hs := measure_lt_top μ _) hpt
          rw [Measure.real, hmeas_ioc a ha, ENNReal.toReal_ofReal (by positivity),
            mul_comm (|ξ| / (2 : ℝ) ^ k)] at hbound
          exact hbound
      _ = |ξ| / (2 : ℝ) ^ k := by
          rw [Finset.sum_const, cantorSet_card hs0 hs1, nsmul_eq_mul, ← mul_assoc]
          have hne : (levelCard s k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (levelCard_pos s k).ne'
          field_simp [hne]
  have htri := norm_sub_le_norm_sub_add_norm_sub (charFun μ ξ) (riemSum s k ξ) (cfLevel s k ξ)
  rw [norm_sub_rev (riemSum s k ξ) (cfLevel s k ξ)] at htri
  have h2x : |ξ| / (2 : ℝ) ^ k + |ξ| / (2 : ℝ) ^ k = 2 * |ξ| / (2 : ℝ) ^ k := by ring
  linarith

/-- Grid + 1-Lipschitz bound on the level-`k` Rademacher sum for `|ξ| ≤ 4^k`. -/
lemma rademacher_cantor_sum_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (k : ℕ)
    {ξ : ℝ} (hξ : |ξ| ≤ (4 : ℝ) ^ k) :
    ‖((1 / (levelCard s k : ℝ) : ℝ) : ℂ) *
      ∑ a ∈ cantorSet s k,
        (signBool (chosenSign k (cantorSet s k) a) : ℂ) *
          Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)‖ ≤
      14 * Real.sqrt ((k : ℝ) + 2) * (2 : ℝ) ^ (-((k : ℝ) * s / 2)) := by
  set S := cantorSet s k
  have hcard : S.card = levelCard s k := cantorSet_card hs0 hs1 k
  have hpos : 0 < S.card := by rw [hcard]; exact levelCard_pos s k
  have hle : S.card ≤ 2 ^ k := by rw [hcard]; exact levelCard_le_two_pow hs0.le hs1.le k
  have hSc_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hpos
  set j : ℤ := Int.floor (ξ * (S.card : ℝ))
  have hj_mem : j ∈ Finset.Icc (-((4 ^ k * S.card : ℕ) : ℤ)) ((4 ^ k * S.card : ℕ) : ℤ) := by
    rw [Finset.mem_Icc]
    have hξ_lo : -((4 : ℝ) ^ k) ≤ ξ := (abs_le.mp hξ).1
    have hξ_hi : ξ ≤ (4 : ℝ) ^ k := (abs_le.mp hξ).2
    constructor
    · refine Int.le_floor.mpr ?_
      push_cast
      nlinarith
    · have hlt : (j : ℝ) ≤ ξ * (S.card : ℝ) := Int.floor_le _
      have hleR : (j : ℝ) ≤ ((4 ^ k * S.card : ℕ) : ℝ) := by
        push_cast
        nlinarith
      exact_mod_cast hleR
  set ξ0 : ℝ := (j : ℝ) / (S.card : ℝ)
  have hξ_diff : |ξ - ξ0| ≤ 1 / (S.card : ℝ) := by
    have h1 : (j : ℝ) ≤ ξ * (S.card : ℝ) := Int.floor_le _
    have h2 : ξ * (S.card : ℝ) < (j : ℝ) + 1 := Int.lt_floor_add_one _
    rw [abs_le]
    constructor
    · have : ξ0 ≤ ξ := (div_le_iff₀ hSc_pos).mpr h1
      linarith [show (0 : ℝ) ≤ 1 / (S.card : ℝ) by positivity]
    · have : ξ - ξ0 < 1 / (S.card : ℝ) := by
        rw [show ξ - ξ0 = (ξ * (S.card : ℝ) - (j : ℝ)) / (S.card : ℝ) by
          simp only [ξ0]; field_simp [hSc_pos.ne']]
        rw [div_lt_div_iff_of_pos_right hSc_pos]
        linarith
      exact this.le
  -- Bound at grid point ξ0 from Classical.choose_spec
  let f := Classical.choose (exists_good_signs k S hpos hle)
  have hf := Classical.choose_spec (exists_good_signs k S hpos hle) j hj_mem
  have hsign_eq : ∀ a (ha : a ∈ S), chosenSign k S a = f ⟨a, ha⟩ := by
    intro a ha
    unfold chosenSign
    simp only [hpos, hle, and_self, ↓reduceDIte, ha, f]
  have hsum_eq_grid :
      (∑ a ∈ S, (signBool (chosenSign k S a) : ℂ) *
        Complex.exp (((ξ0 * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)) =
      ∑ a : S, (signBool (f a) : ℂ) *
        Complex.exp ((((j : ℝ) / (S.card : ℝ)) * ((a.1 : ℝ) / (2 : ℝ) ^ k) : ℂ) * Complex.I) := by
    rw [← Finset.sum_attach S]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsign_eq a.1 a.2]
    simp [ξ0]
  have hgrid_bound :
      ‖∑ a ∈ S, (signBool (chosenSign k S a) : ℂ) *
        Complex.exp (((ξ0 * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.sqrt (8 * (4 * (k : ℝ) + 6) / (S.card : ℝ)) * (S.card : ℝ) := by
    rw [hsum_eq_grid]
    exact hf.le
  -- Lipschitz perturbation bound from ξ0 to ξ
  have hlip_bound :
      ‖(∑ a ∈ S, (signBool (chosenSign k S a) : ℂ) *
          Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)) -
       (∑ a ∈ S, (signBool (chosenSign k S a) : ℂ) *
          Complex.exp (((ξ0 * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I))‖ ≤ 1 := by
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ a ∈ S, ((signBool (chosenSign k S a) : ℂ) *
              Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I) -
            (signBool (chosenSign k S a) : ℂ) *
              Complex.exp (((ξ0 * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I))‖
        ≤ ∑ a ∈ S, ‖(signBool (chosenSign k S a) : ℂ) *
              (Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I) -
               Complex.exp (((ξ0 * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I))‖ := by
            refine (norm_sum_le _ _).trans (le_of_eq ?_)
            refine Finset.sum_congr rfl fun a _ => by rw [mul_sub]
      _ ≤ ∑ _a ∈ S, (1 / (S.card : ℝ)) := by
            refine Finset.sum_le_sum fun a ha => ?_
            rw [norm_mul]
            have hsn : ‖(signBool (chosenSign k S a) : ℂ)‖ = 1 := by
              cases chosenSign k S a <;> simp [signBool]
            rw [hsn, one_mul]
            refine (norm_cexp_I_sub_le _ _).trans ?_
            rw [← sub_mul, abs_mul,
              abs_of_nonneg (div_nonneg (Nat.cast_nonneg a) (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k))]
            have ha_le1 : (a : ℝ) / (2 : ℝ) ^ k ≤ 1 := by
              rw [div_le_one (by positivity)]
              have := cantorSet_subset_lt s k a ha
              exact_mod_cast this.le
            calc |ξ - ξ0| * ((a : ℝ) / (2 : ℝ) ^ k)
                ≤ (1 / (S.card : ℝ)) * 1 := mul_le_mul hξ_diff ha_le1 (by positivity) (by positivity)
              _ = 1 / (S.card : ℝ) := mul_one _
      _ = 1 := by
            rw [Finset.sum_const, nsmul_eq_mul]
            field_simp [hSc_pos.ne']
  -- Combine grid + Lipschitz and simplify constants
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← hcard, abs_of_pos (one_div_pos.mpr hSc_pos)]
  have hsum_tot :
      ‖∑ a ∈ S, (signBool (chosenSign k S a) : ℂ) *
        Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.sqrt (8 * (4 * (k : ℝ) + 6) / (S.card : ℝ)) * (S.card : ℝ) + 1 := by
    have := norm_le_norm_sub_add (∑ a ∈ S, (signBool (chosenSign k S a) : ℂ) *
        Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I))
      (∑ a ∈ S, (signBool (chosenSign k S a) : ℂ) *
        Complex.exp (((ξ0 * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I))
    linarith
  have hdiv_tot :
      (1 / (S.card : ℝ)) *
        ‖∑ a ∈ S, (signBool (chosenSign k S a) : ℂ) *
          Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.sqrt (8 * (4 * (k : ℝ) + 6) / (S.card : ℝ)) + 1 / (S.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hsum_tot (by positivity : 0 ≤ 1 / (S.card : ℝ))
    refine h1.trans (le_of_eq ?_)
    field_simp [hSc_pos.ne']
  refine hdiv_tot.trans ?_
  have hinv_sqrt : 1 / (S.card : ℝ) ≤ 1 / Real.sqrt (S.card : ℝ) := by
    have hge1 : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hpos
    have hsq : Real.sqrt (S.card : ℝ) ≤ (S.card : ℝ) := by
      have h1 : Real.sqrt (S.card : ℝ) * Real.sqrt (S.card : ℝ) = (S.card : ℝ) :=
        Real.mul_self_sqrt hSc_pos.le
      have h2 : 1 ≤ Real.sqrt (S.card : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hge1
      nlinarith
    exact one_div_le_one_div_of_le (Real.sqrt_pos.mpr hSc_pos) hsq
  have hsqrt_num : Real.sqrt (8 * (4 * (k : ℝ) + 6) / (S.card : ℝ)) ≤
      6 * Real.sqrt ((k : ℝ) + 2) / Real.sqrt (S.card : ℝ) := by
    rw [Real.sqrt_div (by positivity)]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h36 : 8 * (4 * (k : ℝ) + 6) ≤ 36 * ((k : ℝ) + 2) := by linarith
    calc Real.sqrt (8 * (4 * (k : ℝ) + 6))
        ≤ Real.sqrt (36 * ((k : ℝ) + 2)) := Real.sqrt_le_sqrt h36
      _ = Real.sqrt 36 * Real.sqrt ((k : ℝ) + 2) := Real.sqrt_mul (by norm_num) _
      _ = 6 * Real.sqrt ((k : ℝ) + 2) := by
            rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1_le_sqrt : 1 ≤ Real.sqrt ((k : ℝ) + 2) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h7 : Real.sqrt (8 * (4 * (k : ℝ) + 6) / (S.card : ℝ)) + 1 / (S.card : ℝ) ≤
      7 * Real.sqrt ((k : ℝ) + 2) / Real.sqrt (S.card : ℝ) := by
    have h1' : 1 / Real.sqrt (S.card : ℝ) ≤ Real.sqrt ((k : ℝ) + 2) / Real.sqrt (S.card : ℝ) :=
      div_le_div_of_nonneg_right h1_le_sqrt (Real.sqrt_nonneg _)
    have hsum61 : 6 * Real.sqrt ((k : ℝ) + 2) / Real.sqrt (S.card : ℝ) +
        Real.sqrt ((k : ℝ) + 2) / Real.sqrt (S.card : ℝ) =
        7 * Real.sqrt ((k : ℝ) + 2) / Real.sqrt (S.card : ℝ) := by ring
    linarith
  refine h7.trans ?_
  have hcard_lo : (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * s) < (S.card : ℝ) := by
    rw [hcard]; exact half_rpow_lt_levelCard_real hs0.le k
  have hsqrt_lo : (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * s / 2) ≤ Real.sqrt (S.card : ℝ) := by
    have hsq_le : ((1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * s / 2)) ^ 2 ≤ (S.card : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) * s / 2)) 2,
        ← Real.rpow_mul (by norm_num), show ((k : ℝ) * s / 2) * (2 : ℕ) = (k : ℝ) * s by
          push_cast; ring]
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((k : ℝ) * s)]
    have := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (by positivity)] at this
  have hdiv_final : 1 / Real.sqrt (S.card : ℝ) ≤ 2 * (2 : ℝ) ^ (-((k : ℝ) * s / 2)) := by
    have h1 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ ((k : ℝ) * s / 2))
      hsqrt_lo
    refine h1.trans (le_of_eq ?_)
    rw [Real.rpow_neg (by norm_num)]
    field_simp
  calc 7 * Real.sqrt ((k : ℝ) + 2) / Real.sqrt (S.card : ℝ)
      = 7 * Real.sqrt ((k : ℝ) + 2) * (1 / Real.sqrt (S.card : ℝ)) := by ring
    _ ≤ 7 * Real.sqrt ((k : ℝ) + 2) * (2 * (2 : ℝ) ^ (-((k : ℝ) * s / 2))) :=
          mul_le_mul_of_nonneg_left hdiv_final (by positivity)
    _ = 14 * Real.sqrt ((k : ℝ) + 2) * (2 : ℝ) ^ (-((k : ℝ) * s / 2)) := by ring

/-- Elementary polynomial-vs-exponential absorption: `∃ B > 0, ∀ k, 14 √(k+2) 2^(-k s / 2) ≤ B 2^(-k α / 2)`. -/
lemma absorb_sqrt_into_rpow {s α : ℝ} (hα : α < s) :
    ∃ B : ℝ, 0 < B ∧ ∀ k : ℕ,
      14 * Real.sqrt ((k : ℝ) + 2) * (2 : ℝ) ^ (-((k : ℝ) * s / 2)) ≤
        B * (2 : ℝ) ^ (-((k : ℝ) * α / 2)) := by
  set d : ℝ := (s - α) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  have h2d : 1 < (2 : ℝ) ^ d := by
    have : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ d :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hd
    simpa using this
  set δ : ℝ := (2 : ℝ) ^ d - 1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  -- By Bernoulli: (2^d)^k = (1 + δ)^k ≥ 1 + k * δ, so k + 2 ≤ (2 + 1/δ) * (2^d)^k
  set B : ℝ := 14 * (2 + 1 / δ)
  refine ⟨B, by positivity, fun k => ?_⟩
  have hbern : 1 + (k : ℝ) * δ ≤ ((2 : ℝ) ^ d) ^ k := by
    have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ δ) k
    rw [show (1 : ℝ) + δ = (2 : ℝ) ^ d by simp only [δ]; ring] at h
    exact h
  have hpow_eq : ((2 : ℝ) ^ d) ^ k = (2 : ℝ) ^ ((k : ℝ) * d) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ d) k, ← Real.rpow_mul (by norm_num), mul_comm]
  rw [hpow_eq] at hbern
  have hsqrt_le : Real.sqrt ((k : ℝ) + 2) ≤ (k : ℝ) + 2 := by
    have hge1 : 1 ≤ (k : ℝ) + 2 := by linarith
    have hsq : ((k : ℝ) + 2) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
    calc Real.sqrt ((k : ℝ) + 2) ≤ Real.sqrt (((k : ℝ) + 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (k : ℝ) + 2 := Real.sqrt_sq (by positivity)
  have hk2_le : (k : ℝ) + 2 ≤ (2 + 1 / δ) * (2 : ℝ) ^ ((k : ℝ) * d) := by
    have hpos_pow : 1 ≤ (2 : ℝ) ^ ((k : ℝ) * d) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hk_le : (k : ℝ) ≤ (1 / δ) * (2 : ℝ) ^ ((k : ℝ) * d) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ]
      linarith
    linarith
  have hprod_exp : (2 : ℝ) ^ ((k : ℝ) * d) * (2 : ℝ) ^ (-((k : ℝ) * s / 2)) =
      (2 : ℝ) ^ (-((k : ℝ) * α / 2)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    simp only [d]
    ring
  calc 14 * Real.sqrt ((k : ℝ) + 2) * (2 : ℝ) ^ (-((k : ℝ) * s / 2))
      ≤ 14 * ((2 + 1 / δ) * (2 : ℝ) ^ ((k : ℝ) * d)) * (2 : ℝ) ^ (-((k : ℝ) * s / 2)) := by
          have := hsqrt_le.trans hk2_le
          gcongr
    _ = B * ((2 : ℝ) ^ ((k : ℝ) * d) * (2 : ℝ) ^ (-((k : ℝ) * s / 2))) := by
          simp only [B]; ring
    _ = B * (2 : ℝ) ^ (-((k : ℝ) * α / 2)) := by rw [hprod_exp]

/-- Salem Fourier decay: for every `0 ≤ t < s`, `charFun (cantorMeasure hs0 hs1) ξ = O(|ξ|^(-t/2))`. -/
theorem cantorMeasure_fourier_decay {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {t : ℝ} (ht0 : 0 ≤ t) (hts : t < s) :
    Asymptotics.IsBigO (cocompact ℝ) (charFun (cantorMeasure hs0 hs1))
      (fun ξ : ℝ => |ξ| ^ (-t / 2)) := by
  let α : ℝ := (s + t) / 2
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hα_gt_t : t < α := by dsimp [α]; linarith
  have hα_lt_s : α < s := by dsimp [α]; linarith
  have hα_lt_one : α < 1 := by linarith
  obtain ⟨B, hB_pos, hB⟩ := absorb_sqrt_into_rpow hα_lt_s
  -- Geometric series factors
  set q1 : ℝ := (2 : ℝ) ^ (1 - α / 2)
  have hq1_gt1 : 1 < q1 := by
    have : (2 : ℝ) ^ (0 : ℝ) < (2 : ℝ) ^ (1 - α / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    simpa [q1] using this
  set q2 : ℝ := (2 : ℝ) ^ (-(α / 2))
  have hq2_pos : 0 < q2 := by positivity
  have hq2_lt1 : q2 < 1 := by
    have : (2 : ℝ) ^ (-(α / 2)) < (2 : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    simpa [q2] using this
  set Ctot : ℝ := 2 + 8 + 4 * B * q1 / (q1 - 1) + 2 * B / (1 - q2)
  refine Asymptotics.isBigO_iff.mpr ⟨Ctot, ?_⟩
  rw [Filter.Eventually, Filter.mem_cocompact]
  refine ⟨Icc (-2 : ℝ) 2, isCompact_Icc, fun ξ hξ => ?_⟩
  change ‖charFun (cantorMeasure hs0 hs1) ξ‖ ≤ Ctot * ‖|ξ| ^ (-t / 2)‖
  have hξ_gt2 : 2 < |ξ| := by
    by_contra hle
    push Not at hle
    exact hξ (abs_le.mp hle)
  have hξ_pos : 0 < |ξ| := by linarith
  have hξ_ne : ξ ≠ 0 := abs_pos.mp hξ_pos
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hξ_pos.le _)]
  -- Pick K : ℕ with 2^K ≤ |ξ| < 2^(K + 1)
  have hexK : ∃ n : ℕ, |ξ| < (2 : ℝ) ^ n := by
    obtain ⟨n, hn⟩ := exists_nat_gt |ξ|
    refine ⟨n, hn.trans ?_⟩
    exact_mod_cast Nat.lt_two_pow_self (n := n)
  classical
  let K1 := Nat.find hexK
  have hK1_lt : |ξ| < (2 : ℝ) ^ K1 := Nat.find_spec hexK
  have hK1_pos : 0 < K1 := by
    by_contra h0
    have hK0 : K1 = 0 := Nat.eq_zero_of_not_pos h0
    rw [hK0, pow_zero] at hK1_lt
    linarith
  set K : ℕ := K1 - 1
  have hK_lo : (2 : ℝ) ^ K ≤ |ξ| := by
    have hlt : K < K1 := Nat.sub_lt hK1_pos Nat.one_pos
    exact not_lt.mp (Nat.find_min hexK hlt)
  have hK_hi : |ξ| < (2 : ℝ) ^ (K + 1) := by
    have hsucc : K + 1 = K1 := Nat.sub_add_cancel hK1_pos
    rwa [hsucc]
  -- Bound each step difference ‖cfLevel s (k + 1) ξ - cfLevel s k ξ‖
  have hstep_bound : ∀ k : ℕ,
      ‖cfLevel s (k + 1) ξ - cfLevel s k ξ‖ ≤
        if (2 : ℝ) ^ k ≤ Real.sqrt |ξ| then (2 : ℝ) ^ (k + 2) / |ξ|
        else if k ≤ K then (4 * B / |ξ|) * q1 ^ k
        else B * q2 ^ k := by
    intro k
    by_cases hst : levelExp s (k + 1) = levelExp s k + 1
    · rw [cfLevel_step_eq_zero k hst ξ, sub_self, norm_zero]
      split_ifs <;> positivity
    · rw [cfLevel_step_diff hs0 hs1 k hst ξ, norm_mul, norm_mul]
      have hmid_le : ‖(Complex.exp (((ξ / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * Complex.I) - 1) / 2‖ ≤ 1 := by
        rw [norm_div, Complex.norm_ofNat]
        have : ‖Complex.exp (((ξ / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 2 := by
          calc ‖Complex.exp (((ξ / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * Complex.I) - 1‖
              ≤ ‖Complex.exp (((ξ / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ :=
                  norm_sub_le _ _
            _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I (ξ / (2 : ℝ) ^ (k + 1)), norm_one]
            _ = 2 := by norm_num
        linarith
      have hrad_le1 : ‖((1 / (levelCard s k : ℝ) : ℝ) : ℂ) *
          ∑ a ∈ cantorSet s k,
            (signBool (chosenSign k (cantorSet s k) a) : ℂ) *
              Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)‖ ≤ 1 := by
        have hNk_pos : (0 : ℝ) < (levelCard s k : ℝ) := Nat.cast_pos.mpr (levelCard_pos s k)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hNk_pos)]
        calc (1 / (levelCard s k : ℝ)) *
              ‖∑ a ∈ cantorSet s k, (signBool (chosenSign k (cantorSet s k) a) : ℂ) *
                Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)‖
            ≤ (1 / (levelCard s k : ℝ)) *
              ∑ a ∈ cantorSet s k, ‖(signBool (chosenSign k (cantorSet s k) a) : ℂ) *
                Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)‖ :=
                mul_le_mul_of_nonneg_left (norm_sum_le _ _) (one_div_pos.mpr hNk_pos).le
          _ = (1 / (levelCard s k : ℝ)) * (levelCard s k : ℝ) := by
                have h1 : ∀ a ∈ cantorSet s k,
                    ‖(signBool (chosenSign k (cantorSet s k) a) : ℂ) *
                      Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)‖ = 1 := by
                  intro a _
                  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
                  cases chosenSign k (cantorSet s k) a <;> simp [signBool]
                rw [Finset.sum_congr rfl h1, Finset.sum_const, cantorSet_card hs0 hs1,
                  nsmul_eq_mul, mul_one]
          _ = 1 := by
                field_simp [hNk_pos.ne']
      have hphi_div : ‖phiKer (ξ / (2 : ℝ) ^ (k + 1))‖ ≤ (2 : ℝ) ^ (k + 2) / |ξ| := by
        have hne : ξ / (2 : ℝ) ^ (k + 1) ≠ 0 := div_ne_zero hξ_ne (by positivity)
        have h0 := norm_phiKer_le_two_div hne
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1))] at h0
        refine h0.trans (le_of_eq ?_)
        rw [pow_succ (2 : ℝ) (k + 1)]
        field_simp [hξ_pos.ne']
      split_ifs with hsmall hmed
      · calc ‖phiKer (ξ / (2 : ℝ) ^ (k + 1))‖ *
              ‖(Complex.exp (((ξ / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * Complex.I) - 1) / 2‖ *
              ‖((1 / (levelCard s k : ℝ) : ℝ) : ℂ) *
                ∑ a ∈ cantorSet s k, (signBool (chosenSign k (cantorSet s k) a) : ℂ) *
                  Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)‖
            ≤ ((2 : ℝ) ^ (k + 2) / |ξ|) * 1 * 1 := by
                have h1 := mul_le_mul hphi_div hmid_le (norm_nonneg _) (by positivity)
                exact mul_le_mul h1 hrad_le1 (norm_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (k + 2) / |ξ| := by ring
      · push Not at hsmall
        have hξ_le_4k : |ξ| ≤ (4 : ℝ) ^ k := by
          have hsq : |ξ| < ((2 : ℝ) ^ k) ^ 2 := by
            have := sq_lt_sq' (by linarith [Real.sqrt_nonneg |ξ|]) hsmall
            rwa [Real.sq_sqrt hξ_pos.le] at this
          have h4k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          linarith
        have hrad := (rademacher_cantor_sum_bound hs0 hs1 k hξ_le_4k).trans (hB k)
        have hq1_pow : (2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (-((k : ℝ) * α / 2)) = 4 * q1 ^ k := by
          have h1 : q1 ^ k = (2 : ℝ) ^ ((k : ℝ) * (1 - α / 2)) := by
            rw [← Real.rpow_natCast q1 k]
            simp only [q1]
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
          have h2 : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ (k : ℝ) := by
            rw [pow_add, Real.rpow_natCast]; norm_num; ring
          rw [h1, h2, mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 2; ring
        calc ‖phiKer (ξ / (2 : ℝ) ^ (k + 1))‖ *
              ‖(Complex.exp (((ξ / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * Complex.I) - 1) / 2‖ *
              ‖((1 / (levelCard s k : ℝ) : ℝ) : ℂ) *
                ∑ a ∈ cantorSet s k, (signBool (chosenSign k (cantorSet s k) a) : ℂ) *
                  Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)‖
            ≤ ((2 : ℝ) ^ (k + 2) / |ξ|) * 1 * (B * (2 : ℝ) ^ (-((k : ℝ) * α / 2))) := by
                have h1 := mul_le_mul hphi_div hmid_le (norm_nonneg _) (by positivity)
                exact mul_le_mul h1 hrad (norm_nonneg _) (by positivity)
          _ = (B / |ξ|) * ((2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (-((k : ℝ) * α / 2))) := by ring
          _ = (4 * B / |ξ|) * q1 ^ k := by rw [hq1_pow]; ring
      · push Not at hsmall hmed
        have hξ_le_4k : |ξ| ≤ (4 : ℝ) ^ k := by
          have h1 : |ξ| < (2 : ℝ) ^ k :=
            lt_of_lt_of_le hK_hi (pow_le_pow_right₀ (by norm_num) (by omega))
          have h2 : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
          linarith
        have hrad := (rademacher_cantor_sum_bound hs0 hs1 k hξ_le_4k).trans (hB k)
        have hq2_pow : (2 : ℝ) ^ (-((k : ℝ) * α / 2)) = q2 ^ k := by
          rw [← Real.rpow_natCast q2 k]
          simp only [q2]
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
        calc ‖phiKer (ξ / (2 : ℝ) ^ (k + 1))‖ *
              ‖(Complex.exp (((ξ / (2 : ℝ) ^ (k + 1) : ℝ) : ℂ) * Complex.I) - 1) / 2‖ *
              ‖((1 / (levelCard s k : ℝ) : ℝ) : ℂ) *
                ∑ a ∈ cantorSet s k, (signBool (chosenSign k (cantorSet s k) a) : ℂ) *
                  Complex.exp (((ξ * ((a : ℝ) / (2 : ℝ) ^ k) : ℝ) : ℂ) * Complex.I)‖
            ≤ 1 * 1 * (B * (2 : ℝ) ^ (-((k : ℝ) * α / 2))) := by
                have h1 := mul_le_mul (norm_phiKer_le_one (ξ / (2 : ℝ) ^ (k + 1))) hmid_le
                  (norm_nonneg _) zero_le_one
                exact mul_le_mul h1 hrad (norm_nonneg _) (by positivity)
          _ = B * q2 ^ k := by rw [hq2_pow]; ring
  -- Bound partial sums ∑_{k < M} ‖cfLevel s (k + 1) ξ - cfLevel s k ξ‖ uniformly in M
  have hpartial : ∀ M : ℕ, ‖cfLevel s M ξ‖ ≤ Ctot * |ξ| ^ (-α / 2) := by
    intro M
    have htele : cfLevel s M ξ =
        cfLevel s 0 ξ + ∑ k ∈ Finset.range M, (cfLevel s (k + 1) ξ - cfLevel s k ξ) := by
      have h := Finset.sum_range_sub (fun k => cfLevel s k ξ) M
      rw [h]
      ring
    rw [htele]
    have h0 : ‖cfLevel s 0 ξ‖ ≤ 2 * |ξ| ^ (-α / 2) := by
      have hcf0 : cfLevel s 0 ξ = phiKer ξ := by
        simp [cfLevel, cantorSet, levelCard, levelExp_zero]
      rw [hcf0]
      refine (norm_phiKer_le_two_div hξ_ne).trans ?_
      rw [div_eq_mul_inv, ← Real.rpow_neg_one |ξ|]
      have : |ξ| ^ (-1 : ℝ) ≤ |ξ| ^ (-α / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      linarith
    have hsum_le : ‖∑ k ∈ Finset.range M, (cfLevel s (k + 1) ξ - cfLevel s k ξ)‖ ≤
        (8 + 4 * B * q1 / (q1 - 1) + 2 * B / (1 - q2)) * |ξ| ^ (-α / 2) := by
      -- Split each term into the 3 nonnegative pieces
      have hterm_add : ∀ k ∈ Finset.range M,
          ‖cfLevel s (k + 1) ξ - cfLevel s k ξ‖ ≤
            (if (2 : ℝ) ^ k ≤ Real.sqrt |ξ| then (2 : ℝ) ^ (k + 2) / |ξ| else 0) +
            (if k ≤ K then (4 * B / |ξ|) * q1 ^ k else 0) +
            (if K < k then B * q2 ^ k else 0) := by
        intro k _
        refine (hstep_bound k).trans ?_
        by_cases h1 : (2 : ℝ) ^ k ≤ Real.sqrt |ξ|
        · simp only [h1, ↓reduceIte]
          have ha : 0 ≤ if k ≤ K then (4 * B / |ξ|) * q1 ^ k else 0 := by split_ifs <;> positivity
          have hb : 0 ≤ if K < k then B * q2 ^ k else 0 := by split_ifs <;> positivity
          linarith
        · by_cases h2 : k ≤ K
          · simp only [h1, h2, ↓reduceIte, not_lt.mpr h2, zero_add, add_zero, le_refl]
          · have h2' : K < k := Nat.lt_of_not_le h2
            simp only [h1, h2, h2', ↓reduceIte, zero_add, le_refl]
      have hsum3 : ‖∑ k ∈ Finset.range M, (cfLevel s (k + 1) ξ - cfLevel s k ξ)‖ ≤
          (∑ k ∈ Finset.range M, if (2 : ℝ) ^ k ≤ Real.sqrt |ξ| then (2 : ℝ) ^ (k + 2) / |ξ| else 0) +
          (∑ k ∈ Finset.range M, if k ≤ K then (4 * B / |ξ|) * q1 ^ k else 0) +
          (∑ k ∈ Finset.range M, if K < k then B * q2 ^ k else 0) := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum hterm_add).trans (le_of_eq ?_)
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      refine hsum3.trans ?_
      -- Piece 1: ∑_{2^k ≤ √|ξ|} 2^(k+2) / |ξ| ≤ 8 * |ξ|^(-α/2)
      have hp1 : (∑ k ∈ Finset.range M,
          if (2 : ℝ) ^ k ≤ Real.sqrt |ξ| then (2 : ℝ) ^ (k + 2) / |ξ| else 0) ≤
          8 * |ξ| ^ (-α / 2) := by
        -- Find largest k with 2^k ≤ √|ξ| via Finset filter
        set F := (Finset.range M).filter fun k => (2 : ℝ) ^ k ≤ Real.sqrt |ξ|
        rw [← Finset.sum_filter]
        change ∑ k ∈ F, (2 : ℝ) ^ (k + 2) / |ξ| ≤ 8 * |ξ| ^ (-α / 2)
        by_cases hFe : F = ∅
        · rw [hFe, Finset.sum_empty]; positivity
        have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFe
        set m := F.max' hFne
        have hm : (2 : ℝ) ^ m ≤ Real.sqrt |ξ| := (Finset.mem_filter.mp (F.max'_mem hFne)).2
        have hFsub : F ⊆ Finset.range (m + 1) := fun k hk =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (F.le_max' k hk))
        have hsum_m : ∑ k ∈ F, (2 : ℝ) ^ (k + 2) / |ξ| ≤
            ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ (k + 2) / |ξ| :=
          Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ => by positivity
        have hgeom_m : ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ (k + 2) / |ξ| ≤
            8 * (2 : ℝ) ^ m / |ξ| := by
          have h1 : ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ (k + 2) / |ξ| =
              (4 / |ξ|) * ∑ k ∈ Finset.range (m + 1), (2 : ℝ) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [pow_add, show (2 : ℝ) ^ 2 = 4 by norm_num]; ring
          rw [h1, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]
          have hpow : (2 : ℝ) ^ (m + 1) - 1 ≤ 2 * (2 : ℝ) ^ m := by
            rw [pow_succ]; linarith
          calc (4 / |ξ|) * (((2 : ℝ) ^ (m + 1) - 1) / (2 - 1))
              ≤ (4 / |ξ|) * (2 * (2 : ℝ) ^ m) := by
                  rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one]
                  exact mul_le_mul_of_nonneg_left hpow (by positivity)
            _ = 8 * (2 : ℝ) ^ m / |ξ| := by ring
        have hsqrt_div : 8 * (2 : ℝ) ^ m / |ξ| ≤ 8 * |ξ| ^ (-α / 2) := by
          have h1 : 8 * (2 : ℝ) ^ m / |ξ| ≤ 8 * Real.sqrt |ξ| / |ξ| := by gcongr
          refine h1.trans ?_
          have h2 : Real.sqrt |ξ| / |ξ| = |ξ| ^ (-(1 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_sub_one hξ_pos.ne']
            congr 1; ring
          rw [mul_div_assoc, h2]
          have h3 : |ξ| ^ (-(1 : ℝ) / 2) ≤ |ξ| ^ (-α / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
          linarith
        exact (hsum_m.trans hgeom_m).trans hsqrt_div
      -- Piece 2: ∑_{k ≤ K} (4B/|ξ|) q1^k ≤ (4 B q1 / (q1 - 1)) * |ξ|^(-α/2)
      have hp2 : (∑ k ∈ Finset.range M, if k ≤ K then (4 * B / |ξ|) * q1 ^ k else 0) ≤
          (4 * B * q1 / (q1 - 1)) * |ξ| ^ (-α / 2) := by
        rw [← Finset.sum_filter]
        have hsub : (Finset.range M).filter (· ≤ K) ⊆ Finset.range (K + 1) := fun k hk =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
        have h1 : ∑ k ∈ (Finset.range M).filter (· ≤ K), (4 * B / |ξ|) * q1 ^ k ≤
            ∑ k ∈ Finset.range (K + 1), (4 * B / |ξ|) * q1 ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        refine h1.trans ?_
        rw [← Finset.mul_sum, geom_sum_eq hq1_gt1.ne']
        have hq1_le : (q1 ^ (K + 1) - 1) / (q1 - 1) ≤ q1 * q1 ^ K / (q1 - 1) := by
          refine div_le_div_of_nonneg_right ?_ (by linarith)
          rw [pow_succ]; linarith
        have hq1K : q1 ^ K ≤ |ξ| ^ (1 - α / 2) := by
          have h1 : q1 ^ K = ((2 : ℝ) ^ K) ^ (1 - α / 2) := by
            rw [← Real.rpow_natCast q1 K]
            simp only [q1]
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (1 - α / 2) (K : ℝ),
              Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
          rw [h1]
          exact Real.rpow_le_rpow (by positivity) hK_lo (by linarith)
        have hdiv_pow : |ξ| ^ (1 - α / 2) / |ξ| = |ξ| ^ (-α / 2) := by
          rw [← Real.rpow_sub_one hξ_pos.ne']
          congr 1; ring
        calc (4 * B / |ξ|) * ((q1 ^ (K + 1) - 1) / (q1 - 1))
            ≤ (4 * B / |ξ|) * (q1 * q1 ^ K / (q1 - 1)) :=
                mul_le_mul_of_nonneg_left hq1_le (by positivity)
          _ ≤ (4 * B / |ξ|) * (q1 * |ξ| ^ (1 - α / 2) / (q1 - 1)) := by
                have hpos_q1 : 0 ≤ q1 / (q1 - 1) := by
                  exact div_nonneg (by positivity) (by linarith)
                gcongr
          _ = (4 * B * q1 / (q1 - 1)) * (|ξ| ^ (1 - α / 2) / |ξ|) := by ring
          _ = (4 * B * q1 / (q1 - 1)) * |ξ| ^ (-α / 2) := by rw [hdiv_pow]
      -- Piece 3: ∑_{K < k < M} B q2^k ≤ (2 B / (1 - q2)) * |ξ|^(-α/2)
      have hp3 : (∑ k ∈ Finset.range M, if K < k then B * q2 ^ k else 0) ≤
          (2 * B / (1 - q2)) * |ξ| ^ (-α / 2) := by
        rw [← Finset.sum_filter]
        have hsub : (Finset.range M).filter (fun k => K < k) ⊆
            (Finset.range M).image (fun j => K + 1 + j) := by
          intro k hk
          have hk1 : k < M := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
          have hk2 : K < k := (Finset.mem_filter.mp hk).2
          exact Finset.mem_image.mpr ⟨k - (K + 1), Finset.mem_range.mpr (by omega), by omega⟩
        have h1 : ∑ k ∈ (Finset.range M).filter (fun k => K < k), B * q2 ^ k ≤
            ∑ k ∈ (Finset.range M).image (fun j => K + 1 + j), B * q2 ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        refine h1.trans ?_
        rw [Finset.sum_image (fun a _ b _ hab => by omega)]
        have hfact : ∑ j ∈ Finset.range M, B * q2 ^ (K + 1 + j) =
            B * q2 ^ (K + 1) * ∑ j ∈ Finset.range M, q2 ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
        rw [hfact, geom_sum_eq hq2_lt1.ne]
        have hgeom_le : (q2 ^ M - 1) / (q2 - 1) ≤ 1 / (1 - q2) := by
          have hrew : (q2 ^ M - 1) / (q2 - 1) = (1 - q2 ^ M) / (1 - q2) := by
            have hne : q2 - 1 ≠ 0 := by linarith
            have hne2 : 1 - q2 ≠ 0 := by linarith
            field_simp [hne, hne2]; ring
          rw [hrew]
          refine div_le_div_of_nonneg_right ?_ (by linarith)
          linarith [pow_nonneg hq2_pos.le M]
        have hq2K : q2 ^ (K + 1) ≤ |ξ| ^ (-α / 2) := by
          have h1 : q2 ^ (K + 1) = ((2 : ℝ) ^ (K + 1)) ^ (-α / 2) := by
            rw [← Real.rpow_natCast q2 (K + 1)]
            simp only [q2]
            rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast (2 : ℝ) (K + 1),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            congr 1; ring
          rw [h1, show -α / 2 = -(α / 2) by ring, Real.rpow_neg (by positivity),
            Real.rpow_neg hξ_pos.le]
          exact inv_anti₀ (Real.rpow_pos_of_pos hξ_pos _)
            (Real.rpow_le_rpow hξ_pos.le hK_hi.le (by positivity))
        calc B * q2 ^ (K + 1) * ((q2 ^ M - 1) / (q2 - 1))
            ≤ B * |ξ| ^ (-α / 2) * (1 / (1 - q2)) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hq2K hB_pos.le)
                  hgeom_le ?_ (by positivity)
                have hrew : (q2 ^ M - 1) / (q2 - 1) = (1 - q2 ^ M) / (1 - q2) := by
                  have hne : q2 - 1 ≠ 0 := by linarith
                  have hne2 : 1 - q2 ≠ 0 := by linarith
                  field_simp [hne, hne2]; ring
                rw [hrew]
                exact div_nonneg (by linarith [pow_le_one₀ hq2_pos.le hq2_lt1.le (n := M)]) (by linarith)
          _ ≤ (2 * B / (1 - q2)) * |ξ| ^ (-α / 2) := by
                have hpos_r : 0 ≤ B * |ξ| ^ (-α / 2) / (1 - q2) := by
                  exact div_nonneg (by positivity) (by linarith)
                have heq : B * |ξ| ^ (-α / 2) * (1 / (1 - q2)) = B * |ξ| ^ (-α / 2) / (1 - q2) := by ring
                have heq2 : (2 * B / (1 - q2)) * |ξ| ^ (-α / 2) = 2 * (B * |ξ| ^ (-α / 2) / (1 - q2)) := by ring
                linarith
      linarith
    calc ‖cfLevel s 0 ξ + ∑ k ∈ Finset.range M, (cfLevel s (k + 1) ξ - cfLevel s k ξ)‖
        ≤ ‖cfLevel s 0 ξ‖ + ‖∑ k ∈ Finset.range M, (cfLevel s (k + 1) ξ - cfLevel s k ξ)‖ :=
            norm_add_le _ _
      _ ≤ 2 * |ξ| ^ (-α / 2) + (8 + 4 * B * q1 / (q1 - 1) + 2 * B / (1 - q2)) * |ξ| ^ (-α / 2) := by
            linarith
      _ = Ctot * |ξ| ^ (-α / 2) := by simp only [Ctot]; ring
  -- Pass to limit M → ∞ using norm_charFun_sub_cfLevel_le
  have hlim_bound : ‖charFun (cantorMeasure hs0 hs1) ξ‖ ≤ Ctot * |ξ| ^ (-α / 2) := by
    have htend : Tendsto (fun M : ℕ => ‖cfLevel s M ξ‖) atTop
        (𝓝 ‖charFun (cantorMeasure hs0 hs1) ξ‖) := by
      have hcf_tend : Tendsto (fun M : ℕ => cfLevel s M ξ) atTop
          (𝓝 (charFun (cantorMeasure hs0 hs1) ξ)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hpow0 : Tendsto (fun M : ℕ => 2 * |ξ| * ((1 / 2 : ℝ) ^ M)) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := 2 * |ξ|)).mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
        rcases (hpow0.eventually (gt_mem_nhds hε)).exists_forall_of_atTop with ⟨N, hN⟩
        refine ⟨N, fun M hM => ?_⟩
        rw [dist_comm, dist_eq_norm]
        refine lt_of_le_of_lt (norm_charFun_sub_cfLevel_le hs0 hs1 M ξ) ?_
        have heq : 2 * |ξ| / (2 : ℝ) ^ M = 2 * |ξ| * ((1 / 2 : ℝ) ^ M) := by
          rw [one_div, inv_pow, div_eq_mul_inv]
        rw [heq]
        exact hN M hM
      exact hcf_tend.norm
    exact le_of_tendsto htend (Eventually.of_forall hpartial)
  refine hlim_bound.trans ?_
  have hCtot_pos : 0 ≤ Ctot := by
    have h1 : 0 < q1 - 1 := by linarith
    have h2 : 0 < 1 - q2 := by linarith
    have h3 : 0 ≤ 4 * B * q1 / (q1 - 1) := div_nonneg (by positivity) h1.le
    have h4 : 0 ≤ 2 * B / (1 - q2) := div_nonneg (by positivity) h2.le
    dsimp [Ctot]; linarith
  have hpow_le : |ξ| ^ (-α / 2) ≤ |ξ| ^ (-t / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  exact mul_le_mul_of_nonneg_left hpow_le hCtot_pos

/-- Exact Fourier dimension of `cantorA s`: `HasFourierDimension (cantorA s) s`. -/
theorem cantorA_fourier {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    HasFourierDimension (cantorA s) s := by
  refine ⟨cantorA_measurableSet s, ?_, ?_⟩
  · intro t ht
    rcases ht with ⟨htIcc, μ', hprob', hsupp', hO'⟩
    exact @cantorA_fourier_upper s hs0 hs1 t htIcc μ' hprob' hsupp' hO'
  · intro b hb
    by_contra hlt
    push Not at hlt
    set t : ℝ := max 0 ((b + s) / 2)
    have ht0 : 0 ≤ t := le_max_left _ _
    have hts : t < s := max_lt hs0 (by linarith)
    have ht_gt_b : b < t := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have ht_mem : t ∈ {t : ℝ | t ∈ Icc (0 : ℝ) 1 ∧
        ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ.support ⊆ cantorA s ∧
          Asymptotics.IsBigO (cocompact ℝ) (charFun μ) (fun ξ : ℝ => |ξ| ^ (-t / 2))} :=
      ⟨⟨ht0, hts.le.trans hs1.le⟩, cantorMeasure hs0 hs1, cantorMeasure_isProb hs0 hs1,
        cantorMeasure_support_subset hs0 hs1, cantorMeasure_fourier_decay hs0 hs1 ht0 hts⟩
    exact not_lt_of_ge (hb ht_mem) ht_gt_b

/-- Main interior case `0 < s < 1`. -/
theorem case_interior {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ A : Set ℝ, HasFourierDimension A s ∧ dimH A = ENNReal.ofReal s ∧
      HasMinkowskiDimension A s :=
  ⟨cantorA s, cantorA_fourier hs0 hs1, cantorA_dimH hs0 hs1, cantorA_minkowski hs0 hs1⟩

end MO371960


theorem OMA.solution : type_of% @OMA.S_mo_371960.main := by
  intro s ⟨hs0, hs1⟩
  rcases lt_or_eq_of_le hs0 with hs0' | rfl
  · rcases lt_or_eq_of_le hs1 with hs1' | rfl
    · exact MO371960.case_interior hs0' hs1'
    · exact MO371960.case_one
  · exact MO371960.case_zero
