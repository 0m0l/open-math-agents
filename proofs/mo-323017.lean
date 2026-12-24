import OMAStatements.S_mo_323017

open Filter MeasureTheory Finset
open scoped Real ComplexConjugate Topology ENNReal NNReal
open OMA.S_mo_323017

noncomputable section

private theorem sign_even (n : ℕ) : sign (2 * n) = sign n := by
  by_cases hn : n = 0
  · simp [hn]
  · have h : 2 * n ≠ 0 := by omega
    rw [sign]
    rw [if_neg h, if_pos (by omega : 2 * n % 2 = 0)]
    congr 1; omega

private theorem sign_odd (n : ℕ) : sign (2 * n + 1) = -sign n := by
  rw [sign]
  rw [if_neg (by omega), if_neg (by omega)]
  congr 2; omega

private theorem sign_sq (n : ℕ) : sign n * sign n = 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n = 0
    · simp [h, sign]
    by_cases hp : n % 2 = 0
    · have he : n = 2 * (n / 2) := by omega
      rw [he, sign_even]
      exact ih _ (by omega)
    · have ho : n = 2 * (n / 2) + 1 := by omega
      rw [ho, sign_odd, neg_mul_neg]
      exact ih _ (by omega)

private theorem abs_sign (n : ℕ) : |sign n| = 1 := by
  have he := sign_sq n
  rcases le_total (sign n) 0 with hp | hp
  · rw [abs_of_nonpos hp]
    nlinarith
  · rw [abs_of_nonneg hp]
    nlinarith

private def corr (k n : ℕ) : ℝ :=
  ∑ i ∈ range n, sign i * sign (i + k)

private theorem corr_succ (k n : ℕ) :
    corr k (n + 1) = corr k n + sign n * sign (n + k) :=
  Finset.sum_range_succ _ _

private theorem corr_zero (n : ℕ) : corr 0 n = n := by
  simp [corr, sign_sq]

private theorem corr_even (k n : ℕ) : corr (2 * k) (2 * n) = 2 * corr k n := by
  induction n with
  | zero => simp [corr]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, corr_succ, corr_succ, corr_succ, ih]
    rw [show 2 * n + (2 * k) = 2 * (n + k) by omega,
      show 2 * n + 1 + 2 * k = 2 * (n + k) + 1 by omega,
      sign_even, sign_even, sign_odd, sign_odd]
    ring

private theorem corr_odd (k n : ℕ) :
    corr (2 * k + 1) (2 * n) = -corr k n - corr (k + 1) n := by
  induction n with
  | zero => simp [corr]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, corr_succ, corr_succ,
      corr_succ, corr_succ, ih]
    rw [show 2 * n + (2 * k + 1) = 2 * (n + k) + 1 by omega,
      show 2 * n + 1 + (2 * k + 1) = 2 * (n + (k + 1)) by omega,
      sign_even, sign_odd, sign_odd, sign_even]
    ring

private theorem squeeze_corr {k : ℕ} {a C : ℝ} (hC : 0 ≤ C)
    (h : ∀ n : ℕ, |corr k n - (n : ℝ) * a| ≤ C * Real.sqrt n) :
    Tendsto (fun n : ℕ => corr k n / (n : ℝ)) atTop (𝓝 a) := by
  have hlim : Tendsto (fun n : ℕ => C / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn₀
  have hnsq : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn₀.le
  specialize hN n (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hC hs.le)] at hN
  rw [Real.dist_eq, show corr k n / (n : ℝ) - a =
    (corr k n - (n : ℝ) * a) / (n : ℝ) by field_simp, abs_div, abs_of_pos hn₀]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (h n) hn₀.le)
  calc
    C * Real.sqrt n / (n : ℝ) =
        C * Real.sqrt n / (Real.sqrt n * Real.sqrt n) :=
      congrArg (fun x : ℝ => C * Real.sqrt n / x) hnsq.symm
    _ = C / Real.sqrt n := by field_simp
    _ < ε := hN

private theorem corr_one_bound (n : ℕ) :
    |corr 1 n - (n : ℝ) * (-1/3)| ≤ 6 * Real.sqrt n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [corr]
    let m := n / 2
    have hm : m < n := by dsimp [m]; omega
    have hm' := ih m hm
    have hc : corr 1 (2 * m) - ((2 * m : ℕ) : ℝ) * (-1/3) =
        -(corr 1 m - (m : ℝ) * (-1/3)) := by
      have h := corr_odd 0 m
      norm_num only [mul_zero, zero_add] at h
      rw [h, corr_zero]
      push_cast
      ring
    rcases (show n = 2 * m ∨ n = 2 * m + 1 by dsimp [m]; omega) with he | ho
    · rw [he, hc, abs_neg]
      calc
        _ ≤ 6 * Real.sqrt m := hm'
        _ ≤ _ := by gcongr; omega
    · have hstep : |sign (2 * m) * sign (2 * m + 1) - (-1/3)| ≤ 2 := by
        apply le_trans (abs_sub _ _)
        rw [abs_mul, abs_sign, abs_sign]
        norm_num
      rw [ho, corr_succ]
      have hsplit : corr 1 (2 * m) + sign (2 * m) * sign (2 * m + 1) -
            ((2 * m + 1 : ℕ) : ℝ) * (-1/3) =
          (corr 1 (2 * m) - ((2 * m : ℕ) : ℝ) * (-1/3)) +
          (sign (2 * m) * sign (2 * m + 1) - (-1/3)) := by push_cast; ring
      rw [hsplit]
      apply le_trans (abs_add_le ..)
      rw [hc, abs_neg]
      apply le_trans (add_le_add hm' hstep)
      have hs : Real.sqrt m + 1/3 ≤ Real.sqrt ((2 * m + 1 : ℕ) : ℝ) := by
        apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
        push_cast
        have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ m by positivity)
        nlinarith [sq_nonneg (Real.sqrt m - 1/3)]
      linarith

private theorem extend_corr_bound (k : ℕ) (a C : ℝ) (hC : 0 ≤ C)
    (h : ∀ m : ℕ, |corr k (2 * m) - ((2 * m : ℕ) : ℝ) * a| ≤ C * Real.sqrt m) :
    ∀ n : ℕ, |corr k n - (n : ℝ) * a| ≤ (C + (1 + |a|)) * Real.sqrt n := by
  intro n
  let m := n / 2
  have hm : Real.sqrt m ≤ Real.sqrt n := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast (show m ≤ n by dsimp [m]; omega)
  rcases (show n = 2 * m ∨ n = 2 * m + 1 by dsimp [m]; omega) with he | ho
  · exact (he ▸ h m).trans
      ((mul_le_mul_of_nonneg_left hm hC).trans
        (mul_le_mul_of_nonneg_right (by have := abs_nonneg a; linarith) (Real.sqrt_nonneg _)))
  · have hs : 1 ≤ Real.sqrt n := by
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      exact_mod_cast (show 1 ≤ n by omega)
    have hsplit : corr k n - (n : ℝ) * a =
        (corr k (2 * m) - ((2 * m : ℕ) : ℝ) * a) +
        (sign (2 * m) * sign (2 * m + k) - a) := by
      rw [ho, corr_succ]
      push_cast
      ring
    have hstep : |sign (2 * m) * sign (2 * m + k) - a| ≤ 1 + |a| := by
      apply le_trans (abs_sub _ _)
      simp [abs_mul, abs_sign]
    rw [hsplit]
    calc
      _ ≤ C * Real.sqrt m + (1 + |a|) := (abs_add_le ..).trans (add_le_add (h m) hstep)
      _ ≤ C * Real.sqrt n + (1 + |a|) * Real.sqrt n :=
        add_le_add (mul_le_mul_of_nonneg_left hm hC) (le_mul_of_one_le_right (by positivity) hs)
      _ = _ := by ring

private theorem correlation_bound (k : ℕ) :
    ∃ a C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |corr k n - (n : ℝ) * a| ≤ C * Real.sqrt n := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases (show k = 0 ∨ k = 1 ∨ 1 < k by omega) with rfl | rfl | hk
    · exact ⟨1, 0, le_rfl, by simp [corr_zero]⟩
    · exact ⟨-1/3, 6, by norm_num, corr_one_bound⟩
    let j := k / 2
    obtain ⟨a, C, hC, ha⟩ := ih j (by dsimp [j]; omega)
    rcases (show k = 2 * j ∨ k = 2 * j + 1 by dsimp [j]; omega) with he | ho
    · refine ⟨a, 2 * C + (1 + |a|), by positivity,
        extend_corr_bound k a (2 * C) (by positivity) ?_⟩
      intro m
      rw [he, corr_even]
      push_cast
      rw [show 2 * corr j m - 2 * (m : ℝ) * a = 2 * (corr j m - (m : ℝ) * a) by ring]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
      gcongr
      exact ha m
    · obtain ⟨b, D, hD, hb⟩ := ih (j + 1) (by dsimp [j]; omega)
      refine ⟨-(a + b)/2, C + D + (1 + |-(a + b)/2|), by positivity,
        extend_corr_bound k (-(a + b)/2) (C + D) (by positivity) ?_⟩
      intro m
      rw [ho, corr_odd]
      push_cast
      rw [show -corr j m - corr (j + 1) m - 2 * (m : ℝ) * (-(a+b)/2) =
        -(corr j m - (m : ℝ)*a) + -(corr (j + 1) m - (m : ℝ)*b) by ring]
      apply le_trans (abs_add_le ..)
      rw [abs_neg, abs_neg, add_mul]
      exact add_le_add (ha m) (hb m)

private theorem correlation_tendsto (k : ℕ) :
    ∃ a : ℝ, Tendsto (fun n : ℕ => corr k n / (n : ℝ)) atTop (𝓝 a) := by
  obtain ⟨a, C, hC, h⟩ := correlation_bound k
  exact ⟨a, squeeze_corr hC h⟩

private abbrev H : Measure Phase := AddCircle.haarAddCircle

private theorem integral_fourier (k : ℤ) :
    (∫ q, fourier k q ∂H) = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · simp [hk]
  · exact integral_eq_zero_of_add_right_eq_neg (μ := H)
      (fourier_add_half_inv_index hk (by positivity))

private theorem amplitude_continuous (N : ℕ) : Continuous (amplitude N) := by
  exact continuous_finsetSum _ (fun j _ => continuous_const.mul (fourier _).continuous)

private theorem intensity_continuous (N : ℕ) : Continuous (intensity N) :=
  (Complex.continuous_normSq.comp (amplitude_continuous N)).div_const _

private theorem intensity_nonneg (N : ℕ) (q : Phase) : 0 ≤ intensity N q :=
  div_nonneg (Complex.normSq_nonneg _) (Nat.cast_nonneg _)

/-- Pairing the two sums in the squared amplitude gives a single diagonal. -/
private theorem mode_diagonal (k : ℕ) (N : ℕ) :
    (∫ q, (intensity N q : ℂ) * fourier (k : ℤ) q ∂H) =
      (∑ i ∈ range (N - k), (sign (i + 1) * sign (i + k + 1) : ℝ) : ℂ) / N := by
  classical
  have hexpand (q : Phase) : (intensity N q : ℂ) * fourier (k : ℤ) q =
      (∑ i ∈ range N, ∑ j ∈ range N,
        ((sign (i + 1) * sign (j + 1) : ℝ) : ℂ) *
          fourier ((i : ℤ) + (k : ℤ) - j) q) / N := by
    rw [intensity, Complex.ofReal_div, Complex.ofReal_natCast, ← Complex.mul_conj]
    rw [div_mul_eq_mul_div]
    congr 1
    unfold amplitude
    simp only [map_sum, map_mul, Complex.conj_ofReal, ← fourier_neg]
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [show (i : ℤ) + (k : ℤ) - j = ((i : ℤ) + 1) + -((j : ℤ) + 1) + k by ring]
    simp only [fourier_add, Complex.ofReal_mul]
    ring
  simp_rw [hexpand]
  rw [integral_div]
  have hi (i j : ℕ) : Integrable
      (fun q : Phase => ((sign (i + 1) * sign (j + 1) : ℝ) : ℂ) *
        fourier ((i : ℤ) + (k : ℤ) - j) q) H :=
    (continuous_const.mul (fourier _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he (i j : ℕ) : (∫ q : Phase,
      ((sign (i + 1) * sign (j + 1) : ℝ) : ℂ) *
        fourier ((i : ℤ) + (k : ℤ) - j) q ∂H) =
        if i + k = j then ((sign (i + 1) * sign (j + 1) : ℝ) : ℂ) else 0 := by
    rw [integral_const_mul, integral_fourier]
    have hj : (i : ℤ) + (k : ℤ) - j = 0 ↔ i + k = j := by omega
    rw [if_congr hj rfl rfl]
    split_ifs <;> simp
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), he]
  congr 1
  have hsingle (i : ℕ) :
      (∑ j ∈ range N, if i + k = j then ((sign (i + 1) * sign (j + 1) : ℝ) : ℂ) else 0) =
        if i + k < N then ((sign (i + 1) * sign (i + k + 1) : ℝ) : ℂ) else 0 := by
    by_cases h : i + k < N
    · rw [if_pos h, sum_eq_single (i + k)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp [h]
    · rw [if_neg h]
      apply sum_eq_zero
      intro j hj
      have hne : i + k ≠ j := by simp only [mem_range] at hj; omega
      simp [hne]
  simp only [hsingle]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  omega

private theorem intensity_mode_nonneg_index (k : ℕ) : ∃ a : ℂ,
    Tendsto (fun N : ℕ => ∫ q, (intensity N q : ℂ) * fourier (k : ℤ) q ∂H)
      atTop (𝓝 a) := by
  obtain ⟨a, ha⟩ := correlation_tendsto k
  have hm : Tendsto (fun N : ℕ => N - k + 1) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b + k, fun n hn => by omega⟩
  have hquot : Tendsto (fun N : ℕ => ((N - k + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have hc : Tendsto (fun N : ℕ => (1 - (k : ℝ)) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine (show Tendsto (fun N : ℕ => 1 + (1 - (k : ℝ)) / (N : ℝ)) atTop (𝓝 1) by
      simpa using tendsto_const_nhds.add hc).congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 k)] with N hN
    rw [Nat.cast_add, Nat.cast_sub (by omega : k ≤ N)]
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    field_simp
    ring
  have hconst : Tendsto (fun N : ℕ => corr k 1 / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine ⟨(a : ℂ), (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (show Tendsto (fun N : ℕ =>
          corr k (N - k + 1) / ((N - k + 1 : ℕ) : ℝ) *
            (((N - k + 1 : ℕ) : ℝ) / (N : ℝ)) - corr k 1 / (N : ℝ)) atTop (𝓝 a) by
          simpa using ((ha.comp hm).mul hquot).sub hconst)).congr' ?_⟩
  filter_upwards [] with N
  rw [mode_diagonal]
  have hs : ((N - k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  change Complex.ofReal (corr k (N - k + 1) / ((N - k + 1 : ℕ) : ℝ) *
    (((N - k + 1 : ℕ) : ℝ) / (N : ℝ)) - corr k 1 / (N : ℝ)) = _
  have he : (∑ i ∈ range (N - k), sign (i + 1) * sign (i + k + 1)) =
      corr k (N - k + 1) - corr k 1 := by
    unfold corr
    rw [Finset.sum_range_succ', Finset.sum_range_one, add_sub_cancel_right]
    congr 1
    ext i
    rw [show i + 1 + k = i + k + 1 by omega]
  rw [div_mul_div_cancel₀ hs, ← sub_div, ← he]
  push_cast
  rfl

private theorem intensity_mode (k : ℤ) : ∃ a : ℂ,
    Tendsto (fun N : ℕ => ∫ q, (intensity N q : ℂ) * fourier k q ∂H)
      atTop (𝓝 a) := by
  by_cases hk : 0 ≤ k
  · rw [← Int.toNat_of_nonneg hk]
    exact intensity_mode_nonneg_index _
  · let j := (-k).toNat
    obtain ⟨a, ha⟩ := intensity_mode_nonneg_index j
    refine ⟨conj a, (Complex.continuous_conj.continuousAt.tendsto.comp ha).congr' ?_⟩
    filter_upwards [] with N
    change conj (∫ q, (intensity N q : ℂ) * fourier (j : ℤ) q ∂H) = _
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards [] with q
    rw [map_mul, Complex.conj_ofReal, ← fourier_neg]
    have hj : (j : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    rw [hj, neg_neg]

private theorem intensity_mass {N : ℕ} (hN : N ≠ 0) : (∫ q, intensity N q ∂H) = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one, ← integral_complex_ofReal]
  have h := mode_diagonal 0 N
  simp only [Nat.cast_zero, fourier_zero, mul_one, Nat.sub_zero, add_zero, sign_sq,
    sum_const, card_range, nsmul_eq_mul] at h
  simp [div_self (show (N : ℂ) ≠ 0 by exact_mod_cast hN)] at h
  exact h

private def density (N : ℕ) (q : Phase) : ℝ≥0 := ⟨intensity N q, intensity_nonneg N q⟩

private theorem density_measurable (N : ℕ) : Measurable (density N) := by
  exact (intensity_continuous N).measurable.subtype_mk

private def positiveMeasure (N : ℕ) (h : N ≠ 0) : ProbabilityMeasure Phase :=
  ⟨H.withDensity (fun q => (density N q : ℝ≥0∞)), ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hd (q : Phase) : (density N q : ℝ≥0∞) = ENNReal.ofReal (intensity N q) := by
      exact (ENNReal.ofReal_eq_coe_nnreal (intensity_nonneg N q)).symm
    simp only [hd]
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((intensity_continuous N).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall (intensity_nonneg N)), intensity_mass h, ENNReal.ofReal_one]⟩⟩

private def measures (N : ℕ) : ProbabilityMeasure Phase :=
  if h : N = 0 then ⟨H, inferInstance⟩ else positiveMeasure N h

private theorem integral_measures {N : ℕ} (hN : N ≠ 0) (f : Phase → ℂ) :
    (∫ q, f q ∂(measures N : Measure Phase)) = ∫ q, (intensity N q : ℂ) * f q ∂H := by
  have hm : measures N = positiveMeasure N hN := dif_neg hN
  rw [hm]
  change (∫ q, f q ∂(H.withDensity fun q => (density N q : ℝ≥0∞))) = _
  rw [integral_withDensity_eq_integral_smul (density_measurable N)]
  exact integral_congr_ae (Eventually.of_forall (fun _ => rfl))

private def evaluate (μ : Measure Phase) [IsFiniteMeasure μ] :
    C(Phase, ℂ) →L[ℂ] ℂ :=
  (L1.integralCLM' ℂ).comp (ContinuousMap.toLp 1 μ ℂ)

private theorem evaluate_apply (μ : Measure Phase) [IsFiniteMeasure μ] (f : C(Phase, ℂ)) :
    evaluate μ f = ∫ q, f q ∂μ := by
  rw [evaluate, ContinuousLinearMap.comp_apply, ← L1.integral_eq']
  rw [integral_eq f (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  rfl

private def fourierMoments (μ : ProbabilityMeasure Phase) (k : ℤ) : ℂ :=
  ∫ q, fourier k q ∂(μ : Measure Phase)

private theorem spectrum_continuous : Continuous fourierMoments := by
  apply continuous_pi
  intro k
  rw [continuous_iff_continuousAt]
  intro μ
  exact (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1
    continuous_id.continuousAt (BoundedContinuousFunction.mkOfCompact (fourier k))

private theorem spectrum_injective : Function.Injective fourierMoments := by
  intro μ ν h
  have hEq : Set.EqOn (evaluate (μ : Measure Phase)) (evaluate (ν : Measure Phase))
      (Set.range (@fourier (2 * π))) := by
    rintro - ⟨k, rfl⟩
    simp only [evaluate_apply]
    exact congrFun h k
  have heq : ∀ f : C(Phase, ℂ),
      evaluate (μ : Measure Phase) f = evaluate (ν : Measure Phase) f := by
    have hs : Set.EqOn (evaluate (μ : Measure Phase)) (evaluate (ν : Measure Phase))
        (Submodule.span ℂ (Set.range (@fourier (2 * π))) : Set C(Phase, ℂ)) := by
      intro f hf
      induction hf using Submodule.span_induction with
      | mem f hf => exact hEq hf
      | zero => simp
      | add f g hf hg ef eg => simp [ef, eg]
      | smul a f hf ef => simp [ef]
    have hc := hs.closure (evaluate (μ : Measure Phase)).continuous
      (evaluate (ν : Measure Phase)).continuous
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top] at hc
    exact fun f => hc (show f ∈ (⊤ : Submodule ℂ C(Phase, ℂ)) from trivial)
  have he : μ.toFiniteMeasure = ν.toFiniteMeasure := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    let g : C(Phase, ℂ) :=
      ⟨fun q => (f q : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
    have hg := heq g
    simp only [evaluate_apply, g, ContinuousMap.coe_mk, integral_complex_ofReal] at hg
    exact Complex.ofReal_injective hg
  exact ProbabilityMeasure.toMeasure_injective (congrArg (fun m : FiniteMeasure Phase => (m : Measure Phase)) he)

theorem OMA.solution : type_of% @OMA.S_mo_323017.main := by
  classical
  have hlim : ∀ k : ℤ, ∃ a : ℂ,
      Tendsto (fun N => fourierMoments (measures N) k) atTop (𝓝 a) := by
    intro k
    obtain ⟨a, ha⟩ := intensity_mode k
    refine ⟨a, ha.congr' ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    exact (integral_measures (by omega) _).symm
  choose a ha using hlim
  have ht : Tendsto (fourierMoments ∘ measures) atTop (𝓝 a) := tendsto_pi_nhds.2 ha
  have hclosed : IsClosed (Set.range fourierMoments) :=
    (isCompact_range spectrum_continuous).isClosed
  have hm : a ∈ Set.range fourierMoments := hclosed.mem_of_tendsto ht (Eventually.of_forall fun n => ⟨_, rfl⟩)
  obtain ⟨μ, hμ⟩ := hm
  refine ⟨μ, fun f => ?_⟩
  have htμ : Tendsto measures atTop (𝓝 μ) := by
    apply (spectrum_continuous.isClosedEmbedding spectrum_injective).isEmbedding.tendsto_nhds_iff.2
    rwa [hμ]
  have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 htμ
    (BoundedContinuousFunction.mkOfCompact f)
  refine hf.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  exact integral_measures (by omega) f
