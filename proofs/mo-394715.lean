import OMAStatements.S_mo_394715

namespace OMA.P_mo_394715

open MeasureTheory Complex OMA.S_mo_394715
open scoped FourierTransform ContDiff

noncomputable section

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev L2E3 := Lp (α := E3) ℂ 2

private lemma unitCube_measurable (m : Fin 3 → ℤ) : MeasurableSet (unitCube m) := by
  rw [show unitCube m = ⋂ i : Fin 3, {x : E3 | (m i : ℝ) ≤ x i ∧ x i ≤ (m i : ℝ) + 1} by
    ext x; simp [unitCube]]
  exact MeasurableSet.iInter fun i =>
    (isClosed_Icc.preimage (EuclideanSpace.proj i).continuous).measurableSet

private lemma unitCube0_vol_lt_top : volume (unitCube (0 : Fin 3 → ℤ)) < ⊤ := by
  have hpre : unitCube (0 : Fin 3 → ℤ) =
      (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' Set.univ.pi (fun _ : Fin 3 => Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [unitCube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc,
      Pi.zero_apply, Int.cast_zero, zero_add]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

private lemma fourier_toLp_ae_eq {f : E3 → ℂ} (hf1 : Integrable f volume)
    (hf2 : MemLp f 2 volume) :
    (⇑(𝓕 (hf2.toLp f) : L2E3) : E3 → ℂ) =ᵐ[volume] 𝓕 f := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous (L := innerₗ E3)
      Real.continuous_fourierChar continuous_inner hf1
  refine ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (𝓕 (hf2.toLp f) : L2E3)).locallyIntegrable one_le_two)
    hcont.locallyIntegrable fun g hg hgc => ?_
  let gS : SchwartzMap E3 ℂ :=
    (hgc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  calc ∫ x, g x • (⇑(𝓕 (hf2.toLp f) : L2E3)) x
      = Lp.toTemperedDistribution (𝓕 (hf2.toLp f) : L2E3) gS := by
          rw [Lp.toTemperedDistribution_apply]
          exact integral_congr_ae (Filter.Eventually.of_forall fun _ => rfl)
    _ = ∫ x, (⇑(𝓕 gS : SchwartzMap E3 ℂ)) x • f x := by
          rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply,
            Lp.toTemperedDistribution_apply]
          exact integral_congr_ae (hf2.coeFn_toLp.mono fun _ hx => by dsimp only; rw [hx])
    _ = ∫ x, gS x • (𝓕 f) x := by
          have hsym : (innerₗ E3).flip = innerₗ E3 := by ext x y; exact real_inner_comm x y
          have hflip := VectorFourier.integral_fourierIntegral_smul_eq_flip
            (μ := volume) (ν := volume) (L := innerₗ E3)
            Real.continuous_fourierChar continuous_inner gS.integrable hf1
          rw [hsym] at hflip
          have hflip' : ∫ x, 𝓕 (⇑gS) x • f x = ∫ x, gS x • 𝓕 f x := hflip
          simpa [SchwartzMap.fourier_coe] using hflip'
    _ = ∫ x, g x • 𝓕 f x := rfl

private lemma int_exp_Icc_ortho (k : ℤ) :
    ∫ t in Set.Icc (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      if k = 0 then 1 else 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk]
    set c : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
    have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hk]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
          (Complex.exp (c * (t : ℂ))) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      simpa [mul_div_cancel_right₀ _ hc] using
        ((Complex.hasDerivAt_exp (c * (t : ℂ))).comp t h1).div_const c
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have h1 : Complex.exp c = 1 := by
      rw [show c = (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I]
    simp [h1]

private lemma norm_int_exp_Icc_ge {u : ℝ} (hu : |u| ≤ 1 / 2) :
    (1 / 4 : ℝ) ≤ ‖∫ t in Set.Icc (0 : ℝ) 1,
      Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (t : ℂ))‖ := by
  set I0 := ∫ t in Set.Icc (0 : ℝ) 1, Complex.exp (2 * Real.pi * Complex.I * (u : ℂ) * (t : ℂ))
  set rot : ℂ := Complex.exp (-(Real.pi * Complex.I * (u : ℂ)))
  have hrot : ‖rot‖ = 1 := by
    rw [show rot = Complex.exp ((((-Real.pi * u : ℝ) : ℂ) * Complex.I)) by
      dsimp [rot]; congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hmul : rot * I0 =
      ∫ t in Set.Icc (0 : ℝ) 1,
        Complex.exp ((((2 * Real.pi * u * (t - 1 / 2) : ℝ) : ℂ)) * Complex.I) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hint_exp : IntegrableOn
      (fun t : ℝ => Complex.exp ((((2 * Real.pi * u * (t - 1 / 2) : ℝ) : ℂ)) * Complex.I))
      (Set.Icc 0 1) volume := ContinuousOn.integrableOn_Icc (by fun_prop)
  have hre_eq : (rot * I0).re =
      ∫ t in Set.Icc (0 : ℝ) 1, Real.cos (2 * Real.pi * u * (t - 1 / 2)) := by
    change Complex.reCLM (rot * I0) = _
    rw [hmul, ← Complex.reCLM.integral_comp_comm hint_exp]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ =>
      Complex.exp_ofReal_mul_I_re _
  have habs_eq : ∀ t : ℝ, |2 * Real.pi * u * (t - 1 / 2)| = 2 * Real.pi * (|u| * |t - 1 / 2|) :=
    fun t => by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_pos Real.pi_pos, mul_assoc]
  have hnonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Real.cos (2 * Real.pi * u * (t - 1 / 2)) := fun t ht => by
    refine Real.cos_nonneg_of_mem_Icc (abs_le.mp ?_)
    have ht' : |t - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hprod : |u| * |t - 1 / 2| ≤ 1 / 4 := by nlinarith [abs_nonneg u, abs_nonneg (t - 1 / 2)]
    rw [habs_eq]; nlinarith [Real.pi_pos]
  have hmid : ∀ t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4),
      (1 / 2 : ℝ) ≤ Real.cos (2 * Real.pi * u * (t - 1 / 2)) := fun t ht => by
    have ht' : |t - 1 / 2| ≤ 1 / 4 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hprod : |u| * |t - 1 / 2| ≤ 1 / 8 := by nlinarith [abs_nonneg u, abs_nonneg (t - 1 / 2)]
    have habs : |2 * Real.pi * u * (t - 1 / 2)| ≤ Real.pi / 3 := by
      rw [habs_eq]; nlinarith [Real.pi_pos]
    calc (1 / 2 : ℝ) = Real.cos (Real.pi / 3) := Real.cos_pi_div_three.symm
      _ ≤ Real.cos |2 * Real.pi * u * (t - 1 / 2)| :=
          Real.antitoneOn_cos ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩
            ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
      _ = Real.cos (2 * Real.pi * u * (t - 1 / 2)) := Real.cos_abs _
  have hge : (1 / 4 : ℝ) ≤ (rot * I0).re := by
    rw [hre_eq]
    calc (1 / 4 : ℝ) = ∫ _ in Set.Icc (1 / 4 : ℝ) (3 / 4), (1 / 2 : ℝ) := by simp; norm_num
      _ ≤ ∫ t in Set.Icc (1 / 4 : ℝ) (3 / 4), Real.cos (2 * Real.pi * u * (t - 1 / 2)) :=
          MeasureTheory.setIntegral_mono_on (integrableOn_const (by simp))
            (ContinuousOn.integrableOn_Icc (by fun_prop)) measurableSet_Icc hmid
      _ ≤ ∫ t in Set.Icc (0 : ℝ) 1, Real.cos (2 * Real.pi * u * (t - 1 / 2)) :=
          MeasureTheory.setIntegral_mono_set (ContinuousOn.integrableOn_Icc (by fun_prop))
            (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Icc hnonneg)
            (Filter.Eventually.of_forall fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  calc (1 / 4 : ℝ) ≤ (rot * I0).re := hge
    _ ≤ ‖rot * I0‖ := Complex.re_le_norm _
    _ = ‖I0‖ := by rw [norm_mul, hrot, one_mul]

private def modeFn (k : Fin 3 → ℤ) (x : E3) : ℂ :=
  (unitCube (0 : Fin 3 → ℤ)).indicator
    (fun y => Complex.exp (2 * Real.pi * Complex.I *
      ((k 0 : ℂ) * (y 0 : ℂ) + (k 1 : ℂ) * (y 1 : ℂ) + (k 2 : ℂ) * (y 2 : ℂ)))) x
private lemma modeFn_norm (k : Fin 3 → ℤ) (x : E3) :
    ‖modeFn k x‖ = (unitCube (0 : Fin 3 → ℤ)).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ unitCube (0 : Fin 3 → ℤ)
  · simp only [modeFn, Set.indicator_of_mem hx]
    rw [show 2 * Real.pi * Complex.I *
        ((k 0 : ℂ) * (x 0 : ℂ) + (k 1 : ℂ) * (x 1 : ℂ) + (k 2 : ℂ) * (x 2 : ℂ)) =
        (((2 * Real.pi * ((k 0 : ℝ) * x 0 + (k 1 : ℝ) * x 1 + (k 2 : ℝ) * x 2) : ℝ) : ℂ) *
          Complex.I) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  · simp [modeFn, hx]
private lemma modeFn_memLp (k : Fin 3 → ℤ) : MemLp (modeFn k) 2 volume := by
  have hmeas := unitCube_measurable (0 : Fin 3 → ℤ)
  have hcont : Continuous (fun y : E3 => Complex.exp (2 * Real.pi * Complex.I *
      ((k 0 : ℂ) * (y 0 : ℂ) + (k 1 : ℂ) * (y 1 : ℂ) + (k 2 : ℂ) * (y 2 : ℂ)))) := by
    have hp : ∀ i : Fin 3, Continuous (fun y : E3 => (y i : ℂ)) := fun i =>
      Complex.continuous_ofReal.comp (EuclideanSpace.proj i).continuous
    fun_prop
  refine MemLp.of_le_mul (memLp_indicator_const 2 hmeas (1 : ℂ) (Or.inr unitCube0_vol_lt_top.ne))
    (hcont.aestronglyMeasurable.indicator hmeas) (c := 1) (Filter.Eventually.of_forall fun x => ?_)
  rw [modeFn_norm, one_mul]; by_cases hx : x ∈ unitCube (0 : Fin 3 → ℤ) <;> simp [hx]
private lemma modeFn_integrable (k : Fin 3 → ℤ) : Integrable (modeFn k) volume :=
  ((integrable_indicator_iff (unitCube_measurable 0)).mpr
    (integrableOn_const unitCube0_vol_lt_top.ne)).mono'
    (modeFn_memLp k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (modeFn_norm k x).le)

private def modeLp (k : Fin 3 → ℤ) : L2E3 := (modeFn_memLp k).toLp (modeFn k)
private lemma modeLp_coeFn (k : Fin 3 → ℤ) : (⇑(modeLp k) : E3 → ℂ) =ᵐ[volume] modeFn k :=
  (modeFn_memLp k).coeFn_toLp
private lemma mulCube_modeLp (k : Fin 3 → ℤ) : mulCube 0 (modeLp k) = modeLp k := by
  have hmem : MemLp ((unitCube (0 : Fin 3 → ℤ)).indicator (modeLp k)) 2 volume :=
    (Lp.memLp (modeLp k)).indicator (unitCube_measurable 0)
  rw [mulCube, dif_pos hmem]; apply Lp.ext
  filter_upwards [hmem.coeFn_toLp, modeLp_coeFn k] with x hx1 hx2
  rw [hx1]
  by_cases hx : x ∈ unitCube (0 : Fin 3 → ℤ)
  · rw [Set.indicator_of_mem hx]
  · rw [Set.indicator_of_notMem hx, hx2]; simp [modeFn, hx]

private lemma integral_modeFn_prod (f : Fin 3 → ℝ → ℂ) :
    ∫ x : E3, (unitCube (0 : Fin 3 → ℤ)).indicator (fun y => ∏ i : Fin 3, f i (y i)) x =
      ∏ i : Fin 3, ∫ t in Set.Icc (0 : ℝ) 1, f i t := by
  rw [← (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
    (fun y : E3 => (unitCube (0 : Fin 3 → ℤ)).indicator (fun z => ∏ i : Fin 3, f i (z i)) y)]
  have hrew : ∀ x : Fin 3 → ℝ,
      (unitCube (0 : Fin 3 → ℤ)).indicator (fun y : E3 => ∏ i : Fin 3, f i (y i)) (WithLp.toLp 2 x) =
      ∏ i : Fin 3, (Set.Icc (0 : ℝ) 1).indicator (f i) (x i) := fun x => by
    by_cases hx : ∀ i : Fin 3, (0 : ℝ) ≤ x i ∧ x i ≤ 1
    · rw [Set.indicator_of_mem (by simpa [unitCube] using hx)]
      exact Finset.prod_congr rfl fun i _ => by
        rw [Set.indicator_of_mem (show x i ∈ Set.Icc (0 : ℝ) 1 from hx i)]
    · rw [Set.indicator_of_notMem (by simpa [unitCube] using hx)]
      push Not at hx; obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (Set.indicator_of_notMem (fun h : x i ∈ Set.Icc 0 1 => not_le.mpr (hi h.1) h.2) _)).symm
  simp_rw [hrew, MeasureTheory.integral_fintype_prod_volume_eq_prod]
  exact Finset.prod_congr rfl fun i _ => MeasureTheory.integral_indicator measurableSet_Icc

private lemma inner_modeLp (j k : Fin 3 → ℤ) :
    inner ℂ (modeLp j) (modeLp k) = if j = k then 1 else 0 := by
  rw [L2.inner_def]
  have hcongr : ∫ x : E3, inner ℂ (⇑(modeLp j) x) (⇑(modeLp k) x) =
      ∫ x : E3, (unitCube (0 : Fin 3 → ℤ)).indicator (fun y =>
        ∏ i : Fin 3, Complex.exp (2 * Real.pi * Complex.I * ((k i - j i : ℤ) : ℂ) * (y i : ℂ))) x := by
    refine integral_congr_ae ?_
    filter_upwards [modeLp_coeFn j, modeLp_coeFn k] with x hj hk
    rw [hj, hk]
    by_cases hx : x ∈ unitCube (0 : Fin 3 → ℤ)
    · simp only [modeFn, Set.indicator_of_mem hx, RCLike.inner_apply, Fin.prod_univ_three]
      rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; simp [map_ofNat]; ring
    · simp [modeFn, hx]
  rw [hcongr, integral_modeFn_prod
    (fun i t => Complex.exp (2 * Real.pi * Complex.I * ((k i - j i : ℤ) : ℂ) * (t : ℂ)))]
  simp_rw [int_exp_Icc_ortho]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [if_neg hjk]
    have hex : ∃ i : Fin 3, k i - j i ≠ 0 := by
      by_contra hall; push Not at hall
      exact hjk (funext fun i => (sub_eq_zero.mp (hall i)).symm)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private lemma fourier_modeFn_eq (k : Fin 3 → ℤ) (ξ : E3) :
    𝓕 (modeFn k) ξ =
      ∏ i : Fin 3, ∫ t in Set.Icc (0 : ℝ) 1,
        Complex.exp (2 * Real.pi * Complex.I * (((k i : ℝ) - ξ i : ℝ) : ℂ) * (t : ℂ)) := by
  rw [Real.fourier_eq']
  have hcongr : (fun x : E3 =>
      Complex.exp (((-2 * Real.pi * inner ℝ x ξ : ℝ) : ℂ) * Complex.I) • modeFn k x) =
      (unitCube (0 : Fin 3 → ℤ)).indicator (fun y : E3 => ∏ i : Fin 3,
        Complex.exp (2 * Real.pi * Complex.I * (((k i : ℝ) - ξ i : ℝ) : ℂ) * (y i : ℂ))) := by
    ext x
    by_cases hx : x ∈ unitCube (0 : Fin 3 → ℤ)
    · simp only [modeFn, Set.indicator_of_mem hx, smul_eq_mul, ← Complex.exp_add,
        Fin.prod_univ_three, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_three, star_trivial]
      congr 1; push_cast; ring
    · simp [modeFn, hx]
  rw [hcongr, integral_modeFn_prod
    (fun i t => Complex.exp (2 * Real.pi * Complex.I * (((k i : ℝ) - ξ i : ℝ) : ℂ) * (t : ℂ)))]

private lemma norm_fourier_modeFn_ge (k : Fin 3 → ℤ) {ξ : E3}
    (hξ : ∀ i : Fin 3, |(k i : ℝ) - ξ i| ≤ 1 / 2) :
    (1 / 64 : ℝ) ≤ ‖𝓕 (modeFn k) ξ‖ := by
  rw [fourier_modeFn_eq, norm_prod, Fin.prod_univ_three]
  have hmul : (1 / 4 : ℝ) * (1 / 4) * (1 / 4) ≤ _ :=
    mul_le_mul (mul_le_mul (norm_int_exp_Icc_ge (hξ 0)) (norm_int_exp_Icc_ge (hξ 1))
      (by positivity) (by positivity)) (norm_int_exp_Icc_ge (hξ 2)) (by positivity) (by positivity)
  linarith

private def zN (N : ℕ) : ℂ := ((4 * Real.pi ^ 2 * (N : ℝ) ^ 2 : ℝ) : ℂ) + Complex.I
private lemma zN_im (N : ℕ) : (zN N).im = 1 := by
  rw [zN, Complex.add_im, Complex.ofReal_im, Complex.I_im, zero_add]
private lemma zN_mem_rho (N : ℕ) : ¬ (0 ≤ (zN N).re ∧ (zN N).im = 0) :=
  fun h => by linarith [h.2, zN_im N]
private lemma resolvent_zN_im (N : ℕ) (ξ : E3) :
    (resolventSymbol (zN N) ξ).im =
      1 / ((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - 4 * Real.pi ^ 2 * (N : ℝ) ^ 2) ^ 2 + 1) := by
  set a : ℝ := 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - 4 * Real.pi ^ 2 * (N : ℝ) ^ 2
  rw [resolventSymbol, show (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) - zN N) = (a : ℂ) - Complex.I
    by simp only [zN, a]; push_cast; ring, Complex.inv_im]
  simp [Complex.normSq_apply, sq]

private lemma norm_truncated_ge_integral (N : ℕ) (k : Fin 3 → ℤ) :
    Integrable (fun ξ : E3 => (resolventSymbol (zN N) ξ).im * ‖𝓕 (modeFn k) ξ‖ ^ 2) volume ∧
    ∫ ξ : E3, (resolventSymbol (zN N) ξ).im * ‖𝓕 (modeFn k) ξ‖ ^ 2 ≤
      ‖truncatedResolvent (0 : Fin 3 → ℤ) 0 (zN N) (modeLp k)‖ := by
  set T := truncatedResolvent (0 : Fin 3 → ℤ) 0 (zN N)
  have hnorm_e : ‖modeLp k‖ = 1 := by
    have h1 := congrArg Complex.re (inner_modeLp k k)
    rw [if_pos rfl, inner_self_eq_norm_sq_to_K] at h1
    change ((‖modeLp k‖ : ℂ) ^ 2).re = (1 : ℂ).re at h1
    rw [← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at h1
    nlinarith [norm_nonneg (modeLp k)]
  have hcs : (inner ℂ (modeLp k) (T (modeLp k))).im ≤ ‖T (modeLp k)‖ :=
    calc (inner ℂ (modeLp k) (T (modeLp k))).im
        ≤ ‖inner ℂ (modeLp k) (T (modeLp k))‖ := Complex.im_le_norm _
      _ ≤ ‖modeLp k‖ * ‖T (modeLp k)‖ := norm_inner_le_norm _ _
      _ = ‖T (modeLp k)‖ := by rw [hnorm_e, one_mul]
  let Fk : L2E3 := 𝓕 (modeLp k)
  have hres_mem : MemLp (fun ξ => resolventSymbol (zN N) ξ * ⇑Fk ξ) 2 volume := by
    have hcont : Continuous (resolventSymbol (d := 3) (zN N)) :=
      Continuous.inv₀ (by fun_prop) fun ξ h0 => by
        have h := congrArg Complex.im (sub_eq_zero.mp h0)
        rw [Complex.ofReal_im, zN_im] at h; linarith
    refine MemLp.of_le_mul (Lp.memLp Fk)
      (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable Fk)) (c := 1)
      (Filter.Eventually.of_forall fun ξ => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [resolventSymbol, norm_inv]
    refine inv_le_one_of_one_le₀ ?_
    have him : |((((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) - zN N).im)| = 1 := by
      rw [Complex.sub_im, Complex.ofReal_im, zN_im]; norm_num
    rw [← him]; exact Complex.abs_im_le_norm _
  have hae : (fun ξ : E3 => inner ℂ (⇑Fk ξ) (⇑(hres_mem.toLp _) ξ)) =ᵐ[volume]
      (fun ξ : E3 => resolventSymbol (zN N) ξ * ((‖𝓕 (modeFn k) ξ‖ ^ 2 : ℝ) : ℂ)) := by
    filter_upwards [hres_mem.coeFn_toLp,
      fourier_toLp_ae_eq (modeFn_integrable k) (modeFn_memLp k)] with ξ h1 h2
    have h2' : ⇑Fk ξ = 𝓕 (modeFn k) ξ := h2
    rw [h1, h2', RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hintC : Integrable (fun ξ : E3 =>
      resolventSymbol (zN N) ξ * ((‖𝓕 (modeFn k) ξ‖ ^ 2 : ℝ) : ℂ)) volume :=
    (L2.integrable_inner Fk (hres_mem.toLp _)).congr hae
  have hmc_inner : ∀ u : L2E3, inner ℂ (modeLp k) (mulCube 0 u) = inner ℂ (modeLp k) u := fun u => by
    have hmu : MemLp ((unitCube (0 : Fin 3 → ℤ)).indicator u) 2 volume :=
      (Lp.memLp u).indicator (unitCube_measurable 0)
    rw [mulCube, dif_pos hmu, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [modeLp_coeFn k, hmu.coeFn_toLp] with x hx1 hx2
    rw [hx1, hx2]; by_cases hx : x ∈ unitCube (0 : Fin 3 → ℤ) <;> simp [modeFn, hx]
  have hinner_eq : inner ℂ (modeLp k) (T (modeLp k)) =
      ∫ ξ : E3, resolventSymbol (zN N) ξ * ((‖𝓕 (modeFn k) ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [show T (modeLp k) = mulCube 0 (𝓕⁻ (mulResolvent (zN N) (𝓕 (mulCube 0 (modeLp k))))) from rfl,
      hmc_inner, mulCube_modeLp, ← Lp.inner_fourier_eq, FourierInvPair.fourier_fourierInv_eq,
      mulResolvent, dif_pos hres_mem, L2.inner_def]
    exact integral_congr_ae hae
  have him_fn : ∀ ξ : E3,
      Complex.imCLM (resolventSymbol (zN N) ξ * ((‖𝓕 (modeFn k) ξ‖ ^ 2 : ℝ) : ℂ)) =
        (resolventSymbol (zN N) ξ).im * ‖𝓕 (modeFn k) ξ‖ ^ 2 := fun ξ => by
    change (resolventSymbol (zN N) ξ * ((‖𝓕 (modeFn k) ξ‖ ^ 2 : ℝ) : ℂ)).im = _
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add]
  refine ⟨by simpa only [Function.comp_def, him_fn] using Complex.imCLM.integrable_comp hintC, ?_⟩
  have him_eq : (inner ℂ (modeLp k) (T (modeLp k))).im =
      ∫ ξ : E3, (resolventSymbol (zN N) ξ).im * ‖𝓕 (modeFn k) ξ‖ ^ 2 := by
    change Complex.imCLM (inner ℂ (modeLp k) (T (modeLp k))) = _
    rw [hinner_eq, ← Complex.imCLM.integral_comp_comm hintC]
    simp_rw [him_fn]
  exact him_eq ▸ hcs

private lemma slab_integral_ge (N : ℕ) (hN : 8 ≤ N) (k : Fin 3 → ℤ)
    (b2 b3 : ℝ) (lo1 hi1 : (Fin 2 → ℝ) → ℝ)
    (hlo1 : Continuous lo1) (hhi1 : Continuous hi1)
    (hlen : ∀ y, y 0 ∈ Set.Icc b2 (b2 + 1 / 20) → y 1 ∈ Set.Icc b3 (b3 + 1 / 20) →
      hi1 y - lo1 y = 1 / (100 * (N : ℝ)))
    (hbdd : ∀ y, y 0 ∈ Set.Icc b2 (b2 + 1 / 20) → y 1 ∈ Set.Icc b3 (b3 + 1 / 20) →
      -(N : ℝ) - 2 ≤ lo1 y ∧ hi1 y ≤ (N : ℝ) + 2)
    (hpoint : ∀ p : ℝ × (Fin 2 → ℝ),
      p.2 0 ∈ Set.Icc b2 (b2 + 1 / 20) → p.2 1 ∈ Set.Icc b3 (b3 + 1 / 20) →
      p.1 ∈ Set.Icc (lo1 p.2) (hi1 p.2) →
      let ξ : E3 := WithLp.toLp 2 (Fin.cons p.1 p.2)
      (∀ i : Fin 3, |(k i : ℝ) - ξ i| ≤ 1 / 2) ∧
      |4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 - 4 * Real.pi ^ 2 * (N : ℝ) ^ 2| ≤ 2) :
    (1 / (4096 * 5 * 400 * 100 * (N : ℝ))) ≤
      ‖truncatedResolvent (0 : Fin 3 → ℤ) 0 (zN N) (modeLp k)‖ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨hgIm_int, hge_int⟩ := norm_truncated_ge_integral N k
  let gIm : E3 → ℝ := fun ξ => (resolventSymbol (zN N) ξ).im * ‖𝓕 (modeFn k) ξ‖ ^ 2
  let Ω : Set (ℝ × (Fin 2 → ℝ)) :=
    {p | p.2 0 ∈ Set.Icc b2 (b2 + 1 / 20) ∧ p.2 1 ∈ Set.Icc b3 (b3 + 1 / 20) ∧
      p.1 ∈ Set.Icc (lo1 p.2) (hi1 p.2)}
  have hΩ_meas : MeasurableSet Ω :=
    (isClosed_Icc.preimage ((continuous_apply 0).comp continuous_snd)).measurableSet.inter
      ((isClosed_Icc.preimage ((continuous_apply 1).comp continuous_snd)).measurableSet.inter
        ((isClosed_le (hlo1.comp continuous_snd) continuous_fst).measurableSet.inter
          (isClosed_le continuous_fst (hhi1.comp continuous_snd)).measurableSet))
  have hΩ_fin : volume Ω < ⊤ := by
    have hsub : Ω ⊆ Set.Icc (-(N : ℝ) - 2) (N + 2) ×ˢ
        Set.univ.pi (fun i : Fin 2 => Set.Icc (if i = 0 then b2 else b3)
          ((if i = 0 then b2 else b3) + 1 / 20)) := by
      rintro ⟨x, y⟩ ⟨hy0, hy1, hx⟩
      have hb := hbdd y hy0 hy1
      refine ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, fun i _ => ?_⟩
      fin_cases i
      · exact hy0
      · exact hy1
    refine lt_of_le_of_lt (measure_mono hsub) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    refine ENNReal.mul_lt_top (by simp [Real.volume_Icc]) ?_
    rw [MeasureTheory.volume_pi_pi]
    exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]
  have hΩ_int : Integrable (Ω.indicator (fun _ : ℝ × (Fin 2 → ℝ) => (1 : ℝ))) volume :=
    (integrable_indicator_iff hΩ_meas).mpr (integrableOn_const hΩ_fin.ne)
  have hΩ_vol : ∫ p : ℝ × (Fin 2 → ℝ), Ω.indicator (fun _ => (1 : ℝ)) p =
      (1 / 400 : ℝ) * (1 / (100 * (N : ℝ))) := by
    rw [Measure.volume_eq_prod, MeasureTheory.integral_prod_symm _ hΩ_int]
    have hinner : ∀ y : Fin 2 → ℝ,
        ∫ x : ℝ, Ω.indicator (fun _ => (1 : ℝ)) (x, y) =
          (Set.Icc b2 (b2 + 1 / 20)).indicator (fun _ => (1 : ℝ)) (y 0) *
          (Set.Icc b3 (b3 + 1 / 20)).indicator (fun _ => (1 : ℝ)) (y 1) *
          (1 / (100 * (N : ℝ))) := fun y => by
      by_cases hy : y 0 ∈ Set.Icc b2 (b2 + 1 / 20) ∧ y 1 ∈ Set.Icc b3 (b3 + 1 / 20)
      · rw [Set.indicator_of_mem hy.1, Set.indicator_of_mem hy.2, one_mul, one_mul]
        have hslice : (fun x : ℝ => Ω.indicator (fun _ => (1 : ℝ)) (x, y)) =
            (Set.Icc (lo1 y) (hi1 y)).indicator (fun _ => 1) := by
          ext x; by_cases hx : x ∈ Set.Icc (lo1 y) (hi1 y)
          · have hm : (x, y) ∈ Ω := ⟨hy.1, hy.2, hx⟩
            rw [Set.indicator_of_mem hm, Set.indicator_of_mem hx]
          · rw [Set.indicator_of_notMem (fun h : (x, y) ∈ Ω => hx h.2.2), Set.indicator_of_notMem hx]
        rw [hslice, MeasureTheory.integral_indicator measurableSet_Icc]
        simp [hlen y hy.1 hy.2]
      · have hzero : ∀ x : ℝ, Ω.indicator (fun _ => (1 : ℝ)) (x, y) = 0 := fun x =>
          Set.indicator_of_notMem (fun h : (x, y) ∈ Ω => hy ⟨h.1, h.2.1⟩) _
        simp_rw [hzero, integral_zero]
        by_cases hy0 : y 0 ∈ Set.Icc b2 (b2 + 1 / 20)
        · rw [Set.indicator_of_notMem (fun h => hy ⟨hy0, h⟩)]; ring
        · rw [Set.indicator_of_notMem hy0]; ring
    simp_rw [hinner, MeasureTheory.integral_mul_const]
    congr 1
    have hrew : (fun y : Fin 2 → ℝ =>
        (Set.Icc b2 (b2 + 1 / 20)).indicator (fun _ => (1 : ℝ)) (y 0) *
        (Set.Icc b3 (b3 + 1 / 20)).indicator (fun _ => (1 : ℝ)) (y 1)) =
        (fun y : Fin 2 → ℝ => ∏ i : Fin 2,
          (Set.Icc (if i = 0 then b2 else b3) ((if i = 0 then b2 else b3) + 1 / 20)).indicator
            (fun _ => (1 : ℝ)) (y i)) := by ext y; simp [Fin.prod_univ_two]
    rw [hrew, MeasureTheory.integral_fintype_prod_volume_eq_prod, Fin.prod_univ_two]
    simp [MeasureTheory.integral_indicator measurableSet_Icc]; norm_num
  let e3 : (ℝ × (Fin 2 → ℝ)) ≃ᵐ E3 :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have he3_mp : MeasurePreserving e3 volume volume :=
    (PiLp.volume_preserving_toLp (Fin 3)).comp
      (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  refine (?_ : (1 / (4096 * 5 * 400 * 100 * (N : ℝ))) ≤ ∫ ξ : E3, gIm ξ).trans hge_int
  rw [← he3_mp.integral_comp e3.measurableEmbedding gIm]
  have hscale : Ω.indicator (fun _ : ℝ × (Fin 2 → ℝ) => (1 / (4096 * 5) : ℝ)) =
      fun p => (1 / (4096 * 5) : ℝ) * Ω.indicator (fun _ => (1 : ℝ)) p := by
    ext p; by_cases hp : p ∈ Ω <;> simp [hp]
  calc (1 / (4096 * 5 * 400 * 100 * (N : ℝ)))
      = (1 / (4096 * 5) : ℝ) * ((1 / 400 : ℝ) * (1 / (100 * (N : ℝ)))) := by ring
    _ = ∫ p, Ω.indicator (fun _ => (1 / (4096 * 5) : ℝ)) p := by
          rw [hscale, MeasureTheory.integral_const_mul, hΩ_vol]
    _ ≤ ∫ p, gIm (e3 p) := by
          refine integral_mono (hscale ▸ hΩ_int.const_mul _)
            ((he3_mp.integrable_comp_emb e3.measurableEmbedding).mpr hgIm_int) fun p => ?_
          by_cases hp : p ∈ Ω
          · rw [Set.indicator_of_mem hp]
            have he3_eq : e3 p = WithLp.toLp 2 (Fin.cons p.1 p.2) := by
              ext i; fin_cases i <;> simp [e3, MeasurableEquiv.piFinSuccAbove]
            rw [he3_eq]
            obtain ⟨hξc, hsh⟩ := hpoint p hp.1 hp.2.1 hp.2.2
            have hhat : (1 / 4096 : ℝ) ≤ ‖𝓕 (modeFn k) (WithLp.toLp 2 (Fin.cons p.1 p.2))‖ ^ 2 := by
              have := norm_fourier_modeFn_ge k hξc
              nlinarith [norm_nonneg (𝓕 (modeFn k) (WithLp.toLp 2 (Fin.cons p.1 p.2)))]
            have hres_im : (1 / 5 : ℝ) ≤
                (resolventSymbol (zN N) (WithLp.toLp 2 (Fin.cons p.1 p.2))).im := by
              rw [resolvent_zN_im, one_div, one_div]
              exact inv_anti₀ (by positivity) (by nlinarith [abs_le.mp hsh])
            dsimp only [gIm]; nlinarith
          · rw [Set.indicator_of_notMem hp]; dsimp only [gIm]; rw [resolvent_zN_im]; positivity

private lemma norm_truncated_modeLp_ge (N : ℕ) (hN : 8 ≤ N) (k2 k3 : ℕ)
    (hk2 : k2 ≤ N / 4) (hk3 : k3 ≤ N / 4) :
    ∃ k1 : ℤ, (1 / (4096 * 5 * 400 * 100 * (N : ℝ))) ≤
        ‖truncatedResolvent (0 : Fin 3 → ℤ) 0 (zN N) (modeLp ![k1, (k2 : ℤ) + 1, (k3 : ℤ) + 1])‖ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN8 : (8 : ℝ) ≤ N := by exact_mod_cast hN
  set a2 : ℝ := (k2 : ℝ) + 1; set a3 : ℝ := (k3 : ℝ) + 1
  have ha2_le : a2 ≤ (N : ℝ) / 4 + 1 := by
    linarith [show (4 : ℝ) * k2 ≤ N by exact_mod_cast (by omega : 4 * k2 ≤ N)]
  have ha3_le : a3 ≤ (N : ℝ) / 4 + 1 := by
    linarith [show (4 : ℝ) * k3 ≤ N by exact_mod_cast (by omega : 4 * k3 ≤ N)]
  have ha2_ge : (1 : ℝ) ≤ a2 := by simp [a2]
  have ha3_ge : (1 : ℝ) ≤ a3 := by simp [a3]
  set r1 : ℝ := Real.sqrt ((N : ℝ) ^ 2 - a2 ^ 2 - a3 ^ 2)
  have hr1_sq : r1 ^ 2 = (N : ℝ) ^ 2 - a2 ^ 2 - a3 ^ 2 :=
    Real.sq_sqrt (by nlinarith only [hN8, ha2_le, ha3_le, ha2_ge, ha3_ge])
  have hr1_ge : (N : ℝ) / 2 ≤ r1 :=
    (Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (N : ℝ) / 2)).symm.trans_le
      (Real.sqrt_le_sqrt (by nlinarith only [hN8, ha2_le, ha3_le, ha2_ge, ha3_ge]))
  let fl : ℤ := ⌊r1⌋
  have hfl_le : (fl : ℝ) ≤ r1 := Int.floor_le r1
  have hfl_lt : r1 < (fl : ℝ) + 1 := Int.lt_floor_add_one r1
  let s : (Fin 2 → ℝ) → ℝ := fun y => Real.sqrt ((N : ℝ) ^ 2 - (y 0) ^ 2 - (y 1) ^ 2)
  have hs_le_N : ∀ y : Fin 2 → ℝ, s y ≤ N := fun y =>
    (Real.sqrt_le_sqrt (by nlinarith only : (N : ℝ) ^ 2 - (y 0) ^ 2 - (y 1) ^ 2 ≤ (N : ℝ) ^ 2)).trans
      (by rw [Real.sqrt_sq (by linarith)])
  have h100_le : (1 : ℝ) / (100 * (N : ℝ)) ≤ 1 / 100 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hshell_of : ∀ (p : ℝ × (Fin 2 → ℝ)),
      (s p.2) ^ 2 = (N : ℝ) ^ 2 - (p.2 0) ^ 2 - (p.2 1) ^ 2 →
      |p.1 - s p.2| ≤ 1 / (100 * (N : ℝ)) → |p.1 + s p.2| ≤ 3 * (N : ℝ) →
      |4 * Real.pi ^ 2 * ‖(WithLp.toLp 2 (Fin.cons p.1 p.2) : E3)‖ ^ 2 -
        4 * Real.pi ^ 2 * (N : ℝ) ^ 2| ≤ 2 := fun p hssq hd1 hd2 => by
    have hnsq : ‖(WithLp.toLp 2 (Fin.cons p.1 p.2) : E3)‖ ^ 2 =
        p.1 ^ 2 + (p.2 0) ^ 2 + (p.2 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]; rfl
    have hdiff : |‖(WithLp.toLp 2 (Fin.cons p.1 p.2) : E3)‖ ^ 2 - (N : ℝ) ^ 2| ≤ 3 / 100 := by
      rw [hnsq, show p.1 ^ 2 + (p.2 0) ^ 2 + (p.2 1) ^ 2 - (N : ℝ) ^ 2 =
          (p.1 - s p.2) * (p.1 + s p.2) by nlinarith only [hssq], abs_mul]
      calc |p.1 - s p.2| * |p.1 + s p.2|
          ≤ (1 / (100 * (N : ℝ))) * (3 * (N : ℝ)) := mul_le_mul hd1 hd2 (abs_nonneg _) (by positivity)
        _ = 3 / 100 := by field_simp
    have h4pi : 4 * Real.pi ^ 2 ≤ 64 := by nlinarith only [Real.pi_pos, Real.pi_lt_four]
    rw [show 4 * Real.pi ^ 2 * ‖(WithLp.toLp 2 (Fin.cons p.1 p.2) : E3)‖ ^ 2 -
        4 * Real.pi ^ 2 * (N : ℝ) ^ 2 =
        (4 * Real.pi ^ 2) * (‖(WithLp.toLp 2 (Fin.cons p.1 p.2) : E3)‖ ^ 2 - (N : ℝ) ^ 2) by ring,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2)]
    nlinarith only [h4pi, hdiff, Real.pi_pos,
      abs_nonneg (‖(WithLp.toLp 2 (Fin.cons p.1 p.2) : E3)‖ ^ 2 - (N : ℝ) ^ 2)]
  by_cases hhalf : r1 ≤ (fl : ℝ) + 1 / 2
  · refine ⟨fl, slab_integral_ge N hN ![fl, (k2 : ℤ) + 1, (k3 : ℤ) + 1] a2 a3
      (fun y => s y - 1 / (100 * (N : ℝ))) s (by fun_prop) (by fun_prop) (fun _ _ _ => by ring)
      (fun y _ _ => ⟨by linarith [Real.sqrt_nonneg ((N : ℝ) ^ 2 - (y 0) ^ 2 - (y 1) ^ 2)],
        by linarith [hs_le_N y]⟩)
      (fun p ⟨hp2l, hp2u⟩ ⟨hp3l, hp3u⟩ ⟨hp1l, hp1u⟩ => ?_)⟩
    have hs_sq : (s p.2) ^ 2 = (N : ℝ) ^ 2 - (p.2 0) ^ 2 - (p.2 1) ^ 2 :=
      Real.sq_sqrt (by nlinarith only [hN8, ha2_le, ha3_le, ha2_ge, ha3_ge, hp2l, hp2u, hp3l, hp3u])
    have hs_le_r1 : s p.2 ≤ r1 := Real.sqrt_le_sqrt (by nlinarith only [ha2_ge, ha3_ge, hp2l, hp3l])
    have hs_ge : (N : ℝ) / 2 ≤ s p.2 :=
      (Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (N : ℝ) / 2)).symm.trans_le
        (Real.sqrt_le_sqrt (by nlinarith only [hN8, ha2_le, ha3_le, ha2_ge, ha3_ge, hp2l, hp2u, hp3l, hp3u]))
    have hdiff_sq : r1 ^ 2 - (s p.2) ^ 2 ≤ (N : ℝ) / 10 := by
      nlinarith only [hr1_sq, hs_sq, hN8, ha2_le, ha3_le, ha2_ge, ha3_ge, hp2l, hp2u, hp3l, hp3u]
    have hsum : (N : ℝ) ≤ r1 + s p.2 := by linarith
    have hs_ge_r1 : r1 - 1 / 10 ≤ s p.2 := by nlinarith only [hdiff_sq, hsum, hNpos]
    have h2 : (Fin.cons p.1 p.2 : Fin 3 → ℝ) 2 = p.2 1 := rfl
    refine ⟨fun i => ?_, hshell_of p hs_sq (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith [hs_le_N p.2], by linarith [hs_le_N p.2]⟩)⟩
    fin_cases i
    · simpa using abs_le.mpr ⟨by linarith, by linarith⟩
    · simpa [a2] using abs_le.mpr ⟨by linarith, by linarith⟩
    · simpa [a3, h2] using abs_le.mpr ⟨by linarith, by linarith⟩
  · push Not at hhalf
    refine ⟨fl + 1, slab_integral_ge N hN ![fl + 1, (k2 : ℤ) + 1, (k3 : ℤ) + 1]
      (a2 - 1 / 20) (a3 - 1 / 20) s (fun y => s y + 1 / (100 * (N : ℝ)))
      (by fun_prop) (by fun_prop) (fun _ _ _ => by ring)
      (fun y _ _ => ⟨by linarith [Real.sqrt_nonneg ((N : ℝ) ^ 2 - (y 0) ^ 2 - (y 1) ^ 2)],
        by linarith [hs_le_N y]⟩)
      (fun p ⟨hp2l, hp2u⟩ ⟨hp3l, hp3u⟩ ⟨hp1l, hp1u⟩ => ?_)⟩
    have hs_sq : (s p.2) ^ 2 = (N : ℝ) ^ 2 - (p.2 0) ^ 2 - (p.2 1) ^ 2 :=
      Real.sq_sqrt (by nlinarith only [hN8, ha2_le, ha3_le, ha2_ge, ha3_ge, hp2l, hp2u, hp3l, hp3u])
    have hs_ge_r1 : r1 ≤ s p.2 :=
      Real.sqrt_le_sqrt (by nlinarith only [ha2_ge, ha3_ge, hp2l, hp2u, hp3l, hp3u])
    have hdiff_sq : (s p.2) ^ 2 - r1 ^ 2 ≤ (N : ℝ) / 10 := by
      nlinarith only [hr1_sq, hs_sq, hN8, ha2_le, ha3_le, ha2_ge, ha3_ge, hp2l, hp2u, hp3l, hp3u]
    have hsum : (N : ℝ) ≤ s p.2 + r1 := by linarith
    have hs_le_r1 : s p.2 ≤ r1 + 1 / 10 := by nlinarith only [hdiff_sq, hsum, hNpos]
    have h2 : (Fin.cons p.1 p.2 : Fin 3 → ℝ) 2 = p.2 1 := rfl
    refine ⟨fun i => ?_, hshell_of p hs_sq (abs_le.mpr ⟨by linarith, by linarith⟩)
      (abs_le.mpr ⟨by linarith [hs_le_N p.2], by linarith [hs_le_N p.2]⟩)⟩
    fin_cases i
    · simpa [Int.cast_add, Int.cast_one] using abs_le.mpr ⟨by linarith, by linarith⟩
    · simpa [a2] using abs_le.mpr ⟨by linarith, by linarith⟩
    · simpa [a3, h2] using abs_le.mpr ⟨by linarith, by linarith⟩
end
end OMA.P_mo_394715

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394715.main) := by
  intro H
  open OMA.S_mo_394715 OMA.P_mo_394715 in
  obtain ⟨C, hC, α, hα, hbound⟩ := H 3 (by norm_num) (by norm_num) 0 0
  set c0 : ℝ := 1 / (4096 * 5 * 400 * 100); have hc0 : 0 < c0 := by positivity
  have htend : Filter.Tendsto (fun N : ℕ => (C * ‖zN N‖ ^ (-α)) ^ 2) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa using ((((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul C).pow 2))
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hre : 4 * Real.pi ^ 2 * (N : ℝ) ^ 2 ≤ ‖zN N‖ := by
      have h1 : (zN N).re = 4 * Real.pi ^ 2 * (N : ℝ) ^ 2 := by
        rw [zN, Complex.add_re, Complex.ofReal_re, Complex.I_re, add_zero]
      exact h1 ▸ Complex.re_le_norm _
    have hzN_ge : (N : ℝ) ≤ ‖zN N‖ := by
      have h4pi : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      nlinarith
    have hle := Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < N) hzN_ge (by linarith : -α ≤ 0)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by nlinarith [Real.rpow_nonneg (norm_nonneg (zN N)) (-α)])
      (mul_le_mul_of_nonneg_left hle hC.le)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp htend).2 ((1 / 64 : ℝ) * c0 ^ 2) (by positivity))
  let N := max N0 8; have hN8 : 8 ≤ N := le_max_right _ _
  have hN_lt : (C * ‖zN N‖ ^ (-α)) ^ 2 < (1 / 64 : ℝ) * c0 ^ 2 := hN0 N (le_max_left _ _)
  let M := N / 4
  have hM_ge' : (N : ℝ) / 8 ≤ M := by
    have h1 : (N : ℝ) ≤ 4 * M + 3 := by exact_mod_cast (by omega : N ≤ 4 * M + 3)
    have h2 : (8 : ℝ) ≤ N := by exact_mod_cast hN8
    linarith
  choose k1f hk1f using fun p : Fin M × Fin M =>
    norm_truncated_modeLp_ge N hN8 p.1.1 p.2.1 (by omega) (by omega)
  let kf : Fin M × Fin M → (Fin 3 → ℤ) := fun p => ![k1f p, (p.1.1 : ℤ) + 1, (p.2.1 : ℤ) + 1]
  have hkf_inj : Function.Injective kf := fun p q hpq => by
    have h1 : (p.1.1 : ℤ) + 1 = (q.1.1 : ℤ) + 1 := congrFun hpq 1
    have h2 : (p.2.1 : ℤ) + 1 = (q.2.1 : ℤ) + 1 := congrFun hpq 2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have hhs := hbound (zN N) (zN_mem_rho N) (Fin M × Fin M) (fun p => modeLp (kf p))
    (orthonormal_iff_ite.mpr fun p q => by simp [inner_modeLp, hkf_inj.eq_iff])
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsum_ge : (1 / 64 : ℝ) * c0 ^ 2 ≤
      ∑ p : Fin M × Fin M, ‖truncatedResolvent (0 : Fin 3 → ℤ) 0 (zN N) (modeLp (kf p))‖ ^ 2 :=
    calc (1 / 64 : ℝ) * c0 ^ 2
        = ((N : ℝ) ^ 2 / 64) * (c0 / (N : ℝ)) ^ 2 := by field_simp
      _ ≤ ((M : ℝ) ^ 2) * (c0 / (N : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ = ∑ _p : Fin M × Fin M, (c0 / (N : ℝ)) ^ 2 := by simp [Fintype.card_prod, sq]
      _ ≤ ∑ p : Fin M × Fin M, ‖truncatedResolvent (0 : Fin 3 → ℤ) 0 (zN N) (modeLp (kf p))‖ ^ 2 :=
            Finset.sum_le_sum fun p _ => by
              have hge : c0 / (N : ℝ) ≤
                  ‖truncatedResolvent (0 : Fin 3 → ℤ) 0 (zN N) (modeLp (kf p))‖ := by
                convert hk1f p using 1; simp only [c0]; ring
              have hnn := norm_nonneg (truncatedResolvent (0 : Fin 3 → ℤ) 0 (zN N) (modeLp (kf p)))
              exact sq_le_sq' (by linarith [div_nonneg hc0.le hNpos.le]) hge
  linarith [hsum_ge.trans hhs]
