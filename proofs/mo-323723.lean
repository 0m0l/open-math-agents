import OMAStatements.S_mo_323723

/-
Crux. Let T = ℝ / ℤ with its length measure μ. For m : ℤ let
λₘ = π(2m + 1), βₘ = 2πim and B = πi. For c : ℤ → ℂ write
U_c(t, [r]) = ∑' m, c m * exp(-t λₘ² + βₘ r).

For every c : ℤ → ℂ with ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧
  ∀ m : ℤ, ‖c m‖ ≤ C * (1 + |λₘ|² + ‖βₘ‖)^k,
for every t : ℝ with 0 < t, and for all continuous q, d : T → ℂ such that
  ∀ r : ℝ, HasDerivAt (fun z : ℝ => q [z]) (d [r] - B * q [r]) r,
the weak heat identity is
  ∫ x, (star (U_{m ↦ -λₘ² * c m}(t, x)) * q x).re ∂μ =
    -(∫ x, (star (U_{m ↦ (βₘ + B) * c m}(t, x)) * d x).re ∂μ).
-/

open scoped ContDiff ENNReal Manifold Topology
open Set Filter MeasureTheory Bundle AddCircle OMA.S_mo_323723

noncomputable section

private abbrev Torus := AddCircle (1 : ℝ)

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private def frequency (m : ℤ) : ℝ := Real.pi * (2 * m + 1)

private def damping (t : ℝ) (m : ℤ) : ℝ :=
  Real.exp (-t * frequency m ^ 2)

private theorem norm_damping (t : ℝ) (m : ℤ) : ‖damping t m‖ = damping t m :=
  Real.norm_of_nonneg (Real.exp_pos _).le

private def kernel (t : ℝ) (x y : Torus) : ℂ :=
  ∑' m : ℤ, (damping t m : ℂ) * fourier m (y - x)

private theorem abs_le_frequency (m : ℤ) : |(m : ℝ)| ≤ |frequency m| := by
  have hp : 1 ≤ Real.pi := (by linarith [Real.pi_gt_three])
  rw [frequency, abs_mul, abs_of_nonneg (zero_le_one.trans hp)]
  apply le_trans _ (le_mul_of_one_le_left (abs_nonneg _) hp)
  by_cases hm : 0 ≤ m
  · have h : (0 : ℝ) ≤ m := by exact_mod_cast hm
    rw [abs_of_nonneg h, abs_of_nonneg (by linarith : 0 ≤ 2 * (m : ℝ) + 1)]
    linarith
  · have h : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
    rw [abs_of_nonpos (by linarith : (m : ℝ) ≤ 0),
      abs_of_nonpos (by linarith : 2 * (m : ℝ) + 1 ≤ 0)]
    linarith

private theorem damping_le (a : ℝ) (ha : 0 < a) (t : ℝ) (ht : a ≤ t) (m : ℤ) :
    damping t m ≤ Real.exp (-(|(m : ℝ)| * a)) := by
  apply Real.exp_le_exp.mpr
  have h1 : (m : ℝ) ^ 2 ≤ frequency m ^ 2 := sq_le_sq.mpr (abs_le_frequency m)
  have h2 : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
    obtain rfl | hm := eq_or_ne m 0
    · simp
    have habs : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast (show (1 : ℤ) ≤ |m| from
        Int.add_one_le_iff.mpr (abs_pos.mpr hm))
    nlinarith [mul_nonneg (sub_nonneg.mpr habs) (abs_nonneg (m : ℝ)), sq_abs (m : ℝ)]
  linarith [mul_le_mul_of_nonneg_left (h2.trans h1) ha.le,
    mul_le_mul_of_nonneg_right ht (sq_nonneg (frequency m))]

private theorem summable_moment (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Summable (fun m : ℤ => |(m : ℝ)| ^ k * Real.exp (- (|(m : ℝ)| * a))) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), mul_comm a] using
    Real.summable_pow_mul_exp_neg_nat_mul k ha

private theorem norm_fourier (m : ℤ) (x : Torus) : ‖fourier m x‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

private theorem summable_kernel (t : ℝ) (ht : 0 < t) (x y : Torus) :
    Summable (fun m : ℤ => (damping t m : ℂ) * fourier m (y - x)) := by
  apply Summable.of_norm_bounded (summable_moment t ht 0)
  intro m
  rw [norm_mul, norm_fourier, mul_one, Complex.norm_real, norm_damping]
  simpa only [pow_zero, one_mul] using damping_le t ht t le_rfl m

private def reflection : ℤ ≃ ℤ where
  toFun m := -m - 1
  invFun m := -m - 1
  left_inv m := by dsimp; omega
  right_inv m := by dsimp; omega

private theorem damping_reflection (t : ℝ) (m : ℤ) :
    damping t (reflection m) = damping t m := by
  simp only [damping, frequency, reflection, Equiv.coe_fn_mk, Int.cast_sub, Int.cast_neg,
    Int.cast_one]
  congr 1
  ring

private theorem fourier_half (m : ℤ) : fourier m ((1 / 2 : ℝ) : Torus) = (-1 : ℂ) ^ m := by
  rw [fourier_coe_apply, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private theorem kernel_antipode (t : ℝ) (ht : 0 < t) :
    kernel t 0 ((1 / 2 : ℝ) : Torus) = 0 := by
  let p : ℤ → ℂ := fun m => (damping t m : ℂ) * fourier m ((1 / 2 : ℝ) : Torus)
  have href (m : ℤ) : p (reflection m) = -p m := by
    simp only [p, damping_reflection, fourier_half]
    change _ * (-1 : ℂ) ^ (-m - 1) = _
    rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_neg, zpow_one]
    rw [← inv_zpow, inv_neg, inv_one, div_neg, div_one, mul_neg]
  have h : (∑' m, p m) = -(∑' m, p m) := by
    rw [← tsum_neg, ← reflection.tsum_eq p]
    exact tsum_congr href
  change (∑' m : ℤ, (damping t m : ℂ) * fourier m (((1 / 2 : ℝ) : Torus) - 0)) = 0
  rw [sub_zero]
  change (∑' m, p m) = 0
  linear_combination (1 / 2 : ℂ) * h

private def timeMultiplier (m : ℤ) : ℂ := -((frequency m : ℂ) ^ 2)

private def spaceMultiplier (m : ℤ) : ℂ := 2 * Real.pi * Complex.I * m

private def liftAxis (f : ℝ × ℝ →L[ℝ] ℝ) :
    ℂ →L[ℝ] ((ℝ × ℝ) →L[ℝ] ℂ) :=
  ContinuousLinearMap.smulRightL ℝ _ _ f

private def coordinateForm (a b : ℂ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  liftAxis (ContinuousLinearMap.fst ℝ ℝ ℝ) a +
    liftAxis (ContinuousLinearMap.snd ℝ ℝ ℝ) b

private theorem coordinateForm_apply (a b : ℂ) (p : ℝ × ℝ) :
    coordinateForm a b p = (p.1 : ℂ) * a + (p.2 : ℂ) * b := by
  rfl

private def mode (c : ℤ → ℂ) (m : ℤ) (p : ℝ × ℝ) : ℂ :=
  c m * Complex.exp (coordinateForm (timeMultiplier m) (spaceMultiplier m) p)

private def series (c : ℤ → ℂ) (p : ℝ × ℝ) : ℂ := ∑' m, mode c m p

private theorem mode_eq (c : ℤ → ℂ) (m : ℤ) (p : ℝ × ℝ) :
    mode c m p = c m * (damping p.1 m : ℂ) * fourier m (p.2 : Torus) := by
  rw [mode, coordinateForm_apply, Complex.exp_add, fourier_coe_apply]
  push_cast [damping, timeMultiplier, spaceMultiplier]
  ring_nf

private theorem mode_deriv (c : ℤ → ℂ) (m : ℤ) (p : ℝ × ℝ) :
    HasFDerivAt (mode c m)
      (coordinateForm
        (mode (fun n => c n * timeMultiplier n) m p)
        (mode (fun n => c n * spaceMultiplier n) m p)) p := by
  let L := coordinateForm (timeMultiplier m) (spaceMultiplier m)
  have h := (L.hasFDerivAt (x := p)).cexp.const_mul (c m)
  have heq : coordinateForm
        (mode (fun n => c n * timeMultiplier n) m p)
        (mode (fun n => c n * spaceMultiplier n) m p) =
      c m • Complex.exp (L p) • L := by
    apply ContinuousLinearMap.ext
    intro q
    simp only [coordinateForm_apply, ContinuousLinearMap.smul_apply, L, mode, smul_eq_mul]
    ring
  rw [heq]
  exact h

private def scale (m : ℤ) : ℝ :=
  1 + ‖timeMultiplier m‖ + ‖spaceMultiplier m‖

private theorem scale_nonneg (m : ℤ) : 0 ≤ scale m := by
  unfold scale
  positivity

private theorem time_le_scale (m : ℤ) : ‖timeMultiplier m‖ ≤ scale m := by
  simp only [scale]
  linarith [norm_nonneg (spaceMultiplier m)]

private theorem space_le_scale (m : ℤ) : ‖spaceMultiplier m‖ ≤ scale m := by
  simp only [scale]
  linarith [norm_nonneg (timeMultiplier m)]

private theorem scale_le (m : ℤ) :
    scale m ≤ (1 + 9 * Real.pi ^ 2 + 2 * Real.pi) * (1 + |(m : ℝ)|) ^ 2 := by
  have hp := Real.pi_pos.le
  let v : ℝ := |(m : ℝ)|
  have hv : 0 ≤ v := abs_nonneg _
  have hfreq : |frequency m| ≤ 3 * Real.pi * (1 + v) := by
    rw [frequency, abs_mul, abs_of_nonneg hp]
    have h : |2 * (m : ℝ) + 1| ≤ 2 * v + 1 := by
      change |2 * (m : ℝ) + 1| ≤ 2 * |(m : ℝ)| + 1
      refine (abs_add_le _ _).trans_eq ?_
      simp [abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left h hp, mul_nonneg hp hv]
  have htime : ‖timeMultiplier m‖ ≤ 9 * Real.pi ^ 2 * (1 + v) ^ 2 := by
    rw [timeMultiplier, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) hfreq 2
    nlinarith only [this]
  have hspaceEq : ‖spaceMultiplier m‖ = 2 * Real.pi * v := by
    dsimp only [v]
    simp [spaceMultiplier, norm_mul, Complex.norm_real, abs_of_nonneg hp]
  have hvs : v ≤ (1 + v) ^ 2 := by nlinarith
  have hv1 : 1 ≤ (1 + v) ^ 2 := by nlinarith
  simp only [scale]
  rw [hspaceEq]
  nlinarith [mul_le_mul_of_nonneg_left hvs (show 0 ≤ 2 * Real.pi by positivity)]

private theorem summable_shifted_moment (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Summable (fun m : ℤ => (1 + |(m : ℝ)|) ^ k * Real.exp (-(|(m : ℝ)| * a))) := by
  refine ((summable_moment a ha k).mul_left ((2 : ℝ) ^ k)).of_norm_bounded_eventually ?_
  have hev : ∀ᶠ m : ℤ in cofinite, m ≠ 0 := by
    apply eventually_cofinite.2
    simpa using (finite_singleton (0 : ℤ))
  filter_upwards [hev] with m hm
  have habs : (1 : ℝ) ≤ |(m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |m| from Int.add_one_le_iff.mpr (abs_pos.mpr hm))
  rw [Real.norm_of_nonneg (by positivity), ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (Real.exp_pos _).le

private theorem summable_scale_damping (a : ℝ) (ha : 0 < a) (k : ℕ) :
    Summable (fun m => scale m ^ k * damping a m) := by
  let B : ℝ := 1 + 9 * Real.pi ^ 2 + 2 * Real.pi
  refine ((summable_shifted_moment a ha (2 * k)).mul_left (B ^ k)).of_nonneg_of_le
    (fun m => mul_nonneg (pow_nonneg (scale_nonneg m) _) (Real.exp_pos _).le) ?_
  intro m
  have h := pow_le_pow_left₀ (scale_nonneg m) (scale_le m) k
  rw [mul_pow, ← pow_mul] at h
  change scale m ^ k * damping a m ≤ B ^ k *
    ((1 + |(m : ℝ)|) ^ (2 * k) * Real.exp (- (|(m : ℝ)| * a)))
  rw [← mul_assoc]
  exact mul_le_mul h (damping_le a ha a le_rfl m) (Real.exp_pos _).le
    (mul_nonneg (pow_nonneg (by dsimp [B]; positivity) _) (pow_nonneg (by positivity) _))

private def BoundedCoefficients (c : ℤ → ℂ) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ m, ‖c m‖ ≤ C * scale m ^ k

private theorem bound_mul {c d : ℤ → ℂ} (hc : BoundedCoefficients c)
    (hd : ∀ m, ‖d m‖ ≤ scale m) : BoundedCoefficients (fun m => c m * d m) := by
  obtain ⟨C, k, hC, hc⟩ := hc
  refine ⟨C, k + 1, hC, fun m => ?_⟩
  rw [norm_mul, pow_succ, ← mul_assoc]
  exact mul_le_mul (hc m) (hd m) (norm_nonneg _) (by positivity [scale_nonneg m])

private theorem mode_le {c : ℤ → ℂ} {C : ℝ} {k : ℕ} (hC : 0 ≤ C)
    (hc : ∀ m, ‖c m‖ ≤ C * scale m ^ k) {a : ℝ} {p : ℝ × ℝ}
    (ha : a ≤ p.1) (m : ℤ) :
    ‖mode c m p‖ ≤ C * (scale m ^ k * damping a m) := by
  rw [mode_eq, norm_mul, norm_mul, norm_fourier, mul_one, Complex.norm_real, norm_damping, ← mul_assoc]
  refine mul_le_mul (hc m) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    (mul_nonneg hC (pow_nonneg (scale_nonneg m) _))
  exact mul_le_mul_of_nonneg_right (neg_le_neg ha) (sq_nonneg (frequency m))

private theorem summable_mode {c : ℤ → ℂ} (hc : BoundedCoefficients c)
    {p : ℝ × ℝ} (hp : 0 < p.1) : Summable (fun m => mode c m p) := by
  obtain ⟨C, k, hC, hc⟩ := hc
  exact .of_norm_bounded ((summable_scale_damping p.1 hp k).mul_left C)
    (mode_le hC hc le_rfl)

private theorem norm_coordinateForm (a b : ℂ) : ‖coordinateForm a b‖ ≤ ‖a‖ + ‖b‖ := by
  unfold coordinateForm liftAxis
  apply (norm_add_le _ _).trans
  change ‖(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight a‖ +
    ‖(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight b‖ ≤ _
  simp

private theorem series_deriv {c : ℤ → ℂ} (hc : BoundedCoefficients c)
    {p : ℝ × ℝ} (hp : 0 < p.1) :
    HasFDerivAt (series c)
      (coordinateForm (series (fun m => c m * timeMultiplier m) p)
        (series (fun m => c m * spaceMultiplier m) p)) p := by
  obtain ⟨C, k, hC, hc'⟩ := hc
  have hc : BoundedCoefficients c := ⟨C, k, hC, hc'⟩
  let a := p.1 / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hat : p ∈ Ioi a ×ˢ (univ : Set ℝ) :=
    ⟨show p.1 / 2 < p.1 by linarith, mem_univ _⟩
  have htm (m : ℤ) : ‖c m * timeMultiplier m‖ ≤ C * scale m ^ (k + 1) := by
    rw [norm_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (hc' m) (time_le_scale m) (norm_nonneg _)
      (mul_nonneg hC (pow_nonneg (scale_nonneg m) _))
  have hsm (m : ℤ) : ‖c m * spaceMultiplier m‖ ≤ C * scale m ^ (k + 1) := by
    rw [norm_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (hc' m) (space_le_scale m) (norm_nonneg _)
      (mul_nonneg hC (pow_nonneg (scale_nonneg m) _))
  have hts := summable_mode (bound_mul hc time_le_scale) hp
  have hss := summable_mode (bound_mul hc space_le_scale) hp
  have h := hasFDerivAt_tsum_of_isPreconnected
    (((summable_scale_damping a ha (k + 1)).mul_left C).add
      ((summable_scale_damping a ha (k + 1)).mul_left C))
    (isOpen_Ioi.prod isOpen_univ)
    ((convex_Ioi a).prod convex_univ).isPreconnected
    (fun m q _ => mode_deriv c m q)
    (fun m q hq => (norm_coordinateForm _ _).trans
      (add_le_add (mode_le hC htm hq.1.le m) (mode_le hC hsm hq.1.le m)))
    hat (summable_mode hc hp) hat
  have heq : coordinateForm (series (fun m => c m * timeMultiplier m) p)
      (series (fun m => c m * spaceMultiplier m) p) = ∑' m,
        coordinateForm (mode (fun n => c n * timeMultiplier n) m p)
          (mode (fun n => c n * spaceMultiplier n) m p) := by
    simp only [coordinateForm, series]
    rw [Summable.tsum_add, ← ContinuousLinearMap.map_tsum, ← ContinuousLinearMap.map_tsum]
    · exact hss
    · exact hts
    · exact (liftAxis (ContinuousLinearMap.fst ℝ ℝ ℝ)).summable hts
    · exact (liftAxis (ContinuousLinearMap.snd ℝ ℝ ℝ)).summable hss
  rw [heq]
  exact h

private theorem series_smooth (c : ℤ → ℂ) (hc : BoundedCoefficients c) :
    ContDiffOn ℝ ∞ (series c) (Ioi 0 ×ˢ (univ : Set ℝ)) := by
  let s := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  have hs : IsOpen s := isOpen_Ioi.prod isOpen_univ
  refine contDiffOn_infty.2 fun n => ?_
  change ContDiffOn ℝ (n : ℕ∞) (series c) s
  induction n generalizing c with
  | zero =>
    change ContDiffOn ℝ 0 (series c) s
    exact contDiffOn_zero.2 (fun p hp => (series_deriv hc hp.1).continuousAt.continuousWithinAt)
  | succ n ih =>
    have hn : (((n + 1 : ℕ) : ℕ∞) : ℕ∞ω) = ((n : ℕ∞) : ℕ∞ω) + 1 := by simp
    rw [hn, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun p hp => (series_deriv hc hp.1).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    refine ContDiffOn.congr ?_ (fun p hp => (series_deriv hc hp.1).fderiv)
    exact ((liftAxis (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.comp_contDiffOn
      (ih _ (bound_mul hc time_le_scale))).add
      ((liftAxis (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.comp_contDiffOn
        (ih _ (bound_mul hc space_le_scale)))

private def heatFlow (c : ℤ → ℂ) (t : ℝ) : C(Torus, ℂ) :=
  ∑' m, (c m * (damping t m : ℂ)) • fourier m

private theorem norm_flow_mode (c : ℤ → ℂ) (t : ℝ) (m : ℤ) :
    ‖(c m * (damping t m : ℂ)) • (fourier m : C(Torus, ℂ))‖ = ‖c m‖ * damping t m := by
  rw [norm_smul, fourier_norm, mul_one, norm_mul, Complex.norm_real, norm_damping]

private theorem sum_flow {c : ℤ → ℂ} (hc : BoundedCoefficients c) {t : ℝ} (ht : 0 < t) :
    Summable (fun m => (c m * (damping t m : ℂ)) • (fourier m : C(Torus, ℂ))) := by
  obtain ⟨C, k, hC, hc⟩ := hc
  refine .of_norm_bounded ((summable_scale_damping t ht k).mul_left C) fun m => ?_
  rw [norm_flow_mode, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc m) (Real.exp_pos _).le

private theorem heatFlow_apply {c : ℤ → ℂ} (hc : BoundedCoefficients c)
    {t : ℝ} (ht : 0 < t) (x : Torus) :
    heatFlow c t x = ∑' m, (c m * (damping t m : ℂ)) * fourier m x := by
  change (ContinuousMap.evalCLM ℂ x) (∑' m, (c m * (damping t m : ℂ)) • fourier m) = _
  rw [ContinuousLinearMap.map_tsum _ (sum_flow hc ht)]
  rfl

private theorem heatFlow_lift {c : ℤ → ℂ} (hc : BoundedCoefficients c)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heatFlow c t (x : Torus) = series c (t, x) := by
  rw [heatFlow_apply hc ht, series]
  exact tsum_congr fun m => (mode_eq c m (t, x)).symm

private theorem heatFlow_tendsto {c : ℤ → ℂ} (hc : Summable c) :
    Tendsto (heatFlow c) (𝓝[>] (0 : ℝ)) (𝓝 (∑' m, c m • (fourier m : C(Torus, ℂ)))) := by
  apply tendsto_tsum_of_dominated_convergence hc.norm
  · intro m
    have h : Continuous (fun t : ℝ => (c m * (damping t m : ℂ)) •
        (fourier m : C(Torus, ℂ))) := by unfold damping; fun_prop
    have h0 := h.continuousAt (x := 0)
    rw [ContinuousAt] at h0
    simpa [damping] using h0.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht m
    rw [norm_flow_mode]
    conv_rhs => rw [← mul_one ‖c m‖]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (c m))
    rw [damping, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (sq_nonneg _)

private theorem damping_hasDerivAt (m : ℤ) (t : ℝ) :
    HasDerivAt (fun r => (damping r m : ℂ)) ((damping t m : ℂ) * timeMultiplier m) t := by
  have h := (Real.hasDerivAt_exp (-t * frequency m ^ 2)).comp t
      ((hasDerivAt_id t).neg.mul_const (frequency m ^ 2))
  have h' := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h
  simpa [damping, timeMultiplier, Function.comp_def, mul_neg] using h'

set_option maxHeartbeats 1200000 in
private theorem heatFlow_hasDerivAt {c : ℤ → ℂ} (hc : BoundedCoefficients c)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (heatFlow c) (heatFlow (fun m => c m * timeMultiplier m) t) t := by
  obtain ⟨C, k, hC, hc'⟩ := hc
  have hc := show BoundedCoefficients c from ⟨C, k, hC, hc'⟩
  let a := t / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hta : t ∈ Ioi a := show t / 2 < t by linarith
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun m r => (c m * (damping r m : ℂ)) • (fourier m : C(Torus, ℂ)))
    (g' := fun m r => ((c m * timeMultiplier m) * (damping r m : ℂ)) • (fourier m : C(Torus, ℂ)))
    ((summable_scale_damping a ha (k + 1)).mul_left C) isOpen_Ioi
    (convex_Ioi a).isPreconnected
    (fun m r _ => ?_) (fun m r hr => ?_) hta (sum_flow hc ht) hta
  · have h := ((damping_hasDerivAt m r).const_mul (c m)).smul_const
      (fourier m : C(Torus, ℂ))
    have heq : c m * ((damping r m : ℂ) * timeMultiplier m) =
        c m * timeMultiplier m * (damping r m : ℂ) := by ring
    simpa only [heq] using h
  · rw [norm_flow_mode (fun m => c m * timeMultiplier m), norm_mul, pow_succ]
    rw [← mul_assoc C, ← mul_assoc C]
    have hprod := mul_le_mul (hc' m) (time_le_scale m) (norm_nonneg _)
      (mul_nonneg hC (pow_nonneg (scale_nonneg m) k))
    have hdec : damping r m ≤ damping a m := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_right (neg_le_neg hr.le) (sq_nonneg (frequency m))
    exact mul_le_mul hprod hdec (Real.exp_pos _).le
      (mul_nonneg (mul_nonneg hC (pow_nonneg (scale_nonneg m) k)) (scale_nonneg m))

private theorem series_hasDerivAt_space {c : ℤ → ℂ} (hc : BoundedCoefficients c)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun z => series c (t, z))
      (series (fun m => c m * spaceMultiplier m) (t, x)) x := by
  have h := (series_deriv hc (p := (t, x)) ht).comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  simpa [Function.comp_def, coordinateForm_apply] using h

private theorem heatFlow_hasDerivAt_space {c : ℤ → ℂ} (hc : BoundedCoefficients c)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun z : ℝ => heatFlow c t (z : Torus))
      (heatFlow (fun m => c m * spaceMultiplier m) t (x : Torus)) x := by
  simp_rw [heatFlow_lift (bound_mul hc space_le_scale) ht,
    heatFlow_lift hc ht]
  exact series_hasDerivAt_space hc ht x

private theorem norm_fourierCoeff_le (s : C(Torus, ℂ)) (m : ℤ) :
    ‖fourierCoeff s m‖ ≤ ‖s‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := (haarAddCircle : Measure Torus))
    (f := fun x => fourier (-m) x * s x) (C := ‖s‖)
    (ae_of_all _ fun x => by
      rw [norm_mul, norm_fourier, one_mul]
      exact s.norm_coe_le_norm x)
  simpa [fourierCoeff, smul_eq_mul, Measure.real] using h

private theorem fourierCoeff_bound (s : C(Torus, ℂ)) :
    BoundedCoefficients (fourierCoeff s) := by
  refine ⟨‖s‖, 0, norm_nonneg _, fun m => ?_⟩
  simpa using norm_fourierCoeff_le s m

private theorem fourier_sub_eq (m : ℤ) (x y : Torus) :
    fourier m (y - x) = fourier m y * fourier (-m) x := by
  simp only [fourier_apply, sub_eq_add_neg, zsmul_add, zsmul_neg, toCircle_add, neg_zsmul, Circle.coe_mul]

private theorem kernel_integrates (s : C(Torus, ℂ)) {t : ℝ} (ht : 0 < t) (y : Torus) :
    (∫ x, kernel t x y * s x ∂haarAddCircle) = heatFlow (fourierCoeff s) t y := by
  let F (m : ℤ) (x : Torus) := ((damping t m : ℂ) * fourier m y) * (fourier (-m) x * s x)
  have hc (m : ℤ) : Continuous (F m) := continuous_const.mul ((fourier (-m)).continuous.mul s.continuous)
  have hb (m : ℤ) (x : Torus) : ‖F m x‖ ≤ ‖s‖ * damping t m := by
    dsimp only [F]
    simp only [norm_mul, Complex.norm_real, norm_damping, norm_fourier, mul_one, one_mul]
    rw [mul_comm ‖s‖]
    exact mul_le_mul_of_nonneg_left (s.norm_coe_le_norm x) (Real.exp_pos _).le
  have hs : Summable (fun m => ∫ x, ‖F m x‖ ∂haarAddCircle) := by
    have hd : Summable (fun m => ‖s‖ * damping t m) := by
      simpa using (summable_scale_damping t ht 0).mul_left ‖s‖
    refine .of_norm_bounded hd fun m => ?_
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    have h := norm_integral_le_of_norm_le_const (μ := (haarAddCircle : Measure Torus))
      (f := fun x => ‖F m x‖) (C := ‖s‖ * damping t m)
      (ae_of_all _ fun x => by simpa only [norm_norm] using hb m x)
    rwa [Measure.real, measure_univ, ENNReal.toReal_one, mul_one,
      Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))] at h
  have hF : ∀ x, kernel t x y * s x = ∑' m, F m x := by
    intro x
    rw [kernel, ← (summable_kernel t ht x y).tsum_mul_right]
    refine tsum_congr fun m => ?_
    rw [fourier_sub_eq]
    dsimp only [F]
    ring
  simp_rw [hF]
  rw [← integral_tsum_of_summable_integral_norm (fun m => (hc m).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) hs, heatFlow_apply (fourierCoeff_bound s) ht]
  refine tsum_congr fun m => ?_
  dsimp only [F]
  rw [integral_const_mul, fourierCoeff]
  simp only [smul_eq_mul]
  ring

private theorem bound_shift {c : ℤ → ℂ} (hc : BoundedCoefficients c) :
  BoundedCoefficients (fun m => c m * (spaceMultiplier m + Real.pi * Complex.I)) := by
  let b : ℂ := Real.pi * Complex.I
  obtain ⟨C, k, hC, hbc⟩ := hc
  refine ⟨C * (1 + ‖b‖), k + 1, mul_nonneg hC (by positivity), fun m => ?_⟩
  have hsc : 1 ≤ scale m := by unfold scale; linarith [norm_nonneg (timeMultiplier m), norm_nonneg (spaceMultiplier m)]
  have hle := (norm_add_le (spaceMultiplier m) b).trans (add_le_add_left (space_le_scale m) _)
  have hle' : ‖spaceMultiplier m + b‖ ≤ (1 + ‖b‖) * scale m := by
    linarith [mul_le_mul_of_nonneg_left hsc (norm_nonneg b)]
  rw [norm_mul, pow_succ]
  calc
    _ ≤ (C * scale m ^ k) * ((1 + ‖b‖) * scale m) :=
      mul_le_mul (hbc m) hle' (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem heatFlow_shift {c : ℤ → ℂ} (hc : BoundedCoefficients c)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun z : ℝ => heatFlow c t (z : Torus))
      (heatFlow (fun m => c m * (spaceMultiplier m + Real.pi * Complex.I)) t (x : Torus) -
        (Real.pi * Complex.I) * heatFlow c t (x : Torus)) x := by
  let b : ℂ := Real.pi * Complex.I
  have hshift : BoundedCoefficients (fun m => c m * (spaceMultiplier m + b)) := bound_shift hc
  have heq : heatFlow (fun m => c m * (spaceMultiplier m + b)) t (x : Torus) =
      heatFlow (fun m => c m * spaceMultiplier m) t (x : Torus) +
        b * heatFlow c t (x : Torus) := by
    simp only [heatFlow_apply hshift ht, heatFlow_apply (bound_mul hc space_le_scale) ht,
      heatFlow_apply hc ht]
    have hsum : ∀ {d : ℤ → ℂ}, BoundedCoefficients d →
        Summable (fun m => (d m * (damping t m : ℂ)) * fourier m (x : Torus)) :=
      fun hd => (ContinuousLinearMap.summable (ContinuousMap.evalCLM ℂ (x : Torus)) (sum_flow hd ht))
    rw [← (hsum hc).tsum_mul_left, ← (hsum (bound_mul hc space_le_scale)).tsum_add
      ((hsum hc).mul_left b)]
    apply tsum_congr
    intro m
    ring
  change HasDerivAt _ (heatFlow (fun m => c m * (spaceMultiplier m + b)) t (x : Torus) -
      b * heatFlow c t (x : Torus)) x
  rw [heq, add_sub_cancel_right]
  exact heatFlow_hasDerivAt_space hc ht x

private theorem eigenvalue (m : ℤ) :
    (spaceMultiplier m + Real.pi * Complex.I) ^ 2 = timeMultiplier m := by
  unfold spaceMultiplier timeMultiplier frequency
  push_cast
  rw [show (2 * (Real.pi : ℂ) * Complex.I * m + Real.pi * Complex.I) =
    ((Real.pi : ℂ) * (2 * m + 1)) * Complex.I by ring, mul_pow, Complex.I_sq]
  ring
private theorem coe_one_eq_zero : ((1 : ℝ) : Torus) = ((0 : ℝ) : Torus) := by
  simpa using AddCircle.coe_add_period (1 : ℝ) 0

private theorem fourierCoeffOn_unit (f : Torus → ℂ) (m : ℤ) :
    fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (fun x : ℝ => f (x : Torus)) m =
      fourierCoeff f m := by
  rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral _ _ 0]
  simp

private theorem coeff_derivative {f df : C(Torus, ℂ)}
    (hd : ∀ x : ℝ, HasDerivAt (fun z : ℝ => f (z : Torus)) (df (x : Torus)) x)
    {m : ℤ} (hm : m ≠ 0) :
    fourierCoeff df m = spaceMultiplier m * fourierCoeff f m := by
  have hd' : Continuous (fun x : ℝ => df (x : Torus)) :=
    df.continuous.comp (AddCircle.continuous_mk' 1)
  have h := fourierCoeffOn_of_hasDerivAt (show (0 : ℝ) < 1 by norm_num) hm (fun x _ => hd x)
    (hd'.intervalIntegrable 0 1)
  rw [fourierCoeffOn_unit, fourierCoeffOn_unit, coe_one_eq_zero, sub_self, mul_zero,
    zero_sub, Complex.ofReal_one, Complex.ofReal_zero, sub_zero, one_mul] at h
  have hn : (-2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) ≠ 0 := by
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hm'
  rw [one_div, eq_inv_mul_iff_mul_eq₀ hn] at h
  unfold spaceMultiplier
  linear_combination h

private theorem summable_coeff {f df ddf : C(Torus, ℂ)}
    (hd : ∀ x : ℝ, HasDerivAt (fun z : ℝ => f (z : Torus)) (df (x : Torus)) x)
    (hdd : ∀ x : ℝ, HasDerivAt (fun z : ℝ => df (z : Torus)) (ddf (x : Torus)) x) :
    Summable (fourierCoeff f) := by
  apply Summable.of_norm_bounded_eventually (g := fun m : ℤ => ‖ddf‖ * (1 / (m : ℝ) ^ (2 : ℕ)))
  · exact ((Real.summable_one_div_int_pow (p := 2)).2 (by norm_num)).mul_left _
  filter_upwards [eventually_cofinite_ne (0 : ℤ)] with m hm
  have hm' : m ≠ 0 := by simpa using hm
  have hn : (m : ℝ) ≠ 0 := by exact_mod_cast hm'
  rw [mul_one_div]
  apply (le_div_iff₀ (sq_pos_of_ne_zero hn)).2
  have he := norm_fourierCoeff_le ddf m
  rw [coeff_derivative hdd hm', coeff_derivative hd hm', norm_mul, norm_mul, ← mul_assoc] at he
  have hs : |(m : ℝ)| ≤ ‖spaceMultiplier m‖ := by
    simp only [spaceMultiplier, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    norm_num
    nlinarith [Real.pi_gt_three, abs_nonneg (m : ℝ),
      mul_nonneg (show 0 ≤ 2 * Real.pi - 1 by linarith [Real.pi_gt_three]) (abs_nonneg (m : ℝ))]
  rw [← sq_abs (m : ℝ)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hs 2)
    (norm_nonneg _)).trans (by simpa [pow_two, mul_comm] using he)

private theorem periodic_ibp {p q dp dq : Torus → ℂ}
    (hp : ∀ x : ℝ, HasDerivAt (fun z : ℝ => p (z : Torus)) (dp (x : Torus)) x)
    (hq : ∀ x : ℝ, HasDerivAt (fun z : ℝ => q (z : Torus)) (dq (x : Torus)) x)
    (hpc : Continuous dp) (hqc : Continuous dq) :
    (∫ x, (star (dp x) * q x).re ∂(volume : Measure Torus)) =
      -(∫ x, (star (p x) * dq x).re ∂(volume : Measure Torus)) := by
  let f (x : ℝ) := (star (p (x : Torus)) * q (x : Torus)).re
  let a (x : ℝ) := (star (dp (x : Torus)) * q (x : Torus)).re
  let b (x : ℝ) := (star (p (x : Torus)) * dq (x : Torus)).re
  have hder (x : ℝ) : HasDerivAt f (a x + b x) x := by
    have hp' := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x (hp x)
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hp'.mul (hq x))
    simpa [f, a, b, Function.comp_def, Complex.add_re, add_comm] using h
  have hp0 : Continuous (fun z : ℝ => p (z : Torus)) := continuous_iff_continuousAt.mpr
    fun x => (hp x).continuousAt
  have hq0 : Continuous (fun z : ℝ => q (z : Torus)) := continuous_iff_continuousAt.mpr
    fun x => (hq x).continuousAt
  have hac : Continuous a := Complex.continuous_re.comp
    (((continuous_star.comp (hpc.comp (AddCircle.continuous_mk' 1)))).mul hq0)
  have hbc : Continuous b := Complex.continuous_re.comp
    ((continuous_star.comp hp0).mul (hqc.comp (AddCircle.continuous_mk' 1)))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := f) (f' := fun x => a x + b x)
    (fun x _ => hder x) ((hac.add hbc).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_add (hac.intervalIntegrable 0 1) (hbc.intervalIntegrable 0 1)] at h
  have hz : f 1 - f 0 = 0 := by simp [f, coe_one_eq_zero]
  change (∫ x in (0 : ℝ)..(1 : ℝ), a x) + (∫ x in (0 : ℝ)..(1 : ℝ), b x) = _ at h
  have ha := AddCircle.intervalIntegral_preimage (1 : ℝ) 0 (fun x => (star (dp x) * q x).re)
  have hb := AddCircle.intervalIntegral_preimage (1 : ℝ) 0 (fun x => (star (p x) * dq x).re)
  rw [zero_add] at ha hb
  change (∫ x in (0 : ℝ)..(1 : ℝ), a x) = _ at ha
  change (∫ x in (0 : ℝ)..(1 : ℝ), b x) = _ at hb
  rw [ha, hb, hz] at h
  exact eq_neg_of_add_eq_zero_left h

private def coord : Coordinates 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

private def realChart (a : ℝ) : OpenPartialHomeomorph Torus ℝ :=
  (AddCircle.openPartialHomeomorphCoe 1 a).symm

private def circleChart (a : ℝ) : OpenPartialHomeomorph Torus (Coordinates 1) :=
  (realChart a).transHomeomorph coord.symm.toHomeomorph

private def rep (x : Torus) : ℝ := (AddCircle.equivIco 1 0 x : ℝ)

private theorem coe_rep (x : Torus) : ((rep x : ℝ) : Torus) = x :=
  (AddCircle.equivIco 1 0).symm_apply_apply x

private def start (x : Torus) : ℝ := rep x - 1 / 2

private instance : ChartedSpace (Coordinates 1) Torus where
  atlas := range circleChart
  chartAt x := circleChart (start x)
  mem_chart_source x := by
    have h : rep x ∈ (AddCircle.openPartialHomeomorphCoe 1 (start x)).source := by
      change rep x ∈ Ioo (start x) (start x + 1)
      dsimp only [start]
      exact ⟨by linarith, by linarith⟩
    have hx := (AddCircle.openPartialHomeomorphCoe 1 (start x)).map_source h
    change ((rep x : ℝ) : Torus) ∈ (circleChart (start x)).source at hx
    rwa [coe_rep] at hx
  chart_mem_atlas x := mem_range_self (start x)

private theorem realChart_shift (a v : ℝ) (hv : (v : Torus) ∈ (realChart a).source) :
    (fun r : ℝ => realChart a (r : Torus)) =ᶠ[𝓝 v]
      fun r => r + (realChart a (v : Torus) - v) := by
  let y := realChart a (v : Torus)
  have hy : y ∈ Ioo a (a + 1) := (realChart a).map_source hv
  have he : (y : Torus) = (v : Torus) := (realChart a).left_inv hv
  have hc : Continuous (fun r : ℝ => r + (y - v)) := continuous_id.add continuous_const
  have hn : ∀ᶠ r in 𝓝 v, r + (y - v) ∈ Ioo a (a + 1) := by
    apply hc.continuousAt.eventually
    change ∀ᶠ r in 𝓝 (v + (y - v)), r ∈ Ioo a (a + 1)
    rw [show v + (y - v) = y by ring]
    exact isOpen_Ioo.mem_nhds hy
  filter_upwards [hn] with r hr
  have hq : ((r + (y - v) : ℝ) : Torus) = (r : Torus) := by
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, he, sub_self, add_zero]
  have hi := (AddCircle.openPartialHomeomorphCoe 1 a).left_inv hr
  change realChart a ((r + (y - v) : ℝ) : Torus) = r + (y - v) at hi
  rwa [hq] at hi

private theorem circleChart_transition (a b : ℝ) (z : Coordinates 1)
    (hz : z ∈ ((circleChart a).symm.trans (circleChart b)).source) :
    ((circleChart a).symm.trans (circleChart b) : Coordinates 1 → Coordinates 1) =ᶠ[𝓝 z]
      fun w => w + coord.symm (realChart b ((coord z : ℝ) : Torus) - coord z) := by
  have hb : ((coord z : ℝ) : Torus) ∈ (realChart b).source := hz.2
  have h := (realChart_shift b (coord z) hb).comp_tendsto coord.continuous.continuousAt
  filter_upwards [h] with w hw
  change coord.symm (realChart b ((coord w : ℝ) : Torus)) = _
  change realChart b ((coord w : ℝ) : Torus) =
    coord w + (realChart b ((coord z : ℝ) : Torus) - coord z) at hw
  rw [hw, map_add, coord.symm_apply_apply]

private instance : IsManifold (Model 1) ∞ Torus := by
  apply isManifold_of_contDiffOn
  rintro e e' ⟨a, rfl⟩ ⟨b, rfl⟩
  simp only [Model, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, preimage_id, range_id, inter_univ]
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  refine ContDiffAt.congr_of_eventuallyEq ?_ (circleChart_transition a b z hz)
  exact (contDiff_id.add contDiff_const).contDiffAt

private theorem transition_deriv (a b : ℝ) (z : Coordinates 1)
    (hz : z ∈ ((circleChart a).symm.trans (circleChart b)).source) :
    fderiv ℝ (circleChart b ∘ (circleChart a).symm) z = 1 := by
  change fderiv ℝ (⇑((circleChart a).symm.trans (circleChart b))) z = 1
  rw [(circleChart_transition a b z hz).fderiv_eq]
  exact ((hasFDerivAt_id z).add_const _).fderiv

private theorem tangent_coordChange (a b x : Torus)
    (ha : x ∈ (chartAt (Coordinates 1) a).source)
    (hb : x ∈ (chartAt (Coordinates 1) b).source) :
    (tangentBundleCore (Model 1) Torus).coordChange (achart (Coordinates 1) a)
      (achart (Coordinates 1) b) x = 1 := by
  rw [tangentBundleCore_coordChange]
  change fderivWithin ℝ ((circleChart (start b)) ∘ (circleChart (start a)).symm)
    (range (id : Coordinates 1 → Coordinates 1)) (circleChart (start a) x) = 1
  rw [range_id, fderivWithin_univ]
  apply transition_deriv
  refine ⟨(circleChart (start a)).map_source ha, ?_⟩
  change (circleChart (start a)).symm (circleChart (start a) x) ∈ (circleChart (start b)).source
  rwa [(circleChart (start a)).left_inv ha]

private theorem tangent_triv (a x : Torus)
    (h : x ∈ (chartAt (Coordinates 1) a).source) :
    (trivializationAt (Coordinates 1) (Tangent (n := 1) (M := Torus)) a).continuousLinearMapAt ℝ x =
      ContinuousLinearMap.id ℝ (Coordinates 1) := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core h]
  exact tangent_coordChange x a x (mem_chart_source _ x) h

private theorem tangent_triv_inv (a x : Torus)
    (h : x ∈ (chartAt (Coordinates 1) a).source) :
    (trivializationAt (Coordinates 1) (Tangent (n := 1) (M := Torus)) a).symmL ℝ x = ContinuousLinearMap.id ℝ (Coordinates 1) := by
  rw [TangentBundle.symmL_trivializationAt_eq_core h]
  exact tangent_coordChange a x x h (mem_chart_source _ x)

private def constantInner : Coordinates 1 →L[ℝ] Coordinates 1 →L[ℝ] ℝ :=
  innerSL ℝ

private def metric : ContMDiffRiemannianMetric (Model 1) ∞ (Coordinates 1)
    (Tangent (n := 1) (M := Torus)) where
  inner _ := constantInner
  symm _ v w := (riemannianMetricVectorSpace (Coordinates 1)).symm 0 v w
  pos _ v hv := (riemannianMetricVectorSpace (Coordinates 1)).pos 0 v hv
  isVonNBounded _ := (riemannianMetricVectorSpace (Coordinates 1)).isVonNBounded 0
  contMDiff := by
    intro x
    apply (contMDiffAt_section (IB := Model 1) (F := Coordinates 1 →L[ℝ] Coordinates 1 →L[ℝ] ℝ)
      (E := fun y : Torus => Tangent (n := 1) y →L[ℝ] Tangent (n := 1) y →L[ℝ] ℝ)
      (s := fun _ => constantInner) x).2
    refine ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_const (c := constantInner)) ?_
    filter_upwards [(chartAt (Coordinates 1) x).open_source.mem_nhds
      (mem_chart_source (Coordinates 1) x)] with y hy
    have hdual : (trivializationAt (Coordinates 1 →L[ℝ] ℝ)
        (fun y : Torus => Tangent (n := 1) y →L[ℝ] ℝ) x).continuousLinearMapAt ℝ y =
          ContinuousLinearMap.id ℝ (Coordinates 1 →L[ℝ] ℝ) := by
      have hbase : y ∈ (trivializationAt (Coordinates 1 →L[ℝ] ℝ)
          (fun y : Torus => Tangent (n := 1) y →L[ℝ] ℝ) x).baseSet := ⟨hy, mem_univ y⟩
      ext u v
      rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hbase]
      simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        tangent_triv_inv x y hy]
      rfl
    rw [hom_trivializationAt_apply]
    ext v w
    simp [ContinuousLinearMap.inCoordinates, hdual, tangent_triv_inv x y hy,
      ContinuousLinearMap.id_apply]
    rfl

private theorem metricMatrix_eq (a x : Torus)
    (hx : x ∈ (chartAt (Coordinates 1) a).source) :
    metricMatrix (n := 1) metric a x = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  have h := (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.1 (0 : Fin 1)
  simp only [metricMatrix, tangent_triv_inv a x hx, ContinuousLinearMap.id_apply,
    Matrix.one_apply_eq]
  change @inner ℝ (Coordinates 1) _ (EuclideanSpace.basisFun (Fin 1) ℝ 0)
    (EuclideanSpace.basisFun (Fin 1) ℝ 0) = 1
  rw [real_inner_self_eq_norm_sq, h]
  norm_num

private abbrev Line := ModelFiber 1

private abbrev Triv : Torus → Type := Bundle.Trivial Torus Line

private lemma line_norm (v : Line) : ‖v‖ = ‖v 0‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg (v 0))).mpr ?_) (norm_le_pi_norm v 0)
  intro i
  fin_cases i
  exact le_rfl

private instance : InnerProductSpace ℂ Line where
  inner x y := inner ℂ (x 0) (y 0)
  norm_sq_eq_re_inner x := by
    rw [line_norm]
    exact norm_sq_eq_re_inner (𝕜 := ℂ) (x 0)
  conj_inner_symm _ _ := inner_conj_symm _ _
  add_left _ _ _ := inner_add_left _ _ _
  smul_left _ _ _ := inner_smul_left _ _ _

private theorem line_inner (v w : Line) : inner ℂ v w = star (v 0) * w 0 := by
  change inner ℂ (v 0) (w 0) = _
  exact RCLike.inner_apply' (v 0) (w 0)

private instance : InnerProductSpace ℝ Line := InnerProductSpace.complexToReal

private theorem smoothSection_iff {s : Torus → Line} :
    SmoothSection (n := 1) (k := 1) (E := Triv) s ↔
      ContMDiff (Model 1) 𝓘(ℝ, Line) ∞ s := by
  simp only [SmoothSection, ContMDiff, contMDiffAt_section]
  rfl

private theorem realChart_measure (a : ℝ) :
    Measure.map (realChart a) ((volume : Measure Torus).restrict (realChart a).source) =
      (volume : Measure ℝ).restrict (Ioo a (a + 1)) := by
  ext s hs
  have hma := (realChart a).continuousOn.aemeasurable (μ := (volume : Measure Torus))
    (realChart a).open_source.measurableSet
  rw [Measure.map_apply_of_aemeasurable hma hs, Measure.restrict_apply hs]
  let U := (realChart a) ⁻¹' s ∩ (realChart a).source
  have hsource := (realChart a).open_source.measurableSet
  have hU : MeasurableSet U := by
    classical
    have hm := (realChart a).continuousOn.measurable_piecewise continuous_const.continuousOn
      hsource (g := fun _ => (0 : ℝ))
    have hme : U = ((realChart a).source.piecewise (realChart a) (fun _ => (0 : ℝ))) ⁻¹' s ∩
        (realChart a).source := by
      ext x
      by_cases hx : x ∈ (realChart a).source <;> simp [U, hx]
    rw [hme]
    exact (hm hs).inter hsource
  rw [Measure.restrict_apply' hsource]
  change (volume : Measure Torus) U = _
  rw [AddCircle.add_projection_respects_measure 1 a hU]
  have he : (QuotientAddGroup.mk ⁻¹' U) ∩ Ioo a (a + 1) = s ∩ Ioo a (a + 1) := by
    ext z
    have hleft (hz : z ∈ Ioo a (a + 1)) : realChart a (z : Torus) = z :=
      (AddCircle.openPartialHomeomorphCoe 1 a).left_inv hz
    simp only [mem_inter_iff, mem_preimage, U]
    constructor
    · rintro ⟨⟨hm, _⟩, hz⟩
      exact ⟨by rwa [hleft hz] at hm, hz⟩
    · rintro ⟨hm, hz⟩
      refine ⟨⟨?_, (AddCircle.openPartialHomeomorphCoe 1 a).map_source hz⟩, hz⟩
      rwa [hleft hz]
  have hpre : MeasurableSet (QuotientAddGroup.mk ⁻¹' U) :=
    (AddCircle.continuous_mk' (1 : ℝ)).measurable hU
  rw [← Measure.restrict_apply hpre, ← restrict_Ioo_eq_restrict_Ioc,
    Measure.restrict_apply hpre, he]

private theorem circleChart_measure (a : ℝ) :
    Measure.map (circleChart a) ((volume : Measure Torus).restrict (circleChart a).source) =
      (volume : Measure (Coordinates 1)).restrict (circleChart a).target := by
  change Measure.map (coord.symm ∘ realChart a)
    ((volume : Measure Torus).restrict (realChart a).source) =
      (volume : Measure (Coordinates 1)).restrict (circleChart a).target
  have hc := coord.symm.measurePreserving
  rw [← AEMeasurable.map_map_of_aemeasurable hc.measurable.aemeasurable
    ((realChart a).continuousOn.aemeasurable (realChart a).open_source.measurableSet)]
  rw [realChart_measure a, ← hc.map_eq,
    Measure.restrict_map hc.measurable (circleChart a).open_target.measurableSet]
  congr 1

private theorem riemannianVolume : IsRiemannianVolume (n := 1) metric (volume : Measure Torus) := by
  intro a
  change Measure.map (circleChart (start a)) (volume.restrict (circleChart (start a)).source) = _
  rw [circleChart_measure]
  symm
  rw [← withDensity_one (μ := (volume : Measure (Coordinates 1)).restrict (circleChart (start a)).target)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem ((circleChart (start a)).open_target.measurableSet)] with z hz
  have hz' := (circleChart (start a)).map_target hz
  change ENNReal.ofReal (Real.sqrt (metricMatrix (n := 1) metric a
    ((circleChart (start a)).symm z)).det) = 1
  rw [metricMatrix_eq a ((circleChart (start a)).symm z) hz', Matrix.det_one,
    Real.sqrt_one, ENNReal.ofReal_one]

private theorem contMDiff_iff_lift {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Torus → F} {n : ℕ∞ω} :
    ContMDiff (Model 1) 𝓘(ℝ, F) n f ↔ ContDiff ℝ n (fun r : ℝ => f (r : Torus)) := by
  constructor
  · intro hf
    rw [contDiff_iff_contDiffAt]
    intro r
    let a : Torus := r
    let c := circleChart (start a)
    have ha : a ∈ c.source := mem_chart_source _ a
    have h := (contMDiffAt_iff_source.mp (hf a))
    change ContMDiffWithinAt 𝓘(ℝ, Coordinates 1) 𝓘(ℝ, F) n (f ∘ c.symm)
      (range (id : Coordinates 1 → Coordinates 1)) (c a) at h
    rw [range_id, contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt] at h
    have hs : (fun z : ℝ => f (z : Torus)) =
        (f ∘ c.symm) ∘ (fun z : ℝ => coord.symm (z + (realChart (start a) a - r))) := by
      funext z
      change f (z : Torus) = f ((coord (coord.symm (z + (realChart (start a) a - r))) : ℝ) : Torus)
      rw [coord.apply_symm_apply, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub]
      rw [show ((realChart (start a) a : ℝ) : Torus) = a from (realChart (start a)).left_inv ha]
      simp [a]
    rw [hs]
    have he : coord.symm (r + (realChart (start a) a - r)) = c a := by
      rw [show r + (realChart (start a) a - r) = realChart (start a) a by ring]
      rfl
    rw [← he] at h
    refine h.comp r ?_
    exact ((coord.symm : ℝ →L[ℝ] Coordinates 1).contDiff.comp
      (contDiff_id.add contDiff_const)).contDiffAt
  · intro hf a
    rw [contMDiffAt_iff_source]
    change ContMDiffWithinAt 𝓘(ℝ, Coordinates 1) 𝓘(ℝ, F) n
      ((fun r : ℝ => f (r : Torus)) ∘ (coord : Coordinates 1 → ℝ))
      (range (id : Coordinates 1 → Coordinates 1)) (circleChart (start a) a)
    exact ((hf.comp (coord : Coordinates 1 →L[ℝ] ℝ).contDiff).contDiffAt.contMDiffAt).contMDiffWithinAt
private theorem kernel_lift (t x y : ℝ) :
    kernel t (x : Torus) (y : Torus) = series (fun _ => 1) (t, y - x) := by
  rw [kernel, series]
  apply tsum_congr
  intro m
  rw [← QuotientAddGroup.mk_sub]
  simpa only [one_mul] using (mode_eq (fun _ => 1) m (t, y - x)).symm

private theorem constant_coeff_bound (c : ℂ) : BoundedCoefficients (fun _ => c) :=
  ⟨‖c‖, 0, norm_nonneg c, fun _ => by simp⟩

private theorem series_smoothAt {c : ℤ → ℂ} (hc : BoundedCoefficients c)
    {p : ℝ × ℝ} (hp : 0 < p.1) : ContDiffAt ℝ ∞ (series c) p :=
  (series_smooth c hc p ⟨hp, mem_univ _⟩).contDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)

private theorem kernel_smooth :
    ContMDiffOn (𝓘(ℝ, ℝ).prod ((Model 1).prod (Model 1))) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × Torus × Torus => kernel p.1 p.2.1 p.2.2) (Ioi 0 ×ˢ univ) := by
  rintro ⟨t, x, y⟩ hp
  apply ContMDiffAt.contMDiffWithinAt
  rw [contMDiffAt_iff_source]
  change ContMDiffWithinAt 𝓘(ℝ, ℝ × Coordinates 1 × Coordinates 1) 𝓘(ℝ, ℂ) ∞
    (fun p => kernel p.1 ((coord p.2.1 : ℝ) : Torus) ((coord p.2.2 : ℝ) : Torus)) _
    (t, circleChart (start x) x, circleChart (start y) y)
  simp_rw [kernel_lift]
  let F : ℝ × Coordinates 1 × Coordinates 1 → ℝ × ℝ :=
    fun p => (p.1, coord p.2.2 - coord p.2.1)
  have hF : ContDiff ℝ ∞ F := by
    have h : ContDiff ℝ ∞ (coord : Coordinates 1 →L[ℝ] ℝ) := coord.toContinuousLinearEquiv.contDiff
    exact contDiff_fst.prodMk ((h.comp (contDiff_snd.comp contDiff_snd)).sub
      (h.comp (contDiff_fst.comp contDiff_snd)))
  have hs := series_smoothAt (constant_coeff_bound 1)
    (p := F (t, circleChart (start x) x, circleChart (start y) y)) hp.1
  exact (hs.comp _ hF.contDiffAt).contMDiffAt.contMDiffWithinAt

private theorem volume_eq_haar : (volume : Measure Torus) = haarAddCircle := by
  simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ)))

private theorem l2SqBound {F : Type} [NormedAddCommGroup F] (f : C(Torus, F)) :
    (∫⁻ x, ‖f x‖ₑ ^ 2 ∂(volume : Measure Torus)) ≤ ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [volume_eq_haar]
  calc
    _ ≤ ∫⁻ _ : Torus, ENNReal.ofReal ‖f‖ ^ 2 ∂haarAddCircle := by
      apply lintegral_mono
      intro x
      change ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal ‖f‖ ^ 2
      rw [← ofReal_norm]
      gcongr
      exact f.norm_coe_le_norm x
    _ = _ := by simp [ENNReal.ofReal_pow (norm_nonneg f)]

private theorem l2SqTendsto {F A : Type} [NormedAddCommGroup F] {L : Filter A}
    {f : A → C(Torus, F)} (hf : Tendsto f L (𝓝 0)) :
    Tendsto (fun t => ∫⁻ x, ‖f t x‖ₑ ^ 2 ∂(volume : Measure Torus)) L (𝓝 0) := by
  have h : Tendsto (fun t => ENNReal.ofReal (‖f t‖ ^ 2)) L (𝓝 0) := by
    have hc : Continuous (fun v : C(Torus, F) => ENNReal.ofReal (‖v‖ ^ 2)) :=
      ENNReal.continuous_ofReal.comp (continuous_norm.pow 2)
    simpa [Function.comp_def] using (hc.tendsto 0).comp hf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) (fun t => l2SqBound (f t))

private theorem heat_initial (s : C(Torus, ℂ)) (hs : Summable (fourierCoeff s)) :
    Tendsto (heatFlow (fourierCoeff s)) (𝓝[>] (0 : ℝ)) (𝓝 s) := by
  simpa only [(hasSum_fourier_series_of_summable hs).tsum_eq] using heatFlow_tendsto hs

private theorem heat_differenceQuotient {c : ℤ → ℂ} (hc : BoundedCoefficients c)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r => (r - t)⁻¹ • (heatFlow c r - heatFlow c t) -
      heatFlow (fun m => c m * timeMultiplier m) t) (𝓝[≠] t) (𝓝 0) := by
  have h := (heatFlow_hasDerivAt hc ht).tendsto_slope.sub
    (tendsto_const_nhds (x := heatFlow (fun m => c m * timeMultiplier m) t))
  simpa [slope] using h

private theorem star_mul_shift (u v : ℂ) :
    star ((Real.pi * Complex.I) * u) * v = -(star u * ((Real.pi * Complex.I) * v)) := by
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring
private theorem covariant_ibp {p q dp dq : Torus → ℂ}
    (hp : ∀ x : ℝ, HasDerivAt (fun z : ℝ => p (z : Torus))
      (dp (x : Torus) - (Real.pi * Complex.I) * p (x : Torus)) x)
    (hq : ∀ x : ℝ, HasDerivAt (fun z : ℝ => q (z : Torus))
      (dq (x : Torus) - (Real.pi * Complex.I) * q (x : Torus)) x)
    (hp0 : Continuous p) (hq0 : Continuous q) (hp1 : Continuous dp) (hq1 : Continuous dq) :
    (∫ x, (star (dp x) * q x).re ∂(volume : Measure Torus)) =
      -(∫ x, (star (p x) * dq x).re ∂(volume : Measure Torus)) := by
  let B : ℂ := Real.pi * Complex.I
  let a := fun x => (star (dp x) * q x).re
  let b := fun x => (star (p x) * dq x).re
  let d := fun x => (star (p x) * (B * q x)).re
  have hc {f : Torus → ℝ} (h : Continuous f) : Integrable f (volume : Measure Torus) :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ha : Integrable a (volume : Measure Torus) := hc (Complex.continuous_re.comp (hp1.star.mul hq0))
  have hb : Integrable b (volume : Measure Torus) := hc (Complex.continuous_re.comp (hp0.star.mul hq1))
  have hd : Integrable d (volume : Measure Torus) := hc
    (Complex.continuous_re.comp (hp0.star.mul (continuous_const.mul hq0)))
  have h := periodic_ibp hp hq (hp1.sub (continuous_const.mul hp0)) (hq1.sub (continuous_const.mul hq0))
  have he₁ (x : Torus) : (star (dp x - B * p x) * q x).re = a x + d x := by
    rw [star_sub, sub_mul, star_mul_shift, sub_neg_eq_add, Complex.add_re]
  have he₂ (x : Torus) : (star (p x) * (dq x - B * q x)).re = b x - d x := by
    rw [mul_sub, Complex.sub_re]
  change (∫ x, (star (dp x - B * p x) * q x).re ∂(volume : Measure Torus)) =
    -(∫ x, (star (p x) * (dq x - B * q x)).re ∂(volume : Measure Torus)) at h
  simp_rw [he₁, he₂] at h
  rw [integral_add ha hd, integral_sub hb hd] at h
  linarith

private theorem heat_weak {c : ℤ → ℂ} (hc : BoundedCoefficients c) {t : ℝ} (ht : 0 < t)
    {q dq : Torus → ℂ} (hq : ∀ x : ℝ, HasDerivAt (fun z : ℝ => q (z : Torus))
      (dq (x : Torus) - (Real.pi * Complex.I) * q (x : Torus)) x)
    (hq0 : Continuous q) (hq1 : Continuous dq) :
    (∫ x, (star (heatFlow (fun m => c m * timeMultiplier m) t x) * q x).re ∂(volume : Measure Torus)) =
      -(∫ x, (star (heatFlow (fun m => c m * (spaceMultiplier m + Real.pi * Complex.I)) t x) *
        dq x).re ∂(volume : Measure Torus)) := by
  have hh := heatFlow_shift (bound_shift hc) ht
  simp_rw [mul_assoc, ← pow_two, eigenvalue] at hh
  apply covariant_ibp _ hq (ContinuousMap.continuous _) hq0 (ContinuousMap.continuous _) hq1
  intro x
  simpa only [mul_assoc] using hh x

private def axis : Coordinates 1 →L[ℝ] ℝ := coord.toContinuousLinearEquiv.toContinuousLinearMap

private def shift : ℂ := Real.pi * Complex.I

private def connectionTerm (v : Line) : Coordinates 1 →L[ℝ] Line :=
  axis.smulRight (shift • v)

private theorem mdiff_trivial {s : Torus → Line} {x : Torus}
    (h : MDifferentiableAt (Model 1) ((Model 1).prod 𝓘(ℝ, Line))
      (fun y => TotalSpace.mk' Line y (s y) : Torus → TotalSpace Line Triv) x) :
    MDifferentiableAt (Model 1) 𝓘(ℝ, Line) s x := by
  exact (mdifferentiableAt_section (E := Triv) (Model 1) s).mp h

private def flatDeriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : Torus → F) (x : Torus) : Coordinates 1 →L[ℝ] F :=
  mvfderiv (I := Model 1) s x

set_option maxHeartbeats 1000000 in
private def connection : Connection (n := 1) (k := 1) (E := Triv) where
  toFun s x := (flatDeriv s x + connectionTerm (s x) : Coordinates 1 →L[ℝ] Line)
  isCovariantDerivativeOnUniv := by
    constructor
    · intro s r x hs hr hx
      have hs' := mdiff_trivial hs
      have hr' := mdiff_trivial hr
      simp only [flatDeriv, mvfderiv_add hs' hr']
      ext v i
      change ((flatDeriv s x + flatDeriv r x + connectionTerm (s x + r x)) v) i =
        ((flatDeriv s x + connectionTerm (s x) + (flatDeriv r x + connectionTerm (r x))) v) i
      simp [connectionTerm, smul_add]
      ring
    · intro s a x hs ha hx
      have hs' := mdiff_trivial hs
      simp only [flatDeriv, mvfderiv_smul ha hs']
      ext v i
      let D : Coordinates 1 →L[ℝ] Line := (mvfderiv (I := Model 1) a x).smulRight (s x)
      change a x • (flatDeriv s x v i) + D v i + axis v • (shift * (a x • s x i)) =
        a x • (flatDeriv s x v i + axis v • (shift * s x i)) + D v i
      simp only [Complex.real_smul]
      ring


private theorem smooth_derivative {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Torus → F} {x : Torus}
    (h : ContMDiffAt (Model 1) 𝓘(ℝ, F) ∞ s x) :
    ContMDiffAt (Model 1) 𝓘(ℝ, Coordinates 1 →L[ℝ] F) ∞
      (flatDeriv s) x := by
  have h' := h.mfderiv_const (m := ∞) (by simp)
  apply h'.congr_of_eventuallyEq
  filter_upwards [(chartAt (Coordinates 1) x).open_source.mem_nhds
    (mem_chart_source (Coordinates 1) x)] with y hy
  symm
  change inTangentCoordinates (Model 1) 𝓘(ℝ, F) id s
    (mfderiv (Model 1) 𝓘(ℝ, F) s) x y = flatDeriv s y
  have he := inTangentCoordinates_eq (I := Model 1) (I' := 𝓘(ℝ, F))
    (x₀ := x) (x := y) id s (mfderiv (Model 1) 𝓘(ℝ, F) s) hy (mem_univ (s y))
  simp only [id_eq, tangent_coordChange x y y hy (mem_chart_source _ y),
    TangentBundle.coordChange_model_space] at he
  rw [he]
  ext v
  rfl

private theorem connection_smooth : CovariantDerivative.ContMDiffCovariantDerivative
    (connection : CovariantDerivative (Model 1) Line Triv) ∞ := by
  refine ⟨⟨?_⟩⟩
  intro s hs
  have h : ContMDiff (Model 1) 𝓘(ℝ, Line) ∞ s := by
    apply smoothSection_iff.mp
    simpa [SmoothSection, contMDiffOn_univ] using hs
  rw [contMDiffOn_univ]
  intro x
  with_unfolding_all rw [contMDiffAt_section]
  have hlin : ContMDiffAt (Model 1) 𝓘(ℝ, Coordinates 1 →L[ℝ] Line) ∞
      (fun y => connectionTerm (s y)) x := by
    let B : Line →L[ℝ] (Coordinates 1 →L[ℝ] Line) :=
      (ContinuousLinearMap.smulRightL ℝ _ _ axis).comp
        ((shift • ContinuousLinearMap.id ℂ Line).restrictScalars ℝ)
    exact B.contMDiff.contMDiffAt.comp x (h x)
  apply ((smooth_derivative (h x)).add hlin).congr_of_eventuallyEq
  filter_upwards [(chartAt (Coordinates 1) x).open_source.mem_nhds
    (mem_chart_source (Coordinates 1) x)] with y hy
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    tangent_triv_inv x y hy, connection]
  rfl

private theorem quotient_hasMFDerivAt (r : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (Model 1) (fun z : ℝ => (z : Torus)) r
      (coord.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
  refine ⟨(AddCircle.continuous_mk' 1).continuousAt, ?_⟩
  change HasFDerivWithinAt (fun z : ℝ => circleChart (start (r : Torus)) (z : Torus))
    (coord.symm.toContinuousLinearEquiv.toContinuousLinearMap) (range (id : ℝ → ℝ)) r
  apply HasFDerivAt.hasFDerivWithinAt
  let a := start (r : Torus)
  have hs := realChart_shift a r (mem_chart_source (Coordinates 1) (r : Torus))
  have hd := (coord.symm.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp r
    ((hasFDerivAt_id r).add_const (realChart a (r : Torus) - r))
  refine (show HasFDerivAt _ (coord.symm.toContinuousLinearEquiv.toContinuousLinearMap) r
    from hd).congr_of_eventuallyEq ?_
  filter_upwards [hs] with z hz
  exact congrArg coord.symm hz

private theorem lift_hasDerivAt {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Torus → F} {r : ℝ} (h : MDifferentiableAt (Model 1) 𝓘(ℝ, F) s (r : Torus)) :
    HasDerivAt (fun z : ℝ => s (z : Torus))
      (mvfderiv (I := Model 1) s (r : Torus) (coord.symm 1)) r := by
  have hf : HasFDerivAt (fun z : ℝ => s (z : Torus))
      ((flatDeriv s (r : Torus)).comp coord.symm.toContinuousLinearEquiv.toContinuousLinearMap) r := by
    exact (h.hasMFDerivAt.comp r (quotient_hasMFDerivAt r)).hasFDerivAt
  exact hf.hasDerivAt

private theorem direction_factor (v : Coordinates 1) : coord v • coord.symm 1 = v := by
  exact coord.injective (by simp [smul_eq_mul])

private theorem eval_connection (s : Torus → Line) (r : ℝ)
    (hs : MDifferentiableAt (Model 1) 𝓘(ℝ, Line) s (r : Torus)) (v : Coordinates 1) :
    connection s (r : Torus) v =
      coord v • (deriv (fun z : ℝ => s (z : Torus)) r + shift • s (r : Torus)) := by
  rw [(lift_hasDerivAt hs).deriv]
  change flatDeriv s (r : Torus) v + coord v • (shift • s (r : Torus)) =
    coord v • (flatDeriv s (r : Torus) (coord.symm 1) + shift • s (r : Torus))
  rw [smul_add, ← (flatDeriv s (r : Torus)).map_smul, direction_factor]

private def pointEval : Line →L[ℝ] ℂ := (ContinuousLinearMap.proj (0 : Fin 1))

private instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := by
  constructor
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (contDiff_fst.mul contDiff_snd).contMDiff

set_option maxHeartbeats 1000000 in
private theorem hermitian : IsHermitianConnection (n := 1) (k := 1) (E := Triv) connection := by
  intro s q hs hq x v
  have hs' : ContMDiff (Model 1) 𝓘(ℝ, Line) ∞ s := smoothSection_iff.mp hs
  have hq' : ContMDiff (Model 1) 𝓘(ℝ, Line) ∞ q := smoothSection_iff.mp hq
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  change Coordinates 1 at v
  have hsd := (hs' (r : Torus)).mdifferentiableAt (by simp)
  have hqd := (hq' (r : Torus)).mdifferentiableAt (by simp)
  let A : Line →L[ℝ] Line := (Complex.I • ContinuousLinearMap.id ℂ Line).restrictScalars ℝ
  have ha : MDifferentiableAt (Model 1) 𝓘(ℝ, Line) (fun z => Complex.I • s z) (r : Torus) :=
    (A.contMDiff.contMDiffAt.comp (r : Torus) (hs' (r : Torus))).mdifferentiableAt (by simp)
  have hsl := lift_hasDerivAt hsd
  have hql := lift_hasDerivAt hqd
  constructor
  · change (connection (fun z => Complex.I • (s z : Line)) (r : Torus) v : Line) =
      Complex.I • (connection s (r : Torus) v : Line)
    let D : Line := flatDeriv s (r : Torus) (coord.symm 1)
    have hS : HasDerivAt (fun z : ℝ => s (z : Torus)) D r := hsl
    have hI : HasDerivAt (fun z : ℝ => Complex.I • (s (z : Torus) : Line))
        (Complex.I • D) r :=
      A.hasFDerivAt.comp_hasDerivAt r hS
    rw [eval_connection _ r ha, eval_connection _ r hsd, hI.deriv, hS.deriv]
    funext i
    change coord v • (Complex.I * D i + shift * (Complex.I * s (r : Torus) i)) =
      Complex.I * (coord v • (D i + shift * s (r : Torus) i))
    simp only [Complex.real_smul]
    ring
  · let J := Complex.conjCLE.toContinuousLinearEquiv.toContinuousLinearMap
    let S : Torus → ℂ := fun z => s z 0
    let Q : Torus → ℂ := fun z => q z 0
    have hEq : (fun z : Torus => inner ℂ (s z) (q z)) = fun z => J (S z) * Q z := by
      funext z
      exact line_inner (s z) (q z)
    have hInner : MDifferentiableAt (Model 1) 𝓘(ℝ, ℂ)
        (fun z => inner ℂ (s z) (q z)) (r : Torus) := by
      rw [hEq]
      have hS : ContMDiff (Model 1) 𝓘(ℝ, ℂ) ∞ S := pointEval.contMDiff.comp hs'
      have hQ : ContMDiff (Model 1) 𝓘(ℝ, ℂ) ∞ Q := pointEval.contMDiff.comp hq'
      exact (((J.contMDiff.comp hS).mul hQ) (r : Torus)).mdifferentiableAt (by simp)
    have hdS := pointEval.hasFDerivAt.comp_hasDerivAt r hsl
    have hdQ := pointEval.hasFDerivAt.comp_hasDerivAt r hql
    have hd := (J.hasFDerivAt.comp_hasDerivAt r hdS).mul hdQ
    change mvfderiv (I := Model 1) (fun z => inner ℂ (s z) (q z)) (r : Torus) v =
      inner ℂ (connection s (r : Torus) v : Line) (q (r : Torus) : Line) +
        inner ℂ (s (r : Torus) : Line) (connection q (r : Torus) v : Line)
    rw [line_inner, line_inner, eval_connection _ r hsd, eval_connection _ r hqd, hsl.deriv, hql.deriv]
    let D : Coordinates 1 →L[ℝ] ℂ := flatDeriv (fun z => inner ℂ (s z) (q z)) (r : Torus)
    change D v = _
    have hdir : D v = coord v • D (coord.symm 1) := by
      rw [← D.map_smul, direction_factor]
    have hLift : HasDerivAt (fun z : ℝ => inner ℂ (s (z : Torus)) (q (z : Torus)))
        (D (coord.symm 1)) r := lift_hasDerivAt hInner
    have hder := hd.congr_of_eventuallyEq
      (Eventually.of_forall fun z : ℝ => congrFun hEq (z : Torus))
    rw [hdir, hLift.unique hder]
    simp [pointEval, J, shift, Complex.real_smul, Complex.star_def, map_add, map_mul, Complex.conj_I]
    ring

private def lineKernel : Kernel Triv := fun t x y =>
  kernel t x y • ContinuousLinearMap.id ℂ Line


private theorem lineKernel_smooth : SmoothKernel (n := 1) (k := 1) lineKernel := by
  intro a b
  let A : ℂ →L[ℝ] (Line →L[ℂ] Line) :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight (ContinuousLinearMap.id ℂ Line)).restrictScalars ℝ
  have h := A.contMDiff.comp_contMDiffOn kernel_smooth
  dsimp only
  have hs : (Ioi (0 : ℝ) ×ˢ ((trivializationAt Line Triv a).baseSet ×ˢ
      (trivializationAt Line Triv b).baseSet)) ⊆ (Ioi 0 ×ˢ (univ : Set (Torus × Torus))) :=
    prod_mono_right (subset_univ _)
  apply (h.mono hs).congr
  intro p hp
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.continuousLinearMapAt_trivialization,
    Trivial.symmL_trivialization, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  rfl

private def scalarDerivative (f : Torus → ℂ) (x : Torus) : ℂ :=
  flatDeriv f x (coord.symm 1)

private def shiftedDerivative (f : Torus → ℂ) (x : Torus) : ℂ :=
  scalarDerivative f x + shift * f x

private theorem scalarDerivative_smooth {f : Torus → ℂ}
    (hf : ContMDiff (Model 1) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (Model 1) 𝓘(ℝ, ℂ) ∞ (scalarDerivative f) := by
  intro x
  let A : (Coordinates 1 →L[ℝ] ℂ) →L[ℝ] ℂ :=
    ContinuousLinearMap.apply ℝ ℂ (coord.symm 1)
  exact A.contMDiff.contMDiffAt.comp x (smooth_derivative (hf x))

private theorem scalarDerivative_lift {f : Torus → ℂ}
    (hf : ContMDiff (Model 1) 𝓘(ℝ, ℂ) ∞ f) (r : ℝ) :
    HasDerivAt (fun z : ℝ => f (z : Torus)) (scalarDerivative f (r : Torus)) r :=
  lift_hasDerivAt ((hf (r : Torus)).mdifferentiableAt (by simp))

private theorem shiftedDerivative_smooth {f : Torus → ℂ}
    (hf : ContMDiff (Model 1) 𝓘(ℝ, ℂ) ∞ f) :
    ContMDiff (Model 1) 𝓘(ℝ, ℂ) ∞ (shiftedDerivative f) :=
  (scalarDerivative_smooth hf).add (contMDiff_const.mul hf)

private theorem shiftedDerivative_lift {f : Torus → ℂ}
    (hf : ContMDiff (Model 1) 𝓘(ℝ, ℂ) ∞ f) (r : ℝ) :
    HasDerivAt (fun z : ℝ => f (z : Torus))
      (shiftedDerivative f (r : Torus) - shift * f (r : Torus)) r := by
  simpa only [shiftedDerivative, add_sub_cancel_right] using scalarDerivative_lift hf r

private theorem smooth_coeff_summable (f : C(Torus, ℂ))
    (hf : ContMDiff (Model 1) 𝓘(ℝ, ℂ) ∞ f) :
    Summable (fourierCoeff f) := by
  let df : C(Torus, ℂ) :=
    ⟨scalarDerivative f, (scalarDerivative_smooth hf).continuous⟩
  let ddf : C(Torus, ℂ) :=
    ⟨scalarDerivative df, (scalarDerivative_smooth (scalarDerivative_smooth hf)).continuous⟩
  exact summable_coeff (df := df) (ddf := ddf)
    (scalarDerivative_lift hf) (scalarDerivative_lift (scalarDerivative_smooth hf))

private theorem heatFlow_smooth {c : ℤ → ℂ} (hc : BoundedCoefficients c)
    {t : ℝ} (ht : 0 < t) :
    ContMDiff (Model 1) 𝓘(ℝ, ℂ) ∞ (heatFlow c t) := by
  rw [contMDiff_iff_lift]
  simp_rw [heatFlow_lift hc ht]
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (series_smoothAt hc (p := (t, x)) ht).comp x
    (contDiff_const.prodMk contDiff_id).contDiffAt

private theorem heatFlow_shiftedDerivative {c : ℤ → ℂ} (hc : BoundedCoefficients c)
    {t : ℝ} (ht : 0 < t) (x : Torus) :
    shiftedDerivative (heatFlow c t) x =
      heatFlow (fun m => c m * (spaceMultiplier m + shift)) t x := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h := (shiftedDerivative_lift (heatFlow_smooth hc ht) r).unique (heatFlow_shift hc ht r)
  exact (sub_left_inj).mp h

private theorem basis_axis : EuclideanSpace.basisFun (Fin 1) ℝ 0 = coord.symm 1 := by
  apply coord.injective
  rw [coord.apply_symm_apply, EuclideanSpace.basisFun_apply]
  change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1
  simp

private theorem connection_axis {s : Torus → Line}
    (hs : ContMDiff (Model 1) 𝓘(ℝ, Line) ∞ s) (x : Torus) :
    connection s x (coord.symm 1) 0 = shiftedDerivative (fun y => s y 0) x := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hs' := (hs (r : Torus)).mdifferentiableAt (by simp)
  have hf : ContMDiff (Model 1) 𝓘(ℝ, ℂ) ∞ (fun y => s y 0) :=
    pointEval.contMDiff.comp hs
  have hd := pointEval.hasFDerivAt.comp_hasDerivAt r (lift_hasDerivAt hs')
  have he := (scalarDerivative_lift hf r).unique hd
  rw [eval_connection s r hs', coord.apply_symm_apply, one_smul, (lift_hasDerivAt hs').deriv,
    shiftedDerivative, he]
  rfl

private theorem energyDensity_scalar {s q : Torus → Line}
    (hs : ContMDiff (Model 1) 𝓘(ℝ, Line) ∞ s)
    (hq : ContMDiff (Model 1) 𝓘(ℝ, Line) ∞ q) (x : Torus) :
    energyDensity (n := 1) (k := 1) (E := Triv) metric connection s q x =
      (star (shiftedDerivative (fun y => s y 0) x) *
        shiftedDerivative (fun y => q y 0) x).re := by
  simp only [energyDensity, metricMatrix_eq x x (mem_chart_source _ _), inv_one,
    Fin.sum_univ_one, Matrix.one_apply_eq, one_mul,
    tangent_triv_inv x x (mem_chart_source _ _), ContinuousLinearMap.id_apply, basis_axis]
  rw [line_inner]
  change (star (connection s x (coord.symm 1) 0) * connection q x (coord.symm 1) 0).re = _
  rw [connection_axis hs, connection_axis hq]

private theorem l2Sq_scalar (s : Torus → Line) :
    l2Sq (E := Triv) (volume : Measure Torus) s =
      ∫⁻ x, ‖s x 0‖ₑ ^ 2 ∂(volume : Measure Torus) := by
  simp only [l2Sq, ← ofReal_norm, line_norm]

private theorem l2Sq_finite {s : Torus → Line} (hs : Continuous s) :
    l2Sq (E := Triv) (volume : Measure Torus) s < ⊤ :=
  (l2SqBound (⟨s, hs⟩ : C(Torus, Line))).trans_lt ENNReal.ofReal_lt_top

private theorem energySq_finite {s : Torus → Line}
    (hs : ContMDiff (Model 1) 𝓘(ℝ, Line) ∞ s) :
    energySq (n := 1) (k := 1) (E := Triv) metric connection (volume : Measure Torus) s < ⊤ := by
  let f : Torus → ℂ := fun y => s y 0
  have hf : ContMDiff (Model 1) 𝓘(ℝ, ℂ) ∞ f := pointEval.contMDiff.comp hs
  let F : C(Torus, ℂ) := ⟨shiftedDerivative f, (shiftedDerivative_smooth hf).continuous⟩
  have he (x : Torus) :
      energyDensity (n := 1) (k := 1) (E := Triv) metric connection s s x = ‖F x‖ ^ 2 := by
    rw [energyDensity_scalar hs hs]
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rfl
  have hb := (l2SqBound F).trans_lt ENNReal.ofReal_lt_top
  simpa only [energySq, he, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using hb

private theorem smooth_formDomain {s : Torus → Line}
    (hs : ContMDiff (Model 1) 𝓘(ℝ, Line) ∞ s) :
    InFormDomain (n := 1) (k := 1) (E := Triv) metric connection (volume : Measure Torus) s := by
  refine ⟨l2Sq_finite hs.continuous, energySq_finite hs, fun ε hε => ?_⟩
  refine ⟨s, ⟨smoothSection_iff.mpr hs, isClosed_closure.isCompact⟩, ?_⟩
  rw [sub_self]
  have hTerm : connectionTerm (0 : Line) = 0 := by
    ext v i
    simp [connectionTerm]
  have hZero (x : Torus) : connection (0 : Torus → Line) x = 0 := by
    change flatDeriv (fun _ => (0 : Line)) x + connectionTerm 0 = 0
    rw [flatDeriv, mvfderiv_const, hTerm]
    exact zero_add (0 : Coordinates 1 →L[ℝ] Line)
  simpa [l2Sq, energySq, energyDensity, hZero] using hε

private def lineScalar : Line ≃L[ℝ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℂ

private theorem lineKernel_integrates {s : Torus → Line} (f : C(Torus, ℂ))
    (hf : ∀ x, f x = s x 0) {t : ℝ} (ht : 0 < t) (y : Torus) :
    (∫ x, lineKernel t x y (s x) ∂(volume : Measure Torus)) =
      lineScalar.symm (heatFlow (fourierCoeff f) t y) := by
  apply lineScalar.injective
  rw [lineScalar.apply_symm_apply, ← lineScalar.integral_comp_comm, volume_eq_haar]
  have h (x : Torus) : lineScalar (lineKernel t x y (s x)) = kernel t x y * f x := by
    rw [hf]
    rfl
  simp_rw [h]
  exact kernel_integrates f ht y

private theorem heatFlow_section {c : ℤ → ℂ} (hc : BoundedCoefficients c)
    {t : ℝ} (ht : 0 < t) :
    ContMDiff (Model 1) 𝓘(ℝ, Line) ∞ (fun y => lineScalar.symm (heatFlow c t y)) :=
  lineScalar.symm.toContinuousLinearMap.contMDiff.comp (heatFlow_smooth hc ht)

set_option maxHeartbeats 1400000 in
private theorem lineKernel_friedrichs :
    IsFriedrichsHeatKernel (n := 1) (k := 1) (E := Triv) metric connection
      (volume : Measure Torus) lineKernel := by
  refine ⟨lineKernel_smooth, ?_⟩
  intro s hs
  let u (r : ℝ) (y : Torus) : Line := ∫ x, lineKernel r x y (s x) ∂(volume : Measure Torus)
  have hsLine := smoothSection_iff.mp hs.1
  have hsScalar : ContMDiff (Model 1) 𝓘(ℝ, ℂ) ∞ (fun y => s y 0) :=
    pointEval.contMDiff.comp hsLine
  let f : C(Torus, ℂ) := ⟨fun y => s y 0, hsScalar.continuous⟩
  let c := fourierCoeff f
  have hc : BoundedCoefficients c := fourierCoeff_bound f
  have hu {r : ℝ} (hr : 0 < r) :
      u r = fun y => lineScalar.symm (heatFlow c r y) := by
    funext y
    exact lineKernel_integrates f (fun _ => rfl) hr y
  have hu₀ {r : ℝ} (hr : 0 < r) (y : Torus) : u r y 0 = heatFlow c r y := by
    rw [hu hr]
    rfl
  change Tendsto (fun r => l2Sq (E := Triv) (volume : Measure Torus) (u r - s))
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧ _
  constructor
  · have h := (heat_initial f (smooth_coeff_summable f hsScalar)).sub
      (tendsto_const_nhds (x := f))
    rw [sub_self] at h
    apply (l2SqTendsto h).congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [l2Sq_scalar]
    apply lintegral_congr
    intro y
    change ‖heatFlow c r y - f y‖ₑ ^ 2 = ‖u r y 0 - s y 0‖ₑ ^ 2
    rw [hu₀ hr]
    rfl
  · intro t ht
    let d : ℤ → ℂ := fun m => c m * timeMultiplier m
    let w : Torus → Line := fun y => lineScalar.symm (heatFlow d t y)
    have hw : (fun y => deriv (fun r => u r y) t) = w := by
      funext y
      let A : C(Torus, ℂ) →L[ℝ] Line :=
        lineScalar.symm.toContinuousLinearMap.comp (ContinuousMap.evalCLM ℝ y)
      have h := A.hasFDerivAt.comp_hasDerivAt t (heatFlow_hasDerivAt hc ht)
      have he : HasDerivAt (fun r => u r y) (w y) t := by
        apply h.congr_of_eventuallyEq
        filter_upwards [Ioi_mem_nhds ht] with r hr
        rw [hu hr]
        rfl
      exact he.deriv
    have huSmooth : ContMDiff (Model 1) 𝓘(ℝ, Line) ∞ (u t) := by
      rw [hu ht]
      exact heatFlow_section hc ht
    have hwSmooth : ContMDiff (Model 1) 𝓘(ℝ, Line) ∞ w :=
      heatFlow_section (bound_mul hc time_le_scale) ht
    change SmoothSection (n := 1) (k := 1) (E := Triv) (u t) ∧
      InFormDomain metric connection (volume : Measure Torus) (u t) ∧
      SmoothSection (n := 1) (k := 1) (E := Triv) (fun y => deriv (fun r => u r y) t) ∧ _
    rw [hw]
    refine ⟨smoothSection_iff.mpr huSmooth, smooth_formDomain huSmooth,
      smoothSection_iff.mpr hwSmooth, l2Sq_finite hwSmooth.continuous, ?_, ?_⟩
    · have h := l2SqTendsto (heat_differenceQuotient hc ht)
      apply h.congr'
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with r hr
      rw [l2Sq_scalar]
      apply lintegral_congr
      intro y
      change ‖(r - t)⁻¹ • (heatFlow c r y - heatFlow c t y) - heatFlow d t y‖ₑ ^ 2 =
        ‖(r - t)⁻¹ • (u r y 0 - u t y 0) - w y 0‖ₑ ^ 2
      rw [hu₀ hr, hu₀ ht]
      rfl
    · intro q hq
      have hqLine := smoothSection_iff.mp hq.1
      let Q : Torus → ℂ := fun y => q y 0
      have hQ : ContMDiff (Model 1) 𝓘(ℝ, ℂ) ∞ Q := pointEval.contMDiff.comp hqLine
      have e (y : Torus) :
          energyDensity (n := 1) (k := 1) (E := Triv) metric connection (u t) q y =
            (star (heatFlow (fun m => c m * (spaceMultiplier m + shift)) t y) *
              shiftedDerivative Q y).re := by
        rw [energyDensity_scalar huSmooth hqLine, show (fun x => u t x 0) = (heatFlow c t : Torus → ℂ)
          from funext (hu₀ ht), heatFlow_shiftedDerivative hc ht]
      change (∫ x, (inner ℂ (w x : Line) (q x : Line)).re ∂(volume : Measure Torus)) =
        -(∫ x, energyDensity (n := 1) (k := 1) (E := Triv) metric connection (u t) q x
          ∂(volume : Measure Torus))
      simp_rw [line_inner, e]
      exact heat_weak hc ht (shiftedDerivative_lift hQ) hQ.continuous
        (shiftedDerivative_smooth hQ).continuous

theorem OMA.solution : type_of% @OMA.S_mo_323723.main := by
  refine ⟨1, 1, Torus, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, metric, Triv, inferInstance, (fun _ => inferInstance),
    (fun _ => inferInstance), (fun _ => inferInstance), (fun _ => inferInstance),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    connection, connection_smooth, ?_⟩
  rw [← (BorelSpace.measurable_eq (α := Torus))]
  refine ⟨(volume : Measure Torus), lineKernel,
    1, 0, ((1 / 2 : ℝ) : Torus), ?_⟩
  have hz : lineKernel 1 0 ((1 / 2 : ℝ) : Torus) = 0 := by
    change kernel 1 0 ((1 / 2 : ℝ) : Torus) • ContinuousLinearMap.id ℂ Line = 0
    rw [kernel_antipode 1 zero_lt_one]
    exact zero_smul ℂ (ContinuousLinearMap.id ℂ Line)
  exact ⟨by decide, riemannianVolume, hermitian, lineKernel_friedrichs, zero_lt_one, hz⟩
