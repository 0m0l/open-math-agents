import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H2
-- Credit: @connoranderson

/-!
# From finite rational averages to gamma-smoothed integrability

Use the first m² coefficients on a grid of m⁶ points contracted by 1 - 1/m.
The resulting step functions converge on the open interval. Fatou and the
substitution t = exp(-x) reduce the exponential estimate to a uniform bound
on these finite averages. The final scale mixture is reproduced from R1.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R2

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- Evaluate a partial generating polynomial at the left edge of a contracted cell. -/
private lemma grid_point (a : ℕ → ℂ) (ha0 : a 0 = 0)
    (ha : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ)^3))
    (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun m : ℕ =>
      ∑ n ∈ Finset.range (m^2), a n *
        (((1 - 1/(m : ℝ)) * ((⌊t * (m^6 : ℕ)⌋₊ : ℝ) / (m^6 : ℕ)) : ℝ) : ℂ)^n)
      atTop (𝓝 (∑' n : ℕ, a n * (t : ℂ)^n)) := by
  let D (m : ℕ) : ℝ := (m^6 : ℕ)
  let u (m : ℕ) := (⌊t * D m⌋₊ : ℝ) / D m
  let v (m : ℕ) := (1 - 1/(m : ℝ)) * u m
  have ht0 := ht.1
  have hD (m : ℕ) (hm : 1 ≤ m) : 0 < D m := by unfold D; positivity
  have hu (m : ℕ) (hm : 1 ≤ m) : u m ≤ t :=
    (div_le_iff₀ (hD m hm)).mpr (Nat.floor_le (mul_nonneg ht0.le (hD m hm).le))
  have hd : Tendsto D atTop atTop := by
    exact tendsto_natCast_atTop_atTop.comp (tendsto_id.atTop_pow (n := 6) (by decide))
  have hut : Tendsto u atTop (𝓝 t) := by
    have h := (tendsto_const_nhds (x := t)).sub (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop hd)
    rw [sub_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with m hm
      unfold u
      conv_lhs => lhs; rw [← mul_div_cancel_right₀ t (hD m hm).ne']
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (t * D m)]) (hD m hm).le
    · exact (eventually_ge_atTop 1).mono hu
  have hv : Tendsto v atTop (𝓝 t) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa only [sub_zero, one_mul] using ((tendsto_const_nhds (x := (1:ℝ))).sub h).mul hut
  let w := fun n : ℕ => ‖a n‖ / (n : ℝ)^3
  let C := ∑' n, w n
  have b (n : ℕ) : ‖a n‖ ≤ C * (n : ℝ)^3 := by
    by_cases hz : n = 0
    · simp [hz, ha0]
    exact (div_le_iff₀ (by positivity : 0 < (n : ℝ)^3)).mp
      (ha.le_tsum n (fun _ _ => by positivity))
  let f (m n : ℕ) := if n < m^2 then a n * (v m : ℂ)^n else 0
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 3
    (show ‖t‖ < 1 by rw [Real.norm_of_nonneg ht0.le]; exact ht.2)).mul_left C
  have hf (n : ℕ) : Tendsto (fun m => f m n) atTop (𝓝 (a n * (t : ℂ)^n)) := by
    apply ((Complex.continuous_ofReal.continuousAt.tendsto.comp hv).pow n |>.const_mul (a n)).congr'
    filter_upwards [eventually_gt_atTop n] with m hm
    exact (if_pos (hm.trans_le (Nat.le_self_pow (by decide : 2 ≠ 0) m))).symm
  have hb : ∀ᶠ m in atTop, ∀ n, ‖f m n‖ ≤ C * ((n : ℝ)^3 * t^n) := by
    filter_upwards [eventually_ge_atTop 1] with m hm n
    have hu0 : 0 ≤ u m := by unfold u D; positivity
    have h1 : 1 ≤ (m : ℝ) := by exact_mod_cast hm
    have hv0 : 0 ≤ v m :=
      mul_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) h1 |>.trans (by norm_num))) hu0
    have hv1 : v m ≤ t :=
      (mul_le_of_le_one_left hu0 (sub_le_self _ (by positivity))).trans (hu m hm)
    rw [← mul_assoc]
    have h := mul_le_mul (b n) (pow_le_pow_left₀ hv0 hv1 n) (by positivity) ((norm_nonneg _).trans (b n))
    unfold f
    split
    · rwa [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hv0]
    · rw [norm_zero]; exact le_trans (by positivity) h
  have H := tendsto_tsum_of_dominated_convergence hs hf hb
  refine H.congr' (Eventually.of_forall fun m => ?_)
  exact tsum_eq_sum (s := Finset.range (m^2))
    (fun n hn => by simp [f, Finset.mem_range.mpr.mt hn]) |>.trans
      (Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_range.mp hn))

/-- Fatou on equal cells. The table entries need only converge at the cells
containing each interior point. No endpoint convergence is required. -/
private lemma grid_fatou (F : ℝ → ℂ) (hF : Measurable F) (T : ℕ → ℕ → ℂ)
    (ht : ∀ t ∈ Ioo (0:ℝ) 1,
      Tendsto (fun m : ℕ => T m ⌊t * (m^6 : ℕ)⌋₊) atTop (𝓝 (F t)))
    (C : ℝ) (hc : ∀ m : ℕ, 2 ≤ m →
      (∑ j ∈ Finset.range (m^6), ‖T m j‖) ≤ C * (m^6 : ℕ)) :
    IntegrableOn F (Ioc (0:ℝ) 1) := by
  let D (m : ℕ) : ℝ := (m^6 : ℕ)
  let s (m j : ℕ) := Ico ((j : ℝ) / D m) (((j : ℝ) + 1) / D m)
  let g (m j : ℕ) := (s m j).indicator (fun _ => ENNReal.ofReal ‖T m j‖)
  let G (m : ℕ) (t : ℝ) := ∑ j ∈ Finset.range (m^6), g m j t
  have hg (m j : ℕ) : Measurable (g m j) :=
    measurable_const.indicator measurableSet_Ico
  have hG (m : ℕ) : Measurable (G m) := Finset.measurable_fun_sum _ (fun j _ => hg m j)
  have hD (m : ℕ) (hm : 2 ≤ m) : 0 < D m := by unfold D; positivity
  have cap : ∀ᶠ m in atTop, (∫⁻ t, G m t) ≤ ENNReal.ofReal C := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hdm := hD m hm
    unfold G
    rw [lintegral_finsetSum _ (fun j _ => hg m j)]
    have mass (j : ℕ) : (∫⁻ t, g m j t) =
        ENNReal.ofReal ‖T m j‖ * ENNReal.ofReal (1 / D m) := by
      unfold g s
      rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico,
        ← sub_div, add_sub_cancel_left]
    simp_rw [mass]
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => norm_nonneg (T m j)),
      ← ENNReal.ofReal_mul (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
    apply ENNReal.ofReal_le_ofReal
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hdm]
    exact hc m hm
  have pt (t : ℝ) (ht' : t ∈ Ioo (0:ℝ) 1) :
      Tendsto (fun m => G m t) atTop (𝓝 (ENNReal.ofReal ‖F t‖)) := by
    apply (ENNReal.tendsto_ofReal (ht t ht').norm).congr'
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hdm := hD m hm
    have hnon := mul_nonneg ht'.1.le hdm.le
    have key (j : ℕ) : t ∈ s m j ↔ ⌊t * D m⌋₊ = j := by
      rw [Nat.floor_eq_iff hnon]
      exact and_congr (div_le_iff₀ hdm) (lt_div_iff₀ hdm)
    have hj : ⌊t * D m⌋₊ ∈ Finset.range (m^6) :=
      Finset.mem_range.mpr ((Nat.floor_lt hnon).mpr (mul_lt_of_lt_one_left hdm ht'.2))
    unfold G
    rw [Finset.sum_eq_single_of_mem _ hj (fun j _ hne =>
      indicator_of_notMem (mt (key j).mp (Ne.symm hne)) _)]
    symm
    exact indicator_of_mem ((key _).mpr rfl) _
  apply (integrableOn_Ioc_iff_integrableOn_Ioo).mpr
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  change (∫⁻ t in Ioo (0:ℝ) 1, ‖F t‖ₑ) < ∞
  calc
    _ ≤ ∫⁻ t in Ioo (0:ℝ) 1, liminf (fun m => G m t) atTop := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t h
      rw [(pt t h).liminf_eq, ofReal_norm]
    _ ≤ ∫⁻ t, liminf (fun m => G m t) atTop := setLIntegral_le_lintegral _ _
    _ ≤ liminf (fun m => ∫⁻ t, G m t) atTop := lintegral_liminf_le hG
    _ ≤ ENNReal.ofReal C := by simpa using liminf_le_liminf cap
    _ < ∞ := ENNReal.ofReal_lt_top

/-- Transfer the rational polynomial criterion to the exponential series
by the substitution t = exp(-x). Its Jacobian stays away from zero on (0,1]. -/
private lemma grid_exp (a : ℕ → ℂ) (ha0 : a 0 = 0)
    (ha : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ)^3))
    (hc : ∃ C : ℝ, ∀ m : ℕ, 2 ≤ m →
      (∑ j ∈ Finset.range (m^6), ‖∑ n ∈ Finset.range (m^2), a n *
        (((1 - 1/(m : ℝ)) * ((j : ℝ) / (m^6 : ℕ)) : ℝ) : ℂ)^n‖) ≤ C * (m^6 : ℕ)) :
    IntegrableOn (fun x : ℝ => ∑' n : ℕ, a n * (Real.exp (-(n*x)) : ℂ)) (Ioc 0 1) := by
  let F := fun t : ℝ => ∑' n : ℕ, a n * (t : ℂ)^n
  have hF : Measurable F :=
    Measurable.tsum (fun n => (show Continuous (fun t : ℝ => a n * (t : ℂ)^n) by fun_prop).measurable)
  obtain ⟨C, hc⟩ := hc
  have h := grid_fatou F hF (fun m j =>
    ∑ n ∈ Finset.range (m^2), a n *
      (((1 - 1/(m : ℝ)) * ((j : ℝ) / (m^6 : ℕ)) : ℝ) : ℂ)^n)
    (grid_point a ha0 ha) C hc
  let g := fun x : ℝ => Real.exp (-x)
  have der (x : ℝ) : HasDerivAt g (-g x) x := by
    simpa [g] using (hasDerivAt_id' x).neg.exp
  have inj : InjOn g (Ioc (0:ℝ) 1) :=
    fun _ _ _ _ he => neg_injective (Real.exp_injective he)
  have sub : g '' Ioc (0:ℝ) 1 ⊆ Ioc (0:ℝ) 1 := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx.1.le)⟩
  have hi := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioc (fun x _ => (der x).hasDerivWithinAt) inj F).mp (h.mono_set sub)
  have hfg : IntegrableOn (fun x => F (g x)) (Ioc (0:ℝ) 1) := by
    apply (hi.norm.const_mul (Real.exp 1)).mono'
      ((hF.comp (show Measurable g by unfold g; fun_prop)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_smul, Real.norm_eq_abs, abs_abs, abs_neg, abs_of_pos (show 0 < g x from Real.exp_pos _),
      ← mul_assoc]
    apply le_mul_of_one_le_left (norm_nonneg _)
    unfold g
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith [hx.2]
  apply hfg.congr (ae_of_all _ fun x => ?_)
  unfold F g
  apply tsum_congr
  intro n
  rw [← Complex.ofReal_pow, ← Real.exp_nat_mul, mul_neg]

/-- Move finite arithmetic tests into the normed spaces used for integration. -/
private lemma grid_cast (a : ℕ → ℤ) (m : ℕ) :
    (∑ j ∈ Finset.range (m^6), ‖∑ n ∈ Finset.range (m^2), (a n : ℂ) *
        (((1 - 1/(m : ℝ)) * ((j : ℝ) / (m^6 : ℕ)) : ℝ) : ℂ)^n‖) =
      ((∑ j ∈ Finset.range (m^6), |∑ n ∈ Finset.range (m^2), (a n : ℚ) *
        ((1 - 1/(m : ℚ)) * ((j : ℚ) / (m^6 : ℕ)))^n| : ℚ) : ℝ) := by
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  rfl

private lemma coeff_cast (a : ℕ → ℤ) (N : ℕ) :
    (∑ n ∈ Finset.range N, ‖(a n : ℂ)‖ / (n : ℝ)^3) =
      ((∑ n ∈ Finset.range N, |(a n : ℚ)| / (n : ℚ)^3 : ℚ) : ℝ) := by
  simp only [Complex.norm_intCast]
  push_cast
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/34f0e2e7b59b229fd638990bac65996635924487/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H1.R1.H2.R1.lean (via LTS Wiki)
-- The next three lemmas are the exponential-to-gamma transfer by @theopavlove,
-- with two redundant ring tactics removed.
private lemma exp_neg_le_inv_cube {y : ℝ} (hy : 0 < y) : Real.exp (-y) ≤ 6 / y^3 := by
  apply (le_div_iff₀ (pow_pos hy 3)).2
  rw [Real.exp_neg, inv_mul_eq_div]
  apply (div_le_iff₀ (Real.exp_pos y)).2
  have h := Real.pow_div_factorial_le_exp y hy.le 3
  norm_num [Nat.factorial] at h
  linarith only [h]

private lemma log_gamma_env (m : ℕ) (s : ℝ) (hs : 0 < s) :
    Integrable (fun u : Fin m → ℝ ↦ Real.exp (s * (∑ i, u i) - ∑ i, Real.exp (u i))) := by
  have hf : Integrable (fun t : ℝ ↦ Real.exp (s*t - Real.exp t)) := by
    let f : ℝ → ℝ := fun x ↦ Real.exp (-x) * x^(s-1)
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (f := Real.exp)
      (f' := Real.exp) MeasurableSet.univ (fun t _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt)
      Real.exp_injective.injOn f
    rw [image_univ, Real.range_exp, integrableOn_univ] at h
    refine (h.mp (Real.GammaIntegral_convergent hs)).congr (ae_of_all _ fun t ↦ ?_)
    simp only [f, abs_of_pos (Real.exp_pos _), smul_eq_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 1
    ring
  have he : (fun u : Fin m → ℝ ↦ ∏ i, Real.exp (s*u i - Real.exp (u i))) =
      (fun u : Fin m → ℝ ↦ Real.exp (s * (∑ i, u i) - ∑ i, Real.exp (u i))) := by
    funext u
    rw [← Real.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← he, volume_pi]
  exact Integrable.fintype_prod (fun _ : Fin m ↦ hf)

set_option maxHeartbeats 750000 in
/-- The log-gamma profile is a positive scale mixture of the exponential profile.
The inverse scale in the L¹ bound is integrable against the mixing weight. -/
private lemma exp_integrable_implies_gamma_integrable (m : ℕ) {a : ℕ → ℂ} (ha : a 0 = 0)
    (hs : Summable (fun n : ℕ ↦ ‖a n‖ / (n : ℝ)^3))
    (hsmall : IntegrableOn (fun x : ℝ ↦ ∑' n : ℕ, a n * (Real.exp (-(n*x)) : ℂ)) (Ioc 0 1)) :
    IntegrableOn (fun x : ℝ ↦ ∑' n : ℕ, a n * Complex.ofReal (∫ u : Fin m → ℝ,
      Real.exp (-((n*x) * Real.exp (-(∑ i, u i)) + ∑ i, Real.exp (u i))))) (Ioc 0 1) := by
  let w (n : ℕ) : ℝ := ‖a n‖ / (n : ℝ)^3
  let f (n : ℕ) (x : ℝ) : ℂ := a n * (Real.exp (-(n*x)) : ℂ)
  let F (x : ℝ) : ℂ := ∑' n, f n x
  have fcont (n : ℕ) : Continuous (f n) := by dsimp [f]; fun_prop
  have Fmeas : Measurable F := Measurable.tsum fun n ↦ (fcont n).measurable
  have fbound {x : ℝ} (hx : 0 < x) (n : ℕ) : ‖f n x‖ ≤ (6 / x^3) * w n := by
    by_cases hn : n = 0
    · simp [hn, f, w, ha]
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    rw [show ‖f n x‖ = ‖a n‖ * Real.exp (-(n*x)) by
      dsimp only [f]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]]
    calc
      _ ≤ ‖a n‖ * (6 / (n*x)^3) := mul_le_mul_of_nonneg_left
        (exp_neg_le_inv_cube (mul_pos hn' hx)) (norm_nonneg _)
      _ = _ := by dsimp [w]; field_simp [hx.ne', hn'.ne']
  have htail : IntegrableOn F (Ioi 1) := by
    let C := 6 * ∑' n, w n
    have hi : IntegrableOn (fun x : ℝ ↦ C * x^(-3 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) zero_lt_one).const_mul C
    refine hi.mono' Fmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ)))] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    have hd : Summable (fun n ↦ (6 / x^3) * w n) := hs.mul_left _
    have hnorm : Summable (fun n ↦ ‖f n x‖) :=
      hd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fbound hx0)
    calc
      ‖F x‖ ≤ ∑' n, ‖f n x‖ := norm_tsum_le_tsum_norm hnorm
      _ ≤ ∑' n, (6/x^3) * w n := hnorm.tsum_le_tsum (fbound hx0) hd
      _ = _ := by rw [tsum_mul_left, Real.rpow_neg hx0.le, Real.rpow_ofNat]; dsimp [C]; ring
  have hFin : IntegrableOn F (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 1 by norm_num), integrableOn_union]
    exact ⟨hsmall, htail⟩
  let A (u : Fin m → ℝ) := Real.exp (-(∑ i, u i))
  let B (u : Fin m → ℝ) := Real.exp (-(∑ i, Real.exp (u i)))
  have hAc : Continuous A := by dsimp [A]; fun_prop
  have hBc : Continuous B := by dsimp [B]; fun_prop
  have hApos (u : Fin m → ℝ) : 0 < A u := Real.exp_pos _
  have hBpos (u : Fin m → ℝ) : 0 < B u := Real.exp_pos _
  let G (x : ℝ) (u : Fin m → ℝ) : ℂ := (B u : ℂ) * F (A u * x)
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hGmeas : Measurable (Function.uncurry G) := by
    change Measurable (fun z : ℝ × (Fin m → ℝ) ↦ (B z.2 : ℂ) * F (A z.2 * z.1))
    exact ((Complex.continuous_ofReal.comp (hBc.comp continuous_snd)).measurable).mul
      (Fmeas.comp (((hAc.comp continuous_snd).mul continuous_fst).measurable))
  have hGint : Integrable (Function.uncurry G) (μ.prod volume) := by
    apply (integrable_prod_iff' hGmeas.aestronglyMeasurable).mpr
    refine ⟨ae_of_all _ (fun u ↦ ?_), ?_⟩
    · have hscale : IntegrableOn (fun x ↦ F (A u*x)) (Ioi 0) :=
        (integrableOn_Ioi_comp_mul_left_iff F 0 (hApos u)).mpr (by simpa only [mul_zero] using hFin)
      exact hscale.const_mul (B u : ℂ)
    · refine ((log_gamma_env m 1 zero_lt_one).mul_const (∫ x, ‖F x‖ ∂μ)).congr
        (ae_of_all _ fun u ↦ ?_)
      have he (x : ℝ) : ‖G x u‖ = B u * ‖F (A u * x)‖ := by
        dsimp only [G]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hBpos u).le]
      change _ = ∫ x, ‖G x u‖ ∂μ
      simp_rw [he]
      rw [integral_const_mul]
      change _ = B u * (∫ x in Ioi (0:ℝ), ‖F (A u * x)‖)
      rw [integral_comp_mul_left_Ioi (fun x ↦ ‖F x‖) 0 (hApos u)]
      simp only [mul_zero, smul_eq_mul, one_mul, A, B, Real.exp_neg, inv_inv, sub_eq_add_neg, Real.exp_add]
      ring
  have hmix : IntegrableOn (fun x : ℝ ↦ ∫ u, G x u) (Ioi 0) := hGint.integral_prod_left
  refine (hmix.mono_set Ioc_subset_Ioi_self).congr ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))] with x hx
  have hx0 : 0 < x := hx.1
  let g (n : ℕ) (u : Fin m → ℝ) : ℂ := (B u : ℂ) * f n (A u * x)
  let v (u : Fin m → ℝ) : ℝ := Real.exp (3 * (∑ i, u i) - ∑ i, Real.exp (u i))
  have hv : Integrable v := log_gamma_env m 3 (by norm_num)
  have gb (n : ℕ) (u : Fin m → ℝ) : ‖g n u‖ ≤ ((6/x^3) * w n) * v u := by
    rw [show ‖g n u‖ = B u * ‖f n (A u * x)‖ by
      dsimp only [g]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hBpos u).le]]
    calc
      _ ≤ B u * ((6 / (A u*x)^3) * w n) :=
        mul_le_mul_of_nonneg_left (fbound (mul_pos (hApos u) hx0) n) (hBpos u).le
      _ = _ := by
        let U : ℝ := ∑ i, u i
        let V : ℝ := ∑ i, Real.exp (u i)
        change Real.exp (-V) * ((6 / (Real.exp (-U)*x)^3) * w n) =
          ((6/x^3) * w n) * Real.exp (3*U - V)
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg U,
          show Real.exp (3*U) = Real.exp U ^ 3 from Real.exp_nat_mul U 3]
        field_simp [hx0.ne', (Real.exp_pos U).ne']
  have gi (n : ℕ) : Integrable (g n) := by
    refine (hv.const_mul _).mono' (show Continuous (g n) from
      (Complex.continuous_ofReal.comp hBc).mul ((fcont n).comp (hAc.mul continuous_const))).aestronglyMeasurable
      (ae_of_all _ (gb n))
  have gsum : Summable (fun n ↦ ∫ u, ‖g n u‖) := by
    apply ((hs.mul_left (6/x^3)).mul_right (∫ u, v u)).of_nonneg_of_le
      (fun n ↦ integral_nonneg fun u ↦ norm_nonneg _) (fun n ↦ ?_)
    rw [← integral_const_mul]
    exact integral_mono (gi n).norm (hv.const_mul _) (gb n)
  have hgts (u : Fin m → ℝ) : (∑' n, g n u) = G x u := by simp only [G, F, g, tsum_mul_left]
  have hint := integral_tsum_of_summable_integral_norm gi gsum
  simp_rw [hgts] at hint
  refine hint.symm.trans (tsum_congr fun n ↦ ?_)
  rw [← integral_complex_ofReal, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun u ↦ ?_
  have harg : (n : ℝ) * (A u*x) = ((n : ℝ)*x) * A u := by ring
  change (B u : ℂ) * (a n * (Real.exp (-((n : ℝ) * (A u*x))) : ℂ)) =
    a n * (Real.exp (-((n*x) * A u + ∑ i, Real.exp (u i))) : ℂ)
  rw [harg, neg_add, Real.exp_add, Complex.ofReal_mul,
    ← show B u = Real.exp (-(∑ i, Real.exp (u i))) from rfl]
  ring

/-- Finite absolute coefficient sums. A consequence of absolute L-series
convergence, already established for this family at real part two. -/
def H1 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ B : ℕ, ∀ N : ℕ,
      (∑ n ∈ Finset.range N, |(E.LFunction n : ℚ)| / (n : ℚ)^3) ≤ B

/-- Uniform bound for the rational grid averages of the signed polynomials. -/
def H2 : Prop := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ C : ℕ, ∀ m : ℕ, 2 ≤ m →
      (∑ j ∈ Finset.range (m^6), |∑ n ∈ Finset.range (m^2), (E.LFunction n : ℚ) *
        ((1 - 1/(m : ℚ)) * ((j : ℚ) / (m^6 : ℕ)))^n|) ≤ (C : ℚ) * (m^6 : ℕ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro h₁ h₂ K _ _ _ E _
  obtain ⟨B, hb⟩ := h₁ K E
  obtain ⟨C, hc⟩ := h₂ K E
  let a := fun n => (E.LFunction n : ℂ)
  have h0 : a 0 = 0 := by simp [a]
  have ha : Summable (fun n : ℕ => ‖a n‖ / (n : ℝ)^3) := by
    refine summable_of_sum_range_le (c := (B : ℝ)) (fun _ => by positivity) fun N => ?_
    unfold a
    rw [coeff_cast]
    exact_mod_cast hb N
  apply exp_integrable_implies_gamma_integrable _ h0 ha
  refine grid_exp a h0 ha ⟨C, fun m hm => ?_⟩
  unfold a
  rw [grid_cast]
  exact_mod_cast hc m hm

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H1_R1_H2_R2
