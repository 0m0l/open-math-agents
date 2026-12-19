import OMAStatements.S_mo_78093

/- Crux:
There exists u : ℝ → ℝ with u 0 = 1 such that for every s : ℝ with |s| < 1,
u is smooth at s and s * (1 - s) * deriv (deriv u) s + (1 - 2 * s) * deriv u s = u s / 4.
The power series coefficients start at 1 and obey
(n + 1)^2 * a (n + 1) = (n * (n + 1) + 1/4) * a n for every n : ℕ. -/

open OMA.S_mo_78093 InnerProductSpace Laplacian

open Set Metric Filter
open scoped NNReal ENNReal Topology

private noncomputable def coeff : ℕ → ℝ
  | 0 => 1
  | n + 1 => (((n : ℝ) + 1 / 2) / ((n : ℝ) + 1)) ^ 2 * coeff n

private theorem coeff_bound (n : ℕ) : 0 ≤ coeff n ∧ coeff n ≤ 1 := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    rw [coeff]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    have hd : 0 < (n : ℝ) + 1 := by positivity
    have hratio : 0 ≤ ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1) := by positivity
    have hratio' : ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ hd).2
      linarith
    exact ⟨mul_nonneg (sq_nonneg _) ih.1, mul_le_one₀ (pow_le_one₀ hratio hratio') ih.1 ih.2⟩

private theorem coeff_rec (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 * coeff (n + 1) =
      ((n : ℝ) * ((n : ℝ) + 1) + 1 / 4) * coeff n := by
  rw [coeff]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  <;> ring

private noncomputable def powerSum (c : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, c n * x ^ n

private def shiftDeriv (c : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * c (n + 1)

private theorem summable_power_bound {c : ℕ → ℝ} {k : ℕ}
    (hc : ∀ n : ℕ, ‖c n‖ ≤ ((n : ℝ) + 2) ^ k) {r : ℝ}
    (hr : 0 < r) (hr' : r < 1) :
    Summable (fun n : ℕ ↦ ‖c n‖ * r ^ n) := by
  have hs := (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) k
    (show ‖r‖ < 1 by simpa [Real.norm_of_nonneg hr.le] using hr'))
  have ht := ((summable_nat_add_iff 2).2 hs).mul_left (r^2)⁻¹
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) ht
  calc
    ‖c n‖ * r ^ n ≤ ((n : ℝ) + 2) ^ k * r ^ n := by gcongr; exact hc n
    _ = (r^2)⁻¹ * (((n + 2 : ℕ) : ℝ) ^ k * r ^ (n + 2)) := by
      push_cast
      rw [pow_add]
      field_simp

private theorem summable_power {c : ℕ → ℝ} {k : ℕ}
    (hc : ∀ n : ℕ, ‖c n‖ ≤ ((n : ℝ) + 2) ^ k) {x : ℝ} (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ ↦ c n * x ^ n) := by
  let r := (‖x‖ + 1) / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hxr : ‖x‖ ≤ r := by dsimp [r]; linarith [show |x| < 1 from hx]
  have hr' : r < 1 := by dsimp [r]; linarith [show |x| < 1 from hx]
  refine Summable.of_norm_bounded (summable_power_bound hc hr hr') (fun n ↦ ?_)
  rw [norm_mul, norm_pow]
  gcongr

set_option maxHeartbeats 800000 in
private theorem hasDerivAt_powerSum {c : ℕ → ℝ} {k l : ℕ}
    (hc : ∀ n : ℕ, ‖c n‖ ≤ ((n : ℝ) + 2) ^ k)
    (hd : ∀ n : ℕ, ‖shiftDeriv c n‖ ≤ ((n : ℝ) + 2) ^ l)
    {x : ℝ} (hx : ‖x‖ < 1) :
    HasDerivAt (powerSum c) (powerSum (shiftDeriv c) x) x := by
  let r := (‖x‖ + 1) / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hxr : ‖x‖ < r := by dsimp [r]; linarith [show |x| < 1 from hx]
  have hr' : r < 1 := by dsimp [r]; linarith [show |x| < 1 from hx]
  let d (n : ℕ) (y : ℝ) : ℝ :=
    match n with
    | 0 => 0
    | m + 1 => shiftDeriv c m * y ^ m
  let b (n : ℕ) : ℝ :=
    match n with
    | 0 => 0
    | m + 1 => ‖shiftDeriv c m‖ * r ^ m
  have hb : Summable b := (summable_nat_add_iff 1).1 (summable_power_bound hd hr hr')
  have hball : x ∈ ball (0 : ℝ) r := by simpa [mem_ball, dist_zero_right] using hxr
  have heq : (∑' n, d n x) = powerSum (shiftDeriv c) x := by
    have hs : Summable (fun n : ℕ ↦ d (n + 1) x) := by
      change Summable (fun n : ℕ ↦ shiftDeriv c n * x ^ n)
      exact summable_power hd hx
    rw [tsum_eq_zero_add' hs]
    simp [d, powerSum]
  rw [← heq]
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n y ↦ c n * y ^ n)
    (g' := d) hb isOpen_ball (convex_ball _ _).isPreconnected ?_ ?_ hball
    (summable_power hc hx) hball
  · intro n y _
    cases n with
    | zero => simpa [d] using (hasDerivAt_const y (c 0))
    | succ n =>
      simpa [d, shiftDeriv, Nat.cast_succ, mul_assoc, mul_comm, mul_left_comm] using
        (hasDerivAt_pow (n + 1) y).const_mul (c (n + 1))
  · intro n y hy
    cases n with
    | zero => simp [d, b]
    | succ n =>
      have hy' : ‖y‖ ≤ r := le_of_lt (by simpa [mem_ball, dist_zero_right] using hy)
      simp only [d, b, norm_mul, norm_pow]
      gcongr

private theorem powerSmooth {x : ℝ} (hx : ‖x‖ < 1) :
    ContDiffAt ℝ ⊤ (powerSum coeff) x := by
  let p := FormalMultilinearSeries.ofScalars ℝ coeff
  have hp : (1 : ℝ≥0∞) ≤ p.radius := by
    apply p.le_radius_of_bound (r := 1) 1
    intro n
    simpa [p, FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg (coeff_bound n).1]
      using (coeff_bound n).2
  have hmem : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact ENNReal.ofReal_lt_one.2 hx
  have hs := (p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hp)).mono zero_lt_one hp
  have he : p.sum = powerSum coeff := by
    unfold powerSum
    simpa [p, FormalMultilinearSeries.ofScalarsSum, smul_eq_mul]
      using (FormalMultilinearSeries.ofScalarsSum_eq_tsum (E := ℝ) coeff)
  rw [← he]
  exact (hs.analyticAt_of_mem hmem).contDiffAt

private theorem norm_coeff_le (n : ℕ) : ‖coeff n‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (coeff_bound n).1]
  exact (coeff_bound n).2

private theorem shift_powerSum {b c : ℕ → ℝ} {x : ℝ}
    (hs : Summable (fun n ↦ b n * x ^ n)) (hz : b 0 = 0)
    (h : ∀ n : ℕ, b (n + 1) = c n) :
    x * powerSum c x = powerSum b x := by
  unfold powerSum
  rw [tsum_eq_zero_add' ((summable_nat_add_iff 1).2 hs), hz, zero_mul, zero_add,
    ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [h, pow_succ]
  ring

set_option maxHeartbeats 800000 in
private theorem radial_ode :
    ∃ u : ℝ → ℝ, u 0 = 1 ∧ ∀ s : ℝ, ‖s‖ < 1 →
      ContDiffAt ℝ ⊤ u s ∧
        s * (1 - s) * deriv (deriv u) s + (1 - 2 * s) * deriv u s = u s / 4 := by
  let a₁ := shiftDeriv coeff
  let a₂ := shiftDeriv a₁
  have h₀ (n : ℕ) : ‖coeff n‖ ≤ ((n : ℝ) + 2) ^ (0 : ℕ) := by
    simpa using norm_coeff_le n
  have h₁ (n : ℕ) : ‖a₁ n‖ ≤ ((n : ℝ) + 2) ^ (1 : ℕ) := by
    simp only [a₁, shiftDeriv, norm_mul, pow_one, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
    exact (mul_le_of_le_one_right (by positivity) (norm_coeff_le _)).trans (by linarith)
  have h₂ (n : ℕ) : ‖a₂ n‖ ≤ ((n : ℝ) + 2) ^ (2 : ℕ) := by
    simp only [a₂, shiftDeriv, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
    refine (mul_le_mul_of_nonneg_left (h₁ (n + 1)) (by positivity)).trans ?_
    push_cast
    simp only [pow_one]
    nlinarith
  have hderiv (x : ℝ) (hx : ‖x‖ < 1) :
      deriv (powerSum coeff) x = powerSum a₁ x :=
    (hasDerivAt_powerSum h₀ h₁ hx).deriv
  refine ⟨powerSum coeff, ?_, fun x hx ↦ ⟨powerSmooth hx, ?_⟩⟩
  · have hs : Summable (fun n : ℕ ↦ coeff (n + 1) * (0 : ℝ) ^ (n + 1)) := by simp
    unfold powerSum
    rw [tsum_eq_zero_add' hs]
    simp [coeff]
  have ha : deriv (deriv (powerSum coeff)) x = powerSum a₂ x := by
    have he : deriv (powerSum coeff) =ᶠ[𝓝 x] powerSum a₁ :=
      by
        have hs : {y : ℝ | ‖y‖ < 1} ∈ 𝓝 x :=
          (isOpen_lt continuous_norm continuous_const).mem_nhds hx
        filter_upwards [hs] with y hy
        exact hderiv y hy
    rw [he.deriv_eq]
    exact (hasDerivAt_powerSum h₁ h₂ hx).deriv
  rw [ha, hderiv x hx]
  let b (n : ℕ) := (n : ℝ) * a₁ n
  let c (n : ℕ) := (n : ℝ) * coeff n
  let d (n : ℕ) := (n : ℝ) ^ 2 * coeff n
  let e (n : ℕ) := ((n : ℝ) + 1) * a₁ n
  have hb (n : ℕ) : ‖b n‖ ≤ ((n : ℝ) + 2) ^ (2 : ℕ) := by
    rw [show b n = (n : ℝ) * a₁ n by rfl, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg n), sq]
    gcongr
    · linarith
    · simpa using h₁ n
  have hc (n : ℕ) : ‖c n‖ ≤ ((n : ℝ) + 2) ^ (1 : ℕ) := by
    rw [show c n = (n : ℝ) * coeff n by rfl, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg n), pow_one]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg n) (norm_coeff_le n)).trans (by linarith)
  have hd (n : ℕ) : ‖d n‖ ≤ ((n : ℝ) + 2) ^ (2 : ℕ) := by
    rw [show d n = (n : ℝ) ^ 2 * coeff n by rfl, norm_mul,
      Real.norm_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_right (sq_nonneg _) (norm_coeff_le n)).trans (by gcongr; linarith)
  have hx₂ : x * powerSum a₂ x = powerSum b x :=
    shift_powerSum (summable_power hb hx) (by simp [b]) (fun n ↦ by
      simp [b, a₂, shiftDeriv, Nat.cast_succ])
  have hx₁ : x * powerSum a₁ x = powerSum c x :=
    shift_powerSum (summable_power hc hx) (by simp [c]) (fun n ↦ by
      simp [c, a₁, shiftDeriv, Nat.cast_succ])
  have he : powerSum a₁ x + x * powerSum a₂ x = powerSum e x := by
    rw [hx₂]
    unfold powerSum
    rw [← (summable_power h₁ hx).tsum_add (summable_power hb hx)]
    apply tsum_congr
    intro n
    dsimp [e, b]
    ring
  have hxe : x * powerSum e x = powerSum d x :=
    shift_powerSum (summable_power hd hx) (by simp [d]) (fun n ↦ by
      simp [d, e, a₁, shiftDeriv, Nat.cast_succ, pow_two, mul_assoc])
  have hrec : powerSum e x = powerSum d x + powerSum c x + powerSum coeff x / 4 := by
    unfold powerSum
    rw [div_eq_inv_mul, ← tsum_mul_left, ← (summable_power hd hx).tsum_add (summable_power hc hx),
      ← ((summable_power hd hx).add (summable_power hc hx)).tsum_add
        ((summable_power h₀ hx).mul_left (4 : ℝ)⁻¹)]
    apply tsum_congr
    intro n
    have hen : e n = ((n : ℝ) + 1) ^ 2 * coeff (n + 1) := by
      simp [e, a₁, shiftDeriv, pow_two, mul_assoc]
    rw [hen, coeff_rec]
    dsimp [c, d]
    ring
  rw [← hx₁, ← hxe, ← he] at hrec
  linear_combination hrec

private theorem iteratedDeriv_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℂ → F} (hf : ContDiff ℝ 2 f) (z v : ℂ) :
    iteratedDeriv 2 (fun t : ℝ ↦ f (z + t • v)) 0 =
      iteratedFDeriv ℝ 2 f z ![v, v] := by
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have htranslate : ContDiff ℝ 2 (fun a : ℂ ↦ f (z + a)) :=
    hf.comp (contDiff_const.add contDiff_id)
  have hcomp := L.iteratedFDeriv_comp_right htranslate (0 : ℝ)
    (i := 2) (by norm_num)
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ 2 ((fun a : ℂ ↦ f (z + a)) ∘ L) 0 _ = _
  rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_left, map_zero, add_zero]
  congr 1
  funext i
  fin_cases i <;> simp [L]

private noncomputable def radialParam (z : ℂ) : ℝ :=
  1 - (1 + Complex.normSq z)⁻¹

private theorem radialParam_data (z : ℂ) : 0 ≤ radialParam z ∧ radialParam z < 1 := by
  have hp : 0 < 1 + Complex.normSq z := add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg z)
  have hi : 0 < (1 + Complex.normSq z)⁻¹ := inv_pos.mpr hp
  have hj : (1 + Complex.normSq z)⁻¹ ≤ 1 := by
    rw [inv_eq_one_div]
    exact (div_le_iff₀ hp).2 (by linarith [Complex.normSq_nonneg z])
  unfold radialParam
  constructor <;> linarith

private theorem norm_radialParam (z : ℂ) : ‖radialParam z‖ < 1 := by
  simpa only [Real.norm_of_nonneg (radialParam_data z).1] using (radialParam_data z).2

private theorem smooth_radialParam : ContDiff ℝ ⊤ radialParam := by
  have hre : ContDiff ℝ ⊤ (Complex.re : ℂ → ℝ) := Complex.reCLM.contDiff
  have him : ContDiff ℝ ⊤ (Complex.im : ℂ → ℝ) := Complex.imCLM.contDiff
  have hnorm : ContDiff ℝ ⊤ (Complex.normSq : ℂ → ℝ) := by
    change ContDiff ℝ ⊤ (fun z : ℂ ↦ z.re * z.re + z.im * z.im)
    exact (hre.mul hre).add (him.mul him)
  exact contDiff_const.sub ((contDiff_const.add hnorm).inv fun z ↦ by
    have := Complex.normSq_nonneg z
    positivity)

private def radialSlope (z v : ℂ) : ℝ :=
  2 * (z.re * v.re + z.im * v.im)

private theorem radial_line_second {u : ℝ → ℝ}
    (hu : ∀ s : ℝ, ‖s‖ < 1 → ContDiffAt ℝ ⊤ u s) (z v : ℂ) :
    iteratedDeriv 2 (fun t : ℝ ↦ u (radialParam (z + t • v))) 0 =
      deriv (deriv u) (radialParam z) *
        (radialSlope z v / (1 + Complex.normSq z)^2)^2 +
      deriv u (radialParam z) *
        (2 * Complex.normSq v / (1 + Complex.normSq z)^2 -
          2 * radialSlope z v ^ 2 / (1 + Complex.normSq z)^3) := by
  let q (t : ℝ) := 1 + Complex.normSq (z + t • v)
  let m (t : ℝ) := radialSlope z v + 2 * Complex.normSq v * t
  let p (t : ℝ) := radialParam (z + t • v)
  let w (t : ℝ) := m t / q t ^ 2
  have hqpos (t : ℝ) : 0 < q t := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg _)
  have hq (t : ℝ) : HasDerivAt q (m t) t := by
    have hf : q = fun t : ℝ ↦
        (1 + Complex.normSq z) + (radialSlope z v * t + Complex.normSq v * t^2) := by
      funext t
      simp [q, radialSlope, Complex.normSq_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      ring
    rw [hf]
    simpa [m, id, mul_assoc, mul_comm, mul_left_comm] using
      (((hasDerivAt_id t).const_mul (radialSlope z v)).add
        ((hasDerivAt_pow 2 t).const_mul (Complex.normSq v))).const_add
        (1 + Complex.normSq z)
  have hm (t : ℝ) : HasDerivAt m (2 * Complex.normSq v) t := by
    simpa [m] using ((hasDerivAt_id t).const_mul (2 * Complex.normSq v)).const_add (radialSlope z v)
  have hp (t : ℝ) : HasDerivAt p (w t) t := by
    change HasDerivAt (fun y ↦ 1 - (q y)⁻¹) (w t) t
    convert ((hq t).inv (hqpos t).ne').const_sub (1 : ℝ) using 1 <;> (try rfl)
    simp [w, neg_div]
  have hw (t : ℝ) : HasDerivAt w
      (2 * Complex.normSq v / q t ^ 2 - 2 * (m t)^2 / (q t)^3) t := by
    change HasDerivAt (fun y ↦ m y / q y ^ 2) _ t
    have hq0 := (hqpos t).ne'
    convert (hm t).div ((hq t).pow 2) (pow_ne_zero _ hq0) using 1 <;> (try rfl)
    norm_num
    field_simp
    <;> ring
  have hud (t : ℝ) : DifferentiableAt ℝ u (p t) :=
    (hu _ (norm_radialParam _)).differentiableAt (by simp)
  have hudd (t : ℝ) : DifferentiableAt ℝ (deriv u) (p t) :=
    ((hu _ (norm_radialParam _)).derivWithin (m := 1) (by simp)).differentiableAt (by simp)
  have hfirst : deriv (fun t : ℝ ↦ u (p t)) = fun t ↦ deriv u (p t) * w t :=
    funext fun t ↦ ((hud t).hasDerivAt.comp t (hp t)).deriv
  rw [show (fun t : ℝ ↦ u (radialParam (z + t • v))) = (fun t ↦ u (p t)) from rfl,
    show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hfirst]
  change deriv ((deriv u ∘ p) * w) 0 = _
  rw [(((hudd 0).hasDerivAt.comp 0 (hp 0)).mul (hw 0)).deriv]
  simp [p, w, m, q]
  ring

private theorem radial_laplacian {u : ℝ → ℝ}
    (hu : ∀ s : ℝ, ‖s‖ < 1 →
      ContDiffAt ℝ ⊤ u s ∧
        s * (1 - s) * deriv (deriv u) s + (1 - 2 * s) * deriv u s = u s / 4) :
    SolvesChartEquation 1 (fun z ↦ (u (radialParam z) : ℂ)) := by
  let F : ℂ → ℝ := fun z ↦ u (radialParam z)
  have hF : ContDiff ℝ ⊤ F :=
    contDiff_iff_contDiffAt.2 fun z ↦
      (hu (radialParam z) (norm_radialParam z)).1.comp z smooth_radialParam.contDiffAt
  have hl (z : ℂ) : Δ F z = (1 / (1 + Complex.normSq z)^2) * u (radialParam z) := by
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    dsimp only
    rw [← iteratedDeriv_line (hF.of_le (by simp)), ← iteratedDeriv_line (hF.of_le (by simp))]
    change iteratedDeriv 2 (fun t : ℝ ↦ u (radialParam (z + t • (1 : ℂ)))) 0 +
      iteratedDeriv 2 (fun t : ℝ ↦ u (radialParam (z + t • Complex.I))) 0 = _
    rw [radial_line_second (fun s hs ↦ (hu s hs).1),
      radial_line_second (fun s hs ↦ (hu s hs).1)]
    let q := 1 + Complex.normSq z
    have hq : q ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg z)).ne'
    calc
      _ = 4 / q^2 *
          (radialParam z * (1 - radialParam z) * deriv (deriv u) (radialParam z) +
            (1 - 2 * radialParam z) * deriv u (radialParam z)) := by
        generalize deriv (deriv u) (radialParam z) = a
        generalize deriv u (radialParam z) = b
        simp only [radialSlope, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, add_zero, zero_add, Complex.normSq_one, Complex.normSq_I]
        change a * (2 * z.re / q ^ 2) ^ 2 +
          b * (2 / q ^ 2 - 2 * (2 * z.re) ^ 2 / q ^ 3) +
          (a * (2 * z.im / q ^ 2) ^ 2 +
          b * (2 / q ^ 2 - 2 * (2 * z.im) ^ 2 / q ^ 3)) =
          4 / q ^ 2 * ((1 - q⁻¹) * (1 - (1 - q⁻¹)) * a + (1 - 2 * (1 - q⁻¹)) * b)
        have hqr : q = 1 + z.re * z.re + z.im * z.im := by
          dsimp [q]; rw [Complex.normSq_apply]; ring
        field_simp [hq]
        linear_combination (8 * b * q - 4 * a) * hqr
      _ = _ := by
        rw [(hu _ (norm_radialParam z)).2]
        change 4 / q^2 * (u (radialParam z) / 4) = 1 / q^2 * u (radialParam z)
        ring
  refine ⟨Complex.ofRealCLM.contDiff.comp hF, fun z ↦ ?_⟩
  change Δ (Complex.ofRealCLM ∘ F) z = _
  rw [(hF.of_le (by simp)).contDiffAt.laplacian_CLM_comp_left]
  change Complex.ofReal (Δ F z) = _
  rw [hl]
  simp [map_mul]

private theorem plane_one : (1 : ℂ) ∈ planeEigenvalues := by
  obtain ⟨u, h₀, hu⟩ := radial_ode
  refine ⟨fun z ↦ (u (radialParam z) : ℂ), radial_laplacian hu, 0, ?_⟩
  simp [radialParam, h₀]

private theorem second_nonpos_of_global_max {f : ℝ → ℝ} {x : ℝ}
    (hc : ContinuousAt f x) (h : ∀ y, f y ≤ f x) :
    iteratedDeriv 2 f x ≤ 0 := by
  by_contra! hp
  have hmax : IsLocalMax f x := Filter.Eventually.of_forall h
  have hp' : 0 < deriv (deriv f) x := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at hp
    exact hp
  have hmin := isLocalMin_of_deriv_deriv_pos hp' hmax.deriv_eq_zero hc
  have hconst : f =ᶠ[𝓝 x] fun _ ↦ f x := hmin.mono fun y hy ↦ le_antisymm (h y) hy
  have hzero : iteratedDeriv 2 f x = 0 := by
    rw [hconst.iteratedDeriv_eq 2]
    simp [iteratedDeriv_const]
  linarith

private theorem laplacian_nonpos_of_global_max {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f)
    {z : ℂ} (h : ∀ w, f w ≤ f z) : Δ f z ≤ 0 := by
  have hline (v : ℂ) :
      iteratedDeriv 2 (fun t : ℝ ↦ f (z + t • v)) 0 ≤ 0 := by
    apply second_nonpos_of_global_max
    · have hfc := hf.continuous
      fun_prop
    · simpa using fun t : ℝ ↦ h (z + t • v)
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  dsimp only
  rw [← iteratedDeriv_line hf, ← iteratedDeriv_line hf]
  exact add_nonpos (hline 1) (hline Complex.I)

private theorem chart_global_max {F G : ℂ → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hFG : ∀ z : ℂ, z ≠ 0 → F z = G z⁻¹) :
    ∃ m : ℝ, (∃ z : ℂ, F z = m ∨ G z = m) ∧ ∀ z : ℂ, F z ≤ m ∧ G z ≤ m := by
  let D := closedBall (0 : ℂ) 1
  let S := F '' D ∪ G '' D
  have hD : IsCompact D := isCompact_closedBall _ _
  have h0 : (0 : ℂ) ∈ D := by simp [D]
  have hS : IsCompact S := (hD.image hF).union (hD.image hG)
  obtain ⟨m, hm, hbound⟩ := hS.exists_isGreatest ⟨F 0, Or.inl ⟨0, h0, rfl⟩⟩
  have hmem (z : ℂ) : F z ∈ S ∧ G z ∈ S := by
    by_cases hz : ‖z‖ ≤ 1
    · have hzD : z ∈ D := by simpa [D, mem_closedBall, dist_zero_right] using hz
      exact ⟨Or.inl ⟨z, hzD, rfl⟩, Or.inr ⟨z, hzD, rfl⟩⟩
    · have hz0 : z ≠ 0 := by intro e; subst z; simp at hz
      have hinv : z⁻¹ ∈ D := by
        simp only [D, mem_closedBall, dist_zero_right, norm_inv]
        exact inv_le_one_of_one_le₀ (le_of_not_ge hz)
      have hGF := hFG z⁻¹ (inv_ne_zero hz0)
      rw [inv_inv] at hGF
      exact ⟨Or.inr ⟨z⁻¹, hinv, (hFG z hz0).symm⟩, Or.inl ⟨z⁻¹, hinv, hGF⟩⟩
  refine ⟨m, ?_, fun z ↦ ⟨hbound (hmem z).1, hbound (hmem z).2⟩⟩
  rcases hm with ⟨z, _, hz⟩ | ⟨z, _, hz⟩
  · exact ⟨z, Or.inl hz⟩
  · exact ⟨z, Or.inr hz⟩

private theorem sphere_one_absent : (1 : ℂ) ∉ sphereEigenvalues := by
  rintro ⟨f, g, hf, hg, hfg, z₀, hz₀⟩
  let L : ℂ →L[ℝ] ℝ := innerSL ℝ (f z₀)
  let F : ℂ → ℝ := L ∘ f
  let G : ℂ → ℝ := L ∘ g
  have hF : ContDiff ℝ 2 F := L.contDiff.comp (hf.1.of_le (by simp))
  have hG : ContDiff ℝ 2 G := L.contDiff.comp (hg.1.of_le (by simp))
  have hpos : 0 < F z₀ := real_inner_self_pos.2 hz₀
  have hFG (z : ℂ) (hz : z ≠ 0) : F z = G z⁻¹ := congrArg L (hfg z hz)
  obtain ⟨m, ⟨z, hz⟩, hmax⟩ := chart_global_max hF.continuous hG.continuous hFG
  have hm : 0 < m := hpos.trans_le (hmax z₀).1
  have hcontr {k : ℂ → ℂ} (hk : SolvesChartEquation 1 k)
        (hval : L (k z) = m) (hkmax : ∀ w, L (k w) ≤ m) : False := by
      have hks : ContDiff ℝ 2 k := hk.1.of_le (by simp)
      have hzmax (w : ℂ) : (L ∘ k) w ≤ (L ∘ k) z := by
        change L (k w) ≤ L (k z)
        rw [hval]
        exact hkmax w
      have hn := laplacian_nonpos_of_global_max (L.contDiff.comp hks) hzmax
      rw [hks.contDiffAt.laplacian_CLM_comp_left] at hn
      change L (Δ k z) ≤ 0 at hn
      rw [hk.2, one_mul] at hn
      change L ((1 / (1 + Complex.normSq z)^2 : ℝ) • k z) ≤ 0 at hn
      rw [map_smul, smul_eq_mul, hval] at hn
      have hq : 0 < 1 + Complex.normSq z :=
        add_pos_of_pos_of_nonneg zero_lt_one (Complex.normSq_nonneg z)
      exact (not_lt_of_ge hn) (mul_pos (one_div_pos.mpr (pow_pos hq _)) hm)
  rcases hz with hz | hz
  · exact hcontr hf hz (fun w ↦ (hmax w).1)
  · exact hcontr hg hz (fun w ↦ (hmax w).2)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_78093.main) := by
  intro h
  exact sphere_one_absent (h ▸ plane_one)
