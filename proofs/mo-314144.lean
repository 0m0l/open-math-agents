import OMAStatements.S_mo_314144

open Complex MeasureTheory Set Filter
open scoped FourierTransform Topology

namespace OMA.X_mo_314144

noncomputable def kernel (t : ℝ) : ℂ := ↑((1 + t ^ 2 : ℝ)⁻¹)

noncomputable def bell (x : ℝ) : ℂ := exp ((↑(-2 * Real.pi * |x| : ℝ) : ℂ))

theorem kernel_int : Integrable kernel := by
  exact integrable_inv_one_add_sq.ofReal (𝕜 := ℂ)

theorem bell_cont : Continuous bell := by
  unfold bell
  fun_prop

theorem bell_int : Integrable bell := by
  have hp := Real.pi_pos
  have h₁ : (-2 * (Real.pi : ℂ)).re < 0 := by norm_num; linarith
  have h₂ : (2 * (Real.pi : ℂ)).re > 0 := by norm_num; linarith
  rw [← integrableOn_univ, ← union_compl_self (Ioi (0 : ℝ))]
  apply IntegrableOn.union
  · exact (integrableOn_exp_mul_complex_Ioi h₁ 0).congr_fun
      (fun x hx => by simp [bell, abs_of_pos (show 0 < x from hx), ofReal_mul]) measurableSet_Ioi
  · rw [compl_Ioi]
    exact (integrableOn_exp_mul_complex_Iic h₂ 0).congr_fun
      (fun x hx => by simp [bell, abs_of_nonpos (show x ≤ 0 from hx), ofReal_mul]) measurableSet_Iic

theorem fourier_bell (t : ℝ) : 𝓕 bell t = (Real.pi : ℂ)⁻¹ * kernel t := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  simp only [smul_eq_mul]
  have hp := Real.pi_pos
  let cpos : ℂ := -2 * (Real.pi : ℂ) * (1 + (t : ℂ) * I)
  let cneg : ℂ := 2 * (Real.pi : ℂ) * (1 - (t : ℂ) * I)
  have hcpos : cpos.re < 0 := by simp [cpos, mul_re]; linarith
  have hcneg : 0 < cneg.re := by simp [cneg, mul_re]; linarith
  have hleft : EqOn (fun x : ℝ => exp (↑(-2 * Real.pi * x * t) * I) * bell x)
      (fun x : ℝ => exp (cpos * x)) (Ioi 0) := by
    intro x hx
    have hx' : 0 < x := hx
    show exp (↑(-2 * Real.pi * x * t) * I) * bell x = _
    rw [bell, abs_of_pos hx', ← exp_add]
    congr 1
    push_cast
    dsimp [cpos]
    ring
  have hright : EqOn (fun x : ℝ => exp (↑(-2 * Real.pi * x * t) * I) * bell x)
      (fun x : ℝ => exp (cneg * x)) (Iic 0) := by
    intro x hx
    have hx' : x ≤ 0 := hx
    show exp (↑(-2 * Real.pi * x * t) * I) * bell x = _
    rw [bell, abs_of_nonpos hx', ← exp_add]
    congr 1
    push_cast
    dsimp [cneg]
    ring
  have hf : Integrable (fun x : ℝ => exp (↑(-2 * Real.pi * x * t) * I) * bell x) := by
    refine bell_int.mono (by unfold bell; fun_prop) (.of_forall fun x => ?_)
    simp [norm_exp, mul_re]
  rw [← integral_add_compl measurableSet_Ioi hf, compl_Ioi,
    setIntegral_congr_fun measurableSet_Ioi hleft,
    setIntegral_congr_fun measurableSet_Iic hright,
    integral_exp_mul_complex_Ioi hcpos, integral_exp_mul_complex_Iic hcneg]
  simp only [ofReal_zero, mul_zero, exp_zero, neg_div, one_div]
  have ht : (↑(1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have hnpos : cpos ≠ 0 := fun h => by simp [h] at hcpos
  have hnneg : cneg ≠ 0 := fun h => by simp [h] at hcneg
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp.ne'
  rw [kernel, ofReal_inv]
  field_simp
  unfold cpos cneg
  push_cast
  ring_nf
  simp only [I_sq]
  ring

theorem integral_kernel_exp (v : ℝ) :
    (∫ t : ℝ, kernel t * exp ((v : ℂ) * t * I)) =
      (Real.pi : ℂ) * exp (↑(-|v| : ℝ)) := by
  have hF : Integrable (𝓕 bell) := by
    rw [funext fourier_bell]
    exact kernel_int.const_mul _
  have h := bell_int.fourierInv_fourier_eq hF (v := v / (2 * Real.pi)) bell_cont.continuousAt
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at h
  have he (t : ℝ) : (-2 * Real.pi * t * -(v / (2 * Real.pi))) = v * t := by
    field_simp [Real.pi_ne_zero]
  simp only [smul_eq_mul, fourier_bell, he, ofReal_mul] at h
  have hEq (t : ℝ) : exp (↑v * ↑t * I) * ((Real.pi : ℂ)⁻¹ * kernel t) =
      (Real.pi : ℂ)⁻¹ * (kernel t * exp ((v : ℂ) * t * I)) := by ring
  simp_rw [hEq, integral_const_mul] at h
  rw [bell] at h
  have hv : -2 * Real.pi * |v / (2 * Real.pi)| = -|v| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    field_simp [Real.pi_ne_zero]
  rw [hv] at h
  calc
    _ = (Real.pi : ℂ) * ((Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ, kernel t * exp ((v : ℂ) * t * I)) := by
      rw [← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero), one_mul]
    _ = _ := by rw [h]

/-- The exponential representation of the positive-base powers used in the zeta series. -/
noncomputable def power (x : ℝ) (s : ℂ) : ℂ := exp (-(s * (Real.log x : ℂ)))

theorem power_eq_cpow {x : ℝ} (hx : 0 < x) (s : ℂ) : power x s = (x : ℂ) ^ (-s) := by
  rw [power, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le]
  congr 1
  ring

theorem power_norm {x : ℝ} (hx : 0 < x) (s : ℂ) : ‖power x s‖ = x ^ (-s.re) := by
  rw [power_eq_cpow hx, norm_cpow_eq_rpow_re_of_pos hx, neg_re]

theorem power_deriv_x {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun y => power y s) (power x s * (-(s * (x : ℂ)⁻¹))) x := by
  simpa only [power, ofReal_inv, Pi.neg_apply, mul_comm] using
    (((Real.hasDerivAt_log hx.ne').ofReal_comp.const_mul s).neg.cexp)

theorem power_deriv_s (x : ℝ) (s : ℂ) :
    HasDerivAt (power x) (power x s * (-(Real.log x : ℂ))) s := by
  exact (hasDerivAt_mul_const (Real.log x : ℂ)).neg.cexp

theorem power_stronglyMeasurable (s : ℂ) : StronglyMeasurable (fun x => power x s) :=
  (continuous_exp.measurable.comp
    (((measurable_ofReal.comp Real.measurable_log).const_mul s).neg)).stronglyMeasurable

theorem power_intervalIntegrable {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (s : ℂ) :
    IntervalIntegrable (fun t => power t s) volume x y := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hxy]
  exact fun t ht => (power_deriv_x (hx.trans_le ht.1) s).continuousAt.continuousWithinAt

/-- Subtract the integral on the unit interval from the corresponding term of the series. -/
noncomputable def piece (n : ℕ) (s : ℂ) : ℂ :=
  power (n + 1) s - ∫ x in (n + 1 : ℝ)..(n + 2 : ℝ), power x s

theorem piece_as_integral (n : ℕ) (s : ℂ) :
    piece n s = ∫ x in (n + 1 : ℝ)..(n + 2 : ℝ), power (n + 1) s - power x s := by
  rw [piece, intervalIntegral.integral_sub intervalIntegrable_const
    (power_intervalIntegrable (by positivity) (by linarith) s), intervalIntegral.integral_const]
  have h : (n + 2 : ℝ) - (n + 1) = 1 := by ring
  simp [h]

theorem piece_bound (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖piece n s‖ ≤ ‖s‖ * (n + 1 : ℝ) ^ (-s.re - 1) := by
  let a : ℝ := n + 1
  let b : ℝ := n + 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : b - a = 1 := by dsimp [a, b]; ring
  have hab : a ≤ b := by linarith
  have hderiv x (hx : a ≤ x) :
      ‖power x s * (-(s * (x : ℂ)⁻¹))‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    have hxpos := ha.trans_le hx
    rw [norm_mul, norm_neg, norm_mul, norm_inv, norm_real, Real.norm_eq_abs, abs_of_pos hxpos,
      power_norm hxpos, mul_left_comm, ← div_eq_mul_inv, ← Real.rpow_sub_one hxpos.ne']
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos ha hx (show -s.re - 1 ≤ 0 by linarith)) (norm_nonneg _)
  have hmean := norm_image_sub_le_of_norm_deriv_le_segment'
    (a := a) (b := b) (fun x hx => (power_deriv_x (ha.trans_le hx.1) s).hasDerivWithinAt)
    (fun x hx => hderiv x hx.1)
  rw [piece_as_integral]
  change ‖∫ x in a..b, power a s - power x s‖ ≤ _
  have hbound : ∀ x ∈ uIoc a b, ‖power a s - power x s‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro x hx
    rw [uIoc_of_le hab] at hx
    rw [norm_sub_rev]
    exact (hmean x ⟨hx.1.le, hx.2⟩).trans
      (mul_le_of_le_one_right (by positivity) (by linarith [hx.2]))
  simpa only [hb, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hbound

theorem piece_bound_simple (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖piece n s‖ ≤ 2 * (n + 1 : ℝ) ^ (-s.re) := by
  let a : ℝ := n + 1
  let b : ℝ := n + 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : b - a = 1 := by dsimp [a, b]; ring
  have hab : a ≤ b := by linarith
  rw [piece_as_integral]
  change ‖∫ x in a..b, power a s - power x s‖ ≤ _
  have hbound : ∀ x ∈ uIoc a b, ‖power a s - power x s‖ ≤ 2 * a ^ (-s.re) := by
    intro x hx
    rw [uIoc_of_le hab] at hx
    calc
      ‖power a s - power x s‖ ≤ ‖power a s‖ + ‖power x s‖ := norm_sub_le _ _
      _ ≤ 2 * a ^ (-s.re) := by
        rw [power_norm ha, power_norm (ha.trans hx.1), two_mul]
        exact add_le_add_right (Real.rpow_le_rpow_of_nonpos ha hx.1.le (neg_nonpos.mpr hs.le)) _
  simpa only [hb, abs_one, mul_one] using intervalIntegral.norm_integral_le_of_norm_le_const hbound

theorem piece_differentiableAt (n : ℕ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (piece n) s := by
  let a : ℝ := n + 1
  let b : ℝ := n + 2
  have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hab : a ≤ b := by dsimp [a, b]; linarith
  let μ : Measure ℝ := volume.restrict (Ioc a b)
  have hbound : ∀ᵐ x ∂μ, ∀ z : ℂ, 0 < z.re →
      ‖power x z * (-(Real.log x : ℂ))‖ ≤ Real.log b := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with x hx z hz
    have hx₀ : 0 < x := zero_lt_one.trans (ha.trans_lt hx.1)
    have hx₁ : 1 ≤ x := ha.trans hx.1.le
    rw [norm_mul, norm_neg, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx₁),
      power_norm hx₀]
    calc
      _ ≤ 1 * Real.log x := mul_le_mul_of_nonneg_right
        (Real.rpow_le_one_of_one_le_of_nonpos hx₁ (neg_nonpos.mpr hz.le)) (Real.log_nonneg hx₁)
      _ ≤ _ := by rw [one_mul]; exact Real.log_le_log hx₀ hx.2
  have hFm : AEStronglyMeasurable (fun x => power x s * (-(Real.log x : ℂ))) μ := by
    apply Measurable.aestronglyMeasurable
    exact (power_stronglyMeasurable s).measurable.mul ((measurable_ofReal.comp Real.measurable_log).neg)
  have h :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := fun z x => power x z) (x₀ := s)
      (s := {z : ℂ | 0 < z.re}) (F' := fun z x => power x z * (-(Real.log x : ℂ)))
      (bound := fun _ => Real.log b)
      ((isOpen_lt continuous_const continuous_re).mem_nhds hs)
      (.of_forall fun z => (power_stronglyMeasurable z).aestronglyMeasurable)
      (power_intervalIntegrable (zero_lt_one.trans_le ha) hab s).1
      hFm
      hbound
      (integrableOn_const (measure_Ioc_lt_top (μ := volume) (a := a) (b := b)).ne)
      (.of_forall fun x z _ => power_deriv_s x z)
  change DifferentiableAt ℂ (fun z => power a z - ∫ x in a..b, power x z) s
  simp only [intervalIntegral.integral_of_le hab]
  exact (power_deriv_s _ s).differentiableAt.sub h.2.differentiableAt

theorem summable_shift_rpow {r : ℝ} (hr : r < -1) :
    Summable (fun n : ℕ => (n + 1 : ℝ) ^ r) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hr)

theorem summable_piece {s : ℂ} (hs : 0 < s.re) : Summable fun n : ℕ => piece n s :=
  ((summable_shift_rpow (show -s.re - 1 < -1 by linarith)).mul_left ‖s‖).of_norm_bounded
    (fun n => piece_bound n hs)

theorem differentiableOn_piece_sum :
    DifferentiableOn ℂ (fun s => ∑' n : ℕ, piece n s) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs' : 0 < s.re := hs
  let ε := s.re / 2
  let M := ‖s‖ + 1
  let U := {z : ℂ | ε < z.re ∧ ‖z‖ < M}
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := ⟨by dsimp [ε]; linarith, by dsimp [M]; linarith⟩
  have hε : 0 < ε := by dsimp [ε]; linarith
  apply DifferentiableAt.differentiableWithinAt
  apply (differentiableOn_tsum_of_summable_norm
    ((summable_shift_rpow (show -ε - 1 < -1 by linarith)).mul_left M)
    (fun n z hz => (piece_differentiableAt n (hε.trans hz.1)).differentiableWithinAt) hU ?_).differentiableAt
    (hU.mem_nhds hsU)
  intro n z hz
  have hz' : ε < z.re ∧ ‖z‖ < M := hz
  apply (piece_bound n (hε.trans hz'.1)).trans
  have hn₁ : 1 ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := Real.rpow_le_rpow_of_exponent_le hn₁ (show -z.re - 1 ≤ -ε - 1 by linarith [hz'.1])
  have hM : 0 ≤ M := by dsimp [M]; positivity
  exact mul_le_mul hz'.2.le hp (by positivity) hM

theorem integral_power_Ioi {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => power x s) (Ioi 1) ∧
      (∫ x in Ioi (1 : ℝ), power x s) = (s - 1)⁻¹ := by
  have hre : (-s).re < -1 := by rw [neg_re]; linarith
  have hEq : EqOn (fun x : ℝ => power x s) (fun x : ℝ => (x : ℂ) ^ (-s)) (Ioi 1) :=
    fun x hx => power_eq_cpow (zero_lt_one.trans hx) s
  refine ⟨(integrableOn_Ioi_cpow_of_lt hre zero_lt_one).congr_fun hEq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hEq, integral_Ioi_cpow_of_lt hre zero_lt_one]
  simp only [ofReal_one, one_cpow]
  rw [show -s + 1 = -(s - 1) by ring, div_neg, neg_div, neg_neg, one_div]

theorem piece_sum_eq_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, piece n s) = riemannZeta₀ s := by
  have hs' : 0 < s.re := zero_lt_one.trans hs
  have hne : s ≠ 1 := fun e => by simp [e] at hs
  have hpow (n : ℕ) : power (n + 1) s = 1 / (n + 1 : ℂ) ^ s := by
    rw [power_eq_cpow (by positivity), cpow_neg, one_div]
    push_cast
    rfl
  have hsumPow : HasSum (fun n : ℕ => power (n + 1) s) (riemannZeta s) := by
    simp_rw [hpow, zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    apply Summable.hasSum
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
  have hpartial (N : ℕ) :
      (∑ n ∈ Finset.range N, piece n s) =
        (∑ n ∈ Finset.range N, power (n + 1) s) -
          ∫ x in (1 : ℝ)..(N + 1 : ℝ), power x s := by
    simp only [piece, Finset.sum_sub_distrib]
    congr 1
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := N)
      (a := fun n : ℕ => (n : ℝ) + 1) (f := fun x => power x s)
      (fun k _ => power_intervalIntegrable (by positivity) (by push_cast; linarith) s)
    simpa only [Nat.cast_zero, zero_add, Nat.cast_add_one, add_assoc, one_add_one_eq_two] using hsum
  have hi := integral_power_Ioi hs
  have hlim := intervalIntegral_tendsto_integral_Ioi 1 hi.1
    (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
  rw [hi.2] at hlim
  rw [riemannZeta₀, if_neg hne]
  exact tendsto_nhds_unique (summable_piece hs').hasSum.tendsto_sum_nat
    ((hsumPow.tendsto_sum_nat.sub hlim).congr fun N => (hpartial N).symm)

theorem piece_sum_eq {s : ℂ} (hs : 0 < s.re) :
    (∑' n : ℕ, piece n s) = riemannZeta₀ s := by
  let U := {z : ℂ | 0 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hneigh : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
  have heq : (fun z => ∑' n : ℕ, piece n z) =ᶠ[𝓝 (2 : ℂ)] riemannZeta₀ := by
    filter_upwards [hneigh] with z hz
    exact piece_sum_eq_of_one_lt hz
  exact (differentiableOn_piece_sum.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (differentiable_riemannZeta₀.differentiableOn.analyticOnNhd hU)
    (convex_halfSpace_re_gt 0).isPreconnected (by norm_num [U]) heq hs

noncomputable def line (a b t : ℝ) : ℂ := 1 / 2 + (↑(a + b * t) : ℂ) * I

noncomputable def shifted (a b : ℝ) : ℂ := 1 / 2 + (b : ℂ) + (a : ℂ) * I

theorem line_re (a b t : ℝ) : (line a b t).re = 1 / 2 := by
  norm_num [line, mul_re, div_re]

theorem shifted_re (a b : ℝ) : (shifted a b).re = 1 / 2 + b := by
  norm_num [shifted, mul_re, div_re]

theorem kernel_measurable : Measurable kernel := by
  unfold kernel
  fun_prop

theorem integrate_kernel_parameter {μ : Measure ℝ} [SFinite μ] {f : ℝ → ℝ → ℂ} {g : ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable g) (hgi : Integrable g μ)
    (hbound : ∀ᵐ x ∂μ, ∀ t, ‖f t x‖ ≤ g x) :
    (∫ t : ℝ, kernel t * ∫ x, f t x ∂μ) =
      ∫ x, (∫ t : ℝ, kernel t * f t x) ∂μ := by
  have hm : Measurable (fun z : ℝ × ℝ => kernel z.1 * f z.1 z.2) :=
    (kernel_measurable.comp measurable_fst).mul hf
  have hg' : Measurable (fun z : ℝ × ℝ => ‖kernel z.1‖ * g z.2) :=
    (kernel_measurable.norm.comp measurable_fst).mul (hg.comp measurable_snd)
  have hprod : Integrable (fun z : ℝ × ℝ => kernel z.1 * f z.1 z.2) (volume.prod μ) := by
    refine (kernel_int.norm.mul_prod hgi).mono' hm.aestronglyMeasurable ?_
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hm.norm hg')]
    exact .of_forall fun t => hbound.mono fun x hx => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hx t) (norm_nonneg _)
  simp_rw [← integral_const_mul]
  exact integral_integral_swap hprod

theorem power_as_plane_wave (a b t x : ℝ) :
    power x (line a b t) = power x (line a b 0) * exp (↑(-b * Real.log x) * t * I) := by
  rw [power, power, ← exp_add]
  congr 1
  push_cast
  simp only [line, ofReal_add, ofReal_mul, mul_zero, add_zero]
  ring

theorem integral_kernel_power (a b : ℝ) (hb : 0 ≤ b) {x : ℝ} (hx : 1 ≤ x) :
    (∫ t : ℝ, kernel t * power x (line a b t)) =
      (Real.pi : ℂ) * power x (shifted a b) := by
  have hcomm (t : ℝ) :
      kernel t * power x (line a b t) =
        power x (line a b 0) * (kernel t * exp (↑(-b * Real.log x) * t * I)) := by
    rw [power_as_plane_wave a b t x]
    ring
  simp_rw [hcomm, integral_const_mul, integral_kernel_exp]
  rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (Real.log_nonneg hx))]
  rw [power, power]
  calc
    _ = (Real.pi : ℂ) * exp (-(line a b 0 * (↑(Real.log x) : ℂ)) +
      (↑(-b * Real.log x) : ℂ)) := by rw [exp_add]; ring
    _ = _ := by
      congr 2
      simp only [line, shifted, mul_zero, add_zero]
      push_cast
      ring

theorem kernel_power_int (a b : ℝ) {x : ℝ} (hx : 1 ≤ x) :
    Integrable (fun t : ℝ => kernel t * power x (line a b t)) := by
  refine kernel_int.mono ?_ (.of_forall fun t => ?_)
  · apply Measurable.aestronglyMeasurable
    refine kernel_measurable.mul ?_
    unfold power line
    fun_prop
  · rw [norm_mul, power_norm (zero_lt_one.trans_le hx), line_re]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num))

theorem integral_kernel_piece (a b : ℝ) (hb : 0 ≤ b) (n : ℕ) :
    (∫ t : ℝ, kernel t * piece n (line a b t)) =
      (Real.pi : ℂ) * piece n (shifted a b) := by
  let l : ℝ := n + 1
  let r : ℝ := n + 2
  have hl : 1 ≤ l := by dsimp [l]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hlr : l ≤ r := by dsimp [l, r]; linarith
  let μ : Measure ℝ := volume.restrict (Ioc l r)
  have hpiece (s : ℂ) :
      piece n s = ∫ x, (power l s - power x s) ∂μ := by
    rw [piece_as_integral]
    exact intervalIntegral.integral_of_le hlr
  simp_rw [hpiece]
  rw [integrate_kernel_parameter (g := fun _ => (2 : ℝ))]
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with x hx
    have hx' : 1 ≤ x := hl.trans hx.1.le
    simp_rw [mul_sub]
    rw [integral_sub (kernel_power_int a b hl) (kernel_power_int a b hx'),
      integral_kernel_power a b hb hl, integral_kernel_power a b hb hx']
  · change Measurable (fun z : ℝ × ℝ =>
      power l (line a b z.1) - power z.2 (line a b z.1))
    unfold power line
    fun_prop
  · exact measurable_const
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · filter_upwards [ae_restrict_mem measurableSet_Ioc (μ := volume)] with x hx t
    have hx' := hl.trans hx.1.le
    calc
      ‖power l (line a b t) - power x (line a b t)‖ ≤
          ‖power l (line a b t)‖ + ‖power x (line a b t)‖ := norm_sub_le _ _
      _ ≤ 2 := by
        rw [power_norm (zero_lt_one.trans_le hl), power_norm (zero_lt_one.trans_le hx'), line_re]
        have h1 := Real.rpow_le_one_of_one_le_of_nonpos hl (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
        have h2 := Real.rpow_le_one_of_one_le_of_nonpos hx' (show -(1 / 2 : ℝ) ≤ 0 by norm_num)
        linarith

theorem line_norm_le (a b t : ℝ) (hb : 0 ≤ b) :
    ‖line a b t‖ ≤ (1 + |a| + b) * (1 + t ^ 2) ^ (1 / 2 : ℝ) := by
  have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num [norm_div]
  have hx : 1 ≤ Real.sqrt (1 + t ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg t])
  have ht : |t| ≤ Real.sqrt (1 + t ^ 2) := Real.abs_le_sqrt (by linarith)
  rw [← Real.sqrt_eq_rpow]
  calc
    ‖line a b t‖ ≤ 1 / 2 + |a + b * t| := by
      unfold line
      simpa only [hhalf, norm_mul, norm_real, Real.norm_eq_abs, norm_I, mul_one] using
        norm_add_le (1 / 2 : ℂ) ((↑(a + b * t) : ℂ) * I)
    _ ≤ 1 / 2 + (|a| + b * |t|) := by
      gcongr
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg hb])
    _ ≤ _ := by
      calc
        _ ≤ (1 + |a|) * Real.sqrt (1 + t ^ 2) + b * Real.sqrt (1 + t ^ 2) := by
          have hx' := mul_le_mul_of_nonneg_left hx (show 0 ≤ 1 + |a| by positivity)
          have ht' := mul_le_mul_of_nonneg_left ht hb
          linarith
        _ = _ := by ring

noncomputable def majorant (a b t : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 / 4 : ℝ) * (1 + |a| + b) ^ (3 / 4 : ℝ) *
    (1 + t ^ 2) ^ (-5 / 8 : ℝ)

theorem majorant_int (a b : ℝ) : Integrable (majorant a b) := by
  have h : Integrable (fun t : ℝ => (1 + t ^ 2) ^ (-5 / 8 : ℝ)) := by
    simpa only [Real.norm_eq_abs, sq_abs, show -(5 / 4 : ℝ) / 2 = -5 / 8 by norm_num] using
      (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := 5 / 4) (by norm_num))
  exact h.const_mul _

/-- Interpolate between the derivative estimate and the elementary bound on each term. -/
theorem weighted_piece_bound (a b t : ℝ) (hb : 0 ≤ b) (n : ℕ) :
    ‖kernel t * piece n (line a b t)‖ ≤ majorant a b t * (n + 1 : ℝ) ^ (-5 / 4 : ℝ) := by
  let m : ℝ := n + 1
  let c : ℝ := 1 + |a| + b
  let q : ℝ := 1 + t ^ 2
  have he : (line a b t).re = 1 / 2 := line_re a b t
  have hp : 0 < (line a b t).re := he ▸ (by norm_num)
  have hm : 0 < m := by dsimp [m]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have h₁ : ‖piece n (line a b t)‖ ≤ 2 * m ^ (-1 / 2 : ℝ) := by
    have h := piece_bound_simple n hp
    rw [he, show -(1 / 2 : ℝ) = -1 / 2 by ring] at h
    exact h
  have h₂ : ‖piece n (line a b t)‖ ≤ (c * q ^ (1 / 2 : ℝ)) * m ^ (-3 / 2 : ℝ) := by
    have h := piece_bound n hp
    rw [he, show -(1 / 2 : ℝ) - 1 = -3 / 2 by norm_num] at h
    exact h.trans (mul_le_mul_of_nonneg_right (line_norm_le a b t hb) (by positivity))
  have hlhs : ‖kernel t * piece n (line a b t)‖ = ‖piece n (line a b t)‖ * q ^ (-1 : ℝ) := by
    rw [norm_mul, kernel, norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      Real.rpow_neg_one, mul_comm]
  rw [hlhs]
  calc
    _ = ‖piece n (line a b t)‖ ^ (1 / 4 : ℝ) * ‖piece n (line a b t)‖ ^ (3 / 4 : ℝ) *
        q ^ (-1 : ℝ) := by
      rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by norm_num),
        show (1 / 4 + 3 / 4 : ℝ) = 1 by norm_num, Real.rpow_one]
    _ ≤ (2 * m ^ (-1 / 2 : ℝ)) ^ (1 / 4 : ℝ) *
        ((c * q ^ (1 / 2 : ℝ)) * m ^ (-3 / 2 : ℝ)) ^ (3 / 4 : ℝ) * q ^ (-1 : ℝ) := by
      gcongr
    _ = _ := by
      rw [Real.mul_rpow (by positivity : 0 ≤ (2 : ℝ)) (by positivity : 0 ≤ m ^ (-1 / 2 : ℝ)),
        Real.mul_rpow (by positivity : 0 ≤ c * q ^ (1 / 2 : ℝ)) (by positivity : 0 ≤ m ^ (-3 / 2 : ℝ)),
        Real.mul_rpow hc.le (by positivity : 0 ≤ q ^ (1 / 2 : ℝ))]
      rw [← Real.rpow_mul hm.le, ← Real.rpow_mul hm.le, ← Real.rpow_mul hq.le]
      rw [show (-1 / 2 * (1 / 4) : ℝ) = -1 / 8 by norm_num,
        show (-3 / 2 * (3 / 4) : ℝ) = -9 / 8 by norm_num,
        show (1 / 2 * (3 / 4) : ℝ) = 3 / 8 by norm_num]
      calc
        _ = 2 ^ (1 / 4 : ℝ) * c ^ (3 / 4 : ℝ) * (q ^ (3 / 8 : ℝ) * q ^ (-1 : ℝ)) *
            (m ^ (-1 / 8 : ℝ) * m ^ (-9 / 8 : ℝ)) := by ring
        _ = _ := by
          rw [← Real.rpow_add hq, ← Real.rpow_add hm]
          norm_num [majorant, c, q, m]

theorem weighted_zeta₀ (a b : ℝ) (hb : 0 ≤ b) :
    Integrable (fun t : ℝ => kernel t * riemannZeta₀ (line a b t)) ∧
      (∫ t : ℝ, kernel t * riemannZeta₀ (line a b t)) =
        (Real.pi : ℂ) * riemannZeta₀ (shifted a b) := by
  let F : ℕ → ℝ → ℂ := fun n t => kernel t * piece n (line a b t)
  let r : ℕ → ℝ := fun n => (n + 1 : ℝ) ^ (-5 / 4 : ℝ)
  have hr : Summable r := summable_shift_rpow (by norm_num)
  have hr₀ (n : ℕ) : 0 ≤ r n := by dsimp [r]; positivity
  have hline : Continuous (line a b) := by unfold line; fun_prop
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    refine (kernel_measurable.mul ?_).aestronglyMeasurable
    apply Continuous.measurable
    refine continuous_iff_continuousAt.mpr (fun t => ?_)
    exact ((piece_differentiableAt n (by rw [line_re]; norm_num)).continuousAt.comp hline.continuousAt)
  have hmajor (n : ℕ) (t : ℝ) : ‖F n t‖ ≤ r n * majorant a b t := by
    rw [mul_comm]
    exact weighted_piece_bound a b t hb n
  have hF (n : ℕ) : Integrable (F n) := by
    exact ((majorant_int a b).const_mul (r n)).mono' (hmeas n) (.of_forall (hmajor n))
  have hFsum : Summable (fun n => ∫ t, ‖F n t‖) := by
    apply (hr.mul_right (∫ t, majorant a b t)).of_norm_bounded
    intro n
    rw [Real.norm_of_nonneg (integral_nonneg (fun t => norm_nonneg (F n t))), ← integral_const_mul]
    exact integral_mono (hF n).norm ((majorant_int a b).const_mul (r n)) (hmajor n)
  have hsum (t : ℝ) : (∑' n, F n t) = kernel t * riemannZeta₀ (line a b t) := by
    change (∑' n, kernel t * piece n (line a b t)) = _
    rw [tsum_mul_left, piece_sum_eq (by rw [line_re]; norm_num)]
  constructor
  · refine ((majorant_int a b).const_mul (∑' n, r n)).mono' ?_ (.of_forall fun t => ?_)
    · apply Measurable.aestronglyMeasurable
      exact kernel_measurable.mul (differentiable_riemannZeta₀.continuous.comp hline).measurable
    · rw [← hsum]
      exact tsum_of_norm_bounded (hr.hasSum.mul_right (majorant a b t)) (hmajor · t)
  · simp_rw [← hsum]
    rw [← integral_tsum_of_summable_integral_norm hF hFsum]
    change (∑' n, ∫ t, kernel t * piece n (line a b t)) = _
    simp_rw [integral_kernel_piece a b hb, tsum_mul_left]
    rw [piece_sum_eq (by rw [shifted_re]; linarith)]

theorem line_sub_one_re (a b t : ℝ) : (line a b t - 1).re = -1 / 2 := by
  rw [sub_re, line_re, one_re]
  ring

theorem weighted_pole (a b : ℝ) (hb : 0 ≤ b) :
    Integrable (fun t : ℝ => kernel t * (line a b t - 1)⁻¹) ∧
      (∫ t : ℝ, kernel t * (line a b t - 1)⁻¹) =
        - (Real.pi : ℂ) * (1 / 2 + (b : ℂ) - (a : ℂ) * I)⁻¹ := by
  constructor
  · refine (kernel_int.norm.const_mul (2 : ℝ)).mono' ?_ (.of_forall fun t => ?_)
    · apply Measurable.aestronglyMeasurable
      refine kernel_measurable.mul ?_
      unfold line
      fun_prop
    · have h := abs_re_le_norm (line a b t - 1)
      rw [line_sub_one_re, abs_of_nonpos (by norm_num : (-1 / 2 : ℝ) ≤ 0)] at h
      have hinv : ‖line a b t - 1‖⁻¹ ≤ 2 := by
        rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
        linarith
      rw [norm_mul, norm_inv, mul_comm]
      exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
  let c : ℂ := line a b 0 - 1
  let d : ℂ := 1 / 2 + (b : ℂ) - (a : ℂ) * I
  have hc : c.re = -1 / 2 := line_sub_one_re a b 0
  have hcd : c - b = -d := by
    simp [c, d, line]
    ring
  have hpole (t : ℝ) :
      (∫ x : ℝ in Ioi 0, exp ((line a b t - 1) * x)) = -(line a b t - 1)⁻¹ := by
    rw [integral_exp_mul_complex_Ioi (by rw [line_sub_one_re]; norm_num)]
    simp [div_eq_mul_inv]
  have hswap :
      (∫ t : ℝ, kernel t * ∫ x : ℝ in Ioi 0, exp ((line a b t - 1) * x)) =
        ∫ x : ℝ in Ioi 0, (∫ t : ℝ, kernel t * exp ((line a b t - 1) * x)) := by
    refine integrate_kernel_parameter (g := fun x => Real.exp ((-1 / 2) * x)) ?_ (by fun_prop)
      (integrableOn_exp_mul_Ioi (by norm_num) 0) (.of_forall fun x t => ?_)
    · change Measurable (fun y : ℝ × ℝ => exp ((line a b y.1 - 1) * y.2))
      unfold line
      fun_prop
    · rw [norm_exp, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, line_sub_one_re]
  have hexp (x : ℝ) (hx : 0 < x) :
      (∫ t : ℝ, kernel t * exp ((line a b t - 1) * x)) =
        (Real.pi : ℂ) * exp ((c - b) * x) := by
    have hEq (t : ℝ) : ((line a b t - 1) * (x : ℂ)) =
        c * x + ↑(b * x) * t * I := by
      unfold c line
      push_cast
      ring
    simp_rw [hEq, exp_add, mul_left_comm (kernel _) (exp (c * _)), integral_const_mul,
      integral_kernel_exp, abs_of_nonneg (mul_nonneg hb hx.le)]
    rw [mul_left_comm, ← exp_add]
    congr 2
    push_cast
    ring
  have hright : (∫ x : ℝ in Ioi 0, (∫ t : ℝ, kernel t * exp ((line a b t - 1) * x))) =
        (Real.pi : ℂ) * d⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi
      (fun x hx => hexp x hx), integral_const_mul,
      integral_exp_mul_complex_Ioi (by rw [sub_re, ofReal_re, hc]; linarith), hcd]
    simp [div_eq_mul_inv]
  simp_rw [hpole, mul_neg, integral_neg] at hswap
  rw [hright] at hswap
  change (∫ t : ℝ, kernel t * (line a b t - 1)⁻¹) = -(Real.pi : ℂ) * d⁻¹
  simpa [neg_mul] using congrArg Neg.neg hswap

theorem weighted_zeta (a b : ℝ) (hb : 0 ≤ b) :
    (∫ t : ℝ, kernel t * riemannZeta (line a b t)) =
      (Real.pi : ℂ) * (riemannZeta₀ (shifted a b) - (1 / 2 + (b : ℂ) - (a : ℂ) * I)⁻¹) := by
  have hne (t : ℝ) : line a b t ≠ 1 := by
    intro e
    have h := line_re a b t
    rw [e, one_re] at h
    norm_num at h
  have hz (t : ℝ) := riemannZeta_eq_inv_sub_add (hne t)
  simp_rw [hz, mul_add]
  rw [integral_add (weighted_pole a b hb).1 (weighted_zeta₀ a b hb).1,
    (weighted_pole a b hb).2, (weighted_zeta₀ a b hb).2]
  ring

theorem integral_zeta (a b : ℝ) (hb : 0 < b) :
    (∫ t : ℝ, riemannZeta (1 / 2 + (t : ℂ) * I) /
      (↑((t - a) ^ 2 + b ^ 2) : ℂ)) =
    (↑(Real.pi / b) : ℂ) *
      (riemannZeta₀ (shifted a b) - (1 / 2 + (b : ℂ) - (a : ℂ) * I)⁻¹) := by
  let g : ℝ → ℂ := fun t => riemannZeta (1 / 2 + (t : ℂ) * I) /
      (↑((t - a) ^ 2 + b ^ 2) : ℂ)
  have hbC : (b : ℂ) ≠ 0 := ofReal_ne_zero.mpr hb.ne'
  have hsubst :
      (∫ t : ℝ, g (b * t + a)) = (b : ℂ)⁻¹ * ∫ t : ℝ, g t := by
    rw [Measure.integral_comp_mul_left (g := fun x => g (x + a)) b,
      abs_of_pos (inv_pos.mpr hb), integral_add_right_eq_self g a, real_smul, ofReal_inv]
  have hpoint (t : ℝ) : kernel t * riemannZeta (line a b t) = (b : ℂ) ^ 2 * g (b * t + a) := by
    have hpos : (↑(1 + t ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
    have hsub : (b * t + a - a) ^ 2 + b ^ 2 = b ^ 2 * (1 + t ^ 2) := by ring
    unfold g kernel line
    rw [hsub, ofReal_inv, ofReal_mul, ofReal_pow, add_comm (b * t) a]
    field_simp
  have h := weighted_zeta a b hb.le
  simp_rw [hpoint, integral_const_mul, hsubst] at h
  rw [show (b : ℂ) ^ 2 * ((b : ℂ)⁻¹ * ∫ t : ℝ, g t) = (b : ℂ) * ∫ t : ℝ, g t by field_simp] at h
  change (∫ t : ℝ, g t) = _
  rw [ofReal_div, div_eq_mul_inv]
  apply (mul_left_cancel₀ hbC)
  rw [h]
  field_simp

end OMA.X_mo_314144


open OMA.X_mo_314144 in
theorem OMA.solution : type_of% @OMA.S_mo_314144.main := by
  intro a b hb
  have h := integral_zeta a |b| (abs_pos.mpr hb)
  rw [sq_abs] at h
  exact h
