import OMAStatements.S_mo_414667

namespace OMA.S_mo_414667

open MeasureTheory Set
open scoped ContDiff ENNReal Function

private theorem integrableDerivative {g : Plane → ℝ} (hg : ContDiff ℝ 1 g)
    (hgC : HasCompactSupport g) (v : Plane) :
    Integrable (fun x => fderiv ℝ g x v) :=
  (hg.continuous_fderiv (by norm_num)).clm_apply continuous_const
    |>.integrable_of_hasCompactSupport (hgC.fderiv_apply ℝ v)

private theorem smoothW11Component {g : Plane → ℝ} (hg : ContDiff ℝ 1 g)
    (hgC : HasCompactSupport g) :
    Integrable g ∧ ∀ j, ∃ h : Plane → ℝ, Integrable h ∧ HasWeakPartial g h j := by
  refine ⟨hg.continuous.integrable_of_hasCompactSupport hgC, fun j => ?_⟩
  refine ⟨_, integrableDerivative hg hgC (axis j), ?_⟩
  intro φ hφ hφC
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hg' := hg.continuous_fderiv (by norm_num)
  have hφ' := hφ₁.continuous_fderiv (by norm_num)
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((hg'.clm_apply continuous_const).mul hφ.continuous)
      |>.integrable_of_hasCompactSupport (hgC.fderiv_apply ℝ _).mul_right
  · exact (hg.continuous.mul (hφ'.clm_apply continuous_const))
      |>.integrable_of_hasCompactSupport hgC.mul_right
  · exact (hg.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hgC.mul_right
  · exact fun x _ => hg.differentiable (by simp) x
  · exact fun x _ => hφ₁.differentiable (by simp) x

private noncomputable def intervalBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

private noncomputable def bump (x : Plane) : ℝ :=
  intervalBump x.1 * intervalBump x.2

private noncomputable def force (x : Plane) (j : Fin 2) : ℝ :=
  if j = 0 then bump x else 0

private def supportBox : Set Plane := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

private theorem supportBox_compact : IsCompact supportBox :=
  isCompact_Icc.prod isCompact_Icc

private theorem bump_nonneg (x : Plane) : 0 ≤ bump x :=
  mul_nonneg intervalBump.nonneg intervalBump.nonneg

private theorem intervalBump_zero {t : ℝ} (ht : t ∉ Icc (-1 : ℝ) 1) :
    intervalBump t = 0 := by
  apply intervalBump.zero_of_le_dist
  change 1 ≤ dist t 0
  rw [Real.dist_eq, sub_zero]
  by_contra! habs
  exact ht ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2.le⟩

private theorem bump_zero {y : Plane} (hy : y ∉ supportBox) : bump y = 0 := by
  by_cases h₁ : y.1 ∈ Icc (-1 : ℝ) 1
  · have h₂ : y.2 ∉ Icc (-1 : ℝ) 1 := fun h₂ => hy ⟨h₁, h₂⟩
    simp [bump, intervalBump_zero h₂]
  · simp [bump, intervalBump_zero h₁]

private theorem bump_smooth : ContDiff ℝ 1 bump :=
  (intervalBump.contDiff.comp contDiff_fst).mul
    (intervalBump.contDiff.comp contDiff_snd)

private theorem bump_compact : HasCompactSupport bump := by
  refine HasCompactSupport.of_support_subset_isCompact supportBox_compact ?_
  intro x hx
  by_contra he
  exact hx (bump_zero he)

private theorem force_W11 : InW11 force := by
  intro j
  by_cases hj : j = 0
  · simpa [force, hj] using smoothW11Component bump_smooth bump_compact
  · simpa [force, hj] using
      smoothW11Component (g := fun _ : Plane => (0 : ℝ)) contDiff_const
        HasCompactSupport.zero

private theorem bump_mass_pos : 0 < ∫ y, bump y := by
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := (0 : Plane)) bump_smooth.continuous bump_compact bump_nonneg
  have hone : intervalBump 0 = 1 :=
    intervalBump.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num [intervalBump]))
  simp [bump, hone]

private theorem pressure_force (x : Plane) :
    pressure force x =
      (∫ y, ((x.1 - y.1) / ((x.1 - y.1)^2 + (x.2 - y.2)^2)) * bump y) /
        (2 * Real.pi) := by
  simp [pressure, coord, radiusSq, force]

private theorem pressure_integrand_integrable {x : Plane} (hx : 1 < x.1) :
    Integrable
      (fun y : Plane => ((x.1 - y.1) / ((x.1 - y.1)^2 + (x.2 - y.2)^2)) * bump y) := by
  rw [← integrableOn_iff_integrable_of_support_subset (s := supportBox) (by
    intro y hy
    by_contra he
    exact hy (by simp [bump_zero he]))]
  apply ContinuousOn.integrableOn_compact supportBox_compact
  refine (ContinuousOn.div (by fun_prop) (by fun_prop) ?_).mul
    bump_smooth.continuous.continuousOn
  intro y hy
  have hy₁ := hy.1.2
  have hpos : 0 < x.1 - y.1 := by linarith
  exact ne_of_gt (add_pos_of_pos_of_nonneg (pow_pos hpos 2) (sq_nonneg _))

private theorem kernel_lower_bound {R : ℝ} (hR : 2 ≤ R) {x y : Plane}
    (hx₁ : R ≤ x.1) (hx₂ : x.1 ≤ 2 * R) (hx₃ : 0 ≤ x.2)
    (hx₄ : x.2 ≤ R) (hy : y ∈ supportBox) :
    1 / (32 * R) ≤ (x.1 - y.1) / ((x.1 - y.1)^2 + (x.2 - y.2)^2) := by
  obtain ⟨⟨hy₁, hy₂⟩, ⟨hy₃, hy₄⟩⟩ := hy
  have hdxlo : R / 2 ≤ x.1 - y.1 := by linarith
  have hdxpos : 0 < x.1 - y.1 := by linarith
  have hdxhi : x.1 - y.1 ≤ 3 * R := by linarith
  have hdyabs : |x.2 - y.2| ≤ 2 * R := abs_le.mpr ⟨by linarith, by linarith⟩
  have hdpos : 0 < (x.1 - y.1)^2 + (x.2 - y.2)^2 := by positivity
  have hxsq : (x.1 - y.1)^2 ≤ (3 * R)^2 :=
    pow_le_pow_left₀ hdxpos.le hdxhi _
  have hysq : (x.2 - y.2)^2 ≤ (2 * R)^2 := by
    rw [← sq_abs (x.2 - y.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdyabs _
  apply (div_le_div_iff₀ (by positivity) hdpos).2
  nlinarith [mul_le_mul_of_nonneg_right hdxlo (show 0 ≤ 32 * R by positivity),
    sq_nonneg R]

private noncomputable def tailConstant : ℝ :=
  (∫ y, bump y) / (64 * Real.pi)

private theorem tailConstant_pos : 0 < tailConstant :=
  div_pos bump_mass_pos (by positivity)

private theorem pressure_lower_bound {R : ℝ} (hR : 2 ≤ R) {x : Plane}
    (hx₁ : R ≤ x.1) (hx₂ : x.1 ≤ 2 * R) (hx₃ : 0 ≤ x.2) (hx₄ : x.2 ≤ R) :
    tailConstant / R ≤ pressure force x := by
  have h := integral_mono
    ((bump_smooth.continuous.integrable_of_hasCompactSupport bump_compact).const_mul
      (1 / (32 * R)))
    (pressure_integrand_integrable (x := x) (by linarith))
    (fun y => by
      by_cases hy : y ∈ supportBox
      · exact mul_le_mul_of_nonneg_right
          (kernel_lower_bound hR hx₁ hx₂ hx₃ hx₄ hy) (bump_nonneg y)
      · simp [bump_zero hy])
  rw [integral_const_mul] at h
  have he : tailConstant / R = (1 / (32 * R) * (∫ y, bump y)) / (2 * Real.pi) := by
    unfold tailConstant
    have hRn : R ≠ 0 := by linarith
    field_simp
    ring
  rw [pressure_force, he]
  exact div_le_div_of_nonneg_right h (by positivity)

private def scale (n : ℕ) : ℝ := 2 ^ (n + 1)

private theorem scale_ge_two (n : ℕ) : 2 ≤ scale n := by
  simpa only [scale, pow_one] using
    (pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (Nat.le_add_left 1 n))

private theorem scale_mono : Monotone scale :=
  fun _ _ h => pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right h 1)

private theorem scale_succ (n : ℕ) : scale (n + 1) = 2 * scale n := by
  simp [scale, pow_succ, mul_comm]

private def tailBox (n : ℕ) : Set Plane :=
  Ico (scale n) (2 * scale n) ×ˢ Ico 0 (scale n)

private theorem tailBox_measurable (n : ℕ) : MeasurableSet (tailBox n) :=
  measurableSet_Ico.prod measurableSet_Ico

private theorem tailBox_disjoint : Pairwise (Disjoint on tailBox) := by
  refine Pairwise.of_lt ?_
  intro i j hij
  refine Set.disjoint_left.2 ?_
  intro x hi hj
  have h₁ := hi.1.2
  have h₂ := hj.1.1
  have hh := scale_mono (show i + 1 ≤ j by omega)
  rw [scale_succ] at hh
  exact (not_lt_of_ge (hh.trans h₂)) h₁

private theorem tailBox_volume (n : ℕ) :
    volume (tailBox n) = ENNReal.ofReal (scale n) * ENNReal.ofReal (scale n) := by
  change (volume.prod volume) (tailBox n) = _
  rw [tailBox, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, sub_zero]
  congr 2
  ring

private theorem tailBox_square_integral (n : ℕ) :
    ENNReal.ofReal (tailConstant ^ 2) ≤ ∫⁻ x in tailBox n,
      ENNReal.ofReal (pressure force x ^ 2) := by
  have hR : 0 < scale n := by linarith [scale_ge_two n]
  calc
    _ = ∫⁻ _ in tailBox n, ENNReal.ofReal ((tailConstant / scale n)^2) := by
      rw [setLIntegral_const, tailBox_volume,
        ← ENNReal.ofReal_mul hR.le, ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      field_simp
    _ ≤ _ := by
      refine setLIntegral_mono' (tailBox_measurable n) ?_
      intro x hx
      have hlo := pressure_lower_bound (scale_ge_two n) hx.1.1 hx.1.2.le hx.2.1 hx.2.2.le
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (div_nonneg tailConstant_pos.le hR.le) hlo _)

private theorem pressure_not_L2 : ¬ MemLp (pressure force) 2 volume := by
  intro hp
  have hfinite := (hasFiniteIntegral_iff_ofReal (μ := (volume : Measure Plane))
    (ae_of_all _ (fun x : Plane => sq_nonneg (pressure force x)))).1 hp.integrable_sq.hasFiniteIntegral
  have hinf : (∞ : ℝ≥0∞) ≤ ∫⁻ x : Plane, ENNReal.ofReal (pressure force x ^ 2) := calc
    _ = ∑' _ : ℕ, ENNReal.ofReal (tailConstant ^ 2) :=
      (ENNReal.tsum_const_eq_top_of_ne_zero
        (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos tailConstant_pos _)))).symm
    _ ≤ ∑' n, ∫⁻ x in tailBox n, ENNReal.ofReal (pressure force x ^ 2) :=
      ENNReal.tsum_le_tsum tailBox_square_integral
    _ = ∫⁻ x in ⋃ n, tailBox n, ENNReal.ofReal (pressure force x ^ 2) :=
      (lintegral_iUnion tailBox_measurable tailBox_disjoint _).symm
    _ ≤ _ := setLIntegral_le_lintegral _ _
  exact (not_lt_of_ge hinf) hfinite

end OMA.S_mo_414667

open OMA.S_mo_414667

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414667.main) := by
  intro h
  exact pressure_not_L2 (h force force_W11).1
