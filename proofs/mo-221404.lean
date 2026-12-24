import OMAStatements.S_mo_221404

/-!
Morrey estimates adapted from PDEAtlas, copyright 2026 PDEAtlas Team.
Released under the Apache License, Version 2.0.
http://www.apache.org/licenses/LICENSE-2.0
https://github.com/lean-dojo/PDEAtlas/tree/0450924c3fe32f7813eaed2f064f76f6e6174ee8/PDE/Spaces/Sobolev/Inequalities/Morrey
The estimates were adapted for the pinned Mathlib and combined with the local compactness proof.
-/

noncomputable section

namespace OMA.S_mo_221404

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

open scoped ENNReal

/-- The Morrey Hölder exponent `1 - n / p`. With Mathlib's convention
`ENNReal.toReal ∞ = 0`, this gives exponent `1` at `p = ∞`. The definition
is total, but its analytic use is restricted by hypotheses such as `n < p`. -/
def morreyExponent (n : ℕ) (p : ℝ≥0∞) : ℝ :=
  1 - (n : ℝ) / p.toReal

/-- At `p = ∞` the Morrey exponent is `1`, the Lipschitz exponent. -/
@[simp]
theorem morreyExponent_top (n : ℕ) :
    morreyExponent n ∞ = 1 := by
  simp [morreyExponent]

/-- At `p = 0` the totalized formula also returns `1`; this value has no analytic meaning and
only exists because `ENNReal.toReal 0 = 0` and division by zero is `0`. -/
@[simp]
theorem morreyExponent_zero (n : ℕ) :
    morreyExponent n 0 = 1 := by
  simp [morreyExponent]

/-- For real `p ≥ 0`, `morreyExponent n (ENNReal.ofReal p)` is the real number `1 - n / p`. -/
theorem morreyExponent_ofReal (n : ℕ) {p : ℝ} (hp : 0 ≤ p) :
    morreyExponent n (ENNReal.ofReal p) = 1 - (n : ℝ) / p := by
  simp [morreyExponent, ENNReal.toReal_ofReal hp]

/-- If `0 < n` and `n < p` (including `p = ∞`), the Morrey exponent is positive. -/
theorem morreyExponent_pos {n : ℕ} {p : ℝ≥0∞}
    (hn : 0 < n) (hp : (n : ℝ≥0∞) < p) :
    0 < morreyExponent n p := by
  by_cases hpTop : p = ∞
  · simp [hpTop]
  · have hpReal : (n : ℝ) < p.toReal := by
      simpa using ENNReal.toReal_strict_mono hpTop hp
    have hpReal0 : 0 < p.toReal :=
      (Nat.cast_pos.mpr hn).trans hpReal
    simp only [morreyExponent]
    exact sub_pos.mpr ((div_lt_one hpReal0).2 hpReal)

/-- In one dimension the Morrey exponent `1 - 1/p` is positive for every `p > 1`. -/
theorem morreyExponent_one_pos {p : ℝ≥0∞} (hp : (1 : ℝ≥0∞) < p) :
    0 < morreyExponent 1 p := by
  apply morreyExponent_pos Nat.zero_lt_one
  simpa using hp

/-- The real-exponent form of `morreyExponent_pos`: if `0 < n` and `n < p` for real `p`, then
`1 - n / p > 0`. -/
theorem morreyExponent_ofReal_pos {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : (n : ℝ) < p) :
    0 < morreyExponent n (ENNReal.ofReal p) := by
  have hp0 : 0 < p := lt_trans (Nat.cast_pos.mpr hn) hp
  rw [morreyExponent_ofReal n hp0.le]
  exact sub_pos.mpr (div_lt_one hp0 |>.2 hp)

open MeasureTheory Set
open scoped ENNReal

section MultidimensionalFinite

variable {n : ℕ}

/-- The singular kernel `|z - x|^(1-n)` occurring in Evans's proof of Morrey's
inequality (§5.6.2, proof of Theorem 4).  The value at `z = x` is immaterial for Lebesgue
integration. -/
def morreyKernel (x z : (Euc n)) : ℝ≥0∞ :=
  ‖z - x‖ₑ ^ (1 - (n : ℝ))

/-- Polar coordinates for a nonnegative measurable integrand on a Euclidean ball.

The radial measure `volumeIoiPow (n - 1)` already contains the Jacobian
`r^(n-1)`.  Keeping it packaged at this stage makes the later Tonelli argument
considerably cleaner. -/
private theorem lintegral_ball_eq_lintegral_sphere_prod
    (hn : 0 < n) {h : (Euc n) → ℝ≥0∞} (S : ℝ) :
    (∫⁻ z in Metric.ball (0 : (Euc n)) S, h z) =
      ∫⁻ q : Metric.sphere (0 : (Euc n)) 1 × Set.Ioi (0 : ℝ),
        (Metric.ball (0 : (Euc n)) S).indicator h
            ((q.2 : ℝ) • (q.1 : (Euc n)))
          ∂(volume.toSphere.prod (Measure.volumeIoiPow (n - 1))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← lintegral_indicator measurableSet_ball,
    ← restrict_compl_singleton (μ := (volume : Measure ((Euc n)))) 0,
    ← lintegral_subtype_comap (measurableSet_singleton (0 : (Euc n))).compl]
  let e := homeomorphUnitSphereProd ((Euc n))
  have hpolar := MeasurePreserving.lintegral_comp_emb
    ((volume : Measure ((Euc n))).measurePreserving_homeomorphUnitSphereProd)
    e.measurableEmbedding
    (fun q ↦ (Metric.ball (0 : (Euc n)) S).indicator h
      (((e.symm q : ↥((Set.singleton (0 : (Euc n)))ᶜ)) : (Euc n))))
  simpa [e, homeomorphUnitSphereProd_symm_apply_coe] using hpolar

/-- Translating a lower integral over `B(x, S)` to the centered ball `B(0, S)`. -/
private theorem setLIntegral_ball_eq_ball_zero (x : (Euc n)) (S : ℝ) (f : (Euc n) → ℝ≥0∞) :
    ∫⁻ y in Metric.ball x S, f y = ∫⁻ w in Metric.ball (0 : (Euc n)) S, f (x + w) := by
  have h := (measurePreserving_add_left volume x).setLIntegral_comp_preimage_emb
    (measurableEmbedding_addLeft x) f (Metric.ball x S)
  rw [preimage_add_ball, sub_self] at h
  exact h.symm

/-- A nonnegative multiple of a unit vector has norm the multiple. -/
private theorem norm_smul_sphere (θ : Metric.sphere (0 : (Euc n)) 1) {r : ℝ} (hr : 0 ≤ r) :
    ‖r • (θ : (Euc n))‖ = r := by
  simp [norm_smul, abs_of_nonneg hr]

private theorem smul_sphere_mem_ball_iff (θ : Metric.sphere (0 : (Euc n)) 1) {r : ℝ} (hr : 0 ≤ r)
    (S : ℝ) : r • (θ : (Euc n)) ∈ Metric.ball (0 : (Euc n)) S ↔ r < S := by
  rw [mem_ball_zero_iff, norm_smul_sphere θ hr]

/-- Fundamental-theorem-of-calculus estimate along a unit-speed radial ray: the pointwise input
in Evans's segment-averaging proof. -/
private theorem enorm_sub_le_lintegral_fderiv_ray
    (u : (Euc n) → ℝ) (hu : ContDiff ℝ 1 u) (x : (Euc n))
    (θ : Metric.sphere (0 : (Euc n)) 1) (r : ℝ) (hr : 0 ≤ r) :
    ‖u (x + r • (θ : (Euc n))) - u x‖ₑ ≤
      ∫⁻ s in Set.Icc (0 : ℝ) r,
        ‖fderiv ℝ u (x + s • (θ : (Euc n)))‖ₑ := by
  have hderiv (s : ℝ) : deriv (fun t : ℝ ↦ u (x + t • (θ : (Euc n)))) s =
      fderiv ℝ u (x + s • (θ : (Euc n))) θ := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (θ : (Euc n))) (θ : (Euc n)) s := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id s).smul_const (θ : (Euc n))).const_add x
    exact ((hu.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt s hline).deriv
  have hv : ContDiff ℝ 1 fun t : ℝ ↦ u (x + t • (θ : (Euc n))) :=
    hu.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have h := enorm_sub_le_lintegral_deriv_of_contDiffOn_Icc hv.contDiffOn hr
  simp only [zero_smul, add_zero, hderiv] at h
  exact h.trans <| lintegral_mono fun s ↦
    by
      have hθ' : ‖(θ : Euc n)‖ = 1 := norm_eq_of_mem_sphere θ
      rw [← ofReal_norm, ← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      simpa only [hθ', mul_one] using
        (fderiv ℝ u (x + s • (θ : Euc n))).le_opNorm (θ : Euc n)

/-- Average radial oscillation over a centered ball, before identifying the
unweighted radial integral with the Riesz potential.

The factor `S^n / n` is exact: it is the mass of `(0,S)` for the polar radial
measure `r^(n-1) dr`. -/
private theorem lintegral_enorm_sub_center_le_radial_fderiv
    (u : (Euc n) → ℝ) (hu : ContDiff ℝ 1 u) (hn : 0 < n)
    (x : (Euc n)) {S : ℝ} (hS : 0 < S) :
    (∫⁻ y in Metric.ball x S, ‖u y - u x‖ₑ) ≤
      ENNReal.ofReal (S ^ n / n) *
        ∫⁻ θ : Metric.sphere (0 : (Euc n)) 1,
          ∫⁻ s in Set.Ioo (0 : ℝ) S,
            ‖fderiv ℝ u (x + s • (θ : (Euc n)))‖ₑ
              ∂volume ∂volume.toSphere := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let Sr : Set.Ioi (0 : ℝ) := ⟨S, hS⟩
  have hradialMeas : Measurable fun θ : Metric.sphere (0 : (Euc n)) 1 ↦
      ∫⁻ s in Set.Ioo (0 : ℝ) S, ‖fderiv ℝ u (x + s • (θ : (Euc n)))‖ₑ ∂volume :=
    Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ioo (0 : ℝ) S))
      (f := fun q : Metric.sphere (0 : (Euc n)) 1 × ℝ ↦ ‖fderiv ℝ u (x + q.2 • (q.1 : (Euc n)))‖ₑ)
      ((hu.continuous_fderiv one_ne_zero).comp (by fun_prop)).enorm.measurable
  have hmass : Measure.volumeIoiPow (n - 1) (Set.Iio Sr) = ENNReal.ofReal (S ^ n / n) := by
    rw [Measure.volumeIoiPow_apply_Iio, ← Nat.cast_add_one, Nat.sub_add_cancel hn]
  rw [setLIntegral_ball_eq_ball_zero, lintegral_ball_eq_lintegral_sphere_prod hn S, lintegral_prod]
  swap
  · exact ((((hu.continuous.comp (by fun_prop)).sub continuous_const).enorm.measurable
      |>.indicator measurableSet_ball).comp (by fun_prop)).aemeasurable
  calc _ ≤ ∫⁻ θ : Metric.sphere (0 : (Euc n)) 1, ∫⁻ r : Set.Ioi (0 : ℝ),
          (Set.Iio Sr).indicator (fun _ ↦
            ∫⁻ s in Set.Ioo (0 : ℝ) S, ‖fderiv ℝ u (x + s • (θ : (Euc n)))‖ₑ ∂volume) r
          ∂Measure.volumeIoiPow (n - 1) ∂volume.toSphere := by
        refine lintegral_mono fun θ ↦ lintegral_mono fun r ↦ ?_
        by_cases hrS : (r : ℝ) < S
        · rw [Set.indicator_of_mem ((smul_sphere_mem_ball_iff θ r.2.le S).2 hrS),
            Set.indicator_of_mem (show r ∈ Set.Iio Sr from hrS), restrict_Ioo_eq_restrict_Icc]
          exact (enorm_sub_le_lintegral_fderiv_ray u hu x θ r r.2.le).trans
            (lintegral_mono_set (Set.Icc_subset_Icc_right hrS.le))
        · rw [Set.indicator_of_notMem (mt (smul_sphere_mem_ball_iff θ r.2.le S).1 hrS)]
          exact zero_le
    _ = _ := by
        simp_rw [lintegral_indicator_const measurableSet_Iio, hmass]
        rw [lintegral_mul_const _ hradialMeas, mul_comm]

/-- Along a positive unit-speed ray, the Morrey kernel is exactly
`r^(1-n)`. -/
private theorem morreyKernel_zero_smul_sphere
    (θ : Metric.sphere (0 : (Euc n)) 1) {r : ℝ} (hr : 0 < r) :
    morreyKernel (0 : (Euc n)) (r • (θ : (Euc n))) =
      ENNReal.ofReal r ^ (1 - (n : ℝ)) := by
  rw [morreyKernel, sub_zero, ← ofReal_norm, norm_smul_sphere θ hr.le]

/-- Cancellation of the polar Jacobian against the Morrey kernel.

This is the exact identity
`r^(n-1) * r^(1-n) = 1` on the positive radial half-line. -/
private theorem lintegral_volumeIoiPow_mul_morreyKernel_ray
    (hn : 0 < n) (θ : Metric.sphere (0 : (Euc n)) 1)
    {G : ℝ → ℝ≥0∞} (hG : Measurable G) (S : ℝ) :
    (∫⁻ r : Set.Ioi (0 : ℝ),
        (Metric.ball (0 : (Euc n)) S).indicator
          (fun w ↦ G ‖w‖ * morreyKernel (0 : (Euc n)) w)
          ((r : ℝ) • (θ : (Euc n)))
          ∂Measure.volumeIoiPow (n - 1)) =
      ∫⁻ r in Set.Ioo (0 : ℝ) S, G r ∂volume := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hK : Measurable fun w : (Euc n) ↦ G ‖w‖ * morreyKernel (0 : (Euc n)) w :=
    (hG.comp continuous_norm.measurable).mul
      (ENNReal.continuous_rpow_const.comp (continuous_id.sub continuous_const).enorm).measurable
  have hexponent : (((n - 1 : ℕ) : ℝ) + (1 - (n : ℝ))) = 0 := by
    rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn.ne')]
    ring
  rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul]
  rotate_left
  · exact (measurable_subtype_coe.pow_const _).ennreal_ofReal
  · exact (hK.indicator measurableSet_ball).comp (by fun_prop)
  let H : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (s ^ (n - 1)) *
    (Metric.ball (0 : (Euc n)) S).indicator (fun w ↦ G ‖w‖ * morreyKernel (0 : (Euc n)) w)
      (s • (θ : (Euc n)))
  change (∫⁻ r : Set.Ioi (0 : ℝ), H r ∂Measure.comap Subtype.val volume) = _
  rw [lintegral_subtype_comap measurableSet_Ioi H, ← lintegral_indicator measurableSet_Ioi,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun r ↦ ?_
  rcases le_or_gt r 0 with hr | hr
  · rw [Set.indicator_of_notMem (show r ∉ Set.Ioi (0 : ℝ) from not_lt.2 hr),
      Set.indicator_of_notMem (show r ∉ Set.Ioo (0 : ℝ) S from fun h ↦ hr.not_gt h.1)]
  rw [Set.indicator_of_mem (show r ∈ Set.Ioi (0 : ℝ) from hr)]
  by_cases hrS : r < S
  · rw [Set.indicator_of_mem (show r ∈ Set.Ioo (0 : ℝ) S from ⟨hr, hrS⟩)]
    simp only [H, Set.indicator_of_mem ((smul_sphere_mem_ball_iff θ hr.le S).2 hrS),
      norm_smul_sphere θ hr.le, morreyKernel_zero_smul_sphere θ hr, ENNReal.ofReal_pow hr.le]
    rw [← ENNReal.rpow_natCast, mul_left_comm, ← ENNReal.rpow_add _ _
      (ENNReal.ofReal_ne_zero_iff.mpr hr) ENNReal.ofReal_ne_top, hexponent, ENNReal.rpow_zero,
      mul_one]
  · rw [Set.indicator_of_notMem (show r ∉ Set.Ioo (0 : ℝ) S from fun h ↦ hrS h.2)]
    simp only [H, Set.indicator_of_notMem (mt (smul_sphere_mem_ball_iff θ hr.le S).1 hrS),
      mul_zero]

/-- The unweighted radial derivative integral is exactly the Riesz potential
over the corresponding centered ball. -/
private theorem lintegral_sphere_radial_fderiv_eq_morreyPotential
    (u : (Euc n) → ℝ) (hu : ContDiff ℝ 1 u) (hn : 0 < n)
    (x : (Euc n)) (S : ℝ) :
    (∫⁻ θ : Metric.sphere (0 : (Euc n)) 1,
        ∫⁻ s in Set.Ioo (0 : ℝ) S,
          ‖fderiv ℝ u (x + s • (θ : (Euc n)))‖ₑ
            ∂volume ∂volume.toSphere) =
      ∫⁻ z in Metric.ball x S,
        ‖fderiv ℝ u z‖ₑ * morreyKernel x z := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hDu := (hu.continuous_fderiv one_ne_zero).enorm
  have hkernel (w : (Euc n)) : morreyKernel x (x + w) = morreyKernel (0 : (Euc n)) w := by
    rw [morreyKernel, morreyKernel, add_sub_cancel_left, sub_zero]
  simp_rw [setLIntegral_ball_eq_ball_zero x S, hkernel]
  rw [lintegral_ball_eq_lintegral_sphere_prod hn S, lintegral_prod]
  swap
  · exact ((((hDu.comp (by fun_prop)).measurable.mul (ENNReal.continuous_rpow_const.comp
      (continuous_id.sub continuous_const).enorm).measurable).indicator measurableSet_ball).comp
      (by fun_prop)).aemeasurable
  refine lintegral_congr fun θ ↦ ?_
  rw [← lintegral_volumeIoiPow_mul_morreyKernel_ray hn θ
    (G := fun r ↦ ‖fderiv ℝ u (x + r • (θ : (Euc n)))‖ₑ) (hDu.comp (by fun_prop)).measurable S]
  refine lintegral_congr fun r ↦ ?_
  by_cases hrS : (r : ℝ) • (θ : (Euc n)) ∈ Metric.ball (0 : (Euc n)) S
  · simp only [Set.indicator_of_mem hrS, norm_smul_sphere θ r.2.le]
  · simp only [Set.indicator_of_notMem hrS]

/-- Centered-ball oscillation estimate in Riesz-potential form. -/
theorem lintegral_enorm_sub_center_le_morreyPotential
    (u : (Euc n) → ℝ) (hu : ContDiff ℝ 1 u)
    (x : (Euc n)) {S : ℝ} (hS : 0 < S) :
    (∫⁻ y in Metric.ball x S, ‖u y - u x‖ₑ) ≤
      ENNReal.ofReal (S ^ n / n) *
        ∫⁻ z in Metric.ball x S,
          ‖fderiv ℝ u z‖ₑ * morreyKernel x z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hpt (y : (Euc 0)) : y = x := by ext i; exact i.elim0
    calc (∫⁻ y in Metric.ball x S, ‖u y - u x‖ₑ) = ∫⁻ _ in Metric.ball x S, 0 :=
          lintegral_congr fun y ↦ by rw [hpt y, sub_self, enorm_zero]
      _ = 0 := lintegral_zero
      _ ≤ _ := zero_le
  exact lintegral_sphere_radial_fderiv_eq_morreyPotential u hu hn x S ▸
    lintegral_enorm_sub_center_le_radial_fderiv u hu hn x hS

/-- A point differs from the integral average over a positive-radius ball by
at most the normalized average of its pointwise oscillation. -/
private theorem enorm_sub_ballAverage_le_normalized_lintegral
    (u : (Euc n) → ℝ) (hu : ContDiff ℝ 1 u)
    (c x : (Euc n)) {R : ℝ} (hR : 0 < R) :
    ‖u x - (⨍ z in Metric.ball c R, u z ∂volume)‖ₑ ≤
      ENNReal.ofReal (volume.real (Metric.ball c R))⁻¹ *
        ∫⁻ y in Metric.ball c R, ‖u y - u x‖ₑ := by
  have hvolumePos : 0 < volume.real (Metric.ball c R) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume c hR).ne' measure_ball_lt_top.ne
  have huIntegrable : IntegrableOn u (Metric.ball c R) volume :=
    (hu.continuous.continuousOn.integrableOn_compact (ProperSpace.isCompact_closedBall c R))
      |>.mono_set Metric.ball_subset_closedBall
  have hidentity : u x - (⨍ z in Metric.ball c R, u z ∂volume) =
      (volume.real (Metric.ball c R))⁻¹ * ∫ y in Metric.ball c R, (u x - u y) := by
    have hc : IntegrableOn (fun _ : Euc n ↦ u x) (Metric.ball c R) volume :=
      integrableOn_const (hC := enorm_ne_top) (hs := measure_ball_lt_top.ne)
    rw [integral_sub hc huIntegrable, MeasureTheory.setAverage_eq]
    simp only [smul_eq_mul, integral_const, measureReal_restrict_apply_univ]
    field_simp
  rw [hidentity, enorm_mul, Real.enorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hvolumePos)]
  simp_rw [enorm_sub_rev (u _) (u x)]
  gcongr
  exact enorm_integral_le_lintegral_enorm _

/-- Explicit constant in the enlarged-ball point-to-average estimate.

The factor `2^n` comes from the geometric inclusion
`B(c,R) ⊆ B(x,2R)` when `x ∈ B̄(c,R)`. -/
def morreyBallAverageConstant (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal
    (2 ^ n /
      ((n : ℝ) * volume.real (Metric.ball (0 : (Euc n)) 1)))

/-- **Point-to-ball-average estimate** on the enlarged ball `B(x, 2R)`.

For `x ∈ B̄(c,R)`, enlarge `B(c,R)` to `B(x,2R)`, average the
line-segment fundamental theorem in polar coordinates, and cancel the polar
Jacobian against the Riesz kernel.  The result is

`|u(x)-u_{B(c,R)}| ≤ Aₙ ∫_{B(x,2R)} |Du(z)| |z-x|^(1-n) dz`,

where `Aₙ = 2^n / (n |B(0,1)|)`.

The enlarged-ball form suffices for Morrey's inequality and leaves no
geometric hypothesis in the final theorem, with an explicit
dimension-dependent factor in the constant. -/
theorem enorm_sub_ballAverage_le_morreyPotential
    (u : (Euc n) → ℝ) (hu : ContDiff ℝ 1 u) (hn : 0 < n)
    {c x : (Euc n)} {R : ℝ} (hR : 0 < R)
    (hx : x ∈ Metric.closedBall c R) :
    ‖u x - (⨍ z in Metric.ball c R, u z ∂volume)‖ₑ ≤
      morreyBallAverageConstant n *
        ∫⁻ z in Metric.ball x (2 * R),
          ‖fderiv ℝ u z‖ₑ * morreyKernel x z := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hsubset : Metric.ball c R ⊆ Metric.ball x (2 * R) :=
    Metric.ball_subset_ball' (by linarith [dist_comm c x, Metric.mem_closedBall.1 hx])
  have hvolumePos : 0 < volume.real (Metric.ball c R) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume c hR).ne' measure_ball_lt_top.ne
  have hunitVolumePos : 0 < volume.real (Metric.ball (0 : (Euc n)) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_lt_top.ne
  have hvolume : volume.real (Metric.ball c R) =
      R ^ n * volume.real (Metric.ball (0 : (Euc n)) 1) := by
    rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball (volume : Measure ((Euc n))) c R]
    simpa using Measure.addHaar_real_closedBall (volume : Measure ((Euc n))) c hR.le
  have hcoefficient : ENNReal.ofReal (volume.real (Metric.ball c R))⁻¹ *
      ENNReal.ofReal ((2 * R) ^ n / n) = morreyBallAverageConstant n := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hvolumePos.le), morreyBallAverageConstant, hvolume,
      mul_pow]
    field_simp
  calc
    ‖u x - (⨍ z in Metric.ball c R, u z ∂volume)‖ₑ ≤
        ENNReal.ofReal (volume.real (Metric.ball c R))⁻¹ *
          ∫⁻ y in Metric.ball x (2 * R), ‖u y - u x‖ₑ :=
      (enorm_sub_ballAverage_le_normalized_lintegral u hu c x hR).trans
        (by gcongr)
    _ ≤ ENNReal.ofReal (volume.real (Metric.ball c R))⁻¹ *
        (ENNReal.ofReal ((2 * R) ^ n / n) *
          ∫⁻ z in Metric.ball x (2 * R), ‖fderiv ℝ u z‖ₑ * morreyKernel x z) := by
      gcongr
      exact lintegral_enorm_sub_center_le_morreyPotential u hu x (by positivity)
    _ = _ := by rw [← mul_assoc, hcoefficient]

/-- The same-ball point-to-average potential estimate.

For a point `x` in the closed ball `B̄(c,R)`, the oscillation from the ball average is controlled
by the Riesz potential of `|Du|` over `B(c,R)`.  This is the multidimensional segment-averaging
theorem in the proof of Evans §5.6.2, Theorem 4.

`enorm_sub_ballAverage_le_morreyPotential` proves the enlarged-ball form needed for Morrey's
inequality. The predicate records the same-ball estimate used by the conditional
theorems; the main theorem does not assume it, and the predicate alone does not encode Hölder
continuity. -/
def HasBallAveragePotentialBound (u : (Euc n) → ℝ) (A : ℝ≥0∞) : Prop :=
  ∀ ⦃c : (Euc n)⦄ ⦃R : ℝ⦄ ⦃x : (Euc n)⦄,
    0 < R → x ∈ Metric.closedBall c R →
      ‖u x - (⨍ z in Metric.ball c R, u z ∂volume)‖ₑ ≤
        A * ∫⁻ z in Metric.ball c R, ‖fderiv ℝ u z‖ₑ * morreyKernel x z

end MultidimensionalFinite

open MeasureTheory Set
open scoped ENNReal

section MultidimensionalFinite

variable {n : ℕ}

/-- The `L^q` estimate for the singular kernel on a ball that is used in Evans §5.6.2.

If `p` and `q` are Hölder conjugates and `p > n`, polar integration gives this property with a
constant depending only on `n` and `p`.  The theorem
`hasMorreyKernelBound_of_holderConjugate` below proves it from the exact centered-ball integral. -/
def HasMorreyKernelBound (p q : ℝ) (K : ℝ≥0∞) : Prop :=
  ∀ ⦃c : (Euc n)⦄ ⦃R : ℝ⦄ ⦃x : (Euc n)⦄,
    0 < R → x ∈ Metric.closedBall c R →
      (∫⁻ z in Metric.ball c R, morreyKernel x z ^ q) ^ (1 / q) ≤
        K * ENNReal.ofReal R ^ morreyExponent n (ENNReal.ofReal p)

/-- Exact radial integral underlying the finite-exponent Morrey kernel estimate.

For `n > 0` and `(n - 1)q < n`, the singularity
`|z-x|^((1-n)q)` is locally integrable, and its integral over a ball centered at the
singularity is

`n |B(0,1)| S^(n-(n-1)q) / (n-(n-1)q)`.

This is the polar-integration calculation in Evans §5.6.2. -/
theorem integral_morreyKernelPower_ball
    (hn : 0 < n) {q S : ℝ} (hcritical : (n - 1 : ℝ) * q < n) (hS : 0 < S)
    (x : (Euc n)) :
    (∫ z : (Euc n),
        if ‖z - x‖ < S then ‖z - x‖ ^ ((1 - (n : ℝ)) * q) else 0) =
      (n : ℝ) * volume.real (Metric.ball (0 : (Euc n)) 1) /
          ((n : ℝ) - (n - 1 : ℝ) * q) *
        S ^ ((n : ℝ) - (n - 1 : ℝ) * q) := by
  let a : ℝ := (1 - (n : ℝ)) * q
  let F : ℝ → ℝ := fun r ↦ if r < S then r ^ a else 0
  have hexponent : -1 < (n - 1 : ℝ) + a := by
    dsimp [a]
    linarith
  have hdenom : 0 < (n : ℝ) - (n - 1 : ℝ) * q := by
    exact sub_pos.mpr hcritical
  have hradial :
      (∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * F r) =
        S ^ ((n : ℝ) - (n - 1 : ℝ) * q) /
          ((n : ℝ) - (n - 1 : ℝ) * q) := by
    calc
      (∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * F r) =
          ∫ r in (0 : ℝ)..S, r ^ ((n - 1 : ℝ) + a) := by
        rw [intervalIntegral.integral_of_le hS.le]
        rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
        rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
        apply integral_congr_ae
        have hSae : ∀ᵐ r : ℝ ∂volume, r ≠ S := by
          simpa using (Set.countable_singleton S).ae_notMem (volume : Measure ℝ)
        filter_upwards [hSae] with r hrS
        by_cases hr : 0 < r
        · by_cases hrSle : r ≤ S
          · have hrSlt : r < S := lt_of_le_of_ne hrSle hrS
            have hrpow :
                r ^ (n - 1) * r ^ a = r ^ ((n - 1 : ℝ) + a) := by
              calc
                r ^ (n - 1) * r ^ a =
                    r ^ ((n - 1 : ℕ) : ℝ) * r ^ a := by
                      rw [Real.rpow_natCast]
                _ = r ^ (((n - 1 : ℕ) : ℝ) + a) :=
                  (Real.rpow_add hr _ _).symm
                _ = r ^ ((n - 1 : ℝ) + a) := by
                  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn.ne')]
                  norm_num
            simp [F, Set.mem_Ioi, Set.mem_Ioc, hr, hrSle, hrSlt, hrpow]
          · have hrSlt : ¬r < S := not_lt.mpr (le_of_not_ge hrSle)
            simp [F, Set.mem_Ioi, Set.mem_Ioc, hr, hrSle, hrSlt]
        · simp [F, Set.mem_Ioi, Set.mem_Ioc, hr]
      _ = S ^ ((n : ℝ) - (n - 1 : ℝ) * q) /
          ((n : ℝ) - (n - 1 : ℝ) * q) := by
        rw [integral_rpow (Or.inl hexponent)]
        have hpower :
            (n - 1 : ℝ) + a + 1 = (n : ℝ) - (n - 1 : ℝ) * q := by
          dsimp [a]
          ring
        rw [hpower, Real.zero_rpow hdenom.ne']
        ring
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hpolar := MeasureTheory.integral_fun_norm_addHaar
    (volume : Measure ((Euc n))) F
  have hpolar' :
      (∫ z : (Euc n), F ‖z‖) =
        (n : ℝ) * volume.real (Metric.ball (0 : (Euc n)) 1) *
          (∫ r in Set.Ioi (0 : ℝ), r ^ (n - 1) * F r) := by
    simpa [nsmul_eq_mul, smul_eq_mul, mul_assoc] using hpolar
  let f : (Euc n) → ℝ := fun z ↦
    if ‖z‖ < S then ‖z‖ ^ ((1 - (n : ℝ)) * q) else 0
  calc
    (∫ z : (Euc n),
        if ‖z - x‖ < S then ‖z - x‖ ^ ((1 - (n : ℝ)) * q) else 0) =
        ∫ z : (Euc n), f (z - x) := by rfl
    _ = ∫ z : (Euc n), f z := integral_sub_right_eq_self f x
    _ = ∫ z : (Euc n), F ‖z‖ := by rfl
    _ = (n : ℝ) * volume.real (Metric.ball (0 : (Euc n)) 1) *
        (S ^ ((n : ℝ) - (n - 1 : ℝ) * q) /
          ((n : ℝ) - (n - 1 : ℝ) * q)) := by rw [hpolar', hradial]
    _ = (n : ℝ) * volume.real (Metric.ball (0 : (Euc n)) 1) /
          ((n : ℝ) - (n - 1 : ℝ) * q) *
        S ^ ((n : ℝ) - (n - 1 : ℝ) * q) := by ring

/-- The extended-nonnegative version of `integral_morreyKernelPower_ball`.
The point singularity is retained as `∞` by `morreyKernel`; it does not change
the integral because singletons have zero Lebesgue measure. -/
theorem lintegral_morreyKernel_rpow_ball_center
    (hn : 0 < n) {q S : ℝ}
    (hcritical : (n - 1 : ℝ) * q < n) (hS : 0 < S)
    (x : (Euc n)) :
    (∫⁻ z in Metric.ball x S, morreyKernel x z ^ q) =
      ENNReal.ofReal
        ((n : ℝ) * volume.real (Metric.ball (0 : (Euc n)) 1) /
            ((n : ℝ) - (n - 1 : ℝ) * q) *
          S ^ ((n : ℝ) - (n - 1 : ℝ) * q)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let g : (Euc n) → ℝ := fun z ↦
    if ‖z - x‖ < S then ‖z - x‖ ^ ((1 - (n : ℝ)) * q) else 0
  have heq :
      (∫ z : (Euc n), g z) =
        (n : ℝ) * volume.real (Metric.ball (0 : (Euc n)) 1) /
            ((n : ℝ) - (n - 1 : ℝ) * q) *
          S ^ ((n : ℝ) - (n - 1 : ℝ) * q) := by
    simpa [g] using integral_morreyKernelPower_ball hn hcritical hS x
  have hdenom : 0 < (n : ℝ) - (n - 1 : ℝ) * q :=
    sub_pos.mpr hcritical
  have hvolume : 0 < volume.real (Metric.ball (0 : (Euc n)) 1) := by
    simpa [MeasureTheory.Measure.real] using ENNReal.toReal_pos
      (Metric.measure_ball_pos volume (0 : (Euc n)) zero_lt_one).ne'
      (measure_ball_lt_top.ne : volume (Metric.ball (0 : (Euc n)) 1) ≠ ∞)
  have hright :
      0 < (n : ℝ) * volume.real (Metric.ball (0 : (Euc n)) 1) /
            ((n : ℝ) - (n - 1 : ℝ) * q) *
          S ^ ((n : ℝ) - (n - 1 : ℝ) * q) :=
    mul_pos (div_pos (mul_pos (Nat.cast_pos.mpr hn) hvolume) hdenom)
      (Real.rpow_pos_of_pos hS _)
  have hg : Integrable g := by
    by_contra hnot
    rw [integral_undef hnot] at heq
    linarith
  have hgNonneg : 0 ≤ᵐ[volume] g := by
    filter_upwards with z
    simp only [g]
    split_ifs
    · exact Real.rpow_nonneg (norm_nonneg _) _
    · exact le_rfl
  calc
    (∫⁻ z in Metric.ball x S, morreyKernel x z ^ q) =
        ∫⁻ z, ENNReal.ofReal (g z) := by
          rw [← lintegral_indicator measurableSet_ball]
          apply lintegral_congr_ae
          have hxAe : ∀ᵐ z : (Euc n) ∂volume, z ≠ x := by
            simpa using (Set.countable_singleton x).ae_notMem
              (volume : Measure ((Euc n)))
          filter_upwards [hxAe] with z hzx
          have hnorm : 0 < ‖z - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzx)
          by_cases hzBall : z ∈ Metric.ball x S
          · have hzS : ‖z - x‖ < S := by
              simpa [Metric.mem_ball, dist_eq_norm] using hzBall
            simp only [Set.indicator_of_mem hzBall, g, hzS, ite_true, morreyKernel]
            rw [← ENNReal.rpow_mul]
            rw [← ENNReal.ofReal_rpow_of_pos hnorm]
            simp [ofReal_norm]
          · have hzS : ¬‖z - x‖ < S := by
              simpa [Metric.mem_ball, dist_eq_norm] using hzBall
            simp [Set.indicator_of_notMem hzBall, g, hzS]
    _ = ENNReal.ofReal (∫ z : (Euc n), g z) :=
      (ofReal_integral_eq_lintegral_ofReal hg hgNonneg).symm
    _ = _ := by rw [heq]

/-- Exact constant for the `L^q` norm of the Morrey kernel on a ball
centered at its singularity. -/
def morreyCenteredKernelConstant (n : ℕ) (q : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal
      ((n : ℝ) * volume.real (Metric.ball (0 : (Euc n)) 1) /
        ((n : ℝ) - (n - 1 : ℝ) * q)) ^ (1 / q)

/-- Exact `L^q` norm of the Morrey kernel on a centered ball.

For Hölder-conjugate `p,q` with `p>n`, the radial exponent after integration is
`n-(n-1)q`, and division by `q` gives exactly `1-n/p`. -/
theorem lintegral_morreyKernel_rpow_ball_center_root
    (hn : 0 < n) {p q S : ℝ} (hp : (n : ℝ) < p)
    (hpq : p.HolderConjugate q) (hS : 0 < S) (x : (Euc n)) :
    (∫⁻ z in Metric.ball x S, morreyKernel x z ^ q) ^ (1 / q) =
      morreyCenteredKernelConstant n q *
        ENNReal.ofReal S ^ morreyExponent n (ENNReal.ofReal p) := by
  have hq0 : 0 < q := hpq.symm.pos
  have hp0 : 0 < p := lt_trans (Nat.cast_pos.mpr hn) hp
  have hcritical : (n - 1 : ℝ) * q < n := by
    rw [hpq.conjugate_eq]
    calc
      (n - 1 : ℝ) * (p / (p - 1)) =
          ((n - 1 : ℝ) * p) / (p - 1) := by ring
      _ < n := (div_lt_iff₀ hpq.sub_one_pos).2 (by nlinarith)
  have hbeta : 0 < (n : ℝ) - (n - 1 : ℝ) * q :=
    sub_pos.mpr hcritical
  have hexponent :
      ((n : ℝ) - (n - 1 : ℝ) * q) * (1 / q) =
        morreyExponent n (ENNReal.ofReal p) := by
    rw [morreyExponent, ENNReal.toReal_ofReal hp0.le]
    have hconj := hpq.one_div_add_one_div
    field_simp [hpq.ne_zero, hpq.symm.ne_zero] at hconj ⊢
    nlinarith
  have hconstantNonneg :
      0 ≤ (n : ℝ) * volume.real (Metric.ball (0 : (Euc n)) 1) /
        ((n : ℝ) - (n - 1 : ℝ) * q) := by positivity
  rw [lintegral_morreyKernel_rpow_ball_center
    hn hcritical hS x]
  rw [ENNReal.ofReal_mul hconstantNonneg]
  rw [ENNReal.mul_rpow_of_nonneg _ _
    (one_div_nonneg.mpr hq0.le)]
  change morreyCenteredKernelConstant n q *
      (ENNReal.ofReal
        (S ^ ((n : ℝ) - (n - 1 : ℝ) * q))) ^ (1 / q) =
    morreyCenteredKernelConstant n q *
      ENNReal.ofReal S ^ morreyExponent n (ENNReal.ofReal p)
  congr 1
  rw [← ENNReal.ofReal_rpow_of_nonneg hS.le hbeta.le]
  rw [← ENNReal.rpow_mul, hexponent]

/-- The explicit constant obtained by enlarging an off-center radius-`R` ball
to the radius-`2R` ball centered at the kernel singularity. -/
def morreyKernelConstant (n : ℕ) (q : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal
      ((n : ℝ) * volume.real (Metric.ball (0 : (Euc n)) 1) /
          ((n : ℝ) - (n - 1 : ℝ) * q) *
        2 ^ ((n : ℝ) - (n - 1 : ℝ) * q)) ^ (1 / q)

/-- The multidimensional kernel hypothesis in Evans's Morrey proof holds
unconditionally for Hölder-conjugate `p,q` with `p>n`.

The proof uses `lintegral_morreyKernel_rpow_ball_center`, the inclusion
`B(c,R) ⊆ B(x,2R)` for `x ∈ B̄(c,R)`, and the conjugacy identity
`1/p + 1/q = 1`.  Thus the constant depends only on `n` and the conjugate
exponents, not on the ball or its center. -/
theorem hasMorreyKernelBound_of_holderConjugate
    (hn : 0 < n) {p q : ℝ} (hp : (n : ℝ) < p)
    (hpq : p.HolderConjugate q) :
    HasMorreyKernelBound (n := n) p q (morreyKernelConstant n q) := by
  have hq0 : 0 < q := hpq.symm.pos
  have hp0 : 0 < p := lt_trans (Nat.cast_pos.mpr hn) hp
  have hcritical : (n - 1 : ℝ) * q < n := by
    rw [hpq.conjugate_eq]
    calc
      (n - 1 : ℝ) * (p / (p - 1)) =
          ((n - 1 : ℝ) * p) / (p - 1) := by ring
      _ < n := (div_lt_iff₀ hpq.sub_one_pos).2 (by nlinarith)
  have hbeta : 0 < (n : ℝ) - (n - 1 : ℝ) * q :=
    sub_pos.mpr hcritical
  have hexponent :
      ((n : ℝ) - (n - 1 : ℝ) * q) * (1 / q) =
        morreyExponent n (ENNReal.ofReal p) := by
    rw [morreyExponent, ENNReal.toReal_ofReal hp0.le]
    have hconj := hpq.one_div_add_one_div
    field_simp [hpq.ne_zero, hpq.symm.ne_zero] at hconj ⊢
    nlinarith
  intro c R x hR hx
  have hsubset : Metric.ball c R ⊆ Metric.ball x (2 * R) := by
    intro z hz
    have hzc : dist z c < R := hz
    have hcx : dist c x ≤ R := by
      simpa [dist_comm] using hx
    have hzx : dist z x ≤ dist z c + dist c x := dist_triangle _ _ _
    exact lt_of_le_of_lt hzx (by linarith)
  have hintegral :
      (∫⁻ z in Metric.ball c R, morreyKernel x z ^ q) ≤
        ∫⁻ z in Metric.ball x (2 * R), morreyKernel x z ^ q :=
    lintegral_mono' (Measure.restrict_mono hsubset le_rfl) le_rfl
  have hconstNonneg :
      0 ≤ (n : ℝ) * volume.real (Metric.ball (0 : (Euc n)) 1) /
          ((n : ℝ) - (n - 1 : ℝ) * q) *
        2 ^ ((n : ℝ) - (n - 1 : ℝ) * q) := by positivity
  have hscale :
      (n : ℝ) * volume.real (Metric.ball (0 : (Euc n)) 1) /
            ((n : ℝ) - (n - 1 : ℝ) * q) *
          (2 * R) ^ ((n : ℝ) - (n - 1 : ℝ) * q) =
        ((n : ℝ) * volume.real (Metric.ball (0 : (Euc n)) 1) /
            ((n : ℝ) - (n - 1 : ℝ) * q) *
          2 ^ ((n : ℝ) - (n - 1 : ℝ) * q)) *
        R ^ ((n : ℝ) - (n - 1 : ℝ) * q) := by
    rw [Real.mul_rpow (by positivity : (0 : ℝ) ≤ 2) hR.le]
    ring
  calc
    (∫⁻ z in Metric.ball c R, morreyKernel x z ^ q) ^ (1 / q) ≤
        (∫⁻ z in Metric.ball x (2 * R), morreyKernel x z ^ q) ^ (1 / q) :=
      ENNReal.rpow_le_rpow hintegral (one_div_nonneg.mpr hq0.le)
    _ = (ENNReal.ofReal
          ((n : ℝ) * volume.real (Metric.ball (0 : (Euc n)) 1) /
              ((n : ℝ) - (n - 1 : ℝ) * q) *
            (2 * R) ^ ((n : ℝ) - (n - 1 : ℝ) * q))) ^ (1 / q) := by
      rw [lintegral_morreyKernel_rpow_ball_center hn hcritical
        (mul_pos zero_lt_two hR) x]
    _ = morreyKernelConstant n q *
          ENNReal.ofReal R ^ morreyExponent n (ENNReal.ofReal p) := by
      rw [hscale, ENNReal.ofReal_mul hconstNonneg]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le)]
      change morreyKernelConstant n q *
          (ENNReal.ofReal
            (R ^ ((n : ℝ) - (n - 1 : ℝ) * q))) ^ (1 / q) =
        morreyKernelConstant n q *
          ENNReal.ofReal R ^ morreyExponent n (ENNReal.ofReal p)
      congr 1
      rw [← ENNReal.ofReal_rpow_of_nonneg hR.le hbeta.le]
      rw [← ENNReal.rpow_mul, hexponent]

end MultidimensionalFinite

open MeasureTheory Set
open scoped ENNReal

section MultidimensionalFinite

variable {n : ℕ}

/-- The global `L^p` seminorm of the Fréchet derivative, written in the same integral form as
Hölder's inequality. -/
def morreyGradientSeminorm (u : (Euc n) → ℝ) (p : ℝ) : ℝ≥0∞ :=
  (∫⁻ z, ‖fderiv ℝ u z‖ₑ ^ p) ^ (1 / p)

/-- For `p > 0` the gradient seminorm is the `Lᵖ` norm of `Du` in Mathlib's `eLpNorm`. -/
theorem morreyGradientSeminorm_eq_eLpNorm
    (u : (Euc n) → ℝ) {p : ℝ} (hp : 0 < p) :
    morreyGradientSeminorm u p =
      eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume := by
  rw [morreyGradientSeminorm, eLpNorm_eq_lintegral_rpow_enorm_toReal]
  · rw [ENNReal.toReal_ofReal hp.le]
  · exact ENNReal.ofReal_ne_zero_iff.mpr hp
  · exact ENNReal.ofReal_ne_top

/-- Two reals within `B` of a common value are within `2 B` of each other. -/
private theorem enorm_sub_le_two_mul_of_le {a b c : ℝ} {B : ℝ≥0∞} (ha : ‖a - c‖ₑ ≤ B)
    (hb : ‖b - c‖ₑ ≤ B) : ‖b - a‖ₑ ≤ 2 * B :=
  calc ‖b - a‖ₑ ≤ ‖b - c‖ₑ + ‖a - c‖ₑ := by
        simpa only [edist_eq_enorm_sub] using edist_triangle_right b a c
    _ ≤ 2 * B := (add_le_add hb ha).trans_eq (two_mul B).symm

/-- **Multidimensional finite-exponent Morrey estimate** (Evans, PDE, §5.6.2, Theorem 4).

Let `1 ≤ n < p < ∞` and let `q` be conjugate to `p`.  If the same-ball
point-to-average estimate and the kernel estimate hold with constants `A` and `K`, then every
pair of points satisfies

`|u(y)-u(x)| ≤ 2 A K ‖Du‖_{Lᵖ((Euc n))} |y-x|^(1-n/p)`.

The proof compares both points to the average on the same `n`-dimensional ball and applies
Hölder's inequality to the Riesz kernels.  The unconditional enlarged-ball theorem below has
no geometric assumptions and an explicit dimension-dependent factor in its constant. -/
theorem enorm_sub_le_eLpNorm_fderiv_mul_rpow_of_ballPotential
    (u : (Euc n) → ℝ) (hu : ContDiff ℝ 1 u)
    {p q : ℝ} (hn : 0 < n) (hp : (n : ℝ) < p)
    (hpq : p.HolderConjugate q) {A K : ℝ≥0∞}
    (hpotential : HasBallAveragePotentialBound u A)
    (hkernel : HasMorreyKernelBound (n := n) p q K)
    (x y : (Euc n)) :
    ‖u y - u x‖ₑ ≤
      2 * A * K * eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume *
        ENNReal.ofReal ‖y - x‖ ^ morreyExponent n (ENNReal.ofReal p) := by
  by_cases hxy : x = y
  · subst y
    simp
  have hp0 : 0 < p := lt_trans (Nat.cast_pos.mpr hn) hp
  let R : ℝ := dist x y
  have hR : 0 < R := dist_pos.mpr hxy
  -- every point of `closedBall x R` is close to the average: potential, Hölder, kernel bound
  have hpot {a : (Euc n)} (ha : a ∈ Metric.closedBall x R) :
      ‖u a - (⨍ z in Metric.ball x R, u z ∂volume)‖ₑ ≤
        A * (morreyGradientSeminorm u p *
          (K * ENNReal.ofReal R ^ morreyExponent n (ENNReal.ofReal p))) := by
    refine (hpotential hR ha).trans (mul_le_mul_right ?_ A)
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq
      (hu.continuous_fderiv one_ne_zero).enorm.aemeasurable
      (ENNReal.continuous_rpow_const.comp
        (continuous_id.sub continuous_const).enorm).aemeasurable).trans ?_
    gcongr
    · exact ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl)
        (one_div_nonneg.mpr hp0.le)
    · exact hkernel hR ha
  calc ‖u y - u x‖ₑ
      ≤ 2 * (A * (morreyGradientSeminorm u p *
          (K * ENNReal.ofReal R ^ morreyExponent n (ENNReal.ofReal p)))) :=
        enorm_sub_le_two_mul_of_le (hpot (by simp [R, hR.le])) (hpot (by simp [R, dist_comm]))
    _ = 2 * A * K * morreyGradientSeminorm u p *
          ENNReal.ofReal R ^ morreyExponent n (ENNReal.ofReal p) := by ring
    _ = 2 * A * K * eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume *
          ENNReal.ofReal ‖y - x‖ ^ morreyExponent n (ENNReal.ofReal p) := by
      rw [morreyGradientSeminorm_eq_eLpNorm u hp0]
      simp [R, dist_eq_norm, norm_sub_rev]

/-- Conditional multidimensional Morrey estimate in which the kernel
bound is discharged by polar integration.  Callers supply only the
same-ball point-to-average estimate.  Use
`enorm_sub_le_eLpNorm_fderiv_mul_rpow` for the unconditional result. -/
theorem enorm_sub_le_eLpNorm_fderiv_mul_rpow_of_potentialBound
    (u : (Euc n) → ℝ) (hu : ContDiff ℝ 1 u)
    {p q : ℝ} (hn : 0 < n) (hp : (n : ℝ) < p)
    (hpq : p.HolderConjugate q) {A : ℝ≥0∞}
    (hpotential : HasBallAveragePotentialBound u A)
    (x y : (Euc n)) :
    ‖u y - u x‖ₑ ≤
      2 * A * morreyKernelConstant n q *
          eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume *
        ENNReal.ofReal ‖y - x‖ ^ morreyExponent n (ENNReal.ofReal p) :=
  enorm_sub_le_eLpNorm_fderiv_mul_rpow_of_ballPotential
    u hu hn hp hpq hpotential
      (hasMorreyKernelBound_of_holderConjugate hn hp hpq) x y

/-- **Multidimensional finite-exponent Morrey estimate** for every `C¹` function
(Evans, PDE, §5.6.2, Theorem 4).

For `1 ≤ n < p < ∞`, every `C¹` real-valued function on `(Euc n)` satisfies

`|u(y)-u(x)| ≤ C(n,p) ‖Du‖_{Lᵖ} |y-x|^(1-n/p)`.

No geometric potential hypothesis remains.  The proof combines
`enorm_sub_ballAverage_le_morreyPotential`, Hölder's inequality, and the
exact polar integral of the Morrey kernel.  The explicit constant below
includes the enlargement factors `2^n` and `2^(1-n/p)`.

This is the global `C¹((Euc n))` estimate.  Extending it to a Hölder representative
of an arbitrary `W^{1,p}` class on a bounded `C¹` domain is outside this
theorem's scope. -/
theorem enorm_sub_le_eLpNorm_fderiv_mul_rpow
    (u : (Euc n) → ℝ) (hu : ContDiff ℝ 1 u)
    {p q : ℝ} (hn : 0 < n) (hp : (n : ℝ) < p)
    (hpq : p.HolderConjugate q) (x y : (Euc n)) :
    ‖u y - u x‖ₑ ≤
      2 * morreyBallAverageConstant n *
          morreyCenteredKernelConstant n q *
          (ENNReal.ofReal 2 ^
            morreyExponent n (ENNReal.ofReal p)) *
        eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume *
        ENNReal.ofReal ‖y - x‖ ^
          morreyExponent n (ENNReal.ofReal p) := by
  by_cases hxy : x = y
  · subst y
    simp
  have hp0 : 0 < p := lt_trans (Nat.cast_pos.mpr hn) hp
  let R : ℝ := dist x y
  have hR : 0 < R := dist_pos.mpr hxy
  -- every point of `closedBall x R` is close to the average: potential on `B(a, 2R)`, Hölder,
  -- and the exact polar integral of the kernel
  have hpot {a : (Euc n)} (ha : a ∈ Metric.closedBall x R) :
      ‖u a - (⨍ z in Metric.ball x R, u z ∂volume)‖ₑ ≤
        morreyBallAverageConstant n * (morreyGradientSeminorm u p *
          (morreyCenteredKernelConstant n q *
            ENNReal.ofReal (2 * R) ^ morreyExponent n (ENNReal.ofReal p))) := by
    refine (enorm_sub_ballAverage_le_morreyPotential u hu hn hR ha).trans
      (mul_le_mul_right ?_ _)
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq _ hpq
      (hu.continuous_fderiv one_ne_zero).enorm.aemeasurable
      (ENNReal.continuous_rpow_const.comp
        (continuous_id.sub continuous_const).enorm).aemeasurable).trans ?_
    gcongr
    · exact ENNReal.rpow_le_rpow (lintegral_mono' Measure.restrict_le_self le_rfl)
        (one_div_nonneg.mpr hp0.le)
    · exact (lintegral_morreyKernel_rpow_ball_center_root hn hp hpq
        (mul_pos zero_lt_two hR) a).le
  calc ‖u y - u x‖ₑ
      ≤ 2 * (morreyBallAverageConstant n * (morreyGradientSeminorm u p *
          (morreyCenteredKernelConstant n q *
            ENNReal.ofReal (2 * R) ^ morreyExponent n (ENNReal.ofReal p)))) :=
        enorm_sub_le_two_mul_of_le (hpot (by simp [R, hR.le])) (hpot (by simp [R, dist_comm]))
    _ = 2 * morreyBallAverageConstant n * morreyCenteredKernelConstant n q *
          (ENNReal.ofReal 2 ^ morreyExponent n (ENNReal.ofReal p)) *
        morreyGradientSeminorm u p * ENNReal.ofReal R ^ morreyExponent n (ENNReal.ofReal p) := by
      rw [ENNReal.ofReal_mul zero_le_two,
        ENNReal.mul_rpow_of_nonneg _ _ (morreyExponent_ofReal_pos hn hp).le]
      ring
    _ = 2 * morreyBallAverageConstant n * morreyCenteredKernelConstant n q *
          (ENNReal.ofReal 2 ^ morreyExponent n (ENNReal.ofReal p)) *
        eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume *
        ENNReal.ofReal ‖y - x‖ ^ morreyExponent n (ENNReal.ofReal p) := by
      rw [morreyGradientSeminorm_eq_eLpNorm u hp0]
      simp [R, dist_eq_norm, norm_sub_rev]

/-- Real-valued compact-support form of the multidimensional finite-`p` Morrey estimate
(Evans §5.6.2, Theorem 4).

Compact support is used here to prove, rather than assume, finiteness of the global derivative
seminorm.  The only additional hypotheses are the two geometric estimates isolated above and
finiteness of their constants. -/
theorem norm_sub_le_eLpNorm_fderiv_toReal_mul_rpow_of_ballPotential
    (u : (Euc n) → ℝ) (hu : ContDiff ℝ 1 u) (hcompact : HasCompactSupport u)
    {p q : ℝ} (hn : 0 < n) (hp : (n : ℝ) < p)
    (hpq : p.HolderConjugate q) {A K : ℝ≥0∞}
    (hA : A ≠ ∞) (hK : K ≠ ∞)
    (hpotential : HasBallAveragePotentialBound u A)
    (hkernel : HasMorreyKernelBound (n := n) p q K)
    (x y : (Euc n)) :
    |u y - u x| ≤
      2 * A.toReal * K.toReal *
        (eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume).toReal *
          ‖y - x‖ ^ morreyExponent n (ENNReal.ofReal p) := by
  have hgradientFinite : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume ≠ ∞ :=
    ((hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
      (hcompact.fderiv ℝ)).eLpNorm_ne_top
  have hdistanceFinite :
      ENNReal.ofReal ‖y - x‖ ^ morreyExponent n (ENNReal.ofReal p) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (morreyExponent_ofReal_pos hn hp).le ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono (by finiteness)
    (enorm_sub_le_eLpNorm_fderiv_mul_rpow_of_ballPotential u hu hn hp hpq hpotential hkernel x y)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at hreal
  simpa [ENNReal.toReal_ofReal (norm_nonneg _), Real.norm_eq_abs] using hreal

/-- Finite real-valued form of the unconditional multidimensional Morrey
estimate.  Compact support is used only to establish finiteness of the global
`Lᵖ` norm of `Du`; no point-to-average or kernel hypothesis is supplied by the
caller. -/
theorem norm_sub_le_eLpNorm_fderiv_toReal_mul_rpow
    (u : (Euc n) → ℝ) (hu : ContDiff ℝ 1 u)
    (hcompact : HasCompactSupport u)
    {p q : ℝ} (hn : 0 < n) (hp : (n : ℝ) < p)
    (hpq : p.HolderConjugate q) (x y : (Euc n)) :
    |u y - u x| ≤
      2 * (morreyBallAverageConstant n).toReal *
        (morreyCenteredKernelConstant n q).toReal *
        2 ^ morreyExponent n (ENNReal.ofReal p) *
        (eLpNorm (fderiv ℝ u)
          (ENNReal.ofReal p) volume).toReal *
        ‖y - x‖ ^ morreyExponent n (ENNReal.ofReal p) := by
  have hgamma : 0 ≤ morreyExponent n (ENNReal.ofReal p) := (morreyExponent_ofReal_pos hn hp).le
  have hgradientFinite : eLpNorm (fderiv ℝ u) (ENNReal.ofReal p) volume ≠ ∞ :=
    ((hu.continuous_fderiv one_ne_zero).memLp_of_hasCompactSupport
      (hcompact.fderiv ℝ)).eLpNorm_ne_top
  have haverageFinite : morreyBallAverageConstant n ≠ ∞ := by
    simp [morreyBallAverageConstant]
  have hkernelFinite : morreyCenteredKernelConstant n q ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hpq.symm.pos.le) ENNReal.ofReal_ne_top
  have htwoFinite : ENNReal.ofReal 2 ^ morreyExponent n (ENNReal.ofReal p) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hgamma ENNReal.ofReal_ne_top
  have hdistanceFinite : ENNReal.ofReal ‖y - x‖ ^ morreyExponent n (ENNReal.ofReal p) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hgamma ENNReal.ofReal_ne_top
  have hreal := ENNReal.toReal_mono (by finiteness)
    (enorm_sub_le_eLpNorm_fderiv_mul_rpow u hu hn hp hpq x y)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
    ← ENNReal.toReal_rpow] at hreal
  simpa [ENNReal.toReal_ofReal (norm_nonneg _),
    Real.norm_eq_abs] using hreal

end MultidimensionalFinite

open MeasureTheory Set Filter Metric BoundedContinuousFunction
open scoped ENNReal Topology

local instance subtypeVolume (K : Set Plane) : MeasureSpace K :=
  Measure.Subtype.measureSpace

private theorem testClosure_compact {Ω : Set Plane} (U : Subdomain Ω) {q : ℝ}
    (hq : 2 < q) : IsCompact (TestClosure U q) := by
  let a := morreyExponent 2 (ENNReal.ofReal q)
  let C := 2 * (morreyBallAverageConstant 2).toReal *
    (morreyCenteredKernelConstant 2 (Real.conjExponent q)).toReal * (2 : ℝ) ^ a
  have ha : 0 < a := morreyExponent_ofReal_pos (by decide) (by simpa using hq)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hosc (φ : Test U.val q) (x y : Plane) :
      dist (φ.val y) (φ.val x) ≤ C * dist y x ^ a := by
    rw [Real.dist_eq, dist_eq_norm]
    have h := norm_sub_le_eLpNorm_fderiv_toReal_mul_rpow φ.val
      (φ.property.1.of_le le_top) φ.property.2.1 (by decide) (by simpa using hq)
      (Real.HolderConjugate.conjExponent (by linarith : 1 < q)) x y
    refine h.trans ?_
    have hgrad := ENNReal.toReal_mono ENNReal.one_ne_top φ.property.2.2.2.2
    change C * (eLpNorm (fderiv ℝ φ.val) (ENNReal.ofReal q) volume).toReal *
      ‖y - x‖ ^ a ≤ C * ‖y - x‖ ^ a
    exact mul_le_mul_of_nonneg_right
      (by simpa using mul_le_mul_of_nonneg_left hgrad hC)
      (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨R, hR, hRbd⟩ := U.property.2.1.isBounded.exists_pos_norm_le
  obtain ⟨y : Plane, hy⟩ := exists_norm_eq Plane (show 0 ≤ R + 1 by positivity)
  have hyU : y ∉ U.val := fun h ↦ by
    have := hRbd y (subset_closure h)
    linarith
  let A := C * (R + (R + 1)) ^ a
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine arzela_ascoli (closedBall 0 A) (isCompact_closedBall _ _) _ ?_ ?_
  · rintro g x ⟨φ, rfl⟩
    have hyzero : φ.val y = 0 := by
      by_contra hyne
      exact hyU (φ.property.2.2.1 (subset_tsupport _ hyne))
    have hh := hosc φ y x
    rw [hyzero] at hh
    change dist (φ.val x) 0 ≤ A
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ hC)
    apply Real.rpow_le_rpow dist_nonneg _ ha.le
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (hRbd _ x.property) hy.le)
  · apply UniformEquicontinuous.equicontinuous
    apply Metric.uniformEquicontinuous_iff.mpr
    intro ε hε
    have hcont : ContinuousAt (fun r : ℝ ↦ C * r ^ a) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr ha.le))
    have hlim : Tendsto (fun r : ℝ ↦ C * r ^ a) (𝓝 0) (𝓝 0) := by
      change Tendsto (fun r : ℝ ↦ C * r ^ a) (𝓝 0) (𝓝 (C * (0 : ℝ) ^ a)) at hcont
      simpa [Real.zero_rpow ha.ne'] using hcont
    obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp (hlim (Iio_mem_nhds hε))
    refine ⟨δ, hδ, fun x y hxy i ↦ ?_⟩
    obtain ⟨φ, hφ⟩ := i.property
    change dist (i.val x) (i.val y) < ε
    rw [← hφ]
    change dist (φ.val x) (φ.val y) < ε
    change dist (x : Plane) (y : Plane) < δ at hxy
    exact (hosc φ y x).trans_lt
      (hsmall (y := dist (x : Plane) (y : Plane))
        (by simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hxy))

private theorem pairing_bound {K : Set Plane} {f : K → ℝ}
    (hf : Integrable f volume) (g : K →ᵇ ℝ) :
    ‖∫ x : K, f x * g x‖ ≤ (∫ x : K, ‖f x‖) * ‖g‖ := by
  calc
    _ ≤ ∫ x : K, ‖f x * g x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : K, ‖f x‖ * ‖g‖ := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hf.norm.mul_const _)
      apply Eventually.of_forall
      intro x
      exact (norm_mul (f x) (g x)).le.trans
        (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm x) (norm_nonneg _))
    _ = _ := integral_mul_const _ _

private theorem pairing_dist {K : Set Plane} {f : K → ℝ}
    (hf : Integrable f volume) (g h : K →ᵇ ℝ) :
    dist (∫ x : K, f x * g x) (∫ x : K, f x * h x) ≤
      (∫ x : K, ‖f x‖) * dist g h := by
  rw [dist_eq_norm, dist_eq_norm]
  have hm (b : K →ᵇ ℝ) : Integrable (fun x ↦ f x * b x) volume :=
    hf.mul_bdd b.continuous.aestronglyMeasurable
      (Eventually.of_forall b.norm_coe_le_norm)
  rw [← integral_sub (hm g) (hm h)]
  simpa only [mul_sub, coe_sub, Pi.sub_apply] using pairing_bound hf (g - h)

end OMA.S_mo_221404

open OMA.S_mo_221404 MeasureTheory Set Filter Metric BoundedContinuousFunction
open scoped ENNReal Topology

local instance subtypeVolume (K : Set Plane) : MeasureSpace K :=
  Measure.Subtype.measureSpace

theorem OMA.solution : type_of% @OMA.S_mo_221404.main := by
  intro Ω hΩ hbounded p q hp hp₂ hpq B hB hM
  have hq : 2 < q := by
    have h := hpq.inv_add_inv_eq_one
    have hpos := hpq.symm.pos
    by_contra! hle
    have hp' : 1 / 2 < 1 / p := (one_div_lt_one_div zero_lt_two (by linarith)).2 hp₂
    have hq' : 1 / 2 ≤ 1 / q := (one_div_le_one_div zero_lt_two hpos).2 hle
    simp only [one_div] at hp' hq'
    linarith
  let (U : Subdomain Ω) : CompactSpace (TestClosure U q : Set _) :=
    isCompact_iff_compactSpace.mp (testClosure_compact U hq)
  have hint (f : B) (U : Subdomain Ω) : Integrable (fun x : Region U ↦ f.val x) volume :=
    (integrableOn_iff_comap_subtypeVal U.property.2.1.isClosed.measurableSet).1
      (hB f.val f.property _ U.property.2.2 U.property.2.1)
  let F (f : B) (U : Subdomain Ω) : TestClosure U q →ᵇ ℝ :=
    mkOfCompact ⟨fun g ↦ ∫ x : Region U, f.val x * g.val x,
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (∫ x : Region U, ‖f.val x‖))
        fun g h ↦ by
          rw [Real.coe_toNNReal _ (integral_nonneg fun _ ↦ norm_nonneg _)]
          exact pairing_dist (hint f U) g.val h.val).continuous⟩
  refine ⟨F, ?_, ?_⟩
  · intro f U φ
    change (∫ x : Region U, f.val x * φ.val x) = _
    exact integral_subtype U.property.2.1.isClosed.measurableSet
      (fun x : Plane ↦ f.val x * φ.val x)
  have hcoord (U : Subdomain Ω) : IsCompact (closure (range fun f : B ↦ F f U)) := by
    obtain ⟨M, hM'⟩ := hM (Region U) U.property.2.2 U.property.2.1
    obtain ⟨A, hA⟩ := (testClosure_compact U hq).isBounded.exists_norm_le
    have hmass (f : B) : (∫ x : Region U, ‖f.val x‖) ≤ max M 0 := by
      rw [integral_subtype U.property.2.1.isClosed.measurableSet (fun x : Plane ↦ ‖f.val x‖)]
      exact (hM' f.val f.property).trans (le_max_left _ _)
    refine arzela_ascoli (closedBall 0 (max M 0 * max A 0)) (isCompact_closedBall _ _) _ ?_ ?_
    · rintro _ g ⟨f, rfl⟩
      change dist (∫ x : Region U, f.val x * g.val x) 0 ≤ _
      rw [dist_zero_right]
      exact (pairing_bound (hint f U) g.val).trans
        (mul_le_mul (hmass f) ((hA _ g.property).trans (le_max_left _ _))
          (norm_nonneg _) (le_max_right _ _))
    · apply UniformEquicontinuous.equicontinuous
      apply Metric.uniformEquicontinuous_iff.mpr
      intro ε hε
      refine ⟨ε / (max M 0 + 1), by positivity, ?_⟩
      rintro g h hgh ⟨_, f, rfl⟩
      refine (pairing_dist (hint f U) g.val h.val).trans_lt ?_
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right ((hmass f).trans (le_add_of_nonneg_right zero_le_one)) dist_nonneg)
      exact (lt_div_iff₀' (by positivity)).mp hgh
  exact (isCompact_pi_infinite hcoord).of_isClosed_subset isClosed_closure
    (closure_minimal (by rintro _ ⟨f, rfl⟩ U; exact subset_closure (mem_range_self f))
      (isCompact_pi_infinite hcoord).isClosed)
