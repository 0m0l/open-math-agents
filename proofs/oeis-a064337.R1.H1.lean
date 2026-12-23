import OMAReductions.R_oeis_a064337_R1

/-!
# Step `oeis-a064337.R1.H1`: the sum of the first `n` primes

Target (`OMA.R_oeis_a064337_R1.H1`):

  `Tendsto (fun i : ℕ => (∑ k ∈ Finset.range (i + 1), (primeAt k : ℝ)) /
      (((i : ℝ) + 1) ^ 2 * Real.log ((i : ℝ) + 1))) atTop (nhds (1 / 2))`

i.e. the classical asymptotic `∑_{k<n} p_k ~ (1/2) n^2 log n`
(`p_k` the `k`-th prime, zero based; equivalently `∑_{p ≤ x} p ~ x^2 / (2 log x)`).

## Status: PROVED (complete, no placeholders)

The step is proved.  The only statement that is not available in Mathlib is PNT itself
(`θ x = ∑_{p ≤ x} log p ~ x`), and it is discharged here by a **ported, verbatim PNT bundle**
(see the `PNT BUNDLE` block below): `OMAPNT.tendsto_theta_div`.  The file therefore contains no placeholder declarations.
The asymptotic above is equivalent to PNT:

* PNT ⇒ target: Abel summation (`S x = x π x - ∫_0^x π`), PNT gives `π x = x/log x (1+o(1))`,
  so `S x = x^2/(2 log x) (1+o(1))`; then base change `x = p_n` with `p_n ~ n log n`.
* target ⇒ PNT: `∑_{x/2 < p ≤ x} p ≥ (x/2)(π x - π(x/2))` and `π x log x / x → 1` follows by
  blocking the range dyadically and telescoping the hypothesis.

Mathlib (pinned snapshot 2026-08-21, rev `0df444a`, `Mathlib/NumberTheory/Chebyshev.lean`)
has only explicit Chebyshev bounds (`theta_le_log4_mul_x`, `theta_ge'`, `psi_le`, `psi_ge`,
`abs_psi_sub_theta_le_sqrt_mul_log`); PNT itself is NOT in Mathlib and no package in this
project's dependency closure provides it.  The PNT used here is ported instead from another
proved step of this repository, cited by path in the `PNT BUNDLE` header below.

## Structure

* L1 `primeAt_eq_nth` — PROVED (ported from `proofs/oeis-a064337.R1.H2.R1.H2.lean`, main).
* L2 `theta_asymptotic` — PNT, ported (`OMAPNT.tendsto_theta_div` from the cited bundle).
* L3 `pi_asymptotic_of_theta` — `θ x ~ x ⇒ π x log x / x → 1` (Abel with `f = log`).
* L4 `sum_primes_eq` — Abel summation `∑_{p ≤ x} p = x π x - ∫_0^x π` (library
  `AbelSummation.sum_mul_eq_sub_integral_mul` with `c = 1_Primes`, `f = id`).
* L5 `sum_primes_asymptotic_of_pi` — `π x ~ x/log x` and L4 ⇒ `∑_{p ≤ x} p ~ x^2/(2 log x)`.
* L6 `nth_prime_asymptotic_of_pi` — `π x ~ x/log x ⇒ p_n ~ n log n`.
* L7 the final theorem — assemble L1, L5, L6 at `x = p_n`.
-/

-- ==========================================================================
-- PNT BUNDLE (proved, ported verbatim, identical statements)
--
-- Proof ported from `proofs/Erdos5.erdos_5.variants.goldston_pintz_yildirim.R1.H3.R1.H1.lean`
-- (lefttosolve main, commit f75819ba), where it sits under `section PNTBundle`; that file records
-- the bundle's own upstream provenance in its header by commit: the PNT kit comes from an accepted
-- Erdos687 maier_pomerance proof (commit 8daa5611) and a finite initial-range patch (commit
-- 7a174830, Apache-2.0).  Nothing is changed here except the placement: this proves a DIFFERENT
-- statement (a different problem), so the port is of a statement no file of this problem proves.
-- The bundle is pure Mathlib complex analysis (no project-specific identifiers) and provides
-- `OMAPNT.tendsto_psi_div`, `OMAPNT.tendsto_theta_div` (the Prime Number Theorem in theta and psi
-- form) and `dyadic_pnt_verified`.
-- ==========================================================================
section PNTBundle
section kitPNT

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval

namespace OMAPNT

noncomputable def RI (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))

theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this

theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity

theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring

theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring

theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)

theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)

theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ii_inv_horiz (by linarith) _ _)
      (ii_inv_horiz hb.ne' _ _)]
    simp_rw [inv_sub_inv_horiz _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_inv_vert ha.ne' _ _).const_mul _)
        ((ii_inv_vert (by linarith) _ _).const_mul _)]
    simp_rw [inv_sub_inv_vert _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring

def RIable (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 ∧
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1

theorem RIable_of_contOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : RIable f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_ <;> intro t ht <;>
    simp only [Set.mem_sdiff, mem_reProdIm, mem_singleton_iff] <;>
    refine ⟨⟨by simp [ht], by simp [ht]⟩, fun h => ?_⟩ <;>
    first
    | (have := congrArg Complex.im h; simp at this; tauto)
    | (have := congrArg Complex.re h; simp at this; tauto)

theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem RI_sub {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z - g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 - RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_sub hf.1 hg.1, intervalIntegral.integral_sub hf.2.1 hg.2.1,
    intervalIntegral.integral_sub hf.2.2.1 hg.2.2.1, intervalIntegral.integral_sub hf.2.2.2 hg.2.2.2]
  ring

theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem RI_congr {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 → f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∀ c : ℝ, c ≠ 0 → ∀ x : ℝ, f (x + c * I) = g (x + c * I) := fun c hc x =>
    h _ (fun h' => by have := congrArg Complex.im h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 → ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg Complex.re h'; simp at this; exact hc this)
  simp only [e1 _ hy0, e1 _ hy1, e2 _ hx0, e2 _ hx1]

theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

theorem RI_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I := by
  rw [RI_split (m := a) (ii_inv_horiz (by simp; linarith) _ _) (ii_inv_horiz (by simp; linarith) _ _)
    (ii_inv_horiz hb.ne' _ _) (ii_inv_horiz hb.ne' _ _), RI_inv_sym ha hb, RI_eq_zero, add_zero]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_inv
  intro h
  rw [mem_reProdIm, h] at hz
  simp [uIcc_of_le hac] at hz
  linarith [hz.1]

theorem RI_pole {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0 := by
  have h0 : (0 : ℂ) ∈ V := hR (by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
      mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H 0) V :=
    (differentiableOn_dslope (hV.mem_nhds h0)).mpr hH
  have hx0 : (-a) ≠ 0 := by linarith
  have hx1 : c ≠ 0 := by linarith
  have hy0 : (-b) ≠ 0 := by linarith
  have hy1 : b ≠ 0 := by linarith
  have hcongr : RI (fun z => H z / z) (-a) c (-b) b =
      RI (fun z => dslope H 0 z + H 0 * z⁻¹) (-a) c (-b) b := by
    apply RI_congr _ hx0 hx1 hy0 hy1
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hgc : ContinuousOn (dslope H 0) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) :=
    hg.continuousOn.mono (sdiff_subset.trans hR)
  have hic : ContinuousOn (fun z : ℂ => H 0 * z⁻¹) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hz.2)
  rw [hcongr, RI_add (RIable_of_contOn hgc hx0 hx1 hy0 hy1) (RIable_of_contOn hic hx0 hx1 hy0 hy1),
    RI_const_mul, RI_inv ha hb hac, RI_eq_zero (hg.mono hR)]
  ring

noncomputable def GX (a : ℝ → ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)

noncomputable def Gint (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (a x : ℂ) * (x : ℂ) ^ (-z - 1)

section analytic

variable {a : ℝ → ℝ} {B : ℝ}

theorem norm_integrand_le (hbd : ∀ x, 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (Real.rpow_nonneg (by linarith) _)

theorem aesm_integrand (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (Complex.measurable_ofReal.comp hmeas).mul (Complex.measurable_ofReal.pow_const _)

theorem integrableOn_integrand (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1) (by linarith)).const_mul B)
    (aesm_integrand hmeas z _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact norm_integrand_le hbd z (le_trans hc (le_of_lt hx))

theorem tail_eq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1) := by
  unfold Gint GX
  rw [intervalIntegral.integral_of_le hX, ← Ioc_union_Ioi_eq_Ioi hX,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_integrand hmeas hbd hz le_rfl).mono_set Ioc_subset_Ioi_self)
      (integrableOn_integrand hmeas hbd hz hX)]
  ring

theorem tail_bound (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re) := by
  rw [tail_eq hmeas hbd hz hX]
  have hint := (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1)
    (by linarith : (0 : ℝ) < X)).const_mul B
  calc _ ≤ ∫ x in Ioi X, B * x ^ (-z.re - 1) := by
        refine norm_integral_le_of_norm_le hint ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        exact norm_integrand_le hbd z (le_trans hX (le_of_lt hx))
    _ = B * (X ^ (-z.re) / z.re) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, neg_div, div_neg, neg_neg]

theorem head_bound (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have h0 : (0 : ℝ) ∉ [[1, X]] := by
    rw [uIcc_of_le hX]; intro h; linarith [h.1]
  unfold GX
  calc _ ≤ ∫ x in (1 : ℝ)..X, B * x ^ (-z.re - 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hX
          (Eventually.of_forall fun x hx => norm_integrand_le hbd z (le_of_lt hx.1)) ?_
        exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul B
    _ = B * ((X ^ (-z.re) - 1) / (-z.re)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, Real.one_rpow]
    _ ≤ B * (X ^ (-z.re) / (-z.re)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith

theorem rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1 := by
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  simp only [mul_neg, Real.exp_eq_one_iff]
  ring

theorem tail_bound_exp (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (tail_bound hmeas hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / z.re := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem head_bound_exp (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (head_bound hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / (-z.re) := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem GX_differentiable (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X) := by
  set f : ℝ → ℂ := (Ioc 1 X).indicator (fun t => (a t : ℂ)) with hf
  have hfe : ∀ z, GX a X z = mellin f (-z) := by
    intro z
    unfold GX mellin
    rw [intervalIntegral.integral_of_le hX]
    have : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • f t =
        (Ioc 1 X).indicator (fun t => (a t : ℂ) * (t : ℂ) ^ (-z - 1)) t := by
      intro t; by_cases ht : t ∈ Ioc 1 X <;> simp [f, ht, mul_comm]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Ioi (0 : ℝ) ∩ Ioc 1 X = Ioc 1 X := inter_eq_right.mpr
      (fun t (ht : t ∈ Ioc 1 X) => show t ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith [ht.1])
    rw [hsub]
  have hfeq : GX a X = fun z => mellin f (-z) := funext hfe
  rw [hfeq]
  intro z
  have hm : DifferentiableAt ℂ (mellin f) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -z.re + 1) (b := -z.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine LocallyIntegrable.locallyIntegrableOn (Integrable.locallyIntegrable ?_) _
      rw [hf, integrable_indicator_iff measurableSet_Ioc]
      refine Measure.integrableOn_of_bounded (M := B) (by simp [Real.volume_Ioc])
        (Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
      simpa using hbd x (le_of_lt hx.1)
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop X] with t ht
      simp [f, ht.not_ge]
    · simp
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : t ∉ Ioc 1 X := fun h => by linarith [h.1, ht.2]
      simp [f, this]
    · simp

  exact hm.comp z differentiableAt_id.neg

end analytic

noncomputable def KN (L R : ℝ) (z : ℂ) : ℂ := Complex.exp (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)

theorem KN_zero (L R : ℝ) : KN L R 0 = 1 := by simp [KN]

theorem KN_differentiable (L R : ℝ) : Differentiable ℂ (KN L R) := by
  unfold KN; fun_prop

theorem norm_PK (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold KN
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring

theorem pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e := by
  rw [norm_PK]
  have h1 : 0 ≤ ‖P‖ * Real.exp (z.re * L) := by positivity
  have hc : 0 ≤ c := le_trans h1 hP
  apply div_le_div₀ (mul_nonneg hc hd) (mul_le_mul hP hq (norm_nonneg _) hc) he hz

theorem q_top {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R := by
  set x := z.re
  set y := z.im
  have hz : z = x + y * I := (re_add_im z).symm
  have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    have : y ^ 2 = R ^ 2 := by rw [← sq_abs y, hy]
    exact_mod_cast this
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  have e : 1 + z ^ 2 / (R : ℂ) ^ 2 = ((x : ℂ) ^ 2 + 2 * x * y * I) / (R : ℂ) ^ 2 := by
    rw [eq_div_iff hR2, add_mul, div_mul_cancel₀ _ hR2, hz]
    linear_combination (-1 : ℂ) * hy2 + (y : ℂ) ^ 2 * I_sq
  rw [e, norm_div]
  have hn : ‖(x : ℂ) ^ 2 + 2 * x * y * I‖ ≤ |x| ^ 2 + 2 * |x| * |y| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [Complex.norm_real]
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_div_iff₀ (by positivity) hR]
  have hx0 := abs_nonneg x
  rw [hy] at hn
  nlinarith [mul_le_mul_of_nonneg_left hx hx0]

theorem q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
  have hzn : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
      _ ≤ 2 * R := by linarith
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          norm_one]
    _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
        gcongr
    _ = 5 := by field_simp; ring

theorem abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := Real.add_one_le_exp (-(x * L))
  have h2 : Real.exp (-(x * L)) * Real.exp (x * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (x * L)
  nlinarith

theorem ii_h {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem ii_v {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem memh {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hx, hc], fun h => ?_⟩
  have := congrArg Complex.im (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg Complex.re (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem uIcc_sub {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]] := by
  rw [uIcc_of_le hab] at hx; rw [uIcc_of_le hcd]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem nb {F : ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := C)
    (fun x hx => h x (by rwa [uIoc_of_le hab] at hx))
  rwa [abs_of_nonneg (by linarith)] at this

theorem norm9 (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖ := by
  have hI : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, Complex.norm_I, one_mul]
  have e1 := norm_sub_le ((a1 - a2 + I * a3) + (f1 - f2 - I * f3)) (h1 - h2 - I * h3)
  have e2 := norm_add_le (a1 - a2 + I * a3) (f1 - f2 - I * f3)
  have e3 := norm_add_le (a1 - a2) (I * a3)
  have e4 := norm_sub_le a1 a2
  have e5 := norm_sub_le (f1 - f2) (I * f3)
  have e6 := norm_sub_le f1 f2
  have e7 := norm_sub_le (h1 - h2) (I * h3)
  have e8 := norm_sub_le h1 h2
  rw [hI] at e3 e5 e7
  linarith

section core

variable {a : ℝ → ℝ} {B : ℝ}

theorem newman_core (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ℝ, 1 < X →
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hK0 : IsCompact ([[0, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hK0U : [[0, R]] ×ℂ [[-R, R]] ⊆ U := fun z hz => hHP z (by
    rw [mem_reProdIm, uIcc_of_le hR.le] at hz; exact hz.1.1)
  obtain ⟨δ0, hδ0, hthick⟩ := hK0.exists_cthickening_subset_open hU hK0U
  set δ := min δ0 R with hδdef
  have hδ : 0 < δ := lt_min hδ0 hR
  have hδR : δ ≤ R := min_le_right _ _
  have hδδ0 : δ ≤ δ0 := min_le_left _ _
  have hDU : [[-δ, R]] ×ℂ [[-R, R]] ⊆ U := by
    intro z hz
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hz
    by_cases h0 : 0 ≤ z.re
    · exact hK0U (by
        rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        exact ⟨⟨h0, hz.1.2⟩, hz.2⟩)
    · apply hthick
      refine Metric.mem_cthickening_of_dist_le z ((z.im : ℂ) * I) δ0 _ ?_ ?_
      · rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          mul_im, add_zero]
        exact ⟨⟨le_rfl, hR.le⟩, hz.2⟩
      · rw [Complex.dist_eq]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith [hz.1.1]
  have hDc : IsCompact ([[-δ, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hDc.exists_bound_of_continuousOn (hG.continuousOn.mono hDU)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGM : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]], ‖G z‖ ≤ M :=
    fun z hz => (hM0 z hz).trans (le_max_left _ _)
  refine ⟨6 * M * δ / R ^ 2 + 10 * M * R / δ, δ, hδ, fun X hX => ?_⟩
  set L := Real.log X with hLdef
  have hL : 0 < L := Real.log_pos hX
  have hX1 : 1 ≤ X := hX.le
  set f : ℂ → ℂ := fun z => G z * KN L R z / z with hfdef
  set g : ℂ → ℂ := fun z => GX a X z * KN L R z / z with hgdef
  have hP1 : RI f (-δ) R (-R) R = 2 * Real.pi * I * G 0 := by
    have := RI_pole (H := fun z => G z * KN L R z) hδ hR hδR hU hDU
      (hG.mul (KN_differentiable L R).differentiableOn)
    rw [KN_zero, mul_one] at this
    exact this
  have hP2 : RI g (-R) R (-R) R = 2 * Real.pi * I * GX a X 0 := by
    have := RI_pole (H := fun z => GX a X z * KN L R z) hR hR le_rfl isOpen_univ (subset_univ _)
      ((GX_differentiable hmeas hbd hX1).mul (KN_differentiable L R)).differentiableOn
    rw [KN_zero, mul_one] at this
    exact this
  have hfc : ContinuousOn f ([[-δ, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((hG.continuousOn.mono (sdiff_subset.trans hDU)).mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hgc : ContinuousOn g ([[-R, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((GX_differentiable hmeas hbd hX1).continuous.continuousOn.mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hR0 : R ≠ 0 := hR.ne'
  have hmR0 : (-R) ≠ 0 := by linarith
  have hmRm : (-R) ∈ [[-R, R]] := left_mem_uIcc
  have hRm : R ∈ [[-R, R]] := right_mem_uIcc
  have hRmD : R ∈ [[-δ, R]] := right_mem_uIcc
  have hRδ : -R ≤ -δ := by linarith
  
  have fb1 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have fb2 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have ft1 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have ft2 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have gb1 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have gb2 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have gt1 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have gt2 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have fr : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hfc (fun y hy => memv hRmD hy hR0)
  have gr : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hgc (fun y hy => memv hRm hy hR0)
  
  unfold RI at hP1 hP2
  rw [← intervalIntegral.integral_add_adjacent_intervals fb1 fb2,
    ← intervalIntegral.integral_add_adjacent_intervals ft1 ft2] at hP1
  rw [← intervalIntegral.integral_add_adjacent_intervals gb1 gb2,
    ← intervalIntegral.integral_add_adjacent_intervals gt1 gt2] at hP2
  have hA1 := intervalIntegral.integral_sub fb2 gb2
  have hA2 := intervalIntegral.integral_sub ft2 gt2
  have hA3 := intervalIntegral.integral_sub fr gr
  have key : 2 * Real.pi * I * (G 0 - GX a X 0) =
      ((∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))) -
        (∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))) +
        I * (∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I)))) +
      ((∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-δ)..0, f (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I))) -
      ((∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-R)..0, g (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I))) := by
    rw [mul_sub, ← hP1, ← hP2, hA1, hA2, hA3]
    ring
  
  have hRpos2 : 0 < R ^ 2 := by positivity
  have pA : ∀ z : ℂ, 0 < z.re → z.re ≤ R → |z.im| = R → ‖f z - g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1]; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1 hX1) (q_top hR h3 (by rw [abs_of_pos h1]; exact h2))
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    calc _ ≤ _ := this
      _ = 3 * B / R ^ 2 := by rw [abs_of_pos h1]; have := h1.ne'; field_simp
  have pAv : ∀ z : ℂ, z.re = R → |z.im| ≤ R → ‖f z - g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : 0 < z.re := h1 ▸ hR
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1']; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1' hX1) (q_box hR (by rw [h1, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_of_pos hR] at this; exact this) hR (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1]; field_simp
  have pH : ∀ z : ℂ, -R ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨h1, by linarith⟩
    have hzn : R ≤ ‖z‖ := by rw [← h3]; exact abs_im_le_norm z
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
        (head_bound_exp hbd h2 hX1) (q_top hR h3 hzR) hzn hR (by positivity)
      calc _ ≤ _ := this
        _ = 3 * B / R ^ 2 := by
          rw [abs_of_neg h2]; have : z.re ≠ 0 := by linarith
          field_simp
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z) le_rfl (q_top hR h3 hzR) hzn hR
        (by positivity)
      rw [h2] at this
      simp only [abs_zero, mul_zero, zero_div] at this
      exact this.trans (by positivity)
  have pHv : ∀ z : ℂ, z.re = -R → |z.im| ≤ R → ‖g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : z.re < 0 := by linarith
    have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
      (head_bound_exp hbd h1' hX1) (q_box hR (by rw [h1, abs_neg, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hR] at this; exact this) hR
      (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1, neg_neg]; field_simp
  have pF : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖f z‖ ≤ 3 * M / (R ^ 2 * L) := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨h1, by linarith⟩, abs_le.mp h3.le⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (z.re * L) :=
      mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP (q_top hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := abs_mul_exp_le h2 hL
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 3 * M / R ^ 2 * (|z.re| * Real.exp (z.re * L)) := by field_simp
      _ ≤ 3 * M / R ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * M / (R ^ 2 * L) := by field_simp
  have pFv : ∀ z : ℂ, z.re = -δ → |z.im| ≤ R → ‖f z‖ ≤ 5 * M * Real.exp (-(δ * L)) / δ := by
    intro z h1 h3
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h3⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (-(δ * L)) := by
      rw [h1, neg_mul]
      exact mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP
      (q_box hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * Real.exp (-(δ * L)) / δ := by ring
  
  have habsR : |(-R)| = R := by rw [abs_neg, abs_of_pos hR]
  have n1 : ‖∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2) (by simpa using habsR))
  have n2 : ‖∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n3 : ‖∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I))‖ ≤
      5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pAv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n4 : ‖∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n5 : ‖∫ x in (-δ)..0, f (x + (R : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n6 : ‖∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I)‖ ≤
      5 * M * Real.exp (-(δ * L)) / δ * (R - -R) :=
    nb (by linarith) (fun y hy => pFv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n7 : ‖∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n8 : ‖∫ x in (-R)..0, g (x + (R : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n9 : ‖∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I)‖ ≤ 5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pHv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have hnorm : ‖2 * Real.pi * I * (G 0 - GX a X 0)‖ = 2 * Real.pi * ‖G 0 - GX a X 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [← hnorm, key]
  refine (norm9 _ _ _ _ _ _ _ _ _).trans ?_
  set e := Real.exp (-(δ * L)) with hedef
  have he : 0 ≤ e := (Real.exp_pos _).le
  have c1 : 3 * B / R ^ 2 * (R - 0) = 3 * B / R := by field_simp; ring
  have c3 : 5 * B / R ^ 2 * (R - -R) = 10 * B / R := by field_simp; ring
  have c7 : 3 * B / R ^ 2 * (0 - -R) = 3 * B / R := by field_simp; ring
  have c4 : 3 * M / (R ^ 2 * L) * (0 - -δ) = 3 * M * δ / R ^ 2 / L := by field_simp; ring
  have c6 : 5 * M * e / δ * (R - -R) = 10 * M * R / δ * e := by field_simp; ring
  have hCL : (6 * M * δ / R ^ 2 + 10 * M * R / δ) / L =
      6 * M * δ / R ^ 2 / L + 10 * M * R / δ / L := add_div _ _ _
  have hCe : (6 * M * δ / R ^ 2 + 10 * M * R / δ) * e =
      6 * M * δ / R ^ 2 * e + 10 * M * R / δ * e := add_mul _ _ _
  have p1 : 0 ≤ 10 * M * R / δ / L := by positivity
  have p2 : 0 ≤ 6 * M * δ / R ^ 2 * e := by positivity
  have c32 : 32 * B / R = 3 * B / R + 3 * B / R + 10 * B / R + 3 * B / R + 3 * B / R +
      10 * B / R := by ring
  have c44 : 6 * M * δ / R ^ 2 / L = 3 * M * δ / R ^ 2 / L + 3 * M * δ / R ^ 2 / L := by ring
  linarith

end core

section newmanthm

variable {a : ℝ → ℝ} {B : ℝ}

theorem newman (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := newman_core hmeas hbd hU hHP hG hGeq hR
  have hT : Tendsto (fun X => C / Real.log X + C * Real.exp (-(δ * Real.log X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => C / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun X => Real.exp (-(δ * Real.log X))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_log_atTop.const_mul_atTop hδ)
    simpa using h1.add (h2.const_mul C)
  have hev := (hT.eventually (gt_mem_nhds hpe)).and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨hE, hX1⟩ := hN X hX
  have h32 : 32 * B / R < Real.pi * ε := by
    rw [hRdef, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := hb X hX1
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [Real.pi_pos]

theorem newman_real (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (newman hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [Function.comp, GX]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]

end newmanthm

section tauberian

theorem taub {S : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hmono : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c) := by
  set F : ℝ → ℝ := fun x => (S x / x - c) / x with hF
  set I : ℝ → ℝ := fun X => ∫ x in (1 : ℝ)..X, F x with hIdef
  have hii : ∀ p q : ℝ, 0 < p → 0 < q → IntervalIntegrable F volume p q := by
    intro p q hp hq
    have h0 : ∀ x ∈ [[p, q]], x ≠ 0 := by
      intro x hx
      rcases le_total p q with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    have h1 : IntervalIntegrable (fun x => S x * (x⁻¹ * x⁻¹)) volume p q :=
      (hmono.intervalIntegrable).mul_continuousOn
        ((continuousOn_inv₀.mono (fun x hx => h0 x hx)).mul
          (continuousOn_inv₀.mono (fun x hx => h0 x hx)))
    have h2 : IntervalIntegrable (fun x : ℝ => c * x⁻¹) volume p q :=
      (ContinuousOn.intervalIntegrable
        (continuousOn_const.mul (continuousOn_inv₀.mono (fun x hx => h0 x hx))))
    refine (h1.sub h2).congr ?_
    intro x _
    simp only [hF]
    ring
  have hdiff : ∀ p q : ℝ, 1 ≤ p → 1 ≤ q → I q - I p = ∫ x in p..q, F x := by
    intro p q hp hq
    exact intervalIntegral.integral_interval_sub_left (hii 1 q one_pos (by linarith))
      (hii 1 p one_pos (by linarith))
  have hC : ∀ μ : ℝ, 0 < μ → Tendsto (fun x => I (μ * x) - I x) atTop (𝓝 0) := by
    intro μ hμ
    have := (hI.comp (tendsto_id.const_mul_atTop hμ)).sub hI
    simpa using this
  
  have up : ∀ ε > 0, ∀ᶠ x in atTop, S x / x ≤ c + ε := by
    intro ε hε
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := (c + ε) / μ - c with hd
    have hdpos : 0 < d := by
      rw [hd, sub_pos, lt_div_iff₀ hμ0, hμ]
      field_simp
      nlinarith
    set κ := d * (μ - 1) / μ with hκ
    have hκpos : 0 < κ := by positivity
    obtain ⟨x, hxS, hxC, hx1⟩ :=
      (h.and_eventually (((hC μ hμ0).eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop 1))).exists
    have hx0 : 0 < x := by linarith
    have hxS' : (c + ε) * x < S x := by
      rw [not_le, lt_div_iff₀ hx0] at hxS; exact hxS
    have hxle : x ≤ μ * x := by nlinarith
    have hge : κ ≤ ∫ t in x..μ * x, F t := by
      have hm := intervalIntegral.integral_mono_on hxle
        (intervalIntegrable_const (c := d / (μ * x))) (hii x (μ * x) hx0 (by positivity)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans (le_of_eq ?_) hm
        rw [hκ]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : (c + ε) * x < S t := lt_of_lt_of_le hxS' (hmono ht.1)
        have h2 : d ≤ S t / t - c := by
          rw [hd, sub_le_sub_iff_right, div_le_div_iff₀ hμ0 ht0]
          have : (c + ε) * t ≤ (c + ε) * (μ * x) := by
            apply mul_le_mul_of_nonneg_left ht.2; linarith
          nlinarith
        have h3 : d / (μ * x) ≤ d / t := div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        have h4 : d / t ≤ (S t / t - c) / t := div_le_div_of_nonneg_right h2 ht0.le
        simp only [hF]
        linarith
    have := hdiff x (μ * x) hx1 (by nlinarith)
    simp only [hIdef] at hxC this
    linarith
  
  have lo : ∀ ε > 0, ε < c → ∀ᶠ x in atTop, c - ε ≤ S x / x := by
    intro ε hε hεc
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := c - (c - ε) * μ with hd
    have hdpos : 0 < d := by
      rw [hd, hμ]
      have : (c - ε) * (1 + ε / (2 * c)) = c - ε / 2 - ε ^ 2 / (2 * c) := by field_simp; ring
      rw [this]
      have : 0 < ε ^ 2 / (2 * c) := by positivity
      linarith
    set κ := d * (1 - μ⁻¹) with hκ
    have hκpos : 0 < κ := by
      have : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
      have : 0 < 1 - μ⁻¹ := by linarith
      positivity
    have hC' : Tendsto (fun y => I (μ⁻¹ * y) - I y) atTop (𝓝 0) := hC μ⁻¹ (inv_pos.mpr hμ0)
    obtain ⟨y, hyS, hyC, hy1⟩ :=
      (h.and_eventually ((hC'.eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop μ))).exists
    have hy0 : 0 < y := by linarith
    set x := μ⁻¹ * y with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : 1 ≤ x := by
      rw [hxdef, ← div_eq_inv_mul, le_div_iff₀ hμ0]; linarith
    have hyx : y = μ * x := by rw [hxdef]; field_simp
    have hyS' : S y < (c - ε) * y := by
      rw [not_le, div_lt_iff₀ hy0] at hyS; exact hyS
    have hxle : x ≤ y := by rw [hyx]; nlinarith
    have hle : ∫ t in x..y, F t ≤ -κ := by
      have hm := intervalIntegral.integral_mono_on hxle (hii x y hx0 hy0)
        (intervalIntegrable_const (c := -d / y)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans hm (le_of_eq ?_)
        rw [hκ, hyx]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : S t < (c - ε) * y := lt_of_le_of_lt (hmono ht.2) hyS'
        have hyt : y ≤ μ * t := by rw [hyx]; nlinarith [ht.1]
        have h2 : S t / t - c ≤ -d := by
          rw [hd, div_sub' ht0.ne', div_le_iff₀ ht0]
          have : (c - ε) * y ≤ (c - ε) * (μ * t) :=
            mul_le_mul_of_nonneg_left hyt (by linarith)
          nlinarith
        have h3 : (S t / t - c) / t ≤ -d / t := div_le_div_of_nonneg_right h2 ht0.le
        have h4 : -d / t ≤ -d / y := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        simp only [hF]
        linarith
    have := hdiff x y hx1 (by linarith)
    simp only [hIdef] at hyC this
    linarith
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := min ((c - a') / 2) (c / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hεc : ε < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hεa : ε < c - a' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [lo ε hε0 hεc] with x hx
    linarith
  · intro a' ha'
    filter_upwards [up ((a' - c) / 2) (by linarith)] with x hx
    linarith

end tauberian

section application

open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter

variable {q : ℕ}

noncomputable def psiAP (b : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass b k

theorem psiAP_nonneg (b : ZMod q) (x : ℝ) : 0 ≤ psiAP b x :=
  Finset.sum_nonneg fun k _ => residueClass_nonneg b k

theorem psiAP_mono (b : ZMod q) : Monotone (psiAP b) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k

theorem Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem psiAP_le (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, psiAP, Icc_one_eq_Ioc_zero]
  exact Finset.sum_le_sum fun k _ => residueClass_le b k

theorem psiAP_measurable (b : ZMod q) : Measurable (psiAP b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, residueClass b k)).comp
    Nat.measurable_floor

theorem psiAP_div_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (psiAP_nonneg b x) hx0.le), div_le_iff₀ hx0]
  exact psiAP_le b hx0.le

theorem A_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h1 := psiAP_div_bound b hx
  have h2 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc _ ≤ |psiAP b x / x| + |(q.totient : ℝ)⁻¹| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h2]; linarith

theorem A_measurable (b : ZMod q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) :=
  ((psiAP_measurable b).div measurable_id).sub measurable_const

variable [NeZero q]

def Uq (q : ℕ) [NeZero q] : Set ℂ :=
  {z | z + 1 ≠ 0} ∩ {z | LFunctionTrivChar₁ q (z + 1) ≠ 0} ∩
    ⋂ χ ∈ {χ : DirichletCharacter ℂ q | χ ≠ 1}, {z | LFunction χ (z + 1) ≠ 0}

theorem Uq_open : IsOpen (Uq q) := by
  refine ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun ((differentiable_LFunctionTrivChar₁ q).continuous.comp (by fun_prop))
      continuous_const)).inter ?_
  refine Set.Finite.isOpen_biInter (Set.toFinite _) fun χ hχ => ?_
  exact isOpen_ne_fun ((differentiable_LFunction hχ).continuous.comp (by fun_prop))
    continuous_const

theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · exact LFunctionTrivChar₁_apply_one_ne_zero q
  · simp only [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)

theorem mem_Uq {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, LFunctionTrivChar₁_ne_zero hs⟩, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simp only [mem_iInter₂, mem_ofPred_eq]
    intro χ hχ
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

noncomputable def Gq (b : ZMod q) (z : ℂ) : ℂ :=
  (LFunctionResidueClassAux b (z + 1) - (q.totient : ℂ)⁻¹) / (z + 1)

theorem aux_differentiableAt (b : ZMod q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s := by
  unfold LFunctionResidueClassAux
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div _ (differentiable_LFunctionTrivChar₁ q s) h1
    exact (((differentiable_LFunctionTrivChar₁ q).analyticAt s).deriv.differentiableAt).neg
  · apply DifferentiableAt.fun_sum
    intro χ hχ
    have hχ1 : χ ≠ 1 := by simpa using hχ
    apply DifferentiableAt.div _ (differentiable_LFunction hχ1 s) (h2 χ hχ1)
    exact (((differentiable_LFunction hχ1).analyticAt s).deriv.differentiableAt).const_mul _

theorem Gq_differentiableOn (b : ZMod q) : DifferentiableOn ℂ (Gq b) (Uq q) := by
  intro z hz
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  simp only [mem_iInter₂, mem_ofPred_eq] at hz1 hz2 hz3
  apply DifferentiableAt.differentiableWithinAt
  unfold Gq
  have hD : DifferentiableAt ℂ
      (fun w => LFunctionResidueClassAux b (w + 1) - (q.totient : ℂ)⁻¹) z :=
    ((aux_differentiableAt b hz2 hz3).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)).sub_const _
  exact hD.div (by fun_prop) hz1

theorem Gq_eq (b : ZMod q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z := by
  set s := z + 1 with hsdef
  have hs : 1 < s.re := by simp [hsdef]; linarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hre : (-z - 1).re < -1 := by simp; linarith
  have I1 : IntegrableOn (fun t : ℝ => ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    integrableOn_integrand ((psiAP_measurable b).div measurable_id)
      (fun x hx => psiAP_div_bound b hx) hz le_rfl
  have I2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have h1 : Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z =
      (∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) -
        ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) := by
    unfold Gint
    rw [← integral_sub I1 I2]
    congr 1; ext t; push_cast; ring
  have h2 : ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) =
      ((q.totient : ℝ)⁻¹ : ℂ) / z := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
    simp only [ofReal_one, one_cpow, sub_add_cancel]
    field_simp
  have h3 : ∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
        (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by simp at ht; linarith)
    have e : -(s + 1) = (-z - 1) - 1 := by rw [hsdef]; ring
    simp only [e, cpow_sub _ _ ht0, cpow_one, psiAP]
    push_cast
    field_simp
  have hS : LSeriesSummable (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one b).trans_lt (by exact_mod_cast hs))
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((psiAP b n : ℝ) : ℂ) := by
      simp [psiAP, Nat.floor_natCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiAP_nonneg b _),
      Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact psiAP_le b (Nat.cast_nonneg _)
  have h4 := LSeries_eq_mul_integral (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) zero_le_one hs hS hO
  have h5 := eqOn_LFunctionResidueClassAux hb (show s ∈ {s : ℂ | 1 < s.re} from hs)
  simp only at h5
  have hsz : s - 1 = z := by rw [hsdef]; ring
  rw [hsz] at h5
  rw [h1, h2, h3]
  unfold Gq
  rw [← hsdef, h5, h4]
  push_cast
  field_simp
  ring

theorem tendsto_psiAP (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  exact taub hc (psiAP_mono b)
    (newman_real (A_measurable b) (fun x hx => A_bound b hx) Uq_open (fun z hz => mem_Uq hz)
      (Gq_differentiableOn b) (fun z hz => Gq_eq b hb hz))

end application

section pnt

theorem psiAP_one (x : ℝ) : psiAP (1 : ZMod 1) x = Chebyshev.psi x := by
  rw [psiAP, Chebyshev.psi, Icc_one_eq_Ioc_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 1) = 1}) (Subsingleton.elim _ _) _

theorem tendsto_psi_div : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have := tendsto_psiAP (q := 1) (1 : ZMod 1) isUnit_one
  simpa [psiAP_one] using this

theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h0 : Tendsto (fun x => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => C / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      calc (Chebyshev.psi x - Chebyshev.theta x) / x ≤ C * Real.sqrt x / x :=
            div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / Real.sqrt x := by
            rw [div_eq_div_iff hx.ne' hs.ne', mul_assoc, hsq]
  have := tendsto_psi_div.sub h0
  simp only [sub_zero] at this
  refine this.congr fun x => ?_
  ring


end pnt
end OMAPNT
end kitPNT


open Filter
open scoped Topology
lemma dyadic_pnt_of_theta_limit
    (h : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (𝓝 1)) :
    Tendsto (fun N : ℕ => (Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) / (N : ℝ))
      atTop (𝓝 1) := by
  have hn : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have htwo : Tendsto (fun N : ℕ => 2 * (N : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 2)).mpr hn
  have ht := ((h.comp htwo).const_mul 2).sub (h.comp hn)
  norm_num at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hn0 : (N : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hN)
  field_simp
  <;> ring

theorem dyadic_pnt_verified : Tendsto (fun N : ℕ => (Chebyshev.theta (2 * (N : ℝ)) - Chebyshev.theta (N : ℝ)) / (N : ℝ)) atTop (𝓝 1) := dyadic_pnt_of_theta_limit OMAPNT.tendsto_theta_div
end PNTBundle

open Filter Topology MeasureTheory
open OMA.S_oeis_a064337 (primeAt primeAtLeast)
open OMA.R_oeis_a064337_R1 (H1)

/-! ### L1: `primeAt` is the zero-based enumeration of the primes

Proof ported from `proofs/oeis-a064337.R1.H2.R1.H2.lean` (lefttosolve main),
identical statement; only the privacy of the name is carried over. -/
private theorem primeAt_eq_nth (i : ℕ) : primeAt i = Nat.nth Nat.Prime i := by
  induction i with
  | zero => exact Nat.nth_prime_zero_eq_two.symm
  | succ i ih =>
    rw [primeAt, ih]
    let p := Nat.nth Nat.Prime i
    let q := Nat.nth Nat.Prime (i + 1)
    change primeAtLeast (p + 1) = q
    have hpq : p < q := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
    apply le_antisymm (Nat.find_min' (Nat.exists_infinite_primes (p + 1))
      ⟨hpq, Nat.prime_nth_prime (i + 1)⟩)
    by_contra! h
    have hs : p + 1 ≤ primeAtLeast (p + 1) ∧ (primeAtLeast (p + 1)).Prime :=
      Nat.find_spec (Nat.exists_infinite_primes (p + 1))
    have hle : primeAtLeast (p + 1) ≤ p := Nat.le_nth_of_lt_nth_succ h hs.2
    omega

/-! ### L2: the Prime Number Theorem in `θ` form

`theta_asymptotic` is `OMAPNT.tendsto_theta_div`, from the ported PNT bundle above.  As a check
of the interface, the lemmas just below also prove that this `θ`-form is EQUIVALENT to the
`ψ`-form `ψ x / x → 1` (Mathlib: `ψ - θ = O(√x log x) = o(x)`), so the ported statement is the
standard PNT and either form would do. -/

/-- `log x / √x → 0`. -/
private lemma log_div_sqrt_tendsto_zero :
    Tendsto (fun x : ℝ => Real.log x / Real.sqrt x) atTop (nhds 0) := by
  have hlog_id : Tendsto (fun u : ℝ => Real.log u / u) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hcomp : Tendsto (fun x : ℝ => Real.log (Real.sqrt x) / Real.sqrt x) atTop (nhds 0) :=
    hlog_id.comp Real.tendsto_sqrt_atTop
  have hdouble : Tendsto (fun x : ℝ => 2 * (Real.log (Real.sqrt x) / Real.sqrt x))
      atTop (nhds 0) := by simpa using hcomp.const_mul 2
  refine hdouble.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [Real.log_sqrt hx.le]
  field_simp

/-- `(ψ x - θ x) / x → 0`. -/
private lemma psi_sub_theta_div_tendsto_zero :
    Tendsto (fun x : ℝ => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (nhds 0) := by
  have habs : Tendsto (fun x : ℝ => |(Chebyshev.psi x - Chebyshev.theta x) / x|)
      atTop (nhds 0) := by
    refine squeeze_zero' (g := fun x : ℝ => 2 * (Real.log x / Real.sqrt x)) ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : (0 : ℝ) < x := by linarith
      rw [abs_div, abs_of_pos hx0, div_le_iff₀ hx0]
      calc |Chebyshev.psi x - Chebyshev.theta x| ≤ 2 * Real.sqrt x * Real.log x :=
            Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log hx
        _ = (2 * (Real.log x / Real.sqrt x)) * x := by
            have hs : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx0).ne'
            field_simp
            rw [Real.sq_sqrt hx0.le]
            ring
    · simpa using log_div_sqrt_tendsto_zero.const_mul 2
  have hnorm : Tendsto (fun x : ℝ => ‖(Chebyshev.psi x - Chebyshev.theta x) / x‖)
      atTop (nhds 0) := by
    simpa [Real.norm_eq_abs, abs_div] using habs
  exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm

/-- The `θ`- and `ψ`-forms of PNT are equivalent because `ψ - θ = O(√x log x) = o(x)`
(`Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log`). -/
theorem theta_asymptotic_iff_psi :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1) ↔
      Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (nhds 1) := by
  have hdiff := psi_sub_theta_div_tendsto_zero
  constructor
  · intro h
    have hadd : Tendsto (fun x : ℝ => (Chebyshev.theta x / x)
        + (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (nhds 1) := by
      simpa using h.add hdiff
    refine hadd.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx0 : x ≠ 0 := hx.ne'
    field_simp
    ring
  · intro h
    have hsub : Tendsto (fun x : ℝ => (Chebyshev.psi x / x)
        - (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (nhds 1) := by
      simpa using h.sub hdiff
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hx0 : x ≠ 0 := hx.ne'
    field_simp
    ring


/-- L2 = PNT: `θ x = ∑_{p ≤ x} log p` satisfies `θ x ~ x`.
Not in Mathlib (only explicit Chebyshev bounds are); this supplies the PNT input used below. -/
private lemma theta_asymptotic :
    Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1) :=
  OMAPNT.tendsto_theta_div

/-! ### L3: from `θ x ~ x` to `π x ~ x / log x` -/

/-- L3: Abel summation with `f = log`, `c = 1_Primes`, plus `θ x ~ x`, gives
`π x * log x / x → 1`. -/
private lemma pi_asymptotic_of_theta
    (hθ : Tendsto (fun x : ℝ => Chebyshev.theta x / x) atTop (nhds 1)) :
    Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (nhds 1) := by
  -- Abel summation (Mathlib's `theta_eq_primeCounting_mul_log_sub_integral`) is available in the
  -- sharp form `π ⌊x⌋ - θ x / log x = O(x / log x ^ 2)`.
  have hO : (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x)
      =O[atTop] (fun x : ℝ => x / Real.log x ^ 2) :=
    Chebyshev.primeCounting_sub_theta_div_log_isBigO
  -- Multiply by `log x / x`: the error term is `O(1 / log x)`, hence tends to `0`.
  have hbig : (fun x : ℝ => ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x)
        * (Real.log x / x)) =O[atTop] (fun x : ℝ => (Real.log x)⁻¹) := by
    refine (hO.mul (Asymptotics.isBigO_refl (fun x : ℝ => Real.log x / x) atTop)).congr'
      (Filter.EventuallyEq.refl _ _) ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have hx0 : x ≠ 0 := by linarith
    have hlog : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
    field_simp
  have hE : Tendsto (fun x : ℝ => ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x)
        * (Real.log x / x)) atTop (nhds 0) := by
    have h1 : (fun x : ℝ => (Real.log x)⁻¹) =o[atTop] (fun _ : ℝ => (1 : ℝ)) :=
      (Asymptotics.isLittleO_one_iff ℝ).mpr Real.tendsto_log_atTop.inv_tendsto_atTop
    exact (Asymptotics.isLittleO_one_iff ℝ).mp (hbig.trans_isLittleO h1)
  -- Add `θ x / x`, which tends to `1` by hypothesis.
  have hsum : Tendsto (fun x : ℝ => ((Nat.primeCounting ⌊x⌋₊ : ℝ) - Chebyshev.theta x / Real.log x)
        * (Real.log x / x) + Chebyshev.theta x / x) atTop (nhds 1) := by
    have := hE.add hθ
    simpa using this
  -- The sum is exactly `π ⌊x⌋ * log x / x` for `x > 1`.
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : x ≠ 0 := by linarith
  have hlog : Real.log x ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by linarith) (by linarith)
  field_simp
  ring


/-! ### L4: Abel summation, `∑_{p ≤ x} p = x π x - ∫_0^x π` -/

/-- L4 (Abel summation, `c = 1_Primes`, `f = id`):
`∑_{p ≤ x} p = x π x - ∫_0^x π t dt`. -/
private theorem w4_filter_Ioc_eq_Icc (N : ℕ) :
    (Finset.Ioc 0 N).filter Nat.Prime = (Finset.Icc 0 N).filter Nat.Prime := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨-, h2⟩, hp⟩
    exact ⟨⟨Nat.zero_le k, h2⟩, hp⟩
  · rintro ⟨⟨-, h2⟩, hp⟩
    exact ⟨⟨by have := hp.two_le; omega, h2⟩, hp⟩

/-- The Abel sum of the indicator of the primes is the number of primes up to `N`. -/
private theorem w4_sum_c_eq_primeCounting (N : ℕ) :
    (∑ k ∈ Finset.Icc 0 N, (if k.Prime then (1 : ℝ) else 0)) = (Nat.primeCounting N : ℝ) := by
  have h1 : (∑ k ∈ Finset.Icc 0 N, (if k.Prime then (1 : ℝ) else 0))
      = ((Finset.Icc 0 N).filter Nat.Prime).card := by
    simp [Finset.sum_boole]
  rw [h1, ← Nat.primesLE_card_eq_primeCounting N, ← w4_filter_Ioc_eq_Icc N,
    Nat.primesLE_eq_filter_Ioc_zero]

/-- The weighted Abel sum over the primes is the sum of the primes themselves. -/
private theorem w4_sum_mul_c (N : ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 0 N, g k * (if k.Prime then (1 : ℝ) else 0))
      = ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime, g p := by
  rw [w4_filter_Ioc_eq_Icc, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hp : k.Prime <;> simp [hp]

private lemma sum_primes_eq (x : ℝ) (hx : 0 ≤ x) :
    (∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (p : ℝ))
      = x * (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in Set.Ioc 0 x, (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
  have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) x, DifferentiableAt ℝ (fun t : ℝ => t) t :=
    fun t _ => differentiableAt_id
  have hint : IntegrableOn (deriv (fun t : ℝ => t)) (Set.Icc (0 : ℝ) x) := by
    rw [deriv_id'']
    exact integrableOn_const measure_Icc_lt_top.ne
  have hmain := sum_mul_eq_sub_integral_mul (c := fun k : ℕ => if k.Prime then (1 : ℝ) else 0)
    (f := fun t : ℝ => t) hx hdiff hint
  have hLHS : (∑ k ∈ Finset.Icc 0 ⌊x⌋₊,
        (fun t : ℝ => t) k * (if k.Prime then (1 : ℝ) else 0))
      = ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (p : ℝ) := by
    simpa only using w4_sum_mul_c ⌊x⌋₊ (fun k => (k : ℝ))
  have hsum : (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (if k.Prime then (1 : ℝ) else 0))
      = (Nat.primeCounting ⌊x⌋₊ : ℝ) := w4_sum_c_eq_primeCounting ⌊x⌋₊
  have hInt : (∫ t in Set.Ioc 0 x,
        deriv (fun t : ℝ => t) t
          * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k.Prime then (1 : ℝ) else 0)))
      = ∫ t in Set.Ioc 0 x, (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
    apply integral_congr_ae
    filter_upwards with t
    rw [deriv_id'', w4_sum_c_eq_primeCounting]
    simp
  rw [hLHS, hsum, hInt] at hmain
  simpa using hmain


/-! ### L5: `∑_{p ≤ x} p ~ x^2 / (2 log x)` from `π x ~ x/log x` and L4 -/

namespace l5

/-! ### The Abel summation identity -/

private theorem l5_filter_Ioc_eq_Icc (N : ℕ) :
    (Finset.Ioc 0 N).filter Nat.Prime = (Finset.Icc 0 N).filter Nat.Prime := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨-, h2⟩, hp⟩
    exact ⟨⟨Nat.zero_le k, h2⟩, hp⟩
  · rintro ⟨⟨-, h2⟩, hp⟩
    exact ⟨⟨by have := hp.two_le; omega, h2⟩, hp⟩

private theorem l5_sum_c_eq_primeCounting (N : ℕ) :
    (∑ k ∈ Finset.Icc 0 N, (if k.Prime then (1 : ℝ) else 0)) = (Nat.primeCounting N : ℝ) := by
  have h1 : (∑ k ∈ Finset.Icc 0 N, (if k.Prime then (1 : ℝ) else 0))
      = ((Finset.Icc 0 N).filter Nat.Prime).card := by
    simp [Finset.sum_boole]
  rw [h1, ← Nat.primesLE_card_eq_primeCounting N, ← l5_filter_Ioc_eq_Icc N,
    Nat.primesLE_eq_filter_Ioc_zero]

private theorem l5_sum_mul_c (N : ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 0 N, g k * (if k.Prime then (1 : ℝ) else 0))
      = ∑ p ∈ (Finset.Ioc 0 N).filter Nat.Prime, g p := by
  rw [l5_filter_Ioc_eq_Icc, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hp : k.Prime <;> simp [hp]

private theorem l5_abel (x : ℝ) (hx : 0 ≤ x) :
    (∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (p : ℝ))
      = x * (Nat.primeCounting ⌊x⌋₊ : ℝ) - ∫ t in Set.Ioc 0 x, (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
  have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) x, DifferentiableAt ℝ (fun t : ℝ => t) t :=
    fun t _ => differentiableAt_id
  have hint : IntegrableOn (deriv (fun t : ℝ => t)) (Set.Icc (0 : ℝ) x) := by
    rw [deriv_id'']
    exact integrableOn_const measure_Icc_lt_top.ne
  have hmain := sum_mul_eq_sub_integral_mul (c := fun k : ℕ => if k.Prime then (1 : ℝ) else 0)
    (f := fun t : ℝ => t) hx hdiff hint
  have hLHS : (∑ k ∈ Finset.Icc 0 ⌊x⌋₊,
        (fun t : ℝ => t) k * (if k.Prime then (1 : ℝ) else 0))
      = ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (p : ℝ) := by
    simpa only using l5_sum_mul_c ⌊x⌋₊ (fun k => (k : ℝ))
  have hsum : (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (if k.Prime then (1 : ℝ) else 0))
      = (Nat.primeCounting ⌊x⌋₊ : ℝ) := l5_sum_c_eq_primeCounting ⌊x⌋₊
  have hInt : (∫ t in Set.Ioc 0 x,
        deriv (fun t : ℝ => t) t
          * (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, (if k.Prime then (1 : ℝ) else 0)))
      = ∫ t in Set.Ioc 0 x, (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
    apply integral_congr_ae
    filter_upwards with t
    rw [deriv_id'', l5_sum_c_eq_primeCounting]
    simp
  rw [hLHS, hsum, hInt] at hmain
  simpa using hmain

/-! ### Elementary estimate: `∫_T^x t / log t ≤ x^2/(2 log x) / (1 - 1/(2 log T))` -/

private theorem l5_contOn_div_log {T x : ℝ} (hT : 1 < T) :
    ContinuousOn (fun t : ℝ => t / Real.log t) (Set.Icc T x) := by
  refine ContinuousOn.div continuousOn_id (Real.continuousOn_log.mono ?_) ?_
  · intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith [ht.1]
  · intro t ht
    exact ne_of_gt (Real.log_pos (by linarith [ht.1]))

private theorem l5_contOn_div_log_sq {T x : ℝ} (hT : 1 < T) :
    ContinuousOn (fun t : ℝ => t / (Real.log t) ^ 2) (Set.Icc T x) := by
  have hlog : ContinuousOn (fun t : ℝ => (Real.log t) ^ 2) (Set.Icc T x) :=
    (Real.continuousOn_log.mono (by
      intro t ht
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith [ht.1])).pow 2
  exact ContinuousOn.div continuousOn_id hlog fun t ht =>
    pow_ne_zero 2 (ne_of_gt (Real.log_pos (by linarith [ht.1])))

/-- The antiderivative of `t / log t` up to the `t / (2 log t ^ 2)` term. -/
private theorem l5_integral_selfbound {T x : ℝ} (hT : 1 < T) (hTx : T ≤ x) :
    ∫ t in T..x, t / Real.log t
      = x ^ 2 / (2 * Real.log x) - T ^ 2 / (2 * Real.log T)
        + (1 / 2) * ∫ t in T..x, t / (Real.log t) ^ 2 := by
  have hcont : ContinuousOn (fun s : ℝ => s ^ 2 / (2 * Real.log s)) (Set.Icc T x) := by
    refine ContinuousOn.div (continuousOn_id.pow 2) ?_ ?_
    · exact (Real.continuousOn_log.mono (by
        intro t ht
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [ht.1])).const_mul 2
    · intro t ht
      exact mul_ne_zero (by norm_num) (ne_of_gt (Real.log_pos (by linarith [ht.1])))
  have hderiv : ∀ t ∈ Set.Ioo T x,
      HasDerivAt (fun s : ℝ => s ^ 2 / (2 * Real.log s))
        (t / Real.log t - t / (2 * (Real.log t) ^ 2)) t := by
    intro t ht
    have ht1 : (1 : ℝ) < t := lt_trans hT ht.1
    have ht0 : t ≠ 0 := by linarith
    have hlog0 : Real.log t ≠ 0 := ne_of_gt (Real.log_pos ht1)
    have hnum : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hden : HasDerivAt (fun s : ℝ => 2 * Real.log s) (2 * (1 / t)) t := by
      simpa using (Real.hasDerivAt_log ht0).const_mul 2
    have hval : ((2 * t) * (2 * Real.log t) - t ^ 2 * (2 * (1 / t))) / (2 * Real.log t) ^ 2
        = t / Real.log t - t / (2 * (Real.log t) ^ 2) := by
      field_simp
    have hdiv := hnum.div hden (mul_ne_zero (by norm_num) hlog0)
    rw [hval] at hdiv
    exact hdiv
  have h1 : IntervalIntegrable (fun t : ℝ => t / Real.log t) volume T x :=
    (l5_contOn_div_log hT).intervalIntegrable_of_Icc hTx
  have h2 : IntervalIntegrable (fun t : ℝ => t / (Real.log t) ^ 2) volume T x :=
    (l5_contOn_div_log_sq hT).intervalIntegrable_of_Icc hTx
  have h3 : IntervalIntegrable (fun t : ℝ => t / (2 * (Real.log t) ^ 2)) volume T x := by
    have := h2.div_const 2
    refine this.congr ?_
    intro t _
    ring
  have hint : IntervalIntegrable
      (fun t : ℝ => t / Real.log t - t / (2 * (Real.log t) ^ 2)) volume T x :=
    h1.sub h3
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hTx hcont hderiv hint
  have hsplit : (∫ t in T..x, t / (2 * (Real.log t) ^ 2))
      = (1 / 2) * ∫ t in T..x, t / (Real.log t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [intervalIntegral.integral_sub h1 h3, hsplit] at h
  linarith

/-- Pointwise-to-integral comparison: `∫_T^x t / log t ^ 2 ≤ (1/log T) ∫_T^x t / log t`. -/
private theorem l5_int_log_sq_le {T x : ℝ} (hT : 1 < T) (hTx : T ≤ x) :
    ∫ t in T..x, t / (Real.log t) ^ 2 ≤ (1 / Real.log T) * ∫ t in T..x, t / Real.log t := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have h1 : IntervalIntegrable (fun t : ℝ => t / (Real.log t) ^ 2) volume T x :=
    (l5_contOn_div_log_sq hT).intervalIntegrable_of_Icc hTx
  have h2 : IntervalIntegrable (fun t : ℝ => (1 / Real.log T) * (t / Real.log t))
      volume T x :=
    ((l5_contOn_div_log hT).intervalIntegrable_of_Icc hTx).const_mul _
  have hmono := intervalIntegral.integral_mono_on hTx h1 h2 (f := fun t : ℝ => t / (Real.log t) ^ 2)
    (g := fun t : ℝ => (1 / Real.log T) * (t / Real.log t)) (fun t ht => ?_)
  · rwa [intervalIntegral.integral_const_mul] at hmono
  · have ht1 : (1 : ℝ) < t := lt_of_lt_of_le hT ht.1
    have hlogt : 0 < Real.log t := Real.log_pos ht1
    have hle : Real.log T ≤ Real.log t := Real.log_le_log (by linarith) ht.1
    have hinv : 1 / Real.log t ≤ 1 / Real.log T := one_div_le_one_div_of_le hlogT hle
    have htpos : 0 < t / Real.log t := div_pos (by linarith) hlogt
    calc t / (Real.log t) ^ 2 = (t / Real.log t) * (1 / Real.log t) := by field_simp
      _ ≤ (t / Real.log t) * (1 / Real.log T) := mul_le_mul_of_nonneg_left hinv (le_of_lt htpos)
      _ = (1 / Real.log T) * (t / Real.log t) := by ring

/-- Self-bounding consequence: `∫_T^x t / log t ≤ x^2/(2 log x)/(1 - 1/(2 log T))`. -/
private theorem l5_int_log_bound {T x : ℝ} (hT : 1 < T) (hTx : T ≤ x)
    (hT2 : 1 / 2 < Real.log T) :
    ∫ t in T..x, t / Real.log t
      ≤ x ^ 2 / (2 * Real.log x) / (1 - 1 / (2 * Real.log T)) := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hDT : 0 ≤ T ^ 2 / (2 * Real.log T) := by positivity
  have hsq := l5_int_log_sq_le hT hTx
  have hhalf : (1 / 2) * ∫ t in T..x, t / (Real.log t) ^ 2
      ≤ (1 / (2 * Real.log T)) * ∫ t in T..x, t / Real.log t := by
    have hstep := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc (1 / 2) * ∫ t in T..x, t / (Real.log t) ^ 2
        ≤ (1 / 2) * ((1 / Real.log T) * ∫ t in T..x, t / Real.log t) := hstep
      _ = (1 / (2 * Real.log T)) * ∫ t in T..x, t / Real.log t := by ring
  have hself := l5_integral_selfbound hT hTx
  have hkey : (∫ t in T..x, t / Real.log t)
      ≤ x ^ 2 / (2 * Real.log x)
        + (1 / (2 * Real.log T)) * ∫ t in T..x, t / Real.log t := by
    linarith
  have hc : (0 : ℝ) < 1 - 1 / (2 * Real.log T) := by
    have : 1 / (2 * Real.log T) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  rw [le_div_iff₀ hc]
  nlinarith [hkey]

/-! ### Integrability of the prime counting function -/

private theorem l5_intervalIntegrable_pi {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ)) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  have hmono : MonotoneOn (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ)) (Set.Icc a b) := by
    intro s hs t ht hst
    show (Nat.primeCounting ⌊s⌋₊ : ℝ) ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ)
    exact_mod_cast Nat.monotone_primeCounting (Nat.floor_le_floor hst)
  exact (hmono.integrableOn_of_measure_ne_top (isLeast_Icc hab) (isGreatest_Icc hab)
    measure_Icc_lt_top.ne measurableSet_Icc).mono_set Set.Ioc_subset_Icc_self

private theorem l5_F_nonneg (x : ℝ) :
    0 ≤ ∫ t in Set.Ioc 0 x, (Nat.primeCounting ⌊t⌋₊ : ℝ) :=
  setIntegral_nonneg measurableSet_Ioc fun t _ => by positivity

/-! ### The eventual pointwise upper bound coming from `hπ` -/

private theorem l5_eventually_pi_le {δ : ℝ} (hδ : 0 < δ)
    (hπ : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (nhds 1)) :
    ∀ᶠ t : ℝ in atTop, (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ (1 + δ) * t / Real.log t := by
  have h1 : ∀ᶠ t : ℝ in atTop, (Nat.primeCounting ⌊t⌋₊ : ℝ) * Real.log t / t < 1 + δ :=
    (tendsto_order.1 hπ).2 (1 + δ) (by linarith)
  filter_upwards [h1, eventually_gt_atTop (1 : ℝ)] with t ht hgt
  have ht0 : (0 : ℝ) < t := by linarith
  have hlog : 0 < Real.log t := Real.log_pos hgt
  rw [le_div_iff₀ hlog, div_lt_iff₀ ht0] at *
  linarith

/-! ### The main analytic estimate: `∫_0^x π ≤ (1+ε) x^2/(2 log x)` eventually -/

private theorem l5_F_le
    (hπ : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (nhds 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      (∫ t in Set.Ioc 0 x, (Nat.primeCounting ⌊t⌋₊ : ℝ))
        ≤ (1 + ε) * (x ^ 2 / (2 * Real.log x)) := by
  obtain ⟨δ, hδ, hδlt⟩ : ∃ δ : ℝ, 0 < δ ∧ 1 + δ < 1 + ε / 2 :=
    ⟨ε / 4, by linarith, by linarith⟩
  have hpt := l5_eventually_pi_le hδ hπ
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hpt
  have hratio : ∀ᶠ T : ℝ in atTop, (1 + δ) / (1 - 1 / (2 * Real.log T)) < 1 + ε / 2 := by
    have hinv : Tendsto (fun T : ℝ => (Real.log T)⁻¹) atTop (nhds 0) :=
      Real.tendsto_log_atTop.inv_tendsto_atTop
    have h2 : Tendsto (fun T : ℝ => 1 / (2 * Real.log T)) atTop (nhds 0) := by
      have h3 : Tendsto (fun T : ℝ => (Real.log T)⁻¹ * (2 : ℝ)⁻¹) atTop (nhds 0) := by
        simpa using hinv.mul_const (2 : ℝ)⁻¹
      refine h3.congr' ?_
      filter_upwards with T
      ring
    have hlim : Tendsto (fun T : ℝ => 1 - 1 / (2 * Real.log T)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.sub h2)
    have hq : Tendsto (fun T : ℝ => (1 + δ) / (1 - 1 / (2 * Real.log T))) atTop (nhds (1 + δ)) := by
      have h4 : Tendsto (fun T : ℝ => (1 + δ) / (1 - 1 / (2 * Real.log T))) atTop
          (nhds ((1 + δ) / 1)) :=
        tendsto_const_nhds.div (f := fun _ : ℝ => (1 + δ))
          (g := fun T : ℝ => 1 - 1 / (2 * Real.log T)) hlim (by norm_num : (1 : ℝ) ≠ 0)
      simpa using h4
    exact (tendsto_order.1 hq).2 (1 + ε / 2) (by linarith)
  have hall : ∀ᶠ T : ℝ in atTop, T₀ ≤ T ∧ Real.exp 1 ≤ T ∧ (3 : ℝ) ≤ T
      ∧ (1 + δ) / (1 - 1 / (2 * Real.log T)) < 1 + ε / 2 := by
    filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (Real.exp 1),
      eventually_ge_atTop (3 : ℝ), hratio] with T h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  obtain ⟨T, hT₀T, hexpT, hT3, hTq⟩ := hall.exists
  have hT1 : (1 : ℝ) < T := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) hexpT
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  have hlogT2 : 1 / 2 < Real.log T := by
    have h1 : Real.log (Real.exp 1) ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) hexpT
    rw [Real.log_exp] at h1
    linarith
  have hc : (0 : ℝ) < 1 - 1 / (2 * Real.log T) := by
    have hlt : 1 / (2 * Real.log T) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    linarith
  have key : ∀ x : ℝ, T ≤ x →
      (∫ t in Set.Ioc 0 x, (Nat.primeCounting ⌊t⌋₊ : ℝ))
        ≤ (∫ t in Set.Ioc 0 T, (Nat.primeCounting ⌊t⌋₊ : ℝ))
          + (1 + ε / 2) * (x ^ 2 / (2 * Real.log x)) := by
    intro x hTx
    have hx0 : (0 : ℝ) ≤ x := by linarith
    have hP0T : IntervalIntegrable (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ)) volume 0 T :=
      l5_intervalIntegrable_pi hT0
    have hPTx : IntervalIntegrable (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ)) volume T x :=
      l5_intervalIntegrable_pi hTx
    have hlogint : IntervalIntegrable (fun t : ℝ => t / Real.log t) volume T x :=
      (l5_contOn_div_log hT1).intervalIntegrable_of_Icc hTx
    have hx1 : (1 : ℝ) < x := by linarith
    have hDnonneg : (0 : ℝ) ≤ x ^ 2 / (2 * Real.log x) := by
      have hlog : 0 < Real.log x := Real.log_pos hx1
      positivity
    -- step 1: split the integral at `T`
    have hsplit : (∫ t in Set.Ioc 0 x, (Nat.primeCounting ⌊t⌋₊ : ℝ))
        = (∫ t in Set.Ioc 0 T, (Nat.primeCounting ⌊t⌋₊ : ℝ))
          + ∫ t in T..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
      rw [← intervalIntegral.integral_of_le hx0, ← intervalIntegral.integral_of_le hT0,
        intervalIntegral.integral_add_adjacent_intervals hP0T hPTx]
    -- step 2: pointwise comparison on `[T, x]`
    have hmono : (∫ t in T..x, (Nat.primeCounting ⌊t⌋₊ : ℝ))
        ≤ (1 + δ) * ∫ t in T..x, t / Real.log t := by
      have h := intervalIntegral.integral_mono_on hTx hPTx (hlogint.const_mul (1 + δ))
        (f := fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ))
        (g := fun t : ℝ => (1 + δ) * (t / Real.log t)) (fun t ht => ?_)
      · rwa [intervalIntegral.integral_const_mul] at h
      · have hb : (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ (1 + δ) * (t / Real.log t) := by
          have hh := hT₀ t (le_trans hT₀T ht.1)
          rwa [mul_div_assoc] at hh
        exact hb
    -- step 3: the self-bounding estimate
    have hself := l5_int_log_bound hT1 hTx hlogT2
    have hstep : (1 + δ) * (∫ t in T..x, t / Real.log t)
        ≤ (1 + ε / 2) * (x ^ 2 / (2 * Real.log x)) := by
      have h1 : (1 + δ) * (∫ t in T..x, t / Real.log t)
          ≤ (1 + δ) * (x ^ 2 / (2 * Real.log x) / (1 - 1 / (2 * Real.log T))) :=
        mul_le_mul_of_nonneg_left hself (by linarith)
      have h2 : (1 + δ) * (x ^ 2 / (2 * Real.log x) / (1 - 1 / (2 * Real.log T)))
          = ((1 + δ) / (1 - 1 / (2 * Real.log T))) * (x ^ 2 / (2 * Real.log x)) := by
        field_simp
      have h3 : ((1 + δ) / (1 - 1 / (2 * Real.log T))) * (x ^ 2 / (2 * Real.log x))
          ≤ (1 + ε / 2) * (x ^ 2 / (2 * Real.log x)) :=
        mul_le_mul_of_nonneg_right (le_of_lt hTq) hDnonneg
      linarith
    rw [hsplit]
    linarith
  -- the constant `∫_0^T` is negligible
  have hClarge : ∀ᶠ x : ℝ in atTop,
      (∫ t in Set.Ioc 0 T, (Nat.primeCounting ⌊t⌋₊ : ℝ))
        ≤ (ε / 2) * (x ^ 2 / (2 * Real.log x)) := by
    have hDge : ∀ᶠ x : ℝ in atTop, x / 2 ≤ x ^ 2 / (2 * Real.log x) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hx1 : (0 : ℝ) < x := by linarith
      have hlog : 0 < Real.log x := Real.log_pos hx
      have hlogx : Real.log x ≤ x := Real.log_le_self (le_of_lt hx1)
      have h4 : x * Real.log x ≤ x * x := mul_le_mul_of_nonneg_left hlogx (le_of_lt hx1)
      rw [le_div_iff₀ (by positivity)]
      nlinarith [h4]
    have hxlarge : ∀ᶠ x : ℝ in atTop, x / 2 ≥ (∫ t in Set.Ioc 0 T, (Nat.primeCounting ⌊t⌋₊ : ℝ)) / (ε / 2) := by
      filter_upwards [eventually_ge_atTop
        (2 * ((∫ t in Set.Ioc 0 T, (Nat.primeCounting ⌊t⌋₊ : ℝ)) / (ε / 2)))] with x hx
      linarith
    filter_upwards [hDge, hxlarge] with x h1 h2
    have hC : (0 : ℝ) < ε / 2 := by linarith
    have h3 : (∫ t in Set.Ioc 0 T, (Nat.primeCounting ⌊t⌋₊ : ℝ)) / (ε / 2) ≤ x / 2 := h2
    calc (∫ t in Set.Ioc 0 T, (Nat.primeCounting ⌊t⌋₊ : ℝ))
        = (ε / 2) * ((∫ t in Set.Ioc 0 T, (Nat.primeCounting ⌊t⌋₊ : ℝ)) / (ε / 2)) := by
          field_simp
      _ ≤ (ε / 2) * (x / 2) := mul_le_mul_of_nonneg_left h3 (le_of_lt hC)
      _ ≤ (ε / 2) * (x ^ 2 / (2 * Real.log x)) := mul_le_mul_of_nonneg_left h1 (le_of_lt hC)
  filter_upwards [eventually_ge_atTop T, hClarge] with x hx1 hx2
  have hkey := key x hx1
  have hDnonneg : (0 : ℝ) ≤ x ^ 2 / (2 * Real.log x) := by
    have hlog : 0 < Real.log x := Real.log_pos (by linarith)
    positivity
  nlinarith [hkey, hx2]

/-! ### `x/2 ≤ x^2/(2 log x)`: the normalising factor tends to infinity -/

private theorem l5_eventually_half_le_D :
    ∀ᶠ x : ℝ in atTop, x / 2 ≤ x ^ 2 / (2 * Real.log x) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx1 : (0 : ℝ) < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hlogx : Real.log x ≤ x := Real.log_le_self (le_of_lt hx1)
  have h4 : x * Real.log x ≤ x * x := mul_le_mul_of_nonneg_left hlogx (le_of_lt hx1)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [h4]

/-! ### The matching lower estimate: `(1-ε) x^2/(2 log x) ≤ ∫_0^x π` eventually -/

private theorem l5_F_ge
    (hπ : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (nhds 1))
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    ∀ᶠ x : ℝ in atTop,
      (1 - ε) * (x ^ 2 / (2 * Real.log x))
        ≤ ∫ t in Set.Ioc 0 x, (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
  obtain ⟨δ, hδ, hδ2, hδlt⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 1 - ε / 2 < 1 - δ :=
    ⟨min (ε / 4) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _,
      by linarith [min_le_left (ε / 4) (1 / 2)]⟩
  have hpt : ∀ᶠ t : ℝ in atTop, (1 - δ) * t / Real.log t ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
    have h1 : ∀ᶠ t : ℝ in atTop,
        1 - δ < (Nat.primeCounting ⌊t⌋₊ : ℝ) * Real.log t / t :=
      (tendsto_order.1 hπ).1 (1 - δ) (by linarith)
    filter_upwards [h1, eventually_gt_atTop (1 : ℝ)] with t ht hgt
    have ht0 : (0 : ℝ) < t := by linarith
    have hlog : 0 < Real.log t := Real.log_pos hgt
    rw [lt_div_iff₀ ht0] at ht
    rw [div_le_iff₀ hlog]
    linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hpt
  have hall : ∀ᶠ T : ℝ in atTop, T₀ ≤ T ∧ Real.exp 1 ≤ T ∧ (3 : ℝ) ≤ T := by
    filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop (Real.exp 1),
      eventually_ge_atTop (3 : ℝ)] with T h1 h2 h3 using ⟨h1, h2, h3⟩
  obtain ⟨T, hT₀T, hexpT, hT3⟩ := hall.exists
  have hT1 : (1 : ℝ) < T := lt_of_lt_of_le (Real.one_lt_exp_iff.mpr one_pos) hexpT
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  have key : ∀ x : ℝ, T ≤ x →
      (1 - δ) * (x ^ 2 / (2 * Real.log x) - T ^ 2 / (2 * Real.log T))
        ≤ ∫ t in Set.Ioc 0 x, (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
    intro x hTx
    have hx0 : (0 : ℝ) ≤ x := by linarith
    have hx1 : (1 : ℝ) < x := by linarith
    have hlog : 0 < Real.log x := Real.log_pos hx1
    have hP0T : IntervalIntegrable (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ)) volume 0 T :=
      l5_intervalIntegrable_pi hT0
    have hPTx : IntervalIntegrable (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ)) volume T x :=
      l5_intervalIntegrable_pi hTx
    have hlogint : IntervalIntegrable (fun t : ℝ => t / Real.log t) volume T x :=
      (l5_contOn_div_log hT1).intervalIntegrable_of_Icc hTx
    have hsplit : (∫ t in Set.Ioc 0 x, (Nat.primeCounting ⌊t⌋₊ : ℝ))
        = (∫ t in Set.Ioc 0 T, (Nat.primeCounting ⌊t⌋₊ : ℝ))
          + ∫ t in T..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
      rw [← intervalIntegral.integral_of_le hx0, ← intervalIntegral.integral_of_le hT0,
        intervalIntegral.integral_add_adjacent_intervals hP0T hPTx]
    have hmono : (1 - δ) * ∫ t in T..x, t / Real.log t
        ≤ ∫ t in T..x, (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
      have h := intervalIntegral.integral_mono_on hTx (hlogint.const_mul (1 - δ)) hPTx
        (f := fun t : ℝ => (1 - δ) * (t / Real.log t))
        (g := fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ)) (fun t ht => ?_)
      · rwa [intervalIntegral.integral_const_mul] at h
      · have hb := hT₀ t (le_trans hT₀T ht.1)
        rwa [mul_div_assoc] at hb
    have hself := l5_integral_selfbound hT1 hTx
    have hBnn : (0 : ℝ) ≤ ∫ t in T..x, t / (Real.log t) ^ 2 :=
      intervalIntegral.integral_nonneg hTx (fun t ht => by
        have hlt : Real.log t > 0 := Real.log_pos (by linarith [ht.1])
        have hpos : (0 : ℝ) < (Real.log t) ^ 2 := pow_pos hlt 2
        exact div_nonneg (by linarith [ht.1]) (le_of_lt hpos))
    have hA : x ^ 2 / (2 * Real.log x) - T ^ 2 / (2 * Real.log T)
        ≤ ∫ t in T..x, t / Real.log t := by linarith
    have h1 : (1 - δ) * (x ^ 2 / (2 * Real.log x) - T ^ 2 / (2 * Real.log T))
        ≤ (1 - δ) * ∫ t in T..x, t / Real.log t :=
      mul_le_mul_of_nonneg_left hA (by linarith)
    have hFIRST := l5_F_nonneg T
    rw [hsplit]
    linarith
  -- the constant `T^2/(2 log T)` is negligible against `x^2/(2 log x)`
  have hDT : ∀ᶠ x : ℝ in atTop,
      T ^ 2 / (2 * Real.log T) ≤ (ε / 2) * (x ^ 2 / (2 * Real.log x)) := by
    have h1 : ∀ᶠ x : ℝ in atTop,
        (T ^ 2 / (2 * Real.log T)) / (ε / 2) ≤ x / 2 := by
      filter_upwards [eventually_ge_atTop
        (2 * ((T ^ 2 / (2 * Real.log T)) / (ε / 2)))] with x hx
      linarith
    filter_upwards [h1, l5_eventually_half_le_D] with x h1 h2
    have hc : (0 : ℝ) < ε / 2 := by linarith
    calc T ^ 2 / (2 * Real.log T)
        = (ε / 2) * ((T ^ 2 / (2 * Real.log T)) / (ε / 2)) := by field_simp
      _ ≤ (ε / 2) * (x / 2) := mul_le_mul_of_nonneg_left h1 (le_of_lt hc)
      _ ≤ (ε / 2) * (x ^ 2 / (2 * Real.log x)) := mul_le_mul_of_nonneg_left h2 (le_of_lt hc)
  filter_upwards [eventually_ge_atTop T, hDT] with x hx1 hx2
  have hkey := key x hx1
  have hxT : (1 : ℝ) < x := lt_of_lt_of_le hT1 hx1
  have hDpos : (0 : ℝ) < x ^ 2 / (2 * Real.log x) := by
    have hlog : 0 < Real.log x := Real.log_pos hxT
    positivity
  have hδge : 1 - ε / 2 ≤ 1 - δ := le_of_lt hδlt
  have h1 : (1 - ε / 2) * (x ^ 2 / (2 * Real.log x))
      ≤ x ^ 2 / (2 * Real.log x) - T ^ 2 / (2 * Real.log T) := by nlinarith [hx2]
  have h2 : (0 : ℝ) ≤ 1 - δ := by linarith
  have h3 : (1 - δ) * ((1 - ε / 2) * (x ^ 2 / (2 * Real.log x)))
      ≤ (1 - δ) * (x ^ 2 / (2 * Real.log x) - T ^ 2 / (2 * Real.log T)) :=
    mul_le_mul_of_nonneg_left h1 h2
  have h4 : (1 - ε / 2) * ((1 - ε / 2) * (x ^ 2 / (2 * Real.log x)))
      ≤ (1 - δ) * ((1 - ε / 2) * (x ^ 2 / (2 * Real.log x))) :=
    mul_le_mul_of_nonneg_right hδge (by nlinarith [hDpos, hε2])
  have h5 : (1 - ε) * (x ^ 2 / (2 * Real.log x))
      ≤ (1 - ε / 2) * ((1 - ε / 2) * (x ^ 2 / (2 * Real.log x))) := by
    have hnn : (0 : ℝ) ≤ ε ^ 2 / 4 * (x ^ 2 / (2 * Real.log x)) :=
      mul_nonneg (by positivity) (le_of_lt hDpos)
    nlinarith [hnn]
  linarith [hkey, h3, h4, h5]

/-! ### The algebraic identity for the ratio -/

private theorem l5_ratio {x : ℝ} (hx : 1 < x) :
    (∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (p : ℝ)) / (x ^ 2 / (2 * Real.log x))
      = 2 * ((Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x)
        - (∫ t in Set.Ioc 0 x, (Nat.primeCounting ⌊t⌋₊ : ℝ)) / (x ^ 2 / (2 * Real.log x)) := by
  have hx0 : (0 : ℝ) < x := by linarith
  rw [l5_abel x (le_of_lt hx0)]
  have hlog : Real.log x ≠ 0 := ne_of_gt (Real.log_pos hx)
  have hD : x ^ 2 / (2 * Real.log x) ≠ 0 := by positivity
  field_simp

end l5

private lemma sum_primes_asymptotic_of_pi
    (hπ : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (nhds 1)) :
    Tendsto (fun x : ℝ =>
        (∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (p : ℝ)) /
          (x ^ 2 / (2 * Real.log x))) atTop (nhds 1) := by
  have hA : Tendsto (fun x : ℝ => 2 * ((Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x))
      atTop (nhds 2) := by
    have h := hπ.const_mul 2
    simpa using h
  refine tendsto_order.2 ⟨?_, ?_⟩
  · -- lower bound
    intro a ha
    obtain ⟨ε, hεpos, hε2, hεa⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ a < 1 - 2 * ε :=
      ⟨min ((1 - a) / 4) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _,
        by linarith [min_le_left ((1 - a) / 4) (1 / 2)]⟩
    have hAbig : ∀ᶠ x : ℝ in atTop,
        2 - ε < 2 * ((Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) :=
      (tendsto_order.1 hA).1 (2 - ε) (by linarith)
    have hFle := l5.l5_F_le hπ hεpos
    filter_upwards [hAbig, hFle, eventually_gt_atTop (1 : ℝ)] with x hx1 hx2 hx3
    have hDpos : (0 : ℝ) < x ^ 2 / (2 * Real.log x) := by
      have hlog : 0 < Real.log x := Real.log_pos hx3
      positivity
    have hFD : (∫ t in Set.Ioc 0 x, (Nat.primeCounting ⌊t⌋₊ : ℝ)) / (x ^ 2 / (2 * Real.log x))
        ≤ 1 + ε := by
      rw [div_le_iff₀ hDpos]
      linarith
    rw [l5.l5_ratio hx3]
    linarith
  · -- upper bound
    intro b hb
    obtain ⟨ε, hεpos, hε2, hεb⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ 1 + 2 * ε < b :=
      ⟨min ((b - 1) / 4) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _,
        by linarith [min_le_left ((b - 1) / 4) (1 / 2)]⟩
    have hAsmall : ∀ᶠ x : ℝ in atTop,
        2 * ((Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) < 2 + ε :=
      (tendsto_order.1 hA).2 (2 + ε) (by linarith)
    have hFge := l5.l5_F_ge hπ hεpos hε2
    filter_upwards [hAsmall, hFge, eventually_gt_atTop (1 : ℝ)] with x hx1 hx2 hx3
    have hDpos : (0 : ℝ) < x ^ 2 / (2 * Real.log x) := by
      have hlog : 0 < Real.log x := Real.log_pos hx3
      positivity
    have hFD : 1 - ε ≤ (∫ t in Set.Ioc 0 x, (Nat.primeCounting ⌊t⌋₊ : ℝ))
        / (x ^ 2 / (2 * Real.log x)) := by
      rw [le_div_iff₀ hDpos]
      linarith
    rw [l5.l5_ratio hx3]
    linarith


/-! ### L6: the `n`-th prime is `n log n (1 + o(1))` -/

/-- The `n`-th prime, as a real number. -/
private noncomputable def p (n : ℕ) : ℝ := (Nat.nth Nat.Prime n : ℝ)

private lemma one_lt_p (n : ℕ) : (1 : ℝ) < p n := by
  have h' : 1 < Nat.nth Nat.Prime n := by
    have := Nat.add_two_le_nth_prime n
    omega
  have : (1 : ℝ) < (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast h'
  simpa [p] using this

/-- The `n`-th prime is at least `4` for `n ≥ 2`, so `log (p n) ≥ 1`. -/
private lemma four_le_p {n : ℕ} (hn : 2 ≤ n) : (4 : ℝ) ≤ p n := by
  have h' : 4 ≤ Nat.nth Nat.Prime n := by
    have := Nat.add_two_le_nth_prime n
    omega
  have : (4 : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast h'
  simpa [p] using this

/-- The exact index identity: `π (p_n) = n + 1` for `Nat.primeCounting` (counting primes `≤ x`). -/
private lemma primeCounting_nth_prime (n : ℕ) :
    Nat.primeCounting (Nat.nth Nat.Prime n) = n + 1 := by
  have hstep : Nat.primeCounting' (Nat.nth Nat.Prime n + 1)
      = Nat.primeCounting' (Nat.nth Nat.Prime n)
        + if Nat.Prime (Nat.nth Nat.Prime n) then 1 else 0 :=
    Nat.count_succ (p := Nat.Prime) (Nat.nth Nat.Prime n)
  have hsucc : Nat.primeCounting (Nat.nth Nat.Prime n)
      = Nat.primeCounting' (Nat.nth Nat.Prime n + 1) := rfl
  rw [hsucc, hstep, Nat.primeCounting'_nth_eq, if_pos (Nat.prime_nth_prime n)]

/-- `log x ≤ x / 2` for `x > 0`; the useful substitute for the missing "`log` is much smaller
than any power" estimate in the elementary range. -/
private lemma log_le_half {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 2 := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h1 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]; ring
  have h2 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h3 : 2 * (Real.sqrt x - 1) ≤ x / 2 := by
    nlinarith [Real.sq_sqrt hx.le, sq_nonneg (Real.sqrt x - 2)]
  linarith

/-- Explicit form of step 2: if `p n ≤ 2 n log (p n)` and `n ≥ 4`, then `log (p n) ≤ 3 log n`. -/
private lemma log_p_le_three_log {n : ℕ} (hn : 4 ≤ n) (h : p n ≤ 2 * ((n : ℝ) * Real.log (p n))) :
    Real.log (p n) ≤ 3 * Real.log (n : ℝ) := by
  set l := Real.log (p n) with hl
  have hp0 : 0 < p n := by linarith [one_lt_p n]
  have hl0 : 0 < l := Real.log_pos (one_lt_p n)
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (by linarith)
  have hlne : l ≠ 0 := ne_of_gt hl0
  -- `l = log (p n) ≤ log (2 * n * l) = log 2 + log n + log l`
  have key : l ≤ Real.log 2 + Real.log (n : ℝ) + l / 2 := by
    have hmono : Real.log (p n) ≤ Real.log (2 * ((n : ℝ) * l)) := Real.log_le_log hp0 h
    rw [Real.log_mul (by norm_num) (mul_ne_zero hn0 hlne),
      Real.log_mul hn0 hlne] at hmono
    linarith [log_le_half hl0]
  have hm : 2 * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h4 : Real.log 4 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h42 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      norm_num
    linarith
  linarith

/-- L6: from `π x log x / x → 1` conclude `p_n / (n log n) → 1`. -/
theorem nth_prime_asymptotic_of_pi
    (hπ : Tendsto (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ) * Real.log x / x) atTop (nhds 1)) :
    Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) / ((n : ℝ) * Real.log n)) atTop (nhds 1) := by
  -- `p n → ∞`
  have hp_tendsto : Tendsto p atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
    have h' : n ≤ Nat.nth Nat.Prime n := by
      have := Nat.add_two_le_nth_prime n
      omega
    simpa [p] using (by exact_mod_cast h' : (n : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ))
  -- step 1: `(n + 1) * log (p n) / p n → 1`
  have hA : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * Real.log (p n) / p n) atTop (nhds 1) := by
    refine Tendsto.congr' ?_ (hπ.comp hp_tendsto)
    filter_upwards with n
    simp only [p, Function.comp, Nat.floor_natCast, primeCounting_nth_prime n]
    push_cast
    ring
  -- `p n / ((n + 1) * log (p n)) → 1`
  have hB : Tendsto (fun n : ℕ => p n / (((n : ℝ) + 1) * Real.log (p n))) atTop (nhds 1) := by
    have h := hA.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa [inv_div] using h
  -- `(n + 1) / n → 1`
  have hE : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds 1) := by
    have h : Tendsto (fun n : ℕ => 1 + 1 / (n : ℝ)) atTop (nhds (1 + 0)) :=
      (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add (1 : ℝ)
    refine Tendsto.congr' ?_ (by simpa using h)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have : n ≠ 0 := by omega
      positivity
    field_simp
  -- step 1 (cont.): `p n / (n * log (p n)) → 1`
  have hD : Tendsto (fun n : ℕ => p n / ((n : ℝ) * Real.log (p n))) atTop (nhds 1) := by
    have h := hB.mul hE
    refine Tendsto.congr' ?_ (by simpa using h)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have : n ≠ 0 := by omega
      positivity
    have hL : Real.log (p n) ≠ 0 := ne_of_gt (Real.log_pos (one_lt_p n))
    field_simp
  -- step 2: `p n ≤ 2 n log (p n)` and `log (p n) ≤ 3 log n` eventually
  have hp_upper : ∀ᶠ n : ℕ in atTop, p n ≤ 2 * ((n : ℝ) * Real.log (p n)) := by
    have hlt : ∀ᶠ n : ℕ in atTop, p n / ((n : ℝ) * Real.log (p n)) < 2 :=
      hD.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
    filter_upwards [hlt, eventually_ge_atTop 1] with n h1 hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by
      have : n ≠ 0 := by omega
      positivity
    have hpos : 0 < (n : ℝ) * Real.log (p n) := mul_pos hn0 (Real.log_pos (one_lt_p n))
    rw [div_lt_iff₀ hpos] at h1
    linarith
  have hL_le : ∀ᶠ n : ℕ in atTop, Real.log (p n) ≤ 3 * Real.log (n : ℝ) := by
    filter_upwards [hp_upper, eventually_ge_atTop 4] with n h1 h2
    exact log_p_le_three_log h2 h1
  -- `M n = log n → ∞`
  have hM : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hMpos : ∀ᶠ n : ℕ in atTop, 0 < Real.log (n : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  -- step 3a: `log (log (p n)) / log n → 0`
  have hTerm1 : Tendsto (fun n : ℕ => Real.log 3 / Real.log (n : ℝ)) atTop (nhds 0) :=
    Filter.Tendsto.const_div_atTop hM (Real.log 3)
  have hTerm2 : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))
      atTop (nhds 0) :=
    (Real.isLittleO_log_id_atTop.comp_tendsto hM).tendsto_div_nhds_zero
  have hUp : Tendsto (fun n : ℕ => (Real.log 3 + Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ))
      atTop (nhds 0) := by
    refine Tendsto.congr' ?_ (by simpa using hTerm1.add hTerm2)
    filter_upwards with n
    rw [add_div]
  have hRatio : Tendsto (fun n : ℕ => Real.log (Real.log (p n)) / Real.log (n : ℝ))
      atTop (nhds 0) := by
    have hnonneg : ∀ᶠ n : ℕ in atTop,
        0 ≤ Real.log (Real.log (p n)) / Real.log (n : ℝ) := by
      filter_upwards [hMpos, eventually_ge_atTop 2] with n hn hn2
      have h1 : (1 : ℝ) ≤ Real.log (p n) := by
        have h3 : (3 : ℝ) ≤ p n := by linarith [four_le_p hn2]
        have hexp : Real.exp 1 ≤ p n := le_trans Real.exp_one_lt_three.le h3
        have h := Real.log_le_log (Real.exp_pos 1) hexp
        rwa [Real.log_exp] at h
      exact div_nonneg (Real.log_nonneg h1) hn.le
    have hle : ∀ᶠ n : ℕ in atTop, Real.log (Real.log (p n)) / Real.log (n : ℝ)
        ≤ (Real.log 3 + Real.log (Real.log (n : ℝ))) / Real.log (n : ℝ) := by
      filter_upwards [hL_le, hMpos] with n h1 h2
      refine div_le_div_of_nonneg_right ?_ h2.le
      have h3 : Real.log (Real.log (p n)) ≤ Real.log (3 * Real.log (n : ℝ)) :=
        Real.log_le_log (Real.log_pos (one_lt_p n)) h1
      rwa [Real.log_mul (by norm_num) (ne_of_gt h2)] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp hnonneg hle
  -- step 3b: `log (p n) / log n → 1`, squeezed between `1` and
  -- `1 + (log 2 + log (log (p n))) / log n`
  have hLogRatio : Tendsto (fun n : ℕ => Real.log (p n) / Real.log (n : ℝ)) atTop (nhds 1) := by
    have hTermA : Tendsto (fun n : ℕ => Real.log 2 / Real.log (n : ℝ)) atTop (nhds 0) :=
      Filter.Tendsto.const_div_atTop hM (Real.log 2)
    have hUp1 : Tendsto (fun n : ℕ =>
        1 + (Real.log 2 + Real.log (Real.log (p n))) / Real.log (n : ℝ)) atTop (nhds 1) := by
      have hzero : Tendsto (fun n : ℕ => Real.log 2 / Real.log (n : ℝ)
          + Real.log (Real.log (p n)) / Real.log (n : ℝ)) atTop (nhds 0) := by
        simpa using hTermA.add hRatio
      refine Tendsto.congr' ?_ (by simpa using hzero.const_add (1 : ℝ))
      filter_upwards with n
      rw [add_div]
    -- `log n ≤ log (p n)`, hence `1 ≤ log (p n) / log n`
    have hlow : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log (p n) / Real.log (n : ℝ) := by
      filter_upwards [hMpos, eventually_ge_atTop 2] with n hn _hn2
      have hpge : (n : ℝ) ≤ p n := by
        have h' : n ≤ Nat.nth Nat.Prime n := by
          have := Nat.add_two_le_nth_prime n
          omega
        simpa [p] using (by exact_mod_cast h' : (n : ℝ) ≤ (Nat.nth Nat.Prime n : ℝ))
      have hlog : Real.log (n : ℝ) ≤ Real.log (p n) := Real.log_le_log (by positivity) hpge
      rw [le_div_iff₀ hn]
      linarith
    -- `log (p n) ≤ log 2 + log n + log (log (p n))`, hence the upper bound
    have hhigh : ∀ᶠ n : ℕ in atTop, Real.log (p n) / Real.log (n : ℝ)
        ≤ 1 + (Real.log 2 + Real.log (Real.log (p n))) / Real.log (n : ℝ) := by
      filter_upwards [hp_upper, hMpos, eventually_ge_atTop 2] with n h1 h2 _hn
      have hp0 : 0 < p n := by linarith [one_lt_p n]
      have hLpos : 0 < Real.log (p n) := Real.log_pos (one_lt_p n)
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hmono : Real.log (p n)
          ≤ Real.log 2 + Real.log (n : ℝ) + Real.log (Real.log (p n)) := by
        have h := Real.log_le_log hp0 h1
        rw [Real.log_mul (by norm_num) (mul_ne_zero hn0 (ne_of_gt hLpos)),
          Real.log_mul hn0 (ne_of_gt hLpos)] at h
        linarith only [h]
      have step : Real.log (p n) / Real.log (n : ℝ)
          ≤ (Real.log 2 + Real.log (n : ℝ) + Real.log (Real.log (p n)))
            / Real.log (n : ℝ) :=
        div_le_div_of_nonneg_right hmono h2.le
      have heq : (Real.log 2 + Real.log (n : ℝ) + Real.log (Real.log (p n)))
            / Real.log (n : ℝ)
          = 1 + (Real.log 2 + Real.log (Real.log (p n))) / Real.log (n : ℝ) := by
        field_simp
        ring
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp1 hlow hhigh
  -- step 4: combine
  have hfinal : Tendsto (fun n : ℕ =>
      p n / ((n : ℝ) * Real.log (p n)) * (Real.log (p n) / Real.log (n : ℝ)))
      atTop (nhds 1) := by
    simpa using hD.mul hLogRatio
  have hgoal : Tendsto (fun n : ℕ => p n / ((n : ℝ) * Real.log n)) atTop (nhds 1) := by
    refine Tendsto.congr' ?_ hfinal
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    have hM0 : Real.log (n : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hn1)
    have hL0 : Real.log (p n) ≠ 0 := ne_of_gt (Real.log_pos (one_lt_p n))
    field_simp
  simpa [p] using hgoal


/-! ### L7: assemble the step -/

/-- L7: the step, assembled from L1, L5 and L6 (evaluated at `x = p_n`). -/
private theorem nth_prime_tendsto_atTop :
    Tendsto (fun n : ℕ => ((Nat.nth Nat.Prime n : ℕ) : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  exact_mod_cast Nat.le_nth (p := Nat.Prime)
    (fun hf => absurd hf Nat.infinite_setOfPred_prime)

private theorem log_nth_prime_div_log
    (hP : Tendsto (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) / ((n : ℝ) * Real.log n)) atTop (nhds 1)) :
    Tendsto (fun n : ℕ => Real.log ((Nat.nth Nat.Prime n : ℕ) : ℝ) / Real.log (n : ℝ)) atTop (nhds 1) := by
  -- the error factor `r n = p n / (n log n)`, which tends to `1` by hypothesis
  set r : ℕ → ℝ := fun n => (Nat.nth Nat.Prime n : ℝ) / ((n : ℝ) * Real.log n) with hrdef
  have hr : Tendsto r atTop (nhds 1) := hP
  -- `Real.log (r n) → Real.log 1 = 0`
  have hlogr : Tendsto (fun n : ℕ => Real.log (r n)) atTop (nhds 0) := by
    have := hr.log (one_ne_zero : (1 : ℝ) ≠ 0)
    simpa using this
  -- `Real.log (r n) / Real.log n → 0`, since `1 / log n → 0`
  have hterm₁ : Tendsto (fun n : ℕ => Real.log (r n) / Real.log (n : ℝ)) atTop (nhds 0) := by
    have hinv : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (nhds 0) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have h := hlogr.mul hinv
    simpa [div_eq_mul_inv] using h
  -- `Real.log (log n) / log n → 0`, from `Real.log =o[atTop] id`
  have hterm₂ : Tendsto (fun n : ℕ => Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) atTop
      (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsum : Tendsto
      (fun n : ℕ => 1 + Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)
        + Real.log (r n) / Real.log (n : ℝ)) atTop (nhds (1 + 0 + 0)) :=
    (tendsto_const_nhds.add hterm₂).add hterm₁
  -- eventually `log (p n) = log (r n) + log n + log (log n)`, so dividing by `log n` gives
  -- `1 + log (log n)/log n + log (r n)/log n`
  refine Tendsto.congr' ?_ (by simpa using hsum)
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  have hnn : (0 : ℝ) < (n : ℝ) := by
    have hnz : (0 : ℕ) < n := by omega
    exact_mod_cast hnz
  have hn0 : (n : ℝ) ≠ 0 := hnn.ne'
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    apply Real.log_pos
    have hn1 : (1 : ℕ) < n := by omega
    exact_mod_cast hn1
  have hp2 : (2 : ℝ) ≤ ((Nat.nth Nat.Prime n : ℕ) : ℝ) := by
    have := (Nat.prime_nth_prime n).two_le
    exact_mod_cast this
  have hp0 : ((Nat.nth Nat.Prime n : ℕ) : ℝ) ≠ 0 := by linarith
  have hprod0 : (n : ℝ) * Real.log (n : ℝ) ≠ 0 := mul_ne_zero hn0 hlog_pos.ne'
  have hsplit : Real.log ((Nat.nth Nat.Prime n : ℕ) : ℝ)
      = Real.log (r n) + Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)) := by
    have h1 : r n = (Nat.nth Nat.Prime n : ℝ) / ((n : ℝ) * Real.log (n : ℝ)) := rfl
    rw [h1, Real.log_div hp0 hprod0, Real.log_mul hn0 hlog_pos.ne']
    ring
  rw [hsplit]
  field_simp
  ring

private lemma image_nth_eq_primesLE (n : ℕ) :
    (Finset.range (n + 1)).image (Nat.nth Nat.Prime)
      = (Finset.range (Nat.nth Nat.Prime n + 1)).filter Nat.Prime := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨?_, Nat.prime_nth_prime k⟩
    have hk' : k ≤ n := by omega
    calc Nat.nth Nat.Prime k ≤ Nat.nth Nat.Prime n := Nat.nth_le_nth Nat.infinite_setOfPred_prime |>.mpr hk'
      _ < Nat.nth Nat.Prime n + 1 := Nat.lt_succ_self _
  · rintro ⟨hlt, hp⟩
    refine ⟨Nat.count Nat.Prime p, ?_, Nat.nth_count hp⟩
    have hle : p ≤ Nat.nth Nat.Prime n := by omega
    exact Nat.lt_succ_of_le (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime |>.mpr hle)

private lemma sum_range_primeAt_eq (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (primeAt k : ℝ))
      = ∑ p ∈ (Finset.Ioc 0 (Nat.nth Nat.Prime n)).filter Nat.Prime, (p : ℝ) := by
  have himg := image_nth_eq_primesLE n
  have hsum : (∑ p ∈ (Finset.range (Nat.nth Nat.Prime n + 1)).filter Nat.Prime, (p : ℝ))
      = ∑ k ∈ Finset.range (n + 1), ((Nat.nth Nat.Prime k : ℕ) : ℝ) := by
    rw [← himg, Finset.sum_image]
    intro x _ y _ hxy
    exact Nat.nth_injective Nat.infinite_setOfPred_prime hxy
  have hfilter : (Finset.range (Nat.nth Nat.Prime n + 1)).filter Nat.Prime
      = (Finset.Ioc 0 (Nat.nth Nat.Prime n)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨hlt, hp⟩
      exact ⟨⟨by have := hp.two_le; omega, by omega⟩, hp⟩
    · rintro ⟨⟨_, hle⟩, hp⟩
      exact ⟨by omega, hp⟩
  rw [← hfilter, hsum]
  exact Finset.sum_congr rfl fun k _ => by rw [primeAt_eq_nth]

/-- `log m / log (m+1) → 1`. -/
private lemma log_div_log_succ :
    Tendsto (fun m : ℕ => Real.log (m : ℝ) / Real.log ((m : ℝ) + 1)) atTop (nhds 1) := by
  have hinv : Tendsto (fun m : ℕ => (1 : ℝ) / (m : ℝ)) atTop (nhds 0) := by
    have h : Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa [one_div] using h
  have hone : Tendsto (fun m : ℕ => 1 + (1 : ℝ) / (m : ℝ)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hinv
    simpa using h
  have hnum : Tendsto (fun m : ℕ => Real.log (1 + (1 : ℝ) / (m : ℝ))) atTop (nhds 0) := by
    have h := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hone
    have h2 : Tendsto (fun m : ℕ => Real.log (1 + (1 : ℝ) / (m : ℝ))) atTop (nhds (Real.log (1 : ℝ))) := h
    simpa using h2
  have hden : Tendsto (fun m : ℕ => Real.log ((m : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hzero : Tendsto (fun m : ℕ => Real.log (1 + 1 / (m : ℝ)) / Real.log ((m : ℝ) + 1))
      atTop (nhds 0) := hnum.div_atTop hden
  have hsplit : (fun m : ℕ => Real.log (m : ℝ) / Real.log ((m : ℝ) + 1))
      =ᶠ[atTop] (fun m : ℕ => 1 - Real.log (1 + 1 / (m : ℝ)) / Real.log ((m : ℝ) + 1)) := by
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by
      have : (0 : ℕ) < m := Nat.lt_of_lt_of_le (by norm_num) hm
      exact_mod_cast this
    have hm1 : (1 : ℝ) < (m : ℝ) := by
      have : (1 : ℕ) < m := hm
      exact_mod_cast this
    have hpos : (0 : ℝ) < 1 + 1 / (m : ℝ) := by positivity
    have hlogm : Real.log (m : ℝ) ≠ 0 := (Real.log_pos hm1).ne'
    have hlogm1 : Real.log ((m : ℝ) + 1) ≠ 0 := by
      have h1 : (1 : ℝ) < (m : ℝ) + 1 := by linarith
      exact (Real.log_pos h1).ne'
    have hlog_eq : Real.log (1 + 1 / (m : ℝ)) = Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
      rw [show 1 + 1 / (m : ℝ) = ((m : ℝ) + 1) / (m : ℝ) by field_simp,
        Real.log_div (by positivity) hm0.ne']
    rw [hlog_eq]
    field_simp
    ring
  have hfin : Tendsto (fun m : ℕ =>
      1 - Real.log (1 + 1 / (m : ℝ)) / Real.log ((m : ℝ) + 1)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hzero
    simpa using h
  exact hfin.congr' hsplit.symm

/-- The final assembly: `H1` from the weighted-sum asymptotic and the `n`-th prime asymptotics. -/
theorem assembly
    (hS : Tendsto (fun x : ℝ =>
        (∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (p : ℝ)) / (x ^ 2 / (2 * Real.log x)))
      atTop (nhds 1))
    (hP : Tendsto (fun n : ℕ => ((Nat.nth Nat.Prime n : ℕ) : ℝ) / ((n : ℝ) * Real.log n))
      atTop (nhds 1))
    (hlog : Tendsto (fun n : ℕ => Real.log ((Nat.nth Nat.Prime n : ℕ) : ℝ) / Real.log (n : ℝ))
      atTop (nhds 1))
    (hpn : Tendsto (fun n : ℕ => ((Nat.nth Nat.Prime n : ℕ) : ℝ)) atTop atTop) :
    H1 := by
  set pp : ℕ → ℝ := fun m => ((Nat.nth Nat.Prime m : ℕ) : ℝ) with hpp
  have hpp_two : ∀ m : ℕ, (2 : ℝ) ≤ pp m := by
    intro m
    have hp2 : 2 ≤ Nat.nth Nat.Prime m := (Nat.prime_nth_prime m).two_le
    have h2 : ((2 : ℕ) : ℝ) ≤ ((Nat.nth Nat.Prime m : ℕ) : ℝ) := by exact_mod_cast hp2
    simpa [pp] using h2
  -- factor 1: `S (p_m) / (p_m^2 / (2 log p_m)) → 1`
  have hS' : Tendsto (fun m : ℕ =>
      (∑ p ∈ (Finset.Ioc 0 (Nat.nth Nat.Prime m)).filter Nat.Prime, (p : ℝ)) /
        (pp m ^ 2 / (2 * Real.log (pp m)))) atTop (nhds 1) := by
    have hcomp := hS.comp hpn
    refine hcomp.congr' ?_
    filter_upwards with m
    simp [pp]
  -- factor 2: `p_m^2 / (2 log p_m * (m+1)^2 log (m+1)) → 1/2`
  have hq : Tendsto (fun m : ℕ => pp m / ((m : ℝ) * Real.log (m : ℝ))) atTop (nhds 1) := by
    simpa [pp] using hP
  have hr : Tendsto (fun m : ℕ => Real.log (m : ℝ) / Real.log (pp m)) atTop (nhds 1) := by
    have h := hlog.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
    simpa [pp, Pi.inv_apply] using h
  have hratio : Tendsto (fun m : ℕ => ((m : ℝ) / ((m : ℝ) + 1)) ^ 2) atTop (nhds 1) := by
    have h := (tendsto_natCast_div_add_atTop (𝕜 := ℝ) 1).pow 2
    simpa using h
  have hc : Tendsto (fun m : ℕ =>
      ((m : ℝ) ^ 2 * Real.log (m : ℝ)) / (((m : ℝ) + 1) ^ 2 * Real.log ((m : ℝ) + 1)))
      atTop (nhds 1) := by
    have hmul : Tendsto (fun m : ℕ =>
        ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 * (Real.log (m : ℝ) / Real.log ((m : ℝ) + 1)))
        atTop (nhds (1 * 1)) := hratio.mul log_div_log_succ
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by
      have : (0 : ℕ) < m := Nat.lt_of_lt_of_le (by norm_num) hm
      exact_mod_cast this
    have hm1 : (1 : ℝ) < (m : ℝ) := by
      have : (1 : ℕ) < m := hm
      exact_mod_cast this
    have hlogm : Real.log (m : ℝ) ≠ 0 := (Real.log_pos hm1).ne'
    have hlogm1 : Real.log ((m : ℝ) + 1) ≠ 0 := by
      have h1 : (1 : ℝ) < (m : ℝ) + 1 := by linarith
      exact (Real.log_pos h1).ne'
    have hmp1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hB1 : Tendsto (fun m : ℕ =>
      pp m ^ 2 / (2 * Real.log (pp m) * (((m : ℝ) + 1) ^ 2 * Real.log ((m : ℝ) + 1))))
      atTop (nhds (1 / 2)) := by
    have hprod : Tendsto (fun m : ℕ =>
        (1 / 2) * ((pp m / ((m : ℝ) * Real.log (m : ℝ))) ^ 2
          * (Real.log (m : ℝ) / Real.log (pp m))
          * (((m : ℝ) ^ 2 * Real.log (m : ℝ)) / (((m : ℝ) + 1) ^ 2 * Real.log ((m : ℝ) + 1)))))
        atTop (nhds ((1 / 2) * (1 ^ 2 * 1 * 1))) :=
      tendsto_const_nhds.mul (((hq.pow 2).mul hr).mul hc)
    have hone : (1 / 2 : ℝ) * (1 ^ 2 * 1 * 1) = 1 / 2 := by norm_num
    rw [hone] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm0 : (0 : ℝ) < (m : ℝ) := by
      have : (0 : ℕ) < m := Nat.lt_of_lt_of_le (by norm_num) hm
      exact_mod_cast this
    have hm1 : (1 : ℝ) < (m : ℝ) := by
      have : (1 : ℕ) < m := hm
      exact_mod_cast this
    have hlogm : Real.log (m : ℝ) ≠ 0 := (Real.log_pos hm1).ne'
    have hlogpp : Real.log (pp m) ≠ 0 := (Real.log_pos (by linarith [hpp_two m])).ne'
    have hppne : pp m ≠ 0 := by linarith [hpp_two m]
    have hmp1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hlogm1 : Real.log ((m : ℝ) + 1) ≠ 0 := by
      have h1 : (1 : ℝ) < (m : ℝ) + 1 := by linarith
      exact (Real.log_pos h1).ne'
    field_simp
  have hB : Tendsto ((fun m : ℕ =>
        (∑ p ∈ (Finset.Ioc 0 (Nat.nth Nat.Prime m)).filter Nat.Prime, (p : ℝ))
          / (pp m ^ 2 / (2 * Real.log (pp m))))
      * (fun m : ℕ => pp m ^ 2 / (2 * Real.log (pp m)
          * (((m : ℝ) + 1) ^ 2 * Real.log ((m : ℝ) + 1)))))
      atTop (nhds (1 * (1 / 2))) := hS'.mul hB1
  rw [one_mul] at hB
  show Tendsto (fun i : ℕ =>
      (∑ k ∈ Finset.range (i + 1), (primeAt k : ℝ)) /
        (((i : ℝ) + 1) ^ 2 * Real.log ((i : ℝ) + 1))) atTop (nhds (1 / 2))
  refine hB.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm1 : (1 : ℝ) < (m : ℝ) := by
    have : (1 : ℕ) < m := hm
    exact_mod_cast this
  have hlogpp : Real.log (pp m) ≠ 0 := (Real.log_pos (by linarith [hpp_two m])).ne'
  have hppne : pp m ≠ 0 := by linarith [hpp_two m]
  have hmp1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  have hlogm1 : Real.log ((m : ℝ) + 1) ≠ 0 := by
    have h1 : (1 : ℝ) < (m : ℝ) + 1 := by linarith
    exact (Real.log_pos h1).ne'
  have hnum := sum_range_primeAt_eq m
  rw [hnum]
  simp only [Pi.mul_apply]
  field_simp

/-! ### L7: the step, assembled from L1, L5, L6 and the two `n`-th prime facts -/

theorem OMA.solution : OMA.R_oeis_a064337_R1.H1 := by
  have hθ := theta_asymptotic
  have hπ := pi_asymptotic_of_theta hθ
  have hS := sum_primes_asymptotic_of_pi hπ
  have hP := nth_prime_asymptotic_of_pi hπ
  have hP' : Tendsto (fun n : ℕ => ((Nat.nth Nat.Prime n : ℕ) : ℝ) / ((n : ℝ) * Real.log n))
      atTop (nhds 1) := by
    simpa using hP
  exact assembly hS hP' (log_nth_prime_div_log hP') nth_prime_tendsto_atTop

