import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1
-- Credit: @longvvy

/-!
# Small-H Prime-to-Model Domination and Progression Sieve-Tail Upper Bound

We prove OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1.

Architecture:
1. Prime Number Theorem and uniform prime-bin count estimates (reused from @carterleffen's
   proof of ...R1.H2.R1.H2.R1.H1).
2. Mertens lower bound (∏_{p ≤ x} (1 - 1/p) ≥ c₀ / log x, adapted from @ivillar's
   Erdos687.erdos_687.parts.iii.R1.H2.R1.H2.R1.H1) and generalized coprime shifted Selberg
   upper sieve (selberg_coprime_Icc_upper, giving Brun–Titchmarsh on any arithmetic progression
   modulo Q and progression sieve-tail upper bounds for Q = 1).
3. Part 2 (part2_progression_sieve_tail): progression sieve-tail upper bound for any η > 0.
4. Part 1 (part1_small_H_domination): model map φ : P_cop → U, fiber congruence modulo
   Q = H * d0 * d1, fiber span bound 32 * θ * H * R / mlen, and coprime Selberg / Brun–Titchmarsh
   upper bound combined with the uniform PNT lower bound on P.card.
-/

section PrimeNumberTheorem

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval

namespace H4PrimeBinPNT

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
end H4PrimeBinPNT
end PrimeNumberTheorem

namespace Erdos687PrimeBin
open Filter Finset Real Topology
open scoped Classical

noncomputable def primeBin (R xi : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊(1+xi)*R⌋₊ \ Nat.primesLE ⌊R⌋₊

theorem mem_primeBin {R xi : ℝ} (hR : 0 ≤ R) (hxi : 0 ≤ xi) (p : ℕ) :
    p ∈ primeBin R xi ↔ p.Prime ∧ R < (p : ℝ) ∧ (p : ℝ) ≤ (1+xi)*R := by
  have hb : 0 ≤ (1+xi)*R := by positivity
  constructor
  · intro hp
    obtain ⟨hpB,hpR⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hup,hprime⟩ := Nat.mem_primesLE.mp hpB
    refine ⟨hprime,?_,(Nat.le_floor_iff hb).mp hup⟩
    by_contra! hlow
    exact hpR (Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hR).mpr hlow,hprime⟩)
  · rintro ⟨hprime,hlo,hhi⟩
    apply Finset.mem_sdiff.mpr
    refine ⟨Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff hb).mpr hhi,hprime⟩,?_⟩
    intro hpR
    exact (not_le_of_gt hlo) ((Nat.le_floor_iff hR).mp (Nat.mem_primesLE.mp hpR).1)

theorem primeBin_log_sum {R xi : ℝ} (hR : 0 ≤ R) (hxi : 0 ≤ xi) :
    (∑ p ∈ primeBin R xi,Real.log p) = Chebyshev.theta ((1+xi)*R)-Chebyshev.theta R := by
  have hsub : Nat.primesLE ⌊R⌋₊ ⊆ Nat.primesLE ⌊(1+xi)*R⌋₊ := by
    intro p hp
    obtain ⟨hle,hprime⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.floor_mono (by nlinarith)),hprime⟩
  rw [Chebyshev.theta_eq_sum_primesLE,Chebyshev.theta_eq_sum_primesLE]
  simpa only [primeBin] using (Finset.sum_sdiff_eq_sub (f := fun p : ℕ => Real.log p) hsub)

theorem primeBin_log_sum_upper {R xi : ℝ} (hR : 2 ≤ R) (hxi : 0 ≤ xi) (hxi1 : xi ≤ 1) :
    (∑ p ∈ primeBin R xi,Real.log p) ≤ (primeBin R xi).card*(2*Real.log R) := by
  have hR0 : 0 < R := by linarith
  have hupper : (1+xi)*R ≤ R^2 := by nlinarith
  have hb0 : 0 < (1+xi)*R := by positivity
  have hlog : Real.log ((1+xi)*R) ≤ 2*Real.log R := by
    have h := Real.log_le_log hb0 hupper
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  calc
    _ ≤ ∑ _p ∈ primeBin R xi,2*Real.log R := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hprime,_,hhi⟩ := (mem_primeBin hR0.le hxi p).mp hp
      exact (Real.log_le_log (by exact_mod_cast hprime.pos) hhi).trans hlog
    _ = _ := by simp

theorem primeBin_log_sum_lower {R xi : ℝ} (hR : 0 < R) (hxi : 0 ≤ xi) :
    (primeBin R xi).card*Real.log R ≤ ∑ p ∈ primeBin R xi,Real.log p := by
  calc
    _ = ∑ _p ∈ primeBin R xi,Real.log R := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      exact Real.log_le_log hR ((mem_primeBin hR.le hxi p).mp hp).2.1.le

theorem uniform_bin_theta_error {η : ℝ} (hη : 0<η) :
    ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧ ∀ t : ℝ,η ≤ t → t ≤ 1 →
      |Chebyshev.theta ((1+t)*R)-Chebyshev.theta R-t*R| ≤ t*R/2 := by
  have hl := (Metric.tendsto_atTop.mp H4PrimeBinPNT.tendsto_theta_div) (η/8) (by positivity)
  obtain ⟨M,hM⟩ := hl
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (2:ℝ)] with R hm hR
  refine ⟨hR,?_⟩
  intro t ht ht1
  have hr : 0 < R := by linarith
  have ht0 := hη.le.trans ht
  have hge : R≤(1+t)*R := by nlinarith
  have hle : (1+t)*R≤2*R := by nlinarith
  have hbound (y : ℝ) (hy : R≤y) : |Chebyshev.theta y-y| ≤ η/8*y := by
    have h := (hM y (hm.trans hy)).le
    rw [Real.dist_eq] at h
    have hy0 := hr.trans_le hy
    rw [show Chebyshev.theta y/y-1=(Chebyshev.theta y-y)/y by field_simp] at h
    rw [abs_div,abs_of_pos hy0] at h
    simpa only [one_mul] using (div_le_iff₀ hy0).mp h
  have h := abs_sub (Chebyshev.theta ((1+t)*R) - (1+t)*R) (Chebyshev.theta R-R)
  rw [show Chebyshev.theta ((1+t)*R)-Chebyshev.theta R-t*R =
      (Chebyshev.theta ((1+t)*R)-(1+t)*R)-(Chebyshev.theta R-R) by ring]
  have hb := (hbound _ hge).trans (mul_le_mul_of_nonneg_left hle (by positivity))
  have hlow := hbound _ le_rfl
  have hηR := mul_le_mul_of_nonneg_right ht hr.le
  linarith

theorem uniform_prime_bin_count {eta : ℝ} (heta : 0 < eta) :
    ∀ᶠ R : ℝ in atTop,2 ≤ R ∧ ∀ xi : ℝ,eta ≤ xi → xi ≤ 1 →
      xi*R/(4*Real.log R) ≤ (primeBin R xi).card ∧
      (primeBin R xi).card ≤ 2*xi*R/Real.log R := by
  filter_upwards [uniform_bin_theta_error heta] with R hR
  refine ⟨hR.1,?_⟩
  intro xi hxi hxi1
  have hxi0 := heta.le.trans hxi
  have hR0 : 0 < R := by linarith [hR.1]
  have hlog : 0 < Real.log R := Real.log_pos (by linarith [hR.1])
  have he := hR.2 xi hxi hxi1
  rw [← primeBin_log_sum hR0.le hxi0] at he
  have hlow := (abs_le.mp he).1
  have hhigh := (abs_le.mp he).2
  have hcountupper := primeBin_log_sum_upper hR.1 hxi0 hxi1
  have hcountlower := primeBin_log_sum_lower hR0 hxi0
  constructor
  · apply (div_le_iff₀ (show 0 < 4*Real.log R by positivity)).mpr
    nlinarith only [hlow,hcountupper]
  · apply (le_div_iff₀ hlog).mpr
    have hprod := mul_nonneg hxi0 hR0.le
    nlinarith only [hhigh,hcountlower,hprod]

end Erdos687PrimeBin

section MertensLower

open Real Finset Nat

namespace H4Mertens
lemma log_factorial_eq (n : ℕ) :
    Real.log (n.factorial : ℝ) = ∑ m ∈ Ioc 0 n, Real.log m := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [factorial_succ, cast_mul, log_mul (by positivity) (by positivity), ih,
      sum_Ioc_succ_top (by omega)]
    push_cast
    ring

lemma sum_floor_log_le (n : ℕ) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p
      ≤ Real.log (n.factorial : ℝ) := by
  rw [log_factorial_eq]
  have key : ∀ m ∈ Ioc 0 n,
      ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m), Real.log p
        ≤ Real.log m := by
    intro m hm
    have hm0 : m ≠ 0 := by
      simp only [mem_Ioc] at hm
      omega
    rw [← ArithmeticFunction.vonMangoldt_sum]
    calc ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m), Real.log p
        = ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m),
            ArithmeticFunction.vonMangoldt p := by
          apply sum_congr rfl
          intro p hp
          simp only [mem_filter, mem_range] at hp
          rw [ArithmeticFunction.vonMangoldt_apply_prime hp.1.2]
      _ ≤ ∑ i ∈ m.divisors, ArithmeticFunction.vonMangoldt i := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            simp only [mem_filter, mem_range] at hp
            simp only [mem_divisors]
            exact ⟨hp.2, hm0⟩
          · intro i _ _
            exact ArithmeticFunction.vonMangoldt_nonneg
  calc ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p
      = ∑ m ∈ Ioc 0 n,
          ∑ p ∈ ((range (n + 1)).filter Nat.Prime).filter (· ∣ m), Real.log p := by
        simp_rw [sum_filter (s := (range (n + 1)).filter Nat.Prime)]
        rw [sum_comm]
        apply sum_congr rfl
        intro p _
        rw [← sum_filter, sum_const, nsmul_eq_mul, Ioc_filter_dvd_card_eq_div]
    _ ≤ ∑ m ∈ Ioc 0 n, Real.log m := sum_le_sum key

lemma theta_le (n : ℕ) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p ≤ Real.log 4 * n := by
  have h1 := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (cast_nonneg n)
  rw [Chebyshev.theta_eq_sum_primesLE_log] at h1
  exact h1

lemma A_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
      ≤ Real.log n + Real.log 4 := by
  have h1 := sum_floor_log_le n
  have h2 : Real.log (n.factorial : ℝ) ≤ n * Real.log n := by
    have hle := factorial_le_pow n
    have hpos : (0 : ℝ) < n.factorial := by exact_mod_cast factorial_pos n
    calc Real.log (n.factorial : ℝ) ≤ Real.log ((n : ℝ) ^ n) := by
          apply log_le_log hpos
          exact_mod_cast hle
      _ = n * Real.log n := by rw [Real.log_pow]
  have h3 := theta_le n
  have h4 : ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n : ℝ) / p - 1) * Real.log p
      ≤ ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n / p : ℕ) : ℝ) * Real.log p := by
    apply sum_le_sum
    intro p hp
    have hp' : p.Prime := (mem_filter.mp hp).2
    have hlog : 0 ≤ Real.log p := log_nonneg (by exact_mod_cast hp'.one_lt.le)
    apply mul_le_mul_of_nonneg_right _ hlog
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    rw [div_sub_one hp0.ne', div_le_iff₀ hp0]
    have hdm := div_add_mod n p
    have hmod := mod_lt n hp'.pos
    have e1 : (n : ℝ) = p * (n / p : ℕ) + (n % p : ℕ) := by exact_mod_cast hdm.symm
    have e2 : ((n % p : ℕ) : ℝ) < p := by exact_mod_cast hmod
    nlinarith
  have h5 : ∑ p ∈ (range (n + 1)).filter Nat.Prime, ((n : ℝ) / p - 1) * Real.log p
      = n * ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
        - ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro p _
    ring
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h6 : (n : ℝ) * ∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p
      ≤ n * (Real.log n + Real.log 4) := by nlinarith
  exact le_of_mul_le_mul_left h6 hn'

lemma filter_succ (n : ℕ) :
    (range (n + 1 + 1)).filter Nat.Prime
      = if (n + 1).Prime then insert (n + 1) ((range (n + 1)).filter Nat.Prime)
        else (range (n + 1)).filter Nat.Prime := by
  rw [range_add_one (n := n + 1), filter_insert]

lemma not_mem_filter (n : ℕ) : n + 1 ∉ (range (n + 1)).filter Nat.Prime := by
  simp

lemma step_bound (n : ℕ) (hn : 1 ≤ n) :
    -Real.log (1 - ((n + 1 : ℕ) : ℝ)⁻¹) - 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / (n : ℝ) - 1 / (n + 1 : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  push_cast
  have e : (1 : ℝ) - ((n : ℝ) + 1)⁻¹ = n / (n + 1) := by field_simp; ring
  rw [e, log_div hn'.ne' (by positivity)]
  have h := log_le_sub_one_of_pos (x := ((n : ℝ) + 1) / n) (by positivity)
  rw [log_div (by positivity) hn'.ne'] at h
  have e2 : ((n : ℝ) + 1) / n - 1 = 1 / n := by
    field_simp
    ring
  rw [e2] at h
  linarith

lemma main_ind (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ (range (n + 1)).filter Nat.Prime, -Real.log (1 - (p : ℝ)⁻¹)
      - (∑ p ∈ (range (n + 1)).filter Nat.Prime, Real.log p / p) / Real.log n
      ≤ Real.log (Real.log n) - Real.log (Real.log 2) + Real.log 4 / Real.log 2
        - Real.log 4 / Real.log n + 1 - 1 / n := by
  induction n, hn using le_induction with
  | base =>
    have hP : (range (2 + 1)).filter Nat.Prime = {2} := by decide
    rw [hP, sum_singleton, sum_singleton]
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlt : Real.log 2 < 1 := by
      have := log_two_lt_d9
      linarith
    push_cast
    have e1 : (1 : ℝ) - (2 : ℝ)⁻¹ = (2 : ℝ)⁻¹ := by norm_num
    rw [e1, log_inv]
    have e2 : Real.log 2 / 2 / Real.log 2 = 1 / 2 := by field_simp
    rw [e2]
    linarith
  | succ n hn ih =>
    set S := (range (n + 1)).filter Nat.Prime with hS
    have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    have hL : 0 < Real.log n := Real.log_pos hn1
    have hL' : 0 < Real.log ((n : ℝ) + 1) := Real.log_pos (by linarith)
    have hLL : Real.log n < Real.log ((n : ℝ) + 1) := log_lt_log (by linarith) (by linarith)
    have hA := A_le n (by omega)
    have hA0 : 0 ≤ ∑ p ∈ S, Real.log p / p := by
      apply sum_nonneg
      intro p hp
      have hp' : p.Prime := (mem_filter.mp hp).2
      exact div_nonneg (log_nonneg (by exact_mod_cast hp'.one_lt.le)) (cast_nonneg p)
    -- the increment
    have hinc : ∑ p ∈ (range (n + 1 + 1)).filter Nat.Prime, -Real.log (1 - (p : ℝ)⁻¹)
        - (∑ p ∈ (range (n + 1 + 1)).filter Nat.Prime, Real.log p / p) / Real.log ((n : ℝ) + 1)
        ≤ ∑ p ∈ S, -Real.log (1 - (p : ℝ)⁻¹) - (∑ p ∈ S, Real.log p / p) / Real.log ((n : ℝ) + 1)
          + (1 / (n : ℝ) - 1 / (n + 1 : ℝ)) := by
      rw [filter_succ]
      split_ifs with hpr
      · rw [sum_insert (not_mem_filter n), sum_insert (not_mem_filter n)]
        have hsb := step_bound n (by omega)
        have e : Real.log (((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) / Real.log ((n : ℝ) + 1)
            = 1 / ((n + 1 : ℕ) : ℝ) := by
          push_cast
          field_simp
        rw [add_div, e]
        linarith
      · have : (0 : ℝ) ≤ 1 / (n : ℝ) - 1 / (n + 1 : ℝ) := by
          rw [div_sub_div _ _ (by positivity) (by positivity)]
          apply div_nonneg <;> nlinarith
        linarith
    -- the change of logarithm in the denominator
    have hden : (∑ p ∈ S, Real.log p / p) / Real.log n - (∑ p ∈ S, Real.log p / p) / Real.log ((n : ℝ) + 1)
        ≤ Real.log (Real.log ((n : ℝ) + 1)) - Real.log (Real.log n)
          + Real.log 4 / Real.log n - Real.log 4 / Real.log ((n : ℝ) + 1) := by
      have hd : 0 ≤ 1 / Real.log n - 1 / Real.log ((n : ℝ) + 1) := by
        rw [div_sub_div _ _ hL.ne' hL'.ne']
        apply div_nonneg <;> nlinarith
      have h1 : (∑ p ∈ S, Real.log p / p) * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1))
          ≤ (Real.log n + Real.log 4) * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hA hd
      have h2 : 1 - (Real.log ((n : ℝ) + 1) / Real.log n)⁻¹ ≤ Real.log (Real.log ((n : ℝ) + 1) / Real.log n) :=
        one_sub_inv_le_log_of_pos (by positivity)
      rw [log_div hL'.ne' hL.ne', inv_div] at h2
      have e3 : (Real.log n + Real.log 4) * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1))
          = (1 - Real.log n / Real.log ((n : ℝ) + 1)) + (Real.log 4 / Real.log n - Real.log 4 / Real.log ((n : ℝ) + 1)) := by
        field_simp
      have e4 : (∑ p ∈ S, Real.log p / p) / Real.log n - (∑ p ∈ S, Real.log p / p) / Real.log ((n : ℝ) + 1)
          = (∑ p ∈ S, Real.log p / p) * (1 / Real.log n - 1 / Real.log ((n : ℝ) + 1)) := by ring
      rw [e4]
      linarith
    push_cast
    linarith

theorem mertens_lower : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ x : ℕ, 2 ≤ x →
    c₀ / Real.log (x : ℝ) ≤
      ∏ p ∈ (range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : 0 ≤ Real.log 4 := log_nonneg (by norm_num)
  refine ⟨exp (-(1 + Real.log 4 / Real.log 2
    + (-Real.log (Real.log 2) + Real.log 4 / Real.log 2 + 1))), exp_pos _, ?_⟩
  intro x hx
  have hx1 : (1 : ℝ) < x := by exact_mod_cast (by omega : 1 < x)
  have hL : 0 < Real.log x := Real.log_pos hx1
  have hind := main_ind x hx
  have hA := A_le x (by omega)
  have hL2 : Real.log 2 ≤ Real.log x := log_le_log (by norm_num) (by exact_mod_cast hx)
  have hAdiv : (∑ p ∈ (range (x + 1)).filter Nat.Prime, Real.log p / p) / Real.log x
      ≤ 1 + Real.log 4 / Real.log 2 := by
    rw [div_le_iff₀ hL]
    have h1 : Real.log 4 ≤ Real.log 4 / Real.log 2 * Real.log x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      nlinarith
    nlinarith
  have h4 : 0 ≤ Real.log 4 / Real.log x := div_nonneg hK hL.le
  have h5 : 0 ≤ 1 / (x : ℝ) := by positivity
  have hG : ∑ p ∈ (range (x + 1)).filter Nat.Prime, -Real.log (1 - (p : ℝ)⁻¹)
      ≤ Real.log (Real.log x) + (1 + Real.log 4 / Real.log 2
        + (-Real.log (Real.log 2) + Real.log 4 / Real.log 2 + 1)) := by
    linarith
  have hfac_pos : ∀ p ∈ (range (x + 1)).filter Nat.Prime, (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have hp' : p.Prime := (mem_filter.mp hp).2
    have h1 : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    have h2 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ h1
    linarith
  have hprod_pos : 0 < ∏ p ∈ (range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹) :=
    prod_pos hfac_pos
  have hlogprod : Real.log (∏ p ∈ (range (x + 1)).filter Nat.Prime, (1 - (p : ℝ)⁻¹))
      = -∑ p ∈ (range (x + 1)).filter Nat.Prime, -Real.log (1 - (p : ℝ)⁻¹) := by
    rw [log_prod (fun p hp => (hfac_pos p hp).ne'), sum_neg_distrib, neg_neg]
  rw [← log_le_log_iff (div_pos (exp_pos _) hL) hprod_pos, hlogprod,
    log_div (exp_pos _).ne' hL.ne', log_exp]
  linarith

end H4Mertens


end MertensLower


-- ============================================================================
-- Section 2: Shifted Selberg Upper Sieve
-- ============================================================================
section ShiftedSelberg

open Finset Real
open scoped Classical

namespace H4Selberg

private lemma log_le_harmonic {n : ℕ} (hn : 1 ≤ n) :
    Real.log (n : ℝ) ≤ ∑ k ∈ Icc 1 n, (k : ℝ)⁻¹ := by
  have hsucc : ∀ m : ℕ, 1 ≤ m → Real.log ((m + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Icc 1 m, (k : ℝ)⁻¹ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      simp only [Icc_self, sum_singleton, Nat.cast_one, inv_one, Nat.reduceAdd, Nat.cast_ofNat]
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hstep : Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (k + 2 : ℕ)) hk1_pos)
        rw [Real.log_div (by positivity) hk1_pos.ne'] at h1
        have h2 : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = ((k + 1 : ℕ) : ℝ)⁻¹ := by
          push_cast; field_simp; ring
        linarith
      linarith
  have h1 : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast (by omega : n ≤ n + 1))
  exact h1.trans (hsucc n hn)

private lemma crt_finset_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (c : ℕ → ℕ) :
    ∃ r : ℕ, ∀ n : ℕ, (∀ p ∈ S, n ≡ c p [MOD p]) ↔ n ≡ r [MOD ∏ p ∈ S, p] := by
  induction S using Finset.cons_induction with
  | empty =>
    refine ⟨0, fun n => ?_⟩
    simp [Nat.ModEq, Nat.mod_one]
  | cons q T hqT ih =>
    have hq : q.Prime := hS q (mem_cons_self q T)
    have hT : ∀ p ∈ T, p.Prime := fun p hp => hS p (mem_cons_of_mem hp)
    obtain ⟨rT, hrT⟩ := ih hT
    have hcop : Nat.Coprime q (∏ p ∈ T, p) :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hq (hT p hp)).2 (fun heq => hqT (heq ▸ hp))
    let sol := Nat.chineseRemainder hcop (c q) rT
    refine ⟨sol.1, fun n => ?_⟩
    rw [Finset.prod_cons, ← Nat.modEq_and_modEq_iff_modEq_mul hcop]
    constructor
    · intro h
      refine ⟨(h q (mem_cons_self q T)).trans sol.2.1.symm, ?_⟩
      exact ((hrT n).mp (fun p hp => h p (mem_cons_of_mem hp))).trans sol.2.2.symm
    · rintro ⟨hqn, hTn⟩ p hp
      rcases mem_cons.mp hp with rfl | hpT
      · exact hqn.trans sol.2.1
      · exact (hrT n).mpr (hTn.trans sol.2.2) p hpT

private lemma crt_squarefree_exists {m : ℕ} (hm : Squarefree m) (c : ℕ → ℕ) :
    ∃ r : ℕ, ∀ n : ℕ, (∀ p ∈ m.primeFactors, n ≡ c p [MOD p]) ↔ n ≡ r [MOD m] := by
  have hprod : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hm
  obtain ⟨r, hr⟩ := crt_finset_primes m.primeFactors (fun _ hp => Nat.prime_of_mem_primeFactors hp) c
  refine ⟨r, fun n => ?_⟩
  simpa only [hprod] using hr n

private lemma card_Icc_modEq_approx (M Y : ℕ) {m : ℕ} (hm_pos : 0 < m) (r : ℕ) :
    |(((Icc (M + 1) (M + Y)).filter fun n => n ≡ r [MOD m]).card : ℝ) - (Y : ℝ) / (m : ℝ)| ≤ 1 := by
  let shift := m - r % m
  have hshift_mod : ∀ n : ℕ, n ≡ r [MOD m] ↔ m ∣ (n + shift) := by
    intro n
    rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero]
    have hrm : r % m < m := Nat.mod_lt r hm_pos
    have hnm : n % m < m := Nat.mod_lt n hm_pos
    have h1 : (n + shift) % m = (n % m + shift) % m := by
      simp [Nat.add_mod]
    rw [h1]
    constructor
    · intro h
      rw [h]
      have : r % m + shift = m := by dsimp [shift]; omega
      rw [this, Nat.mod_self]
    · intro h
      have hlt : n % m + shift < 2 * m := by dsimp [shift]; omega
      have hpos : 0 < n % m + shift := by dsimp [shift]; omega
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
      have hk1 : k = 1 := by
        have : k * m = n % m + shift := by linarith
        nlinarith
      subst hk1
      dsimp [shift] at hk
      omega
  have hcard_eq : ((Icc (M + 1) (M + Y)).filter fun n => n ≡ r [MOD m]).card =
      ((Icc (M + shift + 1) (M + shift + Y)).filter fun t => m ∣ t).card := by
    refine Finset.card_nbij (fun n => n + shift) ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnI, hmod⟩ := mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hnI
      show n + shift ∈ (Icc (M + shift + 1) (M + shift + Y)).filter _
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (hshift_mod n).mp hmod⟩
    · intro n₁ _ n₂ _ h; dsimp only at h; omega
    · intro t ht
      obtain ⟨htI, hdvd⟩ := mem_filter.mp ht
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp htI
      refine ⟨t - shift, mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩), by dsimp only; omega⟩
      exact (hshift_mod (t - shift)).mpr (by rwa [Nat.sub_add_cancel (by omega)])
  rw [hcard_eq]
  set M' := M + shift
  have hcard_m : ((Icc (M' + 1) (M' + Y)).filter fun n => m ∣ n).card =
      (M' + Y) / m - M' / m := by
    have himg : (Icc (M' + 1) (M' + Y)).filter (fun n => m ∣ n) =
        (Icc (M' / m + 1) ((M' + Y) / m)).image (fun q => m * q) := by
      ext n
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hn1, hn2⟩, ⟨q, rfl⟩⟩
        refine ⟨q, ⟨?_, ?_⟩, rfl⟩
        · by_contra hlt
          have hq_le : q ≤ M' / m := by omega
          have hmul : m * q ≤ m * (M' / m) := Nat.mul_le_mul_left m hq_le
          have hle_M : m * (M' / m) ≤ M' := Nat.mul_div_le M' m
          omega
        · exact (Nat.le_div_iff_mul_le hm_pos).mpr (by rw [Nat.mul_comm]; exact hn2)
      · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
        have hdm : m * (M' / m) + M' % m = M' := Nat.div_add_mod M' m
        have hrem : M' % m < m := Nat.mod_lt M' hm_pos
        have hlo : M' + 1 ≤ m * q := by
          have : m * (M' / m + 1) ≤ m * q := Nat.mul_le_mul_left m hq1
          rw [Nat.mul_add, Nat.mul_one] at this
          omega
        have hhi : m * q ≤ M' + Y := by
          rw [Nat.mul_comm]
          exact (Nat.le_div_iff_mul_le hm_pos).mp hq2
        exact ⟨⟨hlo, hhi⟩, ⟨q, rfl⟩⟩
    rw [himg, Finset.card_image_of_injective _ (fun q₁ q₂ h => Nat.eq_of_mul_eq_mul_left hm_pos h),
      Nat.card_Icc]
    omega
  rw [hcard_m]
  have hle_div : M' / m ≤ (M' + Y) / m := Nat.div_le_div_right (Nat.le_add_right M' Y)
  rw [Nat.cast_sub hle_div]
  have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have h1 : ((M' + Y : ℕ) : ℝ) - (m : ℝ) < (m : ℝ) * (((M' + Y) / m : ℕ) : ℝ) := by
    have hnat : M' + Y < m * ((M' + Y) / m + 1) := by
      have hdm := Nat.div_add_mod (M' + Y) m
      have hrm := Nat.mod_lt (M' + Y) hm_pos
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hr : ((M' + Y : ℕ) : ℝ) < (m : ℝ) * ((((M' + Y) / m : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
    linarith
  have h2 : (m : ℝ) * (((M' + Y) / m : ℕ) : ℝ) ≤ ((M' + Y : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_div_le (M' + Y) m
  have h3 : (M' : ℝ) - (m : ℝ) < (m : ℝ) * ((M' / m : ℕ) : ℝ) := by
    have hnat : M' < m * (M' / m + 1) := by
      have hdm := Nat.div_add_mod M' m
      have hrm := Nat.mod_lt M' hm_pos
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hr : (M' : ℝ) < (m : ℝ) * (((M' / m : ℕ) : ℝ) + 1) := by exact_mod_cast hnat
    linarith
  have h4 : (m : ℝ) * ((M' / m : ℕ) : ℝ) ≤ (M' : ℝ) := by
    exact_mod_cast Nat.mul_div_le M' m
  have hMY : ((M' + Y : ℕ) : ℝ) = (M' : ℝ) + (Y : ℝ) := by push_cast; rfl
  have hY_eq : (m : ℝ) * ((Y : ℝ) / (m : ℝ)) = (Y : ℝ) := mul_div_cancel₀ (Y : ℝ) hm_pos_r.ne'
  rw [abs_le]
  constructor
  · have hlo : (m : ℝ) * (-1) ≤
        (m : ℝ) * ((((M' + Y) / m : ℕ) : ℝ) - ((M' / m : ℕ) : ℝ) - (Y : ℝ) / (m : ℝ)) := by
      linarith
    exact le_of_mul_le_mul_left hlo hm_pos_r
  · have hhi : (m : ℝ) * ((((M' + Y) / m : ℕ) : ℝ) - ((M' / m : ℕ) : ℝ) - (Y : ℝ) / (m : ℝ)) ≤
        (m : ℝ) * 1 := by
      linarith
    exact le_of_mul_le_mul_left hhi hm_pos_r

private lemma smooth_recip_sum_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (z : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 z)
    (hsmooth : ∀ n ∈ A, ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S) :
    ∑ n ∈ A, (n : ℝ)⁻¹ ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ := by
  induction S using Finset.cons_induction generalizing A with
  | empty =>
    rw [Finset.prod_empty]
    have hA_sub : A ⊆ {1} := by
      intro n hn
      have hnI := mem_Icc.mp (hA hn)
      have hn1 : n = 1 := by
        by_contra hne
        exact Finset.notMem_empty _ (hsmooth n hn n.minFac (Nat.minFac_prime hne) (Nat.minFac_dvd n))
      exact mem_singleton.mpr hn1
    calc
      ∑ n ∈ A, (n : ℝ)⁻¹ ≤ ∑ n ∈ ({1} : Finset ℕ), (n : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hA_sub (fun _ _ _ => by positivity)
      _ = 1 := by simp
  | cons q T hqT ih =>
    have hq : q.Prime := hS q (mem_cons_self q T)
    have hT : ∀ p ∈ T, p.Prime := fun p hp => hS p (mem_cons_of_mem hp)
    let Ae : ℕ → Finset ℕ := fun e => A.filter (fun n => n.factorization q = e)
    have hpart : A = (range (z + 1)).biUnion Ae := by
      ext n
      simp only [Ae, mem_biUnion, mem_range, mem_filter]
      constructor
      · intro hn
        refine ⟨n.factorization q, ?_, hn, rfl⟩
        have hnI := mem_Icc.mp (hA hn)
        have hpow_le : q ^ (n.factorization q) ≤ n :=
          Nat.le_of_dvd (by omega) (Nat.ordProj_dvd n q)
        have hlt_pow : n.factorization q < q ^ (n.factorization q) :=
          lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hq.two_le _)
        omega
      · rintro ⟨_, _, hn, _⟩; exact hn
    have hpw : (range (z + 1) : Set ℕ).PairwiseDisjoint Ae := by
      intro e₁ _ e₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro n hn₁ hn₂
      exact hne ((mem_filter.mp hn₁).2.symm.trans (mem_filter.mp hn₂).2)
    have hsum_e : ∀ e ∈ range (z + 1),
        ∑ n ∈ Ae e, (n : ℝ)⁻¹ ≤ ((q : ℝ)⁻¹) ^ e * ∏ p ∈ T, (1 - (p : ℝ)⁻¹)⁻¹ := by
      intro e _
      let Be := (Ae e).image (fun n => n / q ^ e)
      have hBe_sub : Be ⊆ Icc 1 z := by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        have hnI := mem_Icc.mp (hA (mem_filter.mp hn).1)
        have hdvd : q ^ e ∣ n := (mem_filter.mp hn).2 ▸ Nat.ordProj_dvd n q
        have hmul : q ^ e * (n / q ^ e) = n := Nat.mul_div_cancel' hdvd
        exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega,
          (Nat.div_le_self n (q ^ e)).trans hnI.2⟩
      have hBe_smooth : ∀ m ∈ Be, ∀ p : ℕ, p.Prime → p ∣ m → p ∈ T := by
        intro m hm p hp hpm
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        have hnA := (mem_filter.mp hn).1
        have hnI := mem_Icc.mp (hA hnA)
        have hdvd : q ^ e ∣ n := (mem_filter.mp hn).2 ▸ Nat.ordProj_dvd n q
        have hmul : q ^ e * (n / q ^ e) = n := Nat.mul_div_cancel' hdvd
        have hpn : p ∣ n := dvd_trans hpm ⟨q ^ e, by rw [Nat.mul_comm]; exact hmul.symm⟩
        rcases mem_cons.mp (hsmooth n hnA p hp hpn) with hpq | hpT
        · exfalso
          rw [hpq] at hpm
          obtain ⟨k, hk⟩ := hpm
          have heq : n.factorization q = e := (mem_filter.mp hn).2
          have hpow1 : q ^ (e + 1) ∣ n := ⟨k, by rw [pow_succ, mul_assoc, ← hk, hmul]⟩
          have hle := (hq.pow_dvd_iff_le_factorization (by omega : n ≠ 0)).mp hpow1
          omega
        · exact hpT
      have hinj : Set.InjOn (fun n => n / q ^ e) (Ae e : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ hdiv
        dsimp only at hdiv
        have h1 : q ^ e ∣ n₁ := (mem_filter.mp (mem_coe.mp hn₁)).2 ▸ Nat.ordProj_dvd n₁ q
        have h2 : q ^ e ∣ n₂ := (mem_filter.mp (mem_coe.mp hn₂)).2 ▸ Nat.ordProj_dvd n₂ q
        calc
          n₁ = q ^ e * (n₁ / q ^ e) := (Nat.mul_div_cancel' h1).symm
          _ = q ^ e * (n₂ / q ^ e) := by rw [hdiv]
          _ = n₂ := Nat.mul_div_cancel' h2
      have hfactor : ∑ n ∈ Ae e, (n : ℝ)⁻¹ = ((q : ℝ)⁻¹) ^ e * ∑ m ∈ Be, (m : ℝ)⁻¹ := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hdvd : q ^ e ∣ n := (mem_filter.mp hn).2 ▸ Nat.ordProj_dvd n q
        have hmul : (n : ℝ) = ((q : ℝ) ^ e) * ((n / q ^ e : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdvd).symm
        rw [hmul, mul_inv, inv_pow]
      rw [hfactor]
      exact mul_le_mul_of_nonneg_left (ih hT Be hBe_sub hBe_smooth) (by positivity)
    have hgeom : ∑ e ∈ range (z + 1), ((q : ℝ)⁻¹) ^ e ≤ (1 - (q : ℝ)⁻¹)⁻¹ := by
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
      have hq_inv_le : (q : ℝ)⁻¹ ≤ 1 / 2 := by
        simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) hq2
      have h1_sub_pos : 0 < 1 - (q : ℝ)⁻¹ := by linarith
      rw [geom_sum_eq (by linarith)]
      have hpow_nn : (0 : ℝ) ≤ ((q : ℝ)⁻¹) ^ (z + 1) := by positivity
      have heq : (((q : ℝ)⁻¹) ^ (z + 1) - 1) / ((q : ℝ)⁻¹ - 1) =
          (1 - ((q : ℝ)⁻¹) ^ (z + 1)) / (1 - (q : ℝ)⁻¹) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [heq, inv_eq_one_div (1 - (q : ℝ)⁻¹)]
      exact div_le_div_of_nonneg_right (by linarith) h1_sub_pos.le
    have hT_nn : 0 ≤ ∏ p ∈ T, (1 - (p : ℝ)⁻¹)⁻¹ := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hT p hp).two_le
      have hinv : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
      exact inv_nonneg.mpr (by linarith)
    calc
      ∑ n ∈ A, (n : ℝ)⁻¹ = ∑ e ∈ range (z + 1), ∑ n ∈ Ae e, (n : ℝ)⁻¹ := by
        conv_lhs => rw [hpart]; exact Finset.sum_biUnion hpw
      _ ≤ ∑ e ∈ range (z + 1), ((q : ℝ)⁻¹) ^ e * ∏ p ∈ T, (1 - (p : ℝ)⁻¹)⁻¹ := Finset.sum_le_sum hsum_e
      _ = (∑ e ∈ range (z + 1), ((q : ℝ)⁻¹) ^ e) * ∏ p ∈ T, (1 - (p : ℝ)⁻¹)⁻¹ :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ (1 - (q : ℝ)⁻¹)⁻¹ * ∏ p ∈ T, (1 - (p : ℝ)⁻¹)⁻¹ := mul_le_mul_of_nonneg_right hgeom hT_nn
      _ = ∏ p ∈ cons q T hqT, (1 - (p : ℝ)⁻¹)⁻¹ := by rw [Finset.prod_cons]

private lemma squarefree_divisors_moebius_sum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    ∀ m ∈ (∏ p ∈ P, p).divisors,
      (ArithmeticFunction.moebius m : ℝ) ^ 2 = 1 ∧
      (∑ j ∈ m.divisors, (ArithmeticFunction.moebius j : ℝ) = if m = 1 then 1 else 0) ∧
      ((m : ℝ)⁻¹ * (∏ p ∈ m.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) = (Nat.totient m : ℝ)⁻¹) := by
  induction P using Finset.cons_induction with
  | empty =>
    intro m hm
    simp only [Finset.prod_empty, Nat.divisors_one, mem_singleton] at hm
    subst hm
    simp
  | cons q T hqT ih =>
    have hq : q.Prime := hP q (mem_cons_self q T)
    have hT : ∀ p ∈ T, p.Prime := fun p hp => hP p (mem_cons_of_mem hp)
    let QT := ∏ p ∈ T, p
    have hQT_pos : 0 < QT := Finset.prod_pos fun p hp => (hT p hp).pos
    have hcop_qQT : Nat.Coprime q QT :=
      Nat.Coprime.prod_right fun p hp =>
        (Nat.coprime_primes hq (hT p hp)).2 (fun heq => hqT (heq ▸ hp))
    intro m hm
    rw [Finset.prod_cons] at hm
    have hdiv_m := (Nat.mem_divisors.mp hm).1
    by_cases hqm : q ∣ m
    · obtain ⟨d, rfl⟩ := hqm
      have hd_dvd : d ∣ QT := (Nat.mul_dvd_mul_iff_left hq.pos).mp hdiv_m
      have hd_mem : d ∈ QT.divisors := Nat.mem_divisors.mpr ⟨hd_dvd, hQT_pos.ne'⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hQT_pos
      have hcop_qd : Nat.Coprime q d := hcop_qQT.coprime_dvd_right hd_dvd
      obtain ⟨ih_sq, ih_sum, ih_tot⟩ := ih hT d hd_mem
      refine ⟨?_, ?_, ?_⟩
      · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_qd,
          ArithmeticFunction.moebius_apply_prime hq]
        push_cast
        nlinarith [ih_sq]
      · have hqm_ne1 : q * d ≠ 1 := by
          have := hq.two_le
          nlinarith
        rw [if_neg hqm_ne1]
        have hdiv_qd : (q * d).divisors = d.divisors ∪ d.divisors.image (fun j => q * j) := by
          ext j
          simp only [Nat.mem_divisors, mem_union, mem_image]
          have hqd0 : q * d ≠ 0 := Nat.mul_ne_zero hq.ne_zero hd_pos.ne'
          constructor
          · rintro ⟨hjd, _⟩
            by_cases hqj : q ∣ j
            · obtain ⟨j', rfl⟩ := hqj
              exact Or.inr ⟨j', ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp hjd, hd_pos.ne'⟩, rfl⟩
            · exact Or.inl ⟨((hq.coprime_iff_not_dvd).mpr hqj).symm.dvd_of_dvd_mul_left hjd, hd_pos.ne'⟩
          · rintro (⟨hjd, _⟩ | ⟨j', ⟨hj'd, _⟩, rfl⟩)
            · exact ⟨dvd_mul_of_dvd_right hjd q, hqd0⟩
            · exact ⟨Nat.mul_dvd_mul_left q hj'd, hqd0⟩
        have hdisj_qd : Disjoint d.divisors (d.divisors.image (fun j => q * j)) := by
          rw [Finset.disjoint_left]
          intro j hjd hjim
          obtain ⟨j', _, rfl⟩ := mem_image.mp hjim
          have hqd_dvd : q ∣ d := dvd_trans (dvd_mul_right q j') (Nat.mem_divisors.mp hjd).1
          exact hq.not_dvd_one (hcop_qd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqd_dvd)
        rw [hdiv_qd, Finset.sum_union hdisj_qd,
          Finset.sum_image (fun j₁ _ j₂ _ h => Nat.eq_of_mul_eq_mul_left hq.pos h)]
        have hneg_sum : ∑ j ∈ d.divisors, (ArithmeticFunction.moebius (q * j) : ℝ) =
            -(∑ j ∈ d.divisors, (ArithmeticFunction.moebius j : ℝ)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hcop_qj : Nat.Coprime q j := hcop_qd.coprime_dvd_right (Nat.mem_divisors.mp hj).1
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_qj,
            ArithmeticFunction.moebius_apply_prime hq]
          push_cast
          ring
        rw [hneg_sum]
        ring
      · have hpf_eq : (q * d).primeFactors = insert q d.primeFactors := by
          rw [Nat.primeFactors_mul hq.ne_zero hd_pos.ne', hq.primeFactors, Finset.singleton_union]
        have hq_not_pf : q ∉ d.primeFactors := by
          intro hmem
          have hqd_dvd : q ∣ d := Nat.dvd_of_mem_primeFactors hmem
          exact hq.not_dvd_one (hcop_qd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqd_dvd)
        rw [hpf_eq, Finset.prod_insert hq_not_pf, Nat.totient_mul hcop_qd, Nat.totient_prime hq]
        have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
        have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          rw [Nat.cast_sub hq.one_le, Nat.cast_one]
        have hq1_ne : (q : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
          linarith
        have hq_fac : (q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹)⁻¹ = (((q - 1 : ℕ) : ℝ))⁻¹ := by
          rw [hq_sub]
          field_simp
        calc
          ((q * d : ℕ) : ℝ)⁻¹ * ((1 - (q : ℝ)⁻¹)⁻¹ * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹)
              = ((q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹)⁻¹) *
                  ((d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) := by
                push_cast; ring
          _ = (((q - 1 : ℕ) : ℝ))⁻¹ * (Nat.totient d : ℝ)⁻¹ := by rw [hq_fac, ih_tot]
          _ = (((q - 1) * Nat.totient d : ℕ) : ℝ)⁻¹ := by push_cast; ring
    · have hd_dvd : m ∣ QT :=
        ((hq.coprime_iff_not_dvd).mpr hqm).symm.dvd_of_dvd_mul_left hdiv_m
      exact ih hT m (Nat.mem_divisors.mpr ⟨hd_dvd, hQT_pos.ne'⟩)



lemma totient_cast_eq_mul_prod (Q : ℕ) (hQ : 0 < Q) :
    (Q.totient : ℝ) = (Q : ℝ) * ∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹) := by
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    by_cases hQ1 : Q = 1
    · subst hQ1; simp
    · have hp : Q.minFac.Prime := Nat.minFac_prime hQ1
      have hpd : Q.minFac ∣ Q := Nat.minFac_dvd Q
      set p := Q.minFac
      set m := Q / p
      have hpm : p * m = Q := Nat.mul_div_cancel' hpd
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hpm; omega
      have hm_lt : m < Q := by
        have := hp.two_le
        nlinarith
      have ihm := ih m hm_lt hm_pos
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      by_cases hpm_dvd : p ∣ m
      · have hpf_eq : Q.primeFactors = m.primeFactors := by
          rw [← hpm, Nat.primeFactors_mul hp.ne_zero hm_pos.ne', hp.primeFactors]
          ext q
          simp only [Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro (rfl | hq)
            · exact Nat.mem_primeFactors.mpr ⟨hp, hpm_dvd, hm_pos.ne'⟩
            · exact hq
          · exact Or.inr
        have htot : Q.totient = p * m.totient := by
          rw [← hpm, Nat.totient_mul_of_prime_of_dvd hp hpm_dvd]
        rw [hpf_eq, htot, ← hpm]
        push_cast
        rw [ihm]
        ring
      · have hcop : Nat.Coprime p m := (hp.coprime_iff_not_dvd).mpr hpm_dvd
        have hp_not : p ∉ m.primeFactors := fun h => hpm_dvd (Nat.dvd_of_mem_primeFactors h)
        have hpf_eq : Q.primeFactors = insert p m.primeFactors := by
          rw [← hpm, Nat.primeFactors_mul hp.ne_zero hm_pos.ne', hp.primeFactors, Finset.singleton_union]
        have htot : Q.totient = (p - 1) * m.totient := by
          rw [← hpm, Nat.totient_mul hcop, Nat.totient_prime hp]
        rw [hpf_eq, Finset.prod_insert hp_not, htot, ← hpm]
        have hpsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Nat.cast_sub hp.one_le, Nat.cast_one]
        push_cast
        rw [hpsub, ihm]
        field_simp

lemma prod_inv_one_sub_primeFactors (Q : ℕ) (hQ : 0 < Q) :
    ∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ = (Q : ℝ) / (Q.totient : ℝ) := by
  have hfac_pos : ∀ p ∈ Q.primeFactors, (0 : ℝ) < 1 - (p : ℝ)⁻¹ := by
    intro p hp
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hinv : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
    linarith
  have hprod_pos : 0 < ∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹) := Finset.prod_pos hfac_pos
  have htot_eq := totient_cast_eq_mul_prod Q hQ
  have htot_pos : (0 : ℝ) < (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  rw [Finset.prod_inv_distrib, eq_div_iff htot_pos.ne', htot_eq]
  field_simp [hprod_pos.ne']

/-- Generalized shifted Selberg upper sieve restricted to primes `p ≤ z` not dividing `Q`. -/
lemma selberg_coprime_Icc_upper {z : ℕ} (hz : 2 ≤ z) (Q : ℕ) (hQ : 0 < Q) (M Y : ℕ) (c : ℕ → ℕ) :
    (((Icc (M + 1) (M + Y)).filter fun n =>
        ∀ p ≤ z, p.Prime → ¬ p ∣ Q → ¬ (n ≡ c p [MOD p])).card : ℝ) ≤
      (Y : ℝ) * (Q : ℝ) / ((Q.totient : ℝ) * Real.log (z : ℝ)) + (z : ℝ) ^ 6 := by
  let Pz := ((range (z + 1)).filter Nat.Prime).filter (fun p => ¬ p ∣ Q)
  have hPz : ∀ p ∈ Pz, p.Prime := fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2
  have hPz_ndvd : ∀ p ∈ Pz, ¬ p ∣ Q := fun _ hp => (mem_filter.mp hp).2
  let Qz := ∏ p ∈ Pz, p
  have hQz_pos : 0 < Qz := Finset.prod_pos fun p hp => (hPz p hp).pos
  have hsqf := squarefree_divisors_moebius_sum hPz
  let Tz := Qz.divisors.filter (fun d => d ≤ z)
  have h1_Tz : 1 ∈ Tz := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd Qz, hQz_pos.ne'⟩, by omega⟩
  -- Step 1: Lower-bound `J = ∑_{k ∈ Tz} 1 / φ(k) ≥ (φ(Q) / Q) * log z` and `1 ≤ J`.
  let J : ℝ := ∑ k ∈ Tz, (Nat.totient k : ℝ)⁻¹
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hQ_posR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hQphi_posR : (0 : ℝ) < (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hJ_ge_one : (1 : ℝ) ≤ J := by
    have h1 : (Nat.totient 1 : ℝ)⁻¹ ≤ ∑ k ∈ Tz, (Nat.totient k : ℝ)⁻¹ :=
      Finset.single_le_sum (f := fun k => (Nat.totient k : ℝ)⁻¹)
        (fun k _ => inv_nonneg.mpr (Nat.cast_nonneg _)) h1_Tz
    simpa [J] using h1
  have hJ_pos : 0 < J := lt_of_lt_of_le zero_lt_one hJ_ge_one
  have hJ_mul_ge : Real.log (z : ℝ) ≤ J * ((Q : ℝ) / (Q.totient : ℝ)) := by
    let radQ : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ Q), p
    have hradQ_dvd : ∀ n : ℕ, radQ n ∣ n := fun n =>
      dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)) (Nat.prod_primeFactors_dvd n)
    have hradQ_mem : ∀ n ∈ Icc 1 z, radQ n ∈ Tz := by
      intro n hn
      have hnI := mem_Icc.mp hn
      have hpf_sub : n.primeFactors.filter (fun p => ¬ p ∣ Q) ⊆ Pz := by
        intro p hp
        obtain ⟨hpn, hndvd⟩ := mem_filter.mp hp
        have hpp := Nat.prime_of_mem_primeFactors hpn
        have hple := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpn)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hpp⟩, hndvd⟩
      have hdvd_Qz : radQ n ∣ Qz := Finset.prod_dvd_prod_of_subset _ _ _ hpf_sub
      have hle_z : radQ n ≤ z := (Nat.le_of_dvd (by omega) (hradQ_dvd n)).trans hnI.2
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd_Qz, hQz_pos.ne'⟩, hle_z⟩
    have hpart_z : Icc 1 z = Tz.biUnion (fun k => (Icc 1 z).filter (fun n => radQ n = k)) := by
      ext n
      simp only [mem_biUnion, mem_filter]
      constructor
      · intro hn; exact ⟨radQ n, hradQ_mem n hn, hn, rfl⟩
      · rintro ⟨_, _, hn, _⟩; exact hn
    have hpw_z : (Tz : Set ℕ).PairwiseDisjoint (fun k => (Icc 1 z).filter (fun n => radQ n = k)) := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro n h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hfiber : ∀ k ∈ Tz,
        ∑ n ∈ (Icc 1 z).filter (fun n => radQ n = k), (n : ℝ)⁻¹ ≤
          (Nat.totient k : ℝ)⁻¹ * ((Q : ℝ) / (Q.totient : ℝ)) := by
      intro k hk
      have hkQz : k ∈ Qz.divisors := (mem_filter.mp hk).1
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hkQz).1 hQz_pos
      have hdisj_pf : Disjoint k.primeFactors Q.primeFactors := by
        rw [Finset.disjoint_left]
        intro p hpk hpQ
        have hpp := Nat.prime_of_mem_primeFactors hpk
        have hp_dvd_Qz : p ∣ Qz := dvd_trans (Nat.dvd_of_mem_primeFactors hpk) (Nat.mem_divisors.mp hkQz).1
        obtain ⟨q, hqPz, hpq⟩ := (hpp.prime.dvd_finsetProd_iff _).mp hp_dvd_Qz
        have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hpp (hPz q hqPz)).mp hpq
        subst hpeq
        exact hPz_ndvd p hqPz (Nat.dvd_of_mem_primeFactors hpQ)
      let Ak := ((Icc 1 z).filter (fun n => radQ n = k)).image (fun n => n / k)
      have hAk_sub : Ak ⊆ Icc 1 z := by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        have hnI := mem_Icc.mp (mem_filter.mp hn).1
        have hdvd_kn : k ∣ n := (mem_filter.mp hn).2 ▸ hradQ_dvd n
        have hmul : k * (n / k) = n := Nat.mul_div_cancel' hdvd_kn
        exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hmul; omega,
          (Nat.div_le_self n k).trans hnI.2⟩
      have hAk_smooth : ∀ m ∈ Ak, ∀ p : ℕ, p.Prime → p ∣ m → p ∈ k.primeFactors ∪ Q.primeFactors := by
        intro m hm p hp hpm
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hm
        have hnI := mem_Icc.mp (mem_filter.mp hn).1
        have hrad_eq : radQ n = k := (mem_filter.mp hn).2
        have hdvd_kn : k ∣ n := hrad_eq ▸ hradQ_dvd n
        have hpn : p ∣ n := dvd_trans hpm ⟨k, by rw [Nat.mul_comm]; exact (Nat.mul_div_cancel' hdvd_kn).symm⟩
        rw [Finset.mem_union]
        by_cases hpQ : p ∣ Q
        · exact Or.inr (Nat.mem_primeFactors.mpr ⟨hp, hpQ, hQ.ne'⟩)
        · left
          have hpk : p ∣ k := hrad_eq ▸ Finset.dvd_prod_of_mem _
            (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩, hpQ⟩)
          exact Nat.mem_primeFactors.mpr ⟨hp, hpk, hk_pos.ne'⟩
      have hinj_k : Set.InjOn (fun n => n / k) (((Icc 1 z).filter (fun n => radQ n = k)) : Set ℕ) := by
        intro n₁ hn₁ n₂ hn₂ hdiv
        dsimp only at hdiv
        have hd1 : k ∣ n₁ := (mem_filter.mp (mem_coe.mp hn₁)).2 ▸ hradQ_dvd n₁
        have hd2 : k ∣ n₂ := (mem_filter.mp (mem_coe.mp hn₂)).2 ▸ hradQ_dvd n₂
        calc
          n₁ = k * (n₁ / k) := (Nat.mul_div_cancel' hd1).symm
          _ = k * (n₂ / k) := by rw [hdiv]
          _ = n₂ := Nat.mul_div_cancel' hd2
      have hfac_k : ∑ n ∈ (Icc 1 z).filter (fun n => radQ n = k), (n : ℝ)⁻¹ =
          (k : ℝ)⁻¹ * ∑ m ∈ Ak, (m : ℝ)⁻¹ := by
        rw [Finset.sum_image hinj_k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hdvd_kn : k ∣ n := (mem_filter.mp hn).2 ▸ hradQ_dvd n
        have hmul : (n : ℝ) = (k : ℝ) * ((n / k : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hdvd_kn).symm
        rw [hmul, mul_inv]
      rw [hfac_k]
      have hsm := smooth_recip_sum_le (k.primeFactors ∪ Q.primeFactors)
        (fun p hp => by
          rcases mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h)
        z Ak hAk_sub hAk_smooth
      rw [Finset.prod_union hdisj_pf] at hsm
      calc (k : ℝ)⁻¹ * ∑ m ∈ Ak, (m : ℝ)⁻¹
          ≤ (k : ℝ)⁻¹ * ((∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) *
              (∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹)) :=
            mul_le_mul_of_nonneg_left hsm (by positivity)
        _ = ((k : ℝ)⁻¹ * ∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) *
              (∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) := by ring
        _ = (Nat.totient k : ℝ)⁻¹ * ((Q : ℝ) / (Q.totient : ℝ)) := by
            rw [(hsqf k hkQz).2.2, prod_inv_one_sub_primeFactors Q hQ]
    calc
      Real.log (z : ℝ) ≤ ∑ n ∈ Icc 1 z, (n : ℝ)⁻¹ :=
        log_le_harmonic (by omega)
      _ = ∑ k ∈ Tz, ∑ n ∈ (Icc 1 z).filter (fun n => radQ n = k), (n : ℝ)⁻¹ := by
        conv_lhs => rw [hpart_z]; exact Finset.sum_biUnion hpw_z
      _ ≤ ∑ k ∈ Tz, (Nat.totient k : ℝ)⁻¹ * ((Q : ℝ) / (Q.totient : ℝ)) := Finset.sum_le_sum hfiber
      _ = J * ((Q : ℝ) / (Q.totient : ℝ)) := (Finset.sum_mul _ _ _).symm
  -- Step 2: Define Selberg weights `lam d` on `Tz` and verify `lam 1 = 1` and Möbius inversion.
  let lam : ℕ → ℝ := fun d =>
    ((d : ℝ) / J) * ∑ k ∈ Tz.filter (fun k => d ∣ k),
      ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
        (Nat.totient k : ℝ)
  have hlam1 : lam 1 = 1 := by
    dsimp [lam]
    have hf1 : Tz.filter (fun k => 1 ∣ k) = Tz := by ext k; simp
    rw [hf1]
    have hsq1 : ∀ k ∈ Tz,
        ((ArithmeticFunction.moebius (k / 1) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
          (Nat.totient k : ℝ) = (Nat.totient k : ℝ)⁻¹ := by
      intro k hk
      rw [Nat.div_one, ← sq, (hsqf k (mem_filter.mp hk).1).1, one_div]
    rw [Finset.sum_congr rfl hsq1, Nat.cast_one, one_div, inv_mul_cancel₀ hJ_pos.ne']
  have hmob_inv : ∀ k₀ ∈ Tz,
      ∑ d ∈ Tz.filter (fun d => k₀ ∣ d), lam d / (d : ℝ) =
        (ArithmeticFunction.moebius k₀ : ℝ) / (J * (Nat.totient k₀ : ℝ)) := by
    intro k₀ hk₀
    have hexp_d : ∀ d ∈ Tz.filter (fun d => k₀ ∣ d),
        lam d / (d : ℝ) = J⁻¹ * ∑ k ∈ Tz.filter (fun k => d ∣ k),
          ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
            (Nat.totient k : ℝ) := by
      intro d hd
      have hd_pos : 0 < d :=
        Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp hd).1).1).1 hQz_pos
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      dsimp [lam]
      field_simp
    rw [Finset.sum_congr rfl hexp_d, ← Finset.mul_sum]
    have hswap :
        (∑ d ∈ Tz.filter (fun d => k₀ ∣ d),
          ∑ k ∈ Tz.filter (fun k => d ∣ k),
            ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
              (Nat.totient k : ℝ)) =
        ∑ k ∈ Tz.filter (fun k => k₀ ∣ k),
          ((ArithmeticFunction.moebius k : ℝ) / (Nat.totient k : ℝ)) *
            ∑ d ∈ Tz.filter (fun d => k₀ ∣ d ∧ d ∣ k),
              (ArithmeticFunction.moebius (k / d) : ℝ) := by
      trans (∑ d ∈ Tz.filter (fun d => k₀ ∣ d),
        ∑ k ∈ Tz.filter (fun k => k₀ ∣ k),
          if d ∣ k then
            ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
              (Nat.totient k : ℝ)
          else 0)
      · refine Finset.sum_congr rfl fun d hd => ?_
        rw [← Finset.sum_filter]
        congr 1; ext k; simp only [mem_filter]
        have hk₀d := (mem_filter.mp hd).2
        exact ⟨fun ⟨hkT, hdk⟩ => ⟨⟨hkT, dvd_trans hk₀d hdk⟩, hdk⟩,
          fun ⟨⟨hkT, _⟩, hdk⟩ => ⟨hkT, hdk⟩⟩
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
        have hf_eq : (Tz.filter (fun d => k₀ ∣ d)).filter (fun d => d ∣ k) =
            Tz.filter (fun d => k₀ ∣ d ∧ d ∣ k) := by ext d; simp only [mem_filter]; tauto
        rw [hf_eq]
        refine Finset.sum_congr rfl fun d _ => by ring
    rw [hswap]
    have hinner_k : ∀ k ∈ Tz.filter (fun k => k₀ ∣ k),
        ((ArithmeticFunction.moebius k : ℝ) / (Nat.totient k : ℝ)) *
          (∑ d ∈ Tz.filter (fun d => k₀ ∣ d ∧ d ∣ k),
            (ArithmeticFunction.moebius (k / d) : ℝ)) =
        if k = k₀ then (ArithmeticFunction.moebius k₀ : ℝ) / (Nat.totient k₀ : ℝ) else 0 := by
      intro k hk
      have hkTz : k ∈ Tz := (mem_filter.mp hk).1
      have hkQz : k ∈ Qz.divisors := (mem_filter.mp hkTz).1
      have hk_le_z : k ≤ z := (mem_filter.mp hkTz).2
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hkQz).1 hQz_pos
      have hk₀k : k₀ ∣ k := (mem_filter.mp hk).2
      have hk₀_pos : 0 < k₀ := Nat.pos_of_dvd_of_pos hk₀k hk_pos
      let m := k / k₀
      have hkm : k₀ * m = k := Nat.mul_div_cancel' hk₀k
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hkm; omega
      have hm_mem_Qz : m ∈ Qz.divisors :=
        Nat.mem_divisors.mpr ⟨dvd_trans ⟨k₀, by rw [Nat.mul_comm]; exact hkm.symm⟩ (Nat.mem_divisors.mp hkQz).1,
          hQz_pos.ne'⟩
      have hbij_j :
          (∑ d ∈ Tz.filter (fun d => k₀ ∣ d ∧ d ∣ k), (ArithmeticFunction.moebius (k / d) : ℝ)) =
          ∑ j ∈ m.divisors, (ArithmeticFunction.moebius j : ℝ) := by
        refine Finset.sum_nbij (fun d => k / d) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro d hd
          obtain ⟨_, hk₀d, hdk⟩ := mem_filter.mp hd
          obtain ⟨a, rfl⟩ := hk₀d
          have hak : k₀ * a ∣ k₀ * m := hkm ▸ hdk
          have ham : a ∣ m := (Nat.mul_dvd_mul_iff_left hk₀_pos).mp hak
          have hdiv_eq : k / (k₀ * a) = m / a := by
            rw [← hkm, Nat.mul_div_mul_left _ _ hk₀_pos]
          rw [hdiv_eq]
          exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd ham, hm_pos.ne'⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          dsimp only at heq
          have h1 : d₁ ∣ k := (mem_filter.mp hd₁).2.2
          have h2 : d₂ ∣ k := (mem_filter.mp hd₂).2.2
          have hm1 : d₁ * (k / d₁) = k := Nat.mul_div_cancel' h1
          have hm2 : d₂ * (k / d₂) = k := Nat.mul_div_cancel' h2
          have hqd_pos : 0 < k / d₂ :=
            Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm2; omega
          rw [heq] at hm1
          exact Nat.eq_of_mul_eq_mul_right hqd_pos (hm1.trans hm2.symm)
        · intro j hj
          have hjm : j ∣ m := (Nat.mem_divisors.mp hj).1
          have hj_pos : 0 < j := Nat.pos_of_dvd_of_pos hjm hm_pos
          let d := k₀ * (m / j)
          have hmj : j * (m / j) = m := Nat.mul_div_cancel' hjm
          have hdj : d * j = k := by
            dsimp [d]
            calc k₀ * (m / j) * j = k₀ * (j * (m / j)) := by ring
              _ = k₀ * m := by rw [hmj]
              _ = k := hkm
          have hdk : d ∣ k := ⟨j, hdj.symm⟩
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdk hk_pos
          have hdTz : d ∈ Tz := mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨dvd_trans hdk (Nat.mem_divisors.mp hkQz).1, hQz_pos.ne'⟩,
              (Nat.le_of_dvd hk_pos hdk).trans hk_le_z⟩
          refine ⟨d, mem_coe.mpr (mem_filter.mpr ⟨hdTz, ⟨m / j, rfl⟩, hdk⟩), ?_⟩
          dsimp only
          rw [← hdj, Nat.mul_div_cancel_left j hd_pos]
      rw [hbij_j, (hsqf m hm_mem_Qz).2.1]
      by_cases hkeq : k = k₀
      · subst hkeq
        have hm1 : m = 1 := Nat.div_self hk₀_pos
        rw [if_pos hm1, if_pos rfl, mul_one]
      · have hm_ne1 : m ≠ 1 := fun hm1 => by
          rw [hm1, mul_one] at hkm
          exact hkeq hkm.symm
        rw [if_neg hm_ne1, if_neg hkeq, mul_zero]
    rw [Finset.sum_congr rfl hinner_k, Finset.sum_ite_eq' (Tz.filter (fun k => k₀ ∣ k)) k₀,
      if_pos (mem_filter.mpr ⟨hk₀, dvd_rfl⟩)]
    ring
  -- Step 3: Upper-bound the shifted rough count by the Selberg quadratic sum.
  let hits : ℕ → ℕ → Prop := fun d n => ∀ p ∈ d.primeFactors, n ≡ c p [MOD p]
  have hpointwise : ∀ n ∈ Icc (M + 1) (M + Y),
      (if ∀ p ≤ z, p.Prime → ¬ p ∣ Q → ¬ (n ≡ c p [MOD p]) then (1 : ℝ) else 0) ≤
        (∑ d ∈ Tz.filter (fun d => hits d n), lam d) ^ 2 := by
    intro n _
    by_cases hrough : ∀ p ≤ z, p.Prime → ¬ p ∣ Q → ¬ (n ≡ c p [MOD p])
    · rw [if_pos hrough]
      have hf_eq1 : Tz.filter (fun d => hits d n) = {1} := by
        ext d
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hdTz, hdn⟩
          by_contra hd_ne1
          have hmp : d.minFac.Prime := Nat.minFac_prime hd_ne1
          have hmd : d.minFac ∣ d := Nat.minFac_dvd d
          have hd_dvd_Qz : d ∣ Qz := (Nat.mem_divisors.mp (mem_filter.mp hdTz).1).1
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_Qz hQz_pos
          have hm_le_z : d.minFac ≤ z := (Nat.le_of_dvd hd_pos hmd).trans (mem_filter.mp hdTz).2
          have hmem_pf : d.minFac ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hmp, hmd, hd_pos.ne'⟩
          have hndvd : ¬ d.minFac ∣ Q := by
            obtain ⟨q, hqPz, hmq⟩ := (hmp.prime.dvd_finsetProd_iff _).mp (dvd_trans hmd hd_dvd_Qz)
            have hmeq : d.minFac = q := (Nat.prime_dvd_prime_iff_eq hmp (hPz q hqPz)).mp hmq
            rw [hmeq]; exact hPz_ndvd q hqPz
          exact hrough d.minFac hm_le_z hmp hndvd (hdn d.minFac hmem_pf)
        · rintro rfl
          exact ⟨h1_Tz, fun p hp => by simp at hp⟩
      rw [hf_eq1, Finset.sum_singleton, hlam1]
      norm_num
    · rw [if_neg hrough]
      exact sq_nonneg _
  have hsum_ind :
      (((Icc (M + 1) (M + Y)).filter fun n =>
          ∀ p ≤ z, p.Prime → ¬ p ∣ Q → ¬ (n ≡ c p [MOD p])).card : ℝ) ≤
        ∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz,
          lam d₁ * lam d₂ * (((Icc (M + 1) (M + Y)).filter fun n => hits (Nat.lcm d₁ d₂) n).card : ℝ) := by
    have hcard_eq :
        (((Icc (M + 1) (M + Y)).filter fun n =>
            ∀ p ≤ z, p.Prime → ¬ p ∣ Q → ¬ (n ≡ c p [MOD p])).card : ℝ) =
        ∑ n ∈ Icc (M + 1) (M + Y),
          if ∀ p ≤ z, p.Prime → ¬ p ∣ Q → ¬ (n ≡ c p [MOD p]) then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole]
    rw [hcard_eq]
    refine (Finset.sum_le_sum hpointwise).trans_eq ?_
    have hsum_flt : ∀ (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℝ),
        ∑ x ∈ s.filter p, f x = ∑ x ∈ s, if p x then f x else 0 := by
      intro s p _ f; rw [Finset.sum_filter]
    have hexp_sq : ∀ n ∈ Icc (M + 1) (M + Y),
        (∑ d ∈ Tz.filter (fun d => hits d n), lam d) ^ 2 =
        ∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz,
          if hits (Nat.lcm d₁ d₂) n then lam d₁ * lam d₂ else 0 := by
      intro n _
      rw [sq, hsum_flt Tz (fun d => hits d n), Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
      have hd1_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd₁).1).1 hQz_pos
      have hd2_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd₂).1).1 hQz_pos
      have hiff : hits (Nat.lcm d₁ d₂) n ↔ hits d₁ n ∧ hits d₂ n := by
        constructor
        · intro h
          refine ⟨fun p hp => h p ?_, fun p hp => h p ?_⟩
          · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
              dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_lcm_left d₁ d₂),
              Nat.lcm_ne_zero hd1_pos.ne' hd2_pos.ne'⟩
          · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
              dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.dvd_lcm_right d₁ d₂),
              Nat.lcm_ne_zero hd1_pos.ne' hd2_pos.ne'⟩
        · rintro ⟨h1, h2⟩ p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have hpd := Nat.dvd_of_mem_primeFactors hp
          have hpmul : p ∣ d₁ * d₂ := dvd_trans hpd (Nat.lcm_dvd_mul d₁ d₂)
          rcases hpp.dvd_mul.mp hpmul with hp1 | hp2
          · exact h1 p (Nat.mem_primeFactors.mpr ⟨hpp, hp1, hd1_pos.ne'⟩)
          · exact h2 p (Nat.mem_primeFactors.mpr ⟨hpp, hp2, hd2_pos.ne'⟩)
      by_cases h1 : hits d₁ n <;> by_cases h2 : hits d₂ n
      · rw [if_pos h1, if_pos h2, if_pos (hiff.mpr ⟨h1, h2⟩)]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hiff.mp h).2), mul_zero]
      · rw [if_neg h1, if_neg (fun h => h1 (hiff.mp h).1), zero_mul]
      · rw [if_neg h1, if_neg (fun h => h1 (hiff.mp h).1), zero_mul]
    rw [Finset.sum_congr rfl hexp_sq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← hsum_flt (Icc (M + 1) (M + Y)) (fun n => hits (Nat.lcm d₁ d₂) n) (fun _ => lam d₁ * lam d₂),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Step 4: Approximate `card {n ∈ Icc (M+1) (M+Y) | hits m n}` by `Y / m` with error `≤ 1`.
  have hmult_approx : ∀ m : ℕ, m ∣ Qz →
      |(((Icc (M + 1) (M + Y)).filter fun n => hits m n).card : ℝ) - (Y : ℝ) / (m : ℝ)| ≤ 1 := by
    intro m hmQz
    have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hmQz hQz_pos
    have hsqf_m : Squarefree m := by
      have hsqf_Qz : Squarefree Qz := by
        rw [Nat.squarefree_iff_prime_squarefree]
        intro p hp hp2
        have h1 : ∀ S : Finset ℕ, (∀ q ∈ S, q.Prime) → ¬ (p * p ∣ ∏ q ∈ S, q) := by
          intro S hS
          induction S using Finset.cons_induction with
          | empty =>
            rw [Finset.prod_empty]
            intro hd
            have := Nat.le_of_dvd (by omega) hd
            have := hp.two_le
            nlinarith
          | cons q T hqT ih =>
            rw [Finset.prod_cons]
            have hq : q.Prime := hS q (mem_cons_self q T)
            have hT : ∀ r ∈ T, r.Prime := fun r hr => hS r (mem_cons_of_mem hr)
            intro hd
            by_cases hpq : p = q
            · subst hpq
              have hpd : p ∣ ∏ r ∈ T, r := (Nat.mul_dvd_mul_iff_left hp.pos).mp hd
              obtain ⟨r, hrT, hpr⟩ := (hp.prime.dvd_finsetProd_iff _).mp hpd
              have : p = r := (Nat.prime_dvd_prime_iff_eq hp (hT r hrT)).mp hpr
              exact hqT (this ▸ hrT)
            · have hcop : Nat.Coprime (p * p) q :=
                ((Nat.coprime_primes hp hq).2 hpq).mul_left ((Nat.coprime_primes hp hq).2 hpq)
              exact ih hT (hcop.dvd_of_dvd_mul_left hd)
        exact h1 Pz hPz hp2
      exact hsqf_Qz.squarefree_of_dvd hmQz
    obtain ⟨r, hr⟩ := crt_squarefree_exists hsqf_m c
    have hfilt_eq : (Icc (M + 1) (M + Y)).filter (fun n => hits m n) =
        (Icc (M + 1) (M + Y)).filter (fun n => n ≡ r [MOD m]) := by
      ext n; simp only [mem_filter]
      exact ⟨fun ⟨hn, hh⟩ => ⟨hn, (hr n).mp hh⟩, fun ⟨hn, hmod⟩ => ⟨hn, (hr n).mpr hmod⟩⟩
    rw [hfilt_eq]
    exact card_Icc_modEq_approx M Y hm_pos r
  -- Step 5: Diagonalize the main quadratic form.
  have hquad_eq :
      (∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz, lam d₁ * lam d₂ * ((Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) =
      (Y : ℝ) / J := by
    have hlcm_gcd : ∀ d₁ ∈ Tz, ∀ d₂ ∈ Tz,
        lam d₁ * lam d₂ * ((Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) =
        (Y : ℝ) * ∑ k ∈ Tz,
          if k ∣ d₁ ∧ k ∣ d₂ then (Nat.totient k : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ))
          else 0 := by
      intro d₁ hd₁ d₂ hd₂
      have hd₁_pos : 0 < d₁ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd₁).1).1 hQz_pos
      have hd₂_pos : 0 < d₂ := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd₂).1).1 hQz_pos
      have hg_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd₁_pos
      have hl_pos : 0 < Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₁_pos.ne' hd₂_pos.ne')
      have hmul_gl : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
      have htot_sum : (Nat.gcd d₁ d₂ : ℝ) =
          ∑ k ∈ Tz, if k ∣ d₁ ∧ k ∣ d₂ then (Nat.totient k : ℝ) else 0 := by
        have h1 : (Nat.gcd d₁ d₂ : ℝ) = ∑ k ∈ (Nat.gcd d₁ d₂).divisors, (Nat.totient k : ℝ) := by
          exact_mod_cast (Nat.sum_totient (Nat.gcd d₁ d₂)).symm
        rw [h1, ← Finset.sum_filter]
        congr 1; ext k; simp only [Tz, mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨hkg, _⟩
          have hkd₁ : k ∣ d₁ := dvd_trans hkg (Nat.gcd_dvd_left d₁ d₂)
          have hkd₂ : k ∣ d₂ := dvd_trans hkg (Nat.gcd_dvd_right d₁ d₂)
          exact ⟨⟨⟨dvd_trans hkd₁ (Nat.mem_divisors.mp (mem_filter.mp hd₁).1).1, hQz_pos.ne'⟩,
            (Nat.le_of_dvd hd₁_pos hkd₁).trans (mem_filter.mp hd₁).2⟩, hkd₁, hkd₂⟩
        · rintro ⟨_, hkd₁, hkd₂⟩
          exact ⟨Nat.dvd_gcd hkd₁ hkd₂, hg_pos.ne'⟩
      have hdiv_lcm : (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) =
          (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) := by
        have hd1_ne : (d₁ : ℝ) ≠ 0 := by exact_mod_cast hd₁_pos.ne'
        have hd2_ne : (d₂ : ℝ) ≠ 0 := by exact_mod_cast hd₂_pos.ne'
        have hl_ne : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := by exact_mod_cast hl_pos.ne'
        field_simp; linarith [hmul_gl]
      calc
        lam d₁ * lam d₂ * ((Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ))
            = (Y : ℝ) * (lam d₁ * lam d₂ * ((1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) := by ring
        _ = (Y : ℝ) * (lam d₁ * lam d₂ * ((Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)))) := by rw [hdiv_lcm]
        _ = (Y : ℝ) * ((Nat.gcd d₁ d₂ : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ))) := by ring
        _ = (Y : ℝ) * ∑ k ∈ Tz,
              if k ∣ d₁ ∧ k ∣ d₂ then (Nat.totient k : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ))
              else 0 := by
            congr 1; rw [htot_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_; split_ifs <;> ring
    have h1 :
        (∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz, lam d₁ * lam d₂ * ((Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) =
        (Y : ℝ) * ∑ k ∈ Tz, (Nat.totient k : ℝ) *
          (∑ d ∈ Tz.filter (fun d => k ∣ d), lam d / (d : ℝ)) ^ 2 := by
      rw [Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl (hlcm_gcd d₁ hd₁)]
      simp_rw [← Finset.mul_sum]; congr 1
      trans (∑ d₁ ∈ Tz, ∑ k ∈ Tz, ∑ d₂ ∈ Tz,
        if k ∣ d₁ ∧ k ∣ d₂ then (Nat.totient k : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0)
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsum_flt_k : (∑ d ∈ Tz.filter (fun d => k ∣ d), lam d / (d : ℝ)) =
            ∑ d ∈ Tz, if k ∣ d then lam d / (d : ℝ) else 0 := by
          have hgen : ∀ (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℝ),
              ∑ x ∈ s.filter p, f x = ∑ x ∈ s, if p x then f x else 0 := by
            intro s p _ f; rw [Finset.sum_filter]
          exact hgen Tz (fun d => k ∣ d) (fun d => lam d / (d : ℝ))
        rw [sq, hsum_flt_k, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h1' : k ∣ d₁ <;> by_cases h2' : k ∣ d₂
        · rw [if_pos ⟨h1', h2'⟩, if_pos h1', if_pos h2']; ring
        · rw [if_neg (fun h => h2' h.2), if_pos h1', if_neg h2']; ring
        · rw [if_neg (fun h => h1' h.1), if_neg h1']; ring
        · rw [if_neg (fun h => h1' h.1), if_neg h1']; ring
    rw [h1]
    have hdiag_k' : ∀ k ∈ Tz,
        (Nat.totient k : ℝ) * (∑ d ∈ Tz.filter (fun d => k ∣ d), lam d / (d : ℝ)) ^ 2 =
          (J ^ 2)⁻¹ * (Nat.totient k : ℝ)⁻¹ := by
      intro k hk
      rw [hmob_inv k hk]
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hk).1).1 hQz_pos
      have hphi_ne : (Nat.totient k : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hk_pos).ne'
      have hmsq : (ArithmeticFunction.moebius k : ℝ) ^ 2 = 1 := (hsqf k (mem_filter.mp hk).1).1
      rw [div_pow, hmsq]; field_simp
    rw [Finset.sum_congr rfl hdiag_k', ← Finset.mul_sum]
    change (Y : ℝ) * ((J ^ 2)⁻¹ * J) = (Y : ℝ) / J
    field_simp
  -- Step 6: Bound the error term `(∑_{d ∈ Tz} |lam d|) ^ 2 ≤ z ^ 6` using `1 ≤ J`.
  have hTz_sub : Tz ⊆ Icc 1 z := fun d hd =>
    mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hQz_pos,
      (mem_filter.mp hd).2⟩
  have hlam_abs : ∀ d ∈ Tz, |lam d| ≤ (z : ℝ) ^ 2 := by
    intro d hd
    have hd_le : (d : ℝ) ≤ (z : ℝ) := by exact_mod_cast (mem_filter.mp hd).2
    dsimp [lam]
    rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg d), abs_of_pos hJ_pos]
    have hdJ_le : (d : ℝ) / J ≤ (z : ℝ) := (div_le_iff₀ hJ_pos).mpr (by nlinarith)
    have hsum_abs :
        |∑ k ∈ Tz.filter (fun k => d ∣ k),
          ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
            (Nat.totient k : ℝ)| ≤ (z : ℝ) := by
      calc
        |∑ k ∈ Tz.filter (fun k => d ∣ k),
            ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
              (Nat.totient k : ℝ)|
            ≤ ∑ k ∈ Tz.filter (fun k => d ∣ k),
                |((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
                  (Nat.totient k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Tz.filter (fun k => d ∣ k), (1 : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkTz := (mem_filter.mp hk).1
            have hkQz := (mem_filter.mp hkTz).1
            have hdk := (mem_filter.mp hk).2
            have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hkQz).1 hQz_pos
            have hphi_ge1 : (1 : ℝ) ≤ (Nat.totient k : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk_pos
            have hkd_Qz : k / d ∈ Qz.divisors :=
              Nat.mem_divisors.mpr ⟨dvd_trans (Nat.div_dvd_of_dvd hdk) (Nat.mem_divisors.mp hkQz).1, hQz_pos.ne'⟩
            have hm1 : |(ArithmeticFunction.moebius (k / d) : ℝ)| = 1 :=
              sq_eq_one_iff.mp (hsqf (k / d) hkd_Qz).1 |>.elim (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
            have hm2 : |(ArithmeticFunction.moebius k : ℝ)| = 1 :=
              sq_eq_one_iff.mp (hsqf k hkQz).1 |>.elim (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
            rw [abs_div, abs_mul, hm1, hm2, mul_one, abs_of_pos (by linarith)]
            exact div_le_one_of_le₀ hphi_ge1 (by positivity)
        _ = ((Tz.filter (fun k => d ∣ k)).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (z : ℝ) := by
            have hcard : (Tz.filter (fun k => d ∣ k)).card ≤ z :=
              ((Finset.card_le_card (Finset.filter_subset _ Tz)).trans (Finset.card_le_card hTz_sub)).trans (by simp)
            exact_mod_cast hcard
    calc ((d : ℝ) / J) * |∑ k ∈ Tz.filter (fun k => d ∣ k),
            ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
              (Nat.totient k : ℝ)|
        ≤ (z : ℝ) * (z : ℝ) := mul_le_mul hdJ_le hsum_abs (abs_nonneg _) (by positivity)
      _ = (z : ℝ) ^ 2 := by ring
  have hsum_lam_abs : ∑ d ∈ Tz, |lam d| ≤ (z : ℝ) ^ 3 := by
    calc ∑ d ∈ Tz, |lam d| ≤ ∑ _d ∈ Tz, (z : ℝ) ^ 2 := Finset.sum_le_sum hlam_abs
      _ = (Tz.card : ℝ) * (z : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (z : ℝ) * (z : ℝ) ^ 2 := by
          have hc : Tz.card ≤ z := (Finset.card_le_card hTz_sub).trans (by simp)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = (z : ℝ) ^ 3 := by ring
  have hrem_bound :
      (∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz,
        lam d₁ * lam d₂ * (((Icc (M + 1) (M + Y)).filter fun n => hits (Nat.lcm d₁ d₂) n).card : ℝ)) -
      (∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz, lam d₁ * lam d₂ * ((Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) ≤
      (z : ℝ) ^ 6 := by
    have hdiff_eq :
        (∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz,
          lam d₁ * lam d₂ * (((Icc (M + 1) (M + Y)).filter fun n => hits (Nat.lcm d₁ d₂) n).card : ℝ)) -
        (∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz, lam d₁ * lam d₂ * ((Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) =
        ∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz,
          lam d₁ * lam d₂ *
            ((((Icc (M + 1) (M + Y)).filter fun n => hits (Nat.lcm d₁ d₂) n).card : ℝ) -
              (Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d₂ _ => by ring
    rw [hdiff_eq]
    calc ∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz,
            lam d₁ * lam d₂ *
              ((((Icc (M + 1) (M + Y)).filter fun n => hits (Nat.lcm d₁ d₂) n).card : ℝ) -
                (Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ))
        ≤ ∑ d₁ ∈ Tz, ∑ d₂ ∈ Tz, |lam d₁| * |lam d₂| := by
          refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
          have hl_dvd_Qz : Nat.lcm d₁ d₂ ∣ Qz :=
            Nat.lcm_dvd (Nat.mem_divisors.mp (mem_filter.mp hd₁).1).1 (Nat.mem_divisors.mp (mem_filter.mp hd₂).1).1
          have herr := hmult_approx (Nat.lcm d₁ d₂) hl_dvd_Qz
          have h1 := le_abs_self (lam d₁ * lam d₂ *
            ((((Icc (M + 1) (M + Y)).filter fun n => hits (Nat.lcm d₁ d₂) n).card : ℝ) -
              (Y : ℝ) / (Nat.lcm d₁ d₂ : ℝ)))
          rw [abs_mul, abs_mul] at h1
          exact h1.trans (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) herr)
      _ = (∑ d ∈ Tz, |lam d|) ^ 2 := by rw [sq, Finset.sum_mul_sum]
      _ ≤ ((z : ℝ) ^ 3) ^ 2 := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hsum_lam_abs 2
      _ = (z : ℝ) ^ 6 := by ring
  have hmain_le : (Y : ℝ) / J ≤ (Y : ℝ) * (Q : ℝ) / ((Q.totient : ℝ) * Real.log (z : ℝ)) := by
    have hJ_lb : (Q.totient : ℝ) * Real.log (z : ℝ) / (Q : ℝ) ≤ J := by
      rw [div_le_iff₀ hQ_posR]
      have hJ_mul2 : Real.log (z : ℝ) ≤ (J * (Q : ℝ)) / (Q.totient : ℝ) := by
        rw [mul_div_assoc]; exact hJ_mul_ge
      have hmul := (le_div_iff₀ hQphi_posR).mp hJ_mul2
      linarith only [hmul]
    have h1 := div_le_div_of_nonneg_left (Nat.cast_nonneg Y) (by positivity) hJ_lb
    have h2 : (Y : ℝ) / ((Q.totient : ℝ) * Real.log (z : ℝ) / (Q : ℝ)) =
        (Y : ℝ) * (Q : ℝ) / ((Q.totient : ℝ) * Real.log (z : ℝ)) := by
      field_simp [hQ_posR.ne', hQphi_posR.ne', hlogz_pos.ne']
    linarith [h1, h2]
  linarith [hsum_ind, hquad_eq, hrem_bound, hmain_le]

end H4Selberg

end ShiftedSelberg

-- ============================================================================
-- Section 3: Part 2 of H1 — Progression Sieve-Tail Upper Bound
-- ============================================================================
section Part2SieveTail

open Finset Filter Real
open scoped Classical

namespace Erdos687H3H1

private lemma primesLE_eq_range_filter (n : ℕ) :
    Nat.primesLE n = (Finset.range (n + 1)).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_range]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

theorem part2_progression_sieve_tail :
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧ ∃ w0 : ℝ, 2 ≤ w0 ∧
      ∀ (J N : ℕ) (w M : ℝ) (b : ℤ) (step : ℕ) (a : ℕ → ℕ),
        w0 ≤ w → w ^ η ≤ M → ((N - J : ℕ) : ℝ) ≤ M →
        (∀ t : ℕ, t.Prime → (t : ℝ) ≤ w → step.Coprime t) →
        (((Ico J N).filter fun j : ℕ => ∀ t ∈ Nat.primesLE ⌊w⌋₊,
          ¬Int.ModEq (t : ℤ) (b + (step : ℤ) * (j : ℤ)) (a t : ℤ)).card : ℝ) ≤
        C * M * ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹) := by
  intro η hη
  obtain ⟨c0, hc0_pos, hmertens⟩ := H4Mertens.mertens_lower
  set δ : ℝ := min ((1 : ℝ) / 7) (η / 7)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have h7δ_le : 7 * δ ≤ η := by
    have := min_le_right ((1 : ℝ) / 7) (η / 7)
    linarith
  have hw_lim : Tendsto (fun w : ℝ => w ^ δ) atTop atTop := tendsto_rpow_atTop hδ_pos
  have hlog_o : Tendsto (fun w : ℝ => Real.log w / w ^ δ) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hδ_pos).tendsto_div_nhds_zero
  have hev : ∀ᶠ w : ℝ in atTop,
      4 ≤ w ∧ 4 ≤ w ^ δ ∧ Real.log w / w ^ δ ≤ 1 := by
    filter_upwards [eventually_ge_atTop (4 : ℝ), hw_lim.eventually_ge_atTop 4,
      (hlog_o.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))] with w h1 h2 h3
    exact ⟨h1, h2, h3.le⟩
  obtain ⟨w0, hw0⟩ := eventually_atTop.mp hev
  refine ⟨(2 / δ + 1) / c0, by positivity, max 4 w0, le_trans (by norm_num) (le_max_left 4 w0), ?_⟩
  intro J N w M b step a hw hM hlen hcop
  have hw_ge := hw0 w ((le_max_right 4 w0).trans hw)
  have hw4 : 4 ≤ w := hw_ge.1
  have hw_pos : 0 < w := by linarith only [hw4]
  have hM_pos : 0 < M := lt_of_lt_of_le (rpow_pos_of_pos hw_pos η) hM
  let z0 : ℕ := ⌊w ^ δ⌋₊
  have hz0_ge4 : 4 ≤ z0 := Nat.le_floor hw_ge.2.1
  have hz0_ge2 : 2 ≤ z0 := by omega
  have hz0_le_w : z0 ≤ ⌊w⌋₊ := by
    apply Nat.floor_mono
    have h1 : w ^ δ ≤ w ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith only [hw4]) hδ_le1
    simpa using h1
  let c : ℕ → ℕ := fun t =>
    if ht : t.Prime ∧ t ≤ ⌊w⌋₊ then
      letI : Fact t.Prime := ⟨ht.1⟩
      (((a t : ZMod t) - (b : ZMod t)) * (step : ZMod t)⁻¹).val
    else 0
  have hcong_iff : ∀ t ≤ z0, t.Prime → ∀ j : ℕ,
      Int.ModEq (t : ℤ) (b + (step : ℤ) * (j : ℤ)) (a t : ℤ) ↔ (j ≡ c t [MOD t]) := by
    intro t ht_le ht_p j
    have ht_w : (t : ℝ) ≤ w := (Nat.le_floor_iff hw_pos.le).mp (ht_le.trans hz0_le_w)
    have hst_cop : step.Coprime t := hcop t ht_p ht_w
    have : Fact t.Prime := ⟨ht_p⟩
    have hst_ne : (step : ZMod t) ≠ 0 := by
      intro h0
      have hd : t ∣ step := (ZMod.natCast_eq_zero_iff step t).mp h0
      exact ht_p.not_dvd_one (hst_cop.gcd_eq_one ▸ Nat.dvd_gcd hd dvd_rfl)
    have hct : (c t : ZMod t) = ((a t : ZMod t) - (b : ZMod t)) * (step : ZMod t)⁻¹ := by
      dsimp only [c]
      rw [dif_pos ⟨ht_p, ht_le.trans hz0_le_w⟩, ZMod.natCast_zmod_val]
    rw [← ZMod.intCast_eq_intCast_iff, ← ZMod.natCast_eq_natCast_iff, hct]
    push_cast
    constructor
    · intro h
      have h1 : (step : ZMod t) * (j : ZMod t) = (a t : ZMod t) - (b : ZMod t) :=
        eq_sub_of_add_eq' h
      calc (j : ZMod t) = (step : ZMod t) * (j : ZMod t) * (step : ZMod t)⁻¹ := by
            rw [mul_comm (step : ZMod t), mul_assoc, mul_inv_cancel₀ hst_ne, mul_one]
        _ = ((a t : ZMod t) - (b : ZMod t)) * (step : ZMod t)⁻¹ := by rw [h1]
    · intro h
      rw [h, mul_comm (step : ZMod t), mul_assoc, inv_mul_cancel₀ hst_ne, mul_one, add_sub_cancel]
  have hcard_le_shift :
      (((Ico J N).filter fun j : ℕ => ∀ t ∈ Nat.primesLE ⌊w⌋₊,
        ¬Int.ModEq (t : ℤ) (b + (step : ℤ) * (j : ℤ)) (a t : ℤ)).card : ℝ) ≤
      (((Icc (J + 1) (J + (N - J))).filter fun n =>
        ∀ p ≤ z0, p.Prime → ¬ p ∣ 1 → ¬ (n ≡ c p + 1 [MOD p])).card : ℝ) := by
    apply Nat.cast_le.mpr
    refine Finset.card_le_card_of_injOn (fun j => j + 1) ?_ (fun _ _ _ _ h => by dsimp only at h; omega)
    intro j hj
    obtain ⟨hjI, havoid⟩ := mem_filter.mp hj
    obtain ⟨hJ, hN⟩ := mem_Ico.mp hjI
    show j + 1 ∈ (Icc (J + 1) (J + (N - J))).filter _
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    intro p hp_le hp_p _ hmod
    have hmod' : j ≡ c p [MOD p] := Nat.ModEq.add_right_cancel' 1 hmod
    exact havoid p (Nat.mem_primesLE.mpr ⟨hp_le.trans hz0_le_w, hp_p⟩)
      ((hcong_iff p hp_le hp_p j).mpr hmod')
  have hsel := H4Selberg.selberg_coprime_Icc_upper hz0_ge2 1 one_pos J (N - J) (fun p => c p + 1)
  simp only [Nat.totient_one, Nat.cast_one, mul_one, one_mul] at hsel
  have hlogw_pos : 0 < Real.log w := Real.log_pos (by linarith only [hw4])
  have hz0_ge_half : w ^ δ / 2 ≤ (z0 : ℝ) := by
    have hlt := Nat.lt_floor_add_one (w ^ δ)
    linarith only [hlt, hw_ge.2.1]
  have hz0_ge_rpow : w ^ (δ / 2) ≤ (z0 : ℝ) := by
    have hsq : w ^ (δ / 2) * w ^ (δ / 2) = w ^ δ := by
      rw [← rpow_add hw_pos]; congr 1; ring
    have hge2 : 2 ≤ w ^ (δ / 2) := by
      have hpos : 0 ≤ w ^ (δ / 2) := by positivity
      nlinarith only [hw_ge.2.1, hsq, hpos]
    have : 2 * w ^ (δ / 2) ≤ w ^ δ := by nlinarith only [hsq, hge2]
    linarith only [this, hz0_ge_half]
  have hlogz0_ge : (δ / 2) * Real.log w ≤ Real.log (z0 : ℝ) := by
    have h1 := Real.log_le_log (rpow_pos_of_pos hw_pos _) hz0_ge_rpow
    rw [Real.log_rpow hw_pos] at h1
    linarith only [h1]
  have hlogz0_pos : 0 < Real.log (z0 : ℝ) := lt_of_lt_of_le (by positivity) hlogz0_ge
  have hmain_le : ((N - J : ℕ) : ℝ) / Real.log (z0 : ℝ) ≤ (2 / δ) * M / Real.log w := by
    calc ((N - J : ℕ) : ℝ) / Real.log (z0 : ℝ)
        ≤ M / Real.log (z0 : ℝ) := div_le_div_of_nonneg_right hlen hlogz0_pos.le
      _ ≤ M / ((δ / 2) * Real.log w) := div_le_div_of_nonneg_left hM_pos.le (by positivity) hlogz0_ge
      _ = (2 / δ) * M / Real.log w := by field_simp [hδ_pos.ne', hlogw_pos.ne']
  have hz0_le_rpow : (z0 : ℝ) ≤ w ^ δ := Nat.floor_le (by positivity)
  have herr_le : (z0 : ℝ) ^ 6 ≤ M / Real.log w := by
    have h6 : (z0 : ℝ) ^ 6 ≤ w ^ (6 * δ) := by
      calc (z0 : ℝ) ^ 6 ≤ (w ^ δ) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hz0_le_rpow 6
        _ = w ^ (δ * (6 : ℕ)) := (rpow_mul_natCast hw_pos.le δ 6).symm
        _ = w ^ (6 * δ) := by congr 1; push_cast; ring
    have hlog_le_wd : Real.log w ≤ w ^ δ := (div_le_one (rpow_pos_of_pos hw_pos δ)).mp hw_ge.2.2
    have h7_le : w ^ (7 * δ) ≤ w ^ η := rpow_le_rpow_of_exponent_le (by linarith only [hw4]) h7δ_le
    rw [le_div_iff₀ hlogw_pos]
    calc (z0 : ℝ) ^ 6 * Real.log w
        ≤ w ^ (6 * δ) * w ^ δ := mul_le_mul h6 hlog_le_wd hlogw_pos.le (by positivity)
      _ = w ^ (7 * δ) := by rw [← rpow_add hw_pos]; congr 1; ring
      _ ≤ w ^ η := h7_le
      _ ≤ M := hM
  have hfw2 : 2 ≤ ⌊w⌋₊ := Nat.le_floor (show ((2 : ℕ) : ℝ) ≤ w by push_cast; linarith only [hw4])
  have hmert := hmertens ⌊w⌋₊ hfw2
  rw [← primesLE_eq_range_filter] at hmert
  have hfw_pos : (0 : ℝ) < (⌊w⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊w⌋₊)
  have hlog_fw_le : Real.log (⌊w⌋₊ : ℝ) ≤ Real.log w :=
    Real.log_le_log hfw_pos (Nat.floor_le hw_pos.le)
  have hlog_fw_pos : 0 < Real.log (⌊w⌋₊ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < ⌊w⌋₊))
  have hprod_lb : c0 / Real.log w ≤ ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹) :=
    (div_le_div_of_nonneg_left hc0_pos.le hlog_fw_pos hlog_fw_le).trans hmert
  have hsum_le : ((N - J : ℕ) : ℝ) / Real.log (z0 : ℝ) + (z0 : ℝ) ^ 6 ≤
      (2 / δ + 1) * M / Real.log w := by
    have : (2 / δ) * M / Real.log w + M / Real.log w = (2 / δ + 1) * M / Real.log w := by ring
    linarith only [hmain_le, herr_le, this]
  have hfin : (2 / δ + 1) * M / Real.log w ≤
      ((2 / δ + 1) / c0) * M * ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹) := by
    calc (2 / δ + 1) * M / Real.log w
        = ((2 / δ + 1) / c0) * M * (c0 / Real.log w) := by field_simp [hc0_pos.ne']
      _ ≤ ((2 / δ + 1) / c0) * M * ∏ t ∈ Nat.primesLE ⌊w⌋₊, (1 - (t : ℝ)⁻¹) :=
          mul_le_mul_of_nonneg_left hprod_lb (by positivity)
  exact hcard_le_shift.trans (hsel.trans (hsum_le.trans hfin))

-- ============================================================================
-- Section 4: Part 1 of H1 — Small-H Prime-to-Model Domination
-- ============================================================================

private lemma totient_mul_of_primeFactors_subset {H d : ℕ} (hH : 0 < H) (hd : 0 < d)
    (hsub : d.primeFactors ⊆ H.primeFactors) :
    (H * d).totient = H.totient * d := by
  have hHd : 0 < H * d := Nat.mul_pos hH hd
  have hpf : (H * d).primeFactors = H.primeFactors := by
    rw [Nat.primeFactors_mul hH.ne' hd.ne']
    exact Finset.union_eq_left.mpr hsub
  have h1 := H4Selberg.totient_cast_eq_mul_prod (H * d) hHd
  have h2 := H4Selberg.totient_cast_eq_mul_prod H hH
  rw [hpf] at h1
  have h3 : ((H * d).totient : ℝ) = ((H.totient * d : ℕ) : ℝ) := by
    rw [h1, Nat.cast_mul, Nat.cast_mul, h2]
    ring
  exact_mod_cast h3

private lemma prod_primesLE_le_exp (n : ℕ) :
    ((∏ p ∈ Nat.primesLE n, p : ℕ) : ℝ) ≤ Real.exp (Real.log 4 * (n : ℝ)) := by
  have hpos : (0 : ℝ) < ((∏ p ∈ Nat.primesLE n, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp => (Nat.mem_primesLE.mp hp).2.pos
  rw [← Real.log_le_iff_le_exp hpos, Nat.cast_prod, Real.log_prod]
  · rw [primesLE_eq_range_filter]
    exact H4Mertens.theta_le n
  · intro p hp
    exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero

private lemma km_props (H p : ℕ) (C0 : ℤ) (hp : 0 < p) (hHp : H.Coprime p) :
    let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
    let m := (C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ)
    k < p ∧ (p : ℤ) * m = C0 + (H : ℤ) * (k : ℤ) := by
  intro k m
  have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hmod_nn : 0 ≤ (-C0 * Nat.gcdA H p) % (p : ℤ) := Int.emod_nonneg _ hpZ.ne'
  have hmod_lt : (-C0 * Nat.gcdA H p) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hpZ
  have hk_cast : (k : ℤ) = (-C0 * Nat.gcdA H p) % (p : ℤ) := Int.toNat_of_nonneg hmod_nn
  have hk_lt : k < p := by
    have : (k : ℤ) < (p : ℤ) := hk_cast.symm ▸ hmod_lt
    exact_mod_cast this
  have hbez := Nat.gcd_eq_gcd_ab H p
  rw [hHp.gcd_eq_one] at hbez
  have hdvd : (p : ℤ) ∣ C0 + (H : ℤ) * (k : ℤ) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hH_inv : (H : ZMod p) * (Nat.gcdA H p : ZMod p) = 1 := by
      have hz := congrArg (fun x : ℤ => (x : ZMod p)) hbez
      simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
        ZMod.natCast_self, zero_mul, add_zero] at hz
      exact hz.symm
    have hkZ : (k : ZMod p) = -(C0 : ZMod p) * (Nat.gcdA H p : ZMod p) := by
      have h1 : (k : ℤ) ≡ -C0 * Nat.gcdA H p [ZMOD (p : ℤ)] := by
        rw [hk_cast]; exact Int.mod_modEq _ _
      have h2 := (ZMod.intCast_eq_intCast_iff _ _ _).mpr h1
      simpa only [Int.cast_natCast, Int.cast_mul, Int.cast_neg] using h2
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, hkZ]
    calc (C0 : ZMod p) + (H : ZMod p) * (-(C0 : ZMod p) * (Nat.gcdA H p : ZMod p))
        = (C0 : ZMod p) - (C0 : ZMod p) * ((H : ZMod p) * (Nat.gcdA H p : ZMod p)) := by ring
      _ = 0 := by rw [hH_inv]; ring
  refine ⟨hk_lt, ?_⟩
  dsimp only [m]; rw [mul_comm]; exact Int.ediv_mul_cancel hdvd

private lemma mem_primeBin_iff_h1 {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ) (p : ℕ) :
    p ∈ (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊) ↔
      p.Prime ∧ R < (p : ℝ) ∧ (p : ℝ) ≤ (1 + θ) * R := by
  rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE]
  have h1 : 0 ≤ (1 + θ) * R := by positivity
  constructor
  · rintro ⟨⟨hle, hp⟩, hnot⟩
    refine ⟨hp, ?_, (Nat.le_floor_iff h1).mp hle⟩
    by_contra hleR
    exact hnot ⟨(Nat.le_floor_iff hR).mpr (not_lt.mp hleR), hp⟩
  · rintro ⟨hp, hgt, hle⟩
    exact ⟨⟨(Nat.le_floor_iff h1).mpr hle, hp⟩, fun h => not_le.mpr hgt ((Nat.le_floor_iff hR).mp h.1)⟩

private lemma prod_primes_primeFactors {S : Finset ℕ} (hS : ∀ t ∈ S, t.Prime) :
    (∏ t ∈ S, t).primeFactors = S := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons q T hqT ih =>
    have hq : q.Prime := hS q (mem_cons_self q T)
    have hT : ∀ t ∈ T, t.Prime := fun t ht => hS t (mem_cons_of_mem ht)
    have hT_pos : 0 < ∏ t ∈ T, t := Finset.prod_pos fun t ht => (hT t ht).pos
    rw [Finset.prod_cons, Nat.primeFactors_mul hq.ne_zero hT_pos.ne', hq.primeFactors, ih hT]
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_cons]

/-- Helper: every coprime prime `p ∈ (R, (1 + θ) R]` maps under `φ` into the model space `U`. -/
private lemma phi_mem_U {R ξ θ w : ℝ} {H p : ℕ} {C0 : ℤ}
    (hR_pos : 0 < R) (hξ_pos : 0 < ξ) (_hθ_pos : 0 < θ) (hθ_le : θ ≤ ξ)
    (hw_nn : 0 ≤ w) (hw_lt_p : w < (p : ℝ))
    (hH_pos : 0 < H) (hgcd : Int.gcd C0 (H : ℤ) = 1)
    (hp_pr : p.Prime) (hp_gt : R < (p : ℝ)) (hp_le : (p : ℝ) ≤ (1 + θ) * R)
    (hHp : H.Coprime p) :
    let d0 := ∏ t ∈ (Nat.primesLE ⌊w⌋₊).filter (· ∣ H), t
    let d1 := ∏ t ∈ (Nat.primesLE ⌊w⌋₊).filter (fun t => ¬t ∣ H), t
    let ml := min ((C0 : ℝ) / R) ((C0 : ℝ) / ((1 + ξ) * R))
    let mlen := (H : ℝ) + ξ * (|(C0 : ℝ)| / R)
    let U := ((Ico ⌈ml⌉ ⌈ml + mlen⌉).filter (fun m => m.natAbs.Coprime H)) ×ˢ
      (((range d1).filter (fun u => u.Coprime d1)) ×ˢ range d0)
    let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
    ((C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ), p % d1, k % d0) ∈ U := by
  intro d0 d1 ml mlen U k
  let m : ℤ := (C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ)
  have hd0_pos : 0 < d0 := Finset.prod_pos fun t ht => (Nat.mem_primesLE.mp (mem_filter.mp ht).1).2.pos
  have hd1_pos : 0 < d1 := Finset.prod_pos fun t ht => (Nat.mem_primesLE.mp (mem_filter.mp ht).1).2.pos
  have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.pos
  have hp_le_xi : (p : ℝ) ≤ (1 + ξ) * R :=
    hp_le.trans (mul_le_mul_of_nonneg_right (by linarith only [hθ_le]) hR_pos.le)
  have h1x_pos : 0 < (1 + ξ) * R := by positivity
  obtain ⟨hk_lt, hpm_eq⟩ := km_props H p C0 hp_pr.pos hHp
  have hpmR : (p : ℝ) * (m : ℝ) = (C0 : ℝ) + (H : ℝ) * (k : ℝ) := by exact_mod_cast hpm_eq
  refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨?_, ?_⟩, ?_⟩,
    mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt p hd1_pos), ?_⟩,
      mem_range.mpr (Nat.mod_lt k hd0_pos)⟩⟩
  · -- `⌈ml⌉ ≤ m`
    apply Int.ceil_le.mpr
    have hm_ge : (C0 : ℝ) / (p : ℝ) ≤ (m : ℝ) := by
      rw [div_le_iff₀ hp_posR]
      have hhk : (0 : ℝ) ≤ (H : ℝ) * (k : ℝ) := by positivity
      linarith only [hpmR, hhk]
    have hml_le : ml ≤ (C0 : ℝ) / (p : ℝ) := by
      dsimp only [ml]
      by_cases hC0 : (0 : ℝ) ≤ (C0 : ℝ)
      · exact (min_le_right _ _).trans (div_le_div_of_nonneg_left hC0 hp_posR hp_le_xi)
      · push Not at hC0
        have h2 : -(C0 : ℝ) / (p : ℝ) ≤ -(C0 : ℝ) / R :=
          div_le_div_of_nonneg_left (by linarith only [hC0]) hR_pos hp_gt.le
        rw [neg_div, neg_div] at h2
        exact (min_le_left _ _).trans (by linarith only [h2])
    exact hml_le.trans hm_ge
  · -- `m < ⌈ml + mlen⌉`
    apply Int.lt_ceil.mpr
    have hm_lt : (m : ℝ) < (C0 : ℝ) / (p : ℝ) + (H : ℝ) := by
      have hkR : (k : ℝ) < (p : ℝ) := by exact_mod_cast hk_lt
      have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
      have h1 : (p : ℝ) * (m : ℝ) < (C0 : ℝ) + (H : ℝ) * (p : ℝ) := by nlinarith only [hpmR, hkR, hHR]
      have h2 : ((C0 : ℝ) + (H : ℝ) * (p : ℝ)) / (p : ℝ) = (C0 : ℝ) / (p : ℝ) + (H : ℝ) := by
        field_simp [hp_posR.ne']
      rw [← h2, lt_div_iff₀ hp_posR]; linarith only [h1]
    have hR_le_1xR : R ≤ (1 + ξ) * R := by nlinarith only [hR_pos, hξ_pos]
    have hdiff : (C0 : ℝ) / (p : ℝ) - ml ≤ ξ * (|(C0 : ℝ)| / R) := by
      dsimp only [ml]
      by_cases hC0 : (0 : ℝ) ≤ (C0 : ℝ)
      · have hmin : min ((C0 : ℝ) / R) ((C0 : ℝ) / ((1 + ξ) * R)) = (C0 : ℝ) / ((1 + ξ) * R) :=
          min_eq_right (div_le_div_of_nonneg_left hC0 hR_pos hR_le_1xR)
        rw [hmin, abs_of_nonneg hC0]
        have h1 : (C0 : ℝ) / (p : ℝ) ≤ (C0 : ℝ) / R := div_le_div_of_nonneg_left hC0 hR_pos hp_gt.le
        have h2 : (C0 : ℝ) / R - (C0 : ℝ) / ((1 + ξ) * R) = (C0 : ℝ) * ξ / ((1 + ξ) * R) := by
          field_simp [hR_pos.ne', h1x_pos.ne']; ring
        have h3 : (C0 : ℝ) * ξ / ((1 + ξ) * R) ≤ ξ * ((C0 : ℝ) / R) := by
          rw [show ξ * ((C0 : ℝ) / R) = (C0 : ℝ) * ξ / R by ring]
          exact div_le_div_of_nonneg_left (mul_nonneg hC0 hξ_pos.le) hR_pos hR_le_1xR
        linarith only [h1, h2, h3]
      · push Not at hC0
        have hneg : 0 ≤ -(C0 : ℝ) := by linarith only [hC0]
        have hmin : min ((C0 : ℝ) / R) ((C0 : ℝ) / ((1 + ξ) * R)) = (C0 : ℝ) / R := by
          apply min_eq_left
          have h2 : -(C0 : ℝ) / ((1 + ξ) * R) ≤ -(C0 : ℝ) / R :=
            div_le_div_of_nonneg_left hneg hR_pos hR_le_1xR
          rw [neg_div, neg_div] at h2
          linarith only [h2]
        rw [hmin, abs_of_neg hC0]
        have h1 : (C0 : ℝ) / (p : ℝ) ≤ (C0 : ℝ) / ((1 + ξ) * R) := by
          have h2 : -(C0 : ℝ) / ((1 + ξ) * R) ≤ -(C0 : ℝ) / (p : ℝ) :=
            div_le_div_of_nonneg_left hneg hp_posR hp_le_xi
          rw [neg_div, neg_div] at h2
          linarith only [h2]
        have h2 : (C0 : ℝ) / ((1 + ξ) * R) - (C0 : ℝ) / R = (-(C0 : ℝ)) * ξ / ((1 + ξ) * R) := by
          field_simp [hR_pos.ne', h1x_pos.ne']; ring
        have h3 : (-(C0 : ℝ)) * ξ / ((1 + ξ) * R) ≤ ξ * (-(C0 : ℝ) / R) := by
          rw [show ξ * (-(C0 : ℝ) / R) = (-(C0 : ℝ)) * ξ / R by ring]
          exact div_le_div_of_nonneg_left (mul_nonneg hneg hξ_pos.le) hR_pos hR_le_1xR
        linarith only [h1, h2, h3]
    dsimp only [mlen]; linarith only [hm_lt, hdiff]
  · -- `m.natAbs.Coprime H`
    apply Nat.coprime_of_dvd
    intro t ht htm htH
    have h1 : (t : ℤ) ∣ C0 := by
      have htmZ : (t : ℤ) ∣ m := Int.natCast_dvd.mpr htm
      have htHZ : (t : ℤ) ∣ (H : ℤ) := by exact_mod_cast htH
      have := dvd_sub (dvd_mul_of_dvd_right htmZ (p : ℤ)) (dvd_mul_of_dvd_left htHZ (k : ℤ))
      rwa [hpm_eq, add_sub_cancel_right] at this
    have h2 : t ∣ Nat.gcd C0.natAbs H := Nat.dvd_gcd (Int.natCast_dvd.mp h1) htH
    have hg : Nat.gcd C0.natAbs H = 1 := by simpa only [Int.gcd_def, Int.natAbs_natCast] using hgcd
    rw [hg] at h2; exact ht.not_dvd_one h2
  · -- `(p % d1).Coprime d1`
    have hp_cop_d1 : p.Coprime d1 := by
      refine Nat.Coprime.prod_right fun t ht => ?_
      have ht_mem := (mem_filter.mp ht).1
      have htp := (Nat.mem_primesLE.mp ht_mem).2
      have ht_le_w : (t : ℝ) ≤ w := (Nat.le_floor_iff hw_nn).mp (Nat.mem_primesLE.mp ht_mem).1
      exact (Nat.coprime_primes hp_pr htp).mpr (by intro heq; subst heq; linarith only [ht_le_w, hw_lt_p])
    show (p % d1).Coprime d1
    rw [Nat.Coprime, ← Nat.gcd_rec]
    exact hp_cop_d1.symm.gcd_eq_one

/-- Helper: two primes `p0 ≤ p` in `(R, (1 + θ) R]` sharing the same `m`-coordinate satisfy
`(p : ℝ) - (p0 : ℝ) ≤ 32 * θ * H * R / mlen`. -/
private lemma fiber_span_le {R ξ θ : ℝ} {H p0 p k0 k : ℕ} {C0 m : ℤ}
    (hR_pos : 0 < R) (hξ_pos : 0 < ξ) (hθ_lo : ξ / 4 ≤ θ) (hθ_le1 : θ ≤ 1)
    (hH_pos : 0 < H) (hp0_pos : 0 < p0) (hp_pos : 0 < p) (_hp0_le_p : p0 ≤ p)
    (hp0_gt : R < (p0 : ℝ)) (hp0_le : (p0 : ℝ) ≤ (1 + θ) * R)
    (_hp_gt : R < (p : ℝ)) (hp_le : (p : ℝ) ≤ (1 + θ) * R)
    (hk0_lt : k0 < p0) (hk_lt : k < p)
    (hp0m : (p0 : ℤ) * m = C0 + (H : ℤ) * (k0 : ℤ))
    (hpm : (p : ℤ) * m = C0 + (H : ℤ) * (k : ℤ)) :
    (p : ℝ) - (p0 : ℝ) ≤ 32 * θ * (H : ℝ) * R / ((H : ℝ) + ξ * (|(C0 : ℝ)| / R)) := by
  set mlen : ℝ := (H : ℝ) + ξ * (|(C0 : ℝ)| / R)
  have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by positivity) hθ_lo
  have hmlen_pos : 0 < mlen := by
    have : 0 ≤ ξ * (|(C0 : ℝ)| / R) := by positivity
    linarith only [hHR, this]
  have hspan1 : (p : ℝ) - (p0 : ℝ) ≤ θ * R := by linarith only [hp0_gt, hp_le]
  by_cases hcase : ξ * (|(C0 : ℝ)| / R) ≤ (H : ℝ)
  · have hmlen_le2H : mlen ≤ 2 * (H : ℝ) := by linarith only [hcase]
    have h1 : 16 * θ * R ≤ 32 * θ * (H : ℝ) * R / mlen := by
      rw [le_div_iff₀ hmlen_pos]
      have hθR : 0 ≤ θ * R := by positivity
      nlinarith only [hmlen_le2H, hθR]
    have hθR : 0 ≤ θ * R := by positivity
    linarith only [hspan1, h1, hθR]
  · push Not at hcase
    have hmlen_lt : mlen < 8 * θ * (|(C0 : ℝ)| / R) := by
      have h1 : 0 ≤ |(C0 : ℝ)| / R := by positivity
      nlinarith only [hθ_lo, hcase, h1]
    have hC0_pos : 0 < |(C0 : ℝ)| := by
      by_contra hle
      have h0 : |(C0 : ℝ)| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
      rw [h0, zero_div, mul_zero] at hcase
      linarith only [hHR, hcase]
    have hpmR : (p : ℝ) * (m : ℝ) = (C0 : ℝ) + (H : ℝ) * (k : ℝ) := by exact_mod_cast hpm
    have hp0mR : (p0 : ℝ) * (m : ℝ) = (C0 : ℝ) + (H : ℝ) * (k0 : ℝ) := by exact_mod_cast hp0m
    have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
    have hp0_posR : (0 : ℝ) < (p0 : ℝ) := by exact_mod_cast hp0_pos
    have hle1 : (C0 : ℝ) / (p : ℝ) ≤ (m : ℝ) := by
      rw [div_le_iff₀ hp_posR]
      have hhk : (0 : ℝ) ≤ (H : ℝ) * (k : ℝ) := by positivity
      linarith only [hpmR, hhk]
    have hle0 : (C0 : ℝ) / (p0 : ℝ) ≤ (m : ℝ) := by
      rw [div_le_iff₀ hp0_posR]
      have hhk0 : (0 : ℝ) ≤ (H : ℝ) * (k0 : ℝ) := by positivity
      linarith only [hp0mR, hhk0]
    have hlt1 : (m : ℝ) < (C0 : ℝ) / (p : ℝ) + (H : ℝ) := by
      have hkR : (k : ℝ) < (p : ℝ) := by exact_mod_cast hk_lt
      have h1 : (p : ℝ) * (m : ℝ) < (C0 : ℝ) + (H : ℝ) * (p : ℝ) := by nlinarith only [hpmR, hkR, hHR]
      have h2 : ((C0 : ℝ) + (H : ℝ) * (p : ℝ)) / (p : ℝ) = (C0 : ℝ) / (p : ℝ) + (H : ℝ) := by
        field_simp [hp_posR.ne']
      rw [← h2, lt_div_iff₀ hp_posR]; linarith only [h1]
    have hlt0 : (m : ℝ) < (C0 : ℝ) / (p0 : ℝ) + (H : ℝ) := by
      have hk0R : (k0 : ℝ) < (p0 : ℝ) := by exact_mod_cast hk0_lt
      have h1 : (p0 : ℝ) * (m : ℝ) < (C0 : ℝ) + (H : ℝ) * (p0 : ℝ) := by nlinarith only [hp0mR, hk0R, hHR]
      have h2 : ((C0 : ℝ) + (H : ℝ) * (p0 : ℝ)) / (p0 : ℝ) = (C0 : ℝ) / (p0 : ℝ) + (H : ℝ) := by
        field_simp [hp0_posR.ne']
      rw [← h2, lt_div_iff₀ hp0_posR]; linarith only [h1]
    have hdiff_inv : (1 : ℝ) / (p0 : ℝ) - (1 : ℝ) / (p : ℝ) =
        ((p : ℝ) - (p0 : ℝ)) / ((p0 : ℝ) * (p : ℝ)) := by
      field_simp [hp_posR.ne', hp0_posR.ne']
    have habs_lt : |(C0 : ℝ)| * (((p : ℝ) - (p0 : ℝ)) / ((p0 : ℝ) * (p : ℝ))) < (H : ℝ) := by
      rw [← hdiff_inv]
      rcases le_or_gt (0 : ℝ) (C0 : ℝ) with hC0nn | hC0neg
      · rw [abs_of_nonneg hC0nn]
        have : (C0 : ℝ) * (1 / (p0 : ℝ) - 1 / (p : ℝ)) = (C0 : ℝ) / (p0 : ℝ) - (C0 : ℝ) / (p : ℝ) := by ring
        linarith only [hle0, hlt1, this]
      · rw [abs_of_neg hC0neg]
        have : -(C0 : ℝ) * (1 / (p0 : ℝ) - 1 / (p : ℝ)) = (C0 : ℝ) / (p : ℝ) - (C0 : ℝ) / (p0 : ℝ) := by ring
        linarith only [hle1, hlt0, this]
    have hpp_le : (p0 : ℝ) * (p : ℝ) ≤ 4 * R ^ 2 := by
      have h1 : (p0 : ℝ) ≤ 2 * R := hp0_le.trans (by nlinarith only [hθ_le1, hR_pos])
      have h2 : (p : ℝ) ≤ 2 * R := hp_le.trans (by nlinarith only [hθ_le1, hR_pos])
      nlinarith only [h1, h2, hp0_posR, hp_posR]
    have hspan2 : (p : ℝ) - (p0 : ℝ) ≤ 4 * (H : ℝ) * R / (|(C0 : ℝ)| / R) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : |(C0 : ℝ)| * ((p : ℝ) - (p0 : ℝ)) ≤ (H : ℝ) * ((p0 : ℝ) * (p : ℝ)) := by
        have habs_lt' : (|(C0 : ℝ)| * ((p : ℝ) - (p0 : ℝ))) / ((p0 : ℝ) * (p : ℝ)) < (H : ℝ) := by
          rw [mul_div_assoc]; exact habs_lt
        have := (div_lt_iff₀ (mul_pos hp0_posR hp_posR)).mp habs_lt'
        linarith only [this]
      have h2 : |(C0 : ℝ)| * ((p : ℝ) - (p0 : ℝ)) ≤ (H : ℝ) * (4 * R ^ 2) :=
        h1.trans (mul_le_mul_of_nonneg_left hpp_le hHR.le)
      have h3 : ((p : ℝ) - (p0 : ℝ)) * (|(C0 : ℝ)| / R) =
          (|(C0 : ℝ)| * ((p : ℝ) - (p0 : ℝ))) / R := by ring
      rw [h3, div_le_iff₀ hR_pos]
      linarith only [h2]
    have h2 : 4 * (H : ℝ) * R / (|(C0 : ℝ)| / R) ≤ 32 * θ * (H : ℝ) * R / mlen := by
      rw [div_le_div_iff₀ (by positivity) hmlen_pos]
      have h4HR : 0 ≤ 4 * (H : ℝ) * R := by positivity
      nlinarith only [hmlen_lt, h4HR]
    exact hspan2.trans h2

theorem part1_small_H_domination :
    ∀ α : ℝ, 0 < α → ∃ C : ℝ, 0 < C ∧ ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∀ᶠ z : ℝ in atTop,
      let L := log z; let w := L / (log L) ^ 2; let Z := exp (L / log L)
      ∀ (R θ : ℝ) (H : ℕ) (C0 : ℤ), z ^ α ≤ R → ξ / 4 ≤ θ → θ ≤ ξ → 0 < H →
        Int.gcd C0 (H : ℤ) = 1 → (H : ℝ) ≤ R ^ ((4 : ℝ) / 5) →
        max (H : ℝ) (|(C0 : ℝ)| / R) / (H : ℝ) ≤ Z ^ 12 →
        let P := (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊)
        let d0 := ∏ t ∈ (Nat.primesLE ⌊w⌋₊).filter (· ∣ H), t
        let d1 := ∏ t ∈ (Nat.primesLE ⌊w⌋₊).filter (fun t => ¬t ∣ H), t
        let ml := min ((C0 : ℝ) / R) ((C0 : ℝ) / ((1 + ξ) * R))
        let mlen := (H : ℝ) + ξ * (|(C0 : ℝ)| / R)
        let U := ((Ico ⌈ml⌉ ⌈ml + mlen⌉).filter (fun m => m.natAbs.Coprime H)) ×ˢ
          (((range d1).filter (fun u => u.Coprime d1)) ×ˢ range d0)
        let aw := (H : ℝ) / ((H.totient : ℝ) * mlen * (d0 : ℝ) * (d1.totient : ℝ))
        0 ≤ w ∧ (∀ p ∈ P, p.Prime ∧ w < (p : ℝ)) ∧
        ∀ E : ℤ × ℕ × ℕ → Prop,
          ((P.filter fun p => H.Coprime p ∧
            let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
            E ((C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ), p % d1, k % d0)).card : ℝ) / (P.card : ℝ) ≤
          C * ((U.filter E).card : ℝ) * aw := by
  intro α hα
  refine ⟨53760, by norm_num, ?_⟩
  intro ξ hξ hξ1
  have hR_lim : Tendsto (fun z : ℝ => z ^ α) atTop atTop := tendsto_rpow_atTop hα
  have hPNT_ev := Erdos687PrimeBin.uniform_prime_bin_count (eta := ξ / 4) (by positivity)
  have hlogz_lim : Tendsto Real.log atTop atTop := tendsto_log_atTop
  have hloglogz_lim : Tendsto (fun z : ℝ => Real.log (Real.log z)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have h_log_div_rpow : Tendsto (fun R : ℝ => Real.log R / R ^ ((1 : ℝ) / 70)) atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 70)).tendsto_div_nhds_zero
  have h_R_good : ∀ᶠ R : ℝ in atTop,
      (2 ≤ R ∧ ∀ θ : ℝ, ξ / 4 ≤ θ → θ ≤ 1 →
        θ * R / (4 * Real.log R) ≤ (Erdos687PrimeBin.primeBin R θ).card ∧
        (Erdos687PrimeBin.primeBin R θ).card ≤ 2 * θ * R / Real.log R) ∧
      4 ≤ R ^ ((1 : ℝ) / 70) ∧
      Real.log R / R ^ ((1 : ℝ) / 70) ≤ 1 / 5 := by
    filter_upwards [hPNT_ev,
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 70)).eventually_ge_atTop 4,
      h_log_div_rpow.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 5))] with R hP hR4 hRlog
    exact ⟨hP, hR4, hRlog.le⟩
  obtain ⟨R0, hR0⟩ := eventually_atTop.mp h_R_good
  have h_sub_exp : ∀ᶠ z : ℝ in atTop,
      Real.log 2 + 12 * Real.log z / Real.log (Real.log z) +
        Real.log 4 * (Real.log z / (Real.log (Real.log z)) ^ 2) ≤
        Real.log (ξ / 4) + (α / 10) * Real.log z := by
    have h1 : Tendsto (fun z : ℝ => 12 / Real.log (Real.log z)) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.div_atTop hloglogz_lim
    have h2 : Tendsto (fun z : ℝ => Real.log 4 / (Real.log (Real.log z)) ^ 2) atTop (nhds 0) := by
      have hsq : Tendsto (fun z : ℝ => (Real.log (Real.log z)) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hloglogz_lim
      simpa using tendsto_const_nhds.div_atTop hsq
    have h3 : Tendsto (fun z : ℝ => (Real.log 2 - Real.log (ξ / 4)) / Real.log z) atTop (nhds 0) := by
      simpa using tendsto_const_nhds.div_atTop hlogz_lim
    filter_upwards [hlogz_lim.eventually_ge_atTop 2,
      h1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < α / 30)),
      h2.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < α / 30)),
      h3.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < α / 30))] with z hzL ha1 ha2 ha3
    have hL_pos : 0 < Real.log z := by linarith only [hzL]
    have hb1 : 12 * Real.log z / Real.log (Real.log z) ≤ (α / 30) * Real.log z := by
      have : 12 * Real.log z / Real.log (Real.log z) = (12 / Real.log (Real.log z)) * Real.log z := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right ha1.le hL_pos.le
    have hb2 : Real.log 4 * (Real.log z / (Real.log (Real.log z)) ^ 2) ≤ (α / 30) * Real.log z := by
      have : Real.log 4 * (Real.log z / (Real.log (Real.log z)) ^ 2) =
          (Real.log 4 / (Real.log (Real.log z)) ^ 2) * Real.log z := by ring
      rw [this]; exact mul_le_mul_of_nonneg_right ha2.le hL_pos.le
    have hb3 : Real.log 2 - Real.log (ξ / 4) ≤ (α / 30) * Real.log z :=
      (div_le_iff₀ hL_pos).mp ha3.le
    linarith only [hb1, hb2, hb3]
  filter_upwards [eventually_ge_atTop (16 : ℝ),
    hR_lim.eventually_ge_atTop (max R0 16),
    hlogz_lim.eventually_ge_atTop 4,
    hloglogz_lim.eventually_ge_atTop 2,
    h_sub_exp,
    (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with z hz16 hzR hzL hzLL hsubexp hw_lt_za
  intro L w Z R θ H C0 hR_za hθ_lo hθ_hi hH_pos hgcd hH_le hmax_le
  intro P d0 d1 ml mlen U aw
  have hz_pos : 0 < z := by linarith only [hz16]
  have hL_pos : 0 < L := by linarith only [hzL]
  have hw_nn : 0 ≤ w := div_nonneg hL_pos.le (sq_nonneg _)
  have hR_ge_R0 : R0 ≤ R := (le_max_left R0 16).trans (hzR.trans hR_za)
  have hR_ge16 : 16 ≤ R := (le_max_right R0 16).trans (hzR.trans hR_za)
  have hR_pos : 0 < R := by linarith only [hR_ge16]
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by positivity) hθ_lo
  have hθ_le1 : θ ≤ 1 := hθ_hi.trans hξ1
  have hw_lt_R : w < R := by
    have hL_lt_za : L < z ^ α := (div_lt_one (rpow_pos_of_pos hz_pos α)).mp hw_lt_za
    have hLL_sq_ge1 : (1 : ℝ) ≤ (Real.log L) ^ 2 := by nlinarith only [hzLL]
    have hw_le_L : w ≤ L := div_le_self hL_pos.le hLL_sq_ge1
    linarith only [hw_le_L, hL_lt_za, hR_za]
  have hP_props : ∀ p ∈ P, p.Prime ∧ w < (p : ℝ) := by
    intro p hp
    obtain ⟨hp_prime, hp_gt, _⟩ := (mem_primeBin_iff_h1 hR_pos.le hθ_pos.le p).mp hp
    exact ⟨hp_prime, hw_lt_R.trans hp_gt⟩
  refine ⟨hw_nn, hP_props, ?_⟩
  intro E
  have hRgood := hR0 R hR_ge_R0
  have hP_card_lb : θ * R / (4 * Real.log R) ≤ (P.card : ℝ) := by
    have h1 := (hRgood.1.2 θ hθ_lo hθ_le1).1
    simpa [Erdos687PrimeBin.primeBin, P] using h1
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith only [hR_ge16])
  have hP_card_pos : (0 : ℝ) < (P.card : ℝ) := lt_of_lt_of_le (by positivity) hP_card_lb
  let Q0 := (Nat.primesLE ⌊w⌋₊).filter (· ∣ H)
  let Q1 := (Nat.primesLE ⌊w⌋₊).filter (fun t => ¬t ∣ H)
  have hQ0_prime : ∀ t ∈ Q0, t.Prime := fun t ht => (Nat.mem_primesLE.mp (mem_filter.mp ht).1).2
  have hQ1_prime : ∀ t ∈ Q1, t.Prime := fun t ht => (Nat.mem_primesLE.mp (mem_filter.mp ht).1).2
  have hd0_pos : 0 < d0 := Finset.prod_pos fun t ht => (hQ0_prime t ht).pos
  have hd1_pos : 0 < d1 := Finset.prod_pos fun t ht => (hQ1_prime t ht).pos
  have hd0_mul_d1 : d0 * d1 = ∏ t ∈ Nat.primesLE ⌊w⌋₊, t :=
    Finset.prod_filter_mul_prod_filter_not (Nat.primesLE ⌊w⌋₊) (· ∣ H) id
  have hd0_pf : d0.primeFactors = Q0 := prod_primes_primeFactors hQ0_prime
  have hd0_sub_H : d0.primeFactors ⊆ H.primeFactors := by
    intro t ht
    rw [hd0_pf] at ht
    exact Nat.mem_primeFactors.mpr ⟨hQ0_prime t ht, (mem_filter.mp ht).2, hH_pos.ne'⟩
  have hcop_Hd0_d1 : Nat.Coprime (H * d0) d1 := by
    refine Nat.Coprime.prod_right fun t ht => ?_
    have htp := hQ1_prime t ht
    have ht_ndvd_H : ¬ t ∣ H := (mem_filter.mp ht).2
    have hcop_Ht : Nat.Coprime H t := (htp.coprime_iff_not_dvd.mpr ht_ndvd_H).symm
    have hcop_d0t : Nat.Coprime d0 t := by
      refine Nat.Coprime.prod_left fun q hq => ?_
      have hqp := hQ0_prime q hq
      have hq_dvd_H : q ∣ H := (mem_filter.mp hq).2
      exact (Nat.coprime_primes hqp htp).mpr fun heq => ht_ndvd_H (heq ▸ hq_dvd_H)
    exact hcop_Ht.mul_left hcop_d0t
  let Q : ℕ := H * d0 * d1
  have hQ_pos : 0 < Q := Nat.mul_pos (Nat.mul_pos hH_pos hd0_pos) hd1_pos
  have hQ_totient : Q.totient = H.totient * d0 * d1.totient := by
    dsimp only [Q]
    rw [Nat.totient_mul hcop_Hd0_d1, totient_mul_of_primeFactors_subset hH_pos hd0_pos hd0_sub_H]
  let φ : ℕ → ℤ × ℕ × ℕ := fun p =>
    let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
    ((C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ), p % d1, k % d0)
  let Pgood := P.filter fun p => H.Coprime p ∧ E (φ p)
  have hφ_mem : ∀ p ∈ Pgood, φ p ∈ U.filter E := by
    intro p hp
    obtain ⟨hpP, hHp, hEp⟩ := mem_filter.mp hp
    obtain ⟨hp_prime, hp_gt, hp_le⟩ := (mem_primeBin_iff_h1 hR_pos.le hθ_pos.le p).mp hpP
    exact mem_filter.mpr ⟨phi_mem_U hR_pos hξ hθ_pos hθ_hi hw_nn (hw_lt_R.trans hp_gt)
      hH_pos hgcd hp_prime hp_gt hp_le hHp, hEp⟩
  have hmlen_pos : 0 < mlen := by
    have h1 : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
    have h2 : 0 ≤ ξ * (|(C0 : ℝ)| / R) := by positivity
    dsimp only [mlen]; linarith only [h1, h2]
  have hd0d1_le : ((d0 * d1 : ℕ) : ℝ) ≤ Real.exp (Real.log 4 * w) := by
    rw [hd0_mul_d1]
    exact (prod_primesLE_le_exp ⌊w⌋₊).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.floor_le hw_nn) (Real.log_nonneg (by norm_num))))
  have hmlen_le : mlen ≤ 2 * (H : ℝ) * Z ^ 12 := by
    have hH_posR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
    have hm1 : max (H : ℝ) (|(C0 : ℝ)| / R) ≤ Z ^ 12 * (H : ℝ) := (div_le_iff₀ hH_posR).mp hmax_le
    have h1 : (H : ℝ) ≤ Z ^ 12 * (H : ℝ) := (le_max_left _ _).trans hm1
    have h2 : |(C0 : ℝ)| / R ≤ Z ^ 12 * (H : ℝ) := (le_max_right _ _).trans hm1
    have h3 : ξ * (|(C0 : ℝ)| / R) ≤ |(C0 : ℝ)| / R := mul_le_of_le_one_left (by positivity) hξ1
    have hcomm : 2 * (H : ℝ) * Z ^ 12 = 2 * (Z ^ 12 * (H : ℝ)) := by ring
    dsimp only [mlen]; linarith only [h1, h2, h3, hcomm]
  have hsub_prod : 2 * Z ^ 12 * Real.exp (Real.log 4 * w) ≤ θ * R ^ ((1 : ℝ) / 10) := by
    have hZ12 : Z ^ 12 = Real.exp (12 * L / Real.log L) := by
      dsimp only [Z]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hLHS : 2 * Z ^ 12 * Real.exp (Real.log 4 * w) =
        Real.exp (Real.log 2 + 12 * L / Real.log L + Real.log 4 * w) := by
      rw [hZ12, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have hRHS : (ξ / 4) * z ^ (α / 10) = Real.exp (Real.log (ξ / 4) + (α / 10) * L) := by
      dsimp only [L]
      rw [Real.exp_add, Real.exp_log (by positivity), rpow_def_of_pos hz_pos, mul_comm (Real.log z)]
    have h1 : 2 * Z ^ 12 * Real.exp (Real.log 4 * w) ≤ (ξ / 4) * z ^ (α / 10) := by
      rw [hLHS, hRHS]
      exact Real.exp_le_exp.mpr hsubexp
    have h2 : z ^ (α / 10) ≤ R ^ ((1 : ℝ) / 10) := by
      have hpow : z ^ (α / 10) = (z ^ α) ^ ((1 : ℝ) / 10) := by
        rw [← rpow_mul hz_pos.le]; congr 1; ring
      rw [hpow]
      exact rpow_le_rpow (rpow_nonneg hz_pos.le α) hR_za (by norm_num)
    exact h1.trans (mul_le_mul hθ_lo h2 (by positivity) hθ_pos.le)
  let Lm : ℝ := 32 * θ * (H : ℝ) * R / mlen
  have hLm_div_Q_ge : 32 * R ^ ((1 : ℝ) / 10) ≤ Lm / (Q : ℝ) := by
    have hQ_cast : (Q : ℝ) = (H : ℝ) * ((d0 * d1 : ℕ) : ℝ) := by
      dsimp only [Q]; push_cast; ring
    have hLmQ_eq : Lm / (Q : ℝ) = 32 * θ * R / (mlen * ((d0 * d1 : ℕ) : ℝ)) := by
      dsimp only [Lm]; rw [hQ_cast]
      have hHne : (H : ℝ) ≠ 0 := by exact_mod_cast hH_pos.ne'
      field_simp [hHne, hmlen_pos.ne']
    rw [hLmQ_eq, le_div_iff₀ (by positivity)]
    have hden_le : mlen * ((d0 * d1 : ℕ) : ℝ) ≤ (H : ℝ) * (θ * R ^ ((1 : ℝ) / 10)) := by
      calc mlen * ((d0 * d1 : ℕ) : ℝ)
          ≤ (2 * (H : ℝ) * Z ^ 12) * Real.exp (Real.log 4 * w) :=
            mul_le_mul hmlen_le hd0d1_le (by positivity) (by positivity)
        _ = (H : ℝ) * (2 * Z ^ 12 * Real.exp (Real.log 4 * w)) := by ring
        _ ≤ (H : ℝ) * (θ * R ^ ((1 : ℝ) / 10)) :=
            mul_le_mul_of_nonneg_left hsub_prod (Nat.cast_nonneg H)
    have hR910 : R ^ ((1 : ℝ) / 10) * R ^ ((4 : ℝ) / 5) * R ^ ((1 : ℝ) / 10) = R := by
      rw [← rpow_add hR_pos, ← rpow_add hR_pos]; norm_num
    calc 32 * R ^ ((1 : ℝ) / 10) * (mlen * ((d0 * d1 : ℕ) : ℝ))
        ≤ 32 * R ^ ((1 : ℝ) / 10) * ((H : ℝ) * (θ * R ^ ((1 : ℝ) / 10))) :=
          mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ ≤ 32 * R ^ ((1 : ℝ) / 10) * (R ^ ((4 : ℝ) / 5) * (θ * R ^ ((1 : ℝ) / 10))) := by gcongr
      _ = 32 * θ * (R ^ ((1 : ℝ) / 10) * R ^ ((4 : ℝ) / 5) * R ^ ((1 : ℝ) / 10)) := by ring
      _ = 32 * θ * R := by rw [hR910]
  let zs : ℕ := ⌊R ^ ((1 : ℝ) / 70)⌋₊
  have hzs_ge4 : 4 ≤ zs := Nat.le_floor hRgood.2.1
  have hzs_ge2 : 2 ≤ zs := by omega
  have hzs_le_rpow : (zs : ℝ) ≤ R ^ ((1 : ℝ) / 70) := Nat.floor_le (by positivity)
  have hzs_lt_R : (zs : ℝ) < R := by
    have h1 : R ^ ((1 : ℝ) / 70) < R ^ (1 : ℝ) :=
      rpow_lt_rpow_of_exponent_lt (by linarith only [hR_ge16]) (by norm_num)
    simpa [rpow_one] using hzs_le_rpow.trans_lt h1
  have hlogzs_ge : Real.log R / 140 ≤ Real.log (zs : ℝ) := by
    have hzs_half : R ^ ((1 : ℝ) / 70) / 2 ≤ (zs : ℝ) := by
      have hlt := Nat.lt_floor_add_one (R ^ ((1 : ℝ) / 70))
      linarith only [hlt, hRgood.2.1]
    have hzs_rpow : R ^ ((1 : ℝ) / 140) ≤ (zs : ℝ) := by
      have hsq : R ^ ((1 : ℝ) / 140) * R ^ ((1 : ℝ) / 140) = R ^ ((1 : ℝ) / 70) := by
        rw [← rpow_add hR_pos]; norm_num
      have hge2 : 2 ≤ R ^ ((1 : ℝ) / 140) := by
        have hpos : 0 ≤ R ^ ((1 : ℝ) / 140) := by positivity
        nlinarith only [hRgood.2.1, hsq, hpos]
      nlinarith only [hsq, hge2, hzs_half]
    have h1 := Real.log_le_log (rpow_pos_of_pos hR_pos _) hzs_rpow
    rw [Real.log_rpow hR_pos] at h1
    linarith only [h1]
  have hlogzs_pos : 0 < Real.log (zs : ℝ) := lt_of_lt_of_le (by positivity) hlogzs_ge
  have hzs6_le : (zs : ℝ) ^ 6 ≤ (Lm / (Q : ℝ)) / Real.log (zs : ℝ) := by
    have hlogzs_le : Real.log (zs : ℝ) ≤ Real.log R := Real.log_le_log (by positivity) hzs_lt_R.le
    have h6 : (zs : ℝ) ^ 6 ≤ R ^ ((6 : ℝ) / 70) := by
      calc (zs : ℝ) ^ 6 ≤ (R ^ ((1 : ℝ) / 70)) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hzs_le_rpow 6
        _ = R ^ ((1 : ℝ) / 70 * (6 : ℕ)) := (rpow_mul_natCast hR_pos.le _ 6).symm
        _ = R ^ ((6 : ℝ) / 70) := by norm_num
    have hlog_le : Real.log R ≤ R ^ ((1 : ℝ) / 70) := by
      have h1 := (div_le_iff₀ (rpow_pos_of_pos hR_pos ((1 : ℝ) / 70))).mp hRgood.2.2
      have h2 : 0 ≤ R ^ ((1 : ℝ) / 70) := by positivity
      linarith only [h1, h2]
    rw [le_div_iff₀ hlogzs_pos]
    calc (zs : ℝ) ^ 6 * Real.log (zs : ℝ)
        ≤ R ^ ((6 : ℝ) / 70) * Real.log R := mul_le_mul h6 hlogzs_le hlogzs_pos.le (by positivity)
      _ ≤ R ^ ((6 : ℝ) / 70) * R ^ ((1 : ℝ) / 70) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = R ^ ((1 : ℝ) / 10) := by rw [← rpow_add hR_pos]; norm_num
      _ ≤ 32 * R ^ ((1 : ℝ) / 10) := by
          have h0 : 0 ≤ R ^ ((1 : ℝ) / 10) := by positivity
          linarith only [h0]
      _ ≤ Lm / (Q : ℝ) := hLm_div_Q_ge
  have hfiber_bound : ∀ x ∈ U.filter E,
      ((Pgood.filter (fun p => φ p = x)).card : ℝ) ≤ 53760 * (P.card : ℝ) * aw := by
    intro x hx
    set S := Pgood.filter (fun p => φ p = x)
    rcases S.eq_empty_or_nonempty with hS_empty | hS_ne
    · rw [hS_empty, Finset.card_empty, Nat.cast_zero]
      dsimp only [aw]; positivity
    · let pmin := S.min' hS_ne
      have hpmin_mem : pmin ∈ S := Finset.min'_mem S hS_ne
      have hpmin_le : ∀ p ∈ S, pmin ≤ p := fun p hp => Finset.min'_le S p hp
      have hxU := (mem_filter.mp hx).1
      have hm_cop_H : x.1.natAbs.Coprime H := (mem_filter.mp (mem_product.mp hxU).1).2
      have hm_cop_Hd0 : x.1.natAbs.Coprime (H * d0) := by
        refine hm_cop_H.mul_right ?_
        refine Nat.Coprime.prod_right fun t ht => ?_
        exact hm_cop_H.coprime_dvd_right (mem_filter.mp ht).2
      have hS_mod_span : ∀ p ∈ S, p ≡ pmin [MOD Q] ∧ (p : ℝ) - (pmin : ℝ) ≤ Lm := by
        intro p hp
        obtain ⟨hpP, hHp, _⟩ := mem_filter.mp (mem_filter.mp hp).1
        obtain ⟨hp0P, hHp0, _⟩ := mem_filter.mp (mem_filter.mp hpmin_mem).1
        have hφp : φ p = x := (mem_filter.mp hp).2
        have hφ0 : φ pmin = x := (mem_filter.mp hpmin_mem).2
        obtain ⟨hp_pr, hp_gt, hp_le⟩ := (mem_primeBin_iff_h1 hR_pos.le hθ_pos.le p).mp hpP
        obtain ⟨hp0_pr, hp0_gt, hp0_le⟩ := (mem_primeBin_iff_h1 hR_pos.le hθ_pos.le pmin).mp hp0P
        let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
        let k0 := ((-C0 * Nat.gcdA H pmin) % (pmin : ℤ)).toNat
        obtain ⟨hk_lt, hpm_eq⟩ := km_props H p C0 hp_pr.pos hHp
        obtain ⟨hk0_lt, hp0m_eq⟩ := km_props H pmin C0 hp0_pr.pos hHp0
        have hm_eq : (C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ) = x.1 := congrArg Prod.fst hφp
        have hm0_eq : (C0 + (H : ℤ) * (k0 : ℤ)) / (pmin : ℤ) = x.1 := congrArg Prod.fst hφ0
        have hu_eq : p % d1 = pmin % d1 :=
          (congrArg (fun v => v.2.1) hφp).trans (congrArg (fun v => v.2.1) hφ0).symm
        have hr_eq : k % d0 = k0 % d0 :=
          (congrArg (fun v => v.2.2) hφp).trans (congrArg (fun v => v.2.2) hφ0).symm
        rw [hm_eq] at hpm_eq
        rw [hm0_eq] at hp0m_eq
        constructor
        · have hdvd_d0 : (d0 : ℤ) ∣ (k : ℤ) - (k0 : ℤ) :=
            Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hr_eq).symm
          have hdvd_Hd0_mul : ((H * d0 : ℕ) : ℤ) ∣ ((p : ℤ) - (pmin : ℤ)) * x.1 := by
            have heq : ((p : ℤ) - (pmin : ℤ)) * x.1 = (H : ℤ) * ((k : ℤ) - (k0 : ℤ)) := by
              linear_combination hpm_eq - hp0m_eq
            rw [heq, Nat.cast_mul]
            exact mul_dvd_mul_left (H : ℤ) hdvd_d0
          have hcop_Z : IsCoprime ((H * d0 : ℕ) : ℤ) x.1 := by
            apply Int.isCoprime_iff_gcd_eq_one.mpr
            rw [Int.gcd_def, Int.natAbs_natCast, Nat.gcd_comm]
            exact hm_cop_Hd0.gcd_eq_one
          have hdvd_Hd0 : ((H * d0 : ℕ) : ℤ) ∣ (p : ℤ) - (pmin : ℤ) :=
            hcop_Z.dvd_of_dvd_mul_right hdvd_Hd0_mul
          have hdvd_d1 : (d1 : ℤ) ∣ (p : ℤ) - (pmin : ℤ) :=
            Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hu_eq).symm
          have hcop_Q : IsCoprime ((H * d0 : ℕ) : ℤ) (d1 : ℤ) :=
            Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact hcop_Hd0_d1.gcd_eq_one)
          have hdvd_Q : (Q : ℤ) ∣ (p : ℤ) - (pmin : ℤ) := by
            dsimp only [Q]; rw [Nat.cast_mul]
            exact hcop_Q.mul_dvd hdvd_Hd0 hdvd_d1
          exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd_Q).symm
        · exact fiber_span_le hR_pos hξ hθ_lo hθ_le1 hH_pos hp0_pr.pos hp_pr.pos
            (hpmin_le p hp) hp0_gt hp0_le hp_gt hp_le hk0_lt hk_lt hp0m_eq hpm_eq
      let Y : ℕ := ⌊Lm / (Q : ℝ)⌋₊ + 1
      let c : ℕ → ℕ := fun t =>
        if ht : t.Prime ∧ ¬ t ∣ Q then
          letI : Fact t.Prime := ⟨ht.1⟩
          ((1 : ZMod t) - (pmin : ZMod t) * (Q : ZMod t)⁻¹).val
        else 0
      have hcard_S_le : (S.card : ℝ) ≤
          (((Icc (0 + 1) (0 + Y)).filter fun n =>
            ∀ t ≤ zs, t.Prime → ¬ t ∣ Q → ¬ (n ≡ c t [MOD t])).card : ℝ) := by
        apply Nat.cast_le.mpr
        refine Finset.card_le_card_of_injOn (fun p => (p - pmin) / Q + 1) ?_ ?_
        · intro p hp
          obtain ⟨hmod, hspan⟩ := hS_mod_span p hp
          have hle_p : pmin ≤ p := hpmin_le p hp
          have hdvd_Q : Q ∣ p - pmin := by
            have hz : (Q : ℤ) ∣ (p : ℤ) - (pmin : ℤ) :=
              Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)
            rw [← Nat.cast_sub hle_p] at hz; exact Int.ofNat_dvd.mp hz
          have hdiv_le : (p - pmin) / Q ≤ ⌊Lm / (Q : ℝ)⌋₊ := by
            apply Nat.le_floor
            have h1 : (((p - pmin) / Q : ℕ) : ℝ) * (Q : ℝ) = ((p - pmin : ℕ) : ℝ) := by
              exact_mod_cast Nat.div_mul_cancel hdvd_Q
            rw [le_div_iff₀ (by exact_mod_cast hQ_pos), h1, Nat.cast_sub hle_p]
            exact hspan
          refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_succ (Nat.zero_le _), by
            dsimp only [Y]; rw [Nat.zero_add]; exact Nat.succ_le_succ hdiv_le⟩, ?_⟩
          intro t ht_le ht_p ht_ndvd hcong
          have : Fact t.Prime := ⟨ht_p⟩
          have hQ_ne : (Q : ZMod t) ≠ 0 := fun h0 =>
            ht_ndvd ((ZMod.natCast_eq_zero_iff Q t).mp h0)
          have hct : (c t : ZMod t) = (1 : ZMod t) - (pmin : ZMod t) * (Q : ZMod t)⁻¹ := by
            dsimp only [c]; rw [dif_pos ⟨ht_p, ht_ndvd⟩, ZMod.natCast_zmod_val]
          have hZ : (((p - pmin) / Q + 1 : ℕ) : ZMod t) =
              (1 : ZMod t) - (pmin : ZMod t) * (Q : ZMod t)⁻¹ := by
            rw [← hct]
            exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcong
          have hmul_eq : p = pmin + Q * ((p - pmin) / Q) := by
            have := Nat.mul_div_cancel' hdvd_Q; omega
          have hpZ : (p : ZMod t) = 0 := by
            have h1 : (((p - pmin) / Q : ℕ) : ZMod t) = -(pmin : ZMod t) * (Q : ZMod t)⁻¹ := by
              push_cast at hZ; linear_combination hZ
            have h2 : (p : ZMod t) = (pmin : ZMod t) + (Q : ZMod t) * (((p - pmin) / Q : ℕ) : ZMod t) := by
              have hc := congrArg (fun n : ℕ => (n : ZMod t)) hmul_eq
              simpa [Nat.cast_add, Nat.cast_mul] using hc
            calc (p : ZMod t) = (pmin : ZMod t) + (Q : ZMod t) * (-(pmin : ZMod t) * (Q : ZMod t)⁻¹) := by
                  rw [h2, h1]
              _ = (pmin : ZMod t) - (pmin : ZMod t) * ((Q : ZMod t) * (Q : ZMod t)⁻¹) := by ring
              _ = 0 := by rw [mul_inv_cancel₀ hQ_ne]; ring
          have ht_dvd_p : t ∣ p := (ZMod.natCast_eq_zero_iff p t).mp hpZ
          obtain ⟨hp_pr, hp_gt, _⟩ := (mem_primeBin_iff_h1 hR_pos.le hθ_pos.le p).mp
            (mem_filter.mp (mem_filter.mp hp).1).1
          have ht_eq_p : t = p := (Nat.prime_dvd_prime_iff_eq ht_p hp_pr).mp ht_dvd_p
          have ht_lt_R : (t : ℝ) < R := (Nat.cast_le.mpr ht_le).trans_lt hzs_lt_R
          rw [ht_eq_p] at ht_lt_R
          linarith only [ht_lt_R, hp_gt]
        · intro p₁ hp₁ p₂ hp₂ heq
          dsimp only at heq
          have h1 := (hS_mod_span p₁ (mem_coe.mp hp₁)).1
          have h2 := (hS_mod_span p₂ (mem_coe.mp hp₂)).1
          have hle1 := hpmin_le p₁ (mem_coe.mp hp₁)
          have hle2 := hpmin_le p₂ (mem_coe.mp hp₂)
          have hd1 : Q ∣ p₁ - pmin := by
            have hz : (Q : ℤ) ∣ (p₁ : ℤ) - (pmin : ℤ) :=
              Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h1.symm)
            rw [← Nat.cast_sub hle1] at hz; exact Int.ofNat_dvd.mp hz
          have hd2 : Q ∣ p₂ - pmin := by
            have hz : (Q : ℤ) ∣ (p₂ : ℤ) - (pmin : ℤ) :=
              Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h2.symm)
            rw [← Nat.cast_sub hle2] at hz; exact Int.ofNat_dvd.mp hz
          have hqeq : (p₁ - pmin) / Q = (p₂ - pmin) / Q := by omega
          have hm1 : Q * ((p₁ - pmin) / Q) = p₁ - pmin := Nat.mul_div_cancel' hd1
          have hm2 : Q * ((p₂ - pmin) / Q) = p₂ - pmin := Nat.mul_div_cancel' hd2
          rw [hqeq] at hm1
          omega
      have hsel := H4Selberg.selberg_coprime_Icc_upper hzs_ge2 Q hQ_pos 0 Y c
      have hY_le : (Y : ℝ) ≤ 2 * (Lm / (Q : ℝ)) := by
        have hfl_le : (⌊Lm / (Q : ℝ)⌋₊ : ℝ) ≤ Lm / (Q : ℝ) := Nat.floor_le (by positivity)
        have h1R : (1 : ℝ) ≤ R ^ ((1 : ℝ) / 10) := one_le_rpow (by linarith only [hR_ge16]) (by norm_num)
        have hge1 : (1 : ℝ) ≤ Lm / (Q : ℝ) := by linarith only [h1R, hLm_div_Q_ge]
        dsimp only [Y]; push_cast; linarith only [hfl_le, hge1]
      have hQ_ge_phi : (Q.totient : ℝ) ≤ (Q : ℝ) := by exact_mod_cast Nat.totient_le Q
      have hQphi_pos : (0 : ℝ) < (Q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ_pos
      have hzs6_le2 : (zs : ℝ) ^ 6 ≤ Lm / ((Q.totient : ℝ) * Real.log (zs : ℝ)) := by
        calc (zs : ℝ) ^ 6 ≤ (Lm / (Q : ℝ)) / Real.log (zs : ℝ) := hzs6_le
          _ = Lm / ((Q : ℝ) * Real.log (zs : ℝ)) := by ring
          _ ≤ Lm / ((Q.totient : ℝ) * Real.log (zs : ℝ)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_right hQ_ge_phi hlogzs_pos.le)
      have hmain_comb : (Y : ℝ) * (Q : ℝ) / ((Q.totient : ℝ) * Real.log (zs : ℝ)) ≤
          2 * Lm / ((Q.totient : ℝ) * Real.log (zs : ℝ)) := by
        have hQne : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ_pos.ne'
        have h1 : (Y : ℝ) * (Q : ℝ) ≤ 2 * Lm := by
          have := mul_le_mul_of_nonneg_right hY_le (Nat.cast_nonneg Q)
          rwa [mul_assoc, div_mul_cancel₀ _ hQne] at this
        exact div_le_div_of_nonneg_right h1 (by positivity)
      have h3Lm : (S.card : ℝ) ≤ 3 * Lm / ((Q.totient : ℝ) * Real.log (zs : ℝ)) := by
        have hcomb : 2 * Lm / ((Q.totient : ℝ) * Real.log (zs : ℝ)) +
            Lm / ((Q.totient : ℝ) * Real.log (zs : ℝ)) =
            3 * Lm / ((Q.totient : ℝ) * Real.log (zs : ℝ)) := by ring
        linarith only [hcard_S_le, hsel, hmain_comb, hzs6_le2, hcomb]
      have hlog_sub : 3 * Lm / ((Q.totient : ℝ) * Real.log (zs : ℝ)) ≤
          3 * 140 * Lm / ((Q.totient : ℝ) * Real.log R) := by
        calc 3 * Lm / ((Q.totient : ℝ) * Real.log (zs : ℝ))
            ≤ 3 * Lm / ((Q.totient : ℝ) * (Real.log R / 140)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hlogzs_ge hQphi_pos.le)
          _ = 3 * 140 * Lm / ((Q.totient : ℝ) * Real.log R) := by field_simp [hQphi_pos.ne', hlogR_pos.ne']
      have hfin_fiber : 3 * 140 * Lm / ((Q.totient : ℝ) * Real.log R) ≤ 53760 * (P.card : ℝ) * aw := by
        have hQtR : (Q.totient : ℝ) = (H.totient : ℝ) * (d0 : ℝ) * (d1.totient : ℝ) := by
          exact_mod_cast hQ_totient
        have hHphi_pos : (0 : ℝ) < (H.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hH_pos
        have hd1phi_pos : (0 : ℝ) < (d1.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1_pos
        have hd0_posR : (0 : ℝ) < (d0 : ℝ) := by exact_mod_cast hd0_pos
        have hEq : 3 * 140 * Lm / ((Q.totient : ℝ) * Real.log R) =
            53760 * (θ * R / (4 * Real.log R)) * aw := by
          dsimp only [Lm, aw]
          rw [hQtR]
          field_simp [hHphi_pos.ne', hd0_posR.ne', hd1phi_pos.ne', hmlen_pos.ne', hlogR_pos.ne']
          ring
        rw [hEq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hP_card_lb (by norm_num)) (by dsimp only [aw]; positivity)
      exact h3Lm.trans (hlog_sub.trans hfin_fiber)
  have hPgood_card : (Pgood.card : ℝ) ≤ 53760 * ((U.filter E).card : ℝ) * (P.card : ℝ) * aw := by
    have hcard_sum : Pgood.card = ∑ x ∈ U.filter E, (Pgood.filter (fun p => φ p = x)).card :=
      Finset.card_eq_sum_card_fiberwise hφ_mem
    have hcard_sumR : (Pgood.card : ℝ) =
        ∑ x ∈ U.filter E, ((Pgood.filter (fun p => φ p = x)).card : ℝ) := by
      exact_mod_cast hcard_sum
    rw [hcard_sumR]
    calc ∑ x ∈ U.filter E, ((Pgood.filter (fun p => φ p = x)).card : ℝ)
        ≤ ∑ _x ∈ U.filter E, (53760 * (P.card : ℝ) * aw) := Finset.sum_le_sum hfiber_bound
      _ = ((U.filter E).card : ℝ) * (53760 * (P.card : ℝ) * aw) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 53760 * ((U.filter E).card : ℝ) * (P.card : ℝ) * aw := by ring
  rw [div_le_iff₀ hP_card_pos]
  calc (Pgood.card : ℝ) ≤ 53760 * ((U.filter E).card : ℝ) * (P.card : ℝ) * aw := hPgood_card
    _ = 53760 * ((U.filter E).card : ℝ) * aw * (P.card : ℝ) := by ring

end Erdos687H3H1

end Part2SieveTail

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 :=
  ⟨Erdos687H3H1.part1_small_H_domination, Erdos687H3H1.part2_progression_sieve_tail⟩
