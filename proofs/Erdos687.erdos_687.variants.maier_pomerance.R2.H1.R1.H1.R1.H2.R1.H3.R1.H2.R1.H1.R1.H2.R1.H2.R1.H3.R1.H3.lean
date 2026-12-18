import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Step Erdos687.erdos_687.variants.maier_pomerance.R2.H1.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H3
-- Credit: @longvvy

/-!
# Large-H Prime-to-Full-Pattern Domination via Elementary Kloosterman Dispersion, Double Selberg Sieve, and PNT

We prove `OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3`.

Architecture:
1. `PrimeNumberTheorem` / `Erdos687PrimeBin`: Prime Number Theorem and uniform prime-bin count lower bound.
2. `H3Kloosterman`: Elementary Kloosterman 1926 fourth-moment bound `|K(a, b; p)| ≤ 2 p^{3/4}`,
   elementary prime-power linearization `|K(a, b; p^k)| ≤ c_p gcd(a,b,p^k)^{1/4} (p^k)^{3/4}`,
   CRT twisted multiplicativity for all moduli `M ≥ 1`, and divisor-function bound `τ(n) ≤ C_ε n^ε`.
3. `H3Selberg`: General prime-set Selberg upper-sieve weights and double-Selberg AP coprime bound
   for the `h = 0` main term (recovering exact `1 / (φ(d) * log D)` with no `H / φ(H)` loss).
4. `H3Hyperbola`: Exact finite DFT of the interval indicator on `ZMod (H * d)`, weighted divisor harmonic sum,
   completion of incomplete modular inverse sums, and single-subinterval hyperbola bound.
5. `H3Main`: Arithmetic bridge from full patterns `(p % d0, k % d0, p % d1, m % d1)` to modular hyperbolas,
   subinterval partition, single-tuple count bound, and uniform asymptotic domination `H3`.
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

namespace H3Kloosterman

open Finset Complex Real
open scoped BigOperators Classical

/-! ### Additive characters on `ZMod M` -/

noncomputable def eM (M : ℕ) (x : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) / (M : ℂ))

noncomputable def eZ (M : ℕ) [NeZero M] (x : ZMod M) : ℂ :=
  eM M (x.val : ℤ)

lemma eM_zero (M : ℕ) : eM M 0 = 1 := by
  simp [eM]

lemma eM_add (M : ℕ) (x y : ℤ) : eM M (x + y) = eM M x * eM M y := by
  unfold eM
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eM_sub (M : ℕ) (x y : ℤ) : eM M (x - y) = eM M x * (eM M y)⁻¹ := by
  rw [sub_eq_add_neg, eM_add]
  congr 1
  unfold eM
  rw [← Complex.exp_neg]
  congr 1
  push_cast
  ring

lemma eM_neg (M : ℕ) (x : ℤ) : eM M (-x) = star (eM M x) := by
  unfold eM
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]

lemma norm_eM (M : ℕ) (x : ℤ) : ‖eM M x‖ = 1 := by
  unfold eM
  have h : 2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) / (M : ℂ) =
      (((2 * Real.pi * (x : ℝ) / (M : ℝ) : ℝ) : ℂ)) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma eM_mul_self (M : ℕ) (hM : 0 < M) (k : ℤ) : eM M (k * (M : ℤ)) = 1 := by
  unfold eM
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k * (M : ℤ) : ℤ) : ℂ) / (M : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    field_simp [hM0]
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

lemma eM_eq_of_modEq {M : ℕ} (hM : 0 < M) {x y : ℤ} (h : x ≡ y [ZMOD (M : ℤ)]) :
    eM M x = eM M y := by
  obtain ⟨k, hk⟩ := h.symm.dvd
  have hx : x = y + k * (M : ℤ) := by linarith
  rw [hx, eM_add, eM_mul_self M hM k, mul_one]

lemma eM_of_intCast (M : ℕ) [NeZero M] (x : ℤ) : eZ M (x : ZMod M) = eM M x := by
  unfold eZ
  have hM : 0 < M := NeZero.pos M
  apply eM_eq_of_modEq hM
  have h1 : (((x : ZMod M).val : ℕ) : ZMod M) = (x : ZMod M) := ZMod.natCast_zmod_val _
  rw [← Int.cast_natCast] at h1
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp h1

lemma eM_of_natCast (M : ℕ) [NeZero M] (x : ℕ) : eZ M (x : ZMod M) = eM M (x : ℤ) := by
  simpa using eM_of_intCast M (x : ℤ)

lemma eZ_zero (M : ℕ) [NeZero M] : eZ M 0 = 1 := by
  rw [← Nat.cast_zero, eM_of_natCast, Nat.cast_zero, eM_zero]

lemma eZ_add (M : ℕ) [NeZero M] (x y : ZMod M) : eZ M (x + y) = eZ M x * eZ M y := by
  have hx := (ZMod.natCast_zmod_val x).symm
  have hy := (ZMod.natCast_zmod_val y).symm
  rw [hx, hy, ← Nat.cast_add, eM_of_natCast, eM_of_natCast, eM_of_natCast, Nat.cast_add, eM_add]

lemma eZ_neg (M : ℕ) [NeZero M] (x : ZMod M) : eZ M (-x) = star (eZ M x) := by
  have hx := (ZMod.natCast_zmod_val x).symm
  rw [hx, ← Int.cast_natCast, ← Int.cast_neg, eM_of_intCast, Int.cast_natCast, eM_of_natCast, eM_neg]

lemma eZ_sub (M : ℕ) [NeZero M] (x y : ZMod M) : eZ M (x - y) = eZ M x * star (eZ M y) := by
  rw [sub_eq_add_neg, eZ_add, eZ_neg]

lemma norm_eZ (M : ℕ) [NeZero M] (x : ZMod M) : ‖eZ M x‖ = 1 := norm_eM M _

lemma eM_div_mul {M d : ℕ} (hd : 0 < d) (x : ℤ) :
    eM (d * M) ((d : ℤ) * x) = eM M x := by
  unfold eM
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  congr 1
  push_cast
  field_simp [hd0]

lemma eZ_eq_one_iff {M : ℕ} [NeZero M] (x : ZMod M) : eZ M x = 1 ↔ x = 0 := by
  constructor
  · intro h
    unfold eZ eM at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨k, hk⟩ := h
    have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hval : (x.val : ℂ) = (k : ℂ) * (M : ℂ) := by
      have h1 : (x.val : ℂ) * (2 * Real.pi * Complex.I) =
          (k : ℂ) * (M : ℂ) * (2 * Real.pi * Complex.I) := by
        have h2 : 2 * (Real.pi : ℂ) * Complex.I * ((x.val : ℤ) : ℂ) =
            (k : ℂ) * (2 * Real.pi * Complex.I) * (M : ℂ) := by
          exact (div_eq_iff hM0).mp hk
        push_cast at h2
        linear_combination h2
      exact mul_right_cancel₀ hpi h1
    have hvalZ : (x.val : ℤ) = k * (M : ℤ) := by exact_mod_cast hval
    have hlt : x.val < M := x.val_lt
    have hk0 : k = 0 := by
      have hMpos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast NeZero.pos M
      have h0 : (0 : ℤ) ≤ k * (M : ℤ) := by linarith
      have hltZ : (x.val : ℤ) < (M : ℤ) := by exact_mod_cast hlt
      have h1 : k * (M : ℤ) < (M : ℤ) := by linarith
      nlinarith
    have hx0 : x.val = 0 := by
      have : (x.val : ℤ) = 0 := by rw [hvalZ, hk0, zero_mul]
      exact_mod_cast this
    rw [← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero]
  · rintro rfl; exact eZ_zero M

/-- Orthogonality of additive characters on `ZMod M`. -/
lemma sum_eZ_mul (M : ℕ) [NeZero M] (a : ZMod M) :
    ∑ x : ZMod M, eZ M (a * x) = if a = 0 then (M : ℂ) else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp [eZ_zero, ZMod.card]
  · rw [if_neg ha]
    have he1 : eZ M a ≠ 1 := fun h => ha ((eZ_eq_one_iff a).mp h)
    have hshift : eZ M a * ∑ x : ZMod M, eZ M (a * x) = ∑ x : ZMod M, eZ M (a * x) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft (1 : ZMod M)) _ _ fun x => ?_
      change eZ M a * eZ M (a * x) = eZ M (a * (1 + x))
      rw [mul_add, mul_one, eZ_add]
    have h0 : (eZ M a - 1) * ∑ x : ZMod M, eZ M (a * x) = 0 := by linear_combination hshift
    exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr he1)

/-- Distance to nearest multiple of `M` for `a : ZMod M`. -/
def distMod (M : ℕ) [NeZero M] (a : ZMod M) : ℕ :=
  min a.val (M - a.val)

lemma distMod_pos {M : ℕ} [NeZero M] {a : ZMod M} (ha : a ≠ 0) : 0 < distMod M a := by
  unfold distMod
  have hlt : a.val < M := a.val_lt
  have hne : a.val ≠ 0 := fun h => ha (by rw [← ZMod.natCast_zmod_val a, h, Nat.cast_zero])
  omega

lemma two_mul_distMod_le {M : ℕ} [NeZero M] (a : ZMod M) : 2 * distMod M a ≤ M := by
  unfold distMod
  have hlt : a.val < M := a.val_lt
  omega

lemma norm_eZ_sub_one_ge {M : ℕ} [NeZero M] {a : ZMod M} (ha : a ≠ 0) :
    4 * (distMod M a : ℝ) / (M : ℝ) ≤ ‖eZ M a - 1‖ := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  let θ : ℝ := Real.pi * (a.val : ℝ) / (M : ℝ)
  have he : eZ M a - 1 = Complex.exp (θ * Complex.I) * (2 * Complex.I * Real.sin θ) := by
    unfold eZ eM
    rw [Complex.ofReal_sin, Complex.sin]
    have h2θ : (2 * Real.pi * Complex.I * ((a.val : ℤ) : ℂ) / (M : ℂ)) =
        (θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I := by
      dsimp only [θ]; push_cast; ring
    rw [h2θ, Complex.exp_add]
    have hI : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    have hmul : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have h1 : Complex.exp ((θ : ℂ) * Complex.I) *
        (2 * Complex.I * ((Complex.exp (-((θ : ℂ) * Complex.I)) - Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I / 2)) =
        Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) - 1 := by
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc Complex.exp ((θ : ℂ) * Complex.I) *
            (2 * Complex.I * ((Complex.exp (-((θ : ℂ) * Complex.I)) - Complex.exp ((θ : ℂ) * Complex.I)) * Complex.I / 2))
          = (Complex.I * Complex.I) * (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-((θ : ℂ) * Complex.I)) -
            Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) := by ring
        _ = (-1) * (1 - Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I)) := by rw [hI2, hmul]
        _ = _ := by ring
    simpa [mul_comm (Complex.I) (θ : ℂ)] using h1.symm
  have hnorm : ‖eZ M a - 1‖ = 2 * |Real.sin θ| := by
    rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
      Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have hdist_le : (distMod M a : ℝ) / (M : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]
    have := two_mul_distMod_le a
    exact_mod_cast (by omega : distMod M a * 2 ≤ 1 * M)
  have hsin_eq : |Real.sin θ| = Real.sin (Real.pi * (distMod M a : ℝ) / (M : ℝ)) := by
    have hlt : a.val < M := a.val_lt
    unfold distMod
    by_cases hle : a.val ≤ M - a.val
    · rw [min_eq_left hle]
      have h0 : 0 ≤ θ := by dsimp [θ]; positivity
      have hpi : θ ≤ Real.pi := by
        dsimp [θ]
        rw [div_le_iff₀ hMpos]
        have : (a.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast hlt.le
        nlinarith [Real.pi_pos]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi)
    · push Not at hle
      rw [min_eq_right hle.le]
      have hθ_eq : Real.pi * ((M - a.val : ℕ) : ℝ) / (M : ℝ) = Real.pi - θ := by
        dsimp [θ]
        rw [Nat.cast_sub hlt.le]
        field_simp [hMpos.ne']
      rw [hθ_eq, Real.sin_pi_sub]
      have h0 : 0 ≤ θ := by dsimp [θ]; positivity
      have hpi : θ ≤ Real.pi := by
        dsimp [θ]
        rw [div_le_iff₀ hMpos]
        have : (a.val : ℝ) ≤ (M : ℝ) := by exact_mod_cast hlt.le
        nlinarith [Real.pi_pos]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi)
  rw [hsin_eq]
  have hx0 : 0 ≤ Real.pi * (distMod M a : ℝ) / (M : ℝ) := by positivity
  have hx1 : Real.pi * (distMod M a : ℝ) / (M : ℝ) ≤ Real.pi / 2 := by
    have := mul_le_mul_of_nonneg_left hdist_le Real.pi_pos.le
    linarith [show Real.pi * ((distMod M a : ℝ) / (M : ℝ)) = Real.pi * (distMod M a : ℝ) / (M : ℝ) by ring]
  have hsin_lb := Real.mul_le_sin hx0 hx1
  have hsimp : 2 / Real.pi * (Real.pi * (distMod M a : ℝ) / (M : ℝ)) =
      2 * (distMod M a : ℝ) / (M : ℝ) := by
    field_simp [Real.pi_ne_zero, hMpos.ne']
  rw [hsimp] at hsin_lb
  have h4 : 4 * (distMod M a : ℝ) / (M : ℝ) = 2 * (2 * (distMod M a : ℝ) / (M : ℝ)) := by ring
  linarith

/-- Geometric series bound for an exponential sum over `Ico A B`. -/
lemma norm_sum_Ico_eM_le {M : ℕ} [NeZero M] (A B : ℕ) {a : ZMod M} (ha : a ≠ 0) :
    ‖∑ n ∈ Ico A B, eZ M (a * (n : ZMod M))‖ ≤ (M : ℝ) / (2 * (distMod M a : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast NeZero.pos M
  have hdpos : (0 : ℝ) < (distMod M a : ℝ) := by exact_mod_cast distMod_pos ha
  by_cases hAB : B ≤ A
  · rw [Finset.Ico_eq_empty (not_lt.mpr hAB), Finset.sum_empty, norm_zero]
    positivity
  · push Not at hAB
    let r : ℂ := eZ M a
    have hr1 : r ≠ 1 := fun h => ha ((eZ_eq_one_iff a).mp h)
    have hpow : ∀ n : ℕ, eZ M (a * (n : ZMod M)) = r ^ n := by
      intro n
      induction n with
      | zero => simp [eZ_zero]
      | succ k ih =>
        rw [Nat.cast_succ, mul_add, mul_one, eZ_add, ih, pow_succ]
    have hsum : ∑ n ∈ Ico A B, eZ M (a * (n : ZMod M)) =
        r ^ A * ((r ^ (B - A) - 1) / (r - 1)) := by
      have hbij : ∑ n ∈ Ico A B, r ^ n = r ^ A * ∑ k ∈ range (B - A), r ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_nbij (fun n => n - A) ?_ ?_ ?_ ?_
        · intro n hn; simp only [mem_Ico, mem_range] at hn ⊢; omega
        · intro n₁ hn₁ n₂ hn₂ h; dsimp only at h; simp only [mem_coe, mem_Ico] at hn₁ hn₂; omega
        · intro k hk; simp only [mem_coe, mem_range] at hk
          refine ⟨A + k, mem_coe.mpr (mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
        · intro n hn; simp only [mem_Ico] at hn
          rw [← pow_add, show A + (n - A) = n by omega]
      rw [Finset.sum_congr rfl (fun n _ => hpow n), hbij, geom_sum_eq hr1]
    rw [hsum, norm_mul, norm_pow, norm_eZ, one_pow, one_mul, norm_div]
    have hnum : ‖r ^ (B - A) - 1‖ ≤ 2 := by
      calc ‖r ^ (B - A) - 1‖ ≤ ‖r ^ (B - A)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [norm_pow, norm_eZ, one_pow, norm_one]
        _ = 2 := by norm_num
    have hden_pos : 0 < ‖r - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hr1)
    have hden_lb : 4 * (distMod M a : ℝ) / (M : ℝ) ≤ ‖r - 1‖ := norm_eZ_sub_one_ge ha
    calc ‖r ^ (B - A) - 1‖ / ‖r - 1‖
        ≤ 2 / (4 * (distMod M a : ℝ) / (M : ℝ)) := by
          exact (div_le_div_of_nonneg_right hnum hden_pos.le).trans
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_lb)
      _ = (M : ℝ) / (2 * (distMod M a : ℝ)) := by
          field_simp [hMpos.ne', hdpos.ne']; ring

/-! ### Complete Kloosterman Sums and Twisted Multiplicativity -/

noncomputable def kloosterman (M : ℕ) [NeZero M] (a b : ZMod M) : ℂ :=
  ∑ x ∈ (Finset.univ : Finset (ZMod M)).filter IsUnit, eZ M (a * x + b * x⁻¹)

lemma kloosterman_one (a b : ZMod 1) : kloosterman 1 a b = 1 := by
  unfold kloosterman
  have h1 : (Finset.univ : Finset (ZMod 1)).filter IsUnit = {0} := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    have hx : x = 0 := Subsingleton.elim x 0
    subst hx
    exact ⟨fun _ => rfl, fun _ => isUnit_iff_exists_inv.mpr ⟨0, Subsingleton.elim _ _⟩⟩
  rw [h1, Finset.sum_singleton]
  have : a * 0 + b * (0 : ZMod 1)⁻¹ = 0 := Subsingleton.elim _ _
  rw [this, eZ_zero]

lemma zmod_inv_eq_of_mul_eq_one {M : ℕ} [NeZero M] {x y : ZMod M} (h : x * y = 1) :
    x⁻¹ = y := by
  have hu : IsUnit x := isUnit_iff_exists_inv.mpr ⟨y, h⟩
  have hmul : x * x⁻¹ = 1 := ZMod.mul_inv_of_unit x hu
  calc x⁻¹ = 1 * x⁻¹ := (one_mul _).symm
    _ = (y * x) * x⁻¹ := by rw [mul_comm y x, h]
    _ = y * (x * x⁻¹) := mul_assoc _ _ _
    _ = y := by rw [hmul, mul_one]

/-- Twisted multiplicativity of Kloosterman sums via CRT. -/
lemma kloosterman_mul_coprime {M₁ M₂ : ℕ} [NeZero M₁] [NeZero M₂] (hcop : M₁.Coprime M₂)
    (a b : ℤ) :
    kloosterman (M₁ * M₂) (a : ZMod (M₁ * M₂)) (b : ZMod (M₁ * M₂)) =
      kloosterman M₁ ((a : ZMod M₁) * (M₂ : ZMod M₁)⁻¹) ((b : ZMod M₁) * (M₂ : ZMod M₁)⁻¹) *
      kloosterman M₂ ((a : ZMod M₂) * (M₁ : ZMod M₂)⁻¹) ((b : ZMod M₂) * (M₁ : ZMod M₂)⁻¹) := by
  haveI : NeZero (M₁ * M₂) := ⟨Nat.mul_ne_zero (NeZero.ne M₁) (NeZero.ne M₂)⟩
  let e := ZMod.chineseRemainder hcop
  have hM₁_unit : IsUnit (M₁ : ZMod M₂) := (ZMod.isUnit_iff_coprime M₁ M₂).mpr hcop
  have hM₂_unit : IsUnit (M₂ : ZMod M₁) := (ZMod.isUnit_iff_coprime M₂ M₁).mpr hcop.symm
  have hM₁_inv : (M₁ : ZMod M₂) * (M₁ : ZMod M₂)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hM₁_unit
  have hM₂_inv : (M₂ : ZMod M₁) * (M₂ : ZMod M₁)⁻¹ = 1 := ZMod.mul_inv_of_unit _ hM₂_unit
  -- For any z : ZMod (M₁ * M₂), eZ (M₁ * M₂) z = eZ M₁ (z₁ * M₂⁻¹) * eZ M₂ (z₂ * M₁⁻¹)
  have hchar : ∀ z : ZMod (M₁ * M₂),
      eZ (M₁ * M₂) z = eZ M₁ ((e z).1 * (M₂ : ZMod M₁)⁻¹) * eZ M₂ ((e z).2 * (M₁ : ZMod M₂)⁻¹) := by
    intro z
    let z₁ : ZMod M₁ := (e z).1 * (M₂ : ZMod M₁)⁻¹
    let z₂ : ZMod M₂ := (e z).2 * (M₁ : ZMod M₂)⁻¹
    have hval_mod : (z.val : ℤ) ≡ (z₁.val : ℤ) * (M₂ : ℤ) + (z₂.val : ℤ) * (M₁ : ℤ) [ZMOD ((M₁ * M₂ : ℕ) : ℤ)] := by
      rw [← ZMod.intCast_eq_intCast_iff]
      apply e.injective
      ext
      · change (e ((z.val : ℤ) : ZMod (M₁ * M₂))).1 =
            (e (((z₁.val : ℤ) * (M₂ : ℤ) + (z₂.val : ℤ) * (M₁ : ℤ) : ℤ) : ZMod (M₁ * M₂))).1
        have h1 : ((z.val : ℤ) : ZMod (M₁ * M₂)) = z := by simp
        rw [h1]
        have hmap : ∀ t : ℤ, (e (t : ZMod (M₁ * M₂))).1 = (t : ZMod M₁) := fun t => by
          have := map_intCast e t
          exact congrArg Prod.fst this
        rw [hmap]
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero,
          ZMod.natCast_zmod_val, z₁, mul_assoc, mul_comm (M₂ : ZMod M₁)⁻¹ (M₂ : ZMod M₁), hM₂_inv, mul_one]
      · change (e ((z.val : ℤ) : ZMod (M₁ * M₂))).2 =
            (e (((z₁.val : ℤ) * (M₂ : ℤ) + (z₂.val : ℤ) * (M₁ : ℤ) : ℤ) : ZMod (M₁ * M₂))).2
        have h1 : ((z.val : ℤ) : ZMod (M₁ * M₂)) = z := by simp
        rw [h1]
        have hmap : ∀ t : ℤ, (e (t : ZMod (M₁ * M₂))).2 = (t : ZMod M₂) := fun t => by
          have := map_intCast e t
          exact congrArg Prod.snd this
        rw [hmap]
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, zero_add,
          ZMod.natCast_zmod_val, z₂, mul_assoc, mul_comm (M₁ : ZMod M₂)⁻¹ (M₁ : ZMod M₂), hM₁_inv, mul_one]
    unfold eZ
    rw [eM_eq_of_modEq (NeZero.pos (M₁ * M₂)) hval_mod, eM_add]
    congr 1
    · rw [mul_comm (z₁.val : ℤ) (M₂ : ℤ)]
      have h1 : eM (M₁ * M₂) ((M₂ : ℤ) * (z₁.val : ℤ)) = eM (M₂ * M₁) ((M₂ : ℤ) * (z₁.val : ℤ)) := by
        rw [Nat.mul_comm]
      rw [h1, eM_div_mul (NeZero.pos M₂)]
    · rw [mul_comm (z₂.val : ℤ) (M₁ : ℤ), eM_div_mul (NeZero.pos M₁)]
  unfold kloosterman
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij (fun x => e x) ?_ ?_ ?_ ?_
  · intro x hx
    have hux : IsUnit x := (mem_filter.mp hx).2
    have heu : IsUnit (e x) := hux.map e.toRingHom
    rw [Prod.isUnit_iff] at heu
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, heu.1⟩, mem_filter.mpr ⟨mem_univ _, heu.2⟩⟩
  · intro x _ y _ hxy; exact e.injective hxy
  · intro p hp
    obtain ⟨hp1, hp2⟩ := mem_product.mp (mem_coe.mp hp)
    have hpu : IsUnit p := Prod.isUnit_iff.mpr ⟨(mem_filter.mp hp1).2, (mem_filter.mp hp2).2⟩
    refine ⟨e.symm p, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hpu.map e.symm.toRingHom⟩), e.apply_symm_apply p⟩
  · intro x hx
    have hux : IsUnit x := (mem_filter.mp hx).2
    have hmul1 : x * x⁻¹ = 1 := ZMod.mul_inv_of_unit x hux
    have he1 : (e x).1 * (e (x⁻¹)).1 = 1 := by
      have := congrArg Prod.fst (map_mul e x x⁻¹)
      rw [hmul1, map_one] at this
      exact this.symm
    have he2 : (e x).2 * (e (x⁻¹)).2 = 1 := by
      have := congrArg Prod.snd (map_mul e x x⁻¹)
      rw [hmul1, map_one] at this
      exact this.symm
    have hinv1 : (e (x⁻¹)).1 = (e x).1⁻¹ := (zmod_inv_eq_of_mul_eq_one he1).symm
    have hinv2 : (e (x⁻¹)).2 = (e x).2⁻¹ := (zmod_inv_eq_of_mul_eq_one he2).symm
    rw [hchar]
    have ha1 : (e (a : ZMod (M₁ * M₂))).1 = (a : ZMod M₁) := congrArg Prod.fst (map_intCast e a)
    have ha2 : (e (a : ZMod (M₁ * M₂))).2 = (a : ZMod M₂) := congrArg Prod.snd (map_intCast e a)
    have hb1 : (e (b : ZMod (M₁ * M₂))).1 = (b : ZMod M₁) := congrArg Prod.fst (map_intCast e b)
    have hb2 : (e (b : ZMod (M₁ * M₂))).2 = (b : ZMod M₂) := congrArg Prod.snd (map_intCast e b)
    simp only [map_add, map_mul, Prod.fst_add, Prod.fst_mul, Prod.snd_add, Prod.snd_mul,
      ha1, ha2, hb1, hb2, hinv1, hinv2]
    congr 2 <;> ring

/-! ### Prime Modulus: Kloosterman 1926 Fourth-Moment Bound -/

lemma kloosterman_prime_zero_left {p : ℕ} [Fact p.Prime] {b : ZMod p} (hb : b ≠ 0) :
    kloosterman p 0 b = -1 := by
  unfold kloosterman
  have hfilt : (Finset.univ : Finset (ZMod p)).filter IsUnit = Finset.univ.erase 0 := by
    ext x; simp [isUnit_iff_ne_zero]
  rw [hfilt]
  have hbij : ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, eZ p (0 * x + b * x⁻¹) =
      ∑ y ∈ (Finset.univ : Finset (ZMod p)).erase 0, eZ p (b * y) := by
    refine Finset.sum_nbij (fun x => x⁻¹) ?_ ?_ ?_ ?_
    · intro x hx; simp only [mem_erase, mem_univ, and_true] at hx ⊢; exact inv_ne_zero hx
    · intro x _ y _ h; exact inv_injective h
    · intro y hy; simp only [mem_coe, mem_erase, mem_univ, and_true] at hy
      exact ⟨y⁻¹, mem_coe.mpr (mem_erase.mpr ⟨inv_ne_zero hy, mem_univ _⟩), inv_inv y⟩
    · intro x _; simp
  rw [hbij]
  have hfull := sum_eZ_mul p b
  rw [if_neg hb, ← Finset.add_sum_erase Finset.univ (fun y => eZ p (b * y)) (mem_univ 0),
    mul_zero, eZ_zero] at hfull
  linear_combination hfull

lemma kloosterman_prime_zero_right {p : ℕ} [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    kloosterman p a 0 = -1 := by
  unfold kloosterman
  have hfilt : (Finset.univ : Finset (ZMod p)).filter IsUnit = Finset.univ.erase 0 := by
    ext x; simp [isUnit_iff_ne_zero]
  rw [hfilt]
  have hfull := sum_eZ_mul p a
  rw [if_neg ha, ← Finset.add_sum_erase Finset.univ (fun y => eZ p (a * y)) (mem_univ 0),
    mul_zero, eZ_zero] at hfull
  have hsimp : ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, eZ p (a * x + 0 * x⁻¹) =
      ∑ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, eZ p (a * x) := by
    refine Finset.sum_congr rfl fun x _ => by simp
  rw [hsimp]
  linear_combination hfull

lemma kloosterman_prime_scale {p : ℕ} [Fact p.Prime] (a b c : ZMod p) (hc : c ≠ 0) :
    kloosterman p (a * c) (b * c⁻¹) = kloosterman p a b := by
  unfold kloosterman
  have hfilt : (Finset.univ : Finset (ZMod p)).filter IsUnit = Finset.univ.erase 0 := by
    ext x; simp [isUnit_iff_ne_zero]
  rw [hfilt]
  refine Finset.sum_nbij (fun x => c * x) ?_ ?_ ?_ ?_
  · intro x hx; simp only [mem_erase, mem_univ, and_true] at hx ⊢; exact mul_ne_zero hc hx
  · intro x _ y _ h; exact mul_left_cancel₀ hc h
  · intro y hy; simp only [mem_coe, mem_erase, mem_univ, and_true] at hy
    refine ⟨c⁻¹ * y, mem_coe.mpr (mem_erase.mpr ⟨mul_ne_zero (inv_ne_zero hc) hy, mem_univ _⟩), ?_⟩
    dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  · intro x hx
    simp only [mem_erase, mem_univ, and_true] at hx
    congr 1
    rw [mul_inv, mul_comm c⁻¹ x⁻¹]
    ring

/-- Counting quadruples `(x₁, x₂, x₃, x₄) ∈ (ZMod p ×)^4` with `x₁ + x₂ = x₃ + x₄` and
`x₁⁻¹ + x₂⁻¹ = x₃⁻¹ + x₄⁻¹`. -/
lemma kloosterman_prime_quad_count (p : ℕ) [Fact p.Prime] :
    let U : Finset (ZMod p) := Finset.univ.erase 0
    (((U ×ˢ U ×ˢ U ×ˢ U).filter fun q =>
        q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧ q.1⁻¹ + q.2.1⁻¹ = q.2.2.1⁻¹ + q.2.2.2⁻¹).card : ℕ) ≤
      3 * (p - 1) ^ 2 := by
  intro U
  have hU_card : U.card = p - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card]
  let S := (U ×ˢ U ×ˢ U ×ˢ U).filter fun q =>
    q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧ q.1⁻¹ + q.2.1⁻¹ = q.2.2.1⁻¹ + q.2.2.2⁻¹
  let S₀ := S.filter fun q => q.1 + q.2.1 = 0
  let S₁ := S.filter fun q => q.1 + q.2.1 ≠ 0
  have hsplit : S.card = S₀.card + S₁.card := (Finset.card_filter_add_card_filter_not _).symm
  -- S₀: q.2.1 = -q.1 and q.2.2.2 = -q.2.2.1, so determined by (q.1, q.2.2.1) ∈ U ×ˢ U
  have hS₀ : S₀.card ≤ (p - 1) ^ 2 := by
    have hinj : Set.InjOn (fun q : ZMod p × ZMod p × ZMod p × ZMod p => (q.1, q.2.2.1)) S₀ := by
      intro q₁ hq₁ q₂ hq₂ heq
      have h1 := mem_filter.mp hq₁
      have h2 := mem_filter.mp hq₂
      have hs1 := (mem_filter.mp h1.1).2.1
      have hs2 := (mem_filter.mp h2.1).2.1
      have h10 : q₁.1 + q₁.2.1 = 0 := h1.2
      have h20 : q₂.1 + q₂.2.1 = 0 := h2.2
      obtain ⟨he1, he3⟩ := Prod.mk.inj heq
      have he2 : q₁.2.1 = q₂.2.1 := by linear_combination h10 - h20 - he1
      have he4 : q₁.2.2.2 = q₂.2.2.2 := by linear_combination h10 - hs1 - (h20 - hs2) - he3
      exact Prod.ext he1 (Prod.ext he2 (Prod.ext he3 he4))
    have himg : ∀ q ∈ S₀, (q.1, q.2.2.1) ∈ U ×ˢ U := by
      intro q hq
      have hmem := (mem_filter.mp (mem_filter.mp hq).1).1
      simp only [mem_product] at hmem ⊢
      exact ⟨hmem.1, hmem.2.2.1⟩
    calc S₀.card ≤ (U ×ˢ U).card := Finset.card_le_card_of_injOn _ himg hinj
      _ = (p - 1) ^ 2 := by rw [Finset.card_product, hU_card, sq]
  -- S₁: q.1 + q.2.1 ≠ 0 forces q.1 * q.2.1 = q.2.2.1 * q.2.2.2, hence (q.2.2.1 = q.1 ∧ q.2.2.2 = q.2.1) ∨ swapped
  have hS₁ : S₁.card ≤ 2 * (p - 1) ^ 2 := by
    let S₁a := S₁.filter fun q => q.2.2.1 = q.1
    let S₁b := S₁.filter fun q => q.2.2.1 ≠ q.1
    have hsplit1 : S₁.card = S₁a.card + S₁b.card := (Finset.card_filter_add_card_filter_not _).symm
    have hkey : ∀ q ∈ S₁, q.2.2.1 = q.1 ∨ q.2.2.1 = q.2.1 := by
      intro q hq
      obtain ⟨hqS, hne0⟩ := mem_filter.mp hq
      obtain ⟨hqU, hadd, hinv⟩ := mem_filter.mp hqS
      simp only [mem_product, U, mem_erase, mem_univ, and_true] at hqU
      obtain ⟨h1, h2, h3, h4⟩ := hqU
      have hprod : q.1 * q.2.1 = q.2.2.1 * q.2.2.2 := by
        have hmul := congrArg (fun t => t * (q.1 * q.2.1 * q.2.2.1 * q.2.2.2)) hinv
        have hl : (q.1⁻¹ + q.2.1⁻¹) * (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) =
            (q.1 + q.2.1) * (q.2.2.1 * q.2.2.2) := by
          field_simp [h1, h2, h3, h4]; ring
        have hr : (q.2.2.1⁻¹ + q.2.2.2⁻¹) * (q.1 * q.2.1 * q.2.2.1 * q.2.2.2) =
            (q.2.2.1 + q.2.2.2) * (q.1 * q.2.1) := by
          field_simp [h1, h2, h3, h4]; ring
        rw [hl, hr, ← hadd] at hmul
        exact (mul_left_cancel₀ hne0 hmul).symm
      have hfac : (q.2.2.1 - q.1) * (q.2.2.1 - q.2.1) = 0 := by
        calc (q.2.2.1 - q.1) * (q.2.2.1 - q.2.1)
            = q.2.2.1 ^ 2 - q.2.2.1 * (q.1 + q.2.1) + q.1 * q.2.1 := by ring
          _ = q.2.2.1 ^ 2 - q.2.2.1 * (q.2.2.1 + q.2.2.2) + q.2.2.1 * q.2.2.2 := by rw [hadd, hprod]
          _ = 0 := by ring
      rcases mul_eq_zero.mp hfac with h | h
      · exact Or.inl (sub_eq_zero.mp h)
      · exact Or.inr (sub_eq_zero.mp h)
    have hS₁a : S₁a.card ≤ (p - 1) ^ 2 := by
      have hinj : Set.InjOn (fun q : ZMod p × ZMod p × ZMod p × ZMod p => (q.1, q.2.1)) S₁a := by
        intro q₁ hq₁ q₂ hq₂ heq
        obtain ⟨he1, he2⟩ := Prod.mk.inj heq
        have h3a : q₁.2.2.1 = q₁.1 := (mem_filter.mp hq₁).2
        have h3b : q₂.2.2.1 = q₂.1 := (mem_filter.mp hq₂).2
        have ha1 := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq₁).1).1).2.1
        have ha2 := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq₂).1).1).2.1
        have he3 : q₁.2.2.1 = q₂.2.2.1 := by rw [h3a, h3b, he1]
        have he4 : q₁.2.2.2 = q₂.2.2.2 := by linear_combination -ha1 + ha2 + he1 + he2 - he3
        exact Prod.ext he1 (Prod.ext he2 (Prod.ext he3 he4))
      have himg : ∀ q ∈ S₁a, (q.1, q.2.1) ∈ U ×ˢ U := by
        intro q hq
        have hmem := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
        simp only [mem_product] at hmem ⊢; exact ⟨hmem.1, hmem.2.1⟩
      calc S₁a.card ≤ (U ×ˢ U).card := Finset.card_le_card_of_injOn _ himg hinj
        _ = (p - 1) ^ 2 := by rw [Finset.card_product, hU_card, sq]
    have hS₁b : S₁b.card ≤ (p - 1) ^ 2 := by
      have hinj : Set.InjOn (fun q : ZMod p × ZMod p × ZMod p × ZMod p => (q.1, q.2.1)) S₁b := by
        intro q₁ hq₁ q₂ hq₂ heq
        obtain ⟨he1, he2⟩ := Prod.mk.inj heq
        have h3a : q₁.2.2.1 = q₁.2.1 := (hkey q₁ (mem_filter.mp hq₁).1).resolve_left (mem_filter.mp hq₁).2
        have h3b : q₂.2.2.1 = q₂.2.1 := (hkey q₂ (mem_filter.mp hq₂).1).resolve_left (mem_filter.mp hq₂).2
        have ha1 := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq₁).1).1).2.1
        have ha2 := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq₂).1).1).2.1
        have he3 : q₁.2.2.1 = q₂.2.2.1 := by rw [h3a, h3b, he2]
        have he4 : q₁.2.2.2 = q₂.2.2.2 := by linear_combination -ha1 + ha2 + he1 + he2 - he3
        exact Prod.ext he1 (Prod.ext he2 (Prod.ext he3 he4))
      have himg : ∀ q ∈ S₁b, (q.1, q.2.1) ∈ U ×ˢ U := by
        intro q hq
        have hmem := (mem_filter.mp (mem_filter.mp (mem_filter.mp hq).1).1).1
        simp only [mem_product] at hmem ⊢; exact ⟨hmem.1, hmem.2.1⟩
      calc S₁b.card ≤ (U ×ˢ U).card := Finset.card_le_card_of_injOn _ himg hinj
        _ = (p - 1) ^ 2 := by rw [Finset.card_product, hU_card, sq]
    omega
  change S.card ≤ 3 * (p - 1) ^ 2
  omega

/-- Kloosterman's 1926 elementary fourth-moment bound for prime moduli. -/
lemma kloosterman_prime_bound (p : ℕ) [Fact p.Prime] (a b : ZMod p)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖kloosterman p a b‖ ≤ 2 * (p : ℝ) ^ ((3 : ℝ) / 4) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b ≠ 0 := hab.resolve_left (not_not.mpr rfl)
    rw [kloosterman_prime_zero_left hb0, norm_neg, norm_one]
    have h1 : (1 : ℝ) ≤ (p : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  · by_cases hb0 : b = 0
    · subst hb0
      rw [kloosterman_prime_zero_right ha0, norm_neg, norm_one]
      have h1 : (1 : ℝ) ≤ (p : ℝ) ^ ((3 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
      linarith
    · -- Main case: a ≠ 0 and b ≠ 0. Prove ‖K(a, b; p)‖^4 ≤ 3 * p^3 ≤ 16 * p^3.
      let U : Finset (ZMod p) := Finset.univ.erase 0
      have hU_eq : (Finset.univ : Finset (ZMod p)).filter IsUnit = U := by
        ext x; simp [U, isUnit_iff_ne_zero]
      have hU_card : U.card = p - 1 := by
        rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, ZMod.card]
      -- Step 1: Fourth moment sum identity in ℂ
      have h4_eq : (∑ u : ZMod p, ∑ v : ZMod p, ((‖kloosterman p u v‖ ^ 4 : ℝ) : ℂ)) =
          ((p : ℂ) ^ 2) * (((U ×ˢ U ×ˢ U ×ˢ U).filter fun q =>
            q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧ q.1⁻¹ + q.2.1⁻¹ = q.2.2.1⁻¹ + q.2.2.2⁻¹).card : ℂ) := by
        have hterm : ∀ u v : ZMod p, ((‖kloosterman p u v‖ ^ 4 : ℝ) : ℂ) =
            ∑ q ∈ U ×ˢ U ×ˢ U ×ˢ U,
              eZ p (u * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2)) *
              eZ p (v * (q.1⁻¹ + q.2.1⁻¹ - q.2.2.1⁻¹ - q.2.2.2⁻¹)) := by
          intro u v
          have hnorm4 : ((‖kloosterman p u v‖ ^ 4 : ℝ) : ℂ) =
              (kloosterman p u v * kloosterman p u v) *
              (star (kloosterman p u v) * star (kloosterman p u v)) := by
            have h2 : ((‖kloosterman p u v‖ ^ 2 : ℝ) : ℂ) =
                kloosterman p u v * star (kloosterman p u v) := by
              rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
            have h4 : ((‖kloosterman p u v‖ ^ 4 : ℝ) : ℂ) =
                ((‖kloosterman p u v‖ ^ 2 : ℝ) : ℂ) * ((‖kloosterman p u v‖ ^ 2 : ℝ) : ℂ) := by
              push_cast; ring
            rw [h4, h2]; ring
          rw [hnorm4]
          unfold kloosterman
          rw [hU_eq, star_sum]
          simp only [Finset.sum_product]
          rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₃ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₄ _ => ?_
          rw [← eZ_neg, ← eZ_neg, ← eZ_add, ← eZ_add, ← eZ_add, ← eZ_add]
          congr 1; ring
        simp_rw [hterm]
        trans ∑ q ∈ U ×ˢ U ×ˢ U ×ˢ U,
            (∑ u : ZMod p, eZ p (u * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2))) *
            (∑ v : ZMod p, eZ p (v * (q.1⁻¹ + q.2.1⁻¹ - q.2.2.1⁻¹ - q.2.2.2⁻¹)))
        · rw [Finset.sum_comm]
          trans ∑ v : ZMod p, ∑ q ∈ U ×ˢ U ×ˢ U ×ˢ U, ∑ u : ZMod p,
              eZ p (u * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2)) *
              eZ p (v * (q.1⁻¹ + q.2.1⁻¹ - q.2.2.1⁻¹ - q.2.2.2⁻¹))
          · exact Finset.sum_congr rfl fun v _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_mul_sum, Finset.sum_comm]
        · have heval : ∀ q ∈ U ×ˢ U ×ˢ U ×ˢ U,
              (∑ u : ZMod p, eZ p (u * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2))) *
              (∑ v : ZMod p, eZ p (v * (q.1⁻¹ + q.2.1⁻¹ - q.2.2.1⁻¹ - q.2.2.2⁻¹))) =
              if q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧ q.1⁻¹ + q.2.1⁻¹ = q.2.2.1⁻¹ + q.2.2.2⁻¹
              then (p : ℂ) ^ 2 else 0 := by
            intro q _
            have h1 : ∑ u : ZMod p, eZ p (u * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2)) =
                if q.1 + q.2.1 = q.2.2.1 + q.2.2.2 then (p : ℂ) else 0 := by
              have hcomm : ∀ u : ZMod p, u * (q.1 + q.2.1 - q.2.2.1 - q.2.2.2) =
                  (q.1 + q.2.1 - q.2.2.1 - q.2.2.2) * u := fun u => mul_comm _ _
              simp_rw [hcomm, sum_eZ_mul]
              have hiff : q.1 + q.2.1 - q.2.2.1 - q.2.2.2 = 0 ↔ q.1 + q.2.1 = q.2.2.1 + q.2.2.2 := by
                rw [sub_sub, sub_eq_zero]
              by_cases h : q.1 + q.2.1 = q.2.2.1 + q.2.2.2
              · rw [if_pos (hiff.mpr h), if_pos h]
              · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
            have h2 : ∑ v : ZMod p, eZ p (v * (q.1⁻¹ + q.2.1⁻¹ - q.2.2.1⁻¹ - q.2.2.2⁻¹)) =
                if q.1⁻¹ + q.2.1⁻¹ = q.2.2.1⁻¹ + q.2.2.2⁻¹ then (p : ℂ) else 0 := by
              have hcomm : ∀ v : ZMod p, v * (q.1⁻¹ + q.2.1⁻¹ - q.2.2.1⁻¹ - q.2.2.2⁻¹) =
                  (q.1⁻¹ + q.2.1⁻¹ - q.2.2.1⁻¹ - q.2.2.2⁻¹) * v := fun v => mul_comm _ _
              simp_rw [hcomm, sum_eZ_mul]
              have hiff : q.1⁻¹ + q.2.1⁻¹ - q.2.2.1⁻¹ - q.2.2.2⁻¹ = 0 ↔
                  q.1⁻¹ + q.2.1⁻¹ = q.2.2.1⁻¹ + q.2.2.2⁻¹ := by
                rw [sub_sub, sub_eq_zero]
              by_cases h : q.1⁻¹ + q.2.1⁻¹ = q.2.2.1⁻¹ + q.2.2.2⁻¹
              · rw [if_pos (hiff.mpr h), if_pos h]
              · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
            rw [h1, h2]
            by_cases ha1 : q.1 + q.2.1 = q.2.2.1 + q.2.2.2 <;>
              by_cases ha2 : q.1⁻¹ + q.2.1⁻¹ = q.2.2.1⁻¹ + q.2.2.2⁻¹
            · simp [ha1, ha2, sq]
            · simp [ha1, ha2]
            · simp [ha1, ha2]
            · simp [ha1, ha2]
          rw [Finset.sum_congr rfl heval, Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, nsmul_eq_mul, mul_comm]
      -- Extract real identity
      have h4_real : ∑ u : ZMod p, ∑ v : ZMod p, ‖kloosterman p u v‖ ^ 4 ≤
          (p : ℝ) ^ 2 * (3 * ((p - 1 : ℕ) : ℝ) ^ 2) := by
        have hre := congrArg Complex.re h4_eq
        simp only [Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.re_ofNat,
          Complex.natCast_re, Complex.natCast_im, Complex.im_ofNat, pow_two, mul_zero,
          sub_zero, add_zero] at hre
        have hcnt := kloosterman_prime_quad_count p
        have hcntR : (((U ×ˢ U ×ˢ U ×ˢ U).filter fun q =>
            q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧ q.1⁻¹ + q.2.1⁻¹ = q.2.2.1⁻¹ + q.2.2.2⁻¹).card : ℝ) ≤
            3 * ((p - 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hcnt
        calc ∑ u : ZMod p, ∑ v : ZMod p, ‖kloosterman p u v‖ ^ 4
            = (p : ℝ) * (p : ℝ) * (((U ×ˢ U ×ˢ U ×ˢ U).filter fun q =>
                q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧ q.1⁻¹ + q.2.1⁻¹ = q.2.2.1⁻¹ + q.2.2.2⁻¹).card : ℝ) := hre
          _ ≤ (p : ℝ) ^ 2 * (3 * ((p - 1 : ℕ) : ℝ) ^ 2) := by
              rw [sq]; exact mul_le_mul_of_nonneg_left hcntR (by positivity)
      -- Lower bound by the (p-1) orbit {(a*c, b*c⁻¹) : c ∈ U}
      have h4_lb : ((p - 1 : ℕ) : ℝ) * ‖kloosterman p a b‖ ^ 4 ≤
          ∑ u : ZMod p, ∑ v : ZMod p, ‖kloosterman p u v‖ ^ 4 := by
        have hsum_eq : ((p - 1 : ℕ) : ℝ) * ‖kloosterman p a b‖ ^ 4 =
            ∑ c ∈ U, ‖kloosterman p (a * c) (b * c⁻¹)‖ ^ 4 := by
          have hc : ∀ c ∈ U, ‖kloosterman p (a * c) (b * c⁻¹)‖ ^ 4 = ‖kloosterman p a b‖ ^ 4 := by
            intro c hc
            rw [kloosterman_prime_scale a b c (mem_erase.mp hc).1]
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, hU_card]
        rw [hsum_eq, ← Finset.sum_product']
        have hinj : Set.InjOn (fun c : ZMod p => (a * c, b * c⁻¹)) U := by
          intro c₁ _ c₂ _ heq
          exact mul_left_cancel₀ ha0 (Prod.mk.inj heq).1
        have hsum_img : ∑ c ∈ U, ‖kloosterman p (a * c) (b * c⁻¹)‖ ^ 4 =
            ∑ uv ∈ U.image (fun c : ZMod p => (a * c, b * c⁻¹)), ‖kloosterman p uv.1 uv.2‖ ^ 4 :=
          (Finset.sum_image (f := fun uv : ZMod p × ZMod p => ‖kloosterman p uv.1 uv.2‖ ^ 4) hinj).symm
        rw [hsum_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
      have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by have := hp.two_le; omega)
      have hp1_le : ((p - 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.sub_le p 1
      have hpow4 : ‖kloosterman p a b‖ ^ 4 ≤ 16 * (p : ℝ) ^ 3 := by
        have h1 : ((p - 1 : ℕ) : ℝ) * ‖kloosterman p a b‖ ^ 4 ≤
            ((p - 1 : ℕ) : ℝ) * (3 * (p : ℝ) ^ 2 * ((p - 1 : ℕ) : ℝ)) := by
          linarith [h4_lb, h4_real]
        have h2 : ‖kloosterman p a b‖ ^ 4 ≤ 3 * (p : ℝ) ^ 2 * ((p - 1 : ℕ) : ℝ) :=
          le_of_mul_le_mul_left h1 hp1_pos
        nlinarith [sq_nonneg (p : ℝ)]
      -- Take 4th root
      have hrhs_eq : (2 * (p : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 = 16 * (p : ℝ) ^ 3 := by
        rw [mul_pow, ← Real.rpow_natCast ((p : ℝ) ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hp_pos.le]
        norm_num
      have hnn : 0 ≤ 2 * (p : ℝ) ^ ((3 : ℝ) / 4) := by positivity
      by_contra hlt
      push Not at hlt
      have hgt4 : (2 * (p : ℝ) ^ ((3 : ℝ) / 4)) ^ 4 < ‖kloosterman p a b‖ ^ 4 :=
        pow_lt_pow_left₀ hlt hnn (by norm_num)
      linarith

/-! ### Prime-Power Modulus: `p ^ k` via Reduction and `r = k / 2` Linearization -/

lemma kloosterman_prime_pow_pull {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (a b : ℤ) :
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    haveI : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
    kloosterman (p ^ k) (((p : ℤ) * a : ℤ) : ZMod (p ^ k)) (((p : ℤ) * b : ℤ) : ZMod (p ^ k)) =
      (p : ℂ) * kloosterman (p ^ (k - 1)) (a : ZMod (p ^ (k - 1))) (b : ZMod (p ^ (k - 1))) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  haveI : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
  have hpk_eq : p ^ k = p * p ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  -- Parameterize units mod p^k by (y ∈ units mod p^(k-1), t ∈ range p) via x = y.val + p^(k-1) * t
  let U1 := (Finset.univ : Finset (ZMod (p ^ (k - 1)))).filter IsUnit
  let Uk := (Finset.univ : Finset (ZMod (p ^ k))).filter IsUnit
  unfold kloosterman
  rw [Finset.mul_sum]
  have hcast_sum : ∀ y ∈ U1,
      (p : ℂ) * eZ (p ^ (k - 1)) ((a : ZMod (p ^ (k - 1))) * y + (b : ZMod (p ^ (k - 1))) * y⁻¹) =
      ∑ t ∈ range p, eZ (p ^ k)
        ((((p : ℤ) * a : ℤ) : ZMod (p ^ k)) * ((y.val + p ^ (k - 1) * t : ℕ) : ZMod (p ^ k)) +
         (((p : ℤ) * b : ℤ) : ZMod (p ^ k)) * ((y.val + p ^ (k - 1) * t : ℕ) : ZMod (p ^ k))⁻¹) := by
    intro y hy
    have huy : IsUnit y := (mem_filter.mp hy).2
    have hcop_y : y.val.Coprime (p ^ (k - 1)) :=
      (ZMod.isUnit_iff_coprime y.val (p ^ (k - 1))).mp (by rwa [ZMod.natCast_zmod_val])
    have hp_ndvd_y : ¬ p ∣ y.val := by
      intro hd
      have hd' : p ∣ p ^ (k - 1) := dvd_pow_self p (by omega)
      exact hp.not_dvd_one (hcop_y.gcd_eq_one ▸ Nat.dvd_gcd hd hd')
    have hterm_eq : ∀ t ∈ range p,
        eZ (p ^ k)
          ((((p : ℤ) * a : ℤ) : ZMod (p ^ k)) * ((y.val + p ^ (k - 1) * t : ℕ) : ZMod (p ^ k)) +
           (((p : ℤ) * b : ℤ) : ZMod (p ^ k)) * ((y.val + p ^ (k - 1) * t : ℕ) : ZMod (p ^ k))⁻¹) =
        eZ (p ^ (k - 1)) ((a : ZMod (p ^ (k - 1))) * y + (b : ZMod (p ^ (k - 1))) * y⁻¹) := by
      intro t _
      let x : ZMod (p ^ k) := ((y.val + p ^ (k - 1) * t : ℕ) : ZMod (p ^ k))
      have hcop_x : (y.val + p ^ (k - 1) * t).Coprime (p ^ k) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hd
        have hd2 : p ∣ p ^ (k - 1) * t := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) t
        exact hp_ndvd_y ((Nat.dvd_add_left hd2).mp hd)
      have hux : IsUnit x := (ZMod.isUnit_iff_coprime _ _).mpr hcop_x
      have hx_inv_mul : x * x⁻¹ = 1 := ZMod.mul_inv_of_unit x hux
      -- Show x.val ≡ y.val [MOD p^(k-1)] and x⁻¹.val ≡ y⁻¹.val [MOD p^(k-1)]
      have hdvd_k1 : p ^ (k - 1) ∣ p ^ k := ⟨p, by rw [hpk_eq, mul_comm]⟩
      let proj : ZMod (p ^ k) →+* ZMod (p ^ (k - 1)) := ZMod.castHom hdvd_k1 (ZMod (p ^ (k - 1)))
      have hpx : proj x = y := by
        dsimp only [x, proj]
        rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
          ZMod.natCast_zmod_val]
      have hpx_inv : proj (x⁻¹) = y⁻¹ := by
        have h1 := congrArg proj hx_inv_mul
        rw [map_mul, map_one, hpx] at h1
        exact (zmod_inv_eq_of_mul_eq_one h1).symm
      have hx_mod : (x.val : ℤ) ≡ (y.val : ℤ) [ZMOD ((p ^ (k - 1) : ℕ) : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        have h1 : proj ((x.val : ℕ) : ZMod (p ^ k)) = ((x.val : ℕ) : ZMod (p ^ (k - 1))) := map_natCast proj _
        rw [ZMod.natCast_zmod_val, hpx] at h1
        simpa [ZMod.natCast_zmod_val] using h1.symm
      have hxi_mod : ((x⁻¹).val : ℤ) ≡ ((y⁻¹).val : ℤ) [ZMOD ((p ^ (k - 1) : ℕ) : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        have h1 : proj (((x⁻¹).val : ℕ) : ZMod (p ^ k)) = (((x⁻¹).val : ℕ) : ZMod (p ^ (k - 1))) := map_natCast proj _
        rw [ZMod.natCast_zmod_val, hpx_inv] at h1
        simpa [ZMod.natCast_zmod_val] using h1.symm
      -- Rewrite LHS using eM
      have hlhs : eZ (p ^ k) ((((p : ℤ) * a : ℤ) : ZMod (p ^ k)) * x + (((p : ℤ) * b : ℤ) : ZMod (p ^ k)) * x⁻¹) =
          eM (p ^ k) ((p : ℤ) * (a * (x.val : ℤ) + b * ((x⁻¹).val : ℤ))) := by
        have hcast : ((((p : ℤ) * a : ℤ) : ZMod (p ^ k)) * x + (((p : ℤ) * b : ℤ) : ZMod (p ^ k)) * x⁻¹) =
            (((p : ℤ) * (a * (x.val : ℤ) + b * ((x⁻¹).val : ℤ)) : ℤ) : ZMod (p ^ k)) := by
          push_cast; simp only [ZMod.natCast_zmod_val]; ring
        rw [hcast, eM_of_intCast]
      have hrhs : eZ (p ^ (k - 1)) ((a : ZMod (p ^ (k - 1))) * y + (b : ZMod (p ^ (k - 1))) * y⁻¹) =
          eM (p ^ (k - 1)) (a * (y.val : ℤ) + b * ((y⁻¹).val : ℤ)) := by
        have hcast : ((a : ZMod (p ^ (k - 1))) * y + (b : ZMod (p ^ (k - 1))) * y⁻¹) =
            ((a * (y.val : ℤ) + b * ((y⁻¹).val : ℤ) : ℤ) : ZMod (p ^ (k - 1))) := by
          push_cast; simp only [ZMod.natCast_zmod_val]
        rw [hcast, eM_of_intCast]
      have heM_eq : eM (p ^ k) ((p : ℤ) * (a * (x.val : ℤ) + b * ((x⁻¹).val : ℤ))) =
          eM (p ^ (k - 1)) (a * (x.val : ℤ) + b * ((x⁻¹).val : ℤ)) := by
        have h1 : eM (p ^ k) ((p : ℤ) * (a * (x.val : ℤ) + b * ((x⁻¹).val : ℤ))) =
            eM (p * p ^ (k - 1)) ((p : ℤ) * (a * (x.val : ℤ) + b * ((x⁻¹).val : ℤ))) :=
          congrArg (fun M => eM M _) hpk_eq
        rw [h1, eM_div_mul hp.pos]
      rw [hlhs, hrhs, heM_eq]
      apply eM_eq_of_modEq (pow_pos hp.pos _)
      exact (hx_mod.mul_left a).add (hxi_mod.mul_left b)
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [Finset.sum_congr rfl hcast_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun q : ZMod (p ^ (k - 1)) × ℕ => ((q.1.val + p ^ (k - 1) * q.2 : ℕ) : ZMod (p ^ k)))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro q hq
    obtain ⟨hq1, hq2⟩ := mem_product.mp hq
    have hq1_u : IsUnit q.1 := (mem_filter.mp hq1).2
    have hcop_y : q.1.val.Coprime (p ^ (k - 1)) :=
      (ZMod.isUnit_iff_coprime q.1.val (p ^ (k - 1))).mp (by rwa [ZMod.natCast_zmod_val])
    have hp_ndvd_y : ¬ p ∣ q.1.val := by
      intro hd
      exact hp.not_dvd_one (hcop_y.gcd_eq_one ▸ Nat.dvd_gcd hd (dvd_pow_self p (by omega)))
    have hcop_x : (q.1.val + p ^ (k - 1) * q.2).Coprime (p ^ k) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd
      exact hp_ndvd_y ((Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) q.2)).mp hd)
    exact mem_filter.mpr ⟨mem_univ _, (ZMod.isUnit_iff_coprime _ _).mpr hcop_x⟩
  · intro q₁ hq₁ q₂ hq₂ heq
    obtain ⟨h1a, h1b⟩ := mem_product.mp (mem_coe.mp hq₁)
    obtain ⟨h2a, h2b⟩ := mem_product.mp (mem_coe.mp hq₂)
    have hlt1 : q₁.1.val + p ^ (k - 1) * q₁.2 < p ^ k := by
      have hy := q₁.1.val_lt; have ht := mem_range.mp h1b
      rw [hpk_eq]; nlinarith
    have hlt2 : q₂.1.val + p ^ (k - 1) * q₂.2 < p ^ k := by
      have hy := q₂.1.val_lt; have ht := mem_range.mp h2b
      rw [hpk_eq]; nlinarith
    have hnat : q₁.1.val + p ^ (k - 1) * q₁.2 = q₂.1.val + p ^ (k - 1) * q₂.2 := by
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
      exact hv
    have hy1 := q₁.1.val_lt; have hy2 := q₂.1.val_lt
    have hq_eq : q₁.2 = q₂.2 := by
      have hdiv := congrArg (· / p ^ (k - 1)) hnat
      have hpos : 0 < p ^ (k - 1) := pow_pos hp.pos _
      rw [Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos,
        Nat.div_eq_of_lt hy1, Nat.div_eq_of_lt hy2] at hdiv
      omega
    have hy_val : q₁.1.val = q₂.1.val := by nlinarith
    have hy_eq : q₁.1 = q₂.1 := by
      rw [← ZMod.natCast_zmod_val q₁.1, ← ZMod.natCast_zmod_val q₂.1, hy_val]
    exact Prod.ext hy_eq hq_eq
  · intro x hx
    have hux : IsUnit x := (mem_filter.mp (mem_coe.mp hx)).2
    have hcop_x : x.val.Coprime (p ^ k) :=
      (ZMod.isUnit_iff_coprime x.val (p ^ k)).mp (by rwa [ZMod.natCast_zmod_val])
    let y : ZMod (p ^ (k - 1)) := (x.val : ZMod (p ^ (k - 1)))
    let t : ℕ := x.val / p ^ (k - 1)
    have hcop_y : x.val.Coprime (p ^ (k - 1)) := hcop_x.of_dvd_right ⟨p, by rw [hpk_eq, mul_comm]⟩
    have huy : IsUnit y := (ZMod.isUnit_iff_coprime _ _).mpr hcop_y
    have ht_lt : t < p := by
      dsimp only [t]
      rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _)]
      have h1 : p * p ^ (k - 1) = p ^ k := hpk_eq.symm
      rw [h1]; exact x.val_lt
    refine ⟨(y, t), mem_coe.mpr (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, huy⟩, mem_range.mpr ht_lt⟩), ?_⟩
    dsimp only
    have hy_val : y.val = x.val % p ^ (k - 1) := ZMod.val_natCast (n := p ^ (k - 1)) x.val
    have hrec : y.val + p ^ (k - 1) * t = x.val := by
      rw [hy_val]; dsimp only [t]; exact (Nat.mod_add_div x.val (p ^ (k - 1)))
    rw [hrec, ZMod.natCast_zmod_val]

/-- Count solutions to `a * y^2 ≡ b [MOD p^r]` with `p ∤ y` in `range (p^r)`: ≤ 2 (odd p) or ≤ 4 (p=2). -/
lemma sq_mod_prime_pow_card_le {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) (a b : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) :
    (((range (p ^ r)).filter fun y => ¬ p ∣ y ∧ (p ^ r : ℤ) ∣ a * (y : ℤ) ^ 2 - b).card : ℕ) ≤
      if p = 2 then 4 else 2 := by
  let S := (range (p ^ r)).filter fun y => ¬ p ∣ y ∧ (p ^ r : ℤ) ∣ a * (y : ℤ) ^ 2 - b
  by_cases hne : S.Nonempty
  · obtain ⟨y₀, hy₀⟩ := hne
    obtain ⟨hy₀_lt, hy₀_ndvd, hy₀_sol⟩ := mem_filter.mp hy₀
    have hpr_pos : 0 < p ^ r := pow_pos hp.pos r
    have hsq_dvd : ∀ y ∈ S, (p ^ r : ℤ) ∣ ((y : ℤ) - (y₀ : ℤ)) * ((y : ℤ) + (y₀ : ℤ)) := by
      intro y hy
      have hy_sol := (mem_filter.mp hy).2.2
      have hdiff : ((p : ℤ) ^ r) ∣ a * ((y : ℤ) ^ 2 - (y₀ : ℤ) ^ 2) := by
        have h1 := dvd_sub hy_sol hy₀_sol
        have heq : a * (y : ℤ) ^ 2 - b - (a * (y₀ : ℤ) ^ 2 - b) = a * ((y : ℤ) ^ 2 - (y₀ : ℤ) ^ 2) := by ring
        rwa [heq] at h1
      have hcop : IsCoprime ((p : ℤ) ^ r) a := by
        rw [Int.isCoprime_iff_gcd_eq_one]
        have h1 : Nat.Coprime (p ^ r) a.natAbs := by
          apply Nat.Coprime.pow_left
          rw [hp.coprime_iff_not_dvd]
          intro hd; exact ha (Int.natCast_dvd.mpr hd)
        simpa [Int.gcd_def] using h1.gcd_eq_one
      have h2 := hcop.dvd_of_dvd_mul_left hdiff
      have heq2 : (y : ℤ) ^ 2 - (y₀ : ℤ) ^ 2 = ((y : ℤ) - (y₀ : ℤ)) * ((y : ℤ) + (y₀ : ℤ)) := by ring
      rwa [heq2] at h2
    by_cases hp2 : p = 2
    · subst hp2
      rw [if_pos rfl]
      -- For p = 2: at most 4 elements in range (2^r): every y ∈ S satisfies 2^(r-1) ∣ (y - y₀) or 2^(r-1) ∣ (y + y₀)
      let T : Finset ℕ :=
        {y₀ % 2 ^ (r - 1), y₀ % 2 ^ (r - 1) + 2 ^ (r - 1),
         (2 ^ r - y₀) % 2 ^ (r - 1), (2 ^ r - y₀) % 2 ^ (r - 1) + 2 ^ (r - 1)}
      have hsub : S ⊆ T := by
        intro y hy
        obtain ⟨hy_lt, hy_ndvd, _⟩ := mem_filter.mp hy
        have hylt : y < 2 ^ r := mem_range.mp hy_lt
        have hy0lt : y₀ < 2 ^ r := mem_range.mp hy₀_lt
        have hmul := hsq_dvd y hy
        have h2r : (2 : ℤ) ^ r = 2 * (2 : ℤ) ^ (r - 1) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
        have hodd_y : y % 2 = 1 := by omega
        have hodd_y0 : y₀ % 2 = 1 := by omega
        -- One of y - y₀ and y + y₀ is not divisible by 4
        have hnot4 : ¬ ((4 : ℤ) ∣ (y : ℤ) - (y₀ : ℤ) ∧ (4 : ℤ) ∣ (y : ℤ) + (y₀ : ℤ)) := by
          rintro ⟨h1, h2⟩
          have h3 := dvd_add h1 h2
          have heq : (y : ℤ) - (y₀ : ℤ) + ((y : ℤ) + (y₀ : ℤ)) = 2 * (y : ℤ) := by ring
          rw [heq] at h3
          obtain ⟨k, hk⟩ := h3
          omega
        have hor : ((2 : ℤ) ^ (r - 1)) ∣ (y : ℤ) - (y₀ : ℤ) ∨
            ((2 : ℤ) ^ (r - 1)) ∣ (y : ℤ) + (y₀ : ℤ) := by
          by_cases hr1 : r = 1
          · subst hr1; left; simp
          · have hsub_ev : (2 : ℤ) ∣ (y : ℤ) - (y₀ : ℤ) := by omega
            have hadd_ev : (2 : ℤ) ∣ (y : ℤ) + (y₀ : ℤ) := by omega
            by_cases h4a : (4 : ℤ) ∣ (y : ℤ) - (y₀ : ℤ)
            · left
              have h4b : ¬ (4 : ℤ) ∣ (y : ℤ) + (y₀ : ℤ) := fun h => hnot4 ⟨h4a, h⟩
              obtain ⟨m, hm⟩ := hadd_ev
              have hm_odd : ¬ (2 : ℤ) ∣ m := fun ⟨t, ht⟩ => h4b ⟨t, by linarith⟩
              have hcop2 : IsCoprime ((2 : ℤ) ^ (r - 1)) m := by
                rw [Int.isCoprime_iff_gcd_eq_one]
                have h1 : Nat.Coprime (2 ^ (r - 1)) m.natAbs := by
                  apply Nat.Coprime.pow_left
                  rw [Nat.prime_two.coprime_iff_not_dvd]
                  intro hd; exact hm_odd (Int.natCast_dvd.mpr hd)
                simpa [Int.gcd_def] using h1.gcd_eq_one
              have hmul' : (2 : ℤ) ^ (r - 1) ∣ ((y : ℤ) - (y₀ : ℤ)) * m := by
                have hmul0 : (2 : ℤ) ^ r ∣ ((y : ℤ) - (y₀ : ℤ)) * ((y : ℤ) + (y₀ : ℤ)) := hmul
                rw [h2r, hm] at hmul0
                have heq : ((y : ℤ) - (y₀ : ℤ)) * (2 * m) = 2 * (((y : ℤ) - (y₀ : ℤ)) * m) := by ring
                rw [heq] at hmul0
                exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hmul0
              exact hcop2.dvd_of_dvd_mul_right hmul'
            · right
              obtain ⟨m, hm⟩ := hsub_ev
              have hm_odd : ¬ (2 : ℤ) ∣ m := fun ⟨t, ht⟩ => h4a ⟨t, by linarith⟩
              have hcop2 : IsCoprime ((2 : ℤ) ^ (r - 1)) m := by
                rw [Int.isCoprime_iff_gcd_eq_one]
                have h1 : Nat.Coprime (2 ^ (r - 1)) m.natAbs := by
                  apply Nat.Coprime.pow_left
                  rw [Nat.prime_two.coprime_iff_not_dvd]
                  intro hd; exact hm_odd (Int.natCast_dvd.mpr hd)
                simpa [Int.gcd_def] using h1.gcd_eq_one
              have hmul' : (2 : ℤ) ^ (r - 1) ∣ m * ((y : ℤ) + (y₀ : ℤ)) := by
                have hmul0 : (2 : ℤ) ^ r ∣ ((y : ℤ) - (y₀ : ℤ)) * ((y : ℤ) + (y₀ : ℤ)) := hmul
                rw [h2r, hm] at hmul0
                have heq : 2 * m * ((y : ℤ) + (y₀ : ℤ)) = 2 * (m * ((y : ℤ) + (y₀ : ℤ))) := by ring
                rw [heq] at hmul0
                exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℤ) ≠ 0)).mp hmul0
              exact hcop2.dvd_of_dvd_mul_left hmul'
        have h2r_nat : 2 ^ r = 2 * 2 ^ (r - 1) := by
          conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
        have hq_le : y / 2 ^ (r - 1) ≤ 1 :=
          Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (pow_pos (by norm_num : 0 < 2) (r - 1))).mpr
            (by rw [← h2r_nat]; exact hylt))
        have hy_decomp : y = y % 2 ^ (r - 1) ∨ y = y % 2 ^ (r - 1) + 2 ^ (r - 1) := by
          have h := (Nat.mod_add_div y (2 ^ (r - 1))).symm
          rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_le with hq | hq
          · rw [hq, mul_zero, add_zero] at h; exact Or.inl h
          · rw [hq, mul_one] at h; exact Or.inr h
        rcases hor with hd | hd
        · have hmod : y % 2 ^ (r - 1) = y₀ % 2 ^ (r - 1) := by
            have h1 : (y₀ : ℤ) ≡ (y : ℤ) [ZMOD ((2 ^ (r - 1) : ℕ) : ℤ)] := by
              rw [Int.modEq_iff_dvd]; simpa using hd
            exact (Int.natCast_modEq_iff.mp h1.symm)
          rcases hy_decomp with h | h <;> rw [hmod] at h <;> simp [T, h]
        · have hmod : y % 2 ^ (r - 1) = (2 ^ r - y₀) % 2 ^ (r - 1) := by
            have h1 : (y : ℤ) ≡ ((2 ^ r - y₀ : ℕ) : ℤ) [ZMOD ((2 ^ (r - 1) : ℕ) : ℤ)] := by
              rw [Nat.cast_sub hy0lt.le, Int.modEq_iff_dvd]
              have h2d : ((2 ^ (r - 1) : ℕ) : ℤ) ∣ ((2 ^ r : ℕ) : ℤ) := by
                push_cast; rw [h2r]; exact dvd_mul_left _ _
              have hd' : ((2 ^ (r - 1) : ℕ) : ℤ) ∣ (y : ℤ) + (y₀ : ℤ) := by simpa using hd
              have hsub := dvd_sub h2d hd'
              have heq : ((2 ^ r : ℕ) : ℤ) - ((y : ℤ) + (y₀ : ℤ)) = ((2 ^ r : ℕ) : ℤ) - (y₀ : ℤ) - (y : ℤ) := by ring
              rwa [heq] at hsub
            exact Int.natCast_modEq_iff.mp h1
          rcases hy_decomp with h | h <;> rw [hmod] at h <;> simp [T, h]
      calc S.card ≤ T.card := Finset.card_le_card hsub
        _ ≤ 4 := by
          dsimp only [T]
          refine (Finset.card_insert_le _ _).trans ?_
          have h1 := Finset.card_insert_le (y₀ % 2 ^ (r - 1) + 2 ^ (r - 1))
            {(2 ^ r - y₀) % 2 ^ (r - 1), (2 ^ r - y₀) % 2 ^ (r - 1) + 2 ^ (r - 1)}
          have h2 := Finset.card_insert_le ((2 ^ r - y₀) % 2 ^ (r - 1))
            {(2 ^ r - y₀) % 2 ^ (r - 1) + 2 ^ (r - 1)}
          simp only [Finset.card_singleton] at h2
          omega
    · rw [if_neg hp2]
      have hp_odd : ¬ p ∣ 2 := by
        intro hd; have := Nat.le_of_dvd (by norm_num) hd; have := hp.two_le; omega
      let T : Finset ℕ := {y₀, p ^ r - y₀}
      have hsub : S ⊆ T := by
        intro y hy
        obtain ⟨hy_lt, _, _⟩ := mem_filter.mp hy
        have hylt : y < p ^ r := mem_range.mp hy_lt
        have hy0lt : y₀ < p ^ r := mem_range.mp hy₀_lt
        have hmul := hsq_dvd y hy
        have hnot_both : ¬ ((p : ℤ) ∣ (y : ℤ) - (y₀ : ℤ) ∧ (p : ℤ) ∣ (y : ℤ) + (y₀ : ℤ)) := by
          rintro ⟨h1, h2⟩
          have h3 : (p : ℤ) ∣ 2 * (y₀ : ℤ) := by
            have hsub := dvd_sub h2 h1
            have heq : (y : ℤ) + (y₀ : ℤ) - ((y : ℤ) - (y₀ : ℤ)) = 2 * (y₀ : ℤ) := by ring
            rwa [heq] at hsub
          have hnat : p ∣ 2 * y₀ := Int.natCast_dvd_natCast.mp h3
          rcases hp.dvd_mul.mp hnat with h | h
          · exact hp_odd h
          · exact hy₀_ndvd h
        have hor : (p ^ r : ℤ) ∣ (y : ℤ) - (y₀ : ℤ) ∨ (p ^ r : ℤ) ∣ (y : ℤ) + (y₀ : ℤ) := by
          by_cases hpa : (p : ℤ) ∣ (y : ℤ) - (y₀ : ℤ)
          · left
            have hpb : ¬ (p : ℤ) ∣ (y : ℤ) + (y₀ : ℤ) := fun h => hnot_both ⟨hpa, h⟩
            have hcop : IsCoprime (p ^ r : ℤ) ((y : ℤ) + (y₀ : ℤ)) := by
              rw [Int.isCoprime_iff_gcd_eq_one]
              have h1 : Nat.Coprime (p ^ r) ((y : ℤ) + (y₀ : ℤ)).natAbs := by
                apply Nat.Coprime.pow_left
                rw [hp.coprime_iff_not_dvd]
                intro hd; exact hpb (Int.natCast_dvd.mpr hd)
              simpa [Int.gcd_def] using h1.gcd_eq_one
            exact hcop.dvd_of_dvd_mul_right hmul
          · right
            have hcop : IsCoprime (p ^ r : ℤ) ((y : ℤ) - (y₀ : ℤ)) := by
              rw [Int.isCoprime_iff_gcd_eq_one]
              have h1 : Nat.Coprime (p ^ r) ((y : ℤ) - (y₀ : ℤ)).natAbs := by
                apply Nat.Coprime.pow_left
                rw [hp.coprime_iff_not_dvd]
                intro hd; exact hpa (Int.natCast_dvd.mpr hd)
              simpa [Int.gcd_def] using h1.gcd_eq_one
            exact hcop.dvd_of_dvd_mul_left hmul
        have hyltZ : (y : ℤ) < (p : ℤ) ^ r := by exact_mod_cast hylt
        have hy0ltZ : (y₀ : ℤ) < (p : ℤ) ^ r := by exact_mod_cast hy0lt
        rcases hor with hd | hd
        · have hy_eq : y = y₀ := by
            obtain ⟨k, hk⟩ := hd
            have hprZ : (0 : ℤ) < (p : ℤ) ^ r := by exact_mod_cast hpr_pos
            have hk0 : k = 0 := by nlinarith
            have hsub0 : (y : ℤ) - (y₀ : ℤ) = 0 := by rw [hk, hk0, mul_zero]
            omega
          simp [T, hy_eq]
        · have hy_eq : y = p ^ r - y₀ := by
            obtain ⟨k, hk⟩ := hd
            have hy_pos : 0 < y := Nat.pos_of_ne_zero fun h0 => (mem_filter.mp hy).2.1 (by rw [h0]; exact dvd_zero p)
            have hy0_pos : 0 < y₀ := Nat.pos_of_ne_zero fun h0 => hy₀_ndvd (by rw [h0]; exact dvd_zero p)
            have hprZ : (0 : ℤ) < (p : ℤ) ^ r := by exact_mod_cast hpr_pos
            have hk1 : k = 1 := by nlinarith
            have hsum_eq : (y : ℤ) + (y₀ : ℤ) = ((p ^ r : ℕ) : ℤ) := by rw [hk, hk1, mul_one]; push_cast; rfl
            have hsum_nat : y + y₀ = p ^ r := by exact_mod_cast hsum_eq
            omega
          simp [T, hy_eq]
      calc S.card ≤ T.card := Finset.card_le_card hsub
        _ ≤ 2 := by
          dsimp only [T]
          exact (Finset.card_insert_le _ _).trans (by simp)
  · change S.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

/-- Prime-power Kloosterman bound when `¬ (p ∣ a ∧ p ∣ b)` and `k ≥ 2`, via `r = k / 2` linearization. -/
lemma kloosterman_prime_pow_coprime_bound {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) (a b : ℤ)
    (hcop : ¬ ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b)) :
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    ‖kloosterman (p ^ k) (a : ZMod (p ^ k)) (b : ZMod (p ^ k))‖ ≤
      ((if p = 2 then 4 else 2 : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  let r : ℕ := k / 2
  have hr1 : 1 ≤ r := by omega
  have hkr : r ≤ k - r := by omega
  have h2kr : k ≤ 2 * (k - r) := by omega
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero r hp.ne_zero⟩
  haveI : NeZero (p ^ (k - r)) := ⟨pow_ne_zero (k - r) hp.ne_zero⟩
  let Y := (range (p ^ (k - r))).filter (fun y => ¬ p ∣ y)
  let Uk := (Finset.univ : Finset (ZMod (p ^ k))).filter IsUnit
  -- Bijection (y, z) ∈ Y ×ˢ range (p^r) ↔ x = y + p^(k-r) * z ∈ Uk
  have hdecomp : kloosterman (p ^ k) (a : ZMod (p ^ k)) (b : ZMod (p ^ k)) =
      ∑ y ∈ Y, ∑ z ∈ range (p ^ r),
        eZ (p ^ k) ((a : ZMod (p ^ k)) * ((y + p ^ (k - r) * z : ℕ) : ZMod (p ^ k)) +
          (b : ZMod (p ^ k)) * ((y + p ^ (k - r) * z : ℕ) : ZMod (p ^ k))⁻¹) := by
    unfold kloosterman
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_nbij (fun q : ℕ × ℕ => ((q.1 + p ^ (k - r) * q.2 : ℕ) : ZMod (p ^ k)))
      ?_ ?_ ?_ (fun _ _ => rfl)
    · intro q hq
      obtain ⟨hq1, _⟩ := mem_product.mp hq
      have hndvd : ¬ p ∣ q.1 := (mem_filter.mp hq1).2
      have hcop_x : (q.1 + p ^ (k - r) * q.2).Coprime (p ^ k) := by
        apply Nat.Coprime.pow_right
        rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
        intro hd
        exact hndvd ((Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) q.2)).mp hd)
      exact mem_filter.mpr ⟨mem_univ _, (ZMod.isUnit_iff_coprime _ _).mpr hcop_x⟩
    · intro q₁ hq₁ q₂ hq₂ heq
      obtain ⟨h1a, h1b⟩ := mem_product.mp (mem_coe.mp hq₁)
      obtain ⟨h2a, h2b⟩ := mem_product.mp (mem_coe.mp hq₂)
      have hpk_fac : p ^ (k - r) * p ^ r = p ^ k := by rw [← pow_add, show k - r + r = k by omega]
      have hlt1 : q₁.1 + p ^ (k - r) * q₁.2 < p ^ k := by
        have hy := mem_range.mp (mem_filter.mp h1a).1; have hz := mem_range.mp h1b
        rw [← hpk_fac]; nlinarith
      have hlt2 : q₂.1 + p ^ (k - r) * q₂.2 < p ^ k := by
        have hy := mem_range.mp (mem_filter.mp h2a).1; have hz := mem_range.mp h2b
        rw [← hpk_fac]; nlinarith
      have hnat : q₁.1 + p ^ (k - r) * q₁.2 = q₂.1 + p ^ (k - r) * q₂.2 := by
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
        exact hv
      have hy1 := mem_range.mp (mem_filter.mp h1a).1
      have hy2 := mem_range.mp (mem_filter.mp h2a).1
      have hz_eq : q₁.2 = q₂.2 := by
        have hdiv := congrArg (· / p ^ (k - r)) hnat
        have hpos : 0 < p ^ (k - r) := pow_pos hp.pos _
        rw [Nat.add_mul_div_left _ _ hpos, Nat.add_mul_div_left _ _ hpos,
          Nat.div_eq_of_lt hy1, Nat.div_eq_of_lt hy2] at hdiv
        omega
      exact Prod.ext (by nlinarith) hz_eq
    · intro x hx
      have hux : IsUnit x := (mem_filter.mp (mem_coe.mp hx)).2
      have hcop_x : x.val.Coprime (p ^ k) :=
        (ZMod.isUnit_iff_coprime x.val (p ^ k)).mp (by rwa [ZMod.natCast_zmod_val])
      let y := x.val % p ^ (k - r)
      let z := x.val / p ^ (k - r)
      have hpk_fac : p ^ (k - r) * p ^ r = p ^ k := by rw [← pow_add, show k - r + r = k by omega]
      have hy_lt : y < p ^ (k - r) := Nat.mod_lt _ (pow_pos hp.pos _)
      have hz_lt : z < p ^ r := by
        dsimp only [z]
        rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos _), mul_comm, hpk_fac]
        exact x.val_lt
      have hy_ndvd : ¬ p ∣ y := by
        intro hd
        have hd_x : p ∣ x.val := by
          have h := Nat.mod_add_div x.val (p ^ (k - r))
          rw [← h]
          exact dvd_add hd (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) z)
        exact hp.not_dvd_one (hcop_x.gcd_eq_one ▸ Nat.dvd_gcd hd_x (dvd_pow_self p (by omega)))
      refine ⟨(y, z), mem_coe.mpr (mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hy_lt, hy_ndvd⟩,
        mem_range.mpr hz_lt⟩), ?_⟩
      dsimp only [y, z]
      rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
  -- Evaluate the inner sum over z ∈ range (p^r) for each y ∈ Y
  have hinner : ∀ y ∈ Y,
      ∑ z ∈ range (p ^ r),
        eZ (p ^ k) ((a : ZMod (p ^ k)) * ((y + p ^ (k - r) * z : ℕ) : ZMod (p ^ k)) +
          (b : ZMod (p ^ k)) * ((y + p ^ (k - r) * z : ℕ) : ZMod (p ^ k))⁻¹) =
      if (p ^ r : ℤ) ∣ a * (y : ℤ) ^ 2 - b then
        (p ^ r : ℂ) * eZ (p ^ k) ((a : ZMod (p ^ k)) * (y : ZMod (p ^ k)) + (b : ZMod (p ^ k)) * (y : ZMod (p ^ k))⁻¹)
      else 0 := by
    intro y hy
    have hndvd : ¬ p ∣ y := (mem_filter.mp hy).2
    have hcop_y : y.Coprime (p ^ k) := by
      apply Nat.Coprime.pow_right
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]; exact hndvd
    have huy : IsUnit (y : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop_y
    have hy_inv : (y : ZMod (p ^ k)) * (y : ZMod (p ^ k))⁻¹ = 1 := ZMod.mul_inv_of_unit _ huy
    -- Linearization: (y + p^(k-r) * z)⁻¹ = y⁻¹ - y⁻¹ * y⁻¹ * p^(k-r) * z in ZMod (p^k)
    have hsq0 : ((p ^ (k - r) : ℕ) : ZMod (p ^ k)) * ((p ^ (k - r) : ℕ) : ZMod (p ^ k)) = 0 := by
      rw [← Nat.cast_mul, ← pow_add, ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow p (by omega)
    have hlin : ∀ z : ℕ,
        ((y + p ^ (k - r) * z : ℕ) : ZMod (p ^ k))⁻¹ =
          (y : ZMod (p ^ k))⁻¹ - (y : ZMod (p ^ k))⁻¹ * (y : ZMod (p ^ k))⁻¹ *
            ((p ^ (k - r) : ℕ) : ZMod (p ^ k)) * (z : ZMod (p ^ k)) := by
      intro z
      apply zmod_inv_eq_of_mul_eq_one
      have hcast_lhs : ((y + p ^ (k - r) * z : ℕ) : ZMod (p ^ k)) =
          (y : ZMod (p ^ k)) + ((p ^ (k - r) : ℕ) : ZMod (p ^ k)) * (z : ZMod (p ^ k)) := by
        rw [Nat.cast_add, Nat.cast_mul]
      rw [hcast_lhs]
      calc ((y : ZMod (p ^ k)) + ((p ^ (k - r) : ℕ) : ZMod (p ^ k)) * (z : ZMod (p ^ k))) *
            ((y : ZMod (p ^ k))⁻¹ - (y : ZMod (p ^ k))⁻¹ * (y : ZMod (p ^ k))⁻¹ *
              ((p ^ (k - r) : ℕ) : ZMod (p ^ k)) * (z : ZMod (p ^ k)))
          = ((y : ZMod (p ^ k)) * (y : ZMod (p ^ k))⁻¹) -
            ((y : ZMod (p ^ k)) * (y : ZMod (p ^ k))⁻¹) * (y : ZMod (p ^ k))⁻¹ *
              ((p ^ (k - r) : ℕ) : ZMod (p ^ k)) * (z : ZMod (p ^ k)) +
            (y : ZMod (p ^ k))⁻¹ * ((p ^ (k - r) : ℕ) : ZMod (p ^ k)) * (z : ZMod (p ^ k)) -
            (((p ^ (k - r) : ℕ) : ZMod (p ^ k)) * ((p ^ (k - r) : ℕ) : ZMod (p ^ k))) *
              ((y : ZMod (p ^ k))⁻¹ * (y : ZMod (p ^ k))⁻¹ * (z : ZMod (p ^ k)) * (z : ZMod (p ^ k))) := by ring
        _ = 1 := by rw [hy_inv, hsq0]; ring
    let cZ : ZMod (p ^ k) := (a : ZMod (p ^ k)) - (b : ZMod (p ^ k)) * (y : ZMod (p ^ k))⁻¹ * (y : ZMod (p ^ k))⁻¹
    have hfactor : ∀ z : ℕ,
        eZ (p ^ k) ((a : ZMod (p ^ k)) * ((y + p ^ (k - r) * z : ℕ) : ZMod (p ^ k)) +
          (b : ZMod (p ^ k)) * ((y + p ^ (k - r) * z : ℕ) : ZMod (p ^ k))⁻¹) =
        eZ (p ^ k) ((a : ZMod (p ^ k)) * (y : ZMod (p ^ k)) + (b : ZMod (p ^ k)) * (y : ZMod (p ^ k))⁻¹) *
        eZ (p ^ r) (((cZ.val : ℕ) : ZMod (p ^ r)) * (z : ZMod (p ^ r))) := by
      intro z
      rw [hlin z]
      have harg : (a : ZMod (p ^ k)) * ((y + p ^ (k - r) * z : ℕ) : ZMod (p ^ k)) +
          (b : ZMod (p ^ k)) * ((y : ZMod (p ^ k))⁻¹ - (y : ZMod (p ^ k))⁻¹ * (y : ZMod (p ^ k))⁻¹ *
            ((p ^ (k - r) : ℕ) : ZMod (p ^ k)) * (z : ZMod (p ^ k))) =
          ((a : ZMod (p ^ k)) * (y : ZMod (p ^ k)) + (b : ZMod (p ^ k)) * (y : ZMod (p ^ k))⁻¹) +
          (((p ^ (k - r) : ℕ) : ZMod (p ^ k)) * (cZ * (z : ZMod (p ^ k)))) := by
        dsimp only [cZ]; push_cast; ring
      rw [harg, eZ_add]
      congr 1
      have hpk_fac : p ^ k = p ^ (k - r) * p ^ r := by rw [← pow_add, show k - r + r = k by omega]
      have h1 : (((p ^ (k - r) : ℕ) : ZMod (p ^ k)) * (cZ * (z : ZMod (p ^ k)))) =
          (((p ^ (k - r) * (cZ.val * z) : ℕ) : ZMod (p ^ k))) := by
        push_cast; rw [ZMod.natCast_zmod_val]
      have heM_div : eM (p ^ k) (((p ^ (k - r) : ℕ) : ℤ) * ((cZ.val * z : ℕ) : ℤ)) =
          eM (p ^ r) ((cZ.val * z : ℕ) : ℤ) := by
        have h0 : eM (p ^ k) (((p ^ (k - r) : ℕ) : ℤ) * ((cZ.val * z : ℕ) : ℤ)) =
            eM (p ^ (k - r) * p ^ r) (((p ^ (k - r) : ℕ) : ℤ) * ((cZ.val * z : ℕ) : ℤ)) :=
          congrArg (fun M => eM M _) hpk_fac
        rw [h0, eM_div_mul (pow_pos hp.pos _)]
      rw [h1, eM_of_natCast, Nat.cast_mul, heM_div, ← eM_of_natCast, Nat.cast_mul]
    rw [Finset.sum_congr rfl (fun z _ => hfactor z), ← Finset.mul_sum]
    have hsum_z : ∑ z ∈ range (p ^ r), eZ (p ^ r) (((cZ.val : ℕ) : ZMod (p ^ r)) * (z : ZMod (p ^ r))) =
        ∑ z : ZMod (p ^ r), eZ (p ^ r) (((cZ.val : ℕ) : ZMod (p ^ r)) * z) := by
      refine Finset.sum_nbij (fun z => (z : ZMod (p ^ r))) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro z _; exact mem_univ _
      · intro z₁ hz₁ z₂ hz₂ h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.mp hz₁),
          Nat.mod_eq_of_lt (mem_range.mp hz₂)] at hv
        exact hv
      · intro z _
        exact ⟨z.val, mem_coe.mpr (mem_range.mpr z.val_lt), ZMod.natCast_zmod_val z⟩
    rw [hsum_z, sum_eZ_mul]
    -- Check equivalence: (cZ.val : ZMod (p^r)) = 0 ↔ (p^r : ℤ) ∣ a * y^2 - b
    have hiff : ((cZ.val : ℕ) : ZMod (p ^ r)) = 0 ↔ (p ^ r : ℤ) ∣ a * (y : ℤ) ^ 2 - b := by
      have hdvd_rk : p ^ r ∣ p ^ k := pow_dvd_pow p (by omega)
      let proj : ZMod (p ^ k) →+* ZMod (p ^ r) := ZMod.castHom hdvd_rk (ZMod (p ^ r))
      have hproj_cZ : proj cZ = ((cZ.val : ℕ) : ZMod (p ^ r)) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val cZ]
        exact map_natCast proj cZ.val
      have hcop_yr : y.Coprime (p ^ r) := hcop_y.of_dvd_right hdvd_rk
      have huyr : IsUnit (y : ZMod (p ^ r)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop_yr
      have hpy_inv : proj ((y : ZMod (p ^ k))⁻¹) = (y : ZMod (p ^ r))⁻¹ := by
        have h1 := congrArg proj hy_inv
        rw [map_mul, map_one, map_natCast] at h1
        exact (zmod_inv_eq_of_mul_eq_one h1).symm
      have hcZ_r : proj cZ = (a : ZMod (p ^ r)) - (b : ZMod (p ^ r)) * (y : ZMod (p ^ r))⁻¹ * (y : ZMod (p ^ r))⁻¹ := by
        dsimp only [cZ]; rw [map_sub, map_mul, map_mul, map_intCast, map_intCast, hpy_inv]
      have hdvd_cast : ((p ^ r : ℕ) : ℤ) = (p ^ r : ℤ) := by push_cast; rfl
      rw [← hproj_cZ, hcZ_r, ← hdvd_cast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      have hyr_inv : (y : ZMod (p ^ r)) * (y : ZMod (p ^ r))⁻¹ = 1 := ZMod.mul_inv_of_unit _ huyr
      push_cast
      constructor
      · intro h0
        have hmul := congrArg (fun t => t * ((y : ZMod (p ^ r)) * (y : ZMod (p ^ r)))) h0
        simp only [zero_mul] at hmul
        calc (a : ZMod (p ^ r)) * (y : ZMod (p ^ r)) ^ 2 - (b : ZMod (p ^ r))
            = ((a : ZMod (p ^ r)) - (b : ZMod (p ^ r)) * (y : ZMod (p ^ r))⁻¹ * (y : ZMod (p ^ r))⁻¹) *
              ((y : ZMod (p ^ r)) * (y : ZMod (p ^ r))) := by
              have : (y : ZMod (p ^ r))⁻¹ * (y : ZMod (p ^ r))⁻¹ * ((y : ZMod (p ^ r)) * (y : ZMod (p ^ r))) = 1 := by
                calc _ = ((y : ZMod (p ^ r)) * (y : ZMod (p ^ r))⁻¹) * ((y : ZMod (p ^ r)) * (y : ZMod (p ^ r))⁻¹) := by ring
                  _ = 1 := by rw [hyr_inv, mul_one]
              linear_combination (b : ZMod (p ^ r)) * this
          _ = 0 := hmul
      · intro h0
        have hmul := congrArg (fun t => t * ((y : ZMod (p ^ r))⁻¹ * (y : ZMod (p ^ r))⁻¹)) h0
        simp only [zero_mul] at hmul
        calc (a : ZMod (p ^ r)) - (b : ZMod (p ^ r)) * (y : ZMod (p ^ r))⁻¹ * (y : ZMod (p ^ r))⁻¹
            = ((a : ZMod (p ^ r)) * (y : ZMod (p ^ r)) ^ 2 - (b : ZMod (p ^ r))) *
              ((y : ZMod (p ^ r))⁻¹ * (y : ZMod (p ^ r))⁻¹) := by
              have : (y : ZMod (p ^ r)) ^ 2 * ((y : ZMod (p ^ r))⁻¹ * (y : ZMod (p ^ r))⁻¹) = 1 := by
                calc _ = ((y : ZMod (p ^ r)) * (y : ZMod (p ^ r))⁻¹) * ((y : ZMod (p ^ r)) * (y : ZMod (p ^ r))⁻¹) := by ring
                  _ = 1 := by rw [hyr_inv, mul_one]
              linear_combination -(a : ZMod (p ^ r)) * this
          _ = 0 := hmul
    by_cases hdiv : (p ^ r : ℤ) ∣ a * (y : ℤ) ^ 2 - b
    · rw [if_pos (hiff.mpr hdiv), if_pos hdiv, mul_comm]; push_cast; rfl
    · rw [if_neg (fun h => hdiv (hiff.mp h)), if_neg hdiv, mul_zero]
  rw [hdecomp, Finset.sum_congr rfl hinner]
  -- Now bound by triangle inequality
  by_cases hpa : (p : ℤ) ∣ a
  · -- Then ¬ p ∣ b, so no y ∈ Y can satisfy p^r ∣ a*y^2 - b!
    have hpb : ¬ (p : ℤ) ∣ b := fun h => hcop ⟨hpa, h⟩
    have hzero : ∀ y ∈ Y, ¬ ((p ^ r : ℤ) ∣ a * (y : ℤ) ^ 2 - b) := by
      intro y _ hdiv
      have hp_dvd : (p : ℤ) ∣ a * (y : ℤ) ^ 2 - b := dvd_trans (dvd_pow_self (p : ℤ) (by omega)) hdiv
      have := dvd_sub (dvd_mul_of_dvd_left hpa ((y : ℤ) ^ 2)) hp_dvd
      rw [sub_sub_cancel] at this
      exact hpb this
    have hsum0 : ∑ y ∈ Y, (if (p ^ r : ℤ) ∣ a * (y : ℤ) ^ 2 - b then
        (p ^ r : ℂ) * eZ (p ^ k) ((a : ZMod (p ^ k)) * (y : ZMod (p ^ k)) + (b : ZMod (p ^ k)) * (y : ZMod (p ^ k))⁻¹)
        else 0) = 0 := Finset.sum_eq_zero fun y hy => if_neg (hzero y hy)
    rw [hsum0, norm_zero]
    positivity
  · -- p ∤ a: count y ∈ Y with p^r ∣ a*y^2 - b. Each lifts from mod p^r in p^(k - 2*r) ways!
    let S_full : Finset ℕ := Y.filter fun y => (p ^ r : ℤ) ∣ a * (y : ℤ) ^ 2 - b
    have htri : ‖∑ y ∈ Y, (if (p ^ r : ℤ) ∣ a * (y : ℤ) ^ 2 - b then
        (p ^ r : ℂ) * eZ (p ^ k) ((a : ZMod (p ^ k)) * (y : ZMod (p ^ k)) + (b : ZMod (p ^ k)) * (y : ZMod (p ^ k))⁻¹)
        else 0)‖ ≤ (S_full.card : ℝ) * (p ^ r : ℝ) := by
      rw [← Finset.sum_filter]
      change ‖∑ y ∈ S_full, (p ^ r : ℂ) *
          eZ (p ^ k) ((a : ZMod (p ^ k)) * (y : ZMod (p ^ k)) + (b : ZMod (p ^ k)) * (y : ZMod (p ^ k))⁻¹)‖ ≤ _
      calc ‖∑ y ∈ S_full, (p ^ r : ℂ) *
              eZ (p ^ k) ((a : ZMod (p ^ k)) * (y : ZMod (p ^ k)) + (b : ZMod (p ^ k)) * (y : ZMod (p ^ k))⁻¹)‖
          ≤ ∑ y ∈ S_full, ‖(p ^ r : ℂ) *
              eZ (p ^ k) ((a : ZMod (p ^ k)) * (y : ZMod (p ^ k)) + (b : ZMod (p ^ k)) * (y : ZMod (p ^ k))⁻¹)‖ :=
            norm_sum_le _ _
        _ = ∑ _y ∈ S_full, (p ^ r : ℝ) := by
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [norm_mul, norm_pow, Complex.norm_natCast, norm_eZ, mul_one]
        _ = (S_full.card : ℝ) * (p ^ r : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    -- Count S_full via (y % p^r, y / p^r) ∈ S_base ×ˢ range (p^(k - 2*r))
    let S_base : Finset ℕ := (range (p ^ r)).filter fun y => ¬ p ∣ y ∧ (p ^ r : ℤ) ∣ a * (y : ℤ) ^ 2 - b
    have hcard_full : S_full.card ≤ S_base.card * p ^ (k - 2 * r) := by
      have hinj : Set.InjOn (fun y : ℕ => (y % p ^ r, y / p ^ r)) S_full := by
        intro y₁ _ y₂ _ h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        rw [← Nat.mod_add_div y₁ (p ^ r), ← Nat.mod_add_div y₂ (p ^ r), h1, h2]
      have himg : ∀ y ∈ S_full, (y % p ^ r, y / p ^ r) ∈ S_base ×ˢ range (p ^ (k - 2 * r)) := by
        intro y hy
        obtain ⟨hyY, hsol⟩ := mem_filter.mp hy
        obtain ⟨hy_lt, hy_ndvd⟩ := mem_filter.mp hyY
        have hlt_kr : y < p ^ (k - r) := mem_range.mp hy_lt
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt y (pow_pos hp.pos r)), ?_, ?_⟩,
          mem_range.mpr ?_⟩
        · intro hd
          have hd2 : p ∣ p ^ r * (y / p ^ r) := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
          exact hy_ndvd ((Nat.mod_add_div y (p ^ r)) ▸ dvd_add hd hd2)
        · have hmod : ((y % p ^ r : ℕ) : ℤ) ≡ (y : ℤ) [ZMOD (p ^ r : ℤ)] := by
            have := Int.natCast_modEq_iff.mpr (Nat.mod_modEq y (p ^ r))
            simpa using this
          have hsq := ((hmod.pow 2).mul_left a).sub_right b
          have hdsub : (p ^ r : ℤ) ∣ (a * (y : ℤ) ^ 2 - b) - (a * ((y % p ^ r : ℕ) : ℤ) ^ 2 - b) := hsq.dvd
          have hadd := dvd_sub hsol hdsub
          rwa [sub_sub_cancel] at hadd
        · rw [Nat.div_lt_iff_lt_mul (pow_pos hp.pos r), ← pow_add, show k - 2 * r + r = k - r by omega]
          exact hlt_kr
      calc S_full.card ≤ (S_base ×ˢ range (p ^ (k - 2 * r))).card := Finset.card_le_card_of_injOn _ himg hinj
        _ = S_base.card * p ^ (k - 2 * r) := by rw [Finset.card_product, Finset.card_range]
    have hbase_le := sq_mod_prime_pow_card_le hp hr1 a b hpa
    have hexp_le : ((p ^ (k - 2 * r) : ℕ) : ℝ) * (p ^ r : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
      have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
      have hlhs : ((p ^ (k - 2 * r) : ℕ) : ℝ) * (p ^ r : ℝ) = (p : ℝ) ^ ((k - r : ℕ) : ℝ) := by
        rw [Nat.cast_pow, ← pow_add, show k - 2 * r + r = k - r by omega, Real.rpow_natCast]
      have hrhs : ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) = (p : ℝ) ^ ((3 : ℝ) / 4 * (k : ℝ)) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp_pos.le]; ring_nf
      rw [hlhs, hrhs]
      apply Real.rpow_le_rpow_of_exponent_le hp_ge1
      have hnat_ineq : 4 * (k - r) ≤ 3 * k := by omega
      have hR : (4 : ℝ) * ((k - r : ℕ) : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hnat_ineq
      linarith
    have hcardR : (S_full.card : ℝ) ≤ ((if p = 2 then 4 else 2 : ℕ) : ℝ) * ((p ^ (k - 2 * r) : ℕ) : ℝ) := by
      have : S_full.card ≤ (if p = 2 then 4 else 2) * p ^ (k - 2 * r) :=
        hcard_full.trans (Nat.mul_le_mul_right _ hbase_le)
      exact_mod_cast this
    calc ‖∑ y ∈ Y, _‖ ≤ (S_full.card : ℝ) * (p ^ r : ℝ) := htri
      _ ≤ (((if p = 2 then 4 else 2 : ℕ) : ℝ) * ((p ^ (k - 2 * r) : ℕ) : ℝ)) * (p ^ r : ℝ) :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = ((if p = 2 then 4 else 2 : ℕ) : ℝ) * (((p ^ (k - 2 * r) : ℕ) : ℝ) * (p ^ r : ℝ)) := by ring
      _ ≤ ((if p = 2 then 4 else 2 : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) :=
          mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-- General prime-power Kloosterman bound for any `k ≥ 1` and any `a, b : ℤ`. -/
lemma kloosterman_prime_pow_bound (p : ℕ) (hp : p.Prime) :
    ∀ (k : ℕ) (hk : 1 ≤ k) (a b : ℤ),
    haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    ‖kloosterman (p ^ k) (a : ZMod (p ^ k)) (b : ZMod (p ^ k))‖ ≤
      ((if p = 2 then 4 else 2 : ℕ) : ℝ) *
      ((Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ k) : ℝ) ^ ((1 : ℝ) / 4)) *
      ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro _ a b
    haveI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
    haveI : Fact p.Prime := ⟨hp⟩
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    rcases k with _ | k
    · -- k = 0, exponent = 1
      have h1pow : p ^ (0 + 1) = p := pow_one p
      have hgoal : ‖kloosterman p (a : ZMod p) (b : ZMod p)‖ ≤
          ((if p = 2 then 4 else 2 : ℕ) : ℝ) *
          ((Nat.gcd (Nat.gcd a.natAbs b.natAbs) p : ℝ) ^ ((1 : ℝ) / 4)) *
          (p : ℝ) ^ ((3 : ℝ) / 4) := by
        by_cases hab : (a : ZMod p) = 0 ∧ (b : ZMod p) = 0
        · have hpa : p ∣ a.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hab.1)
          have hpb : p ∣ b.natAbs := Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hab.2)
          have hgcd : Nat.gcd (Nat.gcd a.natAbs b.natAbs) p = p :=
            Nat.gcd_eq_right (Nat.dvd_gcd hpa hpb)
          rw [hgcd]
          have hk_le : ‖kloosterman p (a : ZMod p) (b : ZMod p)‖ ≤ (p : ℝ) := by
            unfold kloosterman
            calc ‖∑ x ∈ (Finset.univ : Finset (ZMod p)).filter IsUnit, _‖
                ≤ ∑ _x ∈ (Finset.univ : Finset (ZMod p)).filter IsUnit, (1 : ℝ) :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => (norm_eZ p _).le)
              _ = (((Finset.univ : Finset (ZMod p)).filter IsUnit).card : ℝ) := by simp
              _ ≤ (p : ℝ) := by
                  have := (Finset.card_le_univ ((Finset.univ : Finset (ZMod p)).filter IsUnit))
                  rw [ZMod.card] at this; exact_mod_cast this
          have hmerge : (p : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) / 4) = (p : ℝ) := by
            rw [← Real.rpow_add hp_pos]; norm_num
          have hc_ge1 : (1 : ℝ) ≤ ((if p = 2 then 4 else 2 : ℕ) : ℝ) := by split_ifs <;> norm_num
          calc ‖kloosterman p (a : ZMod p) (b : ZMod p)‖ ≤ (p : ℝ) := hk_le
            _ = 1 * (p : ℝ) := (one_mul _).symm
            _ ≤ ((if p = 2 then 4 else 2 : ℕ) : ℝ) * (p : ℝ) :=
                mul_le_mul_of_nonneg_right hc_ge1 hp_pos.le
            _ = ((if p = 2 then 4 else 2 : ℕ) : ℝ) * (p : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) / 4) := by
                rw [mul_assoc, hmerge]
        · push Not at hab
          have hor : (a : ZMod p) ≠ 0 ∨ (b : ZMod p) ≠ 0 := by
            by_cases ha : (a : ZMod p) = 0
            · exact Or.inr (hab ha)
            · exact Or.inl ha
          have h1 := kloosterman_prime_bound p (a : ZMod p) (b : ZMod p) hor
          have hgcd_ge1 : (1 : ℝ) ≤ (Nat.gcd (Nat.gcd a.natAbs b.natAbs) p : ℝ) := by
            exact_mod_cast Nat.gcd_pos_of_pos_right _ hp.pos
          have hrpow1 : (1 : ℝ) ≤ (Nat.gcd (Nat.gcd a.natAbs b.natAbs) p : ℝ) ^ ((1 : ℝ) / 4) :=
            Real.one_le_rpow hgcd_ge1 (by norm_num)
          have hc_ge2 : (2 : ℝ) ≤ ((if p = 2 then 4 else 2 : ℕ) : ℝ) := by split_ifs <;> norm_num
          calc ‖kloosterman p (a : ZMod p) (b : ZMod p)‖
              ≤ 2 * (p : ℝ) ^ ((3 : ℝ) / 4) := h1
            _ ≤ (((if p = 2 then 4 else 2 : ℕ) : ℝ) *
                (Nat.gcd (Nat.gcd a.natAbs b.natAbs) p : ℝ) ^ ((1 : ℝ) / 4)) * (p : ℝ) ^ ((3 : ℝ) / 4) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                nlinarith
      have hcast_kl : ∀ (N₁ N₂ : ℕ) [NeZero N₁] [NeZero N₂], N₁ = N₂ →
          kloosterman N₁ (a : ZMod N₁) (b : ZMod N₁) = kloosterman N₂ (a : ZMod N₂) (b : ZMod N₂) := by
        rintro N₁ _ _ _ rfl; rfl
      rw [hcast_kl (p ^ (0 + 1)) p h1pow]
      simpa only [zero_add, pow_one] using hgoal
    · -- exponent = k + 2 ≥ 2
      have hk_pos : 1 ≤ k + 1 := Nat.succ_pos k
      by_cases hdiv : (p : ℤ) ∣ a ∧ (p : ℤ) ∣ b
      · obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := hdiv
        have hpull := kloosterman_prime_pow_pull hp (by omega : 2 ≤ k + 1 + 1) a' b'
        haveI : NeZero (p ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hp.ne_zero⟩
        have hpull' : kloosterman (p ^ (k + 1 + 1)) (((p : ℤ) * a' : ℤ) : ZMod (p ^ (k + 1 + 1)))
            (((p : ℤ) * b' : ℤ) : ZMod (p ^ (k + 1 + 1))) =
            (p : ℂ) * kloosterman (p ^ (k + 1)) (a' : ZMod (p ^ (k + 1))) (b' : ZMod (p ^ (k + 1))) :=
          hpull
        rw [hpull', norm_mul, Complex.norm_natCast]
        have hih := ih hk_pos a' b'
        have hgcd_eq : Nat.gcd (Nat.gcd ((p : ℤ) * a').natAbs ((p : ℤ) * b').natAbs) (p ^ (k + 1 + 1)) =
            p * Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) (p ^ (k + 1)) := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, ← Nat.gcd_mul_left,
            show p ^ (k + 1 + 1) = p * p ^ (k + 1) by rw [pow_succ, mul_comm], ← Nat.gcd_mul_left]
        rw [hgcd_eq, Nat.cast_mul, Real.mul_rpow hp_pos.le (Nat.cast_nonneg _),
          show p ^ (k + 1 + 1) = p * p ^ (k + 1) by rw [pow_succ, mul_comm],
          Nat.cast_mul, Real.mul_rpow hp_pos.le (Nat.cast_nonneg _)]
        have hp_merge : (p : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) / 4) = (p : ℝ) := by
          rw [← Real.rpow_add hp_pos]; norm_num
        calc (p : ℝ) * ‖kloosterman (p ^ (k + 1)) (a' : ZMod (p ^ (k + 1))) (b' : ZMod (p ^ (k + 1)))‖
            ≤ (p : ℝ) * (((if p = 2 then 4 else 2 : ℕ) : ℝ) *
                (Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) (p ^ (k + 1)) : ℝ) ^ ((1 : ℝ) / 4) *
                ((p ^ (k + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := mul_le_mul_of_nonneg_left hih hp_pos.le
          _ = ((if p = 2 then 4 else 2 : ℕ) : ℝ) *
                ((p : ℝ) ^ ((1 : ℝ) / 4) * (Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) (p ^ (k + 1)) : ℝ) ^ ((1 : ℝ) / 4)) *
                ((p : ℝ) ^ ((3 : ℝ) / 4) * ((p ^ (k + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := by
              calc _ = ((if p = 2 then 4 else 2 : ℕ) : ℝ) *
                    (Nat.gcd (Nat.gcd a'.natAbs b'.natAbs) (p ^ (k + 1)) : ℝ) ^ ((1 : ℝ) / 4) *
                    ((p ^ (k + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((p : ℝ) ^ ((1 : ℝ) / 4) * (p : ℝ) ^ ((3 : ℝ) / 4)) := by
                      rw [hp_merge]; ring
                _ = _ := by ring
      · have h1 := kloosterman_prime_pow_coprime_bound hp (by omega : 2 ≤ k + 1 + 1) a b hdiv
        have hgcd_ge1 : (1 : ℝ) ≤ (Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ (k + 1 + 1)) : ℝ) := by
          exact_mod_cast Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos _)
        have hrpow1 : (1 : ℝ) ≤ (Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ (k + 1 + 1)) : ℝ) ^ ((1 : ℝ) / 4) :=
          Real.one_le_rpow hgcd_ge1 (by norm_num)
        calc ‖kloosterman (p ^ (k + 1 + 1)) (a : ZMod (p ^ (k + 1 + 1))) (b : ZMod (p ^ (k + 1 + 1)))‖
            ≤ ((if p = 2 then 4 else 2 : ℕ) : ℝ) * ((p ^ (k + 1 + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := h1
          _ ≤ ((if p = 2 then 4 else 2 : ℕ) : ℝ) *
              (Nat.gcd (Nat.gcd a.natAbs b.natAbs) (p ^ (k + 1 + 1)) : ℝ) ^ ((1 : ℝ) / 4) *
              ((p ^ (k + 1 + 1) : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact le_mul_of_one_le_right (by positivity) hrpow1

/-! ### Composite Modulus Kloosterman Bound -/

/-- General composite elementary Kloosterman bound:
`‖K(a, b; M)‖ ≤ 2 * 2^ω(M) * gcd(a, b, M)^(1/4) * M^(3/4)`. -/
theorem kloosterman_bound (M : ℕ) [NeZero M] (a b : ℤ) :
    ‖kloosterman M (a : ZMod M) (b : ZMod M)‖ ≤
      2 * (2 ^ M.primeFactors.card : ℝ) *
      ((Nat.gcd (Nat.gcd a.natAbs b.natAbs) M : ℝ) ^ ((1 : ℝ) / 4)) *
      (M : ℝ) ^ ((3 : ℝ) / 4) := by
  -- Stronger inductive version with exact constant `∏ p ∈ M.primeFactors, (if p = 2 then 4 else 2)`
  suffices hstrong : ∀ (n : ℕ) [NeZero n] (u v : ℤ),
      ‖kloosterman n (u : ZMod n) (v : ZMod n)‖ ≤
        (∏ p ∈ n.primeFactors, ((if p = 2 then 4 else 2 : ℕ) : ℝ)) *
        ((Nat.gcd (Nat.gcd u.natAbs v.natAbs) n : ℝ) ^ ((1 : ℝ) / 4)) *
        (n : ℝ) ^ ((3 : ℝ) / 4) by
    have h1 := hstrong M a b
    have hprod_le : ∏ p ∈ M.primeFactors, ((if p = 2 then 4 else 2 : ℕ) : ℝ) ≤
        2 * (2 ^ M.primeFactors.card : ℝ) := by
      by_cases h2 : 2 ∈ M.primeFactors
      · rw [← Finset.mul_prod_erase M.primeFactors _ h2, if_pos rfl]
        have hrest : ∏ p ∈ M.primeFactors.erase 2, ((if p = 2 then 4 else 2 : ℕ) : ℝ) =
            (2 : ℝ) ^ (M.primeFactors.erase 2).card := by
          have : ∀ p ∈ M.primeFactors.erase 2, ((if p = 2 then 4 else 2 : ℕ) : ℝ) = 2 := by
            intro p hp; rw [if_neg (mem_erase.mp hp).1]; norm_num
          rw [Finset.prod_congr rfl this, Finset.prod_const]
        rw [hrest, Finset.card_erase_of_mem h2]
        have hpos : 1 ≤ M.primeFactors.card := Finset.card_pos.mpr ⟨2, h2⟩
        have hexp : (2 : ℝ) ^ M.primeFactors.card = 2 * (2 : ℝ) ^ (M.primeFactors.card - 1) := by
          conv_lhs => rw [show M.primeFactors.card = (M.primeFactors.card - 1) + 1 by omega, pow_succ, mul_comm]
        rw [hexp]; push_cast; linarith
      · have hall : ∀ p ∈ M.primeFactors, ((if p = 2 then 4 else 2 : ℕ) : ℝ) = 2 := by
          intro p hp; rw [if_neg (fun (he : p = 2) => h2 (he ▸ hp))]; norm_num
        rw [Finset.prod_congr rfl hall, Finset.prod_const]
        have : (0 : ℝ) ≤ (2 : ℝ) ^ M.primeFactors.card := by positivity
        linarith
    exact h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hprod_le (by positivity)) (by positivity))
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro _ u v
    by_cases hn1 : n = 1
    · subst hn1
      rw [kloosterman_one, norm_one]
      simp
    · have hn0 : n ≠ 0 := NeZero.ne n
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      let k := n.factorization p
      have hk1 : 1 ≤ k := by
        have hpdvd : p ∣ n := Nat.minFac_dvd n
        have hmem : p ∈ n.factorization.support := by
          rw [Nat.support_factorization]; exact Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hn0⟩
        exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
      let m := n / p ^ k
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      have hn_eq : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hn_eq; exact hn0 hn_eq
      haveI : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
      haveI : NeZero m := ⟨hm_pos.ne'⟩
      have hp_ndvd_m : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn0
      have hcop : (p ^ k).Coprime m := by
        apply Nat.Coprime.pow_left
        exact hp.coprime_iff_not_dvd.mpr hp_ndvd_m
      have hpf_eq : n.primeFactors = insert p m.primeFactors := by
        rw [hn_eq, Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) hm_pos.ne',
          Nat.primeFactors_pow p (by omega), hp.primeFactors]
        ext q; simp
      have hp_not_m : p ∉ m.primeFactors := fun h => hp_ndvd_m (Nat.dvd_of_mem_primeFactors h)
      -- Split via twisted multiplicativity
      have hsplit : ‖kloosterman n (u : ZMod n) (v : ZMod n)‖ =
          ‖kloosterman (p ^ k) ((u : ZMod (p ^ k)) * (m : ZMod (p ^ k))⁻¹)
            ((v : ZMod (p ^ k)) * (m : ZMod (p ^ k))⁻¹)‖ *
          ‖kloosterman m ((u : ZMod m) * ((p ^ k : ℕ) : ZMod m)⁻¹)
            ((v : ZMod m) * ((p ^ k : ℕ) : ZMod m)⁻¹)‖ := by
        have hkm : ∀ (N : ℕ) [NeZero N], N = p ^ k * m →
            ‖kloosterman N (u : ZMod N) (v : ZMod N)‖ =
            ‖kloosterman (p ^ k) ((u : ZMod (p ^ k)) * (m : ZMod (p ^ k))⁻¹)
              ((v : ZMod (p ^ k)) * (m : ZMod (p ^ k))⁻¹)‖ *
            ‖kloosterman m ((u : ZMod m) * ((p ^ k : ℕ) : ZMod m)⁻¹)
              ((v : ZMod m) * ((p ^ k : ℕ) : ZMod m)⁻¹)‖ := by
          rintro N _ rfl
          rw [kloosterman_mul_coprime hcop u v, norm_mul]
        exact hkm n hn_eq
      -- Lift the unit multipliers to integers
      have hm_inv_unit : IsUnit (m : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime _ _).mpr hcop.symm
      have hpk_inv_unit : IsUnit ((p ^ k : ℕ) : ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr hcop
      let c₁ : ℕ := ((m : ZMod (p ^ k))⁻¹).val
      let c₂ : ℕ := (((p ^ k : ℕ) : ZMod m)⁻¹).val
      have hc₁_cop : c₁.Coprime (p ^ k) := by
        have hu : IsUnit (c₁ : ZMod (p ^ k)) := by
          dsimp only [c₁]; rw [ZMod.natCast_zmod_val]
          exact isUnit_iff_exists_inv.mpr ⟨(m : ZMod (p ^ k)), by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hm_inv_unit⟩
        exact (ZMod.isUnit_iff_coprime _ _).mp hu
      have hc₂_cop : c₂.Coprime m := by
        have hu : IsUnit (c₂ : ZMod m) := by
          dsimp only [c₂]; rw [ZMod.natCast_zmod_val]
          exact isUnit_iff_exists_inv.mpr ⟨((p ^ k : ℕ) : ZMod m), by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hpk_inv_unit⟩
        exact (ZMod.isUnit_iff_coprime _ _).mp hu
      have h1 : ‖kloosterman (p ^ k) ((u : ZMod (p ^ k)) * (m : ZMod (p ^ k))⁻¹)
            ((v : ZMod (p ^ k)) * (m : ZMod (p ^ k))⁻¹)‖ ≤
          ((if p = 2 then 4 else 2 : ℕ) : ℝ) *
          ((Nat.gcd (Nat.gcd u.natAbs v.natAbs) (p ^ k) : ℝ) ^ ((1 : ℝ) / 4)) *
          ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4) := by
        have hu' : (u : ZMod (p ^ k)) * (m : ZMod (p ^ k))⁻¹ = ((u * (c₁ : ℤ) : ℤ) : ZMod (p ^ k)) := by
          push_cast; dsimp only [c₁]; rw [ZMod.natCast_zmod_val]
        have hv' : (v : ZMod (p ^ k)) * (m : ZMod (p ^ k))⁻¹ = ((v * (c₁ : ℤ) : ℤ) : ZMod (p ^ k)) := by
          push_cast; dsimp only [c₁]; rw [ZMod.natCast_zmod_val]
        rw [hu', hv']
        have hb := kloosterman_prime_pow_bound p hp k hk1 (u * (c₁ : ℤ)) (v * (c₁ : ℤ))
        have hgcd : Nat.gcd (Nat.gcd (u * (c₁ : ℤ)).natAbs (v * (c₁ : ℤ)).natAbs) (p ^ k) =
            Nat.gcd (Nat.gcd u.natAbs v.natAbs) (p ^ k) := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_right]
          exact hc₁_cop.gcd_mul_right_cancel (Nat.gcd u.natAbs v.natAbs)
        rwa [hgcd] at hb
      have hm_lt : m < n := by
        have hpk_gt1 : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
        rw [hn_eq]; exact lt_mul_of_one_lt_left hm_pos hpk_gt1
      have h2 : ‖kloosterman m ((u : ZMod m) * ((p ^ k : ℕ) : ZMod m)⁻¹)
            ((v : ZMod m) * ((p ^ k : ℕ) : ZMod m)⁻¹)‖ ≤
          (∏ q ∈ m.primeFactors, ((if q = 2 then 4 else 2 : ℕ) : ℝ)) *
          ((Nat.gcd (Nat.gcd u.natAbs v.natAbs) m : ℝ) ^ ((1 : ℝ) / 4)) *
          (m : ℝ) ^ ((3 : ℝ) / 4) := by
        have hu' : (u : ZMod m) * ((p ^ k : ℕ) : ZMod m)⁻¹ = ((u * (c₂ : ℤ) : ℤ) : ZMod m) := by
          rw [Int.cast_mul, Int.cast_natCast]; dsimp only [c₂]; rw [ZMod.natCast_zmod_val]
        have hv' : (v : ZMod m) * ((p ^ k : ℕ) : ZMod m)⁻¹ = ((v * (c₂ : ℤ) : ℤ) : ZMod m) := by
          rw [Int.cast_mul, Int.cast_natCast]; dsimp only [c₂]; rw [ZMod.natCast_zmod_val]
        rw [hu', hv']
        have hb := ih m hm_lt (u * (c₂ : ℤ)) (v * (c₂ : ℤ))
        have hgcd : Nat.gcd (Nat.gcd (u * (c₂ : ℤ)).natAbs (v * (c₂ : ℤ)).natAbs) m =
            Nat.gcd (Nat.gcd u.natAbs v.natAbs) m := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.gcd_mul_right]
          exact hc₂_cop.gcd_mul_right_cancel (Nat.gcd u.natAbs v.natAbs)
        rwa [hgcd] at hb
      have hgcd_mul : Nat.gcd (Nat.gcd u.natAbs v.natAbs) n =
          Nat.gcd (Nat.gcd u.natAbs v.natAbs) (p ^ k) * Nat.gcd (Nat.gcd u.natAbs v.natAbs) m := by
        rw [hn_eq]
        exact Nat.Coprime.gcd_mul (Nat.gcd u.natAbs v.natAbs) hcop
      rw [hsplit, hpf_eq, Finset.prod_insert hp_not_m, hgcd_mul, hn_eq,
        Nat.cast_mul, Nat.cast_mul,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      calc ‖kloosterman (p ^ k) _ _‖ * ‖kloosterman m _ _‖
          ≤ (((if p = 2 then 4 else 2 : ℕ) : ℝ) *
              ((Nat.gcd (Nat.gcd u.natAbs v.natAbs) (p ^ k) : ℝ) ^ ((1 : ℝ) / 4)) *
              ((p ^ k : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) *
            ((∏ q ∈ m.primeFactors, ((if q = 2 then 4 else 2 : ℕ) : ℝ)) *
              ((Nat.gcd (Nat.gcd u.natAbs v.natAbs) m : ℝ) ^ ((1 : ℝ) / 4)) *
              (m : ℝ) ^ ((3 : ℝ) / 4)) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = _ := by ring

/-- Elementary divisor bound: `2 ^ ω(n) ≤ τ(n)` and `τ(n) ≤ C_ε * n ^ ε`. -/
lemma two_pow_primeFactors_le_divisors (n : ℕ) (hn : 0 < n) :
    2 ^ n.primeFactors.card ≤ n.divisors.card := by
  have hsub : (n.primeFactors.powerset.image (fun s => ∏ p ∈ s, p)) ⊆ n.divisors := by
    intro d hd
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hd
    have hsp : s ⊆ n.primeFactors := mem_powerset.mp hs
    refine Nat.mem_divisors.mpr ⟨?_, hn.ne'⟩
    exact (Finset.prod_dvd_prod_of_subset _ _ _ hsp).trans (Nat.prod_primeFactors_dvd n)
  have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (n.primeFactors.powerset : Set (Finset ℕ)) := by
    intro s₁ hs₁ s₂ hs₂ heq
    have hs1 : s₁ ⊆ n.primeFactors := mem_powerset.mp (mem_coe.mp hs₁)
    have hs2 : s₂ ⊆ n.primeFactors := mem_powerset.mp (mem_coe.mp hs₂)
    ext p
    have hmem : ∀ s ⊆ n.primeFactors, p ∈ s ↔ p.Prime ∧ p ∣ ∏ q ∈ s, q := by
      intro s hs
      constructor
      · intro hp; exact ⟨Nat.prime_of_mem_primeFactors (hs hp), Finset.dvd_prod_of_mem _ hp⟩
      · rintro ⟨hp, hdvd⟩
        obtain ⟨q, hqs, hpq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdvd
        have hpeq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors (hs hqs))).mp hpq
        exact hpeq ▸ hqs
    dsimp only at heq
    rw [hmem s₁ hs1, hmem s₂ hs2, heq]
  calc 2 ^ n.primeFactors.card = n.primeFactors.powerset.card := (Finset.card_powerset _).symm
    _ = (n.primeFactors.powerset.image (fun s => ∏ p ∈ s, p)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ n.divisors.card := Finset.card_le_card hsub

lemma divisor_card_rpow_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let P : ℕ := ⌈(2 : ℝ) ^ (1 / ε)⌉₊ + 2
  -- For each prime p, max_{k ≥ 0} (k + 1) / p^(k * ε) ≤ 2 / (ε * log 2) + 1
  let B : ℝ := 1 / (ε * Real.log 2) + 1
  have hB_pos : 0 < B := by positivity
  have hfac_small : ∀ (p k : ℕ), p.Prime → ((k + 1 : ℕ) : ℝ) / ((p : ℝ) ^ k) ^ ε ≤ B := by
    intro p k hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hlogp : Real.log 2 ≤ Real.log (p : ℝ) := Real.log_le_log (by norm_num) hp2
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hrpow_ge : 1 + (k : ℝ) * (ε * Real.log 2) ≤ ((p : ℝ) ^ k) ^ ε := by
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp_pos.le, Real.rpow_def_of_pos hp_pos]
      have h1 := Real.add_one_le_exp (Real.log (p : ℝ) * ((k : ℝ) * ε))
      have h2 : (k : ℝ) * (ε * Real.log 2) ≤ Real.log (p : ℝ) * ((k : ℝ) * ε) := by
        have hmul := mul_le_mul_of_nonneg_right hlogp (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hε.le)
        linarith
      linarith
    have hden_pos : 0 < ((p : ℝ) ^ k) ^ ε := by positivity
    rw [div_le_iff₀ hden_pos]
    have h1 : (k : ℝ) ≤ (1 / (ε * Real.log 2)) * ((k : ℝ) * (ε * Real.log 2)) := by
      have hne : ε * Real.log 2 ≠ 0 := (mul_pos hε hlog2).ne'
      field_simp [hne]; rfl
    have h2 : (1 : ℝ) ≤ 1 * ((p : ℝ) ^ k) ^ ε := by
      have : (1 : ℝ) ≤ ((p : ℝ) ^ k) ^ ε := by nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (mul_pos hε hlog2).le]
      linarith
    push_cast
    dsimp only [B]
    nlinarith [mul_nonneg (show 0 ≤ 1 / (ε * Real.log 2) by positivity) (show 0 ≤ ((p : ℝ) ^ k) ^ ε - (k : ℝ) * (ε * Real.log 2) by linarith)]
  have hfac_large : ∀ (p k : ℕ), p.Prime → P ≤ p → ((k + 1 : ℕ) : ℝ) / ((p : ℝ) ^ k) ^ ε ≤ 1 := by
    intro p k hp hP
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have h2_le_peps : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
      have h1 : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
        have hceil : (2 : ℝ) ^ (1 / ε) ≤ (⌈(2 : ℝ) ^ (1 / ε)⌉₊ : ℝ) := Nat.le_ceil _
        have hle : (⌈(2 : ℝ) ^ (1 / ε)⌉₊ : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show ⌈(2 : ℝ) ^ (1 / ε)⌉₊ ≤ p by omega)
        exact hceil.trans hle
      have h2 := Real.rpow_le_rpow (by positivity) h1 hε.le
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), one_div_mul_cancel hε.ne', Real.rpow_one] at h2
      exact h2
    have hden_pos : 0 < ((p : ℝ) ^ k) ^ ε := by positivity
    rw [div_le_one hden_pos]
    have hk_le : (k + 1 : ℕ) ≤ 2 ^ k := by
      clear hden_pos
      induction k with
      | zero => norm_num
      | succ m ihm =>
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
        rw [pow_succ]
        calc m + 1 + 1 ≤ 2 ^ m + 1 := Nat.add_le_add_right ihm 1
          _ ≤ 2 ^ m + 2 ^ m := Nat.add_le_add_left h1 (2 ^ m)
          _ = 2 ^ m * 2 := by ring
    calc ((k + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hk_le
      _ ≤ ((p : ℝ) ^ ε) ^ k := pow_le_pow_left₀ (by norm_num) h2_le_peps k
      _ = ((p : ℝ) ^ k) ^ ε := by
        rw [← Real.rpow_natCast ((p : ℝ) ^ ε) k, ← Real.rpow_natCast (p : ℝ) k,
          ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hp_pos.le, mul_comm]
  refine ⟨B ^ P, pow_pos hB_pos P, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos hn_pos ε)]
  -- Express τ(n) and n as products over primeFactors
  have htau : (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.card_divisors hn0
  have hn_prod : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, (((p : ℝ) ^ n.factorization p) ^ ε) := by
    have h1 : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p := by
      have := Nat.prod_factorization_pow_eq_self hn0
      rw [Finsupp.prod, Nat.support_factorization] at this
      exact_mod_cast this.symm
    rw [h1, Real.finsetProd_rpow _ _ (fun p _ => by positivity)]
  rw [htau, hn_prod, ← Finset.prod_div_distrib]
  have hsplit := Finset.prod_filter_mul_prod_filter_not n.primeFactors (fun p => p < P)
    (fun p => ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ n.factorization p) ^ ε)
  rw [← hsplit]
  have hpart1 : ∏ p ∈ n.primeFactors.filter (fun p => p < P),
      ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ n.factorization p) ^ ε ≤ B ^ P := by
    calc _ ≤ ∏ _p ∈ n.primeFactors.filter (fun p => p < P), B :=
          Finset.prod_le_prod (fun p _ => by positivity) (fun p hp =>
            hfac_small p _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1))
      _ = B ^ (n.primeFactors.filter (fun p => p < P)).card := Finset.prod_const B
      _ ≤ B ^ P := by
          have hcard : (n.primeFactors.filter (fun p => p < P)).card ≤ P := by
            have hsub : n.primeFactors.filter (fun p => p < P) ⊆ range P :=
              fun p hp => mem_range.mpr (mem_filter.mp hp).2
            exact (Finset.card_le_card hsub).trans (by simp)
          have hB1 : 1 ≤ B := by dsimp only [B]; linarith [show 0 < 1 / (ε * Real.log 2) by positivity]
          exact pow_le_pow_right₀ hB1 hcard
  have hpart2 : ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P),
      ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ n.factorization p) ^ ε ≤ 1 := by
    exact Finset.prod_le_one (fun p _ => by positivity) (fun p hp =>
      hfac_large p _ (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1) (not_lt.mp (mem_filter.mp hp).2))
  have hpart2_nn : 0 ≤ ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P),
      ((n.factorization p + 1 : ℕ) : ℝ) / ((p : ℝ) ^ n.factorization p) ^ ε :=
    Finset.prod_nonneg (fun _ _ => by positivity)
  have hBP_nn : 0 ≤ B ^ P := pow_nonneg hB_pos.le P
  calc _ ≤ B ^ P * 1 := mul_le_mul hpart1 hpart2 hpart2_nn hBP_nn
    _ = B ^ P := mul_one _

end H3Kloosterman

namespace H3Selberg

open Finset Real
open scoped Classical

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

lemma card_Ioc_modEq_approx (A B : ℕ) (hAB : A ≤ B) {m : ℕ} (hm_pos : 0 < m) (r : ℕ) :
    |(((Ioc A B).filter fun n => n ≡ r [MOD m]).card : ℝ) - ((B - A : ℕ) : ℝ) / (m : ℝ)| ≤ 1 := by
  set Y := B - A
  have hIoc : Ioc A B = Icc (A + 1) (A + Y) := by
    ext n; simp only [mem_Ioc, mem_Icc]; omega
  rw [hIoc]
  let shift := m - r % m
  have hshift_mod : ∀ n : ℕ, n ≡ r [MOD m] ↔ m ∣ (n + shift) := by
    intro n
    rw [Nat.ModEq, Nat.dvd_iff_mod_eq_zero]
    have hrm : r % m < m := Nat.mod_lt r hm_pos
    have hnm : n % m < m := Nat.mod_lt n hm_pos
    have h1 : (n + shift) % m = (n % m + shift) % m := by simp [Nat.add_mod]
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
  have hcard_eq : ((Icc (A + 1) (A + Y)).filter fun n => n ≡ r [MOD m]).card =
      ((Icc (A + shift + 1) (A + shift + Y)).filter fun t => m ∣ t).card := by
    refine Finset.card_nbij (fun n => n + shift) ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnI, hmod⟩ := mem_filter.mp hn
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp hnI
      show n + shift ∈ (Icc (A + shift + 1) (A + shift + Y)).filter _
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, (hshift_mod n).mp hmod⟩
    · intro n₁ _ n₂ _ h; dsimp only at h; omega
    · intro t ht
      obtain ⟨htI, hdvd⟩ := mem_filter.mp ht
      obtain ⟨hlo, hhi⟩ := mem_Icc.mp htI
      refine ⟨t - shift, mem_coe.mpr (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩),
        by dsimp only; omega⟩
      exact (hshift_mod (t - shift)).mpr (by rwa [Nat.sub_add_cancel (by omega)])
  rw [hcard_eq]
  set M' := A + shift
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
    subst hm; simp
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
        push_cast; nlinarith [ih_sq]
      · have hqm_ne1 : q * d ≠ 1 := by have := hq.two_le; nlinarith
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
          push_cast; ring
        rw [hneg_sum]; ring
      · have hpf_eq : (q * d).primeFactors = insert q d.primeFactors := by
          rw [Nat.primeFactors_mul hq.ne_zero hd_pos.ne', hq.primeFactors, Finset.singleton_union]
        have hq_not_pf : q ∉ d.primeFactors := by
          intro hmem
          have hqd_dvd : q ∣ d := Nat.dvd_of_mem_primeFactors hmem
          exact hq.not_dvd_one (hcop_qd.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hqd_dvd)
        rw [hpf_eq, Finset.prod_insert hq_not_pf, Nat.totient_mul hcop_qd, Nat.totient_prime hq]
        have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne_zero
        have hq_sub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq.one_le, Nat.cast_one]
        have hq1_ne : (q : ℝ) - 1 ≠ 0 := by
          have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.two_le
          linarith
        have hq_fac : (q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹)⁻¹ = (((q - 1 : ℕ) : ℝ))⁻¹ := by
          rw [hq_sub]; field_simp
        calc
          ((q * d : ℕ) : ℝ)⁻¹ * ((1 - (q : ℝ)⁻¹)⁻¹ * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹)
              = ((q : ℝ)⁻¹ * (1 - (q : ℝ)⁻¹)⁻¹) *
                  ((d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) := by push_cast; ring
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
      have hm_lt : m < Q := by have := hp.two_le; nlinarith
      have ihm := ih m hm_lt hm_pos
      have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      by_cases hpm_dvd : p ∣ m
      · have hpf_eq : Q.primeFactors = m.primeFactors := by
          rw [← hpm, Nat.primeFactors_mul hp.ne_zero hm_pos.ne', hp.primeFactors]
          ext q; simp only [Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro (rfl | hq)
            · exact Nat.mem_primeFactors.mpr ⟨hp, hpm_dvd, hm_pos.ne'⟩
            · exact hq
          · exact Or.inr
        have htot : Q.totient = p * m.totient := by
          rw [← hpm, Nat.totient_mul_of_prime_of_dvd hp hpm_dvd]
        rw [hpf_eq, htot, ← hpm]; push_cast; rw [ihm]; ring
      · have hcop : Nat.Coprime p m := (hp.coprime_iff_not_dvd).mpr hpm_dvd
        have hp_not : p ∉ m.primeFactors := fun h => hpm_dvd (Nat.dvd_of_mem_primeFactors h)
        have hpf_eq : Q.primeFactors = insert p m.primeFactors := by
          rw [← hpm, Nat.primeFactors_mul hp.ne_zero hm_pos.ne', hp.primeFactors, Finset.singleton_union]
        have htot : Q.totient = (p - 1) * m.totient := by
          rw [← hpm, Nat.totient_mul hcop, Nat.totient_prime hp]
        rw [hpf_eq, Finset.prod_insert hp_not, htot, ← hpm]
        have hpsub : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.one_le, Nat.cast_one]
        push_cast; rw [hpsub, ihm]; field_simp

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

/-- Truncated squarefree support set for primes `Ps` up to `D`. -/
noncomputable def selbergSupport (Ps : Finset ℕ) (D : ℕ) : Finset ℕ :=
  (∏ p ∈ Ps, p).divisors.filter (· ≤ D)

/-- Selberg denominator `J(Ps, D) = ∑_{k ∈ selbergSupport Ps D} 1 / φ(k)`. -/
noncomputable def selbergJ (Ps : Finset ℕ) (D : ℕ) : ℝ :=
  ∑ k ∈ selbergSupport Ps D, (Nat.totient k : ℝ)⁻¹

/-- Selberg upper-sieve weights on `selbergSupport Ps D`. -/
noncomputable def selbergLam (Ps : Finset ℕ) (D : ℕ) (d : ℕ) : ℝ :=
  ((d : ℝ) / selbergJ Ps D) *
    ∑ k ∈ (selbergSupport Ps D).filter (fun k => d ∣ k),
      ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
        (Nat.totient k : ℝ)

lemma selbergJ_ge_one {Ps : Finset ℕ} (hPs : ∀ p ∈ Ps, p.Prime) {D : ℕ} (hD : 1 ≤ D) :
    (1 : ℝ) ≤ selbergJ Ps D := by
  have hQ_pos : 0 < ∏ p ∈ Ps, p := Finset.prod_pos fun p hp => (hPs p hp).pos
  have h1 : 1 ∈ selbergSupport Ps D :=
    mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hQ_pos.ne'⟩, hD⟩
  have hle := Finset.single_le_sum (f := fun k => (Nat.totient k : ℝ)⁻¹)
    (fun k _ => inv_nonneg.mpr (Nat.cast_nonneg _)) h1
  simpa [selbergJ] using hle

lemma selberg_weights_props {Ps : Finset ℕ} (hPs : ∀ p ∈ Ps, p.Prime) {D : ℕ} (hD : 1 ≤ D) :
    let Ts := selbergSupport Ps D
    let J := selbergJ Ps D
    let lam := selbergLam Ps D
    1 ≤ J ∧
    1 ∈ Ts ∧
    (∀ g ∈ Ts, 0 < g ∧ g ≤ D ∧ g ∣ ∏ p ∈ Ps, p) ∧
    lam 1 = 1 ∧
    (∀ n : ℕ, (∀ p ∈ Ps, ¬ p ∣ n) → (∑ g ∈ Ts.filter (· ∣ n), lam g) = 1) ∧
    (∑ g₁ ∈ Ts, ∑ g₂ ∈ Ts, lam g₁ * lam g₂ / (Nat.lcm g₁ g₂ : ℝ) = 1 / J) ∧
    (∑ g ∈ Ts, |lam g| ≤ (D : ℝ) ^ 3) := by
  dsimp only
  set Qz := ∏ p ∈ Ps, p
  set Ts := selbergSupport Ps D
  set J := selbergJ Ps D
  set lam := selbergLam Ps D
  have hQz_pos : 0 < Qz := Finset.prod_pos fun p hp => (hPs p hp).pos
  have hsqf := squarefree_divisors_moebius_sum hPs
  have h1_Ts : 1 ∈ Ts := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd Qz, hQz_pos.ne'⟩, hD⟩
  have hJ_ge1 : (1 : ℝ) ≤ J := selbergJ_ge_one hPs hD
  have hJ_pos : 0 < J := lt_of_lt_of_le zero_lt_one hJ_ge1
  have hTs_mem : ∀ g ∈ Ts, 0 < g ∧ g ≤ D ∧ g ∣ Qz := by
    intro g hg
    have hg1 := Nat.mem_divisors.mp (mem_filter.mp hg).1
    exact ⟨Nat.pos_of_dvd_of_pos hg1.1 hQz_pos, (mem_filter.mp hg).2, hg1.1⟩
  have hlam1 : lam 1 = 1 := by
    dsimp [lam, selbergLam]
    have hf1 : Ts.filter (fun k => 1 ∣ k) = Ts := by ext k; simp
    rw [hf1]
    have hsq1 : ∀ k ∈ Ts,
        ((ArithmeticFunction.moebius (k / 1) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
          (Nat.totient k : ℝ) = (Nat.totient k : ℝ)⁻¹ := by
      intro k hk
      rw [Nat.div_one, ← sq, (hsqf k (mem_filter.mp hk).1).1, one_div]
    rw [Finset.sum_congr rfl hsq1, Nat.cast_one, one_div]
    exact inv_mul_cancel₀ hJ_pos.ne'
  have hcop_sum : ∀ n : ℕ, (∀ p ∈ Ps, ¬ p ∣ n) → (∑ g ∈ Ts.filter (· ∣ n), lam g) = 1 := by
    intro n hn
    have hf : Ts.filter (· ∣ n) = {1} := by
      ext g; simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨hgTs, hgn⟩
        by_contra hg1
        have hmp : g.minFac.Prime := Nat.minFac_prime hg1
        have hmd : g.minFac ∣ g := Nat.minFac_dvd g
        have hg_dvd : g ∣ Qz := (hTs_mem g hgTs).2.2
        obtain ⟨q, hqPs, hmq⟩ := (hmp.prime.dvd_finsetProd_iff _).mp (dvd_trans hmd hg_dvd)
        have hmeq : g.minFac = q := (Nat.prime_dvd_prime_iff_eq hmp (hPs q hqPs)).mp hmq
        exact hn q hqPs (hmeq ▸ dvd_trans hmd hgn)
      · rintro rfl; exact ⟨h1_Ts, one_dvd n⟩
    rw [hf, Finset.sum_singleton, hlam1]
  have hmob_inv : ∀ k₀ ∈ Ts,
      ∑ d ∈ Ts.filter (fun d => k₀ ∣ d), lam d / (d : ℝ) =
        (ArithmeticFunction.moebius k₀ : ℝ) / (J * (Nat.totient k₀ : ℝ)) := by
    intro k₀ hk₀
    have hexp_d : ∀ d ∈ Ts.filter (fun d => k₀ ∣ d),
        lam d / (d : ℝ) = J⁻¹ * ∑ k ∈ Ts.filter (fun k => d ∣ k),
          ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
            (Nat.totient k : ℝ) := by
      intro d hd
      have hd_pos : 0 < d := (hTs_mem d (mem_filter.mp hd).1).1
      have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      dsimp [lam, selbergLam]
      change ((d : ℝ) / J * ∑ k ∈ Ts.filter (fun k => d ∣ k),
        ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
          (Nat.totient k : ℝ)) / (d : ℝ) = _
      field_simp
    rw [Finset.sum_congr rfl hexp_d, ← Finset.mul_sum]
    have hswap :
        (∑ d ∈ Ts.filter (fun d => k₀ ∣ d),
          ∑ k ∈ Ts.filter (fun k => d ∣ k),
            ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
              (Nat.totient k : ℝ)) =
        ∑ k ∈ Ts.filter (fun k => k₀ ∣ k),
          ((ArithmeticFunction.moebius k : ℝ) / (Nat.totient k : ℝ)) *
            ∑ d ∈ Ts.filter (fun d => k₀ ∣ d ∧ d ∣ k),
              (ArithmeticFunction.moebius (k / d) : ℝ) := by
      trans (∑ d ∈ Ts.filter (fun d => k₀ ∣ d),
        ∑ k ∈ Ts.filter (fun k => k₀ ∣ k),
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
        have hf_eq : (Ts.filter (fun d => k₀ ∣ d)).filter (fun d => d ∣ k) =
            Ts.filter (fun d => k₀ ∣ d ∧ d ∣ k) := by ext d; simp only [mem_filter]; tauto
        rw [hf_eq]
        refine Finset.sum_congr rfl fun d _ => by ring
    rw [hswap]
    have hinner_k : ∀ k ∈ Ts.filter (fun k => k₀ ∣ k),
        ((ArithmeticFunction.moebius k : ℝ) / (Nat.totient k : ℝ)) *
          (∑ d ∈ Ts.filter (fun d => k₀ ∣ d ∧ d ∣ k),
            (ArithmeticFunction.moebius (k / d) : ℝ)) =
        if k = k₀ then (ArithmeticFunction.moebius k₀ : ℝ) / (Nat.totient k₀ : ℝ) else 0 := by
      intro k hk
      have hkTs : k ∈ Ts := (mem_filter.mp hk).1
      have hkQz : k ∈ Qz.divisors := (mem_filter.mp hkTs).1
      have hk_le_D : k ≤ D := (mem_filter.mp hkTs).2
      have hk_pos : 0 < k := (hTs_mem k hkTs).1
      have hk₀k : k₀ ∣ k := (mem_filter.mp hk).2
      have hk₀_pos : 0 < k₀ := Nat.pos_of_dvd_of_pos hk₀k hk_pos
      let m := k / k₀
      have hkm : k₀ * m = k := Nat.mul_div_cancel' hk₀k
      have hm_pos : 0 < m := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hkm; omega
      have hm_mem_Qz : m ∈ Qz.divisors :=
        Nat.mem_divisors.mpr ⟨dvd_trans ⟨k₀, by rw [Nat.mul_comm]; exact hkm.symm⟩ (Nat.mem_divisors.mp hkQz).1,
          hQz_pos.ne'⟩
      have hbij_j :
          (∑ d ∈ Ts.filter (fun d => k₀ ∣ d ∧ d ∣ k), (ArithmeticFunction.moebius (k / d) : ℝ)) =
          ∑ j ∈ m.divisors, (ArithmeticFunction.moebius j : ℝ) := by
        refine Finset.sum_nbij (fun d => k / d) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro d hd
          obtain ⟨_, hk₀d, hdk⟩ := mem_filter.mp hd
          obtain ⟨a, rfl⟩ := hk₀d
          have ham : a ∣ m := (Nat.mul_dvd_mul_iff_left hk₀_pos).mp (hkm ▸ hdk)
          have hdiv_eq : k / (k₀ * a) = m / a := by rw [← hkm, Nat.mul_div_mul_left _ _ hk₀_pos]
          rw [hdiv_eq]
          exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd ham, hm_pos.ne'⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          dsimp only at heq
          have hm1 : d₁ * (k / d₁) = k := Nat.mul_div_cancel' (mem_filter.mp hd₁).2.2
          have hm2 : d₂ * (k / d₂) = k := Nat.mul_div_cancel' (mem_filter.mp hd₂).2.2
          have hqd_pos : 0 < k / d₂ := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hm2; omega
          rw [heq] at hm1
          exact Nat.eq_of_mul_eq_mul_right hqd_pos (hm1.trans hm2.symm)
        · intro j hj
          have hjm : j ∣ m := (Nat.mem_divisors.mp hj).1
          let d := k₀ * (m / j)
          have hmj : j * (m / j) = m := Nat.mul_div_cancel' hjm
          have hdj : d * j = k := by
            dsimp [d]; calc k₀ * (m / j) * j = k₀ * (j * (m / j)) := by ring
              _ = k₀ * m := by rw [hmj]
              _ = k := hkm
          have hdk : d ∣ k := ⟨j, hdj.symm⟩
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdk hk_pos
          have hdTs : d ∈ Ts := mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨dvd_trans hdk (Nat.mem_divisors.mp hkQz).1, hQz_pos.ne'⟩,
              (Nat.le_of_dvd hk_pos hdk).trans hk_le_D⟩
          refine ⟨d, mem_coe.mpr (mem_filter.mpr ⟨hdTs, ⟨m / j, rfl⟩, hdk⟩), ?_⟩
          dsimp only; rw [← hdj, Nat.mul_div_cancel_left j hd_pos]
      rw [hbij_j, (hsqf m hm_mem_Qz).2.1]
      by_cases hkeq : k = k₀
      · subst hkeq
        have hm1 : m = 1 := Nat.div_self hk₀_pos
        rw [if_pos hm1, if_pos rfl, mul_one]
      · have hm_ne1 : m ≠ 1 := fun hm1 => by rw [hm1, mul_one] at hkm; exact hkeq hkm.symm
        rw [if_neg hm_ne1, if_neg hkeq, mul_zero]
    rw [Finset.sum_congr rfl hinner_k, Finset.sum_ite_eq' (Ts.filter (fun k => k₀ ∣ k)) k₀,
      if_pos (mem_filter.mpr ⟨hk₀, dvd_rfl⟩)]
    ring
  have hquad_eq : ∑ g₁ ∈ Ts, ∑ g₂ ∈ Ts, lam g₁ * lam g₂ / (Nat.lcm g₁ g₂ : ℝ) = 1 / J := by
    have hlcm_gcd : ∀ d₁ ∈ Ts, ∀ d₂ ∈ Ts,
        lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) =
        ∑ k ∈ Ts,
          if k ∣ d₁ ∧ k ∣ d₂ then (Nat.totient k : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ))
          else 0 := by
      intro d₁ hd₁ d₂ hd₂
      have hd₁_pos : 0 < d₁ := (hTs_mem d₁ hd₁).1
      have hd₂_pos : 0 < d₂ := (hTs_mem d₂ hd₂).1
      have hg_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd₁_pos
      have hl_pos : 0 < Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd₁_pos.ne' hd₂_pos.ne')
      have hmul_gl : (Nat.gcd d₁ d₂ : ℝ) * (Nat.lcm d₁ d₂ : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
      have htot_sum : (Nat.gcd d₁ d₂ : ℝ) =
          ∑ k ∈ Ts, if k ∣ d₁ ∧ k ∣ d₂ then (Nat.totient k : ℝ) else 0 := by
        have h1 : (Nat.gcd d₁ d₂ : ℝ) = ∑ k ∈ (Nat.gcd d₁ d₂).divisors, (Nat.totient k : ℝ) := by
          exact_mod_cast (Nat.sum_totient (Nat.gcd d₁ d₂)).symm
        rw [h1, ← Finset.sum_filter]
        congr 1; ext k; simp only [Ts, selbergSupport, mem_filter, Nat.mem_divisors]
        constructor
        · rintro ⟨hkg, _⟩
          have hkd₁ : k ∣ d₁ := dvd_trans hkg (Nat.gcd_dvd_left d₁ d₂)
          have hkd₂ : k ∣ d₂ := dvd_trans hkg (Nat.gcd_dvd_right d₁ d₂)
          exact ⟨⟨⟨dvd_trans hkd₁ (hTs_mem d₁ hd₁).2.2, hQz_pos.ne'⟩,
            (Nat.le_of_dvd hd₁_pos hkd₁).trans (hTs_mem d₁ hd₁).2.1⟩, hkd₁, hkd₂⟩
        · rintro ⟨_, hkd₁, hkd₂⟩
          exact ⟨Nat.dvd_gcd hkd₁ hkd₂, hg_pos.ne'⟩
      have hdiv_lcm : (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) =
          (Nat.gcd d₁ d₂ : ℝ) / ((d₁ : ℝ) * (d₂ : ℝ)) := by
        have hd1_ne : (d₁ : ℝ) ≠ 0 := by exact_mod_cast hd₁_pos.ne'
        have hd2_ne : (d₂ : ℝ) ≠ 0 := by exact_mod_cast hd₂_pos.ne'
        have hl_ne : (Nat.lcm d₁ d₂ : ℝ) ≠ 0 := by exact_mod_cast hl_pos.ne'
        field_simp; linarith [hmul_gl]
      calc lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
          = lam d₁ * lam d₂ * ((1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) := by ring
        _ = (Nat.gcd d₁ d₂ : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) := by rw [hdiv_lcm]; ring
        _ = ∑ k ∈ Ts,
              if k ∣ d₁ ∧ k ∣ d₂ then (Nat.totient k : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ))
              else 0 := by
            rw [htot_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => ?_; split_ifs <;> ring
    have h1 : (∑ d₁ ∈ Ts, ∑ d₂ ∈ Ts, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)) =
        ∑ k ∈ Ts, (Nat.totient k : ℝ) * (∑ d ∈ Ts.filter (fun d => k ∣ d), lam d / (d : ℝ)) ^ 2 := by
      rw [Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl (hlcm_gcd d₁ hd₁)]
      trans (∑ d₁ ∈ Ts, ∑ k ∈ Ts, ∑ d₂ ∈ Ts,
        if k ∣ d₁ ∧ k ∣ d₂ then (Nat.totient k : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0)
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsum_flt_k : (∑ d ∈ Ts.filter (fun d => k ∣ d), lam d / (d : ℝ)) =
            ∑ d ∈ Ts, if k ∣ d then lam d / (d : ℝ) else 0 := Finset.sum_filter _ _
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
    have hdiag_k : ∀ k ∈ Ts,
        (Nat.totient k : ℝ) * (∑ d ∈ Ts.filter (fun d => k ∣ d), lam d / (d : ℝ)) ^ 2 =
          (J ^ 2)⁻¹ * (Nat.totient k : ℝ)⁻¹ := by
      intro k hk
      rw [hmob_inv k hk]
      have hk_pos : 0 < k := (hTs_mem k hk).1
      have hphi_ne : (Nat.totient k : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hk_pos).ne'
      have hmsq : (ArithmeticFunction.moebius k : ℝ) ^ 2 = 1 := (hsqf k (mem_filter.mp hk).1).1
      rw [div_pow, hmsq]; field_simp
    rw [Finset.sum_congr rfl hdiag_k, ← Finset.mul_sum]
    change (J ^ 2)⁻¹ * J = 1 / J
    field_simp
  have hTs_sub : Ts ⊆ Icc 1 D := fun d hd => mem_Icc.mpr ⟨(hTs_mem d hd).1, (hTs_mem d hd).2.1⟩
  have hlam_abs : ∀ d ∈ Ts, |lam d| ≤ (D : ℝ) ^ 2 := by
    intro d hd
    have hd_le : (d : ℝ) ≤ (D : ℝ) := by exact_mod_cast (hTs_mem d hd).2.1
    dsimp [lam, selbergLam]
    rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg d), abs_of_pos hJ_pos]
    have hdJ_le : (d : ℝ) / J ≤ (D : ℝ) := (div_le_iff₀ hJ_pos).mpr (by nlinarith)
    have hsum_abs :
        |∑ k ∈ Ts.filter (fun k => d ∣ k),
          ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
            (Nat.totient k : ℝ)| ≤ (D : ℝ) := by
      calc |∑ k ∈ Ts.filter (fun k => d ∣ k),
              ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
                (Nat.totient k : ℝ)|
          ≤ ∑ k ∈ Ts.filter (fun k => d ∣ k),
              |((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
                (Nat.totient k : ℝ)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Ts.filter (fun k => d ∣ k), (1 : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hkTs := (mem_filter.mp hk).1
            have hkQz := (mem_filter.mp hkTs).1
            have hdk := (mem_filter.mp hk).2
            have hk_pos : 0 < k := (hTs_mem k hkTs).1
            have hphi_ge1 : (1 : ℝ) ≤ (Nat.totient k : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk_pos
            have hkd_Qz : k / d ∈ Qz.divisors :=
              Nat.mem_divisors.mpr ⟨dvd_trans (Nat.div_dvd_of_dvd hdk) (hTs_mem k hkTs).2.2, hQz_pos.ne'⟩
            have hm1 : |(ArithmeticFunction.moebius (k / d) : ℝ)| = 1 :=
              sq_eq_one_iff.mp (hsqf (k / d) hkd_Qz).1 |>.elim (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
            have hm2 : |(ArithmeticFunction.moebius k : ℝ)| = 1 :=
              sq_eq_one_iff.mp (hsqf k hkQz).1 |>.elim (fun h => by rw [h]; simp) (fun h => by rw [h]; simp)
            rw [abs_div, abs_mul, hm1, hm2, mul_one, abs_of_pos (by linarith)]
            exact div_le_one_of_le₀ hphi_ge1 (by positivity)
        _ = ((Ts.filter (fun k => d ∣ k)).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (D : ℝ) := by
            have hcard : (Ts.filter (fun k => d ∣ k)).card ≤ D :=
              ((Finset.card_le_card (Finset.filter_subset _ Ts)).trans (Finset.card_le_card hTs_sub)).trans (by simp)
            exact_mod_cast hcard
    calc ((d : ℝ) / J) * |∑ k ∈ Ts.filter (fun k => d ∣ k),
            ((ArithmeticFunction.moebius (k / d) : ℝ) * (ArithmeticFunction.moebius k : ℝ)) /
              (Nat.totient k : ℝ)|
        ≤ (D : ℝ) * (D : ℝ) := mul_le_mul hdJ_le hsum_abs (abs_nonneg _) (by positivity)
      _ = (D : ℝ) ^ 2 := by ring
  have hsum_lam_abs : ∑ d ∈ Ts, |lam d| ≤ (D : ℝ) ^ 3 := by
    calc ∑ d ∈ Ts, |lam d| ≤ ∑ _d ∈ Ts, (D : ℝ) ^ 2 := Finset.sum_le_sum hlam_abs
      _ = (Ts.card : ℝ) * (D : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (D : ℝ) * (D : ℝ) ^ 2 := by
          have hc : Ts.card ≤ D := (Finset.card_le_card hTs_sub).trans (by simp)
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = (D : ℝ) ^ 3 := by ring
  exact ⟨hJ_ge1, h1_Ts, hTs_mem, hlam1, hcop_sum, hquad_eq, hsum_lam_abs⟩

lemma selbergJ_union_le_mul {P0 P1 : Finset ℕ} (hP0 : ∀ p ∈ P0, p.Prime)
    (hP1 : ∀ p ∈ P1, p.Prime) (hdisj : Disjoint P0 P1) (D : ℕ) :
    selbergJ (P0 ∪ P1) D ≤ selbergJ P0 D * selbergJ P1 D := by
  set Q0 := ∏ p ∈ P0, p
  set Q1 := ∏ p ∈ P1, p
  have hQ0_pos : 0 < Q0 := Finset.prod_pos fun p hp => (hP0 p hp).pos
  have hQ1_pos : 0 < Q1 := Finset.prod_pos fun p hp => (hP1 p hp).pos
  have hcopQ : Q0.Coprime Q1 := by
    apply Nat.Coprime.prod_left; intro p hp
    apply Nat.Coprime.prod_right; intro q hq
    exact (Nat.coprime_primes (hP0 p hp) (hP1 q hq)).mpr (fun heq => Finset.disjoint_left.mp hdisj hp (heq ▸ hq))
  have hQ01 : ∏ p ∈ P0 ∪ P1, p = Q0 * Q1 := Finset.prod_union hdisj
  have hdecomp : ∀ k ∈ selbergSupport (P0 ∪ P1) D,
      k.gcd Q0 * k.gcd Q1 = k ∧ (k.gcd Q0).Coprime (k.gcd Q1) ∧
      k.gcd Q0 ∈ selbergSupport P0 D ∧ k.gcd Q1 ∈ selbergSupport P1 D := by
    intro k hk
    have hk_dvd : k ∣ Q0 * Q1 := by
      have h := (Nat.mem_divisors.mp (mem_filter.mp hk).1).1
      rwa [hQ01] at h
    have hk_le : k ≤ D := (mem_filter.mp hk).2
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hk_dvd (Nat.mul_pos hQ0_pos hQ1_pos)
    have hcop_g : (k.gcd Q0).Coprime (k.gcd Q1) :=
      hcopQ.coprime_dvd_left (Nat.gcd_dvd_right k Q0) |>.coprime_dvd_right (Nat.gcd_dvd_right k Q1)
    have hmul : k.gcd Q0 * k.gcd Q1 = k :=
      (Nat.Coprime.gcd_mul k hcopQ).symm.trans (Nat.gcd_eq_left hk_dvd)
    have h0_mem : k.gcd Q0 ∈ selbergSupport P0 D :=
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k Q0, hQ0_pos.ne'⟩,
        (Nat.le_of_dvd hk_pos (Nat.gcd_dvd_left k Q0)).trans hk_le⟩
    have h1_mem : k.gcd Q1 ∈ selbergSupport P1 D :=
      mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k Q1, hQ1_pos.ne'⟩,
        (Nat.le_of_dvd hk_pos (Nat.gcd_dvd_left k Q1)).trans hk_le⟩
    exact ⟨hmul, hcop_g, h0_mem, h1_mem⟩
  dsimp only [selbergJ]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  let f : ℕ → ℕ × ℕ := fun k => (k.gcd Q0, k.gcd Q1)
  have hf_inj : Set.InjOn f (selbergSupport (P0 ∪ P1) D : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    have h1 := (hdecomp k₁ hk₁).1
    have h2 := (hdecomp k₂ hk₂).1
    have hf1 : k₁.gcd Q0 = k₂.gcd Q0 := congrArg Prod.fst heq
    have hf2 : k₁.gcd Q1 = k₂.gcd Q1 := congrArg Prod.snd heq
    rw [← h1, ← h2, hf1, hf2]
  have hf_sub : (selbergSupport (P0 ∪ P1) D).image f ⊆ selbergSupport P0 D ×ˢ selbergSupport P1 D := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨(hdecomp k hk).2.2.1, (hdecomp k hk).2.2.2⟩
  have hsum_img : ∑ k ∈ selbergSupport (P0 ∪ P1) D, (Nat.totient k : ℝ)⁻¹ =
      ∑ p ∈ (selbergSupport (P0 ∪ P1) D).image f, (Nat.totient p.1 : ℝ)⁻¹ * (Nat.totient p.2 : ℝ)⁻¹ := by
    rw [Finset.sum_image hf_inj]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hmul, hcop, _, _⟩ := hdecomp k hk
    have htot : Nat.totient k = Nat.totient (k.gcd Q0) * Nat.totient (k.gcd Q1) := by
      conv_lhs => rw [← hmul]
      exact Nat.totient_mul hcop
    dsimp only [f]
    rw [htot, Nat.cast_mul, mul_inv]
  rw [hsum_img]
  exact Finset.sum_le_sum_of_subset_of_nonneg hf_sub (fun _ _ _ => by positivity)

lemma selbergJ_coprime_ge {D : ℕ} (hD : 2 ≤ D) (Q : ℕ) (hQ : 0 < Q) :
    Real.log (D : ℝ) ≤
      selbergJ (((range (D + 1)).filter Nat.Prime).filter (fun p => ¬ p ∣ Q)) D *
        ((Q : ℝ) / (Q.totient : ℝ)) := by
  let Pz := ((range (D + 1)).filter Nat.Prime).filter (fun p => ¬ p ∣ Q)
  have hPz : ∀ p ∈ Pz, p.Prime := fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2
  have hPz_ndvd : ∀ p ∈ Pz, ¬ p ∣ Q := fun _ hp => (mem_filter.mp hp).2
  let Qz := ∏ p ∈ Pz, p
  have hQz_pos : 0 < Qz := Finset.prod_pos fun p hp => (hPz p hp).pos
  have hsqf := squarefree_divisors_moebius_sum hPz
  let Tz := selbergSupport Pz D
  let radQ : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ∣ Q), p
  have hradQ_dvd : ∀ n : ℕ, radQ n ∣ n := fun n =>
    dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)) (Nat.prod_primeFactors_dvd n)
  have hradQ_mem : ∀ n ∈ Icc 1 D, radQ n ∈ Tz := by
    intro n hn
    have hnI := mem_Icc.mp hn
    have hpf_sub : n.primeFactors.filter (fun p => ¬ p ∣ Q) ⊆ Pz := by
      intro p hp
      obtain ⟨hpn, hndvd⟩ := mem_filter.mp hp
      have hpp := Nat.prime_of_mem_primeFactors hpn
      have hple := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hpn)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hpp⟩, hndvd⟩
    have hdvd_Qz : radQ n ∣ Qz := Finset.prod_dvd_prod_of_subset _ _ _ hpf_sub
    have hle_D : radQ n ≤ D := (Nat.le_of_dvd (by omega) (hradQ_dvd n)).trans hnI.2
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd_Qz, hQz_pos.ne'⟩, hle_D⟩
  have hpart_D : Icc 1 D = Tz.biUnion (fun k => (Icc 1 D).filter (fun n => radQ n = k)) := by
    ext n; simp only [mem_biUnion, mem_filter]
    exact ⟨fun hn => ⟨radQ n, hradQ_mem n hn, hn, rfl⟩, fun ⟨_, _, hn, _⟩ => hn⟩
  have hpw_D : (Tz : Set ℕ).PairwiseDisjoint (fun k => (Icc 1 D).filter (fun n => radQ n = k)) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro n h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hfiber : ∀ k ∈ Tz,
      ∑ n ∈ (Icc 1 D).filter (fun n => radQ n = k), (n : ℝ)⁻¹ ≤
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
    let Ak := ((Icc 1 D).filter (fun n => radQ n = k)).image (fun n => n / k)
    have hAk_sub : Ak ⊆ Icc 1 D := by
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
    have hinj_k : Set.InjOn (fun n => n / k) (((Icc 1 D).filter (fun n => radQ n = k)) : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ hdiv
      dsimp only at hdiv
      have hd1 : k ∣ n₁ := (mem_filter.mp (mem_coe.mp hn₁)).2 ▸ hradQ_dvd n₁
      have hd2 : k ∣ n₂ := (mem_filter.mp (mem_coe.mp hn₂)).2 ▸ hradQ_dvd n₂
      calc n₁ = k * (n₁ / k) := (Nat.mul_div_cancel' hd1).symm
        _ = k * (n₂ / k) := by rw [hdiv]
        _ = n₂ := Nat.mul_div_cancel' hd2
    have hfac_k : ∑ n ∈ (Icc 1 D).filter (fun n => radQ n = k), (n : ℝ)⁻¹ =
        (k : ℝ)⁻¹ * ∑ m ∈ Ak, (m : ℝ)⁻¹ := by
      rw [Finset.sum_image hinj_k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hdvd_kn : k ∣ n := (mem_filter.mp hn).2 ▸ hradQ_dvd n
      have hmul : (n : ℝ) = (k : ℝ) * ((n / k : ℕ) : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hdvd_kn).symm
      rw [hmul, mul_inv]
    rw [hfac_k]
    have hsm := smooth_recip_sum_le (k.primeFactors ∪ Q.primeFactors)
      (fun p hp => by rcases mem_union.mp hp with h | h <;> exact Nat.prime_of_mem_primeFactors h)
      D Ak hAk_sub hAk_smooth
    rw [Finset.prod_union hdisj_pf] at hsm
    calc (k : ℝ)⁻¹ * ∑ m ∈ Ak, (m : ℝ)⁻¹
        ≤ (k : ℝ)⁻¹ * ((∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) *
            (∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹)) := mul_le_mul_of_nonneg_left hsm (by positivity)
      _ = ((k : ℝ)⁻¹ * ∏ p ∈ k.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) *
            (∏ p ∈ Q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) := by ring
      _ = (Nat.totient k : ℝ)⁻¹ * ((Q : ℝ) / (Q.totient : ℝ)) := by
          rw [(hsqf k hkQz).2.2, prod_inv_one_sub_primeFactors Q hQ]
  calc Real.log (D : ℝ) ≤ ∑ n ∈ Icc 1 D, (n : ℝ)⁻¹ := log_le_harmonic (by omega)
    _ = ∑ k ∈ Tz, ∑ n ∈ (Icc 1 D).filter (fun n => radQ n = k), (n : ℝ)⁻¹ := by
      conv_lhs => rw [hpart_D]; exact Finset.sum_biUnion hpw_D
    _ ≤ ∑ k ∈ Tz, (Nat.totient k : ℝ)⁻¹ * ((Q : ℝ) / (Q.totient : ℝ)) := Finset.sum_le_sum hfiber
    _ = selbergJ Pz D * ((Q : ℝ) / (Q.totient : ℝ)) := (Finset.sum_mul _ _ _).symm

/-- Double-Selberg upper bound for the `h = 0` main term on an AP `(A, B]` with `gcd(n, H) = 1`.
Eliminates both primes not dividing `H*d` (already weighted by `lam0`) and primes dividing `H` not `d`
(via auxiliary Selberg weights `lam1`), giving the exact `1 / (φ(d) * log D)` factor! -/
theorem double_selberg_ap_coprime_bound
    {A B H d u D : ℕ} (hAB : A ≤ B) (hH : 0 < H) (hd : 0 < d) (hD : 2 ≤ D) :
    let P0 := ((range (D + 1)).filter Nat.Prime).filter (fun t => ¬ t ∣ H * d)
    let T0 := selbergSupport P0 D
    let lam0 := selbergLam P0 D
    ∑ n ∈ (Ioc A B).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H),
        (∑ g ∈ T0.filter (· ∣ n), lam0 g) ^ 2 ≤
      ((B - A : ℕ) : ℝ) / ((d.totient : ℝ) * Real.log (D : ℝ)) + (D : ℝ) ^ 12 := by
  dsimp only
  set P0 := ((range (D + 1)).filter Nat.Prime).filter (fun t => ¬ t ∣ H * d)
  set P1 := ((range (D + 1)).filter Nat.Prime).filter (fun t => t ∣ H ∧ ¬ t ∣ d)
  set P01 := ((range (D + 1)).filter Nat.Prime).filter (fun t => ¬ t ∣ d)
  have hP0 : ∀ p ∈ P0, p.Prime := fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2
  have hP1 : ∀ p ∈ P1, p.Prime := fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2
  have hdisj : Disjoint P0 P1 := by
    rw [Finset.disjoint_left]
    intro p hp0 hp1
    have hndvd : ¬ p ∣ H * d := (mem_filter.mp hp0).2
    have hdvdH : p ∣ H := (mem_filter.mp hp1).2.1
    exact hndvd (dvd_mul_of_dvd_left hdvdH d)
  have hunion : P0 ∪ P1 = P01 := by
    ext p
    simp only [P0, P1, P01, mem_union, mem_filter, mem_range]
    constructor
    · rintro (⟨⟨hr, hp⟩, hnd⟩ | ⟨⟨hr, hp⟩, _, hnd⟩)
      · exact ⟨⟨hr, hp⟩, fun hdvd => hnd (dvd_mul_of_dvd_right hdvd H)⟩
      · exact ⟨⟨hr, hp⟩, hnd⟩
    · rintro ⟨⟨hr, hp⟩, hnd⟩
      by_cases hpH : p ∣ H
      · exact Or.inr ⟨⟨hr, hp⟩, hpH, hnd⟩
      · refine Or.inl ⟨⟨hr, hp⟩, fun hdvd => ?_⟩
        rcases hp.dvd_mul.mp hdvd with h1 | h2
        · exact hpH h1
        · exact hnd h2
  set T0 := selbergSupport P0 D
  set T1 := selbergSupport P1 D
  set J0 := selbergJ P0 D
  set J1 := selbergJ P1 D
  set lam0 := selbergLam P0 D
  set lam1 := selbergLam P1 D
  obtain ⟨hJ0_ge1, _, hT0_mem, _, _, hquad0, hL1_0⟩ := selberg_weights_props hP0 (by omega : 1 ≤ D)
  obtain ⟨hJ1_ge1, _, hT1_mem, _, hcop1, hquad1, hL1_1⟩ := selberg_weights_props hP1 (by omega : 1 ≤ D)
  have hJ0_pos : 0 < J0 := lt_of_lt_of_le zero_lt_one hJ0_ge1
  have hJ1_pos : 0 < J1 := lt_of_lt_of_le zero_lt_one hJ1_ge1
  -- Step 1: Multiply by `(∑ h ∈ T1.filter (· ∣ n), lam1 h) ^ 2 = 1` on `n.Coprime H`, then drop `n.Coprime H`.
  have hstep1 :
      ∑ n ∈ (Ioc A B).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H),
        (∑ g ∈ T0.filter (· ∣ n), lam0 g) ^ 2 ≤
      ∑ n ∈ (Ioc A B).filter (fun n => n ≡ u [MOD d]),
        (∑ g ∈ T0.filter (· ∣ n), lam0 g) ^ 2 * (∑ h ∈ T1.filter (· ∣ n), lam1 h) ^ 2 := by
    have heq :
        ∑ n ∈ (Ioc A B).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H),
          (∑ g ∈ T0.filter (· ∣ n), lam0 g) ^ 2 =
        ∑ n ∈ (Ioc A B).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H),
          (∑ g ∈ T0.filter (· ∣ n), lam0 g) ^ 2 * (∑ h ∈ T1.filter (· ∣ n), lam1 h) ^ 2 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hcopH : n.Coprime H := (mem_filter.mp hn).2.2
      have hsum1 : ∑ h ∈ T1.filter (· ∣ n), lam1 h = 1 := by
        apply hcop1
        intro p hp hpn
        have hpp : p.Prime := hP1 p hp
        have hpH : p ∣ H := (mem_filter.mp hp).2.1
        exact hpp.not_dvd_one (hcopH.gcd_eq_one ▸ Nat.dvd_gcd hpn hpH)
      rw [hsum1, one_pow, mul_one]
    rw [heq]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    intro n hn
    obtain ⟨hnI, hmod, _⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨hnI, hmod⟩
  -- Step 2: Expand both squares and interchange sums.
  have hexp :
      ∑ n ∈ (Ioc A B).filter (fun n => n ≡ u [MOD d]),
        (∑ g ∈ T0.filter (· ∣ n), lam0 g) ^ 2 * (∑ h ∈ T1.filter (· ∣ n), lam1 h) ^ 2 =
      ∑ g₁ ∈ T0, ∑ g₂ ∈ T0, ∑ h₁ ∈ T1, ∑ h₂ ∈ T1,
        (lam0 g₁ * lam0 g₂) * (lam1 h₁ * lam1 h₂) *
          (((Ioc A B).filter (fun n => n ≡ u [MOD d] ∧ Nat.lcm g₁ g₂ ∣ n ∧ Nat.lcm h₁ h₂ ∣ n)).card : ℝ) := by
    have hpt : ∀ n : ℕ,
        (∑ g ∈ T0.filter (· ∣ n), lam0 g) ^ 2 * (∑ h ∈ T1.filter (· ∣ n), lam1 h) ^ 2 =
        ∑ g₁ ∈ T0, ∑ g₂ ∈ T0, ∑ h₁ ∈ T1, ∑ h₂ ∈ T1,
          if Nat.lcm g₁ g₂ ∣ n ∧ Nat.lcm h₁ h₂ ∣ n then (lam0 g₁ * lam0 g₂) * (lam1 h₁ * lam1 h₂) else 0 := by
      intro n
      have hs0 : (∑ g ∈ T0.filter (· ∣ n), lam0 g) ^ 2 =
          ∑ g₁ ∈ T0, ∑ g₂ ∈ T0, if Nat.lcm g₁ g₂ ∣ n then lam0 g₁ * lam0 g₂ else 0 := by
        rw [sq, Finset.sum_filter, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
        by_cases h1 : g₁ ∣ n <;> by_cases h2 : g₂ ∣ n
        · rw [if_pos h1, if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
        · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (dvd_trans (Nat.dvd_lcm_right g₁ g₂) h)), mul_zero]
        · rw [if_neg h1, if_neg (fun h => h1 (dvd_trans (Nat.dvd_lcm_left g₁ g₂) h)), zero_mul]
        · rw [if_neg h1, if_neg (fun h => h1 (dvd_trans (Nat.dvd_lcm_left g₁ g₂) h)), zero_mul]
      have hs1 : (∑ h ∈ T1.filter (· ∣ n), lam1 h) ^ 2 =
          ∑ h₁ ∈ T1, ∑ h₂ ∈ T1, if Nat.lcm h₁ h₂ ∣ n then lam1 h₁ * lam1 h₂ else 0 := by
        rw [sq, Finset.sum_filter, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
        by_cases h1 : h₁ ∣ n <;> by_cases h2 : h₂ ∣ n
        · rw [if_pos h1, if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
        · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (dvd_trans (Nat.dvd_lcm_right h₁ h₂) h)), mul_zero]
        · rw [if_neg h1, if_neg (fun h => h1 (dvd_trans (Nat.dvd_lcm_left h₁ h₂) h)), zero_mul]
        · rw [if_neg h1, if_neg (fun h => h1 (dvd_trans (Nat.dvd_lcm_left h₁ h₂) h)), zero_mul]
      rw [hs0, hs1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₂ _ => ?_
      by_cases h1 : Nat.lcm g₁ g₂ ∣ n <;> by_cases h2 : Nat.lcm h₁ h₂ ∣ n
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
      · rw [if_pos h1, if_neg h2, mul_zero, if_neg (fun h => h2 h.2)]
      · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]
      · rw [if_neg h1, zero_mul, if_neg (fun h => h1 h.1)]
    rw [Finset.sum_congr rfl fun n _ => hpt n]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hfeq : ((Ioc A B).filter (fun n => n ≡ u [MOD d])).filter (fun n => Nat.lcm g₁ g₂ ∣ n ∧ Nat.lcm h₁ h₂ ∣ n) =
        (Ioc A B).filter (fun n => n ≡ u [MOD d] ∧ Nat.lcm g₁ g₂ ∣ n ∧ Nat.lcm h₁ h₂ ∣ n) := by
      ext n; simp only [mem_filter]; tauto
    rw [hfeq]
  -- Step 3: Pairwise coprimality of `d`, `q0 = lcm g₁ g₂`, `q1 = lcm h₁ h₂` gives CRT count approximation.
  have hQ0_cop_d : (∏ p ∈ P0, p).Coprime d := by
    apply Nat.Coprime.prod_left; intro p hp
    exact (hP0 p hp).coprime_iff_not_dvd.mpr fun hdvd => (mem_filter.mp hp).2 (dvd_mul_of_dvd_right hdvd H)
  have hQ1_cop_d : (∏ p ∈ P1, p).Coprime d := by
    apply Nat.Coprime.prod_left; intro p hp
    exact (hP1 p hp).coprime_iff_not_dvd.mpr (mem_filter.mp hp).2.2
  have hQ0_cop_Q1 : (∏ p ∈ P0, p).Coprime (∏ p ∈ P1, p) := by
    apply Nat.Coprime.prod_left; intro p hp
    apply Nat.Coprime.prod_right; intro q hq
    exact (Nat.coprime_primes (hP0 p hp) (hP1 q hq)).mpr (fun heq => Finset.disjoint_left.mp hdisj hp (heq ▸ hq))
  have happrox : ∀ g₁ ∈ T0, ∀ g₂ ∈ T0, ∀ h₁ ∈ T1, ∀ h₂ ∈ T1,
      |(((Ioc A B).filter (fun n => n ≡ u [MOD d] ∧ Nat.lcm g₁ g₂ ∣ n ∧ Nat.lcm h₁ h₂ ∣ n)).card : ℝ) -
        ((B - A : ℕ) : ℝ) / ((d : ℝ) * (Nat.lcm g₁ g₂ : ℝ) * (Nat.lcm h₁ h₂ : ℝ))| ≤ 1 := by
    intro g₁ hg₁ g₂ hg₂ h₁ hh₁ h₂ hh₂
    set q0 := Nat.lcm g₁ g₂
    set q1 := Nat.lcm h₁ h₂
    have hq0_dvd : q0 ∣ ∏ p ∈ P0, p := Nat.lcm_dvd (hT0_mem g₁ hg₁).2.2 (hT0_mem g₂ hg₂).2.2
    have hq1_dvd : q1 ∣ ∏ p ∈ P1, p := Nat.lcm_dvd (hT1_mem h₁ hh₁).2.2 (hT1_mem h₂ hh₂).2.2
    have hq0_pos : 0 < q0 := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hT0_mem g₁ hg₁).1.ne' (hT0_mem g₂ hg₂).1.ne')
    have hq1_pos : 0 < q1 := Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hT1_mem h₁ hh₁).1.ne' (hT1_mem h₂ hh₂).1.ne')
    have hcop_q0_q1 : q0.Coprime q1 := hQ0_cop_Q1.coprime_dvd_left hq0_dvd |>.coprime_dvd_right hq1_dvd
    have hcop_d_q01 : d.Coprime (q0 * q1) :=
      (hQ0_cop_d.coprime_dvd_left hq0_dvd).symm.mul_right (hQ1_cop_d.coprime_dvd_left hq1_dvd).symm
    let r := (Nat.chineseRemainder hcop_d_q01 u 0).1
    have hr1 : r ≡ u [MOD d] := (Nat.chineseRemainder hcop_d_q01 u 0).2.1
    have hr2 : r ≡ 0 [MOD q0 * q1] := (Nat.chineseRemainder hcop_d_q01 u 0).2.2
    have hfilt_eq : (Ioc A B).filter (fun n => n ≡ u [MOD d] ∧ q0 ∣ n ∧ q1 ∣ n) =
        (Ioc A B).filter (fun n => n ≡ r [MOD d * (q0 * q1)]) := by
      ext n; simp only [mem_filter]
      constructor
      · rintro ⟨hnI, hnd, hq0n, hq1n⟩
        refine ⟨hnI, (Nat.modEq_and_modEq_iff_modEq_mul hcop_d_q01).mp ⟨hnd.trans hr1.symm, ?_⟩⟩
        have hq01n : q0 * q1 ∣ n := hcop_q0_q1.mul_dvd_of_dvd_of_dvd hq0n hq1n
        exact (Nat.modEq_zero_iff_dvd.mpr hq01n).trans hr2.symm
      · rintro ⟨hnI, hnr⟩
        obtain ⟨h1, h2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop_d_q01).mpr hnr
        have hq01n : q0 * q1 ∣ n := Nat.modEq_zero_iff_dvd.mp (h2.trans hr2)
        exact ⟨hnI, h1.trans hr1, dvd_trans (dvd_mul_right q0 q1) hq01n, dvd_trans (dvd_mul_left q1 q0) hq01n⟩
    rw [hfilt_eq]
    have hcast : ((d * (q0 * q1) : ℕ) : ℝ) = (d : ℝ) * (q0 : ℝ) * (q1 : ℝ) := by push_cast; ring
    rw [← hcast]
    exact card_Ioc_modEq_approx A B hAB (Nat.mul_pos hd (Nat.mul_pos hq0_pos hq1_pos)) r
  -- Step 4: Split into main term and remainder.
  have hmain :
      (∑ g₁ ∈ T0, ∑ g₂ ∈ T0, ∑ h₁ ∈ T1, ∑ h₂ ∈ T1,
        (lam0 g₁ * lam0 g₂) * (lam1 h₁ * lam1 h₂) *
          (((B - A : ℕ) : ℝ) / ((d : ℝ) * (Nat.lcm g₁ g₂ : ℝ) * (Nat.lcm h₁ h₂ : ℝ)))) =
      (((B - A : ℕ) : ℝ) / (d : ℝ)) / (J0 * J1) := by
    have hterm : ∀ g₁ g₂ h₁ h₂,
        (lam0 g₁ * lam0 g₂) * (lam1 h₁ * lam1 h₂) *
          (((B - A : ℕ) : ℝ) / ((d : ℝ) * (Nat.lcm g₁ g₂ : ℝ) * (Nat.lcm h₁ h₂ : ℝ))) =
        (((B - A : ℕ) : ℝ) / (d : ℝ)) *
          ((lam0 g₁ * lam0 g₂ / (Nat.lcm g₁ g₂ : ℝ)) * (lam1 h₁ * lam1 h₂ / (Nat.lcm h₁ h₂ : ℝ))) := by
      intro g₁ g₂ h₁ h₂; ring
    simp_rw [hterm]
    trans (((B - A : ℕ) : ℝ) / (d : ℝ)) *
        ((∑ g₁ ∈ T0, ∑ g₂ ∈ T0, lam0 g₁ * lam0 g₂ / (Nat.lcm g₁ g₂ : ℝ)) *
         (∑ h₁ ∈ T1, ∑ h₂ ∈ T1, lam1 h₁ * lam1 h₂ / (Nat.lcm h₁ h₂ : ℝ)))
    · rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g₂ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
    · rw [show (∑ g₁ ∈ T0, ∑ g₂ ∈ T0, lam0 g₁ * lam0 g₂ / (Nat.lcm g₁ g₂ : ℝ)) = 1 / J0 from hquad0,
          show (∑ h₁ ∈ T1, ∑ h₂ ∈ T1, lam1 h₁ * lam1 h₂ / (Nat.lcm h₁ h₂ : ℝ)) = 1 / J1 from hquad1]
      ring
  have hrem :
      (∑ g₁ ∈ T0, ∑ g₂ ∈ T0, ∑ h₁ ∈ T1, ∑ h₂ ∈ T1,
        (lam0 g₁ * lam0 g₂) * (lam1 h₁ * lam1 h₂) *
          (((Ioc A B).filter (fun n => n ≡ u [MOD d] ∧ Nat.lcm g₁ g₂ ∣ n ∧ Nat.lcm h₁ h₂ ∣ n)).card : ℝ)) -
      (∑ g₁ ∈ T0, ∑ g₂ ∈ T0, ∑ h₁ ∈ T1, ∑ h₂ ∈ T1,
        (lam0 g₁ * lam0 g₂) * (lam1 h₁ * lam1 h₂) *
          (((B - A : ℕ) : ℝ) / ((d : ℝ) * (Nat.lcm g₁ g₂ : ℝ) * (Nat.lcm h₁ h₂ : ℝ)))) ≤
      (D : ℝ) ^ 12 := by
    have hdiff :
        (∑ g₁ ∈ T0, ∑ g₂ ∈ T0, ∑ h₁ ∈ T1, ∑ h₂ ∈ T1,
          (lam0 g₁ * lam0 g₂) * (lam1 h₁ * lam1 h₂) *
            (((Ioc A B).filter (fun n => n ≡ u [MOD d] ∧ Nat.lcm g₁ g₂ ∣ n ∧ Nat.lcm h₁ h₂ ∣ n)).card : ℝ)) -
        (∑ g₁ ∈ T0, ∑ g₂ ∈ T0, ∑ h₁ ∈ T1, ∑ h₂ ∈ T1,
          (lam0 g₁ * lam0 g₂) * (lam1 h₁ * lam1 h₂) *
            (((B - A : ℕ) : ℝ) / ((d : ℝ) * (Nat.lcm g₁ g₂ : ℝ) * (Nat.lcm h₁ h₂ : ℝ)))) =
        ∑ g₁ ∈ T0, ∑ g₂ ∈ T0, ∑ h₁ ∈ T1, ∑ h₂ ∈ T1,
          (lam0 g₁ * lam0 g₂) * (lam1 h₁ * lam1 h₂) *
            ((((Ioc A B).filter (fun n => n ≡ u [MOD d] ∧ Nat.lcm g₁ g₂ ∣ n ∧ Nat.lcm h₁ h₂ ∣ n)).card : ℝ) -
              ((B - A : ℕ) : ℝ) / ((d : ℝ) * (Nat.lcm g₁ g₂ : ℝ) * (Nat.lcm h₁ h₂ : ℝ))) := by
      simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    rw [hdiff]
    calc _ ≤ ∑ g₁ ∈ T0, ∑ g₂ ∈ T0, ∑ h₁ ∈ T1, ∑ h₂ ∈ T1,
              (|lam0 g₁| * |lam0 g₂|) * (|lam1 h₁| * |lam1 h₂|) := by
            refine Finset.sum_le_sum fun g₁ hg₁ => Finset.sum_le_sum fun g₂ hg₂ =>
              Finset.sum_le_sum fun h₁ hh₁ => Finset.sum_le_sum fun h₂ hh₂ => ?_
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul, abs_mul, abs_mul]
            exact mul_le_of_le_one_right
              (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
              (happrox g₁ hg₁ g₂ hg₂ h₁ hh₁ h₂ hh₂)
      _ = (∑ g ∈ T0, |lam0 g|) ^ 2 * (∑ h ∈ T1, |lam1 h|) ^ 2 := by
            rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun g₁ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun g₂ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun h₁ _ => ?_
            rw [Finset.mul_sum]
      _ ≤ ((D : ℝ) ^ 3) ^ 2 * ((D : ℝ) ^ 3) ^ 2 := by
            exact mul_le_mul (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hL1_0 2)
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hL1_1 2)
              (sq_nonneg _) (sq_nonneg _)
      _ = (D : ℝ) ^ 12 := by ring
  -- Step 5: Combine `J01 ≤ J0 * J1` and `log D ≤ J01 * (d / φ(d))`.
  have hmain_le : (((B - A : ℕ) : ℝ) / (d : ℝ)) / (J0 * J1) ≤
      ((B - A : ℕ) : ℝ) / ((d.totient : ℝ) * Real.log (D : ℝ)) := by
    have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < D by omega))
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hphi_posR : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd
    have hJ01_le : selbergJ P01 D ≤ J0 * J1 := by
      rw [← hunion]; exact selbergJ_union_le_mul hP0 hP1 hdisj D
    have hlog_le : Real.log (D : ℝ) ≤ selbergJ P01 D * ((d : ℝ) / (d.totient : ℝ)) :=
      selbergJ_coprime_ge hD d hd
    have hlb : (d.totient : ℝ) * Real.log (D : ℝ) / (d : ℝ) ≤ J0 * J1 := by
      have h1 : Real.log (D : ℝ) ≤ (J0 * J1) * ((d : ℝ) / (d.totient : ℝ)) :=
        hlog_le.trans (mul_le_mul_of_nonneg_right hJ01_le (by positivity))
      have h1' : Real.log (D : ℝ) ≤ (J0 * J1 * (d : ℝ)) / (d.totient : ℝ) := by
        simpa [mul_div_assoc] using h1
      have h2 : Real.log (D : ℝ) * (d.totient : ℝ) ≤ J0 * J1 * (d : ℝ) :=
        (le_div_iff₀ hphi_posR).mp h1'
      rw [div_le_iff₀ hd_posR]
      linarith
    have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ ((B - A : ℕ) : ℝ) / (d : ℝ))
      (by positivity : (0 : ℝ) < (d.totient : ℝ) * Real.log (D : ℝ) / (d : ℝ)) hlb
    have heq : (((B - A : ℕ) : ℝ) / (d : ℝ)) / ((d.totient : ℝ) * Real.log (D : ℝ) / (d : ℝ)) =
        ((B - A : ℕ) : ℝ) / ((d.totient : ℝ) * Real.log (D : ℝ)) := by
      field_simp [hd_posR.ne', hphi_posR.ne', hlogD_pos.ne']
    linarith [hdiv, heq]
  linarith [hstep1, hexp, hmain, hrem, hmain_le]

end H3Selberg

-- H3Hyperbola module (appended after H3Kloosterman and H3Selberg)

namespace H3Hyperbola

open Finset Real Complex
open scoped Classical
open H3Kloosterman H3Selberg

lemma distMod_neg {M : ℕ} [NeZero M] (a : ZMod M) : distMod M (-a) = distMod M a := by
  unfold distMod
  by_cases ha : a = 0
  · subst ha; simp
  · have ha_ne : a.val ≠ 0 := fun h => ha (by rw [← ZMod.natCast_zmod_val a, h, Nat.cast_zero])
    have ha_lt : a.val < M := a.val_lt
    have hneg_val : (-a).val = M - a.val := by
      have h1 : ((-a).val + a.val) % M = 0 := by
        have hz : (((-a).val + a.val : ℕ) : ZMod M) = 0 := by
          push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_cancel]
        exact (ZMod.natCast_eq_zero_iff _ _).mp hz |> Nat.mod_eq_zero_of_dvd
      have hlt2 : (-a).val < M := (-a).val_lt
      have hsum_pos : 0 < (-a).val + a.val := by omega
      have hsum_lt : (-a).val + a.val < 2 * M := by omega
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h1
      have hk1 : k = 1 := by nlinarith
      rw [hk1, mul_one] at hk
      omega
    rw [hneg_val, Nat.sub_sub_self ha_lt.le, min_comm]

lemma harmonic_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, (k : ℝ)⁻¹ ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hstep : ((k + 1 : ℕ) : ℝ)⁻¹ ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((k + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast; field_simp; ring
      linarith
    linarith

lemma distMod_fiber_card_le_two {M : ℕ} [NeZero M] (k : ℕ) :
    (((Finset.univ : Finset (ZMod M)).erase 0).filter (fun a => distMod M a = k)).card ≤ 2 := by
  have hsub : ((Finset.univ : Finset (ZMod M)).erase 0).filter (fun a => distMod M a = k) ⊆
      ({(k : ZMod M), -(k : ZMod M)} : Finset (ZMod M)) := by
    intro a ha
    have hdk : distMod M a = k := (mem_filter.mp ha).2
    have hlt : a.val < M := a.val_lt
    simp only [mem_insert, mem_singleton]
    unfold distMod at hdk
    by_cases hle : a.val ≤ M - a.val
    · rw [min_eq_left hle] at hdk
      left; rw [← hdk, ZMod.natCast_zmod_val]
    · rw [min_eq_right (le_of_not_ge hle)] at hdk
      right
      have hadd : (a.val : ZMod M) + ((M - a.val : ℕ) : ZMod M) = 0 := by
        rw [← Nat.cast_add, Nat.add_sub_of_le hlt.le, ZMod.natCast_self]
      rw [ZMod.natCast_zmod_val, hdk] at hadd
      exact eq_neg_of_add_eq_zero_left hadd
  calc _ ≤ ({(k : ZMod M), -(k : ZMod M)} : Finset (ZMod M)).card := Finset.card_le_card hsub
    _ ≤ 2 := Finset.card_le_two

lemma sum_inv_two_distMod_le (M : ℕ) [NeZero M] :
    ∑ a ∈ (Finset.univ : Finset (ZMod M)).erase 0, ((M : ℝ) / (2 * (distMod M a : ℝ))) ≤
      (M : ℝ) * (1 + Real.log (M : ℝ)) := by
  have hMpos : 1 ≤ M := NeZero.pos M
  have hpart : (Finset.univ : Finset (ZMod M)).erase 0 =
      (Icc 1 M).biUnion (fun k => ((Finset.univ : Finset (ZMod M)).erase 0).filter (fun a => distMod M a = k)) := by
    ext a; simp only [mem_biUnion, mem_Icc, mem_filter]
    constructor
    · intro ha
      have hne : a ≠ 0 := (mem_erase.mp ha).1
      have hpos : 0 < distMod M a := distMod_pos hne
      have hle : distMod M a ≤ M := by have := two_mul_distMod_le a; omega
      exact ⟨distMod M a, ⟨hpos, hle⟩, ha, rfl⟩
    · rintro ⟨_, _, ha, _⟩; exact ha
  have hpw : (Icc 1 M : Set ℕ).PairwiseDisjoint
      (fun k => ((Finset.univ : Finset (ZMod M)).erase 0).filter (fun a => distMod M a = k)) := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro a h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  calc ∑ a ∈ (Finset.univ : Finset (ZMod M)).erase 0, ((M : ℝ) / (2 * (distMod M a : ℝ)))
      = ∑ k ∈ Icc 1 M, ∑ a ∈ ((Finset.univ : Finset (ZMod M)).erase 0).filter (fun a => distMod M a = k),
          ((M : ℝ) / (2 * (distMod M a : ℝ))) := by
        conv_lhs => rw [hpart]; exact Finset.sum_biUnion hpw
    _ ≤ ∑ k ∈ Icc 1 M, (M : ℝ) * (k : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hconst : ∑ a ∈ ((Finset.univ : Finset (ZMod M)).erase 0).filter (fun a => distMod M a = k),
            ((M : ℝ) / (2 * (distMod M a : ℝ))) =
            ((((Finset.univ : Finset (ZMod M)).erase 0).filter (fun a => distMod M a = k)).card : ℝ) *
              ((M : ℝ) / (2 * (k : ℝ))) := by
          rw [Finset.sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2], Finset.sum_const, nsmul_eq_mul]
        rw [hconst]
        have hcard : ((((Finset.univ : Finset (ZMod M)).erase 0).filter (fun a => distMod M a = k)).card : ℝ) ≤ 2 := by
          exact_mod_cast distMod_fiber_card_le_two (M := M) k
        have hterm_nn : (0 : ℝ) ≤ (M : ℝ) / (2 * (k : ℝ)) := by positivity
        calc _ ≤ 2 * ((M : ℝ) / (2 * (k : ℝ))) := mul_le_mul_of_nonneg_right hcard hterm_nn
          _ = (M : ℝ) * (k : ℝ)⁻¹ := by
              have hk_ne : (k : ℝ) ≠ 0 := by
                have := (mem_Icc.mp hk).1; exact_mod_cast (by omega : k ≠ 0)
              field_simp [hk_ne]
    _ = (M : ℝ) * ∑ k ∈ Icc 1 M, (k : ℝ)⁻¹ := (Finset.mul_sum _ _ _).symm
    _ ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log hMpos) (Nat.cast_nonneg M)

lemma sum_gcd_rpow_div_two_distMod_le {M H : ℕ} [NeZero M] (hH : 0 < H) (hHM : H ∣ M) :
    ∑ h ∈ (Finset.univ : Finset (ZMod M)).erase 0,
        ((Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4)) / (2 * (distMod M h : ℝ)) ≤
      (H.divisors.card : ℝ) * (1 + Real.log (M : ℝ)) := by
  have hMpos : 1 ≤ M := NeZero.pos M
  have hpart_g : (Finset.univ : Finset (ZMod M)).erase 0 =
      H.divisors.biUnion (fun g => ((Finset.univ : Finset (ZMod M)).erase 0).filter (fun h => Nat.gcd h.val H = g)) := by
    ext h; simp only [mem_biUnion, Nat.mem_divisors, mem_filter]
    constructor
    · intro hh
      exact ⟨Nat.gcd h.val H, ⟨Nat.gcd_dvd_right h.val H, hH.ne'⟩, hh, rfl⟩
    · rintro ⟨_, _, hh, _⟩; exact hh
  have hpw_g : (H.divisors : Set ℕ).PairwiseDisjoint
      (fun g => ((Finset.univ : Finset (ZMod M)).erase 0).filter (fun h => Nat.gcd h.val H = g)) := by
    intro g₁ _ g₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro h h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hfiber_g : ∀ g ∈ H.divisors,
      ∑ h ∈ ((Finset.univ : Finset (ZMod M)).erase 0).filter (fun h => Nat.gcd h.val H = g),
          ((Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4)) / (2 * (distMod M h : ℝ)) ≤
        1 + Real.log (M : ℝ) := by
    intro g hg
    have hgH : g ∣ H := (Nat.mem_divisors.mp hg).1
    have hgM : g ∣ M := dvd_trans hgH hHM
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hgH hH
    set Sg := ((Finset.univ : Finset (ZMod M)).erase 0).filter (fun h => Nat.gcd h.val H = g)
    have hgdvd : ∀ h ∈ Sg, g ∣ distMod M h := by
      intro h hh
      have hgh : g ∣ h.val := (mem_filter.mp hh).2 ▸ Nat.gcd_dvd_left h.val H
      have hgsub : g ∣ M - h.val := Nat.dvd_sub hgM hgh
      unfold distMod
      by_cases hle : h.val ≤ M - h.val
      · rwa [min_eq_left hle]
      · rwa [min_eq_right (le_of_not_ge hle)]
    have hpart_t : Sg = (Icc 1 M).biUnion (fun t => Sg.filter (fun h => distMod M h = g * t)) := by
      ext h; simp only [mem_biUnion, mem_Icc, mem_filter]
      constructor
      · intro hh
        obtain ⟨t, ht⟩ := hgdvd h hh
        have hne : h ≠ 0 := (mem_erase.mp (mem_filter.mp hh).1).1
        have hdpos : 0 < distMod M h := distMod_pos hne
        have hdle : distMod M h ≤ M := by have := two_mul_distMod_le h; omega
        have ht_pos : 1 ≤ t := by nlinarith
        have ht_le : t ≤ M := by nlinarith
        exact ⟨t, ⟨ht_pos, ht_le⟩, hh, ht⟩
      · rintro ⟨_, _, hh, _⟩; exact hh
    have hpw_t : (Icc 1 M : Set ℕ).PairwiseDisjoint (fun t => Sg.filter (fun h => distMod M h = g * t)) := by
      intro t₁ _ t₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro h h1 h2
      have heq : g * t₁ = g * t₂ := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
      exact hne (Nat.eq_of_mul_eq_mul_left hg_pos heq)
    calc ∑ h ∈ Sg, ((Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4)) / (2 * (distMod M h : ℝ))
        = ∑ t ∈ Icc 1 M, ∑ h ∈ Sg.filter (fun h => distMod M h = g * t),
            ((Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4)) / (2 * (distMod M h : ℝ)) := by
          conv_lhs => rw [hpart_t]; exact Finset.sum_biUnion hpw_t
      _ ≤ ∑ t ∈ Icc 1 M, (t : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun t ht => ?_
          have ht_pos : 0 < t := (mem_Icc.mp ht).1
          have hsub : Sg.filter (fun h => distMod M h = g * t) ⊆
              ((Finset.univ : Finset (ZMod M)).erase 0).filter (fun h => distMod M h = g * t) := by
            intro h hh
            exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hh).1).1, (mem_filter.mp hh).2⟩
          have hcard_le : ((Sg.filter (fun h => distMod M h = g * t)).card : ℝ) ≤ 2 := by
            exact_mod_cast (Finset.card_le_card hsub).trans (distMod_fiber_card_le_two (M := M) (g * t))
          have hgrpow : (g : ℝ) ^ ((1 : ℝ) / 4) ≤ (g : ℝ) := by
            have hg1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
            simpa using Real.rpow_le_rpow_of_exponent_le hg1 (by norm_num : ((1 : ℝ) / 4) ≤ 1)
          have hterm_le : ∀ h ∈ Sg.filter (fun h => distMod M h = g * t),
              ((Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4)) / (2 * (distMod M h : ℝ)) ≤ (2 * (t : ℝ))⁻¹ := by
            intro h hh
            have hgcd : Nat.gcd h.val H = g := (mem_filter.mp (mem_filter.mp hh).1).2
            have hdist : distMod M h = g * t := (mem_filter.mp hh).2
            rw [hgcd, hdist, Nat.cast_mul]
            have hg_posR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
            have ht_posR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
            calc (g : ℝ) ^ ((1 : ℝ) / 4) / (2 * ((g : ℝ) * (t : ℝ)))
                ≤ (g : ℝ) / (2 * ((g : ℝ) * (t : ℝ))) := div_le_div_of_nonneg_right hgrpow (by positivity)
              _ = (2 * (t : ℝ))⁻¹ := by field_simp [hg_posR.ne', ht_posR.ne']
          calc _ ≤ ∑ _h ∈ Sg.filter (fun h => distMod M h = g * t), (2 * (t : ℝ))⁻¹ :=
                Finset.sum_le_sum hterm_le
            _ = ((Sg.filter (fun h => distMod M h = g * t)).card : ℝ) * (2 * (t : ℝ))⁻¹ := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 2 * (2 * (t : ℝ))⁻¹ := mul_le_mul_of_nonneg_right hcard_le (by positivity)
            _ = (t : ℝ)⁻¹ := by
                have ht_ne : (t : ℝ) ≠ 0 := by exact_mod_cast ht_pos.ne'
                field_simp [ht_ne]
      _ ≤ 1 + Real.log (M : ℝ) := harmonic_le_one_add_log hMpos
  calc ∑ h ∈ (Finset.univ : Finset (ZMod M)).erase 0,
          ((Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4)) / (2 * (distMod M h : ℝ))
      = ∑ g ∈ H.divisors, ∑ h ∈ ((Finset.univ : Finset (ZMod M)).erase 0).filter (fun h => Nat.gcd h.val H = g),
          ((Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4)) / (2 * (distMod M h : ℝ)) := by
        conv_lhs => rw [hpart_g]; exact Finset.sum_biUnion hpw_g
    _ ≤ ∑ _g ∈ H.divisors, (1 + Real.log (M : ℝ)) := Finset.sum_le_sum hfiber_g
    _ = (H.divisors.card : ℝ) * (1 + Real.log (M : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Exact finite DFT expansion of the interval indicator `1_{y.val < L}` on `ZMod M`. -/
lemma dft_indicator_ZMod {M L : ℕ} [NeZero M] (hLM : L ≤ M) (y : ZMod M) :
    (if y.val < L then (1 : ℂ) else 0) =
      ((L : ℂ) / (M : ℂ)) +
      ∑ h ∈ (Finset.univ : Finset (ZMod M)).erase 0,
        (((M : ℂ)⁻¹ * ∑ x ∈ range L, eZ M ((-h) * (x : ZMod M))) * eZ M (h * y)) := by
  have hMne : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have hfull : (M : ℂ)⁻¹ * ∑ h : ZMod M, (∑ x ∈ range L, eZ M ((-h) * (x : ZMod M))) * eZ M (h * y) =
      if y.val < L then (1 : ℂ) else 0 := by
    have hswap : ∑ h : ZMod M, (∑ x ∈ range L, eZ M ((-h) * (x : ZMod M))) * eZ M (h * y) =
        ∑ x ∈ range L, ∑ h : ZMod M, eZ M ((y - (x : ZMod M)) * h) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h _ => ?_
      rw [← eZ_add]
      congr 1; ring
    rw [hswap]
    have hinner : ∀ x ∈ range L, ∑ h : ZMod M, eZ M ((y - (x : ZMod M)) * h) =
        if (x : ZMod M) = y then (M : ℂ) else 0 := by
      intro x _
      rw [sum_eZ_mul]
      by_cases hxy : (x : ZMod M) = y
      · rw [if_pos hxy, if_pos (sub_eq_zero.mpr hxy.symm)]
      · rw [if_neg hxy, if_neg (fun h => hxy (sub_eq_zero.mp h).symm)]
    rw [Finset.sum_congr rfl hinner]
    by_cases hylt : y.val < L
    · rw [if_pos hylt]
      have huniq : ∑ x ∈ range L, (if (x : ZMod M) = y then (M : ℂ) else 0) = (M : ℂ) := by
        rw [Finset.sum_eq_single y.val]
        · rw [if_pos (ZMod.natCast_zmod_val y)]
        · intro x hx hne
          rw [if_neg]
          intro hxy
          have hxlt : x < M := (mem_range.mp hx).trans_le hLM
          have hval : (x : ZMod M).val = x := ZMod.val_natCast_of_lt hxlt
          exact hne (by rw [← hval, hxy])
        · intro hnot; exact absurd (mem_range.mpr hylt) hnot
      rw [huniq, inv_mul_cancel₀ hMne]
    · rw [if_neg hylt]
      have hzero : ∑ x ∈ range L, (if (x : ZMod M) = y then (M : ℂ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        rw [if_neg]
        intro hxy
        have hxlt : x < M := (mem_range.mp hx).trans_le hLM
        have hval : y.val = x := by rw [← hxy, ZMod.val_natCast_of_lt hxlt]
        exact hylt (hval ▸ mem_range.mp hx)
      rw [hzero, mul_zero]
  rw [← hfull, ← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod M)), mul_add, Finset.mul_sum]
  congr 1
  · simp only [neg_zero, zero_mul, eZ_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [div_eq_inv_mul]
  · refine Finset.sum_congr rfl fun h _ => by ring

lemma prod_if_two_le_two_mul_divisors (M : ℕ) (hM : 0 < M) :
    (∏ p ∈ M.primeFactors, ((if p = 2 then 4 else 2 : ℕ) : ℝ)) ≤ 2 * (M.divisors.card : ℝ) := by
  have h2pow : ((2 ^ M.primeFactors.card : ℕ) : ℝ) ≤ (M.divisors.card : ℝ) := by
    exact_mod_cast two_pow_primeFactors_le_divisors M hM
  by_cases h2 : 2 ∈ M.primeFactors
  · rw [← Finset.mul_prod_erase _ _ h2, if_pos rfl]
    have herase : ∏ p ∈ M.primeFactors.erase 2, ((if p = 2 then 4 else 2 : ℕ) : ℝ) =
        (2 : ℝ) ^ (M.primeFactors.erase 2).card := by
      have hcongr : ∀ p ∈ M.primeFactors.erase 2, ((if p = 2 then 4 else 2 : ℕ) : ℝ) = 2 := by
        intro p hp; rw [if_neg (mem_erase.mp hp).1]; norm_num
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    rw [herase, Finset.card_erase_of_mem h2]
    have hcard_pos : 1 ≤ M.primeFactors.card := Finset.card_pos.mpr ⟨2, h2⟩
    have hpow : ((4 : ℕ) : ℝ) * (2 : ℝ) ^ (M.primeFactors.card - 1) = 2 * ((2 ^ M.primeFactors.card : ℕ) : ℝ) := by
      push_cast
      conv_rhs => rw [show M.primeFactors.card = (M.primeFactors.card - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow]
    linarith
  · have hcongr : ∀ p ∈ M.primeFactors, ((if p = 2 then 4 else 2 : ℕ) : ℝ) = 2 := by
      intro p hp
      have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hp)
      rw [if_neg hp2]; norm_num
    rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
    have h1 : (2 : ℝ) ^ M.primeFactors.card ≤ (M.divisors.card : ℝ) := by simpa using h2pow
    linarith [show (0 : ℝ) ≤ (M.divisors.card : ℝ) by positivity]

/-- Character orthogonality indicator for `x ≡ u' [MOD d]` inside `ZMod (H * d)`. -/
lemma indicator_mod_d_ZMod {H d : ℕ} (hH : 0 < H) (hd : 0 < d) [NeZero (H * d)]
    (x u' : ZMod (H * d)) :
    (d : ℂ)⁻¹ * ∑ c ∈ range d, eZ (H * d) (((c * H : ℕ) : ZMod (H * d)) * (x - u')) =
      if (x.val : ZMod d) = (u'.val : ZMod d) then 1 else 0 := by
  haveI : NeZero d := ⟨hd.ne'⟩
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hterm : ∀ c ∈ range d,
      eZ (H * d) (((c * H : ℕ) : ZMod (H * d)) * (x - u')) =
        eZ d (((x.val : ZMod d) - (u'.val : ZMod d)) * (c : ZMod d)) := by
    intro c _
    have h1 : eZ (H * d) (((c * H : ℕ) : ZMod (H * d)) * (x - u')) =
        eM (H * d) ((c : ℤ) * (H : ℤ) * ((x.val : ℤ) - (u'.val : ℤ))) := by
      rw [← eM_of_intCast]
      congr 1
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    have h2 : eM (H * d) ((c : ℤ) * (H : ℤ) * ((x.val : ℤ) - (u'.val : ℤ))) =
        eM d ((c : ℤ) * ((x.val : ℤ) - (u'.val : ℤ))) := by
      unfold eM
      congr 1
      have hH_ne : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
      push_cast; field_simp [hH_ne, hd_ne]
    have h3 : eM d ((c : ℤ) * ((x.val : ℤ) - (u'.val : ℤ))) =
        eZ d (((x.val : ZMod d) - (u'.val : ZMod d)) * (c : ZMod d)) := by
      rw [← eM_of_intCast]
      congr 1; push_cast; ring
    exact h1.trans (h2.trans h3)
  rw [Finset.sum_congr rfl hterm]
  have hsum_eq : ∑ c ∈ range d, eZ d (((x.val : ZMod d) - (u'.val : ZMod d)) * (c : ZMod d)) =
      ∑ c : ZMod d, eZ d (((x.val : ZMod d) - (u'.val : ZMod d)) * c) := by
    refine Finset.sum_nbij (fun c : ℕ => (c : ZMod d)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro c _; exact mem_univ _
    · intro c₁ hc₁ c₂ hc₂ heq
      dsimp only at heq
      have h1 := congrArg ZMod.val heq
      rwa [ZMod.val_natCast_of_lt (mem_range.mp (mem_coe.mp hc₁)),
        ZMod.val_natCast_of_lt (mem_range.mp (mem_coe.mp hc₂))] at h1
    · intro z _
      exact ⟨z.val, mem_coe.mpr (mem_range.mpr z.val_lt), ZMod.natCast_zmod_val z⟩
  rw [hsum_eq, sum_eZ_mul]
  by_cases h : (x.val : ZMod d) = (u'.val : ZMod d)
  · rw [if_pos h, if_pos (sub_eq_zero.mpr h), inv_mul_cancel₀ hd_ne]
  · rw [if_neg h, if_neg (fun h0 => h (sub_eq_zero.mp h0)), mul_zero]

lemma coprime_of_modEq {n u d : ℕ} (h : n ≡ u [MOD d]) (hu : u.Coprime d) :
    n.Coprime d := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.gcd_rec, h, ← Nat.gcd_rec, Nat.gcd_comm]
  exact hu

/-- Incomplete modular inverse sum bound via completion mod `M = H * d` + Kloosterman fourth-moment bound. -/
theorem incomplete_inv_sum_bound
    {H d q u A B_end : ℕ} (hH : 0 < H) (hd : 0 < d) (hq : 0 < q) (hAB : A ≤ B_end)
    [NeZero (H * d)]
    (hqM : q.Coprime (H * d)) (hud : u.Coprime d)
    {B : ℤ} (hBH : Int.gcd B (H : ℤ) = 1) (h : ZMod (H * d)) :
    ‖∑ n ∈ (Ioc A B_end).filter (fun n => q ∣ n ∧ n ≡ u [MOD d] ∧ n.Coprime H),
        eZ (H * d) (h * (B : ZMod (H * d)) * (n : ZMod (H * d))⁻¹)‖ ≤
      ((((B_end - A : ℕ) : ℝ) / ((H * d : ℕ) : ℝ)) + 2 + Real.log ((H * d : ℕ) : ℝ)) *
        (2 * ((H * d).divisors.card : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 4) *
          (Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4) * ((H * d : ℕ) : ℝ) ^ ((3 : ℝ) / 4)) := by
  let M := H * d
  have hM_pos : 0 < M := Nat.mul_pos hH hd
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have : NeZero d := ⟨hd.ne'⟩
  have hqH : q.Coprime H := hqM.coprime_dvd_right (dvd_mul_right H d)
  have hqd : q.Coprime d := hqM.coprime_dvd_right (dvd_mul_left d H)
  have hq_unit : IsUnit (q : ZMod M) := (ZMod.isUnit_iff_coprime q M).mpr hqM
  let u' : ZMod M := (u : ZMod M) * (q : ZMod M)⁻¹
  let b_eff : ZMod M := h * (B : ZMod M) * (q : ZMod M)⁻¹
  let f : ZMod M → ℂ := fun x =>
    if IsUnit x ∧ (x.val : ZMod d) = (u'.val : ZMod d) then eZ M (b_eff * x⁻¹) else 0
  -- Step 1: Change variable `n = q * y` with `y ∈ Ico (A / q + 1) (B_end / q + 1)`.
  set A' := A / q
  set B' := B_end / q
  have hA'B' : A' ≤ B' := Nat.div_le_div_right hAB
  have hu'_cast : (u'.val : ZMod d) = (u : ZMod d) * (q : ZMod d)⁻¹ := by
    have hq_unit_d : IsUnit (q : ZMod d) := (ZMod.isUnit_iff_coprime q d).mpr hqd
    have hqm : (q : ZMod M) * u' = (u : ZMod M) := by
      dsimp only [u']; rw [← mul_assoc, mul_comm (q : ZMod M), mul_assoc, ZMod.mul_inv_of_unit _ hq_unit, mul_one]
    have hcong : (q * u'.val : ℕ) ≡ u [MOD M] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      push_cast; rwa [ZMod.natCast_zmod_val]
    have hcongd : (q * u'.val : ℕ) ≡ u [MOD d] := hcong.of_dvd (dvd_mul_left d H)
    have hzd : (q : ZMod d) * (u'.val : ZMod d) = (u : ZMod d) := by
      have := (ZMod.natCast_eq_natCast_iff _ _ d).mpr hcongd
      simpa [Nat.cast_mul] using this
    calc (u'.val : ZMod d) = (q : ZMod d)⁻¹ * ((q : ZMod d) * (u'.val : ZMod d)) := by
          rw [← mul_assoc, ZMod.inv_mul_of_unit _ hq_unit_d, one_mul]
      _ = (u : ZMod d) * (q : ZMod d)⁻¹ := by rw [hzd, mul_comm]
  have hsubst :
      ∑ n ∈ (Ioc A B_end).filter (fun n => q ∣ n ∧ n ≡ u [MOD d] ∧ n.Coprime H),
        eZ M (h * (B : ZMod M) * (n : ZMod M)⁻¹) =
      ∑ y ∈ Ico (A' + 1) (B' + 1), f (y : ZMod M) := by
    have hfilt_eq :
        ∑ y ∈ Ico (A' + 1) (B' + 1), f (y : ZMod M) =
        ∑ y ∈ (Ico (A' + 1) (B' + 1)).filter
            (fun y : ℕ => IsUnit (y : ZMod M) ∧ ((y : ZMod M).val : ZMod d) = (u'.val : ZMod d)),
          eZ M (b_eff * (y : ZMod M)⁻¹) := by
      rw [Finset.sum_filter]
    rw [hfilt_eq]
    refine Finset.sum_nbij (fun n => n / q) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hnI, hqn, hnd, hnH⟩ := mem_filter.mp hn
      obtain ⟨hgt, hle⟩ := mem_Ioc.mp hnI
      have hmul : q * (n / q) = n := Nat.mul_div_cancel' hqn
      have hy_gt : A' < n / q := (Nat.div_lt_iff_lt_mul hq).mpr (by rw [mul_comm, hmul]; exact hgt)
      have hy_le : n / q ≤ B' := (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm, hmul]; exact hle)
      have hyH : (n / q).Coprime H := hnH.coprime_dvd_left ⟨q, by rw [mul_comm]; exact hmul.symm⟩
      have hyd : (n / q).Coprime d := (coprime_of_modEq hnd hud).coprime_dvd_left ⟨q, by rw [mul_comm]; exact hmul.symm⟩
      have hy_unit : IsUnit ((n / q : ℕ) : ZMod M) :=
        (ZMod.isUnit_iff_coprime (n / q) M).mpr (hyH.mul_right hyd)
      have hy_modd : (((n / q : ℕ) : ZMod M).val : ZMod d) = (u'.val : ZMod d) := by
        have hmodM : (((n / q : ℕ) : ZMod M).val : ℕ) ≡ n / q [MOD M] := by
          rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
        have hmodd : (((n / q : ℕ) : ZMod M).val : ℕ) ≡ n / q [MOD d] := hmodM.of_dvd (dvd_mul_left d H)
        rw [(ZMod.natCast_eq_natCast_iff _ _ d).mpr hmodd, hu'_cast]
        have hq_unit_d : IsUnit (q : ZMod d) := (ZMod.isUnit_iff_coprime q d).mpr hqd
        have hqd_eq : (q : ZMod d) * ((n / q : ℕ) : ZMod d) = (u : ZMod d) := by
          rw [← Nat.cast_mul, hmul]; exact (ZMod.natCast_eq_natCast_iff n u d).mpr hnd
        calc ((n / q : ℕ) : ZMod d) = (q : ZMod d)⁻¹ * ((q : ZMod d) * ((n / q : ℕ) : ZMod d)) := by
              rw [← mul_assoc, ZMod.inv_mul_of_unit _ hq_unit_d, one_mul]
          _ = (u : ZMod d) * (q : ZMod d)⁻¹ := by rw [hqd_eq, mul_comm]
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hy_unit, hy_modd⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      dsimp only at heq
      have h1 : q * (n₁ / q) = n₁ := Nat.mul_div_cancel' (mem_filter.mp (mem_coe.mp hn₁)).2.1
      have h2 : q * (n₂ / q) = n₂ := Nat.mul_div_cancel' (mem_filter.mp (mem_coe.mp hn₂)).2.1
      rw [← h1, ← h2, heq]
    · intro y hy
      obtain ⟨hyI, hy_unit, hy_modd⟩ := mem_filter.mp hy
      obtain ⟨hy1, hy2⟩ := mem_Ico.mp hyI
      have hyM : y.Coprime M := (ZMod.isUnit_iff_coprime y M).mp hy_unit
      have hyH : y.Coprime H := hyM.coprime_dvd_right (dvd_mul_right H d)
      have hqyH : (q * y).Coprime H := hqH.mul_left hyH
      have hqyd : q * y ≡ u [MOD d] := by
        rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
        have hmodM : ((y : ZMod M).val : ℕ) ≡ y [MOD M] := by
          rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
        have hmodd : ((y : ZMod M).val : ZMod d) = (y : ZMod d) :=
          (ZMod.natCast_eq_natCast_iff _ _ d).mpr (hmodM.of_dvd (dvd_mul_left d H))
        rw [← hmodd, hy_modd, hu'_cast]
        have hq_unit_d : IsUnit (q : ZMod d) := (ZMod.isUnit_iff_coprime q d).mpr hqd
        rw [mul_comm (u : ZMod d), ← mul_assoc, ZMod.mul_inv_of_unit _ hq_unit_d, one_mul]
      have hgt : A < q * y := by
        have hlt : A' < y := by omega
        have := (Nat.div_lt_iff_lt_mul hq).mp hlt
        linarith
      have hle : q * y ≤ B_end := by
        have hy_le : y ≤ B' := by omega
        have := (Nat.le_div_iff_mul_le hq).mp hy_le
        linarith
      refine ⟨q * y, mem_coe.mpr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hgt, hle⟩, ⟨y, rfl⟩, hqyd, hqyH⟩), ?_⟩
      exact Nat.mul_div_cancel_left y hq
    · intro n hn
      have hqn : q ∣ n := (mem_filter.mp hn).2.1
      have hmul : q * (n / q) = n := Nat.mul_div_cancel' hqn
      have hnH : n.Coprime H := (mem_filter.mp hn).2.2.2
      have hnd : n.Coprime d := coprime_of_modEq (mem_filter.mp hn).2.2.1 hud
      have hy_unit : IsUnit ((n / q : ℕ) : ZMod M) :=
        (ZMod.isUnit_iff_coprime (n / q) M).mpr
          ((hnH.coprime_dvd_left ⟨q, by rw [mul_comm]; exact hmul.symm⟩).mul_right
            (hnd.coprime_dvd_left ⟨q, by rw [mul_comm]; exact hmul.symm⟩))
      have hinv2 : (n : ZMod M)⁻¹ = (q : ZMod M)⁻¹ * ((n / q : ℕ) : ZMod M)⁻¹ := by
        have hn_unit : IsUnit (n : ZMod M) := (ZMod.isUnit_iff_coprime n M).mpr (hnH.mul_right hnd)
        have hprod : (n : ZMod M) * ((q : ZMod M)⁻¹ * ((n / q : ℕ) : ZMod M)⁻¹) = 1 := by
          have hnmul : (n : ZMod M) = (q : ZMod M) * ((n / q : ℕ) : ZMod M) := by
            rw [← Nat.cast_mul, hmul]
          rw [hnmul]
          calc ((q : ZMod M) * ((n / q : ℕ) : ZMod M)) * ((q : ZMod M)⁻¹ * ((n / q : ℕ) : ZMod M)⁻¹)
              = ((q : ZMod M) * (q : ZMod M)⁻¹) * (((n / q : ℕ) : ZMod M) * ((n / q : ℕ) : ZMod M)⁻¹) := by ring
            _ = 1 * 1 := by rw [ZMod.mul_inv_of_unit _ hq_unit, ZMod.mul_inv_of_unit _ hy_unit]
            _ = 1 := one_mul 1
        calc (n : ZMod M)⁻¹ = (n : ZMod M)⁻¹ * 1 := (mul_one _).symm
          _ = (n : ZMod M)⁻¹ * ((n : ZMod M) * ((q : ZMod M)⁻¹ * ((n / q : ℕ) : ZMod M)⁻¹)) := by rw [hprod]
          _ = ((n : ZMod M)⁻¹ * (n : ZMod M)) * ((q : ZMod M)⁻¹ * ((n / q : ℕ) : ZMod M)⁻¹) := by ring
          _ = (q : ZMod M)⁻¹ * ((n / q : ℕ) : ZMod M)⁻¹ := by rw [ZMod.inv_mul_of_unit _ hn_unit, one_mul]
      dsimp only [b_eff]
      rw [hinv2]; congr 1; ring
  rw [hsubst]
  -- Step 2: Complete the sum over `y ∈ Ico (A' + 1) (B' + 1)` via Fourier expansion mod `M`.
  have hcomplete :
      ∑ y ∈ Ico (A' + 1) (B' + 1), f (y : ZMod M) =
      (M : ℂ)⁻¹ * ∑ a : ZMod M,
        (∑ y ∈ Ico (A' + 1) (B' + 1), eZ M ((-a) * (y : ZMod M))) *
        (∑ x : ZMod M, f x * eZ M (a * x)) := by
    have hpt : ∀ y : ℕ, f (y : ZMod M) =
        (M : ℂ)⁻¹ * ∑ a : ZMod M, eZ M ((-a) * (y : ZMod M)) * (∑ x : ZMod M, f x * eZ M (a * x)) := by
      intro y
      have hswap : ∑ a : ZMod M, eZ M ((-a) * (y : ZMod M)) * (∑ x : ZMod M, f x * eZ M (a * x)) =
          ∑ x : ZMod M, f x * ∑ a : ZMod M, eZ M ((x - (y : ZMod M)) * a) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        refine Finset.sum_congr rfl fun a _ => ?_
        have h1 : eZ M ((-a) * (y : ZMod M)) * (f x * eZ M (a * x)) =
            f x * (eZ M ((-a) * (y : ZMod M)) * eZ M (a * x)) := by ring
        rw [h1, ← eZ_add]; congr 2; ring
      rw [hswap]
      have heval : ∀ x : ZMod M, f x * ∑ a : ZMod M, eZ M ((x - (y : ZMod M)) * a) =
          if x = (y : ZMod M) then f (y : ZMod M) * (M : ℂ) else 0 := by
        intro x
        rw [sum_eZ_mul]
        by_cases hxy : x = (y : ZMod M)
        · subst hxy; simp
        · rw [if_neg hxy, if_neg (sub_ne_zero.mpr hxy), mul_zero]
      rw [Finset.sum_congr rfl fun x _ => heval x, Finset.sum_ite_eq' univ (y : ZMod M), if_pos (mem_univ _)]
      field_simp [hM_ne]
    rw [Finset.sum_congr rfl fun y _ => hpt y, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
  -- Step 3: Bound the inner complete sum `‖∑ x : ZMod M, f x * eZ M (a * x)‖` via Kloosterman!
  have hgcd_beff : Nat.gcd b_eff.val M ≤ d * Nat.gcd h.val H := by
    have h1 : Nat.gcd b_eff.val (H * d) ∣ Nat.gcd b_eff.val H * d := by
      have hbez := Nat.gcd_eq_gcd_ab b_eff.val H
      have hzdvd : ((Nat.gcd b_eff.val (H * d) : ℕ) : ℤ) ∣ ((Nat.gcd b_eff.val H * d : ℕ) : ℤ) := by
        have hmul : ((Nat.gcd b_eff.val H * d : ℕ) : ℤ) =
            (b_eff.val : ℤ) * ((d : ℤ) * Nat.gcdA b_eff.val H) +
            ((H * d : ℕ) : ℤ) * Nat.gcdB b_eff.val H := by
          push_cast; linarith [congrArg (fun x : ℤ => x * (d : ℤ)) hbez]
        rw [hmul]
        exact dvd_add
          (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left b_eff.val (H * d))) _)
          (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right b_eff.val (H * d))) _)
      exact Int.natCast_dvd_natCast.mp hzdvd
    have h2 : Nat.gcd b_eff.val H ∣ Nat.gcd h.val H := by
      set g := Nat.gcd b_eff.val H
      have hgH : g ∣ H := Nat.gcd_dvd_right b_eff.val H
      have hgb : g ∣ b_eff.val := Nat.gcd_dvd_left b_eff.val H
      have hgM : g ∣ M := dvd_trans hgH (dvd_mul_right H d)
      have hqb : (q : ZMod M) * b_eff = h * (B : ZMod M) := by
        dsimp only [b_eff]
        calc (q : ZMod M) * (h * (B : ZMod M) * (q : ZMod M)⁻¹)
            = h * (B : ZMod M) * ((q : ZMod M) * (q : ZMod M)⁻¹) := by ring
          _ = h * (B : ZMod M) := by rw [ZMod.mul_inv_of_unit _ hq_unit, mul_one]
      have hcongM : ((q : ℤ) * (b_eff.val : ℤ)) ≡ ((h.val : ℤ) * B) [ZMOD (M : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast
        rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      have hMdvd : (M : ℤ) ∣ (q : ℤ) * (b_eff.val : ℤ) - (h.val : ℤ) * B :=
        (Int.modEq_iff_dvd.mp hcongM.symm)
      have hgdvd_sub : (g : ℤ) ∣ (q : ℤ) * (b_eff.val : ℤ) - (h.val : ℤ) * B :=
        dvd_trans (Int.natCast_dvd_natCast.mpr hgM) hMdvd
      have hgdvd_hB : (g : ℤ) ∣ (h.val : ℤ) * B := by
        have hgdvd_qb : (g : ℤ) ∣ (q : ℤ) * (b_eff.val : ℤ) :=
          dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hgb) _
        have hsub := dvd_sub hgdvd_qb hgdvd_sub
        simpa [sub_sub_cancel] using hsub
      have hcop_gB : g.Coprime B.natAbs := by
        have hHB : H.Coprime B.natAbs := by
          rw [Nat.Coprime, Nat.gcd_comm]
          simpa [Int.gcd_def] using hBH
        exact hHB.coprime_dvd_left hgH
      have hgh : g ∣ h.val := by
        have hg_abs : g ∣ (h.val * B.natAbs) := by
          have h1 : ((h.val : ℤ) * B).natAbs = h.val * B.natAbs := by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
          exact h1 ▸ Int.natCast_dvd.mp hgdvd_hB
        exact hcop_gB.dvd_of_dvd_mul_right hg_abs
      exact Nat.dvd_gcd hgh hgH
    have hdvd_tot : Nat.gcd b_eff.val M ∣ d * Nat.gcd h.val H := by
      have h3 : Nat.gcd b_eff.val H * d ∣ Nat.gcd h.val H * d := Nat.mul_dvd_mul_right h2 d
      rw [mul_comm]
      exact dvd_trans h1 h3
    exact Nat.le_of_dvd (Nat.mul_pos hd (Nat.gcd_pos_of_pos_right _ hH)) hdvd_tot
  have hinner_bound : ∀ a : ZMod M,
      ‖∑ x : ZMod M, f x * eZ M (a * x)‖ ≤
        2 * (M.divisors.card : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 4) *
          (Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((3 : ℝ) / 4) := by
    intro a
    have hrewrite : ∑ x : ZMod M, f x * eZ M (a * x) =
        (d : ℂ)⁻¹ * ∑ c ∈ range d,
          eZ M (-(((c * H : ℕ) : ZMod M) * u')) *
            kloosterman M (a + ((c * H : ℕ) : ZMod M)) b_eff := by
      have hfx : ∀ x : ZMod M, f x * eZ M (a * x) =
          if IsUnit x then
            ((d : ℂ)⁻¹ * ∑ c ∈ range d, eZ M (((c * H : ℕ) : ZMod M) * (x - u'))) *
              (eZ M (b_eff * x⁻¹) * eZ M (a * x))
          else 0 := by
        intro x
        dsimp only [f]
        rw [indicator_mod_d_ZMod hH hd x u']
        by_cases hu1 : IsUnit x <;> by_cases hd1 : (x.val : ZMod d) = (u'.val : ZMod d)
        · rw [if_pos ⟨hu1, hd1⟩, if_pos hu1, if_pos hd1, one_mul]
        · rw [if_neg (fun h => hd1 h.2), if_pos hu1, if_neg hd1, zero_mul, zero_mul]
        · rw [if_neg (fun h => hu1 h.1), if_neg hu1, zero_mul]
        · rw [if_neg (fun h => hu1 h.1), if_neg hu1, zero_mul]
      rw [Finset.sum_congr rfl fun x _ => hfx x, ← Finset.sum_filter]
      have hterm : ∀ x ∈ (Finset.univ : Finset (ZMod M)).filter IsUnit,
          ((d : ℂ)⁻¹ * ∑ c ∈ range d, eZ M (((c * H : ℕ) : ZMod M) * (x - u'))) *
            (eZ M (b_eff * x⁻¹) * eZ M (a * x)) =
          (d : ℂ)⁻¹ * ∑ c ∈ range d,
            eZ M (-(((c * H : ℕ) : ZMod M) * u')) *
              eZ M ((a + ((c * H : ℕ) : ZMod M)) * x + b_eff * x⁻¹) := by
        intro x _
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← eZ_add, ← eZ_add, ← eZ_add]
        congr 1; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.mul_sum]
      rfl
    rw [hrewrite, norm_mul, norm_inv, Complex.norm_natCast]
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    calc (d : ℝ)⁻¹ * ‖∑ c ∈ range d,
            eZ M (-(((c * H : ℕ) : ZMod M) * u')) *
              kloosterman M (a + ((c * H : ℕ) : ZMod M)) b_eff‖
        ≤ (d : ℝ)⁻¹ * ∑ c ∈ range d,
            ‖eZ M (-(((c * H : ℕ) : ZMod M) * u')) *
              kloosterman M (a + ((c * H : ℕ) : ZMod M)) b_eff‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (d : ℝ)⁻¹ * ∑ _c ∈ range d,
            (2 * (M.divisors.card : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 4) *
              (Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((3 : ℝ) / 4)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ => ?_) (by positivity)
          rw [norm_mul, norm_eZ, one_mul]
          set ac : ZMod M := a + ((c * H : ℕ) : ZMod M)
          have hkb := kloosterman_bound M (ac.val : ℤ) (b_eff.val : ℤ)
          rw [Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hkb
          have h2pow_le : (2 : ℝ) * (2 : ℝ) ^ M.primeFactors.card ≤ 2 * (M.divisors.card : ℝ) := by
            have h1 : ((2 ^ M.primeFactors.card : ℕ) : ℝ) ≤ (M.divisors.card : ℝ) := by
              exact_mod_cast two_pow_primeFactors_le_divisors M hM_pos
            push_cast at h1; linarith
          have hgcd_le : Nat.gcd (Nat.gcd (ac.val : ℤ).natAbs (b_eff.val : ℤ).natAbs) M ≤
              d * Nat.gcd h.val H := by
            rw [Int.natAbs_natCast, Int.natAbs_natCast]
            have h1 : Nat.gcd (Nat.gcd ac.val b_eff.val) M ≤ Nat.gcd b_eff.val M := by
              exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hM_pos)
                (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _))
            exact h1.trans hgcd_beff
          have hrpow_le : (Nat.gcd (Nat.gcd (ac.val : ℤ).natAbs (b_eff.val : ℤ).natAbs) M : ℝ) ^ ((1 : ℝ) / 4) ≤
              (d : ℝ) ^ ((1 : ℝ) / 4) * (Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4) := by
            rw [← Real.mul_rpow (Nat.cast_nonneg d) (Nat.cast_nonneg _), ← Nat.cast_mul]
            exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hgcd_le) (by norm_num)
          calc ‖kloosterman M ac b_eff‖
              ≤ 2 * (2 : ℝ) ^ M.primeFactors.card *
                  ((Nat.gcd (Nat.gcd (ac.val : ℤ).natAbs (b_eff.val : ℤ).natAbs) M : ℝ) ^ ((1 : ℝ) / 4)) *
                  (M : ℝ) ^ ((3 : ℝ) / 4) := hkb
            _ ≤ (2 * (M.divisors.card : ℝ)) *
                  ((d : ℝ) ^ ((1 : ℝ) / 4) * (Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4)) *
                  (M : ℝ) ^ ((3 : ℝ) / 4) := by
                have h1 := mul_le_mul h2pow_le hrpow_le (by positivity) (by positivity)
                exact mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = 2 * (M.divisors.card : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 4) *
                  (Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((3 : ℝ) / 4) := by ring
      _ = 2 * (M.divisors.card : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 4) *
            (Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((3 : ℝ) / 4) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
            inv_mul_cancel₀ hd_posR.ne', one_mul]
  -- Step 4: Sum over `a : ZMod M` using `norm_sum_Ico_eM_le` and `sum_inv_two_distMod_le`.
  set Kbound : ℝ := 2 * (M.divisors.card : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 4) *
    (Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((3 : ℝ) / 4)
  have hK_nn : 0 ≤ Kbound := by positivity
  have hsum_a : ∑ a : ZMod M, ‖∑ y ∈ Ico (A' + 1) (B' + 1), eZ M ((-a) * (y : ZMod M))‖ ≤
      ((B' - A' : ℕ) : ℝ) + (M : ℝ) * (1 + Real.log (M : ℝ)) := by
    rw [← Finset.add_sum_erase _ _ (mem_univ (0 : ZMod M))]
    have h0 : ‖∑ y ∈ Ico (A' + 1) (B' + 1), eZ M ((-(0 : ZMod M)) * (y : ZMod M))‖ = ((B' - A' : ℕ) : ℝ) := by
      simp only [neg_zero, zero_mul, eZ_zero, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
        Complex.norm_natCast]
      have : B' + 1 - (A' + 1) = B' - A' := by omega
      rw [this]
    rw [h0]
    refine add_le_add le_rfl ?_
    calc ∑ a ∈ (Finset.univ : Finset (ZMod M)).erase 0,
            ‖∑ y ∈ Ico (A' + 1) (B' + 1), eZ M ((-a) * (y : ZMod M))‖
        ≤ ∑ a ∈ (Finset.univ : Finset (ZMod M)).erase 0, ((M : ℝ) / (2 * (distMod M a : ℝ))) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have hne : -a ≠ 0 := neg_ne_zero.mpr (mem_erase.mp ha).1
          have hb := norm_sum_Ico_eM_le (M := M) (A' + 1) (B' + 1) hne
          rwa [distMod_neg] at hb
      _ ≤ (M : ℝ) * (1 + Real.log (M : ℝ)) := sum_inv_two_distMod_le M
  have hlen_le : ((B' - A' : ℕ) : ℝ) / (M : ℝ) ≤ ((B_end - A : ℕ) : ℝ) / (M : ℝ) + 1 := by
    have hnat : B' - A' ≤ B_end - A + 1 := by
      have h1 : q * B' ≤ B_end := Nat.mul_div_le B_end q
      have h2 : A < q * A' + q := by
        have hdm : q * A' + A % q = A := Nat.div_add_mod A q
        have hrm : A % q < q := Nat.mod_lt A hq
        omega
      have h3 : q * (B' - A') ≤ B_end - A + q := by
        have hsub : q * B' - q * A' = q * (B' - A') := (Nat.mul_sub_left_distrib q B' A').symm
        omega
      have h4 : B' - A' ≤ (B_end - A) / q + 1 := by
        have hdm : q * ((B_end - A) / q) + (B_end - A) % q = B_end - A := Nat.div_add_mod (B_end - A) q
        have hrm : (B_end - A) % q < q := Nat.mod_lt (B_end - A) hq
        have hlt : q * (B' - A') < q * ((B_end - A) / q + 2) := by
          rw [Nat.mul_add]; omega
        have hlt' : B' - A' < (B_end - A) / q + 2 := Nat.lt_of_mul_lt_mul_left hlt
        omega
      have h5 : (B_end - A) / q ≤ B_end - A := Nat.div_le_self _ _
      omega
    have hr : ((B' - A' : ℕ) : ℝ) ≤ ((B_end - A : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    have h1M : (1 : ℝ) / (M : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hM_pos) hM_posR.le
    calc ((B' - A' : ℕ) : ℝ) / (M : ℝ) ≤ (((B_end - A : ℕ) : ℝ) + 1) / (M : ℝ) :=
          div_le_div_of_nonneg_right hr hM_posR.le
      _ = ((B_end - A : ℕ) : ℝ) / (M : ℝ) + 1 / (M : ℝ) := add_div _ _ _
      _ ≤ ((B_end - A : ℕ) : ℝ) / (M : ℝ) + 1 := by linarith
  rw [hcomplete, norm_mul, norm_inv, Complex.norm_natCast]
  calc (M : ℝ)⁻¹ * ‖∑ a : ZMod M,
          (∑ y ∈ Ico (A' + 1) (B' + 1), eZ M ((-a) * (y : ZMod M))) *
          (∑ x : ZMod M, f x * eZ M (a * x))‖
      ≤ (M : ℝ)⁻¹ * ∑ a : ZMod M,
          ‖(∑ y ∈ Ico (A' + 1) (B' + 1), eZ M ((-a) * (y : ZMod M))) *
          (∑ x : ZMod M, f x * eZ M (a * x))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (M : ℝ)⁻¹ * ∑ a : ZMod M,
          ‖∑ y ∈ Ico (A' + 1) (B' + 1), eZ M ((-a) * (y : ZMod M))‖ * Kbound := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity)
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hinner_bound a) (norm_nonneg _)
    _ = ((M : ℝ)⁻¹ * ∑ a : ZMod M,
          ‖∑ y ∈ Ico (A' + 1) (B' + 1), eZ M ((-a) * (y : ZMod M))‖) * Kbound := by
        rw [← Finset.sum_mul, mul_assoc]
    _ ≤ ((M : ℝ)⁻¹ * (((B' - A' : ℕ) : ℝ) + (M : ℝ) * (1 + Real.log (M : ℝ)))) * Kbound :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_a (by positivity)) hK_nn
    _ = (((B' - A' : ℕ) : ℝ) / (M : ℝ) + (1 + Real.log (M : ℝ))) * Kbound := by
        congr 1; field_simp [hM_posR.ne']
    _ ≤ (((B_end - A : ℕ) : ℝ) / (M : ℝ) + 2 + Real.log (M : ℝ)) * Kbound := by
        refine mul_le_mul_of_nonneg_right ?_ hK_nn
        linarith

/-- Single-subinterval DFT + Selberg + Kloosterman bound. -/
theorem single_subinterval_hyperbola_bound
    {H d u D A B_end H_pad : ℕ} (hH : 0 < H) (hd : 0 < d) (hD : 2 ≤ D) (hAB : A ≤ B_end)
    [NeZero (H * d)]
    (hpad : H_pad ≤ H * d) (hud : u.Coprime d)
    {B : ℤ} (hBH : Int.gcd B (H : ℤ) = 1) (Mj : ℤ) :
    let M := H * d
    let P0 := ((range (D + 1)).filter Nat.Prime).filter (fun t => ¬ t ∣ M)
    let T0 := selbergSupport P0 D
    let lam0 := selbergLam P0 D
    ∑ n ∈ (Ioc A B_end).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H ∧
        (((B : ZMod M) * (n : ZMod M)⁻¹ - (Mj : ZMod M)).val < H_pad)),
        (∑ g ∈ T0.filter (· ∣ n), lam0 g) ^ 2 ≤
      ((H_pad : ℝ) / (M : ℝ)) *
        (∑ n ∈ (Ioc A B_end).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H),
          (∑ g ∈ T0.filter (· ∣ n), lam0 g) ^ 2) +
      (D : ℝ) ^ 6 * ((((B_end - A : ℕ) : ℝ) / (M : ℝ)) + 2 + Real.log (M : ℝ)) *
        (2 * (M.divisors.card : ℝ) * (H.divisors.card : ℝ) * (1 + Real.log (M : ℝ)) *
          (d : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((3 : ℝ) / 4)) := by
  dsimp only
  let M := H * d
  let P0 := ((range (D + 1)).filter Nat.Prime).filter (fun t => ¬ t ∣ M)
  let T0 := selbergSupport P0 D
  let lam0 := selbergLam P0 D
  have hM_pos : 0 < M := Nat.mul_pos hH hd
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hP0 : ∀ p ∈ P0, p.Prime := fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2
  obtain ⟨_, _, hT0_mem, _, _, _, hL1_0⟩ := selberg_weights_props hP0 (by omega : 1 ≤ D)
  have hQ0_cop_M : (∏ p ∈ P0, p).Coprime M := by
    apply Nat.Coprime.prod_left; intro p hp
    exact (hP0 p hp).coprime_iff_not_dvd.mpr (mem_filter.mp hp).2
  let S := (Ioc A B_end).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H)
  let w : ℕ → ℝ := fun n => (∑ g ∈ T0.filter (· ∣ n), lam0 g) ^ 2
  let y : ℕ → ZMod M := fun n => (B : ZMod M) * (n : ZMod M)⁻¹ - (Mj : ZMod M)
  let cHat : ZMod M → ℂ := fun h => (M : ℂ)⁻¹ * ∑ x ∈ range H_pad, eZ M ((-h) * (x : ZMod M))
  -- Step 1: Complex DFT identity for the weighted count.
  have hdft_eq :
      ((∑ n ∈ (Ioc A B_end).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H ∧ (y n).val < H_pad), w n : ℝ) : ℂ) =
      (((H_pad : ℝ) / (M : ℝ)) * ∑ n ∈ S, w n : ℝ) +
      ∑ h ∈ (Finset.univ : Finset (ZMod M)).erase 0,
        cHat h * eZ M ((-h) * (Mj : ZMod M)) *
        ∑ g₁ ∈ T0, ∑ g₂ ∈ T0, ((lam0 g₁ * lam0 g₂ : ℝ) : ℂ) *
          ∑ n ∈ (Ioc A B_end).filter (fun n => Nat.lcm g₁ g₂ ∣ n ∧ n ≡ u [MOD d] ∧ n.Coprime H),
            eZ M (h * (B : ZMod M) * (n : ZMod M)⁻¹) := by
    have hfilt : (Ioc A B_end).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H ∧ (y n).val < H_pad) =
        S.filter (fun n => (y n).val < H_pad) := by
      ext n; simp only [S, mem_filter]; tauto
    rw [hfilt, Finset.sum_filter]
    have hcast_lhs : ((∑ n ∈ S, if (y n).val < H_pad then w n else 0 : ℝ) : ℂ) =
        ∑ n ∈ S, (w n : ℂ) * (if (y n).val < H_pad then (1 : ℂ) else 0) := by
      push_cast
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs <;> simp
    rw [hcast_lhs]
    have hsub : ∀ n ∈ S,
        (w n : ℂ) * (if (y n).val < H_pad then (1 : ℂ) else 0) =
        (w n : ℂ) * ((H_pad : ℂ) / (M : ℂ)) +
        ∑ h ∈ (Finset.univ : Finset (ZMod M)).erase 0, (w n : ℂ) * (cHat h * eZ M (h * y n)) := by
      intro n _
      rw [dft_indicator_ZMod hpad (y n), mul_add, Finset.mul_sum]
    rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_mul]; push_cast; ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      have hw_exp : ∀ n ∈ S, (w n : ℂ) * (cHat h * eZ M (h * y n)) =
          cHat h * eZ M ((-h) * (Mj : ZMod M)) *
            ∑ g₁ ∈ T0, ∑ g₂ ∈ T0,
              if Nat.lcm g₁ g₂ ∣ n then ((lam0 g₁ * lam0 g₂ : ℝ) : ℂ) * eZ M (h * (B : ZMod M) * (n : ZMod M)⁻¹)
              else 0 := by
        intro n _
        have hwn : (w n : ℂ) = ∑ g₁ ∈ T0, ∑ g₂ ∈ T0,
            if Nat.lcm g₁ g₂ ∣ n then ((lam0 g₁ * lam0 g₂ : ℝ) : ℂ) else 0 := by
          dsimp only [w]
          rw [sq, Finset.sum_filter, Finset.sum_mul_sum]
          push_cast
          refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_congr rfl fun g₂ _ => ?_
          by_cases h1 : g₁ ∣ n <;> by_cases h2 : g₂ ∣ n
          · rw [if_pos h1, if_pos h2, if_pos (Nat.lcm_dvd h1 h2)]
          · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (dvd_trans (Nat.dvd_lcm_right g₁ g₂) h))]; simp
          · rw [if_neg h1, if_neg (fun h => h1 (dvd_trans (Nat.dvd_lcm_left g₁ g₂) h))]; simp
          · rw [if_neg h1, if_neg (fun h => h1 (dvd_trans (Nat.dvd_lcm_left g₁ g₂) h))]; simp
        have hey : eZ M (h * y n) = eZ M ((-h) * (Mj : ZMod M)) * eZ M (h * (B : ZMod M) * (n : ZMod M)⁻¹) := by
          rw [← eZ_add]; congr 1; dsimp only [y]; ring
        rw [hwn, hey]
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₁ _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g₂ _ => ?_
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hw_exp, ← Finset.mul_sum]
      refine congrArg (fun z : ℂ => cHat h * eZ M ((-h) * (Mj : ZMod M)) * z) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g₂ _ => ?_
      rw [← Finset.sum_filter, ← Finset.mul_sum]
      refine congrArg (fun z : ℂ => ((lam0 g₁ * lam0 g₂ : ℝ) : ℂ) * z) ?_
      have hfeq : S.filter (fun n => Nat.lcm g₁ g₂ ∣ n) =
          (Ioc A B_end).filter (fun n => Nat.lcm g₁ g₂ ∣ n ∧ n ≡ u [MOD d] ∧ n.Coprime H) := by
        ext n; simp only [S, mem_filter]; tauto
      rw [hfeq]
  -- Step 2: Take `.re` and bound the `h ≠ 0` sum via triangle inequality!
  have hre := congrArg Complex.re hdft_eq
  simp only [Complex.ofReal_re, Complex.add_re] at hre
  rw [hre]
  refine add_le_add le_rfl ?_
  refine (Complex.re_le_norm _).trans ?_
  set Cfac : ℝ := ((((B_end - A : ℕ) : ℝ) / (M : ℝ)) + 2 + Real.log (M : ℝ)) *
    (2 * (M.divisors.card : ℝ) * (d : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((3 : ℝ) / 4))
  have hCfac_nn : 0 ≤ Cfac := by
    have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_pos)
    positivity
  have hcHat_le : ∀ h ∈ (Finset.univ : Finset (ZMod M)).erase 0,
      ‖cHat h‖ ≤ 1 / (2 * (distMod M h : ℝ)) := by
    intro h hh
    have hne : -h ≠ 0 := neg_ne_zero.mpr (mem_erase.mp hh).1
    dsimp only [cHat]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hrange : range H_pad = Ico 0 H_pad := by ext x; simp
    rw [hrange]
    have hb := norm_sum_Ico_eM_le (M := M) 0 H_pad hne
    rw [distMod_neg] at hb
    calc (M : ℝ)⁻¹ * ‖∑ x ∈ Ico 0 H_pad, eZ M ((-h) * (x : ZMod M))‖
        ≤ (M : ℝ)⁻¹ * ((M : ℝ) / (2 * (distMod M h : ℝ))) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 1 / (2 * (distMod M h : ℝ)) := by field_simp [hM_posR.ne']
  have hinner_g : ∀ h ∈ (Finset.univ : Finset (ZMod M)).erase 0,
      ‖∑ g₁ ∈ T0, ∑ g₂ ∈ T0, ((lam0 g₁ * lam0 g₂ : ℝ) : ℂ) *
          ∑ n ∈ (Ioc A B_end).filter (fun n => Nat.lcm g₁ g₂ ∣ n ∧ n ≡ u [MOD d] ∧ n.Coprime H),
            eZ M (h * (B : ZMod M) * (n : ZMod M)⁻¹)‖ ≤
        (D : ℝ) ^ 6 * Cfac * (Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4) := by
    intro h _
    calc _ ≤ ∑ g₁ ∈ T0, ∑ g₂ ∈ T0,
              ‖((lam0 g₁ * lam0 g₂ : ℝ) : ℂ) *
                ∑ n ∈ (Ioc A B_end).filter (fun n => Nat.lcm g₁ g₂ ∣ n ∧ n ≡ u [MOD d] ∧ n.Coprime H),
                  eZ M (h * (B : ZMod M) * (n : ZMod M)⁻¹)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ g₁ ∈ T0, ∑ g₂ ∈ T0,
              (|lam0 g₁| * |lam0 g₂|) * (Cfac * (Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4)) := by
            refine Finset.sum_le_sum fun g₁ hg₁ => Finset.sum_le_sum fun g₂ hg₂ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
            have hq_pos : 0 < Nat.lcm g₁ g₂ :=
              Nat.pos_of_ne_zero (Nat.lcm_ne_zero (hT0_mem g₁ hg₁).1.ne' (hT0_mem g₂ hg₂).1.ne')
            have hqM : (Nat.lcm g₁ g₂).Coprime M :=
              hQ0_cop_M.coprime_dvd_left (Nat.lcm_dvd (hT0_mem g₁ hg₁).2.2 (hT0_mem g₂ hg₂).2.2)
            have hinc := incomplete_inv_sum_bound hH hd hq_pos hAB hqM hud hBH h
            have hinc' : ‖∑ n ∈ (Ioc A B_end).filter (fun n => Nat.lcm g₁ g₂ ∣ n ∧ n ≡ u [MOD d] ∧ n.Coprime H),
                eZ M (h * (B : ZMod M) * (n : ZMod M)⁻¹)‖ ≤ Cfac * (Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4) := by
              dsimp only [Cfac]; linarith
            exact mul_le_mul_of_nonneg_left hinc' (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = (∑ g ∈ T0, |lam0 g|) ^ 2 * (Cfac * (Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4)) := by
            symm
            rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun g₁ _ => Finset.sum_mul _ _ _
      _ ≤ ((D : ℝ) ^ 3) ^ 2 * (Cfac * (Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => abs_nonneg _) hL1_0 2)
              (mul_nonneg hCfac_nn (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      _ = (D : ℝ) ^ 6 * Cfac * (Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4) := by ring
  calc ‖∑ h ∈ (Finset.univ : Finset (ZMod M)).erase 0,
          cHat h * eZ M ((-h) * (Mj : ZMod M)) *
          ∑ g₁ ∈ T0, ∑ g₂ ∈ T0, ((lam0 g₁ * lam0 g₂ : ℝ) : ℂ) *
            ∑ n ∈ (Ioc A B_end).filter (fun n => Nat.lcm g₁ g₂ ∣ n ∧ n ≡ u [MOD d] ∧ n.Coprime H),
              eZ M (h * (B : ZMod M) * (n : ZMod M)⁻¹)‖
      ≤ ∑ h ∈ (Finset.univ : Finset (ZMod M)).erase 0,
          ‖cHat h‖ * ‖eZ M ((-h) * (Mj : ZMod M))‖ *
          ‖∑ g₁ ∈ T0, ∑ g₂ ∈ T0, ((lam0 g₁ * lam0 g₂ : ℝ) : ℂ) *
            ∑ n ∈ (Ioc A B_end).filter (fun n => Nat.lcm g₁ g₂ ∣ n ∧ n ≡ u [MOD d] ∧ n.Coprime H),
              eZ M (h * (B : ZMod M) * (n : ZMod M)⁻¹)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
        rw [norm_mul, norm_mul]
    _ ≤ ∑ h ∈ (Finset.univ : Finset (ZMod M)).erase 0,
          ((D : ℝ) ^ 6 * Cfac) * (((Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4)) / (2 * (distMod M h : ℝ))) := by
        refine Finset.sum_le_sum fun h hh => ?_
        rw [norm_eZ, mul_one]
        have h1 := hcHat_le h hh
        have h2 := hinner_g h hh
        have h3 := mul_le_mul h1 h2 (norm_nonneg _)
          (div_nonneg zero_le_one (mul_nonneg zero_le_two (Nat.cast_nonneg _)))
        calc ‖cHat h‖ * _ ≤ (1 / (2 * (distMod M h : ℝ))) * ((D : ℝ) ^ 6 * Cfac * (Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4)) := h3
          _ = ((D : ℝ) ^ 6 * Cfac) * (((Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4)) / (2 * (distMod M h : ℝ))) := by ring
    _ = ((D : ℝ) ^ 6 * Cfac) *
          ∑ h ∈ (Finset.univ : Finset (ZMod M)).erase 0,
            ((Nat.gcd h.val H : ℝ) ^ ((1 : ℝ) / 4)) / (2 * (distMod M h : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ ((D : ℝ) ^ 6 * Cfac) * ((H.divisors.card : ℝ) * (1 + Real.log (M : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_gcd_rpow_div_two_distMod_le hH (dvd_mul_right H d))
          (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 6) hCfac_nn)
    _ = (D : ℝ) ^ 6 * ((((B_end - A : ℕ) : ℝ) / (M : ℝ)) + 2 + Real.log (M : ℝ)) *
          (2 * (M.divisors.card : ℝ) * (H.divisors.card : ℝ) * (1 + Real.log (M : ℝ)) *
            (d : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((3 : ℝ) / 4)) := by
        dsimp only [Cfac]; ring

end H3Hyperbola

-- H3Bridge & H3Main (appended after Erdos687PrimeBin, H3Kloosterman, H3Selberg, H3Hyperbola)

namespace H3Main

open Finset Filter Real
open scoped Classical
open H3Kloosterman H3Selberg H3Hyperbola

lemma primesLE_eq_range_filter (n : ℕ) :
    Nat.primesLE n = (Finset.range (n + 1)).filter Nat.Prime := by
  ext p; simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_range]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, h2⟩

lemma prod_primesLE_le_exp (n : ℕ) :
    ((∏ p ∈ Nat.primesLE n, p : ℕ) : ℝ) ≤ Real.exp (Real.log 4 * (n : ℝ)) := by
  have hpos : (0 : ℝ) < ((∏ p ∈ Nat.primesLE n, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_pos fun p hp => (Nat.mem_primesLE.mp hp).2.pos
  rw [← Real.log_le_iff_le_exp hpos, Nat.cast_prod, Real.log_prod]
  · have h1 := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) (Nat.cast_nonneg n)
    rw [Chebyshev.theta_eq_sum_primesLE_log] at h1
    exact h1
  · intro p hp; exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero

lemma km_props (H p : ℕ) (C0 : ℤ) (hp : 0 < p) (hHp : H.Coprime p) :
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

lemma mem_primeBin_iff {R θ : ℝ} (hR : 0 ≤ R) (hθ : 0 ≤ θ) (p : ℕ) :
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

/-- Arithmetic bridge: for a fixed tuple `v = (u0, k0, u1, m1) ∈ Fset`, produce `u` (coprime to `d`)
and `B : ℤ` (`Int.gcd B H = 1`) such that any prime `p` with `tuple(p) = v` on a short subinterval
`(a, b]` lies in the modular hyperbola set `((B * p⁻¹ - Mj) mod M).val < 2 * H`. -/
lemma tuple_arithmetic_bridge
    {H d0 d1 : ℕ} (hH : 2 ≤ H) (hd0 : 0 < d0) (hd1 : 0 < d1) (hcop01 : d0.Coprime d1)
    (hd0H : d0 ∣ H) (hd1H : d1.Coprime H) (hd2 : 2 ≤ d0 * d1)
    {C0 : ℤ} (hC0H : Int.gcd C0 (H : ℤ) = 1)
    {u0 k0 u1 m1 : ℕ} (hu0_lt : u0 < d0) (hu0_cop : u0.Coprime d0) (hk0_lt : k0 < d0)
    (hu1_lt : u1 < d1) (hu1_cop : u1.Coprime d1) (hm1_lt : m1 < d1) :
    ∃ (u : ℕ) (B : ℤ),
      u.Coprime (d0 * d1) ∧ Int.gcd B (H : ℤ) = 1 ∧
      ∀ (p a b : ℕ), 0 < p → H.Coprime p → p.Coprime (d0 * d1) →
        a < p → p ≤ b →
        |(C0 : ℝ) / (p : ℝ) - (C0 : ℝ) / (b : ℝ)| ≤ (H : ℝ) / 4 →
        let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
        let m := (C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ)
        (p % d0, k % d0, p % d1, (m % (d1 : ℤ)).toNat) = (u0, k0, u1, m1) →
        let M := H * (d0 * d1)
        let Mj : ℤ := ⌊(C0 : ℝ) / (b : ℝ) - (H : ℝ) / 4⌋
        p ≡ u [MOD d0 * d1] ∧
        (((B : ZMod M) * (p : ZMod M)⁻¹ - (Mj : ZMod M)).val < 2 * H) := by
  haveI : NeZero d1 := ⟨hd1.ne'⟩
  set d := d0 * d1
  set M := H * d
  have hM_pos : 0 < M := Nat.mul_pos (by omega) (by omega)
  haveI : NeZero M := ⟨hM_pos.ne'⟩
  let u := (Nat.chineseRemainder hcop01 u0 u1).1
  have hu_d0 : u ≡ u0 [MOD d0] := (Nat.chineseRemainder hcop01 u0 u1).2.1
  have hu_d1 : u ≡ u1 [MOD d1] := (Nat.chineseRemainder hcop01 u0 u1).2.2
  have hu_cop : u.Coprime d :=
    (coprime_of_modEq hu_d0 hu0_cop).mul_right (coprime_of_modEq hu_d1 hu1_cop)
  let k1 : ℕ := (((u1 : ZMod d1) * (m1 : ZMod d1) - (C0 : ZMod d1)) * (H : ZMod d1)⁻¹).val
  let kstar := (Nat.chineseRemainder hcop01 k0 k1).1
  have hkstar_d0 : kstar ≡ k0 [MOD d0] := (Nat.chineseRemainder hcop01 k0 k1).2.1
  have hkstar_d1 : kstar ≡ k1 [MOD d1] := (Nat.chineseRemainder hcop01 k0 k1).2.2
  let B : ℤ := C0 + (H : ℤ) * (kstar : ℤ)
  have hBH : Int.gcd B (H : ℤ) = 1 := by
    dsimp only [B]
    have heq : C0 + (H : ℤ) * (kstar : ℤ) = C0 + (kstar : ℤ) * (H : ℤ) := by ring
    rw [heq, Int.gcd_add_mul_right_left]
    exact hC0H
  refine ⟨u, B, hu_cop, hBH, ?_⟩
  intro p a b hp_pos hHp hpd hap hpb hclose k m htup M' Mj
  have hpd0 : p % d0 = u0 := congrArg Prod.fst htup
  have hkd0 : k % d0 = k0 := congrArg (fun x => x.2.1) htup
  have hpd1 : p % d1 = u1 := congrArg (fun x => x.2.2.1) htup
  have hmd1 : (m % (d1 : ℤ)).toNat = m1 := congrArg (fun x => x.2.2.2) htup
  -- 1. `p ≡ u [MOD d]`
  have hpu : p ≡ u [MOD d] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop01]
    refine ⟨?_, ?_⟩
    · exact (show p ≡ u0 [MOD d0] by rw [Nat.ModEq, hpd0, Nat.mod_eq_of_lt hu0_lt]).trans hu_d0.symm
    · exact (show p ≡ u1 [MOD d1] by rw [Nat.ModEq, hpd1, Nat.mod_eq_of_lt hu1_lt]).trans hu_d1.symm
  -- 2. `k ≡ kstar [MOD d]`
  obtain ⟨hk_lt, hpm_eq⟩ := km_props H p C0 hp_pos hHp
  change (p : ℤ) * m = C0 + (H : ℤ) * (k : ℤ) at hpm_eq
  have hk_mod_d : k ≡ kstar [MOD d] := by
    rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop01]
    refine ⟨?_, ?_⟩
    · exact (show k ≡ k0 [MOD d0] by rw [Nat.ModEq, hkd0, Nat.mod_eq_of_lt hk0_lt]).trans hkstar_d0.symm
    · have hm_zmod : (m : ZMod d1) = (m1 : ZMod d1) := by
        have hd1Z : (0 : ℤ) < (d1 : ℤ) := by exact_mod_cast hd1
        have hm_nn : 0 ≤ m % (d1 : ℤ) := Int.emod_nonneg m hd1Z.ne'
        have hm_eq : m % (d1 : ℤ) = (m1 : ℤ) := by rw [← hmd1, Int.toNat_of_nonneg hm_nn]
        have hcong : m ≡ (m1 : ℤ) [ZMOD (d1 : ℤ)] := by rw [← hm_eq]; exact (Int.mod_modEq m (d1 : ℤ)).symm
        simpa using (ZMod.intCast_eq_intCast_iff m (m1 : ℤ) d1).mpr hcong
      have hp_zmod : (p : ZMod d1) = (u1 : ZMod d1) := by
        have : p ≡ u1 [MOD d1] := by rw [Nat.ModEq, hpd1, Nat.mod_eq_of_lt hu1_lt]
        exact (ZMod.natCast_eq_natCast_iff p u1 d1).mpr this
      have hcast := congrArg (fun x : ℤ => (x : ZMod d1)) hpm_eq
      simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast, hp_zmod, hm_zmod] at hcast
      have hH_unit : IsUnit (H : ZMod d1) := (ZMod.isUnit_iff_coprime H d1).mpr hd1H.symm
      have hk_zmod : (k : ZMod d1) = (k1 : ZMod d1) := by
        have hsub : (H : ZMod d1) * (k : ZMod d1) = (u1 : ZMod d1) * (m1 : ZMod d1) - (C0 : ZMod d1) := by
          linear_combination -hcast
        dsimp only [k1]
        rw [ZMod.natCast_zmod_val, ← hsub, mul_comm (H : ZMod d1), mul_assoc,
          ZMod.mul_inv_of_unit _ hH_unit, mul_one]
      exact ((ZMod.natCast_eq_natCast_iff k k1 d1).mp hk_zmod).trans hkstar_d1.symm
  -- 3. `(m : ZMod M) = (B : ZMod M) * (p : ZMod M)⁻¹`
  have hm_zmodM : (m : ZMod M) = (B : ZMod M) * (p : ZMod M)⁻¹ := by
    have hdvd_d : (d : ℤ) ∣ (k : ℤ) - (kstar : ℤ) := by
      have h1 : (k : ℤ) ≡ (kstar : ℤ) [ZMOD (d : ℤ)] := Int.natCast_modEq_iff.mpr hk_mod_d
      exact Int.modEq_iff_dvd.mp h1.symm
    have hdvd_M : (M : ℤ) ∣ (p : ℤ) * m - B := by
      have heq : (p : ℤ) * m - B = (H : ℤ) * ((k : ℤ) - (kstar : ℤ)) := by
        dsimp only [B]; linarith [hpm_eq]
      rw [heq]; dsimp only [M]; push_cast
      exact mul_dvd_mul_left (H : ℤ) hdvd_d
    have hcongM : (p : ℤ) * m ≡ B [ZMOD (M : ℤ)] := (Int.modEq_iff_dvd.mpr hdvd_M).symm
    have hzM := (ZMod.intCast_eq_intCast_iff _ _ M).mpr hcongM
    simp only [Int.cast_mul, Int.cast_natCast] at hzM
    have hp_unit : IsUnit (p : ZMod M) := (ZMod.isUnit_iff_coprime p M).mpr (hHp.symm.mul_right hpd)
    calc (m : ZMod M) = (p : ZMod M)⁻¹ * ((p : ZMod M) * (m : ZMod M)) := by
          rw [← mul_assoc, ZMod.inv_mul_of_unit _ hp_unit, one_mul]
      _ = (B : ZMod M) * (p : ZMod M)⁻¹ := by rw [hzM, mul_comm]
  -- 4. Bounds `0 ≤ m - Mj < 2 * H`
  have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hpm_R : (p : ℝ) * (m : ℝ) = (C0 : ℝ) + (H : ℝ) * (k : ℝ) := by exact_mod_cast hpm_eq
  have hm_lo : (C0 : ℝ) / (p : ℝ) ≤ (m : ℝ) := by
    rw [div_le_iff₀ hp_posR]
    have hHk_nn : (0 : ℝ) ≤ (H : ℝ) * (k : ℝ) := by positivity
    linarith
  have hm_hi : (m : ℝ) < (C0 : ℝ) / (p : ℝ) + (H : ℝ) := by
    have hk_ltR : (k : ℝ) < (p : ℝ) := by exact_mod_cast hk_lt
    have hH_posR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    have h1 : (p : ℝ) * (m : ℝ) < (C0 : ℝ) + (H : ℝ) * (p : ℝ) := by nlinarith
    have h2 : (m : ℝ) < ((C0 : ℝ) + (H : ℝ) * (p : ℝ)) / (p : ℝ) := (lt_div_iff₀ hp_posR).mpr (by linarith)
    have h3 : ((C0 : ℝ) + (H : ℝ) * (p : ℝ)) / (p : ℝ) = (C0 : ℝ) / (p : ℝ) + (H : ℝ) := by
      field_simp [hp_posR.ne']
    linarith
  have hclose_lo : (C0 : ℝ) / (b : ℝ) - (H : ℝ) / 4 ≤ (C0 : ℝ) / (p : ℝ) := by
    linarith [(abs_le.mp hclose).1]
  have hclose_hi : (C0 : ℝ) / (p : ℝ) ≤ (C0 : ℝ) / (b : ℝ) + (H : ℝ) / 4 := by
    linarith [(abs_le.mp hclose).2]
  have hMj_le : (Mj : ℝ) ≤ (C0 : ℝ) / (b : ℝ) - (H : ℝ) / 4 := Int.floor_le _
  have hMj_gt : (C0 : ℝ) / (b : ℝ) - (H : ℝ) / 4 - 1 < (Mj : ℝ) := by
    have := Int.lt_floor_add_one ((C0 : ℝ) / (b : ℝ) - (H : ℝ) / 4)
    linarith
  have hdiff_nn : (0 : ℤ) ≤ m - Mj := by
    have : (Mj : ℝ) ≤ (m : ℝ) := by linarith
    have : Mj ≤ m := by exact_mod_cast this
    omega
  have hdiff_lt : m - Mj < (2 * H : ℤ) := by
    have hH2 : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH
    have : (m : ℝ) < (Mj : ℝ) + 2 * (H : ℝ) := by linarith
    have : (m : ℝ) - (Mj : ℝ) < ((2 * H : ℕ) : ℝ) := by push_cast; linarith
    have : ((m - Mj : ℤ) : ℝ) < (((2 * H : ℕ) : ℤ) : ℝ) := by push_cast; linarith
    have hZ : m - Mj < ((2 * H : ℕ) : ℤ) := by exact_mod_cast this
    simpa using hZ
  let r : ℕ := (m - Mj).toNat
  have hr_cast : (r : ℤ) = m - Mj := Int.toNat_of_nonneg hdiff_nn
  have hr_lt : r < 2 * H := by
    have : (r : ℤ) < ((2 * H : ℕ) : ℤ) := by rw [hr_cast]; simpa using hdiff_lt
    exact_mod_cast this
  have hr_lt_M : r < M := by
    have h2HM : 2 * H ≤ M := by
      dsimp only [M, d]
      calc 2 * H = H * 2 := by ring
        _ ≤ H * (d0 * d1) := Nat.mul_le_mul_left H hd2
    omega
  refine ⟨hpu, ?_⟩
  have hz_eq : (B : ZMod M) * (p : ZMod M)⁻¹ - (Mj : ZMod M) = (r : ZMod M) := by
    rw [← hm_zmodM, ← Int.cast_sub, ← hr_cast, Int.cast_natCast]
  change ((B : ZMod M) * (p : ZMod M)⁻¹ - (Mj : ZMod M)).val < 2 * H
  rw [hz_eq, ZMod.val_natCast_of_lt hr_lt_M]
  exact hr_lt

/-- Partition `Ioc A_tot B_tot` into `K` subintervals `Ioc (a j) (b j)` of length `≤ step`. -/
lemma subinterval_partition_props (A_tot B_tot K : ℕ) (hAB : A_tot ≤ B_tot) (hK : 1 ≤ K) :
    let step := (B_tot - A_tot) / K + 1
    let a : ℕ → ℕ := fun j => min (A_tot + j * step) B_tot
    let b : ℕ → ℕ := fun j => min (A_tot + (j + 1) * step) B_tot
    (∀ j, a j ≤ b j ∧ b j - a j ≤ step ∧ A_tot ≤ a j ∧ b j ≤ B_tot) ∧
    (Ioc A_tot B_tot = (range K).biUnion (fun j => Ioc (a j) (b j))) ∧
    ((range K : Set ℕ).PairwiseDisjoint (fun j => Ioc (a j) (b j))) ∧
    (∑ j ∈ range K, (b j - a j) = B_tot - A_tot) := by
  dsimp only
  set step := (B_tot - A_tot) / K + 1
  set a : ℕ → ℕ := fun j => min (A_tot + j * step) B_tot
  set b : ℕ → ℕ := fun j => min (A_tot + (j + 1) * step) B_tot
  have hstep_pos : 0 < step := by positivity
  have hKstep : B_tot - A_tot < K * step := by
    have hdm := Nat.div_add_mod (B_tot - A_tot) K
    have hrm := Nat.mod_lt (B_tot - A_tot) (by omega : 0 < K)
    dsimp only [step]; rw [Nat.mul_add, Nat.mul_one]; omega
  have hbasic : ∀ j, a j ≤ b j ∧ b j - a j ≤ step ∧ A_tot ≤ a j ∧ b j ≤ B_tot := by
    intro j
    dsimp only [a, b]
    have hmul : j * step ≤ (j + 1) * step := by rw [Nat.add_mul, Nat.one_mul]; omega
    have hdiff : (j + 1) * step - j * step = step := by rw [Nat.add_mul, Nat.one_mul]; omega
    refine ⟨?_, ?_, ?_, min_le_right _ _⟩ <;> omega
  have hpart : Ioc A_tot B_tot = (range K).biUnion (fun j => Ioc (a j) (b j)) := by
    ext n; simp only [mem_Ioc, mem_biUnion, mem_range]
    constructor
    · rintro ⟨hgt, hle⟩
      let j := (n - A_tot - 1) / step
      have hj_lt : j < K := by
        apply (Nat.div_lt_iff_lt_mul hstep_pos).mpr
        have hsub_lt : n - A_tot - 1 < B_tot - A_tot := by omega
        exact hsub_lt.trans hKstep
      have hdm : step * j + (n - A_tot - 1) % step = n - A_tot - 1 := Nat.div_add_mod (n - A_tot - 1) step
      have hrm : (n - A_tot - 1) % step < step := Nat.mod_lt (n - A_tot - 1) hstep_pos
      refine ⟨j, hj_lt, ?_, ?_⟩
      · dsimp only [a]
        have h1 : j * step ≤ n - A_tot - 1 := by rw [mul_comm]; exact Nat.mul_div_le _ _
        omega
      · dsimp only [b]
        have h2 : n - A_tot - 1 < (j + 1) * step := by
          rw [Nat.add_mul, Nat.one_mul, mul_comm j step]; omega
        omega
    · rintro ⟨j, _, h1, h2⟩
      have hb := hbasic j
      omega
  have hpw : (range K : Set ℕ).PairwiseDisjoint (fun j => Ioc (a j) (b j)) := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro n h1 h2
    obtain ⟨h1l, h1r⟩ := mem_Ioc.mp h1
    obtain ⟨h2l, h2r⟩ := mem_Ioc.mp h2
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : b j₁ ≤ a j₂ := by
        dsimp only [a, b]
        have : (j₁ + 1) * step ≤ j₂ * step := Nat.mul_le_mul_right step hlt
        omega
      omega
    · have hle : b j₂ ≤ a j₁ := by
        dsimp only [a, b]
        have : (j₂ + 1) * step ≤ j₁ * step := Nat.mul_le_mul_right step hgt
        omega
      omega
  have hsum : ∑ j ∈ range K, (b j - a j) = B_tot - A_tot := by
    have hcard := congrArg Finset.card hpart
    rw [Nat.card_Ioc, Finset.card_biUnion hpw] at hcard
    simpa [Nat.card_Ioc] using hcard.symm
  exact ⟨hbasic, hpart, hpw, hsum⟩

/-- Master single-tuple count bound combining arithmetic bridge, subinterval partition,
DFT + Kloosterman fourth-moment bound, and double Selberg sieve. -/
theorem single_tuple_count_bound
    {R θ : ℝ} (hR : 2 ≤ R) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    {H d0 d1 K D : ℕ} (hH : 2 ≤ H) (hd0 : 0 < d0) (hd1 : 0 < d1) (hcop01 : d0.Coprime d1)
    (hd0H : d0 ∣ H) (hd1H : d1.Coprime H) (hd2 : 2 ≤ d0 * d1)
    (hK : 1 ≤ K) (hD2 : 2 ≤ D) (hDR : (D : ℝ) ≤ R)
    {C0 : ℤ} (hC0H : Int.gcd C0 (H : ℤ) = 1)
    (hstep_close : |(C0 : ℝ)| * ((((⌊(1 + θ) * R⌋₊ - ⌊R⌋₊) / K + 1 : ℕ) : ℝ)) / (R ^ 2) ≤ (H : ℝ) / 4)
    (hP_cop : ∀ p ∈ (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊), p.Coprime (d0 * d1))
    {u0 k0 u1 m1 : ℕ} (hu0_lt : u0 < d0) (hu0_cop : u0.Coprime d0) (hk0_lt : k0 < d0)
    (hu1_lt : u1 < d1) (hu1_cop : u1.Coprime d1) (hm1_lt : m1 < d1) :
    let P := (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊)
    let A_tot := ⌊R⌋₊
    let B_tot := ⌊(1 + θ) * R⌋₊
    let d := d0 * d1
    let M := H * d
    ((P.filter fun p => H.Coprime p ∧
      let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
      (p % d0, k % d0, p % d1, (((C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ)) % (d1 : ℤ)).toNat) =
        (u0, k0, u1, m1)).card : ℝ) ≤
      (2 / (d : ℝ)) * (((B_tot - A_tot : ℕ) : ℝ) / ((d.totient : ℝ) * Real.log (D : ℝ)) + (D : ℝ) ^ 12) +
      (D : ℝ) ^ 6 * ((((B_tot - A_tot : ℕ) : ℝ) / (M : ℝ)) + (K : ℝ) * (2 + Real.log (M : ℝ))) *
        (2 * (M.divisors.card : ℝ) * (H.divisors.card : ℝ) * (1 + Real.log (M : ℝ)) *
          (d : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((3 : ℝ) / 4)) := by
  dsimp only
  let P := (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊)
  let A_tot := ⌊R⌋₊
  let B_tot := ⌊(1 + θ) * R⌋₊
  let d := d0 * d1
  let M := H * d
  have hH_pos : 0 < H := by omega
  have hd_pos : 0 < d := by omega
  have hM_pos : 0 < M := Nat.mul_pos hH_pos hd_pos
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hAB : A_tot ≤ B_tot := Nat.floor_mono (by nlinarith)
  have h2HM : 2 * H ≤ M := by
    dsimp only [M]; calc 2 * H = H * 2 := by ring
      _ ≤ H * d := Nat.mul_le_mul_left H hd2
  obtain ⟨u, B, hu_cop, hBH, hbridge⟩ :=
    tuple_arithmetic_bridge hH hd0 hd1 hcop01 hd0H hd1H hd2 hC0H hu0_lt hu0_cop hk0_lt hu1_lt hu1_cop hm1_lt
  obtain ⟨hbasic, hpart, hpw, hsum_len⟩ := subinterval_partition_props A_tot B_tot K hAB hK
  let step := (B_tot - A_tot) / K + 1
  let a : ℕ → ℕ := fun j => min (A_tot + j * step) B_tot
  let b : ℕ → ℕ := fun j => min (A_tot + (j + 1) * step) B_tot
  let P0 := ((range (D + 1)).filter Nat.Prime).filter (fun t => ¬ t ∣ M)
  let T0 := selbergSupport P0 D
  let lam0 := selbergLam P0 D
  let w : ℕ → ℝ := fun n => (∑ g ∈ T0.filter (· ∣ n), lam0 g) ^ 2
  have hP0 : ∀ p ∈ P0, p.Prime := fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2
  obtain ⟨_, _, _, _, hcop0, _, _⟩ := selberg_weights_props hP0 (by omega : 1 ≤ D)
  let Pv := P.filter fun p => H.Coprime p ∧
    let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
    (p % d0, k % d0, p % d1, (((C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ)) % (d1 : ℤ)).toNat) = (u0, k0, u1, m1)
  -- Step 1: Every `p ∈ Pv` lies in `Ioc A_tot B_tot` and satisfies `w p = 1`.
  have hPv_sub : Pv ⊆ Ioc A_tot B_tot := by
    intro p hp
    have hpP : p ∈ P := (mem_filter.mp hp).1
    obtain ⟨_, hgt, hle⟩ := (mem_primeBin_iff (by linarith) hθ0.le p).mp hpP
    exact mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith)).mpr hgt, (Nat.le_floor_iff (by positivity)).mpr hle⟩
  have hPv_w : ∀ p ∈ Pv, w p = 1 := by
    intro p hp
    have hpP : p ∈ P := (mem_filter.mp hp).1
    obtain ⟨hpr, hgt, _⟩ := (mem_primeBin_iff (by linarith) hθ0.le p).mp hpP
    have hsum1 : ∑ g ∈ T0.filter (· ∣ p), lam0 g = 1 := by
      apply hcop0
      intro t ht htp
      have ht_le : t ≤ D := by
        have := (mem_range.mp (mem_filter.mp (mem_filter.mp ht).1).1); omega
      have ht_pr : t.Prime := hP0 t ht
      have ht_eq : t = p := (Nat.prime_dvd_prime_iff_eq ht_pr hpr).mp htp
      have htR : (t : ℝ) ≤ R := (by exact_mod_cast ht_le : (t : ℝ) ≤ (D : ℝ)).trans hDR
      rw [ht_eq] at htR; linarith
    dsimp only [w]; rw [hsum1, one_pow]
  -- Step 2: Partition `Pv` across the `K` subintervals `Ioc (a j) (b j)`.
  have hcard_le_sum : (Pv.card : ℝ) ≤
      ∑ j ∈ range K,
        ∑ n ∈ (Ioc (a j) (b j)).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H ∧
            (((B : ZMod M) * (n : ZMod M)⁻¹ - ((⌊(C0 : ℝ) / (b j : ℝ) - (H : ℝ) / 4⌋ : ℤ) : ZMod M)).val < 2 * H)),
          w n := by
    have hPv_part : Pv = (range K).biUnion (fun j => Pv.filter (fun p => p ∈ Ioc (a j) (b j))) := by
      ext p; simp only [mem_biUnion, mem_range, mem_filter]
      constructor
      · intro hp
        have hpI : p ∈ Ioc A_tot B_tot := hPv_sub hp
        rw [hpart] at hpI
        obtain ⟨j, hj, hpj⟩ := mem_biUnion.mp hpI
        exact ⟨j, mem_range.mp hj, hp, hpj⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    have hPv_pw : (range K : Set ℕ).PairwiseDisjoint (fun j => Pv.filter (fun p => p ∈ Ioc (a j) (b j))) := by
      intro j₁ hj₁ j₂ hj₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p h1 h2
      exact Finset.disjoint_left.mp (hpw hj₁ hj₂ hne) (mem_filter.mp h1).2 (mem_filter.mp h2).2
    have hcard_eq : (Pv.card : ℝ) = ∑ j ∈ range K, ∑ p ∈ Pv.filter (fun p => p ∈ Ioc (a j) (b j)), w p := by
      have h1 : (Pv.card : ℝ) = ∑ p ∈ Pv, w p := by
        rw [Finset.sum_congr rfl hPv_w, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [h1]
      conv_lhs => rw [hPv_part]; exact Finset.sum_biUnion hPv_pw
    rw [hcard_eq]
    refine Finset.sum_le_sum fun j _ => ?_
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
    intro p hp
    obtain ⟨hpPv, hpI⟩ := mem_filter.mp hp
    obtain ⟨hpP, hHp, htup⟩ := mem_filter.mp hpPv
    obtain ⟨hpr, hgtR, _⟩ := (mem_primeBin_iff (by linarith) hθ0.le p).mp hpP
    obtain ⟨hap, hpb⟩ := mem_Ioc.mp hpI
    have hpd : p.Coprime d := hP_cop p hpP
    have hbj_gtR : R < (b j : ℝ) := lt_of_lt_of_le hgtR (by exact_mod_cast hpb)
    have hclose : |(C0 : ℝ) / (p : ℝ) - (C0 : ℝ) / (b j : ℝ)| ≤ (H : ℝ) / 4 := by
      have hp_posR : (0 : ℝ) < (p : ℝ) := by linarith
      have hbj_posR : (0 : ℝ) < (b j : ℝ) := by linarith
      have hsub_eq : (C0 : ℝ) / (p : ℝ) - (C0 : ℝ) / (b j : ℝ) =
          (C0 : ℝ) * ((b j : ℝ) - (p : ℝ)) / ((p : ℝ) * (b j : ℝ)) := by
        field_simp [hp_posR.ne', hbj_posR.ne']
      rw [hsub_eq, abs_div, abs_mul, abs_of_pos (mul_pos hp_posR hbj_posR)]
      have hdiff_nn : 0 ≤ (b j : ℝ) - (p : ℝ) := by
        have : (p : ℝ) ≤ (b j : ℝ) := by exact_mod_cast hpb
        linarith
      rw [abs_of_nonneg hdiff_nn]
      have hdiff_le : (b j : ℝ) - (p : ℝ) ≤ (step : ℝ) := by
        have hlen_j : b j - a j ≤ step := (hbasic j).2.1
        have hnat : b j - p ≤ step := by omega
        have : ((b j - p : ℕ) : ℝ) ≤ (step : ℝ) := by exact_mod_cast hnat
        rwa [Nat.cast_sub hpb] at this
      have hR2_le : R ^ 2 ≤ (p : ℝ) * (b j : ℝ) := by nlinarith
      calc |(C0 : ℝ)| * ((b j : ℝ) - (p : ℝ)) / ((p : ℝ) * (b j : ℝ))
          ≤ |(C0 : ℝ)| * (step : ℝ) / ((p : ℝ) * (b j : ℝ)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _))
              (mul_nonneg hp_posR.le hbj_posR.le)
        _ ≤ |(C0 : ℝ)| * (step : ℝ) / (R ^ 2) :=
            div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
              (sq_pos_of_pos (by linarith : (0 : ℝ) < R)) hR2_le
        _ ≤ (H : ℝ) / 4 := hstep_close
    obtain ⟨hpu, hval⟩ := hbridge p (a j) (b j) hpr.pos hHp hpd hap hpb hclose htup
    exact mem_filter.mpr ⟨hpI, hpu, hHp.symm, hval⟩
  -- Step 3: Apply `single_subinterval_hyperbola_bound` to each `j ∈ range K` and sum!
  set ErrFac : ℝ := 2 * (M.divisors.card : ℝ) * (H.divisors.card : ℝ) * (1 + Real.log (M : ℝ)) *
    (d : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((3 : ℝ) / 4)
  have hsum_step :
      ∑ j ∈ range K,
        ∑ n ∈ (Ioc (a j) (b j)).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H ∧
            (((B : ZMod M) * (n : ZMod M)⁻¹ - ((⌊(C0 : ℝ) / (b j : ℝ) - (H : ℝ) / 4⌋ : ℤ) : ZMod M)).val < 2 * H)),
          w n ≤
      ((2 * H : ℕ) : ℝ) / (M : ℝ) *
        (∑ n ∈ (Ioc A_tot B_tot).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H), w n) +
      (D : ℝ) ^ 6 * ((((B_tot - A_tot : ℕ) : ℝ) / (M : ℝ)) + (K : ℝ) * (2 + Real.log (M : ℝ))) * ErrFac := by
    have hper_j : ∀ j ∈ range K,
        ∑ n ∈ (Ioc (a j) (b j)).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H ∧
            (((B : ZMod M) * (n : ZMod M)⁻¹ - ((⌊(C0 : ℝ) / (b j : ℝ) - (H : ℝ) / 4⌋ : ℤ) : ZMod M)).val < 2 * H)),
          w n ≤
        ((2 * H : ℕ) : ℝ) / (M : ℝ) *
          (∑ n ∈ (Ioc (a j) (b j)).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H), w n) +
        (D : ℝ) ^ 6 * ((((b j - a j : ℕ) : ℝ) / (M : ℝ)) + 2 + Real.log (M : ℝ)) * ErrFac := fun j _ =>
      single_subinterval_hyperbola_bound hH_pos hd_pos hD2 (hbasic j).1 h2HM hu_cop hBH _
    calc _ ≤ ∑ j ∈ range K,
            (((2 * H : ℕ) : ℝ) / (M : ℝ) *
              (∑ n ∈ (Ioc (a j) (b j)).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H), w n) +
            (D : ℝ) ^ 6 * ((((b j - a j : ℕ) : ℝ) / (M : ℝ)) + 2 + Real.log (M : ℝ)) * ErrFac) :=
          Finset.sum_le_sum hper_j
      _ = ((2 * H : ℕ) : ℝ) / (M : ℝ) *
            (∑ j ∈ range K, ∑ n ∈ (Ioc (a j) (b j)).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H), w n) +
          (D : ℝ) ^ 6 * (∑ j ∈ range K, ((((b j - a j : ℕ) : ℝ) / (M : ℝ)) + (2 + Real.log (M : ℝ)))) * ErrFac := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ((2 * H : ℕ) : ℝ) / (M : ℝ) *
            (∑ n ∈ (Ioc A_tot B_tot).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H), w n) +
          (D : ℝ) ^ 6 * ((((B_tot - A_tot : ℕ) : ℝ) / (M : ℝ)) + (K : ℝ) * (2 + Real.log (M : ℝ))) * ErrFac := by
          refine congrArg₂ (· + ·) ?_ ?_
          · refine congrArg (fun z : ℝ => ((2 * H : ℕ) : ℝ) / (M : ℝ) * z) ?_
            have hpart_flt : (Ioc A_tot B_tot).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H) =
                (range K).biUnion (fun j => (Ioc (a j) (b j)).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H)) := by
              rw [hpart, Finset.filter_biUnion]
            have hpw_flt : (range K : Set ℕ).PairwiseDisjoint
                (fun j => (Ioc (a j) (b j)).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H)) := by
              intro j₁ hj₁ j₂ hj₂ hne
              exact (hpw hj₁ hj₂ hne).mono (filter_subset _ _) (filter_subset _ _)
            rw [hpart_flt, Finset.sum_biUnion hpw_flt]
          · refine congrArg (fun z : ℝ => (D : ℝ) ^ 6 * z * ErrFac) ?_
            rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            refine congrArg (fun z : ℝ => z + (K : ℝ) * (2 + Real.log (M : ℝ))) ?_
            rw [← Nat.cast_sum, hsum_len]
  -- Step 4: Apply `double_selberg_ap_coprime_bound` to the `h = 0` sum!
  have h2Hd : ((2 * H : ℕ) : ℝ) / (M : ℝ) = 2 / (d : ℝ) := by
    dsimp only [M]; push_cast
    have hH_ne : (H : ℝ) ≠ 0 := by exact_mod_cast hH_pos.ne'
    have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    field_simp [hH_ne, hd_ne]
  have hds := double_selberg_ap_coprime_bound (A := A_tot) (B := B_tot) (H := H) (d := d) (u := u) (D := D)
    hAB hH_pos hd_pos hD2
  have hmain_bound : ((2 * H : ℕ) : ℝ) / (M : ℝ) *
      (∑ n ∈ (Ioc A_tot B_tot).filter (fun n => n ≡ u [MOD d] ∧ n.Coprime H), w n) ≤
      (2 / (d : ℝ)) * (((B_tot - A_tot : ℕ) : ℝ) / ((d.totient : ℝ) * Real.log (D : ℝ)) + (D : ℝ) ^ 12) := by
    rw [h2Hd]
    exact mul_le_mul_of_nonneg_left hds (by positivity)
  linarith [hcard_le_sum, hsum_step, hmain_bound]

end H3Main

-- H3Asymptotic: final proof of H3 from single_tuple_count_bound + PNT + divisor_card_rpow_bound

namespace H3Main

open Finset Filter Real
open scoped Classical
open H3Kloosterman H3Selberg H3Hyperbola

private lemma log_le_rpow_div {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    Real.log x ≤ x ^ p / p := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx p)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hp]
  linarith

private lemma tendsto_w_atTop :
    Tendsto (fun z : ℝ => Real.log z / (Real.log (Real.log z)) ^ 2) atTop atTop := by
  have hlog : Tendsto (fun L : ℝ => L / (Real.log L) ^ 2) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 16)))
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
    have hL0 : 0 < L := by linarith
    have hlog_pos : 0 < Real.log L := Real.log_pos hL
    have hlog_le : Real.log L ≤ 4 * L ^ ((1 : ℝ) / 4) := by
      have := log_le_rpow_div hL0 (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    have hsq : (Real.log L) ^ 2 ≤ 16 * L ^ ((1 : ℝ) / 2) := by
      have h1 : (Real.log L) ^ 2 ≤ (4 * L ^ ((1 : ℝ) / 4)) ^ 2 :=
        pow_le_pow_left₀ hlog_pos.le hlog_le 2
      have h2 : (4 * L ^ ((1 : ℝ) / 4)) ^ 2 = 16 * (L ^ ((1 : ℝ) / 4) * L ^ ((1 : ℝ) / 4)) := by ring
      rw [h2, ← Real.rpow_add hL0] at h1
      norm_num at h1; exact h1
    have hden_pos : 0 < (Real.log L) ^ 2 := sq_pos_of_pos hlog_pos
    rw [le_div_iff₀ hden_pos]
    have hL_eq : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by
      rw [← Real.rpow_add hL0]; norm_num
    calc (1 / 16 : ℝ) * L ^ ((1 : ℝ) / 2) * (Real.log L) ^ 2
        ≤ (1 / 16 : ℝ) * L ^ ((1 : ℝ) / 2) * (16 * L ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) := by ring
      _ = L := hL_eq
  exact hlog.comp tendsto_log_atTop

private lemma tendsto_Z_atTop :
    Tendsto (fun z : ℝ => Real.exp (Real.log z / Real.log (Real.log z))) atTop atTop := by
  have h1 : Tendsto (fun L : ℝ => L / Real.log L) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with L hL
    have hL0 : 0 < L := by linarith
    have hlog_pos : 0 < Real.log L := Real.log_pos hL
    have hlog_le : Real.log L ≤ 2 * L ^ ((1 : ℝ) / 2) := by
      have := log_le_rpow_div hL0 (by norm_num : (0 : ℝ) < 1 / 2)
      linarith
    rw [le_div_iff₀ hlog_pos]
    have hL_eq : L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) = L := by
      rw [← Real.rpow_add hL0]; norm_num
    calc (1 / 2 : ℝ) * L ^ ((1 : ℝ) / 2) * Real.log L
        ≤ (1 / 2 : ℝ) * L ^ ((1 : ℝ) / 2) * (2 * L ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = L ^ ((1 : ℝ) / 2) * L ^ ((1 : ℝ) / 2) := by ring
      _ = L := hL_eq
  exact Real.tendsto_exp_atTop.comp (h1.comp tendsto_log_atTop)

/-- For any `A > 0` and `β > 0`, `Z ^ A / z ^ β → 0` as `z → ∞`. -/
private lemma tendsto_Z_pow_div_rpow_zero {A β : ℝ} (hA : 0 < A) (hβ : 0 < β) :
    Tendsto (fun z : ℝ => (Real.exp (Real.log z / Real.log (Real.log z))) ^ A / z ^ β) atTop (nhds 0) := by
  have hloglog : Tendsto (fun z : ℝ => Real.log (Real.log z)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have hneg : Tendsto (fun z : ℝ => Real.exp (-(β / 2) * Real.log z)) atTop (nhds 0) := by
    have h1 : Tendsto (fun z : ℝ => -(β / 2) * Real.log z) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_log_atTop
    exact Real.tendsto_exp_atBot.comp h1
  refine squeeze_zero' ?_ ?_ hneg
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
    exact div_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _) (Real.rpow_nonneg (by linarith) _)
  · filter_upwards [eventually_gt_atTop (Real.exp 1), hloglog.eventually_gt_atTop (2 * A / β)] with z hz hll
    have hz1 : 1 < z := lt_trans (by have := Real.one_lt_exp_iff.mpr zero_lt_one; linarith) hz
    have hL_pos : 0 < Real.log z := Real.log_pos hz1
    have hll_pos : 0 < Real.log (Real.log z) := by
      have : 0 < 2 * A / β := by positivity
      linarith
    have hZpow : (Real.exp (Real.log z / Real.log (Real.log z))) ^ A =
        Real.exp (A * (Real.log z / Real.log (Real.log z))) := by
      rw [← Real.exp_mul, mul_comm]
    have hzpow : z ^ β = Real.exp (β * Real.log z) := by
      rw [Real.rpow_def_of_pos (by linarith), mul_comm]
    rw [hZpow, hzpow, ← Real.exp_sub]
    apply Real.exp_le_exp.mpr
    have h1 : A / Real.log (Real.log z) ≤ β / 2 := by
      rw [div_le_iff₀ hll_pos]
      have h2 := mul_lt_mul_of_pos_left hll (by positivity : 0 < β / 2)
      have h3 : (β / 2) * (2 * A / β) = A := by field_simp [hβ.ne']
      linarith
    have h4 : A * (Real.log z / Real.log (Real.log z)) ≤ (β / 2) * Real.log z := by
      have := mul_le_mul_of_nonneg_right h1 hL_pos.le
      linarith [show A / Real.log (Real.log z) * Real.log z = A * (Real.log z / Real.log (Real.log z)) by ring]
    linarith

private lemma error_term_bound
    {R Z C_div : ℝ} {H d D K BA : ℕ}
    (hR2 : 2 ≤ R) (hZ1 : 1 ≤ Z) (hCdiv_pos : 0 < C_div)
    (hH2 : 2 ≤ H) (hd2 : 2 ≤ d) (hd_le_Z : (d : ℝ) ≤ Z)
    (hD_le_R100 : (D : ℝ) ≤ R ^ ((1 : ℝ) / 100))
    (hK_le : (K : ℝ) ≤ 2 * Z ^ (15 : ℕ))
    (hBA_le_2R : (BA : ℝ) ≤ 2 * R)
    (hM_lo : R ^ ((4 : ℝ) / 5) ≤ ((H * d : ℕ) : ℝ))
    (hM_hi : ((H * d : ℕ) : ℝ) ≤ R * Z ^ (12 : ℕ))
    (hdiv_bd : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ ((1 : ℝ) / 100)) :
    let M := H * d
    (2 / (d : ℝ)) * (D : ℝ) ^ 12 +
      (D : ℝ) ^ 6 * (((BA : ℝ) / (M : ℝ)) + (K : ℝ) * (2 + Real.log (M : ℝ))) *
        (2 * (M.divisors.card : ℝ) * (H.divisors.card : ℝ) * (1 + Real.log (M : ℝ)) *
          (d : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((3 : ℝ) / 4)) ≤
      (1 + 42000 * C_div ^ 2) * Z ^ (27 : ℕ) * R ^ ((9 : ℝ) / 10) := by
  dsimp only
  set M := H * d
  have hR_pos : 0 < R := by linarith
  have hZ_pos : 0 < Z := by linarith
  have hd_pos : 0 < d := by omega
  have hM_pos : 0 < M := Nat.mul_pos (by omega) hd_pos
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
  have hM_posR : (0 : ℝ) < (M : ℝ) := by linarith
  have hD6 : (D : ℝ) ^ 6 ≤ R ^ ((6 : ℝ) / 100) := by
    calc (D : ℝ) ^ 6 ≤ (R ^ ((1 : ℝ) / 100)) ^ 6 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le_R100 6
      _ = R ^ ((6 : ℝ) / 100) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; norm_num
  have hD12 : (2 / (d : ℝ)) * (D : ℝ) ^ 12 ≤ R ^ ((9 : ℝ) / 10) := by
    have h2d : 2 / (d : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast hd_pos : (0 : ℝ) < (d : ℝ))]; exact_mod_cast hd2
    have h1 : (D : ℝ) ^ 12 ≤ R ^ ((12 : ℝ) / 100) := by
      calc (D : ℝ) ^ 12 ≤ (R ^ ((1 : ℝ) / 100)) ^ 12 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le_R100 12
        _ = R ^ ((12 : ℝ) / 100) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hR_pos.le]; norm_num
    have h2 : R ^ ((12 : ℝ) / 100) ≤ R ^ ((9 : ℝ) / 10) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    nlinarith only [h2d, h1.trans h2, show (0 : ℝ) ≤ (D : ℝ) ^ 12 by positivity]
  have hlogM_le : Real.log (M : ℝ) ≤ 100 * (M : ℝ) ^ ((1 : ℝ) / 100) := by
    have := log_le_rpow_div hM_posR (by norm_num : (0 : ℝ) < 1 / 100); linarith
  have h1_le_M100 : (1 : ℝ) ≤ (M : ℝ) ^ ((1 : ℝ) / 100) := Real.one_le_rpow hM_ge1 (by norm_num)
  have h1logM : 1 + Real.log (M : ℝ) ≤ 101 * (M : ℝ) ^ ((1 : ℝ) / 100) := by linarith
  have h2logM : 2 + Real.log (M : ℝ) ≤ 102 * (M : ℝ) ^ ((1 : ℝ) / 100) := by linarith
  have htauM : (M.divisors.card : ℝ) ≤ C_div * (M : ℝ) ^ ((1 : ℝ) / 100) := hdiv_bd M hM_pos
  have htauH : (H.divisors.card : ℝ) ≤ C_div * (M : ℝ) ^ ((1 : ℝ) / 100) := by
    have h1 := hdiv_bd H (by omega)
    have hHM : (H : ℝ) ≤ (M : ℝ) := by
      dsimp only [M]; push_cast
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      nlinarith only [this, Nat.cast_nonneg (α := ℝ) H]
    exact h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hHM (by norm_num)) hCdiv_pos.le)
  have hd14 : (d : ℝ) ^ ((1 : ℝ) / 4) ≤ Z := by
    calc (d : ℝ) ^ ((1 : ℝ) / 4) ≤ Z ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (Nat.cast_nonneg _) hd_le_Z (by norm_num)
      _ ≤ Z ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
      _ = Z := Real.rpow_one Z
  have hpart_A : ((BA : ℝ) / (M : ℝ)) * (M : ℝ) ^ ((3 : ℝ) / 4) ≤ 2 * R ^ ((80 : ℝ) / 100) := by
    have hM_inv : (M : ℝ) ^ (-(1 : ℝ) / 4) ≤ R ^ (-(1 : ℝ) / 5) := by
      have h1 : (M : ℝ) ^ (-(1 : ℝ) / 4) ≤ (R ^ ((4 : ℝ) / 5)) ^ (-(1 : ℝ) / 4) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hR_pos _) hM_lo (by norm_num)
      rw [← Real.rpow_mul hR_pos.le] at h1
      have heq : (4 : ℝ) / 5 * (-(1 : ℝ) / 4) = -(1 : ℝ) / 5 := by norm_num
      rwa [heq] at h1
    have hpow_eq : (BA : ℝ) / (M : ℝ) * (M : ℝ) ^ ((3 : ℝ) / 4) =
        (BA : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 4) := by
      rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hM_posR]; norm_num
    rw [hpow_eq]
    calc (BA : ℝ) * (M : ℝ) ^ (-(1 : ℝ) / 4)
        ≤ (2 * R) * R ^ (-(1 : ℝ) / 5) :=
          mul_le_mul hBA_le_2R hM_inv (Real.rpow_nonneg hM_posR.le _) (by positivity)
      _ = 2 * (R ^ (1 : ℝ) * R ^ (-(1 : ℝ) / 5)) := by rw [Real.rpow_one]; ring
      _ = 2 * R ^ ((80 : ℝ) / 100) := by rw [← Real.rpow_add hR_pos]; norm_num
  have hpart_B : (K : ℝ) * (2 + Real.log (M : ℝ)) * (M : ℝ) ^ ((3 : ℝ) / 4) ≤
      204 * Z ^ (25 : ℕ) * R ^ ((80 : ℝ) / 100) := by
    have hM76 : (M : ℝ) ^ ((76 : ℝ) / 100) ≤ Z ^ (10 : ℕ) * R ^ ((80 : ℝ) / 100) := by
      have h1 := Real.rpow_le_rpow hM_posR.le hM_hi (by norm_num : (0 : ℝ) ≤ 76 / 100)
      rw [Real.mul_rpow hR_pos.le (by positivity), ← Real.rpow_natCast Z 12,
        ← Real.rpow_mul hZ_pos.le] at h1
      have hZ10 : Z ^ (((12 : ℕ) : ℝ) * ((76 : ℝ) / 100)) ≤ Z ^ ((10 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
      rw [Real.rpow_natCast] at hZ10
      have hR80 : R ^ ((76 : ℝ) / 100) ≤ R ^ ((80 : ℝ) / 100) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hR2]) (by norm_num)
      have h2 := mul_le_mul hR80 hZ10 (Real.rpow_nonneg hZ_pos.le _) (Real.rpow_nonneg hR_pos.le _)
      linarith only [h1.trans h2]
    calc (K : ℝ) * (2 + Real.log (M : ℝ)) * (M : ℝ) ^ ((3 : ℝ) / 4)
        ≤ (2 * Z ^ (15 : ℕ)) * (102 * (M : ℝ) ^ ((1 : ℝ) / 100)) * (M : ℝ) ^ ((3 : ℝ) / 4) := by
          have h1 := mul_le_mul hK_le h2logM (by linarith [Real.log_nonneg hM_ge1]) (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 204 * Z ^ (15 : ℕ) * ((M : ℝ) ^ ((1 : ℝ) / 100) * (M : ℝ) ^ ((3 : ℝ) / 4)) := by ring
      _ = 204 * Z ^ (15 : ℕ) * (M : ℝ) ^ ((76 : ℝ) / 100) := by rw [← Real.rpow_add hM_posR]; norm_num
      _ ≤ 204 * Z ^ (15 : ℕ) * (Z ^ (10 : ℕ) * R ^ ((80 : ℝ) / 100)) :=
          mul_le_mul_of_nonneg_left hM76 (by positivity)
      _ = 204 * Z ^ (25 : ℕ) * R ^ ((80 : ℝ) / 100) := by ring
  have hAB_sum : (((BA : ℝ) / (M : ℝ)) + (K : ℝ) * (2 + Real.log (M : ℝ))) * (M : ℝ) ^ ((3 : ℝ) / 4) ≤
      206 * Z ^ (25 : ℕ) * R ^ ((80 : ℝ) / 100) := by
    rw [add_mul]
    have hZ25 : (1 : ℝ) ≤ Z ^ (25 : ℕ) := one_le_pow₀ hZ1
    have hR80_nn : (0 : ℝ) ≤ R ^ ((80 : ℝ) / 100) := Real.rpow_nonneg hR_pos.le _
    nlinarith only [hpart_A, hpart_B, hZ25, hR80_nn]
  have hM3_100 : (M : ℝ) ^ ((3 : ℝ) / 100) ≤ Z * R ^ ((3 : ℝ) / 100) := by
    have h1 := Real.rpow_le_rpow hM_posR.le hM_hi (by norm_num : (0 : ℝ) ≤ 3 / 100)
    rw [Real.mul_rpow hR_pos.le (by positivity), ← Real.rpow_natCast Z 12,
      ← Real.rpow_mul hZ_pos.le] at h1
    have hZ1' : Z ^ (((12 : ℕ) : ℝ) * ((3 : ℝ) / 100)) ≤ Z ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
    rw [Real.rpow_one] at hZ1'
    have h2 := mul_le_mul_of_nonneg_left hZ1' (Real.rpow_nonneg hR_pos.le ((3 : ℝ) / 100))
    linarith only [h1.trans h2]
  have hfac_other : (D : ℝ) ^ 6 * (2 * (M.divisors.card : ℝ) * (H.divisors.card : ℝ) *
      (1 + Real.log (M : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / 4)) ≤
      202 * C_div ^ 2 * Z ^ (2 : ℕ) * R ^ ((9 : ℝ) / 100) := by
    have hprod1 : (M.divisors.card : ℝ) * (H.divisors.card : ℝ) * (1 + Real.log (M : ℝ)) ≤
        101 * C_div ^ 2 * (M : ℝ) ^ ((3 : ℝ) / 100) := by
      have h1 := mul_le_mul htauM htauH (Nat.cast_nonneg _) (by positivity)
      have h2 := mul_le_mul h1 h1logM (by linarith [Real.log_nonneg hM_ge1]) (by positivity)
      have h3 : C_div * (M : ℝ) ^ ((1 : ℝ) / 100) * (C_div * (M : ℝ) ^ ((1 : ℝ) / 100)) *
          (101 * (M : ℝ) ^ ((1 : ℝ) / 100)) =
          101 * C_div ^ 2 * ((M : ℝ) ^ ((1 : ℝ) / 100) * (M : ℝ) ^ ((1 : ℝ) / 100) * (M : ℝ) ^ ((1 : ℝ) / 100)) := by ring
      rw [h3, ← Real.rpow_add hM_posR, ← Real.rpow_add hM_posR] at h2
      norm_num at h2; exact h2
    have hprod2 : 2 * (M.divisors.card : ℝ) * (H.divisors.card : ℝ) * (1 + Real.log (M : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / 4) ≤
        202 * C_div ^ 2 * Z ^ (2 : ℕ) * R ^ ((3 : ℝ) / 100) := by
      calc _ = 2 * ((M.divisors.card : ℝ) * (H.divisors.card : ℝ) * (1 + Real.log (M : ℝ))) * (d : ℝ) ^ ((1 : ℝ) / 4) := by ring
        _ ≤ 2 * (101 * C_div ^ 2 * (M : ℝ) ^ ((3 : ℝ) / 100)) * Z := by
            have h1 := mul_le_mul_of_nonneg_left hprod1 (by norm_num : (0 : ℝ) ≤ 2)
            exact mul_le_mul h1 hd14 (by positivity) (by positivity)
        _ ≤ 2 * (101 * C_div ^ 2 * (Z * R ^ ((3 : ℝ) / 100))) * Z := by
            have h1 := mul_le_mul_of_nonneg_left hM3_100 (by positivity : (0 : ℝ) ≤ 101 * C_div ^ 2)
            have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
            exact mul_le_mul_of_nonneg_right h2 hZ_pos.le
        _ = 202 * C_div ^ 2 * Z ^ (2 : ℕ) * R ^ ((3 : ℝ) / 100) := by ring
    calc (D : ℝ) ^ 6 * (2 * (M.divisors.card : ℝ) * (H.divisors.card : ℝ) * (1 + Real.log (M : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / 4))
        ≤ R ^ ((6 : ℝ) / 100) * (202 * C_div ^ 2 * Z ^ (2 : ℕ) * R ^ ((3 : ℝ) / 100)) :=
          mul_le_mul hD6 hprod2 (by positivity) (by positivity)
      _ = 202 * C_div ^ 2 * Z ^ (2 : ℕ) * (R ^ ((6 : ℝ) / 100) * R ^ ((3 : ℝ) / 100)) := by ring
      _ = 202 * C_div ^ 2 * Z ^ (2 : ℕ) * R ^ ((9 : ℝ) / 100) := by rw [← Real.rpow_add hR_pos]; norm_num
  have hKloost_part :
      (D : ℝ) ^ 6 * (((BA : ℝ) / (M : ℝ)) + (K : ℝ) * (2 + Real.log (M : ℝ))) *
        (2 * (M.divisors.card : ℝ) * (H.divisors.card : ℝ) * (1 + Real.log (M : ℝ)) *
          (d : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((3 : ℝ) / 4)) ≤
      42000 * C_div ^ 2 * Z ^ (27 : ℕ) * R ^ ((9 : ℝ) / 10) := by
    have hrearr : (D : ℝ) ^ 6 * (((BA : ℝ) / (M : ℝ)) + (K : ℝ) * (2 + Real.log (M : ℝ))) *
        (2 * (M.divisors.card : ℝ) * (H.divisors.card : ℝ) * (1 + Real.log (M : ℝ)) *
          (d : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((3 : ℝ) / 4)) =
        ((D : ℝ) ^ 6 * (2 * (M.divisors.card : ℝ) * (H.divisors.card : ℝ) * (1 + Real.log (M : ℝ)) * (d : ℝ) ^ ((1 : ℝ) / 4))) *
        ((((BA : ℝ) / (M : ℝ)) + (K : ℝ) * (2 + Real.log (M : ℝ))) * (M : ℝ) ^ ((3 : ℝ) / 4)) := by ring
    rw [hrearr]
    have hmul := mul_le_mul hfac_other hAB_sum (by positivity) (by positivity)
    have h89_le_90 : R ^ ((89 : ℝ) / 100) ≤ R ^ ((9 : ℝ) / 10) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hrhs : (202 * C_div ^ 2 * Z ^ (2 : ℕ) * R ^ ((9 : ℝ) / 100)) *
        (206 * Z ^ (25 : ℕ) * R ^ ((80 : ℝ) / 100)) =
        41612 * C_div ^ 2 * Z ^ (27 : ℕ) * (R ^ ((9 : ℝ) / 100) * R ^ ((80 : ℝ) / 100)) := by ring
    rw [hrhs, ← Real.rpow_add hR_pos] at hmul
    norm_num at hmul
    have h1 : 41612 * C_div ^ 2 * Z ^ (27 : ℕ) * R ^ ((89 : ℝ) / 100) ≤
        42000 * C_div ^ 2 * Z ^ (27 : ℕ) * R ^ ((9 : ℝ) / 10) := by
      have hstep1 := mul_le_mul_of_nonneg_left h89_le_90 (by positivity : (0 : ℝ) ≤ 41612 * C_div ^ 2 * Z ^ (27 : ℕ))
      have hstep2 : 41612 * C_div ^ 2 * Z ^ (27 : ℕ) * R ^ ((9 : ℝ) / 10) ≤
          42000 * C_div ^ 2 * Z ^ (27 : ℕ) * R ^ ((9 : ℝ) / 10) := by
        nlinarith only [show (0 : ℝ) ≤ C_div ^ 2 * Z ^ (27 : ℕ) * R ^ ((9 : ℝ) / 10) by positivity]
      exact hstep1.trans hstep2
    exact hmul.trans h1
  have hZ27_ge1 : (1 : ℝ) ≤ Z ^ (27 : ℕ) := one_le_pow₀ hZ1
  have hR90_nn : (0 : ℝ) ≤ R ^ ((9 : ℝ) / 10) := Real.rpow_nonneg hR_pos.le _
  nlinarith only [hD12, hKloost_part, hZ27_ge1, hR90_nn]

/-- Proof of `H3` (large-H prime-to-full-pattern domination via Kloosterman/hyperbola dispersion + PNT). -/
theorem h3_large_H_domination :
    ∀ α : ℝ, 0 < α → ∃ C : ℝ, 0 < C ∧
     ∀ ξ : ℝ, 0 < ξ → ξ ≤ 1 → ∀ ε : ℝ, 0 < ε → ∀ᶠ z : ℝ in atTop,
      1 < z ∧
      let L := Real.log z; let w := L / (Real.log L) ^ 2; let Z := Real.exp (L / Real.log L)
      ∀ (R θ : ℝ), z ^ α ≤ R → ξ / 4 ≤ θ → θ ≤ ξ →
       ∀ (H : ℕ) (C0 : ℤ), 2 ≤ H → Int.gcd C0 (H : ℤ) = 1 →
        R ^ ((4 : ℝ) / 5) ≤ (H : ℝ) → (H : ℝ) ≤ R * Z ^ 11 →
        max (H : ℝ) (|(C0 : ℝ)| / R) / (H : ℝ) ≤ Z ^ 12 →
        let P := (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊)
        let d0 := ∏ t ∈ (Nat.primesLE ⌊w⌋₊).filter (· ∣ H), t
        let d1 := ∏ t ∈ (Nat.primesLE ⌊w⌋₊).filter (fun t => ¬t ∣ H), t
        let Fset := ((range d0).filter (fun u => u.Coprime d0)) ×ˢ range d0 ×ˢ
          ((range d1).filter (fun u => u.Coprime d1)) ×ˢ range d1
        0 ≤ w ∧ (∀ p ∈ P, p.Prime ∧ w < (p : ℝ)) ∧
        ∀ E : ℕ × ℕ × ℕ × ℕ → Prop,
         ((P.filter fun p => H.Coprime p ∧
           let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
           E (p % d0, k % d0, p % d1, (((C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ)) % (d1 : ℤ)).toNat)).card : ℝ) / (P.card : ℝ) ≤
         C * ((Fset.filter E).card : ℝ) / ((d0.totient : ℝ) * (d0 : ℝ) * (d1.totient : ℝ) * (d1 : ℝ)) + ε := by
  intro α hα
  refine ⟨3200, by norm_num, ?_⟩
  intro ξ hξ0 hξ1 ε hε
  obtain ⟨C_div, hCdiv_pos, hdiv_bd⟩ := divisor_card_rpow_bound (ε := (1 : ℝ) / 100) (by norm_num)
  obtain ⟨R_pnt, hR_pnt⟩ := eventually_atTop.mp (Erdos687PrimeBin.uniform_prime_bin_count (eta := ξ / 4) (by positivity))
  set C_err : ℝ := 1 + 42000 * C_div ^ 2
  have hCerr_pos : 0 < C_err := by positivity
  set R_min : ℝ := max (max R_pnt (16 / ξ)) ((2 : ℝ) ^ (200 : ℕ))
  have hloglog : Tendsto (fun z : ℝ => Real.log (Real.log z)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have hza : Tendsto (fun z : ℝ => z ^ α) atTop atTop := tendsto_rpow_atTop hα
  have hw_div_za : Tendsto (fun z : ℝ => (Real.log z / (Real.log (Real.log z)) ^ 2) / z ^ α) atTop (nhds 0) := by
    have hlog_div : Tendsto (fun z : ℝ => Real.log z / z ^ α) atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero
    refine squeeze_zero' ?_ ?_ hlog_div
    · filter_upwards [eventually_gt_atTop (Real.exp 1)] with z hz
      have hz1 : 1 < z := lt_trans (by have := Real.one_lt_exp_iff.mpr zero_lt_one; linarith) hz
      exact div_nonneg (div_nonneg (Real.log_pos hz1).le (sq_nonneg _)) (Real.rpow_nonneg (by linarith) _)
    · filter_upwards [eventually_gt_atTop (Real.exp 1), hloglog.eventually_ge_atTop 1] with z hz hll
      have hz1 : 1 < z := lt_trans (by have := Real.one_lt_exp_iff.mpr zero_lt_one; linarith) hz
      have hL_nn : 0 ≤ Real.log z := (Real.log_pos hz1).le
      have hsq_ge : 1 ≤ (Real.log (Real.log z)) ^ 2 := by nlinarith
      have h1 : Real.log z / (Real.log (Real.log z)) ^ 2 ≤ Real.log z := div_le_self hL_nn hsq_ge
      exact div_le_div_of_nonneg_right h1 (Real.rpow_nonneg (by linarith) _)
  have hZ15_div : Tendsto (fun z : ℝ => (Real.exp (Real.log z / Real.log (Real.log z))) ^ (15 : ℝ) / z ^ α) atTop (nhds 0) :=
    tendsto_Z_pow_div_rpow_zero (by norm_num) hα
  have hZ29_div : Tendsto (fun z : ℝ => (Real.exp (Real.log z / Real.log (Real.log z))) ^ (29 : ℝ) / z ^ ((9 : ℝ) / 100 * α)) atTop (nhds 0) :=
    tendsto_Z_pow_div_rpow_zero (by norm_num) (by positivity)
  have hthresh : 0 < ε * ξ / (1600 * C_err) := by positivity
  filter_upwards
    [eventually_gt_atTop (Real.exp (Real.exp 2)),
     tendsto_w_atTop.eventually_ge_atTop 2,
     tendsto_Z_atTop.eventually_ge_atTop 3,
     hloglog.eventually_ge_atTop 2,
     hza.eventually_ge_atTop R_min,
     hw_div_za.eventually (gt_mem_nhds zero_lt_one),
     hZ15_div.eventually (gt_mem_nhds zero_lt_one),
     hZ29_div.eventually (gt_mem_nhds hthresh)] with z hz_big hw2 hZ3 hll2 hza_big hw_lt hZ15_lt hZ29_lt
  have hz1 : 1 < z := by
    have h1 : (1 : ℝ) < Real.exp 2 := by
      have := Real.one_lt_exp_iff.mpr (by norm_num : (0 : ℝ) < 2); exact this
    have h2 : (1 : ℝ) < Real.exp (Real.exp 2) := Real.one_lt_exp_iff.mpr (by linarith)
    linarith
  refine ⟨hz1, ?_⟩
  dsimp only
  set L := Real.log z
  set w := L / (Real.log L) ^ 2
  set Z := Real.exp (L / Real.log L)
  have hZ_pos : 0 < Z := Real.exp_pos _
  have hZ1 : 1 ≤ Z := by linarith
  have hza_pos : 0 < z ^ α := Real.rpow_pos_of_pos (by linarith) α
  have hw_lt_za : w < z ^ α := by
    have h1 : w / z ^ α < 1 := hw_lt
    rwa [div_lt_one hza_pos] at h1
  have hZ15_le_za : Z ^ (15 : ℕ) ≤ z ^ α := by
    have h1 : Z ^ (15 : ℝ) / z ^ α < 1 := hZ15_lt
    rw [div_lt_one hza_pos] at h1
    simpa [Real.rpow_natCast] using h1.le
  intro R θ hR_za hθ_lo hθ_hi H C0 hH2 hC0H hH_lo hH_hi hC0_bd
  set P := (Nat.primesLE ⌊(1 + θ) * R⌋₊) \ (Nat.primesLE ⌊R⌋₊)
  set d0 := ∏ t ∈ (Nat.primesLE ⌊w⌋₊).filter (· ∣ H), t
  set d1 := ∏ t ∈ (Nat.primesLE ⌊w⌋₊).filter (fun t => ¬t ∣ H), t
  set Fset := ((range d0).filter (fun u => u.Coprime d0)) ×ˢ range d0 ×ˢ
    ((range d1).filter (fun u => u.Coprime d1)) ×ˢ range d1
  have hR_min : R_min ≤ R := hza_big.trans hR_za
  have hR_pnt' : R_pnt ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR_min
  have hR_xi : 16 / ξ ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR_min
  have hR_200 : (2 : ℝ) ^ (200 : ℕ) ≤ R := (le_max_right _ _).trans hR_min
  have hR2 : 2 ≤ R := (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ (200 : ℕ)).trans hR_200
  have hR_pos : 0 < R := by linarith
  have hθ_pos : 0 < θ := by linarith
  have hθ1 : θ ≤ 1 := hθ_hi.trans hξ1
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
  have hw_nn : 0 ≤ w := by linarith
  have hP_props : ∀ p ∈ P, p.Prime ∧ w < (p : ℝ) := by
    intro p hp
    obtain ⟨hpr, hgt, _⟩ := (mem_primeBin_iff hR_pos.le hθ_pos.le p).mp hp
    exact ⟨hpr, lt_trans (lt_of_lt_of_le hw_lt_za hR_za) hgt⟩
  refine ⟨hw_nn, hP_props, ?_⟩
  intro E
  -- Basic properties of `d0`, `d1`, `d = d0 * d1`, `M = H * d`
  set d := d0 * d1
  set M := H * d
  have hd_prod : d = ∏ t ∈ Nat.primesLE ⌊w⌋₊, t := by
    dsimp only [d, d0, d1]
    exact Finset.prod_filter_mul_prod_filter_not (Nat.primesLE ⌊w⌋₊) (· ∣ H) id
  have hd0_pos : 0 < d0 := Finset.prod_pos fun t ht => (Nat.mem_primesLE.mp (mem_filter.mp ht).1).2.pos
  have hd1_pos : 0 < d1 := Finset.prod_pos fun t ht => (Nat.mem_primesLE.mp (mem_filter.mp ht).1).2.pos
  have hd_pos : 0 < d := Nat.mul_pos hd0_pos hd1_pos
  have hd2 : 2 ≤ d := by
    have h2mem : 2 ∈ Nat.primesLE ⌊w⌋₊ :=
      Nat.mem_primesLE.mpr ⟨Nat.le_floor hw2, Nat.prime_two⟩
    have h2dvd : 2 ∣ d := hd_prod ▸ Finset.dvd_prod_of_mem _ h2mem
    exact Nat.le_of_dvd hd_pos h2dvd
  have hcop01 : d0.Coprime d1 := by
    dsimp only [d0, d1]
    apply Nat.Coprime.prod_left; intro p hp
    apply Nat.Coprime.prod_right; intro q hq
    have hp_pr := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    have hq_pr := (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2
    refine (Nat.coprime_primes hp_pr hq_pr).mpr ?_
    intro heq; subst heq
    exact (mem_filter.mp hq).2 (mem_filter.mp hp).2
  have hd0H : d0 ∣ H := by
    dsimp only [d0]
    have h1 : ∀ S : Finset ℕ, (∀ t ∈ S, t.Prime ∧ t ∣ H) → (∏ t ∈ S, t) ∣ H := by
      intro S hS
      induction S using Finset.cons_induction with
      | empty => simp
      | cons q T hqT ih =>
        rw [Finset.prod_cons]
        have hq := hS q (mem_cons_self q T)
        have hT : ∀ t ∈ T, t.Prime ∧ t ∣ H := fun t ht => hS t (mem_cons_of_mem ht)
        have hcop : q.Coprime (∏ t ∈ T, t) :=
          Nat.Coprime.prod_right fun t ht =>
            (Nat.coprime_primes hq.1 (hT t ht).1).mpr (fun heq => hqT (heq ▸ ht))
        exact hcop.mul_dvd_of_dvd_of_dvd hq.2 (ih hT)
    exact h1 _ fun t ht => ⟨(Nat.mem_primesLE.mp (mem_filter.mp ht).1).2, (mem_filter.mp ht).2⟩
  have hd1H : d1.Coprime H := by
    dsimp only [d1]
    apply Nat.Coprime.prod_left; intro t ht
    exact ((Nat.mem_primesLE.mp (mem_filter.mp ht).1).2.coprime_iff_not_dvd).mpr (mem_filter.mp ht).2
  have hd_le_Z : (d : ℝ) ≤ Z := by
    rw [hd_prod]
    have h1 := prod_primesLE_le_exp ⌊w⌋₊
    have hfl : (⌊w⌋₊ : ℝ) ≤ w := Nat.floor_le hw_nn
    have hlog4 : Real.log 4 ≤ 2 := by
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [h4, Real.log_pow]
      push_cast
      have := Real.log_two_lt_d9
      linarith
    have hL_pos : 0 < L := by
      have : (2 : ℝ) ≤ Real.log L := hll2
      have h1 : (1 : ℝ) < L := by
        by_contra hle; push Not at hle
        have : Real.log L ≤ 0 := Real.log_nonpos (by linarith [Real.log_pos hz1]) hle
        linarith
      linarith
    have hll_pos : 0 < Real.log L := by linarith
    have hexp_le : Real.log 4 * (⌊w⌋₊ : ℝ) ≤ L / Real.log L := by
      calc Real.log 4 * (⌊w⌋₊ : ℝ) ≤ 2 * w :=
            mul_le_mul hlog4 hfl (Nat.cast_nonneg _) (by norm_num)
        _ = (2 / Real.log L) * (L / Real.log L) := by dsimp only [w]; field_simp [hll_pos.ne']
        _ ≤ 1 * (L / Real.log L) := mul_le_mul_of_nonneg_right ((div_le_one hll_pos).mpr hll2) (by positivity)
        _ = L / Real.log L := one_mul _
    exact h1.trans (Real.exp_le_exp.mpr hexp_le)
  have hP_cop : ∀ p ∈ P, p.Coprime d := by
    intro p hp
    obtain ⟨hpr, hwp⟩ := hP_props p hp
    rw [hd_prod]
    apply Nat.Coprime.prod_right; intro t ht
    obtain ⟨ht_le, ht_pr⟩ := Nat.mem_primesLE.mp ht
    have htw : (t : ℝ) ≤ w := (by exact_mod_cast ht_le : (t : ℝ) ≤ (⌊w⌋₊ : ℝ)).trans (Nat.floor_le hw_nn)
    exact (Nat.coprime_primes hpr ht_pr).mpr (fun heq => by rw [heq] at hwp; linarith)
  -- Choose `D := ⌊R ^ (1/100)⌋₊` and `K := ⌈Z ^ 15⌉₊`.
  set D : ℕ := ⌊R ^ ((1 : ℝ) / 100)⌋₊
  set K : ℕ := ⌈Z ^ (15 : ℕ)⌉₊
  have hR200_ge2 : (2 : ℝ) ≤ R ^ ((1 : ℝ) / 200) := by
    have h1 := Real.rpow_le_rpow (by positivity) hR_200 (by norm_num : (0 : ℝ) ≤ 1 / 200)
    rw [← Real.rpow_natCast (2 : ℝ) 200, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
    norm_num at h1; exact h1
  have hR200_le_D : R ^ ((1 : ℝ) / 200) ≤ (D : ℝ) := by
    have hsq : R ^ ((1 : ℝ) / 200) * R ^ ((1 : ℝ) / 200) = R ^ ((1 : ℝ) / 100) := by
      rw [← Real.rpow_add hR_pos]; norm_num
    have h1 : R ^ ((1 : ℝ) / 200) + 1 ≤ R ^ ((1 : ℝ) / 100) := by nlinarith only [hR200_ge2, hsq]
    have h2 : R ^ ((1 : ℝ) / 100) < (D : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hD2 : 2 ≤ D := by
    have : (2 : ℝ) ≤ (D : ℝ) := hR200_ge2.trans hR200_le_D
    exact_mod_cast this
  have hD_le_R100 : (D : ℝ) ≤ R ^ ((1 : ℝ) / 100) := Nat.floor_le (Real.rpow_nonneg hR_pos.le _)
  have hDR : (D : ℝ) ≤ R := by
    have h1 : R ^ ((1 : ℝ) / 100) ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    simpa using hD_le_R100.trans h1
  have hlogD_lb : (1 / 200 : ℝ) * Real.log R ≤ Real.log (D : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hR_pos _) hR200_le_D
    rw [Real.log_rpow hR_pos] at h1
    linarith
  have hK1 : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ Z ^ (15 : ℕ) := one_le_pow₀ hZ1
    have h2 : (1 : ℝ) ≤ (K : ℝ) := h1.trans (Nat.le_ceil _)
    exact_mod_cast h2
  have hK_le : (K : ℝ) ≤ 2 * Z ^ (15 : ℕ) := by
    have h1 : (K : ℝ) < Z ^ (15 : ℕ) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ Z ^ (15 : ℕ) := one_le_pow₀ hZ1
    linarith
  -- Verify `B_tot - A_tot` bounds and `hstep_close`.
  set A_tot := ⌊R⌋₊
  set B_tot := ⌊(1 + θ) * R⌋₊
  have hθR_ge4 : 4 ≤ θ * R := by
    have h1 : 16 ≤ ξ * R := (div_le_iff₀ hξ0).mp hR_xi |>.trans_eq (mul_comm R ξ)
    nlinarith only [h1, hθ_lo, hR_pos]
  have hBA_le_2θR : ((B_tot - A_tot : ℕ) : ℝ) ≤ 2 * θ * R := by
    have hAB : A_tot ≤ B_tot := Nat.floor_mono (by nlinarith only [hθ_pos, hR_pos])
    rw [Nat.cast_sub hAB]
    have hB : (B_tot : ℝ) ≤ (1 + θ) * R := Nat.floor_le (by positivity)
    have hA : R - 1 < (A_tot : ℝ) := by have := Nat.lt_floor_add_one R; linarith
    linarith
  have hBA_le_2R : ((B_tot - A_tot : ℕ) : ℝ) ≤ 2 * R := by nlinarith only [hBA_le_2θR, hθ1, hR_pos]
  have hstep_close : |(C0 : ℝ)| * ((((B_tot - A_tot) / K + 1 : ℕ) : ℝ)) / (R ^ 2) ≤ (H : ℝ) / 4 := by
    have hH_posR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
    have hC0_le : |(C0 : ℝ)| / R ≤ (H : ℝ) * Z ^ (12 : ℕ) := by
      have h1 : max (H : ℝ) (|(C0 : ℝ)| / R) ≤ (H : ℝ) * Z ^ (12 : ℕ) := by
        have := (div_le_iff₀ hH_posR).mp hC0_bd; linarith
      exact (le_max_right _ _).trans h1
    have hK_ge : Z ^ (15 : ℕ) ≤ (K : ℝ) := Nat.le_ceil _
    have hstep_le : (((B_tot - A_tot) / K + 1 : ℕ) : ℝ) ≤ 3 * R / Z ^ (15 : ℕ) := by
      push_cast
      have hdiv_le : (((B_tot - A_tot) / K : ℕ) : ℝ) ≤ ((B_tot - A_tot : ℕ) : ℝ) / (K : ℝ) := by
        rw [le_div_iff₀ (by exact_mod_cast (show 0 < K by omega) : (0 : ℝ) < (K : ℝ))]
        exact_mod_cast Nat.div_mul_le_self (B_tot - A_tot) K
      have hdiv2 : ((B_tot - A_tot : ℕ) : ℝ) / (K : ℝ) ≤ (2 * R) / Z ^ (15 : ℕ) := by
        calc ((B_tot - A_tot : ℕ) : ℝ) / (K : ℝ)
            ≤ (2 * R) / (K : ℝ) := div_le_div_of_nonneg_right hBA_le_2R (by positivity)
          _ ≤ (2 * R) / Z ^ (15 : ℕ) := div_le_div_of_nonneg_left (by positivity) (by positivity) hK_ge
      have h1_le : (1 : ℝ) ≤ R / Z ^ (15 : ℕ) := by
        rw [one_le_div (by positivity)]; exact hZ15_le_za.trans hR_za
      linarith [show (2 * R) / Z ^ (15 : ℕ) + R / Z ^ (15 : ℕ) = 3 * R / Z ^ (15 : ℕ) by ring]
    have h3Z : 3 / Z ^ (3 : ℕ) ≤ (1 / 4 : ℝ) := by
      have hZ3_ge : (27 : ℝ) ≤ Z ^ (3 : ℕ) := by
        calc (27 : ℝ) = 3 ^ (3 : ℕ) := by norm_num
          _ ≤ Z ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hZ3 3
      rw [div_le_iff₀ (by positivity)]; linarith
    calc |(C0 : ℝ)| * ((((B_tot - A_tot) / K + 1 : ℕ) : ℝ)) / (R ^ 2)
        = (|(C0 : ℝ)| / R) * (((((B_tot - A_tot) / K + 1 : ℕ) : ℝ)) / R) := by field_simp [hR_pos.ne']
      _ ≤ ((H : ℝ) * Z ^ (12 : ℕ)) * ((3 * R / Z ^ (15 : ℕ)) / R) := by
          apply mul_le_mul hC0_le (div_le_div_of_nonneg_right hstep_le hR_pos.le) (by positivity) (by positivity)
      _ = (H : ℝ) * (3 / Z ^ (3 : ℕ)) := by field_simp [hR_pos.ne', hZ_pos.ne']
      _ ≤ (H : ℝ) * (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h3Z hH_posR.le
      _ = (H : ℝ) / 4 := by ring
  -- Partition `P.filter (fun p => H.Coprime p ∧ E (tuple p))` by `v ∈ Fset.filter E`.
  let tup : ℕ → ℕ × ℕ × ℕ × ℕ := fun p =>
    let k := ((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat
    (p % d0, k % d0, p % d1, (((C0 + (H : ℤ) * (k : ℤ)) / (p : ℤ)) % (d1 : ℤ)).toNat)
  have htup_mem : ∀ p ∈ P, H.Coprime p → tup p ∈ Fset := by
    intro p hp _
    have hpd : p.Coprime d := hP_cop p hp
    have hpd0 : p.Coprime d0 := hpd.coprime_dvd_right (dvd_mul_right d0 d1)
    have hpd1 : p.Coprime d1 := hpd.coprime_dvd_right (dvd_mul_left d1 d0)
    have hpmod0_cop : (p % d0).Coprime d0 := by
      have : p % d0 ≡ p [MOD d0] := Nat.mod_modEq p d0
      exact coprime_of_modEq this hpd0
    have hpmod1_cop : (p % d1).Coprime d1 := by
      have : p % d1 ≡ p [MOD d1] := Nat.mod_modEq p d1
      exact coprime_of_modEq this hpd1
    have hd1Z : (0 : ℤ) < (d1 : ℤ) := by exact_mod_cast hd1_pos
    have hm_lt : (((C0 + (H : ℤ) * (((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat : ℤ)) / (p : ℤ)) % (d1 : ℤ)).toNat < d1 := by
      have h1 := Int.emod_lt_of_pos ((C0 + (H : ℤ) * (((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat : ℤ)) / (p : ℤ)) hd1Z
      have h0 := Int.emod_nonneg ((C0 + (H : ℤ) * (((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat : ℤ)) / (p : ℤ)) hd1Z.ne'
      have h2 : (((((C0 + (H : ℤ) * (((-C0 * Nat.gcdA H p) % (p : ℤ)).toNat : ℤ)) / (p : ℤ)) % (d1 : ℤ)).toNat : ℤ)) < (d1 : ℤ) := by
        rwa [Int.toNat_of_nonneg h0]
      exact_mod_cast h2
    dsimp only [Fset, tup]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd0_pos), hpmod0_cop⟩,
      mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd0_pos),
        mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd1_pos), hpmod1_cop⟩,
          mem_range.mpr hm_lt⟩⟩⟩
  have hpart_E : P.filter (fun p => H.Coprime p ∧ E (tup p)) =
      (Fset.filter E).biUnion (fun v => P.filter (fun p => H.Coprime p ∧ tup p = v)) := by
    ext p; simp only [mem_filter, mem_biUnion]
    constructor
    · rintro ⟨hpP, hHp, hE⟩
      exact ⟨tup p, ⟨htup_mem p hpP hHp, hE⟩, hpP, hHp, rfl⟩
    · rintro ⟨v, ⟨_, hEv⟩, hpP, hHp, rfl⟩
      exact ⟨hpP, hHp, hEv⟩
  have hpw_E : ((Fset.filter E : Finset _) : Set _).PairwiseDisjoint
      (fun v => P.filter (fun p => H.Coprime p ∧ tup p = v)) := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
  -- Uniform single-tuple upper bound `M_term + E_term`
  set M_term : ℝ := (2 / (d : ℝ)) * (((B_tot - A_tot : ℕ) : ℝ) / ((d.totient : ℝ) * Real.log (D : ℝ)))
  set E_term : ℝ := (2 / (d : ℝ)) * (D : ℝ) ^ 12 +
    (D : ℝ) ^ 6 * ((((B_tot - A_tot : ℕ) : ℝ) / (M : ℝ)) + (K : ℝ) * (2 + Real.log (M : ℝ))) *
      (2 * (M.divisors.card : ℝ) * (H.divisors.card : ℝ) * (1 + Real.log (M : ℝ)) *
        (d : ℝ) ^ ((1 : ℝ) / 4) * (M : ℝ) ^ ((3 : ℝ) / 4))
  have hcard_tot : ((P.filter (fun p => H.Coprime p ∧ E (tup p))).card : ℝ) ≤
      ((Fset.filter E).card : ℝ) * (M_term + E_term) := by
    rw [hpart_E, Finset.card_biUnion hpw_E, Nat.cast_sum]
    calc ∑ v ∈ Fset.filter E, ((P.filter (fun p => H.Coprime p ∧ tup p = v)).card : ℝ)
        ≤ ∑ _v ∈ Fset.filter E, (M_term + E_term) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hvF : v ∈ Fset := (mem_filter.mp hv).1
          rcases v with ⟨u0, k0, u1, m1⟩
          obtain ⟨hu0, hk0⟩ := mem_product.mp hvF
          obtain ⟨hu0_r, hu0_cop⟩ := mem_filter.mp hu0
          obtain ⟨hk0_r, hu1m1⟩ := mem_product.mp hk0
          obtain ⟨hu1_f, hm1_r⟩ := mem_product.mp hu1m1
          obtain ⟨hu1_r, hu1_cop⟩ := mem_filter.mp hu1_f
          have hsb := single_tuple_count_bound hR2 hθ_pos hθ1 hH2 hd0_pos hd1_pos hcop01 hd0H hd1H hd2
            hK1 hD2 hDR hC0H hstep_close hP_cop
            (mem_range.mp hu0_r) hu0_cop (mem_range.mp hk0_r)
            (mem_range.mp hu1_r) hu1_cop (mem_range.mp hm1_r)
          dsimp only [M_term, E_term]
          linarith
      _ = ((Fset.filter E).card : ℝ) * (M_term + E_term) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- PNT lower bound on `P.card`
  have hP_lb : θ * R / (4 * Real.log R) ≤ (P.card : ℝ) :=
    ((hR_pnt R hR_pnt').2 θ hθ_lo hθ1).1
  have hP_pos : (0 : ℝ) < (P.card : ℝ) := lt_of_lt_of_le (by positivity) hP_lb
  -- Bound main term: `M_term / P.card ≤ 3200 / (d0.totient * d0 * d1.totient * d1)`
  have hd_phi_eq : (d : ℝ) * (d.totient : ℝ) = (d0.totient : ℝ) * (d0 : ℝ) * (d1.totient : ℝ) * (d1 : ℝ) := by
    dsimp only [d]; rw [Nat.totient_mul hcop01]; push_cast; ring
  have hM_div_P : M_term / (P.card : ℝ) ≤
      3200 / ((d0.totient : ℝ) * (d0 : ℝ) * (d1.totient : ℝ) * (d1 : ℝ)) := by
    have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hphi_posR : (0 : ℝ) < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd_pos
    have hlogD_pos : 0 < Real.log (D : ℝ) := by linarith
    have hM_le : M_term ≤ (800 / ((d : ℝ) * (d.totient : ℝ))) * (θ * R / Real.log R) := by
      dsimp only [M_term]
      have h1 : ((B_tot - A_tot : ℕ) : ℝ) / ((d.totient : ℝ) * Real.log (D : ℝ)) ≤
          (2 * θ * R) / ((d.totient : ℝ) * ((1 / 200 : ℝ) * Real.log R)) := by
        calc ((B_tot - A_tot : ℕ) : ℝ) / ((d.totient : ℝ) * Real.log (D : ℝ))
            ≤ (2 * θ * R) / ((d.totient : ℝ) * Real.log (D : ℝ)) :=
              div_le_div_of_nonneg_right hBA_le_2θR (by positivity)
          _ ≤ (2 * θ * R) / ((d.totient : ℝ) * ((1 / 200 : ℝ) * Real.log R)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hlogD_lb hphi_posR.le)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / (d : ℝ))
      have heq : (2 / (d : ℝ)) * ((2 * θ * R) / ((d.totient : ℝ) * ((1 / 200 : ℝ) * Real.log R))) =
          (800 / ((d : ℝ) * (d.totient : ℝ))) * (θ * R / Real.log R) := by
        field_simp [hd_posR.ne', hphi_posR.ne', hlogR_pos.ne']; ring
      linarith
    calc M_term / (P.card : ℝ)
        ≤ M_term / (θ * R / (4 * Real.log R)) :=
          div_le_div_of_nonneg_left (by dsimp only [M_term]; positivity) (by positivity) hP_lb
      _ ≤ ((800 / ((d : ℝ) * (d.totient : ℝ))) * (θ * R / Real.log R)) / (θ * R / (4 * Real.log R)) :=
          div_le_div_of_nonneg_right hM_le (by positivity)
      _ = 3200 / ((d : ℝ) * (d.totient : ℝ)) := by
          field_simp [hd_posR.ne', hphi_posR.ne', hlogR_pos.ne', hθ_pos.ne', hR_pos.ne']; ring
      _ = 3200 / ((d0.totient : ℝ) * (d0 : ℝ) * (d1.totient : ℝ) * (d1 : ℝ)) := by rw [hd_phi_eq]
  -- Bound error term: `((Fset.filter E).card : ℝ) * E_term / (P.card : ℝ) ≤ ε`
  have hM_lo : R ^ ((4 : ℝ) / 5) ≤ (M : ℝ) := by
    have hHM : (H : ℝ) ≤ (M : ℝ) := by
      dsimp only [M]; push_cast
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
      nlinarith only [this, Nat.cast_nonneg (α := ℝ) H]
    exact hH_lo.trans hHM
  have hM_hi : (M : ℝ) ≤ R * Z ^ (12 : ℕ) := by
    dsimp only [M]; push_cast
    calc (H : ℝ) * (d : ℝ) ≤ (R * Z ^ (11 : ℕ)) * Z :=
          mul_le_mul hH_hi hd_le_Z (Nat.cast_nonneg _) (by positivity)
      _ = R * Z ^ (12 : ℕ) := by ring
  have hE_le : E_term ≤ C_err * Z ^ (27 : ℕ) * R ^ ((9 : ℝ) / 10) :=
    error_term_bound hR2 hZ1 hCdiv_pos hH2 hd2 hd_le_Z hD_le_R100 hK_le hBA_le_2R hM_lo hM_hi hdiv_bd
  have hFset_le : ((Fset.filter E).card : ℝ) ≤ Z ^ (2 : ℕ) := by
    have hcard_le : (Fset.filter E).card ≤ d ^ 2 := by
      have h1 : (Fset.filter E).card ≤ Fset.card := Finset.card_le_card (filter_subset _ _)
      have h2 : Fset.card ≤ d0 * d0 * d1 * d1 := by
        dsimp only [Fset]
        rw [Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range]
        have ha : ((range d0).filter (fun u => u.Coprime d0)).card ≤ d0 :=
          (Finset.card_le_card (filter_subset _ _)).trans (by simp)
        have hb : ((range d1).filter (fun u => u.Coprime d1)).card ≤ d1 :=
          (Finset.card_le_card (filter_subset _ _)).trans (by simp)
        calc ((range d0).filter (fun u => u.Coprime d0)).card * (d0 * (((range d1).filter (fun u => u.Coprime d1)).card * d1))
            ≤ d0 * (d0 * (d1 * d1)) := Nat.mul_le_mul ha (Nat.mul_le_mul_left d0 (Nat.mul_le_mul_right d1 hb))
          _ = d0 * d0 * d1 * d1 := by ring
      have h3 : d0 * d0 * d1 * d1 = d ^ 2 := by dsimp only [d]; ring
      omega
    calc ((Fset.filter E).card : ℝ) ≤ (d : ℝ) ^ 2 := by exact_mod_cast hcard_le
      _ ≤ Z ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le_Z 2
  have hErr_div_P : ((Fset.filter E).card : ℝ) * E_term / (P.card : ℝ) ≤ ε := by
    have hlogR_le : Real.log R ≤ 100 * R ^ ((1 : ℝ) / 100) := by
      have := log_le_rpow_div hR_pos (by norm_num : (0 : ℝ) < 1 / 100); linarith
    have hP_lb2 : (ξ / 1600) * R ^ ((99 : ℝ) / 100) ≤ (P.card : ℝ) := by
      have h1 : (ξ / 4) * R / (4 * (100 * R ^ ((1 : ℝ) / 100))) ≤ θ * R / (4 * Real.log R) := by
        calc (ξ / 4) * R / (4 * (100 * R ^ ((1 : ℝ) / 100)))
            ≤ θ * R / (4 * (100 * R ^ ((1 : ℝ) / 100))) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hθ_lo hR_pos.le) (by positivity)
          _ ≤ θ * R / (4 * Real.log R) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have heq : (ξ / 4) * R / (4 * (100 * R ^ ((1 : ℝ) / 100))) = (ξ / 1600) * R ^ ((99 : ℝ) / 100) := by
        have hdiv : R / R ^ ((1 : ℝ) / 100) = R ^ ((99 : ℝ) / 100) := by
          have h1 : R ^ (1 : ℝ) / R ^ ((1 : ℝ) / 100) = R ^ ((99 : ℝ) / 100) := by
            rw [← Real.rpow_sub hR_pos]; norm_num
          simpa [Real.rpow_one] using h1
        calc (ξ / 4) * R / (4 * (100 * R ^ ((1 : ℝ) / 100)))
            = (ξ / 1600) * (R / R ^ ((1 : ℝ) / 100)) := by ring
          _ = (ξ / 1600) * R ^ ((99 : ℝ) / 100) := by rw [hdiv]
      rw [heq] at h1
      exact h1.trans hP_lb
    have hR_neg : R ^ ((9 : ℝ) / 10) / R ^ ((99 : ℝ) / 100) ≤ (z ^ ((9 : ℝ) / 100 * α))⁻¹ := by
      rw [← Real.rpow_sub hR_pos]
      have hexp : ((9 : ℝ) / 10) - ((99 : ℝ) / 100) = -((9 : ℝ) / 100) := by norm_num
      rw [hexp, Real.rpow_neg hR_pos.le]
      apply inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
      have h1 := Real.rpow_le_rpow hza_pos.le hR_za (by norm_num : (0 : ℝ) ≤ 9 / 100)
      rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ z), mul_comm α] at h1
      exact h1
    have hZ29_bd : Z ^ (29 : ℕ) / z ^ ((9 : ℝ) / 100 * α) ≤ ε * ξ / (1600 * C_err) := by
      have h1 : Z ^ (29 : ℝ) / z ^ ((9 : ℝ) / 100 * α) < ε * ξ / (1600 * C_err) := hZ29_lt
      simpa [Real.rpow_natCast] using h1.le
    have hE_nn : 0 ≤ E_term := by
      have hM_pos : 0 < M := Nat.mul_pos (by omega) hd_pos
      have hlogM_nn : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM_pos)
      dsimp only [E_term]
      refine add_nonneg (mul_nonneg (div_nonneg zero_le_two (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) 12)) ?_
      refine mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 6) ?_) ?_
      · exact add_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) (by linarith only [hlogM_nn]))
      · exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _))
            (Nat.cast_nonneg _)) (by linarith only [hlogM_nn])) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hcoeff_nn : 0 ≤ 1600 * C_err / ξ := div_nonneg (mul_nonneg (by norm_num) hCerr_pos.le) hξ0.le
    calc ((Fset.filter E).card : ℝ) * E_term / (P.card : ℝ)
        ≤ (Z ^ (2 : ℕ) * (C_err * Z ^ (27 : ℕ) * R ^ ((9 : ℝ) / 10))) / ((ξ / 1600) * R ^ ((99 : ℝ) / 100)) := by
          have hnum := mul_le_mul hFset_le hE_le hE_nn (pow_nonneg hZ_pos.le 2)
          have htop_nn : 0 ≤ Z ^ (2 : ℕ) * (C_err * Z ^ (27 : ℕ) * R ^ ((9 : ℝ) / 10)) :=
            mul_nonneg (pow_nonneg hZ_pos.le 2) (mul_nonneg (mul_nonneg hCerr_pos.le (pow_nonneg hZ_pos.le 27))
              (Real.rpow_nonneg hR_pos.le _))
          have hbot_pos : 0 < (ξ / 1600) * R ^ ((99 : ℝ) / 100) :=
            mul_pos (div_pos hξ0 (by norm_num)) (Real.rpow_pos_of_pos hR_pos _)
          exact div_le_div₀ htop_nn hnum hbot_pos hP_lb2
      _ = (1600 * C_err / ξ) * Z ^ (29 : ℕ) * (R ^ ((9 : ℝ) / 10) / R ^ ((99 : ℝ) / 100)) := by
          field_simp [hξ0.ne']
      _ ≤ (1600 * C_err / ξ) * Z ^ (29 : ℕ) * (z ^ ((9 : ℝ) / 100 * α))⁻¹ :=
          mul_le_mul_of_nonneg_left hR_neg (mul_nonneg hcoeff_nn (pow_nonneg hZ_pos.le 29))
      _ = (1600 * C_err / ξ) * (Z ^ (29 : ℕ) / z ^ ((9 : ℝ) / 100 * α)) := by ring
      _ ≤ (1600 * C_err / ξ) * (ε * ξ / (1600 * C_err)) :=
          mul_le_mul_of_nonneg_left hZ29_bd hcoeff_nn
      _ = ε := by field_simp [hξ0.ne', hCerr_pos.ne']
  -- Combine Main term + Error term!
  calc ((P.filter (fun p => H.Coprime p ∧ E (tup p))).card : ℝ) / (P.card : ℝ)
      ≤ (((Fset.filter E).card : ℝ) * (M_term + E_term)) / (P.card : ℝ) :=
        div_le_div_of_nonneg_right hcard_tot hP_pos.le
    _ = ((Fset.filter E).card : ℝ) * (M_term / (P.card : ℝ)) +
        ((Fset.filter E).card : ℝ) * E_term / (P.card : ℝ) := by ring
    _ ≤ ((Fset.filter E).card : ℝ) * (3200 / ((d0.totient : ℝ) * (d0 : ℝ) * (d1.totient : ℝ) * (d1 : ℝ))) + ε :=
        add_le_add (mul_le_mul_of_nonneg_left hM_div_P (Nat.cast_nonneg _)) hErr_div_P
    _ = 3200 * ((Fset.filter E).card : ℝ) / ((d0.totient : ℝ) * (d0 : ℝ) * (d1.totient : ℝ) * (d1 : ℝ)) + ε := by ring

end H3Main

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 :=
  H3Main.h3_large_H_domination
