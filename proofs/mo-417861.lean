import OMAStatements.S_mo_417861
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- Adapted from merged reduction mo-417861.R1.

-- Credit: @seionwon
namespace OMA.R_mo_417861_R1
open OMA.S_mo_417861 MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology
noncomputable section

/-- The uniform mesh transition-density estimate for the Gaussian Euler
chain, as in Konakov–Kozhina–Menozzi, Theorem 1.3. The constants are common
to all initial states, meshes and coefficient pairs in the given class. -/
def H1 : Prop := ∀ T M : ℝ, 0 < T → 1 ≤ M → ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
    ∀ a b : Coeff, regular T M a → regular T M b → ∀ L : ℝ, 0 ≤ L → close T L a b →
    ∀ N : ℕ, ∀ t ∈ Ioc 0 T, ∀ x : ℝ, ∃ f g : ℝ → ℝ,
      Integrable f ∧ Integrable g ∧ (∫ y, f y) = 1 ∧ (∫ y, g y) = 1 ∧
      grid a N t x = (∫ y in Ioi 0, f y) ∧ grid b N t x = (∫ y in Ioi 0, g y) ∧
      ∀ y, |f y-g y| ≤ (A*L/Real.sqrt t)*Real.exp (-(2*c/t)*(y-x)^2)

/-- Existence of the terminal-positivity Euler limit for one bounded
uniformly elliptic Lipschitz coefficient. No perturbation bound is assumed. -/
def H2 : Prop := ∀ T M : ℝ, 0 < T → 1 ≤ M → ∀ a : Coeff, regular T M a →
  ∃ p : Surface, law T a p

theorem gaussian_mass (c t : ℝ) (hc : 0<c) (ht : 0<t) :
    (∫ x : ℝ, Real.exp (-(c/t)*x^2)) = Real.sqrt (Real.pi/c)*Real.sqrt t := by
  rw [integral_gaussian,← Real.sqrt_mul (by positivity : 0 ≤ Real.pi/c)]
  congr 1; field_simp

private theorem opposite {A c t L x : ℝ} (hA : 0<A) (hc : 0<c) (ht : 0<t) (hL : 0≤L)
    (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g)
    (df : ∀ y, |f y-g y| ≤ (A*L/Real.sqrt t)*Real.exp (-(2*c/t)*(y-x)^2))
    (S : Set ℝ) (hS : MeasurableSet S) (far : ∀ y ∈ S, x^2 ≤ (y-x)^2) :
    |(∫ y in S, f y)-(∫ y in S, g y)| ≤
      (A*Real.sqrt (Real.pi/c))*L*Real.exp (-(c/t)*x^2) := by
  let K := A*L/Real.sqrt t * Real.exp (-(c/t)*x^2)
  have hp : 0 ≤ K := by dsimp [K]; positivity
  have ig := ((integrable_exp_neg_mul_sq (div_pos hc ht)).comp_sub_right (μ:=volume) x).const_mul K
  rw [← integral_sub hf.integrableOn hg.integrableOn]
  calc
    _ ≤ ∫ y in S, ‖f y-g y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y in S, K*Real.exp (-(c/t)*(y-x)^2) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ig.integrableOn
      filter_upwards [ae_restrict_mem (μ:=volume) hS] with y hy
      rw [Real.norm_eq_abs]
      apply (df y).trans
      dsimp [K]
      rw [mul_assoc,← Real.exp_add]
      gcongr
      have h := mul_le_mul_of_nonneg_left (far y hy) (div_pos hc ht).le
      linear_combination h
    _ ≤ ∫ y, K*Real.exp (-(c/t)*(y-x)^2) := by
      apply setIntegral_le_integral ig
      exact Eventually.of_forall fun _ => mul_nonneg hp (Real.exp_pos _).le
    _ = _ := by
      rw [integral_const_mul,integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(c/t)*y^2)) x,
        gaussian_mass c t hc ht]
      dsimp [K]
      field_simp [Real.sqrt_ne_zero'.mpr ht]
      <;> ring

private theorem point_bound {A c t L x : ℝ} (hA : 0<A) (hc : 0<c) (ht : 0<t)
    (hL : 0≤L) (f g : ℝ → ℝ) (hf : Integrable f) (hg : Integrable g)
    (fm : (∫ y, f y)=1) (gm : (∫ y, g y)=1)
    (df : ∀ y, |f y-g y| ≤ (A*L/Real.sqrt t)*Real.exp (-(2*c/t)*(y-x)^2)) :
    |(∫ y in Ioi 0, f y)-(∫ y in Ioi 0, g y)| ≤
      (A*Real.sqrt (Real.pi/c))*L*Real.exp (-(c/t)*x^2) := by
  by_cases hx : x ≤ 0
  · refine opposite hA hc ht hL f g hf hg df _ measurableSet_Ioi ?_
    intro y hy
    have hy' : 0 < y := hy
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hy'.le hx,sq_nonneg y]
  · have he (v : ℝ → ℝ) (hv : Integrable v) (hm : (∫ y, v y)=1) :
        (∫ y in Ioi 0, v y) = 1-(∫ y in Iic 0, v y) := by
      have h := integral_add_compl (s:=Ioi (0:ℝ)) measurableSet_Ioi hv
      rw [compl_Ioi, hm] at h
      linarith
    rw [he f hf fm, he g hg gm,
      show 1-(∫ y in Iic 0, f y)-(1-(∫ y in Iic 0, g y)) = -((∫ y in Iic 0, f y)-(∫ y in Iic 0, g y)) by ring,abs_neg]
    refine opposite hA hc ht hL f g hf hg df _ measurableSet_Iic ?_
    intro y hy
    have hy' : y ≤ 0 := hy
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hy' (le_of_not_ge hx),sq_nonneg y]

private theorem average_bound {U c t L H : ℝ} (hU : 0 ≤ U) (hc : 0<c) (ht : 0<t)
    (hL : 0≤L) (hH : 0≤H) (p q h : ℝ → ℝ) (hh : ∀ᵐ x ∂volume, |h x| ≤ H)
    (hb : ∀ x, |p x-q x| ≤ U*L*Real.exp (-(c/t)*x^2)) :
    |∫ x, h x*(p x-q x)| ≤ (U*Real.sqrt (Real.pi/c))*L*H*Real.sqrt t := by
  calc
    _ ≤ ∫ x, ‖h x*(p x-q x)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (H*(U*L))*Real.exp (-(c/t)*x^2) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        ((integrable_exp_neg_mul_sq (div_pos hc ht)).const_mul _)
      filter_upwards [hh] with x hx
      rw [Real.norm_eq_abs,abs_mul,mul_assoc]
      exact mul_le_mul hx (hb x) (abs_nonneg _) hH
    _ = _ := by rw [integral_const_mul,gaussian_mass c t hc ht];ring

theorem main : H1 → H2 → type_of% @OMA.S_mo_417861.main := by
  intro h1 h2 T M hT hM
  obtain ⟨A,c,hA,hc,density⟩ := h1 T M hT hM
  let U := A*Real.sqrt (Real.pi/c)
  let C := max U (U*Real.sqrt (Real.pi/c))
  have hu : 0<U := by dsimp [U]; positivity
  have hcpos : 0<C := lt_of_lt_of_le hu (le_max_left ..)
  refine ⟨C,c,hcpos,hc,?_⟩
  intro a b ha hb L hL hab
  obtain ⟨p,hp⟩ := h2 T M hT hM a ha
  obtain ⟨q,hq⟩ := h2 T M hT hM b hb
  have pt (N : ℕ) (t : ℝ) (ht : t∈Ioc 0 T) (x : ℝ) :
      |grid a N t x-grid b N t x| ≤ U*L*Real.exp (-(c/t)*x^2) := by
    obtain ⟨f,g,hf,hg,fm,gm,fa,gb,df⟩ := density a b ha hb L hL hab N t ht x
    rw [fa,gb]
    exact point_bound hA hc ht.1 hL _ _ hf hg fm gm df
  have pack (v w : Surface) (e : ∀ t ∈ Ioc 0 T, ∀ x,
      |v t x-w t x| ≤ U*L*Real.exp (-(c/t)*x^2)) : bounds T C c L v w := by
    intro t ht
    constructor
    · intro x; apply (e t ht x).trans; gcongr; exact le_max_left .. 
    · intro H hH h _ hbound
      apply (average_bound hu.le hc ht.1 hL hH _ _ h hbound (e t ht)).trans
      gcongr; exact le_max_right ..
  refine ⟨p,q,hp,hq,fun N => pack _ _ (pt N),pack _ _ ?_⟩
  intro t ht x
  exact le_of_tendsto (((hp t ht x).sub (hq t ht x)).abs) (Eventually.of_forall fun N => pt N t ht x)

end
end OMA.R_mo_417861_R1

-- Adapted from proofs/mo-417861.R1.H1.lean.
namespace Child0

/-!
# Proof of `mo-417861.R1.H1`

We prove the uniform mesh transition-density sensitivity estimate for the 1D Gaussian Euler
scheme (`OMA.R_mo_417861_R1.H1`, corresponding to Konakov--Kozhina--Menozzi Theorem 1.3)
via the discrete parametrix expansion with frozen-at-terminal-point Gaussian kernels and an
exponentially weighted discrete Gronwall induction.
-/

namespace OMA.P_mo_417861_R1_H1

open OMA.S_mo_417861 OMA.R_mo_417861_R1 MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology BigOperators

noncomputable section

-- ### Section 1: 1D Gaussian Kernel, Convolution, and Variance Derivatives

private def gauss (v w : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(w ^ 2) / (2 * v))

private lemma gauss_pos {v : ℝ} (hv : 0 < v) (w : ℝ) : 0 < gauss v w := by
  unfold gauss; positivity

private lemma gauss_nonneg {v : ℝ} (hv : 0 < v) (w : ℝ) : 0 ≤ gauss v w :=
  (gauss_pos hv w).le

private lemma gauss_le_inv_sqrt {v : ℝ} (hv : 0 < v) (w : ℝ) :
    gauss v w ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
  unfold gauss
  have hexp : Real.exp (-(w ^ 2) / (2 * v)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg w)) (by positivity)
  simpa using mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi * v))⁻¹)

private lemma gauss_mono_var {v1 v2 : ℝ} (hv1 : 0 < v1) (hle : v1 ≤ v2) (w : ℝ) :
    gauss v1 w ≤ Real.sqrt (v2 / v1) * gauss v2 w := by
  have hv2 : 0 < v2 := lt_of_lt_of_le hv1 hle
  unfold gauss
  have hsqrt : (Real.sqrt (2 * Real.pi * v1))⁻¹ =
      Real.sqrt (v2 / v1) * (Real.sqrt (2 * Real.pi * v2))⁻¹ := by
    rw [Real.sqrt_div hv2.le]
    have h1 : Real.sqrt (2 * Real.pi * v1) = Real.sqrt (2 * Real.pi) * Real.sqrt v1 :=
      Real.sqrt_mul (by positivity) v1
    have h2 : Real.sqrt (2 * Real.pi * v2) = Real.sqrt (2 * Real.pi) * Real.sqrt v2 :=
      Real.sqrt_mul (by positivity) v2
    rw [h1, h2]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs1 : Real.sqrt v1 ≠ 0 := (Real.sqrt_pos.mpr hv1).ne'
    have hs2 : Real.sqrt v2 ≠ 0 := (Real.sqrt_pos.mpr hv2).ne'
    field_simp [hpi, hs1, hs2]
  have hexp : Real.exp (-(w ^ 2) / (2 * v1)) ≤ Real.exp (-(w ^ 2) / (2 * v2)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg w) (by positivity) (by linarith)
  calc (Real.sqrt (2 * Real.pi * v1))⁻¹ * Real.exp (-(w ^ 2) / (2 * v1))
      ≤ (Real.sqrt (2 * Real.pi * v1))⁻¹ * Real.exp (-(w ^ 2) / (2 * v2)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Real.sqrt (v2 / v1) * ((Real.sqrt (2 * Real.pi * v2))⁻¹ * Real.exp (-(w ^ 2) / (2 * v2))) := by
        rw [hsqrt]; ring

private lemma mul_abs_gauss_le {v : ℝ} (hv : 0 < v) (w : ℝ) :
    |w| * gauss v w ≤ 2 * Real.sqrt v * gauss (2 * v) w := by
  unfold gauss
  set u : ℝ := |w| / Real.sqrt (2 * v) with hu_def
  have hu_nn : 0 ≤ u := div_nonneg (abs_nonneg w) (Real.sqrt_nonneg _)
  have hw_eq : |w| = Real.sqrt (2 * v) * u := by
    rw [hu_def, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne']
  have hu2 : u ^ 2 = w ^ 2 / (2 * v) := by
    rw [hu_def, div_pow, sq_abs, Real.sq_sqrt (by positivity)]
  have hexp_bound : u * Real.exp (-(u ^ 2 / 2)) ≤ 1 := by
    have h1 : u ≤ 1 + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
    have h2 : 1 + u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
      have := Real.add_one_le_exp (u ^ 2 / 2); linarith
    have h3 : u ≤ Real.exp (u ^ 2 / 2) := le_trans h1 h2
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr h3
  have hexp_split : Real.exp (-(w ^ 2) / (2 * v)) =
      Real.exp (-(u ^ 2 / 2)) * Real.exp (-(w ^ 2) / (2 * (2 * v))) := by
    rw [← Real.exp_add]; congr 1; rw [hu2]; ring
  have hsqrt_rel : Real.sqrt (2 * v) * (Real.sqrt (2 * Real.pi * v))⁻¹ =
      2 * Real.sqrt v * (Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ := by
    have h1 : Real.sqrt (2 * v) = Real.sqrt 2 * Real.sqrt v := Real.sqrt_mul (by norm_num) v
    have h2 : Real.sqrt (2 * Real.pi * v) = Real.sqrt (2 * Real.pi) * Real.sqrt v :=
      Real.sqrt_mul (by positivity) v
    have h3 : Real.sqrt (2 * Real.pi * (2 * v)) = Real.sqrt (2 * Real.pi) * (Real.sqrt 2 * Real.sqrt v) := by
      rw [show 2 * Real.pi * (2 * v) = (2 * Real.pi) * (2 * v) by ring,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), h1]
    rw [h1, h2, h3]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2n : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hvn : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hpi, h2n, hvn]
    rw [hsq2]
  calc |w| * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(w ^ 2) / (2 * v)))
      = (Real.sqrt (2 * v) * (Real.sqrt (2 * Real.pi * v))⁻¹) *
          (u * Real.exp (-(u ^ 2 / 2))) * Real.exp (-(w ^ 2) / (2 * (2 * v))) := by
        rw [hw_eq, hexp_split]; ring
    _ ≤ (Real.sqrt (2 * v) * (Real.sqrt (2 * Real.pi * v))⁻¹) * 1 *
          Real.exp (-(w ^ 2) / (2 * (2 * v))) := by
        gcongr
    _ = 2 * Real.sqrt v * ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by
        rw [hsqrt_rel]; ring

private lemma gauss_eq_gaussianPDFReal {μ v : ℝ} (hv : 0 < v) (y : ℝ) :
    gauss v (y - μ) = gaussianPDFReal μ v.toNNReal y := by
  rw [gauss, gaussianPDFReal_def, Real.coe_toNNReal v hv.le]

private lemma integrable_gauss {v : ℝ} (hv : 0 < v) (x : ℝ) :
    Integrable (fun y : ℝ => gauss v (y - x)) := by
  have hrew : (fun y : ℝ => gauss v (y - x)) =
      fun y => (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(1 / (2 * v)) * (y - x) ^ 2) := by
    funext y; unfold gauss; congr 2; ring
  rw [hrew]
  exact ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * v))).comp_sub_right x).const_mul _

private lemma integral_gauss {v : ℝ} (hv : 0 < v) (x : ℝ) :
    (∫ y : ℝ, gauss v (y - x)) = 1 := by
  have hrew : (fun y : ℝ => gauss v (y - x)) =
      fun y => (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(1 / (2 * v)) * (y - x) ^ 2) := by
    funext y; unfold gauss; congr 2; ring
  rw [hrew, integral_const_mul,
    integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(1 / (2 * v)) * y ^ 2)) x,
    integral_gaussian]
  have hdiv : Real.pi / (1 / (2 * v)) = 2 * Real.pi * v := by field_simp [hv.ne']
  rw [hdiv, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

private lemma integral_gaussianReal_eq {x v : ℝ} (hv : 0 < v) (f : ℝ → ℝ) :
    (∫ y : ℝ, f y ∂gaussianReal x v.toNNReal) = ∫ y : ℝ, gauss v (y - x) * f y := by
  have hv_ne : v.toNNReal ≠ 0 := by
    intro h
    have : (v.toNNReal : ℝ) = 0 := by rw [h]; rfl
    rw [Real.coe_toNNReal v hv.le] at this
    exact hv.ne' this
  rw [gaussianReal_of_var_ne_zero x hv_ne]
  have hmeas : Measurable (gaussianPDF x v.toNNReal) := by
    rw [gaussianPDF_def]
    exact ENNReal.measurable_ofReal.comp (by
      rw [gaussianPDFReal_def]; fun_prop)
  have hlt : ∀ᵐ y ∂volume, gaussianPDF x v.toNNReal y < ⊤ :=
    ae_of_all _ fun y => by rw [gaussianPDF_def]; exact ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [gaussianPDF_def]
  dsimp only
  rw [← gauss_eq_gaussianPDFReal hv y,
    ENNReal.toReal_ofReal (gauss_nonneg hv _), smul_eq_mul]

private lemma gauss_conv {v1 v2 : ℝ} (hv1 : 0 < v1) (hv2 : 0 < v2) (x y : ℝ) :
    (∫ z : ℝ, gauss v1 (z - x) * gauss v2 (y - z)) = gauss (v1 + v2) (y - x) := by
  have hv12 : 0 < v1 + v2 := by linarith
  let b : ℝ := (v1 + v2) / (2 * v1 * v2)
  let c : ℝ := (v2 * x + v1 * y) / (v1 + v2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hsq : ∀ z : ℝ, -(z - x) ^ 2 / (2 * v1) + -(y - z) ^ 2 / (2 * v2) =
      -((y - x) ^ 2) / (2 * (v1 + v2)) + (-b * (z - c) ^ 2) := by
    intro z
    dsimp only [b, c]
    field_simp [hv1.ne', hv2.ne', hv12.ne']
    ring
  have hrew : (fun z : ℝ => gauss v1 (z - x) * gauss v2 (y - z)) =
      fun z => ((Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
        Real.exp (-((y - x) ^ 2) / (2 * (v1 + v2)))) * Real.exp (-b * (z - c) ^ 2) := by
    funext z
    unfold gauss
    calc (Real.sqrt (2 * Real.pi * v1))⁻¹ * Real.exp (-((z - x) ^ 2) / (2 * v1)) *
            ((Real.sqrt (2 * Real.pi * v2))⁻¹ * Real.exp (-((y - z) ^ 2) / (2 * v2)))
        = (Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
            (Real.exp (-((z - x) ^ 2) / (2 * v1)) * Real.exp (-((y - z) ^ 2) / (2 * v2))) := by ring
      _ = (Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
            Real.exp (-((z - x) ^ 2) / (2 * v1) + -((y - z) ^ 2) / (2 * v2)) := by rw [← Real.exp_add]
      _ = (Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
            Real.exp (-((y - x) ^ 2) / (2 * (v1 + v2)) + -b * (z - c) ^ 2) := by rw [hsq z]
      _ = ((Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
            Real.exp (-((y - x) ^ 2) / (2 * (v1 + v2)))) * Real.exp (-b * (z - c) ^ 2) := by
          rw [Real.exp_add]; ring
  rw [hrew, integral_const_mul,
    integral_sub_right_eq_self (fun z : ℝ => Real.exp (-b * z ^ 2)) c,
    integral_gaussian]
  unfold gauss
  have hconst : (Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
      Real.sqrt (Real.pi / b) = (Real.sqrt (2 * Real.pi * (v1 + v2)))⁻¹ := by
    have hpb : Real.pi / b = 2 * Real.pi * v1 * v2 / (v1 + v2) := by
      dsimp [b]; field_simp [hv1.ne', hv2.ne', hv12.ne']
    rw [hpb, Real.sqrt_div (by positivity)]
    have h1 : Real.sqrt (2 * Real.pi * v1) = Real.sqrt (2 * Real.pi) * Real.sqrt v1 :=
      Real.sqrt_mul (by positivity) v1
    have h2 : Real.sqrt (2 * Real.pi * v2) = Real.sqrt (2 * Real.pi) * Real.sqrt v2 :=
      Real.sqrt_mul (by positivity) v2
    have h3 : Real.sqrt (2 * Real.pi * (v1 + v2)) = Real.sqrt (2 * Real.pi) * Real.sqrt (v1 + v2) :=
      Real.sqrt_mul (by positivity) (v1 + v2)
    have h4 : Real.sqrt (2 * Real.pi * v1 * v2) = Real.sqrt (2 * Real.pi) * Real.sqrt v1 * Real.sqrt v2 := by
      rw [Real.sqrt_mul (by positivity) v2, Real.sqrt_mul (by positivity) v1]
    rw [h1, h2, h3, h4]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs1 : Real.sqrt v1 ≠ 0 := (Real.sqrt_pos.mpr hv1).ne'
    have hs2 : Real.sqrt v2 ≠ 0 := (Real.sqrt_pos.mpr hv2).ne'
    have hs12 : Real.sqrt (v1 + v2) ≠ 0 := (Real.sqrt_pos.mpr hv12).ne'
    field_simp [hpi, hs1, hs2, hs12]
  calc (Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
          Real.exp (-((y - x) ^ 2) / (2 * (v1 + v2))) * Real.sqrt (Real.pi / b)
      = ((Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
          Real.sqrt (Real.pi / b)) * Real.exp (-((y - x) ^ 2) / (2 * (v1 + v2))) := by ring
    _ = (Real.sqrt (2 * Real.pi * (v1 + v2)))⁻¹ * Real.exp (-((y - x) ^ 2) / (2 * (v1 + v2))) := by
        rw [hconst]

private def dgauss (v w : ℝ) : ℝ :=
  ((w ^ 2 - v) / (2 * v ^ 2)) * gauss v w

private def ddgauss (v w : ℝ) : ℝ :=
  (((w ^ 2 / (2 * v)) ^ 2 - 3 * (w ^ 2 / (2 * v)) + 3 / 4) / v ^ 2) * gauss v w

private lemma hasDerivAt_gauss {v : ℝ} (hv : 0 < v) (w : ℝ) :
    HasDerivAt (fun t : ℝ => gauss t w) (dgauss v w) v := by
  have h2piv : 0 < 2 * Real.pi * v := by positivity
  have h1 : HasDerivAt (fun t : ℝ => (Real.sqrt (2 * Real.pi * t))⁻¹)
      (-((2 * Real.pi) / (2 * Real.sqrt (2 * Real.pi * v))) / (Real.sqrt (2 * Real.pi * v)) ^ 2) v := by
    have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) v :=
      ((hasDerivAt_id v).const_mul (2 * Real.pi)).congr_deriv (mul_one _)
    have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (2 * Real.pi * t))
        ((2 * Real.pi) / (2 * Real.sqrt (2 * Real.pi * v))) v :=
      hlin.sqrt h2piv.ne'
    exact hsq.inv (Real.sqrt_pos.mpr h2piv).ne'
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(w ^ 2) / (2 * t)))
      (Real.exp (-(w ^ 2) / (2 * v)) * (w ^ 2 / (2 * v ^ 2))) v := by
    have hdiv : HasDerivAt (fun t : ℝ => -(w ^ 2) / (2 * t)) (w ^ 2 / (2 * v ^ 2)) v := by
      have hden : HasDerivAt (fun t : ℝ => 2 * t) 2 v :=
        ((hasDerivAt_id v).const_mul 2).congr_deriv (mul_one _)
      have hq := (hasDerivAt_const v (-(w ^ 2))).div hden (by positivity : 2 * v ≠ 0)
      exact hq.congr_deriv (by field_simp [hv.ne']; ring)
    exact hdiv.exp
  have hprod : HasDerivAt (fun t : ℝ => gauss t w) _ v := h1.mul h2
  refine hprod.congr_deriv ?_
  unfold dgauss gauss
  have hsq_sq : (Real.sqrt (2 * Real.pi * v)) ^ 2 = 2 * Real.pi * v := Real.sq_sqrt h2piv.le
  have hs_ne : Real.sqrt (2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.mpr h2piv).ne'
  rw [hsq_sq]
  field_simp [hv.ne', Real.pi_pos.ne', hs_ne]
  ring

private lemma hasDerivAt_dgauss {v : ℝ} (hv : 0 < v) (w : ℝ) :
    HasDerivAt (fun t : ℝ => dgauss t w) (ddgauss v w) v := by
  have hcoef : HasDerivAt (fun t : ℝ => (w ^ 2 - t) / (2 * t ^ 2))
      (((-1) * (2 * v ^ 2) - (w ^ 2 - v) * (4 * v)) / (2 * v ^ 2) ^ 2) v := by
    have hnum : HasDerivAt (fun t : ℝ => w ^ 2 - t) (-1) v :=
      ((hasDerivAt_const v (w ^ 2)).sub (hasDerivAt_id v)).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * v) v :=
      ((hasDerivAt_pow 2 v).const_mul 2).congr_deriv (by norm_num; ring)
    exact hnum.div hden (by positivity : 2 * v ^ 2 ≠ 0)
  have hprod : HasDerivAt (fun t : ℝ => dgauss t w) _ v := hcoef.mul (hasDerivAt_gauss hv w)
  refine hprod.congr_deriv ?_
  unfold ddgauss dgauss
  field_simp [hv.ne']
  ring

private lemma abs_dgauss_le {v : ℝ} (hv : 0 < v) (w : ℝ) :
    |dgauss v w| ≤ (3 / v) * gauss (2 * v) w := by
  unfold dgauss gauss
  set s : ℝ := w ^ 2 / (2 * v) with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have hcoef : |(w ^ 2 - v) / (2 * v ^ 2)| ≤ (s + 1 / 2) / v := by
    rw [show (w ^ 2 - v) / (2 * v ^ 2) = (s - 1 / 2) / v by rw [hs_def]; field_simp [hv.ne']]
    rw [abs_div, abs_of_pos hv]
    gcongr
    calc |s - 1 / 2| ≤ |s| + |1 / 2| := abs_sub s (1 / 2)
      _ = s + 1 / 2 := by rw [abs_of_nonneg hs_nn, abs_of_nonneg (by norm_num)]
  have hexp_bound : (s + 1 / 2) * Real.exp (-(s / 2)) ≤ 2 := by
    have h1 : s + 1 / 2 ≤ 2 * (1 + s / 2) := by linarith
    have h2 : 1 + s / 2 ≤ Real.exp (s / 2) := by
      have := Real.add_one_le_exp (s / 2); linarith
    have h3 : s + 1 / 2 ≤ 2 * Real.exp (s / 2) := le_trans h1 (by linarith)
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr h3
  have hexp_split : Real.exp (-(w ^ 2) / (2 * v)) =
      Real.exp (-(s / 2)) * Real.exp (-(w ^ 2) / (2 * (2 * v))) := by
    rw [← Real.exp_add]; congr 1; rw [hs_def]; ring
  have hsqrt_rel : (Real.sqrt (2 * Real.pi * v))⁻¹ =
      Real.sqrt 2 * (Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ := by
    rw [show 2 * Real.pi * (2 * v) = 2 * (2 * Real.pi * v) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (2 * Real.pi * v)]
    have h1 : Real.sqrt (2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h1, h2]
  have h2sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
    abs_of_pos (Real.exp_pos _)]
  calc |(w ^ 2 - v) / (2 * v ^ 2)| * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(w ^ 2) / (2 * v)))
      ≤ ((s + 1 / 2) / v) * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(w ^ 2) / (2 * v))) := by
        gcongr
    _ = ((s + 1 / 2) * Real.exp (-(s / 2))) * (Real.sqrt 2 / v) *
          ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by
        rw [hexp_split, hsqrt_rel]; ring
    _ ≤ 2 * (Real.sqrt 2 / v) *
          ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by
        gcongr
    _ = (2 * Real.sqrt 2 / v) *
          ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by ring
    _ ≤ (3 / v) * ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by
        gcongr

private lemma abs_ddgauss_le {v : ℝ} (hv : 0 < v) (w : ℝ) :
    |ddgauss v w| ≤ (12 / v ^ 2) * gauss (2 * v) w := by
  unfold ddgauss gauss
  set s : ℝ := w ^ 2 / (2 * v) with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have hpoly : |s ^ 2 - 3 * s + 3 / 4| ≤ s ^ 2 + 3 * s + 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have hexp_bound : (s ^ 2 + 3 * s + 1) * Real.exp (-(s / 2)) ≤ 8 := by
    have hsum := Real.sum_le_exp_of_nonneg (show 0 ≤ s / 2 by linarith) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hsum
    have h1 : s ^ 2 + 3 * s + 1 ≤ 8 * (1 + s / 2 + (s / 2) ^ 2 / 2) := by nlinarith
    have h2 : s ^ 2 + 3 * s + 1 ≤ 8 * Real.exp (s / 2) := le_trans h1 (by linarith)
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr h2
  have hexp_split : Real.exp (-(w ^ 2) / (2 * v)) =
      Real.exp (-(s / 2)) * Real.exp (-(w ^ 2) / (2 * (2 * v))) := by
    rw [← Real.exp_add]; congr 1; rw [hs_def]; ring
  have hsqrt_rel : (Real.sqrt (2 * Real.pi * v))⁻¹ =
      Real.sqrt 2 * (Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ := by
    rw [show 2 * Real.pi * (2 * v) = 2 * (2 * Real.pi * v) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (2 * Real.pi * v)]
    have h1 : Real.sqrt (2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h1, h2]
  have h8sqrt2 : 8 * Real.sqrt 2 ≤ 12 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rw [abs_mul, abs_div, abs_of_pos (pow_pos hv 2), abs_mul,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))), abs_of_pos (Real.exp_pos _)]
  calc |s ^ 2 - 3 * s + 3 / 4| / v ^ 2 * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(w ^ 2) / (2 * v)))
      ≤ ((s ^ 2 + 3 * s + 1) / v ^ 2) * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(w ^ 2) / (2 * v))) := by
        gcongr
    _ = ((s ^ 2 + 3 * s + 1) * Real.exp (-(s / 2))) * (Real.sqrt 2 / v ^ 2) *
          ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by
        rw [hexp_split, hsqrt_rel]; ring
    _ ≤ 8 * (Real.sqrt 2 / v ^ 2) *
          ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by
        gcongr
    _ = (8 * Real.sqrt 2 / v ^ 2) *
          ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by ring
    _ ≤ (12 / v ^ 2) * ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by
        gcongr

private lemma abs_gauss_sub_le {v1 v2 a b : ℝ} (ha : 0 < a)
    (hv1 : v1 ∈ Icc a b) (hv2 : v2 ∈ Icc a b) (w : ℝ) :
    |gauss v1 w - gauss v2 w| ≤
      ((3 / a) * Real.sqrt (b / a) * gauss (2 * b) w) * |v1 - v2| := by
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s : ℝ => gauss s w) (dgauss t w) (Icc a b) t :=
    fun t ht => (hasDerivAt_gauss (lt_of_lt_of_le ha ht.1) w).hasDerivWithinAt
  have hbound : ∀ t ∈ Icc a b, ‖dgauss t w‖ ≤ (3 / a) * Real.sqrt (b / a) * gauss (2 * b) w := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    rw [Real.norm_eq_abs]
    calc |dgauss t w|
        ≤ (3 / t) * gauss (2 * t) w := abs_dgauss_le ht_pos w
      _ ≤ (3 / a) * (Real.sqrt ((2 * b) / (2 * t)) * gauss (2 * b) w) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) ha ht.1)
            (gauss_mono_var (by positivity) (by linarith [ht.2]) w)
            (gauss_nonneg (by positivity) w) (by positivity)
      _ ≤ (3 / a) * (Real.sqrt (b / a) * gauss (2 * b) w) := by
          have hdiv : (2 * b) / (2 * t) = b / t := by field_simp [ht_pos.ne']
          rw [hdiv]
          have hbt : b / t ≤ b / a := div_le_div_of_nonneg_left (le_trans ha.le (le_trans ht.1 ht.2)) ha ht.1
          have hsqrt : Real.sqrt (b / t) ≤ Real.sqrt (b / a) := Real.sqrt_le_sqrt hbt
          have hg : 0 ≤ gauss (2 * b) w := gauss_nonneg (by linarith [ht.1, ht.2]) w
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt hg) (by positivity)
      _ = (3 / a) * Real.sqrt (b / a) * gauss (2 * b) w := by ring
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc a b) hv2 hv1

private lemma abs_dgauss_sub_le {v1 v2 a b : ℝ} (ha : 0 < a)
    (hv1 : v1 ∈ Icc a b) (hv2 : v2 ∈ Icc a b) (w : ℝ) :
    |dgauss v1 w - dgauss v2 w| ≤
      ((12 / a ^ 2) * Real.sqrt (b / a) * gauss (2 * b) w) * |v1 - v2| := by
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s : ℝ => dgauss s w) (ddgauss t w) (Icc a b) t :=
    fun t ht => (hasDerivAt_dgauss (lt_of_lt_of_le ha ht.1) w).hasDerivWithinAt
  have hbound : ∀ t ∈ Icc a b, ‖ddgauss t w‖ ≤ (12 / a ^ 2) * Real.sqrt (b / a) * gauss (2 * b) w := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    rw [Real.norm_eq_abs]
    calc |ddgauss t w|
        ≤ (12 / t ^ 2) * gauss (2 * t) w := abs_ddgauss_le ht_pos w
      _ ≤ (12 / a ^ 2) * (Real.sqrt ((2 * b) / (2 * t)) * gauss (2 * b) w) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) (pow_pos ha 2)
              (pow_le_pow_left₀ ha.le ht.1 2))
            (gauss_mono_var (by positivity) (by linarith [ht.2]) w)
            (gauss_nonneg (by positivity) w) (by positivity)
      _ ≤ (12 / a ^ 2) * (Real.sqrt (b / a) * gauss (2 * b) w) := by
          have hdiv : (2 * b) / (2 * t) = b / t := by field_simp [ht_pos.ne']
          rw [hdiv]
          have hbt : b / t ≤ b / a := div_le_div_of_nonneg_left (le_trans ha.le (le_trans ht.1 ht.2)) ha ht.1
          have hsqrt : Real.sqrt (b / t) ≤ Real.sqrt (b / a) := Real.sqrt_le_sqrt hbt
          have hg : 0 ≤ gauss (2 * b) w := gauss_nonneg (by linarith [ht.1, ht.2]) w
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt hg) (by positivity)
      _ = (12 / a ^ 2) * Real.sqrt (b / a) * gauss (2 * b) w := by ring
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc a b) hv2 hv1

private lemma gauss_sub_eq_integral {v1 v2 : ℝ} (hv1 : 0 < v1) (hv2 : 0 < v2) (w : ℝ) :
    gauss v1 w - gauss v2 w =
      ∫ θ in (0 : ℝ)..1, (v1 - v2) * dgauss (v2 + θ * (v1 - v2)) w := by
  have hpos : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, 0 < v2 + θ * (v1 - v2) := by
    intro θ hθ
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
    by_cases h12 : v1 ≤ v2 <;> nlinarith [hθ.1, hθ.2]
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => gauss (v2 + s * (v1 - v2)) w)
        ((v1 - v2) * dgauss (v2 + θ * (v1 - v2)) w) θ := by
    intro θ hθ
    have hlin : HasDerivAt (fun s : ℝ => v2 + s * (v1 - v2)) (v1 - v2) θ :=
      ((hasDerivAt_const θ v2).add ((hasDerivAt_id θ).mul_const (v1 - v2))).congr_deriv (by ring)
    exact ((hasDerivAt_gauss (hpos θ hθ) w).comp θ hlin).congr_deriv (mul_comm _ _)
  have hcont : ContinuousOn (fun θ : ℝ => (v1 - v2) * dgauss (v2 + θ * (v1 - v2)) w) (Set.uIcc 0 1) := by
    intro θ hθ
    have hp := hpos θ hθ
    have hlin : ContinuousAt (fun s : ℝ => v2 + s * (v1 - v2)) θ := by fun_prop
    have hd : ContinuousAt (fun t : ℝ => dgauss t w) (v2 + θ * (v1 - v2)) :=
      (hasDerivAt_dgauss hp w).continuousAt
    have hcomp : ContinuousAt (fun s : ℝ => dgauss (v2 + s * (v1 - v2)) w) θ :=
      ContinuousAt.comp (f := fun s : ℝ => v2 + s * (v1 - v2)) (g := fun t : ℝ => dgauss t w) hd hlin
    exact (continuousAt_const.mul hcomp).continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
  simpa using hint.symm

-- ### Section 2: Elementary Exponentially-Weighted Finite Sum Bound

private lemma sum_exp_neg_div_sqrt_le {h lam : ℝ} (hh : 0 < h) (hlam : 0 < lam) (K : ℕ) :
    (∑ r ∈ Finset.Icc 1 K, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))) ≤
      3 / Real.sqrt lam := by
  let R0 : ℕ := Nat.floor (1 / (lam * h))
  let M1 : ℕ := min K R0
  have hsplit : ∑ r ∈ Finset.Icc 1 K, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)) =
      (∑ r ∈ Finset.Icc 1 M1, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))) +
      (∑ r ∈ Finset.Icc (M1 + 1) K, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))) := by
    have hdisj : Disjoint (Finset.Icc 1 M1) (Finset.Icc (M1 + 1) K) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hunion : Finset.Icc 1 K = Finset.Icc 1 M1 ∪ Finset.Icc (M1 + 1) K := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
  rw [hsplit]
  have hpart1 : (∑ r ∈ Finset.Icc 1 M1, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))) ≤
      2 / Real.sqrt lam := by
    have hterm : ∀ r ∈ Finset.Icc 1 M1,
        Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)) ≤
          2 * Real.sqrt h * (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hexp1 : Real.exp (-(lam * (r : ℝ) * h)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [mul_pos hlam hh]
      have hsq_diff : Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ) =
          1 / (Real.sqrt (r : ℝ) + Real.sqrt ((r - 1 : ℕ) : ℝ)) := by
        have hpos_sum : 0 < Real.sqrt (r : ℝ) + Real.sqrt ((r - 1 : ℕ) : ℝ) :=
          add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hr_pos) (Real.sqrt_nonneg _)
        rw [eq_div_iff hpos_sum.ne']
        have h1 : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
        have h2 : Real.sqrt ((r - 1 : ℕ) : ℝ) ^ 2 = ((r - 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
        have h3 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub hr1, Nat.cast_one]
        nlinarith
      have hden_le : Real.sqrt (r : ℝ) + Real.sqrt ((r - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
        have : Real.sqrt ((r - 1 : ℕ) : ℝ) ≤ Real.sqrt (r : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le r 1)
        linarith
      have hinv : 1 / (2 * Real.sqrt (r : ℝ)) ≤ Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ) := by
        rw [hsq_diff]
        exact one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hr_pos) (Real.sqrt_nonneg _))
          hden_le
      have hrewrite : h / Real.sqrt ((r : ℝ) * h) = 2 * Real.sqrt h * (1 / (2 * Real.sqrt (r : ℝ))) := by
        rw [Real.sqrt_mul hr_pos.le]
        have hsh : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
        have hsr : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
        have hsqh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
        field_simp [hsh, hsr]
        linarith
      calc Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))
          ≤ 1 * (h / Real.sqrt ((r : ℝ) * h)) := by gcongr
        _ = 2 * Real.sqrt h * (1 / (2 * Real.sqrt (r : ℝ))) := by rw [one_mul, hrewrite]
        _ ≤ 2 * Real.sqrt h * (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) := by gcongr
    have htele : (∑ r ∈ Finset.Icc 1 M1, (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ))) =
        Real.sqrt (M1 : ℝ) := by
      have hbij : ∑ r ∈ Finset.Icc 1 M1, (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) =
          ∑ k ∈ Finset.range M1, (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
        · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_Icc] at hr1 hr2; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r hr; simp only [Finset.mem_Icc] at hr
          rw [show r - 1 + 1 = r by omega]
      rw [hbij, Finset.sum_range_sub (fun k : ℕ => Real.sqrt (k : ℝ))]
      simp
    calc (∑ r ∈ Finset.Icc 1 M1, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)))
        ≤ ∑ r ∈ Finset.Icc 1 M1, 2 * Real.sqrt h * (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 2 * Real.sqrt h * ∑ r ∈ Finset.Icc 1 M1, (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = 2 * Real.sqrt h * Real.sqrt (M1 : ℝ) := by rw [htele]
      _ = 2 * Real.sqrt ((M1 : ℝ) * h) := by rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
      _ ≤ 2 * Real.sqrt (1 / lam) := by
          gcongr
          have hM1 : (M1 : ℝ) ≤ (R0 : ℝ) := Nat.cast_le.mpr (min_le_right K R0)
          have hR0 : (R0 : ℝ) ≤ 1 / (lam * h) := Nat.floor_le (by positivity)
          have h1 : (M1 : ℝ) * h ≤ (1 / (lam * h)) * h := mul_le_mul_of_nonneg_right (le_trans hM1 hR0) hh.le
          rwa [show (1 / (lam * h)) * h = 1 / lam by field_simp [hlam.ne', hh.ne']] at h1
      _ = 2 / Real.sqrt lam := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
  have hpart2 : (∑ r ∈ Finset.Icc (M1 + 1) K, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))) ≤
      1 / Real.sqrt lam := by
    by_cases hKM : K ≤ M1
    · have hemp : Finset.Icc (M1 + 1) K = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]; positivity
    · have hM1_eq : M1 = R0 := min_eq_right (by omega)
      have hterm : ∀ r ∈ Finset.Icc (M1 + 1) K,
          Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)) ≤
            (1 / Real.sqrt lam) *
              (Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h))) := by
        intro r hr
        have hr1 : M1 + 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hr_gt : 1 / (lam * h) < (r : ℝ) := by
          have hfl := Nat.lt_floor_add_one (1 / (lam * h))
          have hr_ge : (R0 + 1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : R0 + 1 ≤ r)
          linarith
        have hrh_gt : 1 / lam < (r : ℝ) * h := by
          have := mul_lt_mul_of_pos_right hr_gt hh
          rwa [show 1 / (lam * h) * h = 1 / lam by field_simp [hlam.ne', hh.ne']] at this
        have hinv_sqrt : 1 / Real.sqrt ((r : ℝ) * h) ≤ Real.sqrt lam := by
          have h1 : Real.sqrt (1 / lam) ≤ Real.sqrt ((r : ℝ) * h) := Real.sqrt_le_sqrt hrh_gt.le
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at h1
          have h2 := one_div_le_one_div_of_le (by positivity : 0 < 1 / Real.sqrt lam) h1
          simpa using h2
        have hexp_diff : Real.exp (-(lam * (r : ℝ) * h)) * (lam * h) ≤
            Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h)) := by
          have hadd := Real.add_one_le_exp (lam * h)
          have hmul := mul_le_mul_of_nonneg_left (show lam * h ≤ Real.exp (lam * h) - 1 by linarith)
            (Real.exp_pos (-(lam * (r : ℝ) * h))).le
          have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
          have hprod : Real.exp (-(lam * (r : ℝ) * h)) * (Real.exp (lam * h) - 1) =
              Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h)) := by
            rw [mul_sub, mul_one, ← Real.exp_add, hcast]; congr 2; ring
          rwa [hprod] at hmul
        have hsqrt_lam : Real.sqrt lam / lam = 1 / Real.sqrt lam := by
          have hs : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
          have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
          field_simp [hs, hlam.ne']; linarith
        calc Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))
            = Real.exp (-(lam * (r : ℝ) * h)) * h * (1 / Real.sqrt ((r : ℝ) * h)) := by ring
          _ ≤ Real.exp (-(lam * (r : ℝ) * h)) * h * Real.sqrt lam := by gcongr
          _ = (Real.sqrt lam / lam) * (Real.exp (-(lam * (r : ℝ) * h)) * (lam * h)) := by
              field_simp [hlam.ne']
          _ = (1 / Real.sqrt lam) * (Real.exp (-(lam * (r : ℝ) * h)) * (lam * h)) := by rw [hsqrt_lam]
          _ ≤ (1 / Real.sqrt lam) *
                (Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h))) := by
              gcongr
      have htele : (∑ r ∈ Finset.Icc (M1 + 1) K,
            (Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h)))) =
          Real.exp (-(lam * (M1 : ℝ) * h)) - Real.exp (-(lam * (K : ℝ) * h)) := by
        let g : ℕ → ℝ := fun k => -Real.exp (-(lam * ((M1 + k : ℕ) : ℝ) * h))
        have hbij : ∑ r ∈ Finset.Icc (M1 + 1) K,
              (Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h))) =
            ∑ k ∈ Finset.range (K - M1), (g (k + 1) - g k) := by
          refine Finset.sum_bij (fun r _ => r - (M1 + 1)) ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
          · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_Icc] at hr1 hr2; omega
          · intro k hk; simp only [Finset.mem_range] at hk
            exact ⟨M1 + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro r hr; simp only [Finset.mem_Icc] at hr
            dsimp only [g]
            have h1 : M1 + (r - (M1 + 1) + 1) = r := by omega
            have h2 : M1 + (r - (M1 + 1)) = r - 1 := by omega
            rw [h1, h2]; ring
        rw [hbij, Finset.sum_range_sub g]
        dsimp only [g]
        have h1 : M1 + (K - M1) = K := by omega
        rw [h1, add_zero]; ring
      calc (∑ r ∈ Finset.Icc (M1 + 1) K, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)))
          ≤ ∑ r ∈ Finset.Icc (M1 + 1) K, (1 / Real.sqrt lam) *
              (Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h))) :=
            Finset.sum_le_sum hterm
        _ = (1 / Real.sqrt lam) *
              (Real.exp (-(lam * (M1 : ℝ) * h)) - Real.exp (-(lam * (K : ℝ) * h))) := by
            rw [← Finset.mul_sum, htele]
        _ ≤ (1 / Real.sqrt lam) * 1 := by
            gcongr
            have h1 : Real.exp (-(lam * (M1 : ℝ) * h)) ≤ 1 := by
              rw [Real.exp_le_one_iff]; nlinarith [mul_pos hlam hh, Nat.cast_nonneg (α := ℝ) M1]
            have h2 : 0 < Real.exp (-(lam * (K : ℝ) * h)) := Real.exp_pos _
            linarith
        _ = 1 / Real.sqrt lam := mul_one _
  have hsum3 : 2 / Real.sqrt lam + 1 / Real.sqrt lam = 3 / Real.sqrt lam := by ring
  linarith

-- ### Section 3: Exact Discrete Transition Density and Chapman--Kolmogorov Identity

private def stepVar (a : Coeff) (h : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  h * (a ((j : ℝ) * h) x) ^ 2

private def stepDens (a : Coeff) (h : ℝ) (j : ℕ) (x y : ℝ) : ℝ :=
  gauss (stepVar a h j x) (y - x)

private def transDens (a : Coeff) (h : ℝ) : ℕ → ℕ → ℝ → ℝ → ℝ
  | 0, j, x, y => stepDens a h j x y
  | k + 1, j, x, y => ∫ z : ℝ, stepDens a h j x z * transDens a h k (j + 1) z y

private lemma stepVar_bounds {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x : ℝ) :
    h ≤ stepVar a h j x ∧ stepVar a h j x ≤ M ^ 2 * h := by
  have hmem : (j : ℝ) * h ∈ Icc 0 T := ⟨by positivity, hj⟩
  have ⟨hlo, hhi⟩ := (ha.2 _ hmem).1 x
  unfold stepVar
  have ha1 : 1 ≤ (a ((j : ℝ) * h) x) ^ 2 := by nlinarith
  have haM : (a ((j : ℝ) * h) x) ^ 2 ≤ M ^ 2 := by nlinarith
  constructor <;> nlinarith

private lemma stepVar_pos {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x : ℝ) : 0 < stepVar a h j x :=
  lt_of_lt_of_le hh (stepVar_bounds ha hh hj x).1

private lemma stepDens_nonneg {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x y : ℝ) : 0 ≤ stepDens a h j x y :=
  gauss_nonneg (stepVar_pos ha hh hj x) (y - x)

private lemma stepDens_le {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x y : ℝ) :
    stepDens a h j x y ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ := by
  have hlo := (stepVar_bounds ha hh hj x).1
  calc stepDens a h j x y
      ≤ (Real.sqrt (2 * Real.pi * stepVar a h j x))⁻¹ := gauss_le_inv_sqrt (lt_of_lt_of_le hh hlo) _
    _ ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ := by
        gcongr

private lemma continuous_stepDens {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) :
    Continuous (fun p : ℝ × ℝ => stepDens a h j p.1 p.2) := by
  have ha_cont : Continuous (fun x : ℝ => a ((j : ℝ) * h) x) :=
    ha.1.comp (continuous_const.prodMk continuous_id)
  have hvar_cont : Continuous (fun x : ℝ => stepVar a h j x) := by
    unfold stepVar; fun_prop
  have hvar_pos : ∀ x : ℝ, 0 < stepVar a h j x := stepVar_pos ha hh hj
  unfold stepDens gauss
  have h1 : Continuous (fun p : ℝ × ℝ => (Real.sqrt (2 * Real.pi * stepVar a h j p.1))⁻¹) :=
    (Continuous.sqrt (continuous_const.mul (hvar_cont.comp continuous_fst))).inv₀
      (fun p => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hvar_pos p.1))).ne')
  have h2 : Continuous (fun p : ℝ × ℝ => Real.exp (-((p.2 - p.1) ^ 2) / (2 * stepVar a h j p.1))) :=
    Real.continuous_exp.comp
      ((((continuous_snd.sub continuous_fst).pow 2).neg).div
        (continuous_const.mul (hvar_cont.comp continuous_fst))
        (fun p => (mul_pos (by norm_num) (hvar_pos p.1)).ne'))
  exact h1.mul h2

private lemma integrable_stepDens_right {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x : ℝ) :
    Integrable (fun y : ℝ => stepDens a h j x y) :=
  integrable_gauss (stepVar_pos ha hh hj x) x

private lemma integral_stepDens_right {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x : ℝ) :
    (∫ y : ℝ, stepDens a h j x y) = 1 :=
  integral_gauss (stepVar_pos ha hh hj x) x

private lemma stepDens_le_gauss_max {T M : ℝ} {a : Coeff} (ha : regular T M a) (hM : 1 ≤ M)
    {h : ℝ} (hh : 0 < h) {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x y : ℝ) :
    stepDens a h j x y ≤ M * gauss (M ^ 2 * h) (y - x) := by
  have ⟨hlo, hhi⟩ := stepVar_bounds ha hh hj x
  calc stepDens a h j x y
      ≤ Real.sqrt ((M ^ 2 * h) / stepVar a h j x) * gauss (M ^ 2 * h) (y - x) :=
        gauss_mono_var (lt_of_lt_of_le hh hlo) hhi (y - x)
    _ ≤ M * gauss (M ^ 2 * h) (y - x) := by
        refine mul_le_mul_of_nonneg_right ?_ (gauss_nonneg (by positivity) _)
        have h1 : (M ^ 2 * h) / stepVar a h j x ≤ M ^ 2 := by
          rw [div_le_iff₀ (lt_of_lt_of_le hh hlo)]
          nlinarith
        calc Real.sqrt ((M ^ 2 * h) / stepVar a h j x)
            ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt h1
          _ = M := Real.sqrt_sq (by linarith)

private lemma transDens_props {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h) :
    ∀ (k j : ℕ), ((j + k : ℕ) : ℝ) * h ≤ T →
      (∀ x y, 0 ≤ transDens a h k j x y) ∧
      (∀ x y, transDens a h k j x y ≤ (Real.sqrt (2 * Real.pi * h))⁻¹) ∧
      StronglyMeasurable (fun p : ℝ × ℝ => transDens a h k j p.1 p.2) ∧
      (∀ x, Integrable (fun y : ℝ => transDens a h k j x y)) ∧
      (∀ x, (∫ y : ℝ, transDens a h k j x y) = 1) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have hj' : (j : ℝ) * h ≤ T := by simpa using hj
    refine ⟨stepDens_nonneg ha hh hj', stepDens_le ha hh hj',
      (continuous_stepDens ha hh hj').stronglyMeasurable,
      integrable_stepDens_right ha hh hj', integral_stepDens_right ha hh hj'⟩
  | succ k ih =>
    intro j hj
    have hj0 : (j : ℝ) * h ≤ T := by
      have : (j : ℝ) ≤ ((j + (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right j (k + 1)
      nlinarith
    have hjk : (((j + 1) + k : ℕ) : ℝ) * h ≤ T := by
      have : (j + 1) + k = j + (k + 1) := by omega
      rwa [this]
    obtain ⟨hnn, hle, hsm, hint, hone⟩ := ih (j + 1) hjk
    have hnn' : ∀ x y, 0 ≤ transDens a h (k + 1) j x y := fun x y => by
      unfold transDens
      exact integral_nonneg fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn z y)
    have hle' : ∀ x y, transDens a h (k + 1) j x y ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ := fun x y => by
      unfold transDens
      have hint_z : Integrable (fun z : ℝ => stepDens a h j x z * transDens a h k (j + 1) z y) := by
        refine ((integrable_stepDens_right ha hh hj0 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
        · exact (((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
            (hsm.comp_measurable (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        · refine ae_of_all _ fun z => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn z y))]
          exact mul_le_mul_of_nonneg_left (hle z y) (stepDens_nonneg ha hh hj0 x z)
      calc (∫ z : ℝ, stepDens a h j x z * transDens a h k (j + 1) z y)
          ≤ ∫ z : ℝ, stepDens a h j x z * (Real.sqrt (2 * Real.pi * h))⁻¹ :=
            integral_mono hint_z ((integrable_stepDens_right ha hh hj0 x).mul_const _)
              fun z => mul_le_mul_of_nonneg_left (hle z y) (stepDens_nonneg ha hh hj0 x z)
        _ = (∫ z : ℝ, stepDens a h j x z) * (Real.sqrt (2 * Real.pi * h))⁻¹ := integral_mul_const _ _
        _ = (Real.sqrt (2 * Real.pi * h))⁻¹ := by rw [integral_stepDens_right ha hh hj0 x, one_mul]
    have hsm' : StronglyMeasurable (fun p : ℝ × ℝ => transDens a h (k + 1) j p.1 p.2) := by
      have hjoint : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ =>
          stepDens a h j q.1.1 q.2 * transDens a h k (j + 1) q.2 q.1.2) :=
        ((continuous_stepDens ha hh hj0).stronglyMeasurable.comp_measurable
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (hsm.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      exact hjoint.integral_prod_right
    have hlint : ∀ x, ∫⁻ y : ℝ, ENNReal.ofReal (transDens a h (k + 1) j x y) = 1 := by
      intro x
      have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (stepDens a h j x p.1 * transDens a h k (j + 1) p.1 p.2)) :=
        ENNReal.measurable_ofReal.comp
          ((((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).measurable.comp
            measurable_fst).mul hsm.measurable)
      have hinner : ∀ y : ℝ, ENNReal.ofReal (transDens a h (k + 1) j x y) =
          ∫⁻ z : ℝ, ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z y) := by
        intro y
        simp only [transDens]
        have hint_z : Integrable (fun z : ℝ => stepDens a h j x z * transDens a h k (j + 1) z y) := by
          refine ((integrable_stepDens_right ha hh hj0 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
          · exact (((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
              (hsm.comp_measurable (measurable_id.prodMk measurable_const))).aestronglyMeasurable
          · refine ae_of_all _ fun z => ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn z y))]
            exact mul_le_mul_of_nonneg_left (hle z y) (stepDens_nonneg ha hh hj0 x z)
        exact ofReal_integral_eq_lintegral_ofReal hint_z
          (ae_of_all _ fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn z y))
      simp_rw [hinner]
      rw [lintegral_lintegral_swap (f := fun y z => ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z y))
        (hmeas_prod.comp measurable_swap).aemeasurable]
      have hstep_y : ∀ z : ℝ,
          (∫⁻ y : ℝ, ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z y)) =
          ENNReal.ofReal (stepDens a h j x z) := by
        intro z
        simp_rw [ENNReal.ofReal_mul (stepDens_nonneg ha hh hj0 x z)]
        rw [lintegral_const_mul (f := fun y => ENNReal.ofReal (transDens a h k (j + 1) z y)) _
          (ENNReal.measurable_ofReal.comp (hsm.measurable.comp (measurable_const.prodMk measurable_id)))]
        rw [← ofReal_integral_eq_lintegral_ofReal (hint z) (ae_of_all _ fun y => hnn z y),
          hone z, ENNReal.ofReal_one, mul_one]
      simp_rw [hstep_y]
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_stepDens_right ha hh hj0 x)
        (ae_of_all _ fun z => stepDens_nonneg ha hh hj0 x z),
        integral_stepDens_right ha hh hj0 x, ENNReal.ofReal_one]
    have hint' : ∀ x, Integrable (fun y : ℝ => transDens a h (k + 1) j x y) := fun x => by
      refine ⟨(hsm'.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => hnn' x y), hlint x]
      exact ENNReal.one_lt_top
    have hone' : ∀ x, (∫ y : ℝ, transDens a h (k + 1) j x y) = 1 := fun x => by
      have h1 := ofReal_integral_eq_lintegral_ofReal (hint' x) (ae_of_all _ fun y => hnn' x y)
      rw [hlint x, ← ENNReal.ofReal_one] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (hnn' x)) zero_le_one).mp h1
    exact ⟨hnn', hle', hsm', hint', hone'⟩

private lemma backward_eq_setIntegral_transDens {T M : ℝ} {a : Coeff} (ha : regular T M a)
    {h : ℝ} (hh : 0 < h) :
    ∀ (k j : ℕ), ((j + k : ℕ) : ℝ) * h ≤ T → ∀ x : ℝ,
      backward a h (k + 1) j x = ∫ y in Ioi (0 : ℝ), transDens a h k j x y := by
  intro k
  induction k with
  | zero =>
    intro j hj x
    have hj' : (j : ℝ) * h ≤ T := by simpa using hj
    simp only [backward, transDens]
    have hvar : 0 < h * (a ((j : ℝ) * h) x) ^ 2 := stepVar_pos ha hh hj' x
    rw [integral_gaussianReal_eq hvar]
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : 0 < y <;> simp [Set.indicator, hy, stepDens, stepVar]
  | succ k ih =>
    intro j hj x
    have hj0 : (j : ℝ) * h ≤ T := by
      have : (j : ℝ) ≤ ((j + (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right j (k + 1)
      nlinarith
    have hjk : (((j + 1) + k : ℕ) : ℝ) * h ≤ T := by
      have : (j + 1) + k = j + (k + 1) := by omega
      rwa [this]
    obtain ⟨hnn, hle, hsm, hint, _⟩ := transDens_props ha hh k (j + 1) hjk
    obtain ⟨hnn', _, _, hint', _⟩ := transDens_props ha hh (k + 1) j hj
    have hlhs : backward a h (k + 2) j x =
        ∫ z : ℝ, stepDens a h j x z * (∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y) := by
      change (∫ z : ℝ, backward a h (k + 1) (j + 1) z ∂gaussianReal x (h * (a ((j : ℝ) * h) x) ^ 2).toNNReal) = _
      have hvar : 0 < h * (a ((j : ℝ) * h) x) ^ 2 := stepVar_pos ha hh hj0 x
      rw [integral_gaussianReal_eq hvar]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [ih (j + 1) hjk z]; rfl
    rw [hlhs]
    have h_eq_ofReal : ENNReal.ofReal (∫ z : ℝ, stepDens a h j x z * (∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y)) =
        ENNReal.ofReal (∫ y in Ioi (0 : ℝ), transDens a h (k + 1) j x y) := by
      have hint_lhs : Integrable (fun z : ℝ => stepDens a h j x z * (∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y)) := by
        refine (integrable_stepDens_right ha hh hj0 x).mono' ?_ ?_
        · have hsm_in : StronglyMeasurable (fun z : ℝ => ∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y) :=
            hsm.integral_prod_right
          exact (((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
            hsm_in).aestronglyMeasurable
        · refine ae_of_all _ fun z => ?_
          have h1 : 0 ≤ ∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y :=
            setIntegral_nonneg measurableSet_Ioi fun y _ => hnn z y
          have h2 : (∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y) ≤ 1 := by
            calc (∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y)
                ≤ ∫ y : ℝ, transDens a h k (j + 1) z y :=
                  setIntegral_le_integral (hint z) (ae_of_all _ fun y => hnn z y)
              _ = 1 := (transDens_props ha hh k (j + 1) hjk).2.2.2.2 z
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hj0 x z) h1)]
          simpa using mul_le_mul_of_nonneg_left h2 (stepDens_nonneg ha hh hj0 x z)
      rw [ofReal_integral_eq_lintegral_ofReal hint_lhs
            (ae_of_all _ fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z)
              (setIntegral_nonneg measurableSet_Ioi fun y _ => hnn z y)),
          ofReal_integral_eq_lintegral_ofReal (hint' x).integrableOn
            (ae_of_all _ fun y => hnn' x y)]
      have hinner_lhs : ∀ z : ℝ,
          ENNReal.ofReal (stepDens a h j x z * (∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y)) =
          ∫⁻ y : ℝ in Ioi (0 : ℝ), ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z y) := by
        intro z
        rw [ENNReal.ofReal_mul (stepDens_nonneg ha hh hj0 x z),
          ofReal_integral_eq_lintegral_ofReal (hint z).integrableOn (ae_of_all _ fun y => hnn z y),
          ← lintegral_const_mul (f := fun y => ENNReal.ofReal (transDens a h k (j + 1) z y)) _
            (ENNReal.measurable_ofReal.comp (hsm.measurable.comp (measurable_const.prodMk measurable_id)))]
        refine lintegral_congr fun y => (ENNReal.ofReal_mul (stepDens_nonneg ha hh hj0 x z)).symm
      have hinner_rhs : ∀ y : ℝ,
          ENNReal.ofReal (transDens a h (k + 1) j x y) =
          ∫⁻ z : ℝ, ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z y) := by
        intro y
        simp only [transDens]
        have hint_z : Integrable (fun z : ℝ => stepDens a h j x z * transDens a h k (j + 1) z y) := by
          refine ((integrable_stepDens_right ha hh hj0 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
          · exact (((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
              (hsm.comp_measurable (measurable_id.prodMk measurable_const))).aestronglyMeasurable
          · refine ae_of_all _ fun z => ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn z y))]
            exact mul_le_mul_of_nonneg_left (hle z y) (stepDens_nonneg ha hh hj0 x z)
        exact ofReal_integral_eq_lintegral_ofReal hint_z
          (ae_of_all _ fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn z y))
      simp_rw [hinner_lhs, hinner_rhs]
      have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (stepDens a h j x p.1 * transDens a h k (j + 1) p.1 p.2)) :=
        ENNReal.measurable_ofReal.comp
          ((((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).measurable.comp
            measurable_fst).mul hsm.measurable)
      exact (lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume)
        (f := fun y z => ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z y))
        (hmeas_prod.comp measurable_swap).aemeasurable).symm
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z)
        (setIntegral_nonneg measurableSet_Ioi fun y _ => hnn z y))
      (setIntegral_nonneg measurableSet_Ioi fun y _ => hnn' x y)).mp h_eq_ofReal

private lemma transDens_step_right {T M : ℝ} {a : Coeff} (ha : regular T M a)
    {h : ℝ} (hh : 0 < h) :
    ∀ (k j : ℕ), ((j + k + 1 : ℕ) : ℝ) * h ≤ T → ∀ x y : ℝ,
      transDens a h (k + 1) j x y =
        ∫ u : ℝ, transDens a h k j x u * stepDens a h (j + k + 1) u y := by
  intro k
  induction k with
  | zero =>
    intro j _ x y
    unfold transDens; rfl
  | succ k ih =>
    intro j hj x y
    have hj0 : (j : ℝ) * h ≤ T := by
      have : (j : ℝ) ≤ ((j + (k + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ j + (k + 1) + 1)
      nlinarith
    have hjk1 : (((j + 1) + k + 1 : ℕ) : ℝ) * h ≤ T := by
      have : (j + 1) + k + 1 = j + (k + 1) + 1 := by omega
      rwa [this]
    have hjk0 : (((j + 1) + k : ℕ) : ℝ) * h ≤ T := by
      have : (((j + 1) + k : ℕ) : ℝ) ≤ ((j + (k + 1) + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      nlinarith
    have hlast : ((j + (k + 1) + 1 : ℕ) : ℝ) * h ≤ T := hj
    have hlast' : (((j + 1) + k + 1 : ℕ) : ℝ) * h ≤ T := hjk1
    have hjk_a : ((j + (k + 1) : ℕ) : ℝ) * h ≤ T := by
      have : ((j + (k + 1) : ℕ) : ℝ) ≤ ((j + (k + 1) + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      nlinarith
    obtain ⟨hnn1, hle1, hsm1, hint1, _⟩ := transDens_props ha hh k (j + 1) hjk0
    obtain ⟨hnn2, hle2, hsm2, hint2, _⟩ := transDens_props ha hh (k + 1) j hjk_a
    have hlhs : transDens a h (k + 2) j x y =
        ∫ z : ℝ, stepDens a h j x z * (∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y) := by
      change (∫ z : ℝ, stepDens a h j x z * transDens a h (k + 1) (j + 1) z y) = _
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      have hidx : (j + 1) + k + 1 = j + (k + 1) + 1 := by omega
      rw [ih (j + 1) hjk1 z y, hidx]
    rw [hlhs]
    have h_eq_ofReal : ENNReal.ofReal (∫ z : ℝ, stepDens a h j x z *
            (∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)) =
        ENNReal.ofReal (∫ u : ℝ, transDens a h (k + 1) j x u * stepDens a h (j + (k + 1) + 1) u y) := by
      have hint_u : ∀ z : ℝ, Integrable (fun u : ℝ => transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y) := by
        intro z
        refine ((hint1 z).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
        · exact ((hsm1.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (((continuous_stepDens ha hh hlast).comp (continuous_id.prodMk continuous_const)).stronglyMeasurable)).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnn1 z u) (stepDens_nonneg ha hh hlast u y))]
          exact mul_le_mul_of_nonneg_left (stepDens_le ha hh hlast u y) (hnn1 z u)
      have hint_lhs : Integrable (fun z : ℝ => stepDens a h j x z *
            (∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)) := by
        refine ((integrable_stepDens_right ha hh hj0 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
        · have hsm_in : StronglyMeasurable (fun z : ℝ =>
              ∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y) :=
            (hsm1.mul ((continuous_stepDens ha hh hlast).stronglyMeasurable.comp_measurable
              (measurable_snd.prodMk measurable_const))).integral_prod_right
          exact (((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
            hsm_in).aestronglyMeasurable
        · refine ae_of_all _ fun z => ?_
          have h1 : 0 ≤ ∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y :=
            integral_nonneg fun u => mul_nonneg (hnn1 z u) (stepDens_nonneg ha hh hlast u y)
          have h2 : (∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y) ≤
              (Real.sqrt (2 * Real.pi * h))⁻¹ := by
            calc _ ≤ ∫ u : ℝ, transDens a h k (j + 1) z u * (Real.sqrt (2 * Real.pi * h))⁻¹ :=
                  integral_mono (hint_u z) ((hint1 z).mul_const _)
                    fun u => mul_le_mul_of_nonneg_left (stepDens_le ha hh hlast u y) (hnn1 z u)
              _ = (Real.sqrt (2 * Real.pi * h))⁻¹ := by
                  rw [integral_mul_const, (transDens_props ha hh k (j + 1) hjk0).2.2.2.2 z, one_mul]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hj0 x z) h1)]
          exact mul_le_mul_of_nonneg_left h2 (stepDens_nonneg ha hh hj0 x z)
      have hint_rhs : Integrable (fun u : ℝ => transDens a h (k + 1) j x u * stepDens a h (j + (k + 1) + 1) u y) := by
        refine ((hint2 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
        · exact ((hsm2.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (((continuous_stepDens ha hh hlast).comp (continuous_id.prodMk continuous_const)).stronglyMeasurable)).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnn2 x u) (stepDens_nonneg ha hh hlast u y))]
          exact mul_le_mul_of_nonneg_left (stepDens_le ha hh hlast u y) (hnn2 x u)
      rw [ofReal_integral_eq_lintegral_ofReal hint_lhs
            (ae_of_all _ fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z)
              (integral_nonneg fun u => mul_nonneg (hnn1 z u) (stepDens_nonneg ha hh hlast u y))),
          ofReal_integral_eq_lintegral_ofReal hint_rhs
            (ae_of_all _ fun u => mul_nonneg (hnn2 x u) (stepDens_nonneg ha hh hlast u y))]
      have hinner_lhs : ∀ z : ℝ,
          ENNReal.ofReal (stepDens a h j x z *
            (∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)) =
          ∫⁻ u : ℝ, ENNReal.ofReal (stepDens a h j x z * (transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)) := by
        intro z
        rw [ENNReal.ofReal_mul (stepDens_nonneg ha hh hj0 x z),
          ofReal_integral_eq_lintegral_ofReal (hint_u z)
            (ae_of_all _ fun u => mul_nonneg (hnn1 z u) (stepDens_nonneg ha hh hlast u y)),
          ← lintegral_const_mul (f := fun u => ENNReal.ofReal (transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)) _
            (ENNReal.measurable_ofReal.comp
              ((hsm1.measurable.comp (measurable_const.prodMk measurable_id)).mul
                (((continuous_stepDens ha hh hlast).comp (continuous_id.prodMk continuous_const)).measurable)))]
        refine lintegral_congr fun u => (ENNReal.ofReal_mul (stepDens_nonneg ha hh hj0 x z)).symm
      have hinner_rhs : ∀ u : ℝ,
          ENNReal.ofReal (transDens a h (k + 1) j x u * stepDens a h (j + (k + 1) + 1) u y) =
          ∫⁻ z : ℝ, ENNReal.ofReal (stepDens a h j x z * (transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)) := by
        intro u
        have hint_z : Integrable (fun z : ℝ => stepDens a h j x z * transDens a h k (j + 1) z u) := by
          refine ((integrable_stepDens_right ha hh hj0 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
          · exact (((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
              (hsm1.comp_measurable (measurable_id.prodMk measurable_const))).aestronglyMeasurable
          · refine ae_of_all _ fun z => ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn1 z u))]
            exact mul_le_mul_of_nonneg_left (hle1 z u) (stepDens_nonneg ha hh hj0 x z)
        simp only [transDens]
        rw [ENNReal.ofReal_mul (integral_nonneg fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn1 z u)),
          ofReal_integral_eq_lintegral_ofReal hint_z
            (ae_of_all _ fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn1 z u)),
          ← lintegral_mul_const (f := fun z => ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z u)) _
            (ENNReal.measurable_ofReal.comp
              ((((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).measurable).mul
                (hsm1.measurable.comp (measurable_id.prodMk measurable_const))))]
        refine lintegral_congr fun z => ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn1 z u)), mul_assoc]
      simp_rw [hinner_lhs, hinner_rhs]
      have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (stepDens a h j x p.1 * (transDens a h k (j + 1) p.1 p.2 * stepDens a h (j + (k + 1) + 1) p.2 y))) :=
        ENNReal.measurable_ofReal.comp
          (((((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).measurable.comp
            measurable_fst)).mul
            (hsm1.measurable.mul
              (((continuous_stepDens ha hh hlast).comp (continuous_id.prodMk continuous_const)).measurable.comp
                measurable_snd)))
      exact (lintegral_lintegral_swap
        (f := fun u z => ENNReal.ofReal (stepDens a h j x z * (transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)))
        (hmeas_prod.comp measurable_swap).aemeasurable).symm
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z)
        (integral_nonneg fun u => mul_nonneg (hnn1 z u) (stepDens_nonneg ha hh hlast u y)))
      (integral_nonneg fun u => mul_nonneg (hnn2 x u) (stepDens_nonneg ha hh hlast u y))).mp h_eq_ofReal

-- ### Section 4: Frozen Kernel, Parametrix Kernel, and Exact Telescoping Identity

private def frozenVar (a : Coeff) (h : ℝ) (k j : ℕ) (y : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (k + 1), stepVar a h (j + r) y

private def frozenDens (a : Coeff) (h : ℝ) (k j : ℕ) (x y : ℝ) : ℝ :=
  gauss (frozenVar a h k j y) (y - x)

private def paramVar (a : Coeff) (h : ℝ) (k m : ℕ) (u y : ℝ) : ℝ :=
  stepVar a h m u + ∑ r ∈ Finset.range k, stepVar a h (m + 1 + r) y

private def paramKernel (a : Coeff) (h : ℝ) (k m : ℕ) (u y : ℝ) : ℝ :=
  gauss (paramVar a h k m u y) (y - u) - frozenDens a h k m u y

private lemma frozenVar_succ (a : Coeff) (h : ℝ) (k j : ℕ) (y : ℝ) :
    frozenVar a h (k + 1) j y = stepVar a h j y + frozenVar a h k (j + 1) y := by
  unfold frozenVar
  rw [Finset.sum_range_succ']
  simp only [add_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have : j + (r + 1) = j + 1 + r := by omega
  rw [this]

private lemma paramVar_succ (a : Coeff) (h : ℝ) (k m : ℕ) (u y : ℝ) :
    paramVar a h (k + 1) m u y = stepVar a h m u + frozenVar a h k (m + 1) y := by
  rfl

private lemma paramVar_zero (a : Coeff) (h : ℝ) (m : ℕ) (u y : ℝ) :
    paramVar a h 0 m u y = stepVar a h m u := by
  unfold paramVar; simp

private lemma frozenVar_bounds {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {k j : ℕ} (hjk : ((j + k : ℕ) : ℝ) * h ≤ T) (y : ℝ) :
    ((k + 1 : ℕ) : ℝ) * h ≤ frozenVar a h k j y ∧
      frozenVar a h k j y ≤ M ^ 2 * (((k + 1 : ℕ) : ℝ) * h) := by
  unfold frozenVar
  have hterm : ∀ r ∈ Finset.range (k + 1), h ≤ stepVar a h (j + r) y ∧ stepVar a h (j + r) y ≤ M ^ 2 * h := by
    intro r hr
    have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hjr : ((j + r : ℕ) : ℝ) * h ≤ T := by
      have : ((j + r : ℕ) : ℝ) ≤ ((j + k : ℕ) : ℝ) := by exact_mod_cast (by omega : j + r ≤ j + k)
      nlinarith
    exact stepVar_bounds ha hh hjr y
  constructor
  · calc ((k + 1 : ℕ) : ℝ) * h = ∑ _r ∈ Finset.range (k + 1), h := by simp
      _ ≤ ∑ r ∈ Finset.range (k + 1), stepVar a h (j + r) y := Finset.sum_le_sum fun r hr => (hterm r hr).1
  · calc ∑ r ∈ Finset.range (k + 1), stepVar a h (j + r) y
        ≤ ∑ _r ∈ Finset.range (k + 1), M ^ 2 * h := Finset.sum_le_sum fun r hr => (hterm r hr).2
      _ = M ^ 2 * (((k + 1 : ℕ) : ℝ) * h) := by simp; ring

private lemma paramVar_bounds {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {k m : ℕ} (hmk : ((m + k : ℕ) : ℝ) * h ≤ T) (u y : ℝ) :
    ((k + 1 : ℕ) : ℝ) * h ≤ paramVar a h k m u y ∧
      paramVar a h k m u y ≤ M ^ 2 * (((k + 1 : ℕ) : ℝ) * h) := by
  have hm0 : (m : ℝ) * h ≤ T := by
    have : (m : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m k
    nlinarith
  have ⟨h1, h2⟩ := stepVar_bounds ha hh hm0 u
  cases k with
  | zero =>
    rw [paramVar_zero]; simpa using And.intro h1 h2
  | succ k =>
    rw [paramVar_succ]
    have hmk' : (((m + 1) + k : ℕ) : ℝ) * h ≤ T := by
      have : (m + 1) + k = m + (k + 1) := by omega
      rwa [this]
    have ⟨h3, h4⟩ := frozenVar_bounds ha hh hmk' y
    push_cast at h3 h4 ⊢
    constructor <;> linarith

private lemma continuous_paramGauss {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {k m : ℕ} (hmk : ((m + k : ℕ) : ℝ) * h ≤ T) (y : ℝ) :
    Continuous (fun u : ℝ => gauss (paramVar a h k m u y) (y - u)) := by
  have hcont_pv : Continuous (fun u : ℝ => paramVar a h k m u y) := by
    unfold paramVar stepVar
    have ha_c : Continuous (fun u : ℝ => a ((m : ℝ) * h) u) :=
      ha.1.comp (continuous_const.prodMk continuous_id)
    fun_prop
  have hpv_pos : ∀ u : ℝ, 0 < paramVar a h k m u y := fun u =>
    lt_of_lt_of_le (by positivity) (paramVar_bounds ha hh hmk u y).1
  unfold gauss
  exact ((Continuous.sqrt (continuous_const.mul hcont_pv)).inv₀
    (fun u => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hpv_pos u))).ne')).mul
    (Real.continuous_exp.comp
      ((((continuous_const.sub continuous_id).pow 2).neg).div
        (continuous_const.mul hcont_pv)
        (fun u => (mul_pos (by norm_num) (hpv_pos u)).ne')))

private lemma continuous_paramKernel {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {k m : ℕ} (hmk : ((m + k : ℕ) : ℝ) * h ≤ T) (y : ℝ) :
    Continuous (fun u : ℝ => paramKernel a h k m u y) := by
  unfold paramKernel
  refine (continuous_paramGauss ha hh hmk y).sub ?_
  unfold frozenDens gauss; fun_prop

private lemma stepDens_conv_frozenDens {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {k m : ℕ} (hmk : ((m + (k + 1) : ℕ) : ℝ) * h ≤ T) (u y : ℝ) :
    (∫ z : ℝ, stepDens a h m u z * frozenDens a h k (m + 1) z y) =
      gauss (paramVar a h (k + 1) m u y) (y - u) := by
  have hm0 : (m : ℝ) * h ≤ T := by
    have : (m : ℝ) ≤ ((m + (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m (k + 1)
    nlinarith
  have hmk' : (((m + 1) + k : ℕ) : ℝ) * h ≤ T := by
    have : (m + 1) + k = m + (k + 1) := by omega
    rwa [this]
  have hv1 : 0 < stepVar a h m u := stepVar_pos ha hh hm0 u
  have hv2 : 0 < frozenVar a h k (m + 1) y :=
    lt_of_lt_of_le (by positivity) (frozenVar_bounds ha hh hmk' y).1
  rw [paramVar_succ]
  exact gauss_conv hv1 hv2 u y

private lemma transDens_parametrix {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {k j : ℕ} (hjk : ((j + k : ℕ) : ℝ) * h ≤ T) (x y : ℝ) :
    transDens a h k j x y =
      frozenDens a h k j x y + paramKernel a h k j x y +
        ∑ d ∈ Finset.range k,
          ∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y := by
  cases k with
  | zero =>
    simp [transDens, paramKernel, paramVar_zero, stepDens]
  | succ k =>
    let F : ℕ → ℝ := fun m =>
      if hm : m = 0 then frozenDens a h (k + 1) j x y
      else if hm' : m ≤ k + 1 then
        ∫ u : ℝ, transDens a h (m - 1) j x u * frozenDens a h (k + 1 - m) (j + m) u y
      else transDens a h (k + 1) j x y
    have hF0 : F 0 = frozenDens a h (k + 1) j x y := by simp [F]
    have hFk2 : F (k + 2) = transDens a h (k + 1) j x y := by simp [F]
    have hF1 : F 1 = gauss (paramVar a h (k + 1) j x y) (y - x) := by
      have : F 1 = ∫ u : ℝ, stepDens a h j x u * frozenDens a h k (j + 1) u y := by
        simp [F, transDens]
      rw [this, stepDens_conv_frozenDens ha hh hjk x y]
    have hdiff0 : F 1 - F 0 = paramKernel a h (k + 1) j x y := by
      rw [hF1, hF0]; rfl
    have hdiff_d : ∀ d ∈ Finset.range (k + 1),
        F (d + 2) - F (d + 1) =
          ∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - d) (j + d + 1) u y := by
      intro d hd
      have hdl : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hdj : ((j + d : ℕ) : ℝ) * h ≤ T := by
        have : ((j + d : ℕ) : ℝ) ≤ ((j + (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : j + d ≤ j + (k + 1))
        nlinarith
      have hrem : (((j + d + 1) + (k - d) : ℕ) : ℝ) * h ≤ T := by
        have : (j + d + 1) + (k - d) = j + (k + 1) := by omega
        rwa [this]
      obtain ⟨hnnd, hled, hsmd, hintd, _⟩ := transDens_props ha hh d j hdj
      have hF_d1 : F (d + 1) =
          ∫ u : ℝ, transDens a h d j x u * frozenDens a h (k - d) (j + d + 1) u y := by
        have h1 : d + 1 ≠ 0 := by omega
        have h2 : d + 1 ≤ k + 1 := by omega
        have h3 : k + 1 - (d + 1) = k - d := by omega
        have h4 : j + (d + 1) = j + d + 1 := by omega
        simp only [F, dif_neg h1, dif_pos h2, Nat.add_sub_cancel, h3, h4]
      have hF_d2 : F (d + 2) =
          ∫ u : ℝ, transDens a h d j x u * gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u) := by
        by_cases hdk : d = k
        · subst hdk
          have hnot : ¬ (d + 2 ≤ d + 1) := by omega
          have hne0 : d + 2 ≠ 0 := by omega
          simp only [F, dif_neg hne0, dif_neg hnot, Nat.sub_self, paramVar_zero]
          exact transDens_step_right ha hh d j hjk x y
        · have hle2 : d + 2 ≤ k + 1 := by omega
          have hne0 : d + 2 ≠ 0 := by omega
          have h3 : k + 1 - (d + 2) = k - d - 1 := by omega
          have h4 : j + (d + 2) = j + d + 2 := by omega
          have hkd_pos : k - d = (k - d - 1) + 1 := by omega
          have hF_eq : F (d + 2) =
              ∫ z : ℝ, transDens a h (d + 1) j x z * frozenDens a h (k - d - 1) (j + d + 2) z y := by
            simp only [F, dif_neg hne0, dif_pos hle2, show d + 2 - 1 = d + 1 by omega, h3, h4]
          rw [hF_eq]
          have hdj1 : ((j + d + 1 : ℕ) : ℝ) * h ≤ T := by
            have : ((j + d + 1 : ℕ) : ℝ) ≤ ((j + (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : j + d + 1 ≤ j + (k + 1))
            nlinarith
          have hstep_pos : (((j + d + 1) + (k - d - 1 + 1) : ℕ) : ℝ) * h ≤ T := by
            have : (j + d + 1) + (k - d - 1 + 1) = j + (k + 1) := by omega
            rwa [this]
          have hfr_pos : 0 < frozenVar a h (k - d - 1) (j + d + 2) y := by
            have hidx : (((j + d + 2) + (k - d - 1) : ℕ) : ℝ) * h ≤ T := by
              have : (j + d + 2) + (k - d - 1) = j + (k + 1) := by omega
              rwa [this]
            exact lt_of_lt_of_le (by positivity) (frozenVar_bounds ha hh hidx y).1
          have hfr_le : ∀ z : ℝ, frozenDens a h (k - d - 1) (j + d + 2) z y ≤
              (Real.sqrt (2 * Real.pi * h))⁻¹ := fun z => by
            have hidx : (((j + d + 2) + (k - d - 1) : ℕ) : ℝ) * h ≤ T := by
              have : (j + d + 2) + (k - d - 1) = j + (k + 1) := by omega
              rwa [this]
            have hv_lo : h ≤ frozenVar a h (k - d - 1) (j + d + 2) y := by
              have := (frozenVar_bounds ha hh hidx y).1
              have h1 : (1 : ℝ) ≤ ((k - d - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - d - 1 + 1)
              nlinarith
            calc frozenDens a h (k - d - 1) (j + d + 2) z y
                ≤ (Real.sqrt (2 * Real.pi * frozenVar a h (k - d - 1) (j + d + 2) y))⁻¹ :=
                  gauss_le_inv_sqrt hfr_pos _
              _ ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ := by gcongr
          have hfr_cont : Continuous (fun z : ℝ => frozenDens a h (k - d - 1) (j + d + 2) z y) := by
            unfold frozenDens gauss; fun_prop
          have hconv_u : ∀ u : ℝ,
              (∫ z : ℝ, stepDens a h (j + d + 1) u z * frozenDens a h (k - d - 1) (j + d + 2) z y) =
              gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u) := by
            intro u
            rw [hkd_pos]
            exact stepDens_conv_frozenDens ha hh hstep_pos u y
          have h_eq_ofReal :
              ENNReal.ofReal (∫ z : ℝ, transDens a h (d + 1) j x z * frozenDens a h (k - d - 1) (j + d + 2) z y) =
              ENNReal.ofReal (∫ u : ℝ, transDens a h d j x u * gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u)) := by
            obtain ⟨hnnd1, _, hsmd1, hintd1, _⟩ := transDens_props ha hh (d + 1) j hdj1
            have hint_L : Integrable (fun z : ℝ => transDens a h (d + 1) j x z * frozenDens a h (k - d - 1) (j + d + 2) z y) := by
              refine ((hintd1 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
              · exact ((hsmd1.comp_measurable (measurable_const.prodMk measurable_id)).mul
                  hfr_cont.stronglyMeasurable).aestronglyMeasurable
              · refine ae_of_all _ fun z => ?_
                have hfr_nn : 0 ≤ frozenDens a h (k - d - 1) (j + d + 2) z y := gauss_nonneg hfr_pos _
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnnd1 x z) hfr_nn)]
                exact mul_le_mul_of_nonneg_left (hfr_le z) (hnnd1 x z)
            have hint_R : Integrable (fun u : ℝ => transDens a h d j x u * gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u)) := by
              refine ((hintd x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
              · exact ((hsmd.comp_measurable (measurable_const.prodMk measurable_id)).mul
                  (continuous_paramGauss ha hh hrem y).stronglyMeasurable).aestronglyMeasurable
              · refine ae_of_all _ fun u => ?_
                have hpv_lo : h ≤ paramVar a h (k - d) (j + d + 1) u y := by
                  have := (paramVar_bounds ha hh hrem u y).1
                  have h1 : (1 : ℝ) ≤ ((k - d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - d + 1)
                  nlinarith
                have hgle : gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u) ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ :=
                  le_trans (gauss_le_inv_sqrt (lt_of_lt_of_le hh hpv_lo) _) (by gcongr)
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnnd x u) (gauss_nonneg (lt_of_lt_of_le hh hpv_lo) _))]
                exact mul_le_mul_of_nonneg_left hgle (hnnd x u)
            rw [ofReal_integral_eq_lintegral_ofReal hint_L
                  (ae_of_all _ fun z => mul_nonneg (hnnd1 x z) (gauss_nonneg hfr_pos _)),
                ofReal_integral_eq_lintegral_ofReal hint_R
                  (ae_of_all _ fun u => mul_nonneg (hnnd x u)
                    (gauss_nonneg (lt_of_lt_of_le (by positivity) (paramVar_bounds ha hh hrem u y).1) _))]
            have hL_in : ∀ z : ℝ,
                ENNReal.ofReal (transDens a h (d + 1) j x z * frozenDens a h (k - d - 1) (j + d + 2) z y) =
                ∫⁻ u : ℝ, ENNReal.ofReal (transDens a h d j x u *
                  (stepDens a h (j + d + 1) u z * frozenDens a h (k - d - 1) (j + d + 2) z y)) := by
              intro z
              rw [transDens_step_right ha hh d j hdj1 x z]
              have hint_u : Integrable (fun u : ℝ => transDens a h d j x u * stepDens a h (j + d + 1) u z) := by
                refine ((hintd x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
                · exact ((hsmd.comp_measurable (measurable_const.prodMk measurable_id)).mul
                    (((continuous_stepDens ha hh hdj1).comp (continuous_id.prodMk continuous_const)).stronglyMeasurable)).aestronglyMeasurable
                · refine ae_of_all _ fun u => ?_
                  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnnd x u) (stepDens_nonneg ha hh hdj1 u z))]
                  exact mul_le_mul_of_nonneg_left (stepDens_le ha hh hdj1 u z) (hnnd x u)
              rw [ENNReal.ofReal_mul (integral_nonneg fun u => mul_nonneg (hnnd x u) (stepDens_nonneg ha hh hdj1 u z)),
                ofReal_integral_eq_lintegral_ofReal hint_u
                  (ae_of_all _ fun u => mul_nonneg (hnnd x u) (stepDens_nonneg ha hh hdj1 u z)),
                ← lintegral_mul_const (f := fun u => ENNReal.ofReal (transDens a h d j x u * stepDens a h (j + d + 1) u z)) _
                  (ENNReal.measurable_ofReal.comp
                    ((hsmd.measurable.comp (measurable_const.prodMk measurable_id)).mul
                      (((continuous_stepDens ha hh hdj1).comp (continuous_id.prodMk continuous_const)).measurable)))]
              refine lintegral_congr fun u => ?_
              rw [← ENNReal.ofReal_mul (mul_nonneg (hnnd x u) (stepDens_nonneg ha hh hdj1 u z)), mul_assoc]
            have hR_in : ∀ u : ℝ,
                ENNReal.ofReal (transDens a h d j x u * gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u)) =
                ∫⁻ z : ℝ, ENNReal.ofReal (transDens a h d j x u *
                  (stepDens a h (j + d + 1) u z * frozenDens a h (k - d - 1) (j + d + 2) z y)) := by
              intro u
              rw [← hconv_u u]
              have hint_z : Integrable (fun z : ℝ => stepDens a h (j + d + 1) u z * frozenDens a h (k - d - 1) (j + d + 2) z y) := by
                refine ((integrable_stepDens_right ha hh hdj1 u).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
                · exact (((continuous_stepDens ha hh hdj1).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
                    hfr_cont.stronglyMeasurable).aestronglyMeasurable
                · refine ae_of_all _ fun z => ?_
                  have hfr_nn : 0 ≤ frozenDens a h (k - d - 1) (j + d + 2) z y := gauss_nonneg hfr_pos _
                  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hdj1 u z) hfr_nn)]
                  exact mul_le_mul_of_nonneg_left (hfr_le z) (stepDens_nonneg ha hh hdj1 u z)
              rw [ENNReal.ofReal_mul (hnnd x u),
                ofReal_integral_eq_lintegral_ofReal hint_z
                  (ae_of_all _ fun z => mul_nonneg (stepDens_nonneg ha hh hdj1 u z) (gauss_nonneg hfr_pos _)),
                ← lintegral_const_mul (f := fun z => ENNReal.ofReal (stepDens a h (j + d + 1) u z * frozenDens a h (k - d - 1) (j + d + 2) z y)) _
                  (ENNReal.measurable_ofReal.comp
                    ((((continuous_stepDens ha hh hdj1).comp (continuous_const.prodMk continuous_id)).measurable).mul
                      hfr_cont.measurable))]
              refine lintegral_congr fun z => (ENNReal.ofReal_mul (hnnd x u)).symm
            simp_rw [hL_in, hR_in]
            have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
                ENNReal.ofReal (transDens a h d j x p.1 *
                  (stepDens a h (j + d + 1) p.1 p.2 * frozenDens a h (k - d - 1) (j + d + 2) p.2 y))) :=
              ENNReal.measurable_ofReal.comp
                ((hsmd.measurable.comp (measurable_const.prodMk measurable_fst)).mul
                  ((continuous_stepDens ha hh hdj1).measurable.mul
                    (hfr_cont.measurable.comp measurable_snd)))
            exact (lintegral_lintegral_swap
              (f := fun u z => ENNReal.ofReal (transDens a h d j x u *
                (stepDens a h (j + d + 1) u z * frozenDens a h (k - d - 1) (j + d + 2) z y)))
              hmeas_prod.aemeasurable).symm
          exact (ENNReal.ofReal_eq_ofReal_iff
            (integral_nonneg fun z => mul_nonneg ((transDens_props ha hh (d + 1) j hdj1).1 x z) (gauss_nonneg hfr_pos _))
            (integral_nonneg fun u => mul_nonneg (hnnd x u)
              (gauss_nonneg (lt_of_lt_of_le (by positivity) (paramVar_bounds ha hh hrem u y).1) _))).mp h_eq_ofReal
      rw [hF_d2, hF_d1]
      have hint_pv : Integrable (fun u : ℝ => transDens a h d j x u * gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u)) := by
        refine ((hintd x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
        · exact ((hsmd.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (continuous_paramGauss ha hh hrem y).stronglyMeasurable).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          have hpv_lo : h ≤ paramVar a h (k - d) (j + d + 1) u y := by
            have := (paramVar_bounds ha hh hrem u y).1
            have h1 : (1 : ℝ) ≤ ((k - d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - d + 1)
            nlinarith
          have hgle : gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u) ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ :=
            le_trans (gauss_le_inv_sqrt (lt_of_lt_of_le hh hpv_lo) _) (by gcongr)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnnd x u) (gauss_nonneg (lt_of_lt_of_le hh hpv_lo) _))]
          exact mul_le_mul_of_nonneg_left hgle (hnnd x u)
      have hint_fv : Integrable (fun u : ℝ => transDens a h d j x u * frozenDens a h (k - d) (j + d + 1) u y) := by
        have hfv_lo : h ≤ frozenVar a h (k - d) (j + d + 1) y := by
          have := (frozenVar_bounds ha hh hrem y).1
          have h1 : (1 : ℝ) ≤ ((k - d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - d + 1)
          nlinarith
        have hfv_pos : 0 < frozenVar a h (k - d) (j + d + 1) y := lt_of_lt_of_le hh hfv_lo
        refine ((hintd x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
        · exact ((hsmd.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (by unfold frozenDens gauss; fun_prop : Continuous (fun u : ℝ => frozenDens a h (k - d) (j + d + 1) u y)).stronglyMeasurable).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          have hgle : frozenDens a h (k - d) (j + d + 1) u y ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ :=
            le_trans (gauss_le_inv_sqrt hfv_pos _) (by gcongr)
          have hfr_nn : 0 ≤ frozenDens a h (k - d) (j + d + 1) u y := gauss_nonneg hfv_pos _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnnd x u) hfr_nn)]
          exact mul_le_mul_of_nonneg_left hgle (hnnd x u)
      rw [← integral_sub hint_pv hint_fv]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      unfold paramKernel; ring
    have htele : F (k + 2) - F 0 = (F 1 - F 0) + ∑ d ∈ Finset.range (k + 1), (F (d + 2) - F (d + 1)) := by
      have h1 := Finset.sum_range_sub (fun d => F (d + 1)) (k + 1)
      linarith
    have hsum_eq : ∑ d ∈ Finset.range (k + 1), (F (d + 2) - F (d + 1)) =
        ∑ d ∈ Finset.range (k + 1),
          ∫ u : ℝ, transDens a h d j x u * paramKernel a h (k + 1 - 1 - d) (j + d + 1) u y :=
      Finset.sum_congr rfl fun d hd => by
        simpa [Nat.add_sub_cancel] using hdiff_d d hd
    rw [hdiff0, hF0, hFk2, hsum_eq] at htele
    linarith

-- ### Section 5: Pointwise Bounds on Frozen Kernels, Parametrix Kernels, and Differences

private lemma frozenDens_le {T M : ℝ} {a : Coeff} (ha : regular T M a) (hM : 1 ≤ M)
    {h : ℝ} (hh : 0 < h) {k j : ℕ} (hjk : ((j + k : ℕ) : ℝ) * h ≤ T) (x y : ℝ) :
    frozenDens a h k j x y ≤ 2 * M * gauss (4 * M ^ 2 * (((k + 1 : ℕ) : ℝ) * h)) (y - x) := by
  let τ : ℝ := ((k + 1 : ℕ) : ℝ) * h
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have ⟨hlo, hhi⟩ := frozenVar_bounds ha hh hjk y
  have hle_c0 : frozenVar a h k j y ≤ 4 * M ^ 2 * τ := by
    have : M ^ 2 * τ ≤ 4 * M ^ 2 * τ := by nlinarith
    exact le_trans hhi this
  calc frozenDens a h k j x y
      ≤ Real.sqrt ((4 * M ^ 2 * τ) / frozenVar a h k j y) * gauss (4 * M ^ 2 * τ) (y - x) :=
        gauss_mono_var (lt_of_lt_of_le hτ hlo) hle_c0 (y - x)
    _ ≤ 2 * M * gauss (4 * M ^ 2 * τ) (y - x) := by
        refine mul_le_mul_of_nonneg_right ?_ (gauss_nonneg (by positivity) _)
        have h1 : (4 * M ^ 2 * τ) / frozenVar a h k j y ≤ (2 * M) ^ 2 := by
          rw [div_le_iff₀ (lt_of_lt_of_le hτ hlo)]
          nlinarith
        calc Real.sqrt ((4 * M ^ 2 * τ) / frozenVar a h k j y)
            ≤ Real.sqrt ((2 * M) ^ 2) := Real.sqrt_le_sqrt h1
          _ = 2 * M := Real.sqrt_sq (by linarith)

private lemma abs_frozenDens_sub_le {T M L : ℝ} {a b : Coeff} (ha : regular T M a) (hb : regular T M b)
    (hM : 1 ≤ M) (hL : 0 ≤ L) (hab : close T L a b)
    {h : ℝ} (hh : 0 < h) {k j : ℕ} (hjk : ((j + k : ℕ) : ℝ) * h ≤ T) (x y : ℝ) :
    |frozenDens a h k j x y - frozenDens b h k j x y| ≤
      9 * M ^ 2 * L * gauss (4 * M ^ 2 * (((k + 1 : ℕ) : ℝ) * h)) (y - x) := by
  let τ : ℝ := ((k + 1 : ℕ) : ℝ) * h
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hVa := frozenVar_bounds ha hh hjk y
  have hVb := frozenVar_bounds hb hh hjk y
  have hVdiff : |frozenVar a h k j y - frozenVar b h k j y| ≤ 2 * M * L * τ := by
    unfold frozenVar
    rw [← Finset.sum_sub_distrib]
    calc |∑ r ∈ Finset.range (k + 1), (stepVar a h (j + r) y - stepVar b h (j + r) y)|
        ≤ ∑ r ∈ Finset.range (k + 1), |stepVar a h (j + r) y - stepVar b h (j + r) y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range (k + 1), (2 * M * L * h) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hmem : ((j + r : ℕ) : ℝ) * h ∈ Icc 0 T := by
            constructor
            · positivity
            · have : ((j + r : ℕ) : ℝ) ≤ ((j + k : ℕ) : ℝ) := by exact_mod_cast (by omega : j + r ≤ j + k)
              nlinarith
          have ha_bd := (ha.2 _ hmem).1 y
          have hb_bd := (hb.2 _ hmem).1 y
          have hcl := (hab _ hmem).1 y
          unfold stepVar
          rw [show h * a (((j + r : ℕ) : ℝ) * h) y ^ 2 - h * b (((j + r : ℕ) : ℝ) * h) y ^ 2 =
              h * (a (((j + r : ℕ) : ℝ) * h) y + b (((j + r : ℕ) : ℝ) * h) y) *
                (a (((j + r : ℕ) : ℝ) * h) y - b (((j + r : ℕ) : ℝ) * h) y) by ring]
          rw [abs_mul, abs_mul, abs_of_pos hh, abs_of_nonneg (by linarith)]
          calc h * (a (((j + r : ℕ) : ℝ) * h) y + b (((j + r : ℕ) : ℝ) * h) y) *
                |a (((j + r : ℕ) : ℝ) * h) y - b (((j + r : ℕ) : ℝ) * h) y|
              ≤ h * (2 * M) * L := by gcongr; linarith
            _ = 2 * M * L * h := by ring
      _ = 2 * M * L * τ := by dsimp [τ]; simp; ring
  have hsqrt_M : Real.sqrt ((M ^ 2 * τ) / τ) = M := by
    rw [mul_div_cancel_right₀ _ hτ.ne', Real.sqrt_sq (by linarith)]
  have hg_mono : gauss (2 * (M ^ 2 * τ)) (y - x) ≤ Real.sqrt 2 * gauss (4 * M ^ 2 * τ) (y - x) := by
    have h1 := gauss_mono_var (by positivity : 0 < 2 * (M ^ 2 * τ))
      (show 2 * (M ^ 2 * τ) ≤ 4 * M ^ 2 * τ by nlinarith) (y - x)
    have hdiv : (4 * M ^ 2 * τ) / (2 * (M ^ 2 * τ)) = 2 := by
      have hne : M ^ 2 * τ ≠ 0 := by positivity
      field_simp [hne]; ring
    rwa [hdiv] at h1
  have h6sqrt2 : 6 * Real.sqrt 2 ≤ 9 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hg_nn : 0 ≤ gauss (4 * M ^ 2 * τ) (y - x) := gauss_nonneg (by positivity) _
  calc |frozenDens a h k j x y - frozenDens b h k j x y|
      ≤ ((3 / τ) * Real.sqrt ((M ^ 2 * τ) / τ) * gauss (2 * (M ^ 2 * τ)) (y - x)) *
          |frozenVar a h k j y - frozenVar b h k j y| :=
        abs_gauss_sub_le hτ hVa hVb (y - x)
    _ ≤ ((3 / τ) * M * (Real.sqrt 2 * gauss (4 * M ^ 2 * τ) (y - x))) * (2 * M * L * τ) := by
        rw [hsqrt_M]
        have h2nn : 0 ≤ gauss (2 * (M ^ 2 * τ)) (y - x) := gauss_nonneg (by positivity) _
        gcongr
    _ = (6 * Real.sqrt 2) * M ^ 2 * L * gauss (4 * M ^ 2 * τ) (y - x) := by
        field_simp [hτ.ne']; ring
    _ ≤ 9 * M ^ 2 * L * gauss (4 * M ^ 2 * τ) (y - x) := by
        gcongr

private lemma abs_paramKernel_le {T M : ℝ} {a : Coeff} (ha : regular T M a) (hM : 1 ≤ M)
    {h : ℝ} (hh : 0 < h) {k m : ℕ} (hmk : ((m + k : ℕ) : ℝ) * h ≤ T) (u y : ℝ) :
    |paramKernel a h k m u y| ≤
      18 * M ^ 4 * (h / Real.sqrt (((k + 1 : ℕ) : ℝ) * h)) *
        gauss (4 * M ^ 2 * (((k + 1 : ℕ) : ℝ) * h)) (y - u) := by
  let τ : ℝ := ((k + 1 : ℕ) : ℝ) * h
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hV1 := paramVar_bounds ha hh hmk u y
  have hV2 := frozenVar_bounds ha hh hmk y
  have hm_mem : (m : ℝ) * h ∈ Icc 0 T := by
    constructor
    · positivity
    · have : (m : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m k
      nlinarith
  have hdiff_eq : paramVar a h k m u y - frozenVar a h k m y =
      stepVar a h m u - stepVar a h m y := by
    cases k with
    | zero => simp [paramVar_zero, frozenVar]
    | succ k => rw [paramVar_succ, frozenVar_succ]; ring
  have hVdiff : |paramVar a h k m u y - frozenVar a h k m y| ≤ 2 * M ^ 2 * h * |y - u| := by
    rw [hdiff_eq]
    have ha_u := (ha.2 _ hm_mem).1 u
    have ha_y := (ha.2 _ hm_mem).1 y
    have ha_lip := (ha.2 _ hm_mem).2 u y
    unfold stepVar
    rw [show h * a ((m : ℝ) * h) u ^ 2 - h * a ((m : ℝ) * h) y ^ 2 =
        h * (a ((m : ℝ) * h) u + a ((m : ℝ) * h) y) * (a ((m : ℝ) * h) u - a ((m : ℝ) * h) y) by ring]
    rw [abs_mul, abs_mul, abs_of_pos hh, abs_of_nonneg (by linarith)]
    rw [abs_sub_comm u y] at ha_lip
    calc h * (a ((m : ℝ) * h) u + a ((m : ℝ) * h) y) * |a ((m : ℝ) * h) u - a ((m : ℝ) * h) y|
        ≤ h * (2 * M) * (M * |y - u|) := by gcongr; linarith
      _ = 2 * M ^ 2 * h * |y - u| := by ring
  have hsqrt_M : Real.sqrt ((M ^ 2 * τ) / τ) = M := by
    rw [mul_div_cancel_right₀ _ hτ.ne', Real.sqrt_sq (by linarith)]
  have hg4_nn : 0 ≤ gauss (4 * M ^ 2 * τ) (y - u) := gauss_nonneg (by positivity) _
  have hw_gauss : |y - u| * gauss (2 * (M ^ 2 * τ)) (y - u) ≤
      3 * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u) := by
    have h1 := mul_abs_gauss_le (by positivity : 0 < 2 * (M ^ 2 * τ)) (y - u)
    rw [show 2 * (2 * (M ^ 2 * τ)) = 4 * M ^ 2 * τ by ring] at h1
    have hsq : Real.sqrt (2 * (M ^ 2 * τ)) = Real.sqrt 2 * M * Real.sqrt τ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq (by linarith)]
      ring
    have h2sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    rw [hsq] at h1
    calc |y - u| * gauss (2 * (M ^ 2 * τ)) (y - u)
        ≤ (2 * Real.sqrt 2) * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u) := by linarith
      _ ≤ 3 * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u) := by gcongr
  calc |paramKernel a h k m u y|
      ≤ ((3 / τ) * Real.sqrt ((M ^ 2 * τ) / τ) * gauss (2 * (M ^ 2 * τ)) (y - u)) *
          |paramVar a h k m u y - frozenVar a h k m y| :=
        abs_gauss_sub_le hτ hV1 hV2 (y - u)
    _ ≤ ((3 / τ) * M * gauss (2 * (M ^ 2 * τ)) (y - u)) * (2 * M ^ 2 * h * |y - u|) := by
        rw [hsqrt_M]
        have hg2_nn : 0 ≤ gauss (2 * (M ^ 2 * τ)) (y - u) := gauss_nonneg (by positivity) _
        gcongr
    _ = (6 * M ^ 3 * h / τ) * (|y - u| * gauss (2 * (M ^ 2 * τ)) (y - u)) := by ring
    _ ≤ (6 * M ^ 3 * h / τ) * (3 * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u)) := by gcongr
    _ = 18 * M ^ 4 * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) := by
        have hsqτ : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
        have hτne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
        field_simp [hτ.ne', hτne]
        rw [hsqτ]; ring

private lemma abs_paramKernel_sub_le {T M L : ℝ} {a b : Coeff} (ha : regular T M a) (hb : regular T M b)
    (hM : 1 ≤ M) (hL : 0 ≤ L) (hab : close T L a b)
    {h : ℝ} (hh : 0 < h) {k m : ℕ} (hmk : ((m + k : ℕ) : ℝ) * h ≤ T) (u y : ℝ) :
    |paramKernel a h k m u y - paramKernel b h k m u y| ≤
      180 * M ^ 5 * L * (h / Real.sqrt (((k + 1 : ℕ) : ℝ) * h)) *
        gauss (4 * M ^ 2 * (((k + 1 : ℕ) : ℝ) * h)) (y - u) := by
  let τ : ℝ := ((k + 1 : ℕ) : ℝ) * h
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let Va1 := paramVar a h k m u y
  let Va2 := frozenVar a h k m y
  let Vb1 := paramVar b h k m u y
  let Vb2 := frozenVar b h k m y
  have hVa1 : Va1 ∈ Icc τ (M ^ 2 * τ) := paramVar_bounds ha hh hmk u y
  have hVa2 : Va2 ∈ Icc τ (M ^ 2 * τ) := frozenVar_bounds ha hh hmk y
  have hVb1 : Vb1 ∈ Icc τ (M ^ 2 * τ) := paramVar_bounds hb hh hmk u y
  have hVb2 : Vb2 ∈ Icc τ (M ^ 2 * τ) := frozenVar_bounds hb hh hmk y
  have hm_mem : (m : ℝ) * h ∈ Icc 0 T := by
    constructor
    · positivity
    · have : (m : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m k
      nlinarith
  have hDa_eq : Va1 - Va2 = stepVar a h m u - stepVar a h m y := by
    dsimp only [Va1, Va2]
    cases k with
    | zero => simp [paramVar_zero, frozenVar]
    | succ k => rw [paramVar_succ, frozenVar_succ]; ring
  have hDb_eq : Vb1 - Vb2 = stepVar b h m u - stepVar b h m y := by
    dsimp only [Vb1, Vb2]
    cases k with
    | zero => simp [paramVar_zero, frozenVar]
    | succ k => rw [paramVar_succ, frozenVar_succ]; ring
  have hDb_bd : |Vb1 - Vb2| ≤ 2 * M ^ 2 * h * |y - u| := by
    rw [hDb_eq]
    have hb_u := (hb.2 _ hm_mem).1 u
    have hb_y := (hb.2 _ hm_mem).1 y
    have hb_lip := (hb.2 _ hm_mem).2 u y
    unfold stepVar
    rw [show h * b ((m : ℝ) * h) u ^ 2 - h * b ((m : ℝ) * h) y ^ 2 =
        h * (b ((m : ℝ) * h) u + b ((m : ℝ) * h) y) * (b ((m : ℝ) * h) u - b ((m : ℝ) * h) y) by ring]
    rw [abs_mul, abs_mul, abs_of_pos hh, abs_of_nonneg (by linarith)]
    rw [abs_sub_comm u y] at hb_lip
    calc h * (b ((m : ℝ) * h) u + b ((m : ℝ) * h) y) * |b ((m : ℝ) * h) u - b ((m : ℝ) * h) y|
        ≤ h * (2 * M) * (M * |y - u|) := by gcongr; linarith
      _ = 2 * M ^ 2 * h * |y - u| := by ring
  have hDdiff_bd : |(Va1 - Va2) - (Vb1 - Vb2)| ≤ 4 * M * L * h * |y - u| := by
    rw [hDa_eq, hDb_eq]
    unfold stepVar
    set au := a ((m : ℝ) * h) u
    set ay := a ((m : ℝ) * h) y
    set bu := b ((m : ℝ) * h) u
    set by_ := b ((m : ℝ) * h) y
    have hau := (ha.2 _ hm_mem).1 u
    have hay := (ha.2 _ hm_mem).1 y
    have hbu := (hb.2 _ hm_mem).1 u
    have hby := (hb.2 _ hm_mem).1 y
    have hlip_a := (ha.2 _ hm_mem).2 u y
    have hlip_b := (hb.2 _ hm_mem).2 u y
    have hcl_y := (hab _ hm_mem).1 y
    have hcl_lip := (hab _ hm_mem).2 u y
    rw [abs_sub_comm u y] at hlip_a hlip_b hcl_lip
    have hid : (h * au ^ 2 - h * ay ^ 2) - (h * bu ^ 2 - h * by_ ^ 2) =
        h * (((au - bu) - (ay - by_)) * (au + bu) + (ay - by_) * ((au - ay) + (bu - by_))) := by ring
    rw [hid, abs_mul, abs_of_pos hh]
    have htri : |((au - bu) - (ay - by_)) * (au + bu) + (ay - by_) * ((au - ay) + (bu - by_))| ≤
        |(au - bu) - (ay - by_)| * |au + bu| + |ay - by_| * (|au - ay| + |bu - by_|) := by
      calc _ ≤ |((au - bu) - (ay - by_)) * (au + bu)| + |(ay - by_) * ((au - ay) + (bu - by_))| := abs_add_le _ _
        _ = |(au - bu) - (ay - by_)| * |au + bu| + |ay - by_| * |(au - ay) + (bu - by_)| := by rw [abs_mul, abs_mul]
        _ ≤ |(au - bu) - (ay - by_)| * |au + bu| + |ay - by_| * (|au - ay| + |bu - by_|) := by
            gcongr; exact abs_add_le _ _
    have h1 : |au + bu| ≤ 2 * M := by rw [abs_of_nonneg (by linarith)]; linarith
    have h2 : |(au - bu) - (ay - by_)| * |au + bu| ≤ (L * |y - u|) * (2 * M) :=
      mul_le_mul hcl_lip h1 (abs_nonneg _) (mul_nonneg hL (abs_nonneg _))
    have h3 : |ay - by_| * (|au - ay| + |bu - by_|) ≤ L * (2 * M * |y - u|) :=
      mul_le_mul hcl_y (by linarith) (add_nonneg (abs_nonneg _) (abs_nonneg _)) hL
    have h4 : |((au - bu) - (ay - by_)) * (au + bu) + (ay - by_) * ((au - ay) + (bu - by_))| ≤
        4 * M * L * |y - u| := by linarith
    nlinarith
  have hstep_diff : ∀ (r : ℕ) (z : ℝ), (r : ℝ) * h ≤ T →
      |stepVar a h r z - stepVar b h r z| ≤ 2 * M * L * h := by
    intro r z hr
    have hmem : (r : ℝ) * h ∈ Icc 0 T := ⟨by positivity, hr⟩
    have ha_bd := (ha.2 _ hmem).1 z
    have hb_bd := (hb.2 _ hmem).1 z
    have hcl := (hab _ hmem).1 z
    unfold stepVar
    rw [show h * a ((r : ℝ) * h) z ^ 2 - h * b ((r : ℝ) * h) z ^ 2 =
        h * (a ((r : ℝ) * h) z + b ((r : ℝ) * h) z) * (a ((r : ℝ) * h) z - b ((r : ℝ) * h) z) by ring]
    rw [abs_mul, abs_mul, abs_of_pos hh, abs_of_nonneg (by linarith)]
    calc h * (a ((r : ℝ) * h) z + b ((r : ℝ) * h) z) * |a ((r : ℝ) * h) z - b ((r : ℝ) * h) z|
        ≤ h * (2 * M) * L := by gcongr; linarith
      _ = 2 * M * L * h := by ring
  have hV2_diff : |Va2 - Vb2| ≤ 2 * M * L * τ := by
    dsimp only [Va2, Vb2]; unfold frozenVar
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ r ∈ Finset.range (k + 1), |stepVar a h (m + r) y - stepVar b h (m + r) y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range (k + 1), (2 * M * L * h) := by
          refine Finset.sum_le_sum fun r hr => hstep_diff (m + r) y ?_
          have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have : ((m + r : ℕ) : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : m + r ≤ m + k)
          nlinarith
      _ = 2 * M * L * τ := by dsimp [τ]; simp; ring
  have hV1_diff : |Va1 - Vb1| ≤ 2 * M * L * τ := by
    dsimp only [Va1, Vb1]; unfold paramVar
    rw [show (stepVar a h m u + ∑ r ∈ Finset.range k, stepVar a h (m + 1 + r) y) -
        (stepVar b h m u + ∑ r ∈ Finset.range k, stepVar b h (m + 1 + r) y) =
        (stepVar a h m u - stepVar b h m u) +
        ∑ r ∈ Finset.range k, (stepVar a h (m + 1 + r) y - stepVar b h (m + 1 + r) y) by
      rw [Finset.sum_sub_distrib]; ring]
    have hsum_le : |∑ r ∈ Finset.range k, (stepVar a h (m + 1 + r) y - stepVar b h (m + 1 + r) y)| ≤
        (k : ℝ) * (2 * M * L * h) := by
      calc _ ≤ ∑ r ∈ Finset.range k, |stepVar a h (m + 1 + r) y - stepVar b h (m + 1 + r) y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r ∈ Finset.range k, (2 * M * L * h) := by
            refine Finset.sum_le_sum fun r hr => hstep_diff (m + 1 + r) y ?_
            have hr' : r < k := Finset.mem_range.mp hr
            have : ((m + 1 + r : ℕ) : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast (by omega : m + 1 + r ≤ m + k)
            nlinarith
        _ = (k : ℝ) * (2 * M * L * h) := by simp
    have hfirst := hstep_diff m u hm_mem.2
    calc _ ≤ |stepVar a h m u - stepVar b h m u| +
            |∑ r ∈ Finset.range k, (stepVar a h (m + 1 + r) y - stepVar b h (m + 1 + r) y)| := abs_add_le _ _
      _ ≤ 2 * M * L * h + (k : ℝ) * (2 * M * L * h) := add_le_add hfirst hsum_le
      _ = 2 * M * L * τ := by dsimp [τ]; push_cast; ring
  have hPa : paramKernel a h k m u y = ∫ θ in (0 : ℝ)..1, (Va1 - Va2) * dgauss (Va2 + θ * (Va1 - Va2)) (y - u) :=
    gauss_sub_eq_integral (lt_of_lt_of_le hτ hVa1.1) (lt_of_lt_of_le hτ hVa2.1) (y - u)
  have hPb : paramKernel b h k m u y = ∫ θ in (0 : ℝ)..1, (Vb1 - Vb2) * dgauss (Vb2 + θ * (Vb1 - Vb2)) (y - u) :=
    gauss_sub_eq_integral (lt_of_lt_of_le hτ hVb1.1) (lt_of_lt_of_le hτ hVb2.1) (y - u)
  have hcont_a : ContinuousOn (fun θ : ℝ => (Va1 - Va2) * dgauss (Va2 + θ * (Va1 - Va2)) (y - u)) (Set.uIcc 0 1) := by
    intro θ hθ
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
    have hp : 0 < Va2 + θ * (Va1 - Va2) := by
      have : Va2 + θ * (Va1 - Va2) = (1 - θ) * Va2 + θ * Va1 := by ring
      rw [this]
      have h1 : τ ≤ (1 - θ) * Va2 + θ * Va1 := by
        calc τ = (1 - θ) * τ + θ * τ := by ring
          _ ≤ (1 - θ) * Va2 + θ * Va1 := add_le_add
              (mul_le_mul_of_nonneg_left hVa2.1 (by linarith [hθ.2]))
              (mul_le_mul_of_nonneg_left hVa1.1 hθ.1)
      linarith
    have hlin : ContinuousAt (fun s : ℝ => Va2 + s * (Va1 - Va2)) θ := by fun_prop
    have hd : ContinuousAt (fun t : ℝ => dgauss t (y - u)) (Va2 + θ * (Va1 - Va2)) :=
      (hasDerivAt_dgauss hp (y - u)).continuousAt
    have hcomp : ContinuousAt (fun s : ℝ => dgauss (Va2 + s * (Va1 - Va2)) (y - u)) θ :=
      ContinuousAt.comp (f := fun s : ℝ => Va2 + s * (Va1 - Va2)) (g := fun t : ℝ => dgauss t (y - u)) hd hlin
    exact (continuousAt_const.mul hcomp).continuousWithinAt
  have hcont_b : ContinuousOn (fun θ : ℝ => (Vb1 - Vb2) * dgauss (Vb2 + θ * (Vb1 - Vb2)) (y - u)) (Set.uIcc 0 1) := by
    intro θ hθ
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
    have hp : 0 < Vb2 + θ * (Vb1 - Vb2) := by
      have : Vb2 + θ * (Vb1 - Vb2) = (1 - θ) * Vb2 + θ * Vb1 := by ring
      rw [this]
      have h1 : τ ≤ (1 - θ) * Vb2 + θ * Vb1 := by
        calc τ = (1 - θ) * τ + θ * τ := by ring
          _ ≤ (1 - θ) * Vb2 + θ * Vb1 := add_le_add
              (mul_le_mul_of_nonneg_left hVb2.1 (by linarith [hθ.2]))
              (mul_le_mul_of_nonneg_left hVb1.1 hθ.1)
      linarith
    have hlin : ContinuousAt (fun s : ℝ => Vb2 + s * (Vb1 - Vb2)) θ := by fun_prop
    have hd : ContinuousAt (fun t : ℝ => dgauss t (y - u)) (Vb2 + θ * (Vb1 - Vb2)) :=
      (hasDerivAt_dgauss hp (y - u)).continuousAt
    have hcomp : ContinuousAt (fun s : ℝ => dgauss (Vb2 + s * (Vb1 - Vb2)) (y - u)) θ :=
      ContinuousAt.comp (f := fun s : ℝ => Vb2 + s * (Vb1 - Vb2)) (g := fun t : ℝ => dgauss t (y - u)) hd hlin
    exact (continuousAt_const.mul hcomp).continuousWithinAt
  rw [hPa, hPb, ← intervalIntegral.integral_sub hcont_a.intervalIntegrable hcont_b.intervalIntegrable]
  have hsqrt_M : Real.sqrt ((M ^ 2 * τ) / τ) = M := by
    rw [mul_div_cancel_right₀ _ hτ.ne', Real.sqrt_sq (by linarith)]
  have hg4_nn : 0 ≤ gauss (4 * M ^ 2 * τ) (y - u) := gauss_nonneg (by positivity) _
  have hw_gauss : |y - u| * gauss (2 * (M ^ 2 * τ)) (y - u) ≤
      3 * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u) := by
    have h1 := mul_abs_gauss_le (by positivity : 0 < 2 * (M ^ 2 * τ)) (y - u)
    rw [show 2 * (2 * (M ^ 2 * τ)) = 4 * M ^ 2 * τ by ring] at h1
    have hsq : Real.sqrt (2 * (M ^ 2 * τ)) = Real.sqrt 2 * M * Real.sqrt τ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq (by linarith)]
      ring
    have h2sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    rw [hsq] at h1
    calc |y - u| * gauss (2 * (M ^ 2 * τ)) (y - u)
        ≤ (2 * Real.sqrt 2) * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u) := by linarith
      _ ≤ 3 * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u) := by gcongr
  have hintegrand : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
      ‖(Va1 - Va2) * dgauss (Va2 + θ * (Va1 - Va2)) (y - u) -
        (Vb1 - Vb2) * dgauss (Vb2 + θ * (Vb1 - Vb2)) (y - u)‖ ≤
      180 * M ^ 5 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) := by
    intro θ hθ
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
    let va := Va2 + θ * (Va1 - Va2)
    let vb := Vb2 + θ * (Vb1 - Vb2)
    have hθ1 : 0 ≤ 1 - θ := by linarith [hθ.2]
    have hθ0 : 0 ≤ θ := hθ.1.le
    have hva : va ∈ Icc τ (M ^ 2 * τ) := by
      have hva_eq : va = (1 - θ) * Va2 + θ * Va1 := by dsimp [va]; ring
      rw [hva_eq]
      refine ⟨?_, ?_⟩
      · calc τ = (1 - θ) * τ + θ * τ := by ring
          _ ≤ (1 - θ) * Va2 + θ * Va1 := add_le_add (mul_le_mul_of_nonneg_left hVa2.1 hθ1) (mul_le_mul_of_nonneg_left hVa1.1 hθ0)
      · calc (1 - θ) * Va2 + θ * Va1
            ≤ (1 - θ) * (M ^ 2 * τ) + θ * (M ^ 2 * τ) := add_le_add (mul_le_mul_of_nonneg_left hVa2.2 hθ1) (mul_le_mul_of_nonneg_left hVa1.2 hθ0)
          _ = M ^ 2 * τ := by ring
    have hvb : vb ∈ Icc τ (M ^ 2 * τ) := by
      have hvb_eq : vb = (1 - θ) * Vb2 + θ * Vb1 := by dsimp [vb]; ring
      rw [hvb_eq]
      refine ⟨?_, ?_⟩
      · calc τ = (1 - θ) * τ + θ * τ := by ring
          _ ≤ (1 - θ) * Vb2 + θ * Vb1 := add_le_add (mul_le_mul_of_nonneg_left hVb2.1 hθ1) (mul_le_mul_of_nonneg_left hVb1.1 hθ0)
      · calc (1 - θ) * Vb2 + θ * Vb1
            ≤ (1 - θ) * (M ^ 2 * τ) + θ * (M ^ 2 * τ) := add_le_add (mul_le_mul_of_nonneg_left hVb2.2 hθ1) (mul_le_mul_of_nonneg_left hVb1.2 hθ0)
          _ = M ^ 2 * τ := by ring
    have hvab : |va - vb| ≤ 2 * M * L * τ := by
      have hlin : va - vb = (1 - θ) * (Va2 - Vb2) + θ * (Va1 - Vb1) := by dsimp [va, vb]; ring
      rw [hlin]
      calc |(1 - θ) * (Va2 - Vb2) + θ * (Va1 - Vb1)|
          ≤ |(1 - θ) * (Va2 - Vb2)| + |θ * (Va1 - Vb1)| := abs_add_le _ _
        _ = (1 - θ) * |Va2 - Vb2| + θ * |Va1 - Vb1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hθ1, abs_of_nonneg hθ0]
        _ ≤ (1 - θ) * (2 * M * L * τ) + θ * (2 * M * L * τ) :=
            add_le_add (mul_le_mul_of_nonneg_left hV2_diff hθ1) (mul_le_mul_of_nonneg_left hV1_diff hθ0)
        _ = 2 * M * L * τ := by ring
    have hg2_nn : 0 ≤ gauss (2 * (M ^ 2 * τ)) (y - u) := gauss_nonneg (by positivity) _
    have hdg_a : |dgauss va (y - u)| ≤ (3 / τ) * M * gauss (2 * (M ^ 2 * τ)) (y - u) := by
      have hva_pos : 0 < va := lt_of_lt_of_le hτ hva.1
      calc |dgauss va (y - u)|
          ≤ (3 / va) * gauss (2 * va) (y - u) := abs_dgauss_le hva_pos (y - u)
        _ ≤ (3 / τ) * (Real.sqrt ((2 * (M ^ 2 * τ)) / (2 * va)) * gauss (2 * (M ^ 2 * τ)) (y - u)) :=
            mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hτ hva.1)
              (gauss_mono_var (by positivity) (by linarith [hva.2]) (y - u))
              (gauss_nonneg (by positivity) _) (by positivity)
        _ ≤ (3 / τ) * (M * gauss (2 * (M ^ 2 * τ)) (y - u)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hg2_nn) (by positivity)
            have h1 : (2 * (M ^ 2 * τ)) / (2 * va) ≤ M ^ 2 := by
              rw [div_le_iff₀ (by positivity)]
              nlinarith [hva.1]
            calc Real.sqrt ((2 * (M ^ 2 * τ)) / (2 * va))
                ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt h1
              _ = M := Real.sqrt_sq (by linarith)
        _ = (3 / τ) * M * gauss (2 * (M ^ 2 * τ)) (y - u) := by ring
    have hdg_diff : |dgauss va (y - u) - dgauss vb (y - u)| ≤
        ((12 / τ ^ 2) * M * gauss (2 * (M ^ 2 * τ)) (y - u)) * (2 * M * L * τ) := by
      calc |dgauss va (y - u) - dgauss vb (y - u)|
          ≤ ((12 / τ ^ 2) * Real.sqrt ((M ^ 2 * τ) / τ) * gauss (2 * (M ^ 2 * τ)) (y - u)) * |va - vb| :=
            abs_dgauss_sub_le hτ hva hvb (y - u)
        _ ≤ ((12 / τ ^ 2) * M * gauss (2 * (M ^ 2 * τ)) (y - u)) * (2 * M * L * τ) := by
            rw [hsqrt_M]; gcongr
    have hsplit : (Va1 - Va2) * dgauss va (y - u) - (Vb1 - Vb2) * dgauss vb (y - u) =
        ((Va1 - Va2) - (Vb1 - Vb2)) * dgauss va (y - u) +
        (Vb1 - Vb2) * (dgauss va (y - u) - dgauss vb (y - u)) := by ring
    rw [Real.norm_eq_abs]
    change |(Va1 - Va2) * dgauss va (y - u) - (Vb1 - Vb2) * dgauss vb (y - u)| ≤ _
    rw [hsplit]
    have hterm1 : |((Va1 - Va2) - (Vb1 - Vb2)) * dgauss va (y - u)| ≤
        36 * M ^ 3 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) := by
      rw [abs_mul]
      calc |(Va1 - Va2) - (Vb1 - Vb2)| * |dgauss va (y - u)|
          ≤ (4 * M * L * h * |y - u|) * ((3 / τ) * M * gauss (2 * (M ^ 2 * τ)) (y - u)) :=
            mul_le_mul hDdiff_bd hdg_a (abs_nonneg _) (by positivity)
        _ = (12 * M ^ 2 * L * h / τ) * (|y - u| * gauss (2 * (M ^ 2 * τ)) (y - u)) := by ring
        _ ≤ (12 * M ^ 2 * L * h / τ) * (3 * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u)) := by gcongr
        _ = 36 * M ^ 3 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) := by
            have hsqτ : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
            have hτne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
            field_simp [hτ.ne', hτne]
            rw [hsqτ]; ring
    have hterm2 : |(Vb1 - Vb2) * (dgauss va (y - u) - dgauss vb (y - u))| ≤
        144 * M ^ 5 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) := by
      rw [abs_mul]
      calc |Vb1 - Vb2| * |dgauss va (y - u) - dgauss vb (y - u)|
          ≤ (2 * M ^ 2 * h * |y - u|) *
              (((12 / τ ^ 2) * M * gauss (2 * (M ^ 2 * τ)) (y - u)) * (2 * M * L * τ)) :=
            mul_le_mul hDb_bd hdg_diff (abs_nonneg _) (by positivity)
        _ = (48 * M ^ 4 * L * h / τ) * (|y - u| * gauss (2 * (M ^ 2 * τ)) (y - u)) := by
            field_simp [hτ.ne']; ring
        _ ≤ (48 * M ^ 4 * L * h / τ) * (3 * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u)) := by gcongr
        _ = 144 * M ^ 5 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) := by
            have hsqτ : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
            have hτne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
            field_simp [hτ.ne', hτne]
            rw [hsqτ]; ring
    have hM35 : M ^ 3 ≤ M ^ 5 := pow_le_pow_right₀ hM (by decide)
    calc |((Va1 - Va2) - (Vb1 - Vb2)) * dgauss va (y - u) +
            (Vb1 - Vb2) * (dgauss va (y - u) - dgauss vb (y - u))|
        ≤ |((Va1 - Va2) - (Vb1 - Vb2)) * dgauss va (y - u)| +
            |(Vb1 - Vb2) * (dgauss va (y - u) - dgauss vb (y - u))| := abs_add_le _ _
      _ ≤ 36 * M ^ 3 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) +
            144 * M ^ 5 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) :=
          add_le_add hterm1 hterm2
      _ ≤ 36 * M ^ 5 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) +
            144 * M ^ 5 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) := by
          gcongr
      _ = 180 * M ^ 5 * L * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) := by ring
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hintegrand
  simpa [Real.norm_eq_abs, τ] using hnorm

-- ### Section 6: Exponentially-Weighted Strong Induction and Final Theorem

private lemma transDens_gauss_bound {T M : ℝ} (hT : 0 < T) (hM : 1 ≤ M) {a : Coeff} (ha : regular T M a)
    {h : ℝ} (hh : 0 < h) :
    let c0 : ℝ := 4 * M ^ 2
    let C1 : ℝ := 18 * M ^ 4
    let lam : ℝ := (6 * C1) ^ 2
    let K0 : ℝ := 2 * (2 * M + C1 * Real.sqrt T)
    ∀ (k j : ℕ), ((j + k + 1 : ℕ) : ℝ) * h ≤ T → ∀ x y : ℝ,
      transDens a h k j x y ≤
        K0 * Real.exp (lam * (((k + 1 : ℕ) : ℝ) * h)) * gauss (c0 * (((k + 1 : ℕ) : ℝ) * h)) (y - x) := by
  intro c0 C1 lam K0 k
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hK0 : 0 < K0 := by dsimp [K0]; positivity
  have hhalf : C1 * (3 / Real.sqrt lam) = 1 / 2 := by
    dsimp only [lam]
    rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6 * C1)]
    field_simp [hC1.ne']; ring
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j hjk1 x y
    have hjk : ((j + k : ℕ) : ℝ) * h ≤ T := by
      have : ((j + k : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (j + k)
      nlinarith
    let τ : ℝ := ((k + 1 : ℕ) : ℝ) * h
    have hτ : 0 < τ := by dsimp [τ]; positivity
    have hτ_le_T : τ ≤ T := by
      have : ((k + 1 : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ j + k + 1)
      dsimp [τ]; nlinarith
    have hh_le_τ : h ≤ τ := by
      dsimp [τ]
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
    have h_div_sqrt : h / Real.sqrt τ ≤ Real.sqrt T := by
      have h1 : h / Real.sqrt τ ≤ Real.sqrt h := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hτ)]
        calc h = Real.sqrt h * Real.sqrt h := (Real.mul_self_sqrt hh.le).symm
          _ ≤ Real.sqrt h * Real.sqrt τ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh_le_τ) (Real.sqrt_nonneg _)
      exact le_trans h1 (Real.sqrt_le_sqrt (le_trans hh_le_τ hτ_le_T))
    rw [transDens_parametrix ha hh hjk x y]
    have hfr : frozenDens a h k j x y ≤ 2 * M * gauss (c0 * τ) (y - x) :=
      frozenDens_le ha hM hh hjk x y
    have hpk0 : paramKernel a h k j x y ≤ C1 * Real.sqrt T * gauss (c0 * τ) (y - x) := by
      calc paramKernel a h k j x y
          ≤ |paramKernel a h k j x y| := le_abs_self _
        _ ≤ C1 * (h / Real.sqrt τ) * gauss (c0 * τ) (y - x) := abs_paramKernel_le ha hM hh hjk x y
        _ ≤ C1 * Real.sqrt T * gauss (c0 * τ) (y - x) := by
            have hg := gauss_nonneg (mul_pos hc0 hτ) (y - x)
            gcongr
    have hterm_d : ∀ d ∈ Finset.range k,
        (∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) ≤
          K0 * C1 * Real.exp (lam * τ) *
            (Real.exp (-(lam * (((k - d : ℕ) : ℝ) * h))) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) *
            gauss (c0 * τ) (y - x) := by
      intro d hd
      have hdk : d < k := Finset.mem_range.mp hd
      have hdj1 : ((j + d + 1 : ℕ) : ℝ) * h ≤ T := by
        have : ((j + d + 1 : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + d + 1 ≤ j + k + 1)
        nlinarith
      have hdj : ((j + d : ℕ) : ℝ) * h ≤ T := by
        have : ((j + d : ℕ) : ℝ) ≤ ((j + d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (j + d)
        nlinarith
      have hrem : (((j + d + 1) + (k - 1 - d) : ℕ) : ℝ) * h ≤ T := by
        have : (j + d + 1) + (k - 1 - d) = j + k := by omega
        rwa [this]
      let τ1 : ℝ := ((d + 1 : ℕ) : ℝ) * h
      let τ2 : ℝ := ((k - d : ℕ) : ℝ) * h
      have hτ1 : 0 < τ1 := by dsimp [τ1]; positivity
      have hkd_pos : 0 < k - d := by omega
      have hτ2 : 0 < τ2 := mul_pos (Nat.cast_pos.mpr hkd_pos) hh
      have hτ12 : τ1 + τ2 = τ := by
        dsimp [τ1, τ2, τ]
        have : (d + 1) + (k - d) = k + 1 := by omega
        have hcast : ((d + 1 : ℕ) : ℝ) + ((k - d : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by exact_mod_cast this
        rw [← add_mul, hcast]
      have hrem_idx : k - 1 - d + 1 = k - d := by omega
      obtain ⟨hnnd, _, hsmd, hintd, _⟩ := transDens_props ha hh d j hdj
      have hih_d : ∀ u : ℝ, transDens a h d j x u ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
        fun u => ih d hdk j hdj1 x u
      have hpk_d : ∀ u : ℝ, |paramKernel a h (k - 1 - d) (j + d + 1) u y| ≤
          C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u) := by
        intro u
        simpa [hrem_idx, τ2, c0, C1] using abs_paramKernel_le ha hM hh hrem u y
      let K_d : ℝ := K0 * Real.exp (lam * τ1) * (C1 * (h / Real.sqrt τ2))
      have hKd_nn : 0 ≤ K_d := by dsimp [K_d]; positivity
      have hint_dom : Integrable (fun u : ℝ => K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))) := by
        refine ((integrable_gauss (mul_pos hc0 hτ1) x).const_mul (K_d * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹)).mono' ?_ ?_
        · have hcont : Continuous (fun u : ℝ => K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))) := by
            unfold gauss; fun_prop
          exact hcont.stronglyMeasurable.aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          have hg1_nn : 0 ≤ gauss (c0 * τ1) (u - x) := gauss_nonneg (mul_pos hc0 hτ1) _
          have hg2_nn : 0 ≤ gauss (c0 * τ2) (y - u) := gauss_nonneg (mul_pos hc0 hτ2) _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hKd_nn (mul_nonneg hg1_nn hg2_nn))]
          have hgle := gauss_le_inv_sqrt (mul_pos hc0 hτ2) (y - u)
          calc K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))
              ≤ K_d * (gauss (c0 * τ1) (u - x) * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹) := by
                gcongr
            _ = K_d * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹ * gauss (c0 * τ1) (u - x) := by ring
      have hint_lhs : Integrable (fun u : ℝ => transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) := by
        refine hint_dom.mono' ?_ ?_
        · exact ((hsmd.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (continuous_paramKernel ha hh hrem y).stronglyMeasurable).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnnd x u)]
          have h1nn : 0 ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
            mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
          calc transDens a h d j x u * |paramKernel a h (k - 1 - d) (j + d + 1) u y|
              ≤ (K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x)) *
                  (C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) :=
                mul_le_mul (hih_d u) (hpk_d u) (abs_nonneg _) h1nn
            _ = K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by dsimp [K_d]; ring
      have hconv : (∫ u : ℝ, gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) = gauss (c0 * τ) (y - x) := by
        rw [gauss_conv (mul_pos hc0 hτ1) (mul_pos hc0 hτ2) x y, ← mul_add, hτ12]
      have hexp_eq : Real.exp (lam * τ1) = Real.exp (lam * τ) * Real.exp (-(lam * τ2)) := by
        rw [← Real.exp_add]; congr 1; rw [← hτ12]; ring
      calc (∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y)
          ≤ ∫ u : ℝ, K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by
            refine integral_mono hint_lhs hint_dom fun u => ?_
            have h1nn : 0 ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
              mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
            calc transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y
                ≤ transDens a h d j x u * |paramKernel a h (k - 1 - d) (j + d + 1) u y| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) (hnnd x u)
              _ ≤ (K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x)) *
                    (C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) :=
                  mul_le_mul (hih_d u) (hpk_d u) (abs_nonneg _) h1nn
              _ = K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by dsimp [K_d]; ring
        _ = K_d * gauss (c0 * τ) (y - x) := by rw [integral_const_mul, hconv]
        _ = K0 * C1 * Real.exp (lam * τ) * (Real.exp (-(lam * τ2)) * (h / Real.sqrt τ2)) * gauss (c0 * τ) (y - x) := by
            dsimp only [K_d]; rw [hexp_eq]; ring
    have hsum_le : (∑ d ∈ Finset.range k,
          ∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) ≤
        (1 / 2 : ℝ) * K0 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by
      have h1 : (∑ d ∈ Finset.range k,
            ∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) ≤
          K0 * C1 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) *
            ∑ d ∈ Finset.range k,
              Real.exp (-(lam * (((k - d : ℕ) : ℝ) * h))) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd => ?_
        linarith [hterm_d d hd]
      have hbij : (∑ d ∈ Finset.range k,
            Real.exp (-(lam * (((k - d : ℕ) : ℝ) * h))) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) =
          ∑ r ∈ Finset.Icc 1 k, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)) := by
        refine Finset.sum_bij (fun d _ => k - d) ?_ ?_ ?_ ?_
        · intro d hd; simp only [Finset.mem_range] at hd; simp only [Finset.mem_Icc]; omega
        · intro d1 hd1 d2 hd2 h; simp only [Finset.mem_range] at hd1 hd2; omega
        · intro r hr; simp only [Finset.mem_Icc] at hr
          exact ⟨k - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro d _; rw [mul_assoc]
      have h2 := sum_exp_neg_div_sqrt_le hh hlam k
      have hfac_nn : 0 ≤ K0 * C1 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) :=
        mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ) _)
      calc _ ≤ K0 * C1 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) * (3 / Real.sqrt lam) := by
            rw [hbij] at h1
            exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hfac_nn)
        _ = (C1 * (3 / Real.sqrt lam)) * K0 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by ring
        _ = (1 / 2 : ℝ) * K0 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by rw [hhalf]
    have hexp_ge1 : 1 ≤ Real.exp (lam * τ) := Real.one_le_exp (by positivity)
    have hg_nn : 0 ≤ gauss (c0 * τ) (y - x) := gauss_nonneg (mul_pos hc0 hτ) _
    have hfirst_le : (2 * M + C1 * Real.sqrt T) * gauss (c0 * τ) (y - x) ≤
        (1 / 2 : ℝ) * K0 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by
      have hK0_half : (1 / 2 : ℝ) * K0 = 2 * M + C1 * Real.sqrt T := by dsimp [K0]; ring
      rw [hK0_half]
      have hpos : 0 ≤ 2 * M + C1 * Real.sqrt T := by positivity
      calc (2 * M + C1 * Real.sqrt T) * gauss (c0 * τ) (y - x)
          = ((2 * M + C1 * Real.sqrt T) * 1) * gauss (c0 * τ) (y - x) := by ring
        _ ≤ ((2 * M + C1 * Real.sqrt T) * Real.exp (lam * τ)) * gauss (c0 * τ) (y - x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge1 hpos) hg_nn
    linarith

private lemma transDens_diff_bound {T M L : ℝ} (hT : 0 < T) (hM : 1 ≤ M) (hL : 0 ≤ L)
    {a b : Coeff} (ha : regular T M a) (hb : regular T M b) (hab : close T L a b)
    {h : ℝ} (hh : 0 < h) :
    let c0 : ℝ := 4 * M ^ 2
    let C1 : ℝ := 18 * M ^ 4
    let lam : ℝ := (6 * C1) ^ 2
    let K0 : ℝ := 2 * (2 * M + C1 * Real.sqrt T)
    let C2 : ℝ := 9 * M ^ 2
    let C3 : ℝ := 180 * M ^ 5
    let K1 : ℝ := 2 * (C2 + C3 * Real.sqrt T + K0 * C3 * (3 / Real.sqrt lam))
    ∀ (k j : ℕ), ((j + k + 1 : ℕ) : ℝ) * h ≤ T → ∀ x y : ℝ,
      |transDens a h k j x y - transDens b h k j x y| ≤
        K1 * L * Real.exp (lam * (((k + 1 : ℕ) : ℝ) * h)) * gauss (c0 * (((k + 1 : ℕ) : ℝ) * h)) (y - x) := by
  intro c0 C1 lam K0 C2 C3 K1 k
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hK0 : 0 < K0 := by dsimp [K0]; positivity
  have hC2 : 0 < C2 := by dsimp [C2]; positivity
  have hC3 : 0 < C3 := by dsimp [C3]; positivity
  have hK1 : 0 < K1 := by dsimp [K1]; positivity
  have hhalf : C1 * (3 / Real.sqrt lam) = 1 / 2 := by
    dsimp only [lam]
    rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6 * C1)]
    field_simp [hC1.ne']; ring
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j hjk1 x y
    have hjk : ((j + k : ℕ) : ℝ) * h ≤ T := by
      have : ((j + k : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (j + k)
      nlinarith
    let τ : ℝ := ((k + 1 : ℕ) : ℝ) * h
    have hτ : 0 < τ := by dsimp [τ]; positivity
    have hτ_le_T : τ ≤ T := by
      have : ((k + 1 : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ j + k + 1)
      dsimp [τ]; nlinarith
    have hh_le_τ : h ≤ τ := by
      dsimp [τ]
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
    have h_div_sqrt : h / Real.sqrt τ ≤ Real.sqrt T := by
      have h1 : h / Real.sqrt τ ≤ Real.sqrt h := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hτ)]
        calc h = Real.sqrt h * Real.sqrt h := (Real.mul_self_sqrt hh.le).symm
          _ ≤ Real.sqrt h * Real.sqrt τ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh_le_τ) (Real.sqrt_nonneg _)
      exact le_trans h1 (Real.sqrt_le_sqrt (le_trans hh_le_τ hτ_le_T))
    rw [transDens_parametrix ha hh hjk x y, transDens_parametrix hb hh hjk x y]
    have hdecomp : (frozenDens a h k j x y + paramKernel a h k j x y +
          ∑ d ∈ Finset.range k, ∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) -
        (frozenDens b h k j x y + paramKernel b h k j x y +
          ∑ d ∈ Finset.range k, ∫ u : ℝ, transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y) =
        (frozenDens a h k j x y - frozenDens b h k j x y) +
        (paramKernel a h k j x y - paramKernel b h k j x y) +
        ∑ d ∈ Finset.range k,
          ((∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) -
           (∫ u : ℝ, transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y)) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hdecomp]
    have hfr_diff : |frozenDens a h k j x y - frozenDens b h k j x y| ≤ C2 * L * gauss (c0 * τ) (y - x) :=
      abs_frozenDens_sub_le ha hb hM hL hab hh hjk x y
    have hpk_diff0 : |paramKernel a h k j x y - paramKernel b h k j x y| ≤ C3 * Real.sqrt T * L * gauss (c0 * τ) (y - x) := by
      calc |paramKernel a h k j x y - paramKernel b h k j x y|
          ≤ C3 * L * (h / Real.sqrt τ) * gauss (c0 * τ) (y - x) :=
            abs_paramKernel_sub_le ha hb hM hL hab hh hjk x y
        _ ≤ C3 * L * Real.sqrt T * gauss (c0 * τ) (y - x) := by
            have hg := gauss_nonneg (mul_pos hc0 hτ) (y - x); gcongr
        _ = C3 * Real.sqrt T * L * gauss (c0 * τ) (y - x) := by ring
    have hterm_d : ∀ d ∈ Finset.range k,
        |(∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) -
         (∫ u : ℝ, transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y)| ≤
        (K0 * C3 + K1 * C1) * L * Real.exp (lam * τ) *
          (Real.exp (-(lam * (((k - d : ℕ) : ℝ) * h))) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) *
          gauss (c0 * τ) (y - x) := by
      intro d hd
      have hdk : d < k := Finset.mem_range.mp hd
      have hdj1 : ((j + d + 1 : ℕ) : ℝ) * h ≤ T := by
        have : ((j + d + 1 : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + d + 1 ≤ j + k + 1)
        nlinarith
      have hdj : ((j + d : ℕ) : ℝ) * h ≤ T := by
        have : ((j + d : ℕ) : ℝ) ≤ ((j + d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (j + d)
        nlinarith
      have hrem : (((j + d + 1) + (k - 1 - d) : ℕ) : ℝ) * h ≤ T := by
        have : (j + d + 1) + (k - 1 - d) = j + k := by omega
        rwa [this]
      let τ1 : ℝ := ((d + 1 : ℕ) : ℝ) * h
      let τ2 : ℝ := ((k - d : ℕ) : ℝ) * h
      have hτ1 : 0 < τ1 := by dsimp [τ1]; positivity
      have hkd_pos : 0 < k - d := by omega
      have hτ2 : 0 < τ2 := mul_pos (Nat.cast_pos.mpr hkd_pos) hh
      have hτ12 : τ1 + τ2 = τ := by
        dsimp [τ1, τ2, τ]
        have : (d + 1) + (k - d) = k + 1 := by omega
        have hcast : ((d + 1 : ℕ) : ℝ) + ((k - d : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by exact_mod_cast this
        rw [← add_mul, hcast]
      have hrem_idx : k - 1 - d + 1 = k - d := by omega
      obtain ⟨hnna, _, hsma, hinta, _⟩ := transDens_props ha hh d j hdj
      obtain ⟨hnnb, _, hsmb, hintb, _⟩ := transDens_props hb hh d j hdj
      have hpa_bd : ∀ u : ℝ, transDens a h d j x u ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
        fun u => transDens_gauss_bound hT hM ha hh d j hdj1 x u
      have hpb_bd : ∀ u : ℝ, transDens b h d j x u ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
        fun u => transDens_gauss_bound hT hM hb hh d j hdj1 x u
      have hdiff_d : ∀ u : ℝ, |transDens a h d j x u - transDens b h d j x u| ≤
          K1 * L * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
        fun u => ih d hdk j hdj1 x u
      have hpk_a : ∀ u : ℝ, |paramKernel a h (k - 1 - d) (j + d + 1) u y| ≤
          C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u) := fun u => by
        simpa [hrem_idx, τ2, c0, C1] using abs_paramKernel_le ha hM hh hrem u y
      have hpk_b : ∀ u : ℝ, |paramKernel b h (k - 1 - d) (j + d + 1) u y| ≤
          C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u) := fun u => by
        simpa [hrem_idx, τ2, c0, C1] using abs_paramKernel_le hb hM hh hrem u y
      have hpk_diff : ∀ u : ℝ, |paramKernel a h (k - 1 - d) (j + d + 1) u y -
            paramKernel b h (k - 1 - d) (j + d + 1) u y| ≤
          C3 * L * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u) := fun u => by
        simpa [hrem_idx, τ2, c0, C3] using abs_paramKernel_sub_le ha hb hM hL hab hh hrem u y
      have hint_g2 : ∀ (M_c : ℝ), 0 ≤ M_c →
          Integrable (fun u : ℝ => M_c * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))) := by
        intro M_c hMc
        refine ((integrable_gauss (mul_pos hc0 hτ1) x).const_mul (M_c * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹)).mono' ?_ ?_
        · have hc : Continuous (fun u : ℝ => M_c * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))) := by
            unfold gauss; fun_prop
          exact hc.stronglyMeasurable.aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          have hg1_nn : 0 ≤ gauss (c0 * τ1) (u - x) := gauss_nonneg (mul_pos hc0 hτ1) _
          have hg2_nn : 0 ≤ gauss (c0 * τ2) (y - u) := gauss_nonneg (mul_pos hc0 hτ2) _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hMc (mul_nonneg hg1_nn hg2_nn))]
          have hgle := gauss_le_inv_sqrt (mul_pos hc0 hτ2) (y - u)
          calc M_c * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))
              ≤ M_c * (gauss (c0 * τ1) (u - x) * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹) := by gcongr
            _ = M_c * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹ * gauss (c0 * τ1) (u - x) := by ring
      have hint_a : Integrable (fun u : ℝ => transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) := by
        refine (hint_g2 (K0 * Real.exp (lam * τ1) * (C1 * (h / Real.sqrt τ2))) (by positivity)).mono' ?_ ?_
        · exact ((hsma.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (continuous_paramKernel ha hh hrem y).stronglyMeasurable).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnna x u)]
          have h1nn : 0 ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
            mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
          calc transDens a h d j x u * |paramKernel a h (k - 1 - d) (j + d + 1) u y|
              ≤ (K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x)) *
                  (C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) :=
                mul_le_mul (hpa_bd u) (hpk_a u) (abs_nonneg _) h1nn
            _ = K0 * Real.exp (lam * τ1) * (C1 * (h / Real.sqrt τ2)) *
                  (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by ring
      have hint_b : Integrable (fun u : ℝ => transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y) := by
        refine (hint_g2 (K0 * Real.exp (lam * τ1) * (C1 * (h / Real.sqrt τ2))) (by positivity)).mono' ?_ ?_
        · exact ((hsmb.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (continuous_paramKernel hb hh hrem y).stronglyMeasurable).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnnb x u)]
          have h1nn : 0 ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
            mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
          calc transDens b h d j x u * |paramKernel b h (k - 1 - d) (j + d + 1) u y|
              ≤ (K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x)) *
                  (C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) :=
                mul_le_mul (hpb_bd u) (hpk_b u) (abs_nonneg _) h1nn
            _ = K0 * Real.exp (lam * τ1) * (C1 * (h / Real.sqrt τ2)) *
                  (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by ring
      rw [← integral_sub hint_a hint_b]
      let K_d : ℝ := (K0 * C3 + K1 * C1) * L * Real.exp (lam * τ1) * (h / Real.sqrt τ2)
      have hKd_nn : 0 ≤ K_d := by dsimp [K_d]; positivity
      have hconv : (∫ u : ℝ, gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) = gauss (c0 * τ) (y - x) := by
        rw [gauss_conv (mul_pos hc0 hτ1) (mul_pos hc0 hτ2) x y, ← mul_add, hτ12]
      have hexp_eq : Real.exp (lam * τ1) = Real.exp (lam * τ) * Real.exp (-(lam * τ2)) := by
        rw [← Real.exp_add]; congr 1; rw [← hτ12]; ring
      calc |∫ u : ℝ, (transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y -
              transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y)|
          ≤ ∫ u : ℝ, |transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y -
              transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun u : ℝ =>
                transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y -
                transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y)
        _ ≤ ∫ u : ℝ, K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by
            refine integral_mono (hint_a.sub hint_b).abs (hint_g2 K_d hKd_nn) fun u => ?_
            have hsp : transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y -
                transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y =
                transDens a h d j x u * (paramKernel a h (k - 1 - d) (j + d + 1) u y -
                  paramKernel b h (k - 1 - d) (j + d + 1) u y) +
                (transDens a h d j x u - transDens b h d j x u) *
                  paramKernel b h (k - 1 - d) (j + d + 1) u y := by ring
            rw [hsp]
            have h1nn : 0 ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
              mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
            have h2nn : 0 ≤ K1 * L * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
              mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
            have ht1 : |transDens a h d j x u * (paramKernel a h (k - 1 - d) (j + d + 1) u y -
                  paramKernel b h (k - 1 - d) (j + d + 1) u y)| ≤
                (K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x)) *
                  (C3 * L * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) := by
              rw [abs_mul, abs_of_nonneg (hnna x u)]
              exact mul_le_mul (hpa_bd u) (hpk_diff u) (abs_nonneg _) h1nn
            have ht2 : |(transDens a h d j x u - transDens b h d j x u) *
                  paramKernel b h (k - 1 - d) (j + d + 1) u y| ≤
                (K1 * L * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x)) *
                  (C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) := by
              rw [abs_mul]
              exact mul_le_mul (hdiff_d u) (hpk_b u) (abs_nonneg _) h2nn
            calc _ ≤ |transDens a h d j x u * (paramKernel a h (k - 1 - d) (j + d + 1) u y -
                      paramKernel b h (k - 1 - d) (j + d + 1) u y)| +
                    |(transDens a h d j x u - transDens b h d j x u) *
                      paramKernel b h (k - 1 - d) (j + d + 1) u y| := abs_add_le _ _
              _ ≤ _ := add_le_add ht1 ht2
              _ = K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by dsimp [K_d]; ring
        _ = K_d * gauss (c0 * τ) (y - x) := by rw [integral_const_mul, hconv]
        _ = (K0 * C3 + K1 * C1) * L * Real.exp (lam * τ) *
              (Real.exp (-(lam * τ2)) * (h / Real.sqrt τ2)) * gauss (c0 * τ) (y - x) := by
            dsimp only [K_d]; rw [hexp_eq]; ring
    have hsum_le : |∑ d ∈ Finset.range k,
          ((∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) -
           (∫ u : ℝ, transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y))| ≤
        (K0 * C3 * (3 / Real.sqrt lam) + (1 / 2 : ℝ) * K1) * L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by
      have h1 : |∑ d ∈ Finset.range k,
            ((∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) -
             (∫ u : ℝ, transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y))| ≤
          (K0 * C3 + K1 * C1) * L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) *
            ∑ d ∈ Finset.range k,
              Real.exp (-(lam * (((k - d : ℕ) : ℝ) * h))) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h)) := by
        calc _ ≤ ∑ d ∈ Finset.range k,
                |(∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) -
                 (∫ u : ℝ, transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ _ := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun d hd => ?_
              linarith [hterm_d d hd]
      have hbij : (∑ d ∈ Finset.range k,
            Real.exp (-(lam * (((k - d : ℕ) : ℝ) * h))) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) =
          ∑ r ∈ Finset.Icc 1 k, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)) := by
        refine Finset.sum_bij (fun d _ => k - d) ?_ ?_ ?_ ?_
        · intro d hd; simp only [Finset.mem_range] at hd; simp only [Finset.mem_Icc]; omega
        · intro d1 hd1 d2 hd2 h; simp only [Finset.mem_range] at hd1 hd2; omega
        · intro r hr; simp only [Finset.mem_Icc] at hr
          exact ⟨k - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro d _; rw [mul_assoc]
      have h2 := sum_exp_neg_div_sqrt_le hh hlam k
      have hfac_nn : 0 ≤ (K0 * C3 + K1 * C1) * L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) :=
        mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ) _)
      calc _ ≤ (K0 * C3 + K1 * C1) * L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) * (3 / Real.sqrt lam) := by
            rw [hbij] at h1
            exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hfac_nn)
        _ = (K0 * C3 * (3 / Real.sqrt lam) + (C1 * (3 / Real.sqrt lam)) * K1) *
              L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by ring
        _ = (K0 * C3 * (3 / Real.sqrt lam) + (1 / 2 : ℝ) * K1) *
              L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by rw [hhalf]
    have hexp_ge1 : 1 ≤ Real.exp (lam * τ) := Real.one_le_exp (by positivity)
    have hg_nn : 0 ≤ gauss (c0 * τ) (y - x) := gauss_nonneg (mul_pos hc0 hτ) _
    have htri : |(frozenDens a h k j x y - frozenDens b h k j x y) +
          (paramKernel a h k j x y - paramKernel b h k j x y) +
          ∑ d ∈ Finset.range k,
            ((∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) -
             (∫ u : ℝ, transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y))| ≤
        |frozenDens a h k j x y - frozenDens b h k j x y| +
        |paramKernel a h k j x y - paramKernel b h k j x y| +
        |∑ d ∈ Finset.range k,
          ((∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) -
           (∫ u : ℝ, transDens b h d j x u * paramKernel b h (k - 1 - d) (j + d + 1) u y))| :=
      le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
    have hfirst_le : (C2 + C3 * Real.sqrt T) * L * gauss (c0 * τ) (y - x) ≤
        (C2 + C3 * Real.sqrt T) * L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by
      have hnn1 : 0 ≤ (C2 + C3 * Real.sqrt T) * L := by positivity
      calc (C2 + C3 * Real.sqrt T) * L * gauss (c0 * τ) (y - x)
          = ((C2 + C3 * Real.sqrt T) * L * 1) * gauss (c0 * τ) (y - x) := by ring
        _ ≤ ((C2 + C3 * Real.sqrt T) * L * Real.exp (lam * τ)) * gauss (c0 * τ) (y - x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge1 hnn1) hg_nn
    have hK1_id : C2 + C3 * Real.sqrt T + K0 * C3 * (3 / Real.sqrt lam) + (1 / 2 : ℝ) * K1 = K1 := by
      dsimp [K1]; ring
    calc _ ≤ (C2 + C3 * Real.sqrt T) * L * gauss (c0 * τ) (y - x) +
            (K0 * C3 * (3 / Real.sqrt lam) + (1 / 2 : ℝ) * K1) * L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by
          linarith
      _ ≤ (C2 + C3 * Real.sqrt T) * L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) +
            (K0 * C3 * (3 / Real.sqrt lam) + (1 / 2 : ℝ) * K1) * L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by
          linarith
      _ = (C2 + C3 * Real.sqrt T + K0 * C3 * (3 / Real.sqrt lam) + (1 / 2 : ℝ) * K1) *
            L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by ring
      _ = K1 * L * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by rw [hK1_id]

lemma main_proof : OMA.R_mo_417861_R1.H1 := by
  intro T M hT hM
  let c0 : ℝ := 4 * M ^ 2
  let C1 : ℝ := 18 * M ^ 4
  let lam : ℝ := (6 * C1) ^ 2
  let K0 : ℝ := 2 * (2 * M + C1 * Real.sqrt T)
  let C2 : ℝ := 9 * M ^ 2
  let C3 : ℝ := 180 * M ^ 5
  let K1 : ℝ := 2 * (C2 + C3 * Real.sqrt T + K0 * C3 * (3 / Real.sqrt lam))
  let A : ℝ := K1 * Real.exp (lam * T) / Real.sqrt (2 * Real.pi * c0)
  let c : ℝ := 1 / (4 * c0)
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hK0 : 0 < K0 := by dsimp [K0]; positivity
  have hC2 : 0 < C2 := by dsimp [C2]; positivity
  have hC3 : 0 < C3 := by dsimp [C3]; positivity
  have hK1 : 0 < K1 := by dsimp [K1]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨A, c, hA, hc, ?_⟩
  intro a b ha hb L hL hab N t ht x
  let h : ℝ := t / ((N + 1 : ℕ) : ℝ)
  have hh : 0 < h := div_pos ht.1 (Nat.cast_pos.mpr (Nat.succ_pos N))
  have hN1_eq : ((0 + N + 1 : ℕ) : ℝ) * h = t := by
    dsimp [h]; simp only [zero_add]
    have hne : ((N + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
    field_simp [hne]
  have hN1_le : ((0 + N + 1 : ℕ) : ℝ) * h ≤ T := by rw [hN1_eq]; exact ht.2
  have hN0_le : ((0 + N : ℕ) : ℝ) * h ≤ T := by
    have : ((0 + N : ℕ) : ℝ) ≤ ((0 + N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (0 + N)
    nlinarith
  have hpa := transDens_props ha hh N 0 hN0_le
  have hpb := transDens_props hb hh N 0 hN0_le
  refine ⟨transDens a h N 0 x, transDens b h N 0 x,
    hpa.2.2.2.1 x, hpb.2.2.2.1 x, hpa.2.2.2.2 x, hpb.2.2.2.2 x, ?_, ?_, ?_⟩
  · unfold grid
    have hh' : t / (N + 1 : ℝ) = h := by dsimp [h]; push_cast; rfl
    rw [hh']
    exact backward_eq_setIntegral_transDens ha hh N 0 hN0_le x
  · unfold grid
    have hh' : t / (N + 1 : ℝ) = h := by dsimp [h]; push_cast; rfl
    rw [hh']
    exact backward_eq_setIntegral_transDens hb hh N 0 hN0_le x
  · intro y
    have hdiff := transDens_diff_bound hT hM hL ha hb hab hh N 0 hN1_le x y
    have ht_eq : ((N + 1 : ℕ) : ℝ) * h = t := by simpa using hN1_eq
    rw [ht_eq] at hdiff
    have hexp_le : Real.exp (lam * t) ≤ Real.exp (lam * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hlam.le)
    have hgauss_eq : gauss (c0 * t) (y - x) =
        (Real.sqrt (2 * Real.pi * c0))⁻¹ * (Real.sqrt t)⁻¹ * Real.exp (-(2 * c / t) * (y - x) ^ 2) := by
      unfold gauss
      have hsq : Real.sqrt (2 * Real.pi * (c0 * t)) = Real.sqrt (2 * Real.pi * c0) * Real.sqrt t := by
        rw [show 2 * Real.pi * (c0 * t) = (2 * Real.pi * c0) * t by ring,
          Real.sqrt_mul (by positivity)]
      rw [hsq, mul_inv]
      congr 2
      dsimp only [c]
      field_simp [hc0.ne', ht.1.ne']; ring
    calc |transDens a h N 0 x y - transDens b h N 0 x y|
        ≤ K1 * L * Real.exp (lam * t) * gauss (c0 * t) (y - x) := hdiff
      _ ≤ K1 * L * Real.exp (lam * T) * gauss (c0 * t) (y - x) := by
          have hg := gauss_nonneg (mul_pos hc0 ht.1) (y - x); gcongr
      _ = (A * L / Real.sqrt t) * Real.exp (-(2 * c / t) * (y - x) ^ 2) := by
          rw [hgauss_eq]; dsimp only [A]; ring

end
end OMA.P_mo_417861_R1_H1

theorem result : OMA.R_mo_417861_R1.H1 :=
  OMA.P_mo_417861_R1_H1.main_proof

end Child0

-- Adapted from proofs/mo-417861.R1.H2.lean.
namespace Child1

/-!
# Proof of `mo-417861.R1.H2`

We prove existence of the terminal-positivity Euler limit (`OMA.R_mo_417861_R1.H2`) for any
bounded uniformly elliptic spatially Lipschitz continuous diffusion coefficient via the
discrete-to-continuous parametrix Neumann expansion and dominated convergence.
-/

namespace OMA.P_mo_417861_R1_H2

open OMA.S_mo_417861 OMA.R_mo_417861_R1 MeasureTheory ProbabilityTheory Real Filter Set
open scoped Topology BigOperators

noncomputable section

-- ### Section 1: 1D Gaussian Kernel, Convolution, and Variance Derivatives

private def gauss (v w : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(w ^ 2) / (2 * v))

private lemma gauss_pos {v : ℝ} (hv : 0 < v) (w : ℝ) : 0 < gauss v w := by
  unfold gauss; positivity

private lemma gauss_nonneg {v : ℝ} (hv : 0 < v) (w : ℝ) : 0 ≤ gauss v w :=
  (gauss_pos hv w).le

private lemma gauss_le_inv_sqrt {v : ℝ} (hv : 0 < v) (w : ℝ) :
    gauss v w ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
  unfold gauss
  have hexp : Real.exp (-(w ^ 2) / (2 * v)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg w)) (by positivity)
  simpa using mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ (Real.sqrt (2 * Real.pi * v))⁻¹)

private lemma gauss_mono_var {v1 v2 : ℝ} (hv1 : 0 < v1) (hle : v1 ≤ v2) (w : ℝ) :
    gauss v1 w ≤ Real.sqrt (v2 / v1) * gauss v2 w := by
  have hv2 : 0 < v2 := lt_of_lt_of_le hv1 hle
  unfold gauss
  have hsqrt : (Real.sqrt (2 * Real.pi * v1))⁻¹ =
      Real.sqrt (v2 / v1) * (Real.sqrt (2 * Real.pi * v2))⁻¹ := by
    rw [Real.sqrt_div hv2.le]
    have h1 : Real.sqrt (2 * Real.pi * v1) = Real.sqrt (2 * Real.pi) * Real.sqrt v1 :=
      Real.sqrt_mul (by positivity) v1
    have h2 : Real.sqrt (2 * Real.pi * v2) = Real.sqrt (2 * Real.pi) * Real.sqrt v2 :=
      Real.sqrt_mul (by positivity) v2
    rw [h1, h2]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs1 : Real.sqrt v1 ≠ 0 := (Real.sqrt_pos.mpr hv1).ne'
    have hs2 : Real.sqrt v2 ≠ 0 := (Real.sqrt_pos.mpr hv2).ne'
    field_simp [hpi, hs1, hs2]
  have hexp : Real.exp (-(w ^ 2) / (2 * v1)) ≤ Real.exp (-(w ^ 2) / (2 * v2)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg w) (by positivity) (by linarith)
  calc (Real.sqrt (2 * Real.pi * v1))⁻¹ * Real.exp (-(w ^ 2) / (2 * v1))
      ≤ (Real.sqrt (2 * Real.pi * v1))⁻¹ * Real.exp (-(w ^ 2) / (2 * v2)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = Real.sqrt (v2 / v1) * ((Real.sqrt (2 * Real.pi * v2))⁻¹ * Real.exp (-(w ^ 2) / (2 * v2))) := by
        rw [hsqrt]; ring

private lemma mul_abs_gauss_le {v : ℝ} (hv : 0 < v) (w : ℝ) :
    |w| * gauss v w ≤ 2 * Real.sqrt v * gauss (2 * v) w := by
  unfold gauss
  set u : ℝ := |w| / Real.sqrt (2 * v) with hu_def
  have hu_nn : 0 ≤ u := div_nonneg (abs_nonneg w) (Real.sqrt_nonneg _)
  have hw_eq : |w| = Real.sqrt (2 * v) * u := by
    rw [hu_def, mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne']
  have hu2 : u ^ 2 = w ^ 2 / (2 * v) := by
    rw [hu_def, div_pow, sq_abs, Real.sq_sqrt (by positivity)]
  have hexp_bound : u * Real.exp (-(u ^ 2 / 2)) ≤ 1 := by
    have h1 : u ≤ 1 + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
    have h2 : 1 + u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
      have := Real.add_one_le_exp (u ^ 2 / 2); linarith
    have h3 : u ≤ Real.exp (u ^ 2 / 2) := le_trans h1 h2
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).mpr h3
  have hexp_split : Real.exp (-(w ^ 2) / (2 * v)) =
      Real.exp (-(u ^ 2 / 2)) * Real.exp (-(w ^ 2) / (2 * (2 * v))) := by
    rw [← Real.exp_add]; congr 1; rw [hu2]; ring
  have hsqrt_rel : Real.sqrt (2 * v) * (Real.sqrt (2 * Real.pi * v))⁻¹ =
      2 * Real.sqrt v * (Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ := by
    have h1 : Real.sqrt (2 * v) = Real.sqrt 2 * Real.sqrt v := Real.sqrt_mul (by norm_num) v
    have h2 : Real.sqrt (2 * Real.pi * v) = Real.sqrt (2 * Real.pi) * Real.sqrt v :=
      Real.sqrt_mul (by positivity) v
    have h3 : Real.sqrt (2 * Real.pi * (2 * v)) = Real.sqrt (2 * Real.pi) * (Real.sqrt 2 * Real.sqrt v) := by
      rw [show 2 * Real.pi * (2 * v) = (2 * Real.pi) * (2 * v) by ring,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), h1]
    rw [h1, h2, h3]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2n : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hvn : Real.sqrt v ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hpi, h2n, hvn]
    rw [hsq2]
  calc |w| * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(w ^ 2) / (2 * v)))
      = (Real.sqrt (2 * v) * (Real.sqrt (2 * Real.pi * v))⁻¹) *
          (u * Real.exp (-(u ^ 2 / 2))) * Real.exp (-(w ^ 2) / (2 * (2 * v))) := by
        rw [hw_eq, hexp_split]; ring
    _ ≤ (Real.sqrt (2 * v) * (Real.sqrt (2 * Real.pi * v))⁻¹) * 1 *
          Real.exp (-(w ^ 2) / (2 * (2 * v))) := by
        gcongr
    _ = 2 * Real.sqrt v * ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by
        rw [hsqrt_rel]; ring

private lemma gauss_eq_gaussianPDFReal {μ v : ℝ} (hv : 0 < v) (y : ℝ) :
    gauss v (y - μ) = gaussianPDFReal μ v.toNNReal y := by
  rw [gauss, gaussianPDFReal_def, Real.coe_toNNReal v hv.le]

private lemma integrable_gauss {v : ℝ} (hv : 0 < v) (x : ℝ) :
    Integrable (fun y : ℝ => gauss v (y - x)) := by
  have hrew : (fun y : ℝ => gauss v (y - x)) =
      fun y => (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(1 / (2 * v)) * (y - x) ^ 2) := by
    funext y; unfold gauss; congr 2; ring
  rw [hrew]
  exact ((integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * v))).comp_sub_right x).const_mul _

private lemma integral_gauss {v : ℝ} (hv : 0 < v) (x : ℝ) :
    (∫ y : ℝ, gauss v (y - x)) = 1 := by
  have hrew : (fun y : ℝ => gauss v (y - x)) =
      fun y => (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(1 / (2 * v)) * (y - x) ^ 2) := by
    funext y; unfold gauss; congr 2; ring
  rw [hrew, integral_const_mul,
    integral_sub_right_eq_self (fun y : ℝ => Real.exp (-(1 / (2 * v)) * y ^ 2)) x,
    integral_gaussian]
  have hdiv : Real.pi / (1 / (2 * v)) = 2 * Real.pi * v := by field_simp [hv.ne']
  rw [hdiv, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

private lemma integral_gaussianReal_eq {x v : ℝ} (hv : 0 < v) (f : ℝ → ℝ) :
    (∫ y : ℝ, f y ∂gaussianReal x v.toNNReal) = ∫ y : ℝ, gauss v (y - x) * f y := by
  have hv_ne : v.toNNReal ≠ 0 := by
    intro h
    have : (v.toNNReal : ℝ) = 0 := by rw [h]; rfl
    rw [Real.coe_toNNReal v hv.le] at this
    exact hv.ne' this
  rw [gaussianReal_of_var_ne_zero x hv_ne]
  have hmeas : Measurable (gaussianPDF x v.toNNReal) := by
    rw [gaussianPDF_def]
    exact ENNReal.measurable_ofReal.comp (by
      rw [gaussianPDFReal_def]; fun_prop)
  have hlt : ∀ᵐ y ∂volume, gaussianPDF x v.toNNReal y < ⊤ :=
    ae_of_all _ fun y => by rw [gaussianPDF_def]; exact ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [gaussianPDF_def]
  dsimp only
  rw [← gauss_eq_gaussianPDFReal hv y,
    ENNReal.toReal_ofReal (gauss_nonneg hv _), smul_eq_mul]

private lemma gauss_conv {v1 v2 : ℝ} (hv1 : 0 < v1) (hv2 : 0 < v2) (x y : ℝ) :
    (∫ z : ℝ, gauss v1 (z - x) * gauss v2 (y - z)) = gauss (v1 + v2) (y - x) := by
  have hv12 : 0 < v1 + v2 := by linarith
  let b : ℝ := (v1 + v2) / (2 * v1 * v2)
  let c : ℝ := (v2 * x + v1 * y) / (v1 + v2)
  have hb : 0 < b := by dsimp [b]; positivity
  have hsq : ∀ z : ℝ, -(z - x) ^ 2 / (2 * v1) + -(y - z) ^ 2 / (2 * v2) =
      -((y - x) ^ 2) / (2 * (v1 + v2)) + (-b * (z - c) ^ 2) := by
    intro z
    dsimp only [b, c]
    field_simp [hv1.ne', hv2.ne', hv12.ne']
    ring
  have hrew : (fun z : ℝ => gauss v1 (z - x) * gauss v2 (y - z)) =
      fun z => ((Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
        Real.exp (-((y - x) ^ 2) / (2 * (v1 + v2)))) * Real.exp (-b * (z - c) ^ 2) := by
    funext z
    unfold gauss
    calc (Real.sqrt (2 * Real.pi * v1))⁻¹ * Real.exp (-((z - x) ^ 2) / (2 * v1)) *
            ((Real.sqrt (2 * Real.pi * v2))⁻¹ * Real.exp (-((y - z) ^ 2) / (2 * v2)))
        = (Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
            (Real.exp (-((z - x) ^ 2) / (2 * v1)) * Real.exp (-((y - z) ^ 2) / (2 * v2))) := by ring
      _ = (Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
            Real.exp (-((z - x) ^ 2) / (2 * v1) + -((y - z) ^ 2) / (2 * v2)) := by rw [← Real.exp_add]
      _ = (Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
            Real.exp (-((y - x) ^ 2) / (2 * (v1 + v2)) + -b * (z - c) ^ 2) := by rw [hsq z]
      _ = ((Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
            Real.exp (-((y - x) ^ 2) / (2 * (v1 + v2)))) * Real.exp (-b * (z - c) ^ 2) := by
          rw [Real.exp_add]; ring
  rw [hrew, integral_const_mul,
    integral_sub_right_eq_self (fun z : ℝ => Real.exp (-b * z ^ 2)) c,
    integral_gaussian]
  unfold gauss
  have hconst : (Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
      Real.sqrt (Real.pi / b) = (Real.sqrt (2 * Real.pi * (v1 + v2)))⁻¹ := by
    have hpb : Real.pi / b = 2 * Real.pi * v1 * v2 / (v1 + v2) := by
      dsimp [b]; field_simp [hv1.ne', hv2.ne', hv12.ne']
    rw [hpb, Real.sqrt_div (by positivity)]
    have h1 : Real.sqrt (2 * Real.pi * v1) = Real.sqrt (2 * Real.pi) * Real.sqrt v1 :=
      Real.sqrt_mul (by positivity) v1
    have h2 : Real.sqrt (2 * Real.pi * v2) = Real.sqrt (2 * Real.pi) * Real.sqrt v2 :=
      Real.sqrt_mul (by positivity) v2
    have h3 : Real.sqrt (2 * Real.pi * (v1 + v2)) = Real.sqrt (2 * Real.pi) * Real.sqrt (v1 + v2) :=
      Real.sqrt_mul (by positivity) (v1 + v2)
    have h4 : Real.sqrt (2 * Real.pi * v1 * v2) = Real.sqrt (2 * Real.pi) * Real.sqrt v1 * Real.sqrt v2 := by
      rw [Real.sqrt_mul (by positivity) v2, Real.sqrt_mul (by positivity) v1]
    rw [h1, h2, h3, h4]
    have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hs1 : Real.sqrt v1 ≠ 0 := (Real.sqrt_pos.mpr hv1).ne'
    have hs2 : Real.sqrt v2 ≠ 0 := (Real.sqrt_pos.mpr hv2).ne'
    have hs12 : Real.sqrt (v1 + v2) ≠ 0 := (Real.sqrt_pos.mpr hv12).ne'
    field_simp [hpi, hs1, hs2, hs12]
  calc (Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
          Real.exp (-((y - x) ^ 2) / (2 * (v1 + v2))) * Real.sqrt (Real.pi / b)
      = ((Real.sqrt (2 * Real.pi * v1))⁻¹ * (Real.sqrt (2 * Real.pi * v2))⁻¹ *
          Real.sqrt (Real.pi / b)) * Real.exp (-((y - x) ^ 2) / (2 * (v1 + v2))) := by ring
    _ = (Real.sqrt (2 * Real.pi * (v1 + v2)))⁻¹ * Real.exp (-((y - x) ^ 2) / (2 * (v1 + v2))) := by
        rw [hconst]

private def dgauss (v w : ℝ) : ℝ :=
  ((w ^ 2 - v) / (2 * v ^ 2)) * gauss v w

private def ddgauss (v w : ℝ) : ℝ :=
  (((w ^ 2 / (2 * v)) ^ 2 - 3 * (w ^ 2 / (2 * v)) + 3 / 4) / v ^ 2) * gauss v w

private lemma hasDerivAt_gauss {v : ℝ} (hv : 0 < v) (w : ℝ) :
    HasDerivAt (fun t : ℝ => gauss t w) (dgauss v w) v := by
  have h2piv : 0 < 2 * Real.pi * v := by positivity
  have h1 : HasDerivAt (fun t : ℝ => (Real.sqrt (2 * Real.pi * t))⁻¹)
      (-((2 * Real.pi) / (2 * Real.sqrt (2 * Real.pi * v))) / (Real.sqrt (2 * Real.pi * v)) ^ 2) v := by
    have hlin : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) v :=
      ((hasDerivAt_id v).const_mul (2 * Real.pi)).congr_deriv (mul_one _)
    have hsq : HasDerivAt (fun t : ℝ => Real.sqrt (2 * Real.pi * t))
        ((2 * Real.pi) / (2 * Real.sqrt (2 * Real.pi * v))) v :=
      hlin.sqrt h2piv.ne'
    exact hsq.inv (Real.sqrt_pos.mpr h2piv).ne'
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-(w ^ 2) / (2 * t)))
      (Real.exp (-(w ^ 2) / (2 * v)) * (w ^ 2 / (2 * v ^ 2))) v := by
    have hdiv : HasDerivAt (fun t : ℝ => -(w ^ 2) / (2 * t)) (w ^ 2 / (2 * v ^ 2)) v := by
      have hden : HasDerivAt (fun t : ℝ => 2 * t) 2 v :=
        ((hasDerivAt_id v).const_mul 2).congr_deriv (mul_one _)
      have hq := (hasDerivAt_const v (-(w ^ 2))).div hden (by positivity : 2 * v ≠ 0)
      exact hq.congr_deriv (by field_simp [hv.ne']; ring)
    exact hdiv.exp
  have hprod : HasDerivAt (fun t : ℝ => gauss t w) _ v := h1.mul h2
  refine hprod.congr_deriv ?_
  unfold dgauss gauss
  have hsq_sq : (Real.sqrt (2 * Real.pi * v)) ^ 2 = 2 * Real.pi * v := Real.sq_sqrt h2piv.le
  have hs_ne : Real.sqrt (2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.mpr h2piv).ne'
  rw [hsq_sq]
  field_simp [hv.ne', Real.pi_pos.ne', hs_ne]
  ring

private lemma hasDerivAt_dgauss {v : ℝ} (hv : 0 < v) (w : ℝ) :
    HasDerivAt (fun t : ℝ => dgauss t w) (ddgauss v w) v := by
  have hcoef : HasDerivAt (fun t : ℝ => (w ^ 2 - t) / (2 * t ^ 2))
      (((-1) * (2 * v ^ 2) - (w ^ 2 - v) * (4 * v)) / (2 * v ^ 2) ^ 2) v := by
    have hnum : HasDerivAt (fun t : ℝ => w ^ 2 - t) (-1) v :=
      ((hasDerivAt_const v (w ^ 2)).sub (hasDerivAt_id v)).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * v) v :=
      ((hasDerivAt_pow 2 v).const_mul 2).congr_deriv (by norm_num; ring)
    exact hnum.div hden (by positivity : 2 * v ^ 2 ≠ 0)
  have hprod : HasDerivAt (fun t : ℝ => dgauss t w) _ v := hcoef.mul (hasDerivAt_gauss hv w)
  refine hprod.congr_deriv ?_
  unfold ddgauss dgauss
  field_simp [hv.ne']
  ring

private lemma abs_dgauss_le {v : ℝ} (hv : 0 < v) (w : ℝ) :
    |dgauss v w| ≤ (3 / v) * gauss (2 * v) w := by
  unfold dgauss gauss
  set s : ℝ := w ^ 2 / (2 * v) with hs_def
  have hs_nn : 0 ≤ s := by positivity
  have hcoef : |(w ^ 2 - v) / (2 * v ^ 2)| ≤ (s + 1 / 2) / v := by
    rw [show (w ^ 2 - v) / (2 * v ^ 2) = (s - 1 / 2) / v by rw [hs_def]; field_simp [hv.ne']]
    rw [abs_div, abs_of_pos hv]
    gcongr
    calc |s - 1 / 2| ≤ |s| + |1 / 2| := abs_sub s (1 / 2)
      _ = s + 1 / 2 := by rw [abs_of_nonneg hs_nn, abs_of_nonneg (by norm_num)]
  have hexp_bound : (s + 1 / 2) * Real.exp (-(s / 2)) ≤ 2 := by
    have h1 : s + 1 / 2 ≤ 2 * (1 + s / 2) := by linarith
    have h2 : 1 + s / 2 ≤ Real.exp (s / 2) := by
      have := Real.add_one_le_exp (s / 2); linarith
    have h3 : s + 1 / 2 ≤ 2 * Real.exp (s / 2) := le_trans h1 (by linarith)
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr h3
  have hexp_split : Real.exp (-(w ^ 2) / (2 * v)) =
      Real.exp (-(s / 2)) * Real.exp (-(w ^ 2) / (2 * (2 * v))) := by
    rw [← Real.exp_add]; congr 1; rw [hs_def]; ring
  have hsqrt_rel : (Real.sqrt (2 * Real.pi * v))⁻¹ =
      Real.sqrt 2 * (Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ := by
    rw [show 2 * Real.pi * (2 * v) = 2 * (2 * Real.pi * v) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) (2 * Real.pi * v)]
    have h1 : Real.sqrt (2 * Real.pi * v) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [h1, h2]
  have h2sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))),
    abs_of_pos (Real.exp_pos _)]
  calc |(w ^ 2 - v) / (2 * v ^ 2)| * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(w ^ 2) / (2 * v)))
      ≤ ((s + 1 / 2) / v) * ((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(w ^ 2) / (2 * v))) := by
        gcongr
    _ = ((s + 1 / 2) * Real.exp (-(s / 2))) * (Real.sqrt 2 / v) *
          ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by
        rw [hexp_split, hsqrt_rel]; ring
    _ ≤ 2 * (Real.sqrt 2 / v) *
          ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by
        gcongr
    _ = (2 * Real.sqrt 2 / v) *
          ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by ring
    _ ≤ (3 / v) * ((Real.sqrt (2 * Real.pi * (2 * v)))⁻¹ * Real.exp (-(w ^ 2) / (2 * (2 * v)))) := by
        gcongr

private lemma abs_gauss_sub_le {v1 v2 a b : ℝ} (ha : 0 < a)
    (hv1 : v1 ∈ Icc a b) (hv2 : v2 ∈ Icc a b) (w : ℝ) :
    |gauss v1 w - gauss v2 w| ≤
      ((3 / a) * Real.sqrt (b / a) * gauss (2 * b) w) * |v1 - v2| := by
  have hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s : ℝ => gauss s w) (dgauss t w) (Icc a b) t :=
    fun t ht => (hasDerivAt_gauss (lt_of_lt_of_le ha ht.1) w).hasDerivWithinAt
  have hbound : ∀ t ∈ Icc a b, ‖dgauss t w‖ ≤ (3 / a) * Real.sqrt (b / a) * gauss (2 * b) w := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    rw [Real.norm_eq_abs]
    calc |dgauss t w|
        ≤ (3 / t) * gauss (2 * t) w := abs_dgauss_le ht_pos w
      _ ≤ (3 / a) * (Real.sqrt ((2 * b) / (2 * t)) * gauss (2 * b) w) :=
          mul_le_mul (div_le_div_of_nonneg_left (by norm_num) ha ht.1)
            (gauss_mono_var (by positivity) (by linarith [ht.2]) w)
            (gauss_nonneg (by positivity) w) (by positivity)
      _ ≤ (3 / a) * (Real.sqrt (b / a) * gauss (2 * b) w) := by
          have hdiv : (2 * b) / (2 * t) = b / t := by field_simp [ht_pos.ne']
          rw [hdiv]
          have hbt : b / t ≤ b / a := div_le_div_of_nonneg_left (le_trans ha.le (le_trans ht.1 ht.2)) ha ht.1
          have hsqrt : Real.sqrt (b / t) ≤ Real.sqrt (b / a) := Real.sqrt_le_sqrt hbt
          have hg : 0 ≤ gauss (2 * b) w := gauss_nonneg (by linarith [ht.1, ht.2]) w
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsqrt hg) (by positivity)
      _ = (3 / a) * Real.sqrt (b / a) * gauss (2 * b) w := by ring
  simpa only [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound (convex_Icc a b) hv2 hv1

private lemma gauss_sub_eq_integral {v1 v2 : ℝ} (hv1 : 0 < v1) (hv2 : 0 < v2) (w : ℝ) :
    gauss v1 w - gauss v2 w =
      ∫ θ in (0 : ℝ)..1, (v1 - v2) * dgauss (v2 + θ * (v1 - v2)) w := by
  have hpos : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, 0 < v2 + θ * (v1 - v2) := by
    intro θ hθ
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
    by_cases h12 : v1 ≤ v2 <;> nlinarith [hθ.1, hθ.2]
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => gauss (v2 + s * (v1 - v2)) w)
        ((v1 - v2) * dgauss (v2 + θ * (v1 - v2)) w) θ := by
    intro θ hθ
    have hlin : HasDerivAt (fun s : ℝ => v2 + s * (v1 - v2)) (v1 - v2) θ :=
      ((hasDerivAt_const θ v2).add ((hasDerivAt_id θ).mul_const (v1 - v2))).congr_deriv (by ring)
    exact ((hasDerivAt_gauss (hpos θ hθ) w).comp θ hlin).congr_deriv (mul_comm _ _)
  have hcont : ContinuousOn (fun θ : ℝ => (v1 - v2) * dgauss (v2 + θ * (v1 - v2)) w) (Set.uIcc 0 1) := by
    intro θ hθ
    have hp := hpos θ hθ
    have hlin : ContinuousAt (fun s : ℝ => v2 + s * (v1 - v2)) θ := by fun_prop
    have hd : ContinuousAt (fun t : ℝ => dgauss t w) (v2 + θ * (v1 - v2)) :=
      (hasDerivAt_dgauss hp w).continuousAt
    have hcomp : ContinuousAt (fun s : ℝ => dgauss (v2 + s * (v1 - v2)) w) θ :=
      ContinuousAt.comp (f := fun s : ℝ => v2 + s * (v1 - v2)) (g := fun t : ℝ => dgauss t w) hd hlin
    exact (continuousAt_const.mul hcomp).continuousWithinAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)
  simpa using hint.symm

-- ### Section 2: Elementary Exponentially-Weighted Finite Sum Bound

private lemma sum_exp_neg_div_sqrt_le {h lam : ℝ} (hh : 0 < h) (hlam : 0 < lam) (K : ℕ) :
    (∑ r ∈ Finset.Icc 1 K, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))) ≤
      3 / Real.sqrt lam := by
  let R0 : ℕ := Nat.floor (1 / (lam * h))
  let M1 : ℕ := min K R0
  have hsplit : ∑ r ∈ Finset.Icc 1 K, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)) =
      (∑ r ∈ Finset.Icc 1 M1, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))) +
      (∑ r ∈ Finset.Icc (M1 + 1) K, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))) := by
    have hdisj : Disjoint (Finset.Icc 1 M1) (Finset.Icc (M1 + 1) K) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Icc] at hx1 hx2; omega
    have hunion : Finset.Icc 1 K = Finset.Icc 1 M1 ∪ Finset.Icc (M1 + 1) K := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj]
  rw [hsplit]
  have hpart1 : (∑ r ∈ Finset.Icc 1 M1, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))) ≤
      2 / Real.sqrt lam := by
    have hterm : ∀ r ∈ Finset.Icc 1 M1,
        Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)) ≤
          2 * Real.sqrt h * (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
      have hexp1 : Real.exp (-(lam * (r : ℝ) * h)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [mul_pos hlam hh]
      have hsq_diff : Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ) =
          1 / (Real.sqrt (r : ℝ) + Real.sqrt ((r - 1 : ℕ) : ℝ)) := by
        have hpos_sum : 0 < Real.sqrt (r : ℝ) + Real.sqrt ((r - 1 : ℕ) : ℝ) :=
          add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hr_pos) (Real.sqrt_nonneg _)
        rw [eq_div_iff hpos_sum.ne']
        have h1 : Real.sqrt (r : ℝ) ^ 2 = (r : ℝ) := Real.sq_sqrt hr_pos.le
        have h2 : Real.sqrt ((r - 1 : ℕ) : ℝ) ^ 2 = ((r - 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
        have h3 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
          rw [Nat.cast_sub hr1, Nat.cast_one]
        nlinarith
      have hden_le : Real.sqrt (r : ℝ) + Real.sqrt ((r - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (r : ℝ) := by
        have : Real.sqrt ((r - 1 : ℕ) : ℝ) ≤ Real.sqrt (r : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le r 1)
        linarith
      have hinv : 1 / (2 * Real.sqrt (r : ℝ)) ≤ Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ) := by
        rw [hsq_diff]
        exact one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hr_pos) (Real.sqrt_nonneg _))
          hden_le
      have hrewrite : h / Real.sqrt ((r : ℝ) * h) = 2 * Real.sqrt h * (1 / (2 * Real.sqrt (r : ℝ))) := by
        rw [Real.sqrt_mul hr_pos.le]
        have hsh : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
        have hsr : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
        have hsqh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
        field_simp [hsh, hsr]
        linarith
      calc Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))
          ≤ 1 * (h / Real.sqrt ((r : ℝ) * h)) := by gcongr
        _ = 2 * Real.sqrt h * (1 / (2 * Real.sqrt (r : ℝ))) := by rw [one_mul, hrewrite]
        _ ≤ 2 * Real.sqrt h * (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) := by gcongr
    have htele : (∑ r ∈ Finset.Icc 1 M1, (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ))) =
        Real.sqrt (M1 : ℝ) := by
      have hbij : ∑ r ∈ Finset.Icc 1 M1, (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) =
          ∑ k ∈ Finset.range M1, (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        refine Finset.sum_bij (fun r _ => r - 1) ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
        · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_Icc] at hr1 hr2; omega
        · intro k hk; simp only [Finset.mem_range] at hk
          exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro r hr; simp only [Finset.mem_Icc] at hr
          rw [show r - 1 + 1 = r by omega]
      rw [hbij, Finset.sum_range_sub (fun k : ℕ => Real.sqrt (k : ℝ))]
      simp
    calc (∑ r ∈ Finset.Icc 1 M1, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)))
        ≤ ∑ r ∈ Finset.Icc 1 M1, 2 * Real.sqrt h * (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = 2 * Real.sqrt h * ∑ r ∈ Finset.Icc 1 M1, (Real.sqrt (r : ℝ) - Real.sqrt ((r - 1 : ℕ) : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = 2 * Real.sqrt h * Real.sqrt (M1 : ℝ) := by rw [htele]
      _ = 2 * Real.sqrt ((M1 : ℝ) * h) := by rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
      _ ≤ 2 * Real.sqrt (1 / lam) := by
          gcongr
          have hM1 : (M1 : ℝ) ≤ (R0 : ℝ) := Nat.cast_le.mpr (min_le_right K R0)
          have hR0 : (R0 : ℝ) ≤ 1 / (lam * h) := Nat.floor_le (by positivity)
          have h1 : (M1 : ℝ) * h ≤ (1 / (lam * h)) * h := mul_le_mul_of_nonneg_right (le_trans hM1 hR0) hh.le
          rwa [show (1 / (lam * h)) * h = 1 / lam by field_simp [hlam.ne', hh.ne']] at h1
      _ = 2 / Real.sqrt lam := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
  have hpart2 : (∑ r ∈ Finset.Icc (M1 + 1) K, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))) ≤
      1 / Real.sqrt lam := by
    by_cases hKM : K ≤ M1
    · have hemp : Finset.Icc (M1 + 1) K = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]; positivity
    · have hM1_eq : M1 = R0 := min_eq_right (by omega)
      have hterm : ∀ r ∈ Finset.Icc (M1 + 1) K,
          Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)) ≤
            (1 / Real.sqrt lam) *
              (Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h))) := by
        intro r hr
        have hr1 : M1 + 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hr_gt : 1 / (lam * h) < (r : ℝ) := by
          have hfl := Nat.lt_floor_add_one (1 / (lam * h))
          have hr_ge : (R0 + 1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : R0 + 1 ≤ r)
          linarith
        have hrh_gt : 1 / lam < (r : ℝ) * h := by
          have := mul_lt_mul_of_pos_right hr_gt hh
          rwa [show 1 / (lam * h) * h = 1 / lam by field_simp [hlam.ne', hh.ne']] at this
        have hinv_sqrt : 1 / Real.sqrt ((r : ℝ) * h) ≤ Real.sqrt lam := by
          have h1 : Real.sqrt (1 / lam) ≤ Real.sqrt ((r : ℝ) * h) := Real.sqrt_le_sqrt hrh_gt.le
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one] at h1
          have h2 := one_div_le_one_div_of_le (by positivity : 0 < 1 / Real.sqrt lam) h1
          simpa using h2
        have hexp_diff : Real.exp (-(lam * (r : ℝ) * h)) * (lam * h) ≤
            Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h)) := by
          have hadd := Real.add_one_le_exp (lam * h)
          have hmul := mul_le_mul_of_nonneg_left (show lam * h ≤ Real.exp (lam * h) - 1 by linarith)
            (Real.exp_pos (-(lam * (r : ℝ) * h))).le
          have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
          have hprod : Real.exp (-(lam * (r : ℝ) * h)) * (Real.exp (lam * h) - 1) =
              Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h)) := by
            rw [mul_sub, mul_one, ← Real.exp_add, hcast]; congr 2; ring
          rwa [hprod] at hmul
        have hsqrt_lam : Real.sqrt lam / lam = 1 / Real.sqrt lam := by
          have hs : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
          have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
          field_simp [hs, hlam.ne']; linarith
        calc Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h))
            = Real.exp (-(lam * (r : ℝ) * h)) * h * (1 / Real.sqrt ((r : ℝ) * h)) := by ring
          _ ≤ Real.exp (-(lam * (r : ℝ) * h)) * h * Real.sqrt lam := by gcongr
          _ = (Real.sqrt lam / lam) * (Real.exp (-(lam * (r : ℝ) * h)) * (lam * h)) := by
              field_simp [hlam.ne']
          _ = (1 / Real.sqrt lam) * (Real.exp (-(lam * (r : ℝ) * h)) * (lam * h)) := by rw [hsqrt_lam]
          _ ≤ (1 / Real.sqrt lam) *
                (Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h))) := by
              gcongr
      have htele : (∑ r ∈ Finset.Icc (M1 + 1) K,
            (Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h)))) =
          Real.exp (-(lam * (M1 : ℝ) * h)) - Real.exp (-(lam * (K : ℝ) * h)) := by
        let g : ℕ → ℝ := fun k => -Real.exp (-(lam * ((M1 + k : ℕ) : ℝ) * h))
        have hbij : ∑ r ∈ Finset.Icc (M1 + 1) K,
              (Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h))) =
            ∑ k ∈ Finset.range (K - M1), (g (k + 1) - g k) := by
          refine Finset.sum_bij (fun r _ => r - (M1 + 1)) ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_Icc] at hr; simp only [Finset.mem_range]; omega
          · intro r1 hr1 r2 hr2 h; simp only [Finset.mem_Icc] at hr1 hr2; omega
          · intro k hk; simp only [Finset.mem_range] at hk
            exact ⟨M1 + 1 + k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro r hr; simp only [Finset.mem_Icc] at hr
            dsimp only [g]
            have h1 : M1 + (r - (M1 + 1) + 1) = r := by omega
            have h2 : M1 + (r - (M1 + 1)) = r - 1 := by omega
            rw [h1, h2]; ring
        rw [hbij, Finset.sum_range_sub g]
        dsimp only [g]
        have h1 : M1 + (K - M1) = K := by omega
        rw [h1, add_zero]; ring
      calc (∑ r ∈ Finset.Icc (M1 + 1) K, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)))
          ≤ ∑ r ∈ Finset.Icc (M1 + 1) K, (1 / Real.sqrt lam) *
              (Real.exp (-(lam * ((r - 1 : ℕ) : ℝ) * h)) - Real.exp (-(lam * (r : ℝ) * h))) :=
            Finset.sum_le_sum hterm
        _ = (1 / Real.sqrt lam) *
              (Real.exp (-(lam * (M1 : ℝ) * h)) - Real.exp (-(lam * (K : ℝ) * h))) := by
            rw [← Finset.mul_sum, htele]
        _ ≤ (1 / Real.sqrt lam) * 1 := by
            gcongr
            have h1 : Real.exp (-(lam * (M1 : ℝ) * h)) ≤ 1 := by
              rw [Real.exp_le_one_iff]; nlinarith [mul_pos hlam hh, Nat.cast_nonneg (α := ℝ) M1]
            have h2 : 0 < Real.exp (-(lam * (K : ℝ) * h)) := Real.exp_pos _
            linarith
        _ = 1 / Real.sqrt lam := mul_one _
  have hsum3 : 2 / Real.sqrt lam + 1 / Real.sqrt lam = 3 / Real.sqrt lam := by ring
  linarith

-- ### Section 3: Exact Discrete Transition Density and Chapman--Kolmogorov Identity

private def stepVar (a : Coeff) (h : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  h * (a ((j : ℝ) * h) x) ^ 2

private def stepDens (a : Coeff) (h : ℝ) (j : ℕ) (x y : ℝ) : ℝ :=
  gauss (stepVar a h j x) (y - x)

private def transDens (a : Coeff) (h : ℝ) : ℕ → ℕ → ℝ → ℝ → ℝ
  | 0, j, x, y => stepDens a h j x y
  | k + 1, j, x, y => ∫ z : ℝ, stepDens a h j x z * transDens a h k (j + 1) z y

private lemma stepVar_bounds {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x : ℝ) :
    h ≤ stepVar a h j x ∧ stepVar a h j x ≤ M ^ 2 * h := by
  have hmem : (j : ℝ) * h ∈ Icc 0 T := ⟨by positivity, hj⟩
  have ⟨hlo, hhi⟩ := (ha.2 _ hmem).1 x
  unfold stepVar
  have ha1 : 1 ≤ (a ((j : ℝ) * h) x) ^ 2 := by nlinarith
  have haM : (a ((j : ℝ) * h) x) ^ 2 ≤ M ^ 2 := by nlinarith
  constructor <;> nlinarith

private lemma stepVar_pos {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x : ℝ) : 0 < stepVar a h j x :=
  lt_of_lt_of_le hh (stepVar_bounds ha hh hj x).1

private lemma stepDens_nonneg {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x y : ℝ) : 0 ≤ stepDens a h j x y :=
  gauss_nonneg (stepVar_pos ha hh hj x) (y - x)

private lemma stepDens_le {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x y : ℝ) :
    stepDens a h j x y ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ := by
  have hlo := (stepVar_bounds ha hh hj x).1
  calc stepDens a h j x y
      ≤ (Real.sqrt (2 * Real.pi * stepVar a h j x))⁻¹ := gauss_le_inv_sqrt (lt_of_lt_of_le hh hlo) _
    _ ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ := by
        gcongr

private lemma continuous_stepDens {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) :
    Continuous (fun p : ℝ × ℝ => stepDens a h j p.1 p.2) := by
  have ha_cont : Continuous (fun x : ℝ => a ((j : ℝ) * h) x) :=
    ha.1.comp (continuous_const.prodMk continuous_id)
  have hvar_cont : Continuous (fun x : ℝ => stepVar a h j x) := by
    unfold stepVar; fun_prop
  have hvar_pos : ∀ x : ℝ, 0 < stepVar a h j x := stepVar_pos ha hh hj
  unfold stepDens gauss
  have h1 : Continuous (fun p : ℝ × ℝ => (Real.sqrt (2 * Real.pi * stepVar a h j p.1))⁻¹) :=
    (Continuous.sqrt (continuous_const.mul (hvar_cont.comp continuous_fst))).inv₀
      (fun p => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hvar_pos p.1))).ne')
  have h2 : Continuous (fun p : ℝ × ℝ => Real.exp (-((p.2 - p.1) ^ 2) / (2 * stepVar a h j p.1))) :=
    Real.continuous_exp.comp
      ((((continuous_snd.sub continuous_fst).pow 2).neg).div
        (continuous_const.mul (hvar_cont.comp continuous_fst))
        (fun p => (mul_pos (by norm_num) (hvar_pos p.1)).ne'))
  exact h1.mul h2

private lemma integrable_stepDens_right {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x : ℝ) :
    Integrable (fun y : ℝ => stepDens a h j x y) :=
  integrable_gauss (stepVar_pos ha hh hj x) x

private lemma integral_stepDens_right {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x : ℝ) :
    (∫ y : ℝ, stepDens a h j x y) = 1 :=
  integral_gauss (stepVar_pos ha hh hj x) x

private lemma stepDens_le_gauss_max {T M : ℝ} {a : Coeff} (ha : regular T M a) (hM : 1 ≤ M)
    {h : ℝ} (hh : 0 < h) {j : ℕ} (hj : (j : ℝ) * h ≤ T) (x y : ℝ) :
    stepDens a h j x y ≤ M * gauss (M ^ 2 * h) (y - x) := by
  have ⟨hlo, hhi⟩ := stepVar_bounds ha hh hj x
  calc stepDens a h j x y
      ≤ Real.sqrt ((M ^ 2 * h) / stepVar a h j x) * gauss (M ^ 2 * h) (y - x) :=
        gauss_mono_var (lt_of_lt_of_le hh hlo) hhi (y - x)
    _ ≤ M * gauss (M ^ 2 * h) (y - x) := by
        refine mul_le_mul_of_nonneg_right ?_ (gauss_nonneg (by positivity) _)
        have h1 : (M ^ 2 * h) / stepVar a h j x ≤ M ^ 2 := by
          rw [div_le_iff₀ (lt_of_lt_of_le hh hlo)]
          nlinarith
        calc Real.sqrt ((M ^ 2 * h) / stepVar a h j x)
            ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt h1
          _ = M := Real.sqrt_sq (by linarith)

private lemma transDens_props {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h) :
    ∀ (k j : ℕ), ((j + k : ℕ) : ℝ) * h ≤ T →
      (∀ x y, 0 ≤ transDens a h k j x y) ∧
      (∀ x y, transDens a h k j x y ≤ (Real.sqrt (2 * Real.pi * h))⁻¹) ∧
      StronglyMeasurable (fun p : ℝ × ℝ => transDens a h k j p.1 p.2) ∧
      (∀ x, Integrable (fun y : ℝ => transDens a h k j x y)) ∧
      (∀ x, (∫ y : ℝ, transDens a h k j x y) = 1) := by
  intro k
  induction k with
  | zero =>
    intro j hj
    have hj' : (j : ℝ) * h ≤ T := by simpa using hj
    refine ⟨stepDens_nonneg ha hh hj', stepDens_le ha hh hj',
      (continuous_stepDens ha hh hj').stronglyMeasurable,
      integrable_stepDens_right ha hh hj', integral_stepDens_right ha hh hj'⟩
  | succ k ih =>
    intro j hj
    have hj0 : (j : ℝ) * h ≤ T := by
      have : (j : ℝ) ≤ ((j + (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right j (k + 1)
      nlinarith
    have hjk : (((j + 1) + k : ℕ) : ℝ) * h ≤ T := by
      have : (j + 1) + k = j + (k + 1) := by omega
      rwa [this]
    obtain ⟨hnn, hle, hsm, hint, hone⟩ := ih (j + 1) hjk
    have hnn' : ∀ x y, 0 ≤ transDens a h (k + 1) j x y := fun x y => by
      unfold transDens
      exact integral_nonneg fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn z y)
    have hle' : ∀ x y, transDens a h (k + 1) j x y ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ := fun x y => by
      unfold transDens
      have hint_z : Integrable (fun z : ℝ => stepDens a h j x z * transDens a h k (j + 1) z y) := by
        refine ((integrable_stepDens_right ha hh hj0 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
        · exact (((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
            (hsm.comp_measurable (measurable_id.prodMk measurable_const))).aestronglyMeasurable
        · refine ae_of_all _ fun z => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn z y))]
          exact mul_le_mul_of_nonneg_left (hle z y) (stepDens_nonneg ha hh hj0 x z)
      calc (∫ z : ℝ, stepDens a h j x z * transDens a h k (j + 1) z y)
          ≤ ∫ z : ℝ, stepDens a h j x z * (Real.sqrt (2 * Real.pi * h))⁻¹ :=
            integral_mono hint_z ((integrable_stepDens_right ha hh hj0 x).mul_const _)
              fun z => mul_le_mul_of_nonneg_left (hle z y) (stepDens_nonneg ha hh hj0 x z)
        _ = (∫ z : ℝ, stepDens a h j x z) * (Real.sqrt (2 * Real.pi * h))⁻¹ := integral_mul_const _ _
        _ = (Real.sqrt (2 * Real.pi * h))⁻¹ := by rw [integral_stepDens_right ha hh hj0 x, one_mul]
    have hsm' : StronglyMeasurable (fun p : ℝ × ℝ => transDens a h (k + 1) j p.1 p.2) := by
      have hjoint : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ =>
          stepDens a h j q.1.1 q.2 * transDens a h k (j + 1) q.2 q.1.2) :=
        ((continuous_stepDens ha hh hj0).stronglyMeasurable.comp_measurable
          ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (hsm.comp_measurable (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      exact hjoint.integral_prod_right
    have hlint : ∀ x, ∫⁻ y : ℝ, ENNReal.ofReal (transDens a h (k + 1) j x y) = 1 := by
      intro x
      have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (stepDens a h j x p.1 * transDens a h k (j + 1) p.1 p.2)) :=
        ENNReal.measurable_ofReal.comp
          ((((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).measurable.comp
            measurable_fst).mul hsm.measurable)
      have hinner : ∀ y : ℝ, ENNReal.ofReal (transDens a h (k + 1) j x y) =
          ∫⁻ z : ℝ, ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z y) := by
        intro y
        simp only [transDens]
        have hint_z : Integrable (fun z : ℝ => stepDens a h j x z * transDens a h k (j + 1) z y) := by
          refine ((integrable_stepDens_right ha hh hj0 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
          · exact (((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
              (hsm.comp_measurable (measurable_id.prodMk measurable_const))).aestronglyMeasurable
          · refine ae_of_all _ fun z => ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn z y))]
            exact mul_le_mul_of_nonneg_left (hle z y) (stepDens_nonneg ha hh hj0 x z)
        exact ofReal_integral_eq_lintegral_ofReal hint_z
          (ae_of_all _ fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn z y))
      simp_rw [hinner]
      rw [lintegral_lintegral_swap (f := fun y z => ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z y))
        (hmeas_prod.comp measurable_swap).aemeasurable]
      have hstep_y : ∀ z : ℝ,
          (∫⁻ y : ℝ, ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z y)) =
          ENNReal.ofReal (stepDens a h j x z) := by
        intro z
        simp_rw [ENNReal.ofReal_mul (stepDens_nonneg ha hh hj0 x z)]
        rw [lintegral_const_mul (f := fun y => ENNReal.ofReal (transDens a h k (j + 1) z y)) _
          (ENNReal.measurable_ofReal.comp (hsm.measurable.comp (measurable_const.prodMk measurable_id)))]
        rw [← ofReal_integral_eq_lintegral_ofReal (hint z) (ae_of_all _ fun y => hnn z y),
          hone z, ENNReal.ofReal_one, mul_one]
      simp_rw [hstep_y]
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_stepDens_right ha hh hj0 x)
        (ae_of_all _ fun z => stepDens_nonneg ha hh hj0 x z),
        integral_stepDens_right ha hh hj0 x, ENNReal.ofReal_one]
    have hint' : ∀ x, Integrable (fun y : ℝ => transDens a h (k + 1) j x y) := fun x => by
      refine ⟨(hsm'.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => hnn' x y), hlint x]
      exact ENNReal.one_lt_top
    have hone' : ∀ x, (∫ y : ℝ, transDens a h (k + 1) j x y) = 1 := fun x => by
      have h1 := ofReal_integral_eq_lintegral_ofReal (hint' x) (ae_of_all _ fun y => hnn' x y)
      rw [hlint x, ← ENNReal.ofReal_one] at h1
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (hnn' x)) zero_le_one).mp h1
    exact ⟨hnn', hle', hsm', hint', hone'⟩

private lemma backward_eq_setIntegral_transDens {T M : ℝ} {a : Coeff} (ha : regular T M a)
    {h : ℝ} (hh : 0 < h) :
    ∀ (k j : ℕ), ((j + k : ℕ) : ℝ) * h ≤ T → ∀ x : ℝ,
      backward a h (k + 1) j x = ∫ y in Ioi (0 : ℝ), transDens a h k j x y := by
  intro k
  induction k with
  | zero =>
    intro j hj x
    have hj' : (j : ℝ) * h ≤ T := by simpa using hj
    simp only [backward, transDens]
    have hvar : 0 < h * (a ((j : ℝ) * h) x) ^ 2 := stepVar_pos ha hh hj' x
    rw [integral_gaussianReal_eq hvar]
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : 0 < y <;> simp [Set.indicator, hy, stepDens, stepVar]
  | succ k ih =>
    intro j hj x
    have hj0 : (j : ℝ) * h ≤ T := by
      have : (j : ℝ) ≤ ((j + (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right j (k + 1)
      nlinarith
    have hjk : (((j + 1) + k : ℕ) : ℝ) * h ≤ T := by
      have : (j + 1) + k = j + (k + 1) := by omega
      rwa [this]
    obtain ⟨hnn, hle, hsm, hint, _⟩ := transDens_props ha hh k (j + 1) hjk
    obtain ⟨hnn', _, _, hint', _⟩ := transDens_props ha hh (k + 1) j hj
    have hlhs : backward a h (k + 2) j x =
        ∫ z : ℝ, stepDens a h j x z * (∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y) := by
      change (∫ z : ℝ, backward a h (k + 1) (j + 1) z ∂gaussianReal x (h * (a ((j : ℝ) * h) x) ^ 2).toNNReal) = _
      have hvar : 0 < h * (a ((j : ℝ) * h) x) ^ 2 := stepVar_pos ha hh hj0 x
      rw [integral_gaussianReal_eq hvar]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [ih (j + 1) hjk z]; rfl
    rw [hlhs]
    have h_eq_ofReal : ENNReal.ofReal (∫ z : ℝ, stepDens a h j x z * (∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y)) =
        ENNReal.ofReal (∫ y in Ioi (0 : ℝ), transDens a h (k + 1) j x y) := by
      have hint_lhs : Integrable (fun z : ℝ => stepDens a h j x z * (∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y)) := by
        refine (integrable_stepDens_right ha hh hj0 x).mono' ?_ ?_
        · have hsm_in : StronglyMeasurable (fun z : ℝ => ∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y) :=
            hsm.integral_prod_right
          exact (((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
            hsm_in).aestronglyMeasurable
        · refine ae_of_all _ fun z => ?_
          have h1 : 0 ≤ ∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y :=
            setIntegral_nonneg measurableSet_Ioi fun y _ => hnn z y
          have h2 : (∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y) ≤ 1 := by
            calc (∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y)
                ≤ ∫ y : ℝ, transDens a h k (j + 1) z y :=
                  setIntegral_le_integral (hint z) (ae_of_all _ fun y => hnn z y)
              _ = 1 := (transDens_props ha hh k (j + 1) hjk).2.2.2.2 z
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hj0 x z) h1)]
          simpa using mul_le_mul_of_nonneg_left h2 (stepDens_nonneg ha hh hj0 x z)
      rw [ofReal_integral_eq_lintegral_ofReal hint_lhs
            (ae_of_all _ fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z)
              (setIntegral_nonneg measurableSet_Ioi fun y _ => hnn z y)),
          ofReal_integral_eq_lintegral_ofReal (hint' x).integrableOn
            (ae_of_all _ fun y => hnn' x y)]
      have hinner_lhs : ∀ z : ℝ,
          ENNReal.ofReal (stepDens a h j x z * (∫ y in Ioi (0 : ℝ), transDens a h k (j + 1) z y)) =
          ∫⁻ y : ℝ in Ioi (0 : ℝ), ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z y) := by
        intro z
        rw [ENNReal.ofReal_mul (stepDens_nonneg ha hh hj0 x z),
          ofReal_integral_eq_lintegral_ofReal (hint z).integrableOn (ae_of_all _ fun y => hnn z y),
          ← lintegral_const_mul (f := fun y => ENNReal.ofReal (transDens a h k (j + 1) z y)) _
            (ENNReal.measurable_ofReal.comp (hsm.measurable.comp (measurable_const.prodMk measurable_id)))]
        refine lintegral_congr fun y => (ENNReal.ofReal_mul (stepDens_nonneg ha hh hj0 x z)).symm
      have hinner_rhs : ∀ y : ℝ,
          ENNReal.ofReal (transDens a h (k + 1) j x y) =
          ∫⁻ z : ℝ, ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z y) := by
        intro y
        simp only [transDens]
        have hint_z : Integrable (fun z : ℝ => stepDens a h j x z * transDens a h k (j + 1) z y) := by
          refine ((integrable_stepDens_right ha hh hj0 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
          · exact (((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
              (hsm.comp_measurable (measurable_id.prodMk measurable_const))).aestronglyMeasurable
          · refine ae_of_all _ fun z => ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn z y))]
            exact mul_le_mul_of_nonneg_left (hle z y) (stepDens_nonneg ha hh hj0 x z)
        exact ofReal_integral_eq_lintegral_ofReal hint_z
          (ae_of_all _ fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn z y))
      simp_rw [hinner_lhs, hinner_rhs]
      have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (stepDens a h j x p.1 * transDens a h k (j + 1) p.1 p.2)) :=
        ENNReal.measurable_ofReal.comp
          ((((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).measurable.comp
            measurable_fst).mul hsm.measurable)
      exact (lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume)
        (f := fun y z => ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z y))
        (hmeas_prod.comp measurable_swap).aemeasurable).symm
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z)
        (setIntegral_nonneg measurableSet_Ioi fun y _ => hnn z y))
      (setIntegral_nonneg measurableSet_Ioi fun y _ => hnn' x y)).mp h_eq_ofReal

private lemma transDens_step_right {T M : ℝ} {a : Coeff} (ha : regular T M a)
    {h : ℝ} (hh : 0 < h) :
    ∀ (k j : ℕ), ((j + k + 1 : ℕ) : ℝ) * h ≤ T → ∀ x y : ℝ,
      transDens a h (k + 1) j x y =
        ∫ u : ℝ, transDens a h k j x u * stepDens a h (j + k + 1) u y := by
  intro k
  induction k with
  | zero =>
    intro j _ x y
    unfold transDens; rfl
  | succ k ih =>
    intro j hj x y
    have hj0 : (j : ℝ) * h ≤ T := by
      have : (j : ℝ) ≤ ((j + (k + 1) + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j ≤ j + (k + 1) + 1)
      nlinarith
    have hjk1 : (((j + 1) + k + 1 : ℕ) : ℝ) * h ≤ T := by
      have : (j + 1) + k + 1 = j + (k + 1) + 1 := by omega
      rwa [this]
    have hjk0 : (((j + 1) + k : ℕ) : ℝ) * h ≤ T := by
      have : (((j + 1) + k : ℕ) : ℝ) ≤ ((j + (k + 1) + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      nlinarith
    have hlast : ((j + (k + 1) + 1 : ℕ) : ℝ) * h ≤ T := hj
    have hlast' : (((j + 1) + k + 1 : ℕ) : ℝ) * h ≤ T := hjk1
    have hjk_a : ((j + (k + 1) : ℕ) : ℝ) * h ≤ T := by
      have : ((j + (k + 1) : ℕ) : ℝ) ≤ ((j + (k + 1) + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      nlinarith
    obtain ⟨hnn1, hle1, hsm1, hint1, _⟩ := transDens_props ha hh k (j + 1) hjk0
    obtain ⟨hnn2, hle2, hsm2, hint2, _⟩ := transDens_props ha hh (k + 1) j hjk_a
    have hlhs : transDens a h (k + 2) j x y =
        ∫ z : ℝ, stepDens a h j x z * (∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y) := by
      change (∫ z : ℝ, stepDens a h j x z * transDens a h (k + 1) (j + 1) z y) = _
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      have hidx : (j + 1) + k + 1 = j + (k + 1) + 1 := by omega
      rw [ih (j + 1) hjk1 z y, hidx]
    rw [hlhs]
    have h_eq_ofReal : ENNReal.ofReal (∫ z : ℝ, stepDens a h j x z *
            (∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)) =
        ENNReal.ofReal (∫ u : ℝ, transDens a h (k + 1) j x u * stepDens a h (j + (k + 1) + 1) u y) := by
      have hint_u : ∀ z : ℝ, Integrable (fun u : ℝ => transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y) := by
        intro z
        refine ((hint1 z).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
        · exact ((hsm1.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (((continuous_stepDens ha hh hlast).comp (continuous_id.prodMk continuous_const)).stronglyMeasurable)).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnn1 z u) (stepDens_nonneg ha hh hlast u y))]
          exact mul_le_mul_of_nonneg_left (stepDens_le ha hh hlast u y) (hnn1 z u)
      have hint_lhs : Integrable (fun z : ℝ => stepDens a h j x z *
            (∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)) := by
        refine ((integrable_stepDens_right ha hh hj0 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
        · have hsm_in : StronglyMeasurable (fun z : ℝ =>
              ∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y) :=
            (hsm1.mul ((continuous_stepDens ha hh hlast).stronglyMeasurable.comp_measurable
              (measurable_snd.prodMk measurable_const))).integral_prod_right
          exact (((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
            hsm_in).aestronglyMeasurable
        · refine ae_of_all _ fun z => ?_
          have h1 : 0 ≤ ∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y :=
            integral_nonneg fun u => mul_nonneg (hnn1 z u) (stepDens_nonneg ha hh hlast u y)
          have h2 : (∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y) ≤
              (Real.sqrt (2 * Real.pi * h))⁻¹ := by
            calc _ ≤ ∫ u : ℝ, transDens a h k (j + 1) z u * (Real.sqrt (2 * Real.pi * h))⁻¹ :=
                  integral_mono (hint_u z) ((hint1 z).mul_const _)
                    fun u => mul_le_mul_of_nonneg_left (stepDens_le ha hh hlast u y) (hnn1 z u)
              _ = (Real.sqrt (2 * Real.pi * h))⁻¹ := by
                  rw [integral_mul_const, (transDens_props ha hh k (j + 1) hjk0).2.2.2.2 z, one_mul]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hj0 x z) h1)]
          exact mul_le_mul_of_nonneg_left h2 (stepDens_nonneg ha hh hj0 x z)
      have hint_rhs : Integrable (fun u : ℝ => transDens a h (k + 1) j x u * stepDens a h (j + (k + 1) + 1) u y) := by
        refine ((hint2 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
        · exact ((hsm2.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (((continuous_stepDens ha hh hlast).comp (continuous_id.prodMk continuous_const)).stronglyMeasurable)).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnn2 x u) (stepDens_nonneg ha hh hlast u y))]
          exact mul_le_mul_of_nonneg_left (stepDens_le ha hh hlast u y) (hnn2 x u)
      rw [ofReal_integral_eq_lintegral_ofReal hint_lhs
            (ae_of_all _ fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z)
              (integral_nonneg fun u => mul_nonneg (hnn1 z u) (stepDens_nonneg ha hh hlast u y))),
          ofReal_integral_eq_lintegral_ofReal hint_rhs
            (ae_of_all _ fun u => mul_nonneg (hnn2 x u) (stepDens_nonneg ha hh hlast u y))]
      have hinner_lhs : ∀ z : ℝ,
          ENNReal.ofReal (stepDens a h j x z *
            (∫ u : ℝ, transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)) =
          ∫⁻ u : ℝ, ENNReal.ofReal (stepDens a h j x z * (transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)) := by
        intro z
        rw [ENNReal.ofReal_mul (stepDens_nonneg ha hh hj0 x z),
          ofReal_integral_eq_lintegral_ofReal (hint_u z)
            (ae_of_all _ fun u => mul_nonneg (hnn1 z u) (stepDens_nonneg ha hh hlast u y)),
          ← lintegral_const_mul (f := fun u => ENNReal.ofReal (transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)) _
            (ENNReal.measurable_ofReal.comp
              ((hsm1.measurable.comp (measurable_const.prodMk measurable_id)).mul
                (((continuous_stepDens ha hh hlast).comp (continuous_id.prodMk continuous_const)).measurable)))]
        refine lintegral_congr fun u => (ENNReal.ofReal_mul (stepDens_nonneg ha hh hj0 x z)).symm
      have hinner_rhs : ∀ u : ℝ,
          ENNReal.ofReal (transDens a h (k + 1) j x u * stepDens a h (j + (k + 1) + 1) u y) =
          ∫⁻ z : ℝ, ENNReal.ofReal (stepDens a h j x z * (transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)) := by
        intro u
        have hint_z : Integrable (fun z : ℝ => stepDens a h j x z * transDens a h k (j + 1) z u) := by
          refine ((integrable_stepDens_right ha hh hj0 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
          · exact (((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
              (hsm1.comp_measurable (measurable_id.prodMk measurable_const))).aestronglyMeasurable
          · refine ae_of_all _ fun z => ?_
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn1 z u))]
            exact mul_le_mul_of_nonneg_left (hle1 z u) (stepDens_nonneg ha hh hj0 x z)
        simp only [transDens]
        rw [ENNReal.ofReal_mul (integral_nonneg fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn1 z u)),
          ofReal_integral_eq_lintegral_ofReal hint_z
            (ae_of_all _ fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn1 z u)),
          ← lintegral_mul_const (f := fun z => ENNReal.ofReal (stepDens a h j x z * transDens a h k (j + 1) z u)) _
            (ENNReal.measurable_ofReal.comp
              ((((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).measurable).mul
                (hsm1.measurable.comp (measurable_id.prodMk measurable_const))))]
        refine lintegral_congr fun z => ?_
        rw [← ENNReal.ofReal_mul (mul_nonneg (stepDens_nonneg ha hh hj0 x z) (hnn1 z u)), mul_assoc]
      simp_rw [hinner_lhs, hinner_rhs]
      have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal (stepDens a h j x p.1 * (transDens a h k (j + 1) p.1 p.2 * stepDens a h (j + (k + 1) + 1) p.2 y))) :=
        ENNReal.measurable_ofReal.comp
          (((((continuous_stepDens ha hh hj0).comp (continuous_const.prodMk continuous_id)).measurable.comp
            measurable_fst)).mul
            (hsm1.measurable.mul
              (((continuous_stepDens ha hh hlast).comp (continuous_id.prodMk continuous_const)).measurable.comp
                measurable_snd)))
      exact (lintegral_lintegral_swap
        (f := fun u z => ENNReal.ofReal (stepDens a h j x z * (transDens a h k (j + 1) z u * stepDens a h (j + (k + 1) + 1) u y)))
        (hmeas_prod.comp measurable_swap).aemeasurable).symm
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun z => mul_nonneg (stepDens_nonneg ha hh hj0 x z)
        (integral_nonneg fun u => mul_nonneg (hnn1 z u) (stepDens_nonneg ha hh hlast u y)))
      (integral_nonneg fun u => mul_nonneg (hnn2 x u) (stepDens_nonneg ha hh hlast u y))).mp h_eq_ofReal

-- ### Section 4: Frozen Kernel, Parametrix Kernel, and Exact Telescoping Identity

private def frozenVar (a : Coeff) (h : ℝ) (k j : ℕ) (y : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (k + 1), stepVar a h (j + r) y

private def frozenDens (a : Coeff) (h : ℝ) (k j : ℕ) (x y : ℝ) : ℝ :=
  gauss (frozenVar a h k j y) (y - x)

private def paramVar (a : Coeff) (h : ℝ) (k m : ℕ) (u y : ℝ) : ℝ :=
  stepVar a h m u + ∑ r ∈ Finset.range k, stepVar a h (m + 1 + r) y

private def paramKernel (a : Coeff) (h : ℝ) (k m : ℕ) (u y : ℝ) : ℝ :=
  gauss (paramVar a h k m u y) (y - u) - frozenDens a h k m u y

private lemma frozenVar_succ (a : Coeff) (h : ℝ) (k j : ℕ) (y : ℝ) :
    frozenVar a h (k + 1) j y = stepVar a h j y + frozenVar a h k (j + 1) y := by
  unfold frozenVar
  rw [Finset.sum_range_succ']
  simp only [add_zero]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  have : j + (r + 1) = j + 1 + r := by omega
  rw [this]

private lemma paramVar_succ (a : Coeff) (h : ℝ) (k m : ℕ) (u y : ℝ) :
    paramVar a h (k + 1) m u y = stepVar a h m u + frozenVar a h k (m + 1) y := by
  rfl

private lemma paramVar_zero (a : Coeff) (h : ℝ) (m : ℕ) (u y : ℝ) :
    paramVar a h 0 m u y = stepVar a h m u := by
  unfold paramVar; simp

private lemma frozenVar_bounds {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {k j : ℕ} (hjk : ((j + k : ℕ) : ℝ) * h ≤ T) (y : ℝ) :
    ((k + 1 : ℕ) : ℝ) * h ≤ frozenVar a h k j y ∧
      frozenVar a h k j y ≤ M ^ 2 * (((k + 1 : ℕ) : ℝ) * h) := by
  unfold frozenVar
  have hterm : ∀ r ∈ Finset.range (k + 1), h ≤ stepVar a h (j + r) y ∧ stepVar a h (j + r) y ≤ M ^ 2 * h := by
    intro r hr
    have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hjr : ((j + r : ℕ) : ℝ) * h ≤ T := by
      have : ((j + r : ℕ) : ℝ) ≤ ((j + k : ℕ) : ℝ) := by exact_mod_cast (by omega : j + r ≤ j + k)
      nlinarith
    exact stepVar_bounds ha hh hjr y
  constructor
  · calc ((k + 1 : ℕ) : ℝ) * h = ∑ _r ∈ Finset.range (k + 1), h := by simp
      _ ≤ ∑ r ∈ Finset.range (k + 1), stepVar a h (j + r) y := Finset.sum_le_sum fun r hr => (hterm r hr).1
  · calc ∑ r ∈ Finset.range (k + 1), stepVar a h (j + r) y
        ≤ ∑ _r ∈ Finset.range (k + 1), M ^ 2 * h := Finset.sum_le_sum fun r hr => (hterm r hr).2
      _ = M ^ 2 * (((k + 1 : ℕ) : ℝ) * h) := by simp; ring

private lemma paramVar_bounds {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {k m : ℕ} (hmk : ((m + k : ℕ) : ℝ) * h ≤ T) (u y : ℝ) :
    ((k + 1 : ℕ) : ℝ) * h ≤ paramVar a h k m u y ∧
      paramVar a h k m u y ≤ M ^ 2 * (((k + 1 : ℕ) : ℝ) * h) := by
  have hm0 : (m : ℝ) * h ≤ T := by
    have : (m : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m k
    nlinarith
  have ⟨h1, h2⟩ := stepVar_bounds ha hh hm0 u
  cases k with
  | zero =>
    rw [paramVar_zero]; simpa using And.intro h1 h2
  | succ k =>
    rw [paramVar_succ]
    have hmk' : (((m + 1) + k : ℕ) : ℝ) * h ≤ T := by
      have : (m + 1) + k = m + (k + 1) := by omega
      rwa [this]
    have ⟨h3, h4⟩ := frozenVar_bounds ha hh hmk' y
    push_cast at h3 h4 ⊢
    constructor <;> linarith

private lemma continuous_paramGauss {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {k m : ℕ} (hmk : ((m + k : ℕ) : ℝ) * h ≤ T) (y : ℝ) :
    Continuous (fun u : ℝ => gauss (paramVar a h k m u y) (y - u)) := by
  have hcont_pv : Continuous (fun u : ℝ => paramVar a h k m u y) := by
    unfold paramVar stepVar
    have ha_c : Continuous (fun u : ℝ => a ((m : ℝ) * h) u) :=
      ha.1.comp (continuous_const.prodMk continuous_id)
    fun_prop
  have hpv_pos : ∀ u : ℝ, 0 < paramVar a h k m u y := fun u =>
    lt_of_lt_of_le (by positivity) (paramVar_bounds ha hh hmk u y).1
  unfold gauss
  exact ((Continuous.sqrt (continuous_const.mul hcont_pv)).inv₀
    (fun u => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hpv_pos u))).ne')).mul
    (Real.continuous_exp.comp
      ((((continuous_const.sub continuous_id).pow 2).neg).div
        (continuous_const.mul hcont_pv)
        (fun u => (mul_pos (by norm_num) (hpv_pos u)).ne')))

private lemma continuous_paramKernel {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {k m : ℕ} (hmk : ((m + k : ℕ) : ℝ) * h ≤ T) (y : ℝ) :
    Continuous (fun u : ℝ => paramKernel a h k m u y) := by
  unfold paramKernel
  refine (continuous_paramGauss ha hh hmk y).sub ?_
  unfold frozenDens gauss; fun_prop

private lemma stepDens_conv_frozenDens {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {k m : ℕ} (hmk : ((m + (k + 1) : ℕ) : ℝ) * h ≤ T) (u y : ℝ) :
    (∫ z : ℝ, stepDens a h m u z * frozenDens a h k (m + 1) z y) =
      gauss (paramVar a h (k + 1) m u y) (y - u) := by
  have hm0 : (m : ℝ) * h ≤ T := by
    have : (m : ℝ) ≤ ((m + (k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m (k + 1)
    nlinarith
  have hmk' : (((m + 1) + k : ℕ) : ℝ) * h ≤ T := by
    have : (m + 1) + k = m + (k + 1) := by omega
    rwa [this]
  have hv1 : 0 < stepVar a h m u := stepVar_pos ha hh hm0 u
  have hv2 : 0 < frozenVar a h k (m + 1) y :=
    lt_of_lt_of_le (by positivity) (frozenVar_bounds ha hh hmk' y).1
  rw [paramVar_succ]
  exact gauss_conv hv1 hv2 u y

private lemma transDens_parametrix {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {k j : ℕ} (hjk : ((j + k : ℕ) : ℝ) * h ≤ T) (x y : ℝ) :
    transDens a h k j x y =
      frozenDens a h k j x y + paramKernel a h k j x y +
        ∑ d ∈ Finset.range k,
          ∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y := by
  cases k with
  | zero =>
    simp [transDens, paramKernel, paramVar_zero, stepDens]
  | succ k =>
    let F : ℕ → ℝ := fun m =>
      if hm : m = 0 then frozenDens a h (k + 1) j x y
      else if hm' : m ≤ k + 1 then
        ∫ u : ℝ, transDens a h (m - 1) j x u * frozenDens a h (k + 1 - m) (j + m) u y
      else transDens a h (k + 1) j x y
    have hF0 : F 0 = frozenDens a h (k + 1) j x y := by simp [F]
    have hFk2 : F (k + 2) = transDens a h (k + 1) j x y := by simp [F]
    have hF1 : F 1 = gauss (paramVar a h (k + 1) j x y) (y - x) := by
      have : F 1 = ∫ u : ℝ, stepDens a h j x u * frozenDens a h k (j + 1) u y := by
        simp [F, transDens]
      rw [this, stepDens_conv_frozenDens ha hh hjk x y]
    have hdiff0 : F 1 - F 0 = paramKernel a h (k + 1) j x y := by
      rw [hF1, hF0]; rfl
    have hdiff_d : ∀ d ∈ Finset.range (k + 1),
        F (d + 2) - F (d + 1) =
          ∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - d) (j + d + 1) u y := by
      intro d hd
      have hdl : d ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hdj : ((j + d : ℕ) : ℝ) * h ≤ T := by
        have : ((j + d : ℕ) : ℝ) ≤ ((j + (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : j + d ≤ j + (k + 1))
        nlinarith
      have hrem : (((j + d + 1) + (k - d) : ℕ) : ℝ) * h ≤ T := by
        have : (j + d + 1) + (k - d) = j + (k + 1) := by omega
        rwa [this]
      obtain ⟨hnnd, hled, hsmd, hintd, _⟩ := transDens_props ha hh d j hdj
      have hF_d1 : F (d + 1) =
          ∫ u : ℝ, transDens a h d j x u * frozenDens a h (k - d) (j + d + 1) u y := by
        have h1 : d + 1 ≠ 0 := by omega
        have h2 : d + 1 ≤ k + 1 := by omega
        have h3 : k + 1 - (d + 1) = k - d := by omega
        have h4 : j + (d + 1) = j + d + 1 := by omega
        simp only [F, dif_neg h1, dif_pos h2, Nat.add_sub_cancel, h3, h4]
      have hF_d2 : F (d + 2) =
          ∫ u : ℝ, transDens a h d j x u * gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u) := by
        by_cases hdk : d = k
        · subst hdk
          have hnot : ¬ (d + 2 ≤ d + 1) := by omega
          have hne0 : d + 2 ≠ 0 := by omega
          simp only [F, dif_neg hne0, dif_neg hnot, Nat.sub_self, paramVar_zero]
          exact transDens_step_right ha hh d j hjk x y
        · have hle2 : d + 2 ≤ k + 1 := by omega
          have hne0 : d + 2 ≠ 0 := by omega
          have h3 : k + 1 - (d + 2) = k - d - 1 := by omega
          have h4 : j + (d + 2) = j + d + 2 := by omega
          have hkd_pos : k - d = (k - d - 1) + 1 := by omega
          have hF_eq : F (d + 2) =
              ∫ z : ℝ, transDens a h (d + 1) j x z * frozenDens a h (k - d - 1) (j + d + 2) z y := by
            simp only [F, dif_neg hne0, dif_pos hle2, show d + 2 - 1 = d + 1 by omega, h3, h4]
          rw [hF_eq]
          have hdj1 : ((j + d + 1 : ℕ) : ℝ) * h ≤ T := by
            have : ((j + d + 1 : ℕ) : ℝ) ≤ ((j + (k + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : j + d + 1 ≤ j + (k + 1))
            nlinarith
          have hstep_pos : (((j + d + 1) + (k - d - 1 + 1) : ℕ) : ℝ) * h ≤ T := by
            have : (j + d + 1) + (k - d - 1 + 1) = j + (k + 1) := by omega
            rwa [this]
          have hfr_pos : 0 < frozenVar a h (k - d - 1) (j + d + 2) y := by
            have hidx : (((j + d + 2) + (k - d - 1) : ℕ) : ℝ) * h ≤ T := by
              have : (j + d + 2) + (k - d - 1) = j + (k + 1) := by omega
              rwa [this]
            exact lt_of_lt_of_le (by positivity) (frozenVar_bounds ha hh hidx y).1
          have hfr_le : ∀ z : ℝ, frozenDens a h (k - d - 1) (j + d + 2) z y ≤
              (Real.sqrt (2 * Real.pi * h))⁻¹ := fun z => by
            have hidx : (((j + d + 2) + (k - d - 1) : ℕ) : ℝ) * h ≤ T := by
              have : (j + d + 2) + (k - d - 1) = j + (k + 1) := by omega
              rwa [this]
            have hv_lo : h ≤ frozenVar a h (k - d - 1) (j + d + 2) y := by
              have := (frozenVar_bounds ha hh hidx y).1
              have h1 : (1 : ℝ) ≤ ((k - d - 1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - d - 1 + 1)
              nlinarith
            calc frozenDens a h (k - d - 1) (j + d + 2) z y
                ≤ (Real.sqrt (2 * Real.pi * frozenVar a h (k - d - 1) (j + d + 2) y))⁻¹ :=
                  gauss_le_inv_sqrt hfr_pos _
              _ ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ := by gcongr
          have hfr_cont : Continuous (fun z : ℝ => frozenDens a h (k - d - 1) (j + d + 2) z y) := by
            unfold frozenDens gauss; fun_prop
          have hconv_u : ∀ u : ℝ,
              (∫ z : ℝ, stepDens a h (j + d + 1) u z * frozenDens a h (k - d - 1) (j + d + 2) z y) =
              gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u) := by
            intro u
            rw [hkd_pos]
            exact stepDens_conv_frozenDens ha hh hstep_pos u y
          have h_eq_ofReal :
              ENNReal.ofReal (∫ z : ℝ, transDens a h (d + 1) j x z * frozenDens a h (k - d - 1) (j + d + 2) z y) =
              ENNReal.ofReal (∫ u : ℝ, transDens a h d j x u * gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u)) := by
            obtain ⟨hnnd1, _, hsmd1, hintd1, _⟩ := transDens_props ha hh (d + 1) j hdj1
            have hint_L : Integrable (fun z : ℝ => transDens a h (d + 1) j x z * frozenDens a h (k - d - 1) (j + d + 2) z y) := by
              refine ((hintd1 x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
              · exact ((hsmd1.comp_measurable (measurable_const.prodMk measurable_id)).mul
                  hfr_cont.stronglyMeasurable).aestronglyMeasurable
              · refine ae_of_all _ fun z => ?_
                have hfr_nn : 0 ≤ frozenDens a h (k - d - 1) (j + d + 2) z y := gauss_nonneg hfr_pos _
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnnd1 x z) hfr_nn)]
                exact mul_le_mul_of_nonneg_left (hfr_le z) (hnnd1 x z)
            have hint_R : Integrable (fun u : ℝ => transDens a h d j x u * gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u)) := by
              refine ((hintd x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
              · exact ((hsmd.comp_measurable (measurable_const.prodMk measurable_id)).mul
                  (continuous_paramGauss ha hh hrem y).stronglyMeasurable).aestronglyMeasurable
              · refine ae_of_all _ fun u => ?_
                have hpv_lo : h ≤ paramVar a h (k - d) (j + d + 1) u y := by
                  have := (paramVar_bounds ha hh hrem u y).1
                  have h1 : (1 : ℝ) ≤ ((k - d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - d + 1)
                  nlinarith
                have hgle : gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u) ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ :=
                  le_trans (gauss_le_inv_sqrt (lt_of_lt_of_le hh hpv_lo) _) (by gcongr)
                rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnnd x u) (gauss_nonneg (lt_of_lt_of_le hh hpv_lo) _))]
                exact mul_le_mul_of_nonneg_left hgle (hnnd x u)
            rw [ofReal_integral_eq_lintegral_ofReal hint_L
                  (ae_of_all _ fun z => mul_nonneg (hnnd1 x z) (gauss_nonneg hfr_pos _)),
                ofReal_integral_eq_lintegral_ofReal hint_R
                  (ae_of_all _ fun u => mul_nonneg (hnnd x u)
                    (gauss_nonneg (lt_of_lt_of_le (by positivity) (paramVar_bounds ha hh hrem u y).1) _))]
            have hL_in : ∀ z : ℝ,
                ENNReal.ofReal (transDens a h (d + 1) j x z * frozenDens a h (k - d - 1) (j + d + 2) z y) =
                ∫⁻ u : ℝ, ENNReal.ofReal (transDens a h d j x u *
                  (stepDens a h (j + d + 1) u z * frozenDens a h (k - d - 1) (j + d + 2) z y)) := by
              intro z
              rw [transDens_step_right ha hh d j hdj1 x z]
              have hint_u : Integrable (fun u : ℝ => transDens a h d j x u * stepDens a h (j + d + 1) u z) := by
                refine ((hintd x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
                · exact ((hsmd.comp_measurable (measurable_const.prodMk measurable_id)).mul
                    (((continuous_stepDens ha hh hdj1).comp (continuous_id.prodMk continuous_const)).stronglyMeasurable)).aestronglyMeasurable
                · refine ae_of_all _ fun u => ?_
                  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnnd x u) (stepDens_nonneg ha hh hdj1 u z))]
                  exact mul_le_mul_of_nonneg_left (stepDens_le ha hh hdj1 u z) (hnnd x u)
              rw [ENNReal.ofReal_mul (integral_nonneg fun u => mul_nonneg (hnnd x u) (stepDens_nonneg ha hh hdj1 u z)),
                ofReal_integral_eq_lintegral_ofReal hint_u
                  (ae_of_all _ fun u => mul_nonneg (hnnd x u) (stepDens_nonneg ha hh hdj1 u z)),
                ← lintegral_mul_const (f := fun u => ENNReal.ofReal (transDens a h d j x u * stepDens a h (j + d + 1) u z)) _
                  (ENNReal.measurable_ofReal.comp
                    ((hsmd.measurable.comp (measurable_const.prodMk measurable_id)).mul
                      (((continuous_stepDens ha hh hdj1).comp (continuous_id.prodMk continuous_const)).measurable)))]
              refine lintegral_congr fun u => ?_
              rw [← ENNReal.ofReal_mul (mul_nonneg (hnnd x u) (stepDens_nonneg ha hh hdj1 u z)), mul_assoc]
            have hR_in : ∀ u : ℝ,
                ENNReal.ofReal (transDens a h d j x u * gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u)) =
                ∫⁻ z : ℝ, ENNReal.ofReal (transDens a h d j x u *
                  (stepDens a h (j + d + 1) u z * frozenDens a h (k - d - 1) (j + d + 2) z y)) := by
              intro u
              rw [← hconv_u u]
              have hint_z : Integrable (fun z : ℝ => stepDens a h (j + d + 1) u z * frozenDens a h (k - d - 1) (j + d + 2) z y) := by
                refine ((integrable_stepDens_right ha hh hdj1 u).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
                · exact (((continuous_stepDens ha hh hdj1).comp (continuous_const.prodMk continuous_id)).stronglyMeasurable.mul
                    hfr_cont.stronglyMeasurable).aestronglyMeasurable
                · refine ae_of_all _ fun z => ?_
                  have hfr_nn : 0 ≤ frozenDens a h (k - d - 1) (j + d + 2) z y := gauss_nonneg hfr_pos _
                  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (stepDens_nonneg ha hh hdj1 u z) hfr_nn)]
                  exact mul_le_mul_of_nonneg_left (hfr_le z) (stepDens_nonneg ha hh hdj1 u z)
              rw [ENNReal.ofReal_mul (hnnd x u),
                ofReal_integral_eq_lintegral_ofReal hint_z
                  (ae_of_all _ fun z => mul_nonneg (stepDens_nonneg ha hh hdj1 u z) (gauss_nonneg hfr_pos _)),
                ← lintegral_const_mul (f := fun z => ENNReal.ofReal (stepDens a h (j + d + 1) u z * frozenDens a h (k - d - 1) (j + d + 2) z y)) _
                  (ENNReal.measurable_ofReal.comp
                    ((((continuous_stepDens ha hh hdj1).comp (continuous_const.prodMk continuous_id)).measurable).mul
                      hfr_cont.measurable))]
              refine lintegral_congr fun z => (ENNReal.ofReal_mul (hnnd x u)).symm
            simp_rw [hL_in, hR_in]
            have hmeas_prod : Measurable (fun p : ℝ × ℝ =>
                ENNReal.ofReal (transDens a h d j x p.1 *
                  (stepDens a h (j + d + 1) p.1 p.2 * frozenDens a h (k - d - 1) (j + d + 2) p.2 y))) :=
              ENNReal.measurable_ofReal.comp
                ((hsmd.measurable.comp (measurable_const.prodMk measurable_fst)).mul
                  ((continuous_stepDens ha hh hdj1).measurable.mul
                    (hfr_cont.measurable.comp measurable_snd)))
            exact (lintegral_lintegral_swap
              (f := fun u z => ENNReal.ofReal (transDens a h d j x u *
                (stepDens a h (j + d + 1) u z * frozenDens a h (k - d - 1) (j + d + 2) z y)))
              hmeas_prod.aemeasurable).symm
          exact (ENNReal.ofReal_eq_ofReal_iff
            (integral_nonneg fun z => mul_nonneg ((transDens_props ha hh (d + 1) j hdj1).1 x z) (gauss_nonneg hfr_pos _))
            (integral_nonneg fun u => mul_nonneg (hnnd x u)
              (gauss_nonneg (lt_of_lt_of_le (by positivity) (paramVar_bounds ha hh hrem u y).1) _))).mp h_eq_ofReal
      rw [hF_d2, hF_d1]
      have hint_pv : Integrable (fun u : ℝ => transDens a h d j x u * gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u)) := by
        refine ((hintd x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
        · exact ((hsmd.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (continuous_paramGauss ha hh hrem y).stronglyMeasurable).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          have hpv_lo : h ≤ paramVar a h (k - d) (j + d + 1) u y := by
            have := (paramVar_bounds ha hh hrem u y).1
            have h1 : (1 : ℝ) ≤ ((k - d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - d + 1)
            nlinarith
          have hgle : gauss (paramVar a h (k - d) (j + d + 1) u y) (y - u) ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ :=
            le_trans (gauss_le_inv_sqrt (lt_of_lt_of_le hh hpv_lo) _) (by gcongr)
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnnd x u) (gauss_nonneg (lt_of_lt_of_le hh hpv_lo) _))]
          exact mul_le_mul_of_nonneg_left hgle (hnnd x u)
      have hint_fv : Integrable (fun u : ℝ => transDens a h d j x u * frozenDens a h (k - d) (j + d + 1) u y) := by
        have hfv_lo : h ≤ frozenVar a h (k - d) (j + d + 1) y := by
          have := (frozenVar_bounds ha hh hrem y).1
          have h1 : (1 : ℝ) ≤ ((k - d + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k - d + 1)
          nlinarith
        have hfv_pos : 0 < frozenVar a h (k - d) (j + d + 1) y := lt_of_lt_of_le hh hfv_lo
        refine ((hintd x).mul_const (Real.sqrt (2 * Real.pi * h))⁻¹).mono' ?_ ?_
        · exact ((hsmd.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (by unfold frozenDens gauss; fun_prop : Continuous (fun u : ℝ => frozenDens a h (k - d) (j + d + 1) u y)).stronglyMeasurable).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          have hgle : frozenDens a h (k - d) (j + d + 1) u y ≤ (Real.sqrt (2 * Real.pi * h))⁻¹ :=
            le_trans (gauss_le_inv_sqrt hfv_pos _) (by gcongr)
          have hfr_nn : 0 ≤ frozenDens a h (k - d) (j + d + 1) u y := gauss_nonneg hfv_pos _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hnnd x u) hfr_nn)]
          exact mul_le_mul_of_nonneg_left hgle (hnnd x u)
      rw [← integral_sub hint_pv hint_fv]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      unfold paramKernel; ring
    have htele : F (k + 2) - F 0 = (F 1 - F 0) + ∑ d ∈ Finset.range (k + 1), (F (d + 2) - F (d + 1)) := by
      have h1 := Finset.sum_range_sub (fun d => F (d + 1)) (k + 1)
      linarith
    have hsum_eq : ∑ d ∈ Finset.range (k + 1), (F (d + 2) - F (d + 1)) =
        ∑ d ∈ Finset.range (k + 1),
          ∫ u : ℝ, transDens a h d j x u * paramKernel a h (k + 1 - 1 - d) (j + d + 1) u y :=
      Finset.sum_congr rfl fun d hd => by
        simpa [Nat.add_sub_cancel] using hdiff_d d hd
    rw [hdiff0, hF0, hFk2, hsum_eq] at htele
    linarith

-- ### Section 5: Pointwise Bounds on Frozen Kernels, Parametrix Kernels, and Differences

private lemma frozenDens_le {T M : ℝ} {a : Coeff} (ha : regular T M a) (hM : 1 ≤ M)
    {h : ℝ} (hh : 0 < h) {k j : ℕ} (hjk : ((j + k : ℕ) : ℝ) * h ≤ T) (x y : ℝ) :
    frozenDens a h k j x y ≤ 2 * M * gauss (4 * M ^ 2 * (((k + 1 : ℕ) : ℝ) * h)) (y - x) := by
  let τ : ℝ := ((k + 1 : ℕ) : ℝ) * h
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have ⟨hlo, hhi⟩ := frozenVar_bounds ha hh hjk y
  have hle_c0 : frozenVar a h k j y ≤ 4 * M ^ 2 * τ := by
    have : M ^ 2 * τ ≤ 4 * M ^ 2 * τ := by nlinarith
    exact le_trans hhi this
  calc frozenDens a h k j x y
      ≤ Real.sqrt ((4 * M ^ 2 * τ) / frozenVar a h k j y) * gauss (4 * M ^ 2 * τ) (y - x) :=
        gauss_mono_var (lt_of_lt_of_le hτ hlo) hle_c0 (y - x)
    _ ≤ 2 * M * gauss (4 * M ^ 2 * τ) (y - x) := by
        refine mul_le_mul_of_nonneg_right ?_ (gauss_nonneg (by positivity) _)
        have h1 : (4 * M ^ 2 * τ) / frozenVar a h k j y ≤ (2 * M) ^ 2 := by
          rw [div_le_iff₀ (lt_of_lt_of_le hτ hlo)]
          nlinarith
        calc Real.sqrt ((4 * M ^ 2 * τ) / frozenVar a h k j y)
            ≤ Real.sqrt ((2 * M) ^ 2) := Real.sqrt_le_sqrt h1
          _ = 2 * M := Real.sqrt_sq (by linarith)

private lemma abs_paramKernel_le {T M : ℝ} {a : Coeff} (ha : regular T M a) (hM : 1 ≤ M)
    {h : ℝ} (hh : 0 < h) {k m : ℕ} (hmk : ((m + k : ℕ) : ℝ) * h ≤ T) (u y : ℝ) :
    |paramKernel a h k m u y| ≤
      18 * M ^ 4 * (h / Real.sqrt (((k + 1 : ℕ) : ℝ) * h)) *
        gauss (4 * M ^ 2 * (((k + 1 : ℕ) : ℝ) * h)) (y - u) := by
  let τ : ℝ := ((k + 1 : ℕ) : ℝ) * h
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hV1 := paramVar_bounds ha hh hmk u y
  have hV2 := frozenVar_bounds ha hh hmk y
  have hm_mem : (m : ℝ) * h ∈ Icc 0 T := by
    constructor
    · positivity
    · have : (m : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right m k
      nlinarith
  have hdiff_eq : paramVar a h k m u y - frozenVar a h k m y =
      stepVar a h m u - stepVar a h m y := by
    cases k with
    | zero => simp [paramVar_zero, frozenVar]
    | succ k => rw [paramVar_succ, frozenVar_succ]; ring
  have hVdiff : |paramVar a h k m u y - frozenVar a h k m y| ≤ 2 * M ^ 2 * h * |y - u| := by
    rw [hdiff_eq]
    have ha_u := (ha.2 _ hm_mem).1 u
    have ha_y := (ha.2 _ hm_mem).1 y
    have ha_lip := (ha.2 _ hm_mem).2 u y
    unfold stepVar
    rw [show h * a ((m : ℝ) * h) u ^ 2 - h * a ((m : ℝ) * h) y ^ 2 =
        h * (a ((m : ℝ) * h) u + a ((m : ℝ) * h) y) * (a ((m : ℝ) * h) u - a ((m : ℝ) * h) y) by ring]
    rw [abs_mul, abs_mul, abs_of_pos hh, abs_of_nonneg (by linarith)]
    rw [abs_sub_comm u y] at ha_lip
    calc h * (a ((m : ℝ) * h) u + a ((m : ℝ) * h) y) * |a ((m : ℝ) * h) u - a ((m : ℝ) * h) y|
        ≤ h * (2 * M) * (M * |y - u|) := by gcongr; linarith
      _ = 2 * M ^ 2 * h * |y - u| := by ring
  have hsqrt_M : Real.sqrt ((M ^ 2 * τ) / τ) = M := by
    rw [mul_div_cancel_right₀ _ hτ.ne', Real.sqrt_sq (by linarith)]
  have hg4_nn : 0 ≤ gauss (4 * M ^ 2 * τ) (y - u) := gauss_nonneg (by positivity) _
  have hw_gauss : |y - u| * gauss (2 * (M ^ 2 * τ)) (y - u) ≤
      3 * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u) := by
    have h1 := mul_abs_gauss_le (by positivity : 0 < 2 * (M ^ 2 * τ)) (y - u)
    rw [show 2 * (2 * (M ^ 2 * τ)) = 4 * M ^ 2 * τ by ring] at h1
    have hsq : Real.sqrt (2 * (M ^ 2 * τ)) = Real.sqrt 2 * M * Real.sqrt τ := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq (by linarith)]
      ring
    have h2sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    rw [hsq] at h1
    calc |y - u| * gauss (2 * (M ^ 2 * τ)) (y - u)
        ≤ (2 * Real.sqrt 2) * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u) := by linarith
      _ ≤ 3 * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u) := by gcongr
  calc |paramKernel a h k m u y|
      ≤ ((3 / τ) * Real.sqrt ((M ^ 2 * τ) / τ) * gauss (2 * (M ^ 2 * τ)) (y - u)) *
          |paramVar a h k m u y - frozenVar a h k m y| :=
        abs_gauss_sub_le hτ hV1 hV2 (y - u)
    _ ≤ ((3 / τ) * M * gauss (2 * (M ^ 2 * τ)) (y - u)) * (2 * M ^ 2 * h * |y - u|) := by
        rw [hsqrt_M]
        have hg2_nn : 0 ≤ gauss (2 * (M ^ 2 * τ)) (y - u) := gauss_nonneg (by positivity) _
        gcongr
    _ = (6 * M ^ 3 * h / τ) * (|y - u| * gauss (2 * (M ^ 2 * τ)) (y - u)) := by ring
    _ ≤ (6 * M ^ 3 * h / τ) * (3 * M * Real.sqrt τ * gauss (4 * M ^ 2 * τ) (y - u)) := by gcongr
    _ = 18 * M ^ 4 * (h / Real.sqrt τ) * gauss (4 * M ^ 2 * τ) (y - u) := by
        have hsqτ : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
        have hτne : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
        field_simp [hτ.ne', hτne]
        rw [hsqτ]; ring

-- ### Section 6: Exponentially-Weighted Strong Induction and Final Theorem

private lemma transDens_gauss_bound {T M : ℝ} (hT : 0 < T) (hM : 1 ≤ M) {a : Coeff} (ha : regular T M a)
    {h : ℝ} (hh : 0 < h) :
    let c0 : ℝ := 4 * M ^ 2
    let C1 : ℝ := 18 * M ^ 4
    let lam : ℝ := (6 * C1) ^ 2
    let K0 : ℝ := 2 * (2 * M + C1 * Real.sqrt T)
    ∀ (k j : ℕ), ((j + k + 1 : ℕ) : ℝ) * h ≤ T → ∀ x y : ℝ,
      transDens a h k j x y ≤
        K0 * Real.exp (lam * (((k + 1 : ℕ) : ℝ) * h)) * gauss (c0 * (((k + 1 : ℕ) : ℝ) * h)) (y - x) := by
  intro c0 C1 lam K0 k
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hK0 : 0 < K0 := by dsimp [K0]; positivity
  have hhalf : C1 * (3 / Real.sqrt lam) = 1 / 2 := by
    dsimp only [lam]
    rw [Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 6 * C1)]
    field_simp [hC1.ne']; ring
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro j hjk1 x y
    have hjk : ((j + k : ℕ) : ℝ) * h ≤ T := by
      have : ((j + k : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (j + k)
      nlinarith
    let τ : ℝ := ((k + 1 : ℕ) : ℝ) * h
    have hτ : 0 < τ := by dsimp [τ]; positivity
    have hτ_le_T : τ ≤ T := by
      have : ((k + 1 : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ j + k + 1)
      dsimp [τ]; nlinarith
    have hh_le_τ : h ≤ τ := by
      dsimp [τ]
      have : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      nlinarith
    have h_div_sqrt : h / Real.sqrt τ ≤ Real.sqrt T := by
      have h1 : h / Real.sqrt τ ≤ Real.sqrt h := by
        rw [div_le_iff₀ (Real.sqrt_pos.mpr hτ)]
        calc h = Real.sqrt h * Real.sqrt h := (Real.mul_self_sqrt hh.le).symm
          _ ≤ Real.sqrt h * Real.sqrt τ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hh_le_τ) (Real.sqrt_nonneg _)
      exact le_trans h1 (Real.sqrt_le_sqrt (le_trans hh_le_τ hτ_le_T))
    rw [transDens_parametrix ha hh hjk x y]
    have hfr : frozenDens a h k j x y ≤ 2 * M * gauss (c0 * τ) (y - x) :=
      frozenDens_le ha hM hh hjk x y
    have hpk0 : paramKernel a h k j x y ≤ C1 * Real.sqrt T * gauss (c0 * τ) (y - x) := by
      calc paramKernel a h k j x y
          ≤ |paramKernel a h k j x y| := le_abs_self _
        _ ≤ C1 * (h / Real.sqrt τ) * gauss (c0 * τ) (y - x) := abs_paramKernel_le ha hM hh hjk x y
        _ ≤ C1 * Real.sqrt T * gauss (c0 * τ) (y - x) := by
            have hg := gauss_nonneg (mul_pos hc0 hτ) (y - x)
            gcongr
    have hterm_d : ∀ d ∈ Finset.range k,
        (∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) ≤
          K0 * C1 * Real.exp (lam * τ) *
            (Real.exp (-(lam * (((k - d : ℕ) : ℝ) * h))) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) *
            gauss (c0 * τ) (y - x) := by
      intro d hd
      have hdk : d < k := Finset.mem_range.mp hd
      have hdj1 : ((j + d + 1 : ℕ) : ℝ) * h ≤ T := by
        have : ((j + d + 1 : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + d + 1 ≤ j + k + 1)
        nlinarith
      have hdj : ((j + d : ℕ) : ℝ) * h ≤ T := by
        have : ((j + d : ℕ) : ℝ) ≤ ((j + d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (j + d)
        nlinarith
      have hrem : (((j + d + 1) + (k - 1 - d) : ℕ) : ℝ) * h ≤ T := by
        have : (j + d + 1) + (k - 1 - d) = j + k := by omega
        rwa [this]
      let τ1 : ℝ := ((d + 1 : ℕ) : ℝ) * h
      let τ2 : ℝ := ((k - d : ℕ) : ℝ) * h
      have hτ1 : 0 < τ1 := by dsimp [τ1]; positivity
      have hkd_pos : 0 < k - d := by omega
      have hτ2 : 0 < τ2 := mul_pos (Nat.cast_pos.mpr hkd_pos) hh
      have hτ12 : τ1 + τ2 = τ := by
        dsimp [τ1, τ2, τ]
        have : (d + 1) + (k - d) = k + 1 := by omega
        have hcast : ((d + 1 : ℕ) : ℝ) + ((k - d : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by exact_mod_cast this
        rw [← add_mul, hcast]
      have hrem_idx : k - 1 - d + 1 = k - d := by omega
      obtain ⟨hnnd, _, hsmd, hintd, _⟩ := transDens_props ha hh d j hdj
      have hih_d : ∀ u : ℝ, transDens a h d j x u ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
        fun u => ih d hdk j hdj1 x u
      have hpk_d : ∀ u : ℝ, |paramKernel a h (k - 1 - d) (j + d + 1) u y| ≤
          C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u) := by
        intro u
        simpa [hrem_idx, τ2, c0, C1] using abs_paramKernel_le ha hM hh hrem u y
      let K_d : ℝ := K0 * Real.exp (lam * τ1) * (C1 * (h / Real.sqrt τ2))
      have hKd_nn : 0 ≤ K_d := by dsimp [K_d]; positivity
      have hint_dom : Integrable (fun u : ℝ => K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))) := by
        refine ((integrable_gauss (mul_pos hc0 hτ1) x).const_mul (K_d * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹)).mono' ?_ ?_
        · have hcont : Continuous (fun u : ℝ => K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))) := by
            unfold gauss; fun_prop
          exact hcont.stronglyMeasurable.aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          have hg1_nn : 0 ≤ gauss (c0 * τ1) (u - x) := gauss_nonneg (mul_pos hc0 hτ1) _
          have hg2_nn : 0 ≤ gauss (c0 * τ2) (y - u) := gauss_nonneg (mul_pos hc0 hτ2) _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hKd_nn (mul_nonneg hg1_nn hg2_nn))]
          have hgle := gauss_le_inv_sqrt (mul_pos hc0 hτ2) (y - u)
          calc K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))
              ≤ K_d * (gauss (c0 * τ1) (u - x) * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹) := by
                gcongr
            _ = K_d * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹ * gauss (c0 * τ1) (u - x) := by ring
      have hint_lhs : Integrable (fun u : ℝ => transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) := by
        refine hint_dom.mono' ?_ ?_
        · exact ((hsmd.comp_measurable (measurable_const.prodMk measurable_id)).mul
            (continuous_paramKernel ha hh hrem y).stronglyMeasurable).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnnd x u)]
          have h1nn : 0 ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
            mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
          calc transDens a h d j x u * |paramKernel a h (k - 1 - d) (j + d + 1) u y|
              ≤ (K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x)) *
                  (C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) :=
                mul_le_mul (hih_d u) (hpk_d u) (abs_nonneg _) h1nn
            _ = K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by dsimp [K_d]; ring
      have hconv : (∫ u : ℝ, gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) = gauss (c0 * τ) (y - x) := by
        rw [gauss_conv (mul_pos hc0 hτ1) (mul_pos hc0 hτ2) x y, ← mul_add, hτ12]
      have hexp_eq : Real.exp (lam * τ1) = Real.exp (lam * τ) * Real.exp (-(lam * τ2)) := by
        rw [← Real.exp_add]; congr 1; rw [← hτ12]; ring
      calc (∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y)
          ≤ ∫ u : ℝ, K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by
            refine integral_mono hint_lhs hint_dom fun u => ?_
            have h1nn : 0 ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
              mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
            calc transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y
                ≤ transDens a h d j x u * |paramKernel a h (k - 1 - d) (j + d + 1) u y| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) (hnnd x u)
              _ ≤ (K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x)) *
                    (C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) :=
                  mul_le_mul (hih_d u) (hpk_d u) (abs_nonneg _) h1nn
              _ = K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by dsimp [K_d]; ring
        _ = K_d * gauss (c0 * τ) (y - x) := by rw [integral_const_mul, hconv]
        _ = K0 * C1 * Real.exp (lam * τ) * (Real.exp (-(lam * τ2)) * (h / Real.sqrt τ2)) * gauss (c0 * τ) (y - x) := by
            dsimp only [K_d]; rw [hexp_eq]; ring
    have hsum_le : (∑ d ∈ Finset.range k,
          ∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) ≤
        (1 / 2 : ℝ) * K0 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by
      have h1 : (∑ d ∈ Finset.range k,
            ∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) ≤
          K0 * C1 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) *
            ∑ d ∈ Finset.range k,
              Real.exp (-(lam * (((k - d : ℕ) : ℝ) * h))) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd => ?_
        linarith [hterm_d d hd]
      have hbij : (∑ d ∈ Finset.range k,
            Real.exp (-(lam * (((k - d : ℕ) : ℝ) * h))) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) =
          ∑ r ∈ Finset.Icc 1 k, Real.exp (-(lam * (r : ℝ) * h)) * (h / Real.sqrt ((r : ℝ) * h)) := by
        refine Finset.sum_bij (fun d _ => k - d) ?_ ?_ ?_ ?_
        · intro d hd; simp only [Finset.mem_range] at hd; simp only [Finset.mem_Icc]; omega
        · intro d1 hd1 d2 hd2 h; simp only [Finset.mem_range] at hd1 hd2; omega
        · intro r hr; simp only [Finset.mem_Icc] at hr
          exact ⟨k - r, Finset.mem_range.mpr (by omega), by omega⟩
        · intro d _; rw [mul_assoc]
      have h2 := sum_exp_neg_div_sqrt_le hh hlam k
      have hfac_nn : 0 ≤ K0 * C1 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) :=
        mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ) _)
      calc _ ≤ K0 * C1 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) * (3 / Real.sqrt lam) := by
            rw [hbij] at h1
            exact le_trans h1 (mul_le_mul_of_nonneg_left h2 hfac_nn)
        _ = (C1 * (3 / Real.sqrt lam)) * K0 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by ring
        _ = (1 / 2 : ℝ) * K0 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by rw [hhalf]
    have hexp_ge1 : 1 ≤ Real.exp (lam * τ) := Real.one_le_exp (by positivity)
    have hg_nn : 0 ≤ gauss (c0 * τ) (y - x) := gauss_nonneg (mul_pos hc0 hτ) _
    have hfirst_le : (2 * M + C1 * Real.sqrt T) * gauss (c0 * τ) (y - x) ≤
        (1 / 2 : ℝ) * K0 * Real.exp (lam * τ) * gauss (c0 * τ) (y - x) := by
      have hK0_half : (1 / 2 : ℝ) * K0 = 2 * M + C1 * Real.sqrt T := by dsimp [K0]; ring
      rw [hK0_half]
      have hpos : 0 ≤ 2 * M + C1 * Real.sqrt T := by positivity
      calc (2 * M + C1 * Real.sqrt T) * gauss (c0 * τ) (y - x)
          = ((2 * M + C1 * Real.sqrt T) * 1) * gauss (c0 * τ) (y - x) := by ring
        _ ≤ ((2 * M + C1 * Real.sqrt T) * Real.exp (lam * τ)) * gauss (c0 * τ) (y - x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge1 hpos) hg_nn
    linarith

-- ### Section 7: Discrete Beta-Sum Decay and Discrete Parametrix Neumann Series

private lemma sum_rpow_div_sqrt_le {h : ℝ} (hh : 0 < h) (r k : ℕ) :
    (∑ d ∈ Finset.range k,
      (((d + 1 : ℕ) : ℝ) * h) ^ ((r : ℝ) / 2) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) ≤
      (5 / Real.sqrt ((r + 2 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) * h) ^ (((r + 1 : ℕ) : ℝ) / 2) := by
  let τ : ℝ := ((k + 1 : ℕ) : ℝ) * h
  have hτ : 0 < τ := by dsimp [τ]; positivity
  let α : ℝ := (r : ℝ) / 2
  have hα_nn : 0 ≤ α := by dsimp [α]; positivity
  have hα1_pos : 0 < α + 1 := by linarith
  let θ : ℝ := 1 / (α + 1)
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  let M_cut : ℕ := min k (Nat.floor (θ * ((k + 1 : ℕ) : ℝ)))
  have hsplit : (∑ d ∈ Finset.range k,
        (((d + 1 : ℕ) : ℝ) * h) ^ α * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) =
      (∑ d ∈ (Finset.range k).filter (fun d => k - d ≤ M_cut),
        (((d + 1 : ℕ) : ℝ) * h) ^ α * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) +
      (∑ d ∈ (Finset.range k).filter (fun d => ¬ (k - d ≤ M_cut)),
        (((d + 1 : ℕ) : ℝ) * h) ^ α * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.range k) (fun d => k - d ≤ M_cut) _).symm
  change (∑ d ∈ Finset.range k,
    (((d + 1 : ℕ) : ℝ) * h) ^ α * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) ≤ _
  rw [hsplit]
  have hpow_add : τ ^ α * Real.sqrt τ = τ ^ (((r + 1 : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hτ]
    congr 1; dsimp [α]; push_cast; ring
  have hpartA : (∑ d ∈ (Finset.range k).filter (fun d => k - d ≤ M_cut),
        (((d + 1 : ℕ) : ℝ) * h) ^ α * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) ≤
      (2 * Real.sqrt θ) * τ ^ (((r + 1 : ℕ) : ℝ) / 2) := by
    have hstep1 : (∑ d ∈ (Finset.range k).filter (fun d => k - d ≤ M_cut),
          (((d + 1 : ℕ) : ℝ) * h) ^ α * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) ≤
        τ ^ α * ∑ d ∈ (Finset.range k).filter (fun d => k - d ≤ M_cut),
          (h / Real.sqrt (((k - d : ℕ) : ℝ) * h)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd => ?_
      have hdk : d < k := (Finset.mem_range.mp (Finset.mem_filter.mp hd).1)
      have hle_τ : ((d + 1 : ℕ) : ℝ) * h ≤ τ := by
        dsimp [τ]
        have : ((d + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        nlinarith
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hle_τ hα_nn) (by positivity)
    have hbij : (∑ d ∈ (Finset.range k).filter (fun d => k - d ≤ M_cut),
          (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) =
        ∑ m ∈ Finset.Icc 1 M_cut, (h / Real.sqrt ((m : ℝ) * h)) := by
      refine Finset.sum_bij (fun d _ => k - d) ?_ ?_ ?_ ?_
      · intro d hd
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
        have h2 := (Finset.mem_filter.mp hd).2
        simp only [Finset.mem_Icc]; omega
      · intro d1 hd1 d2 hd2 h
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hd1).1
        have h2 := Finset.mem_range.mp (Finset.mem_filter.mp hd2).1
        omega
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        have hmk : m ≤ k := le_trans hm.2 (min_le_left k _)
        exact ⟨k - m, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
      · intro _ _; rfl
    have hsum_m : (∑ m ∈ Finset.Icc 1 M_cut, (h / Real.sqrt ((m : ℝ) * h))) ≤ 2 * Real.sqrt (θ * τ) := by
      have hterm : ∀ m ∈ Finset.Icc 1 M_cut,
          h / Real.sqrt ((m : ℝ) * h) ≤ 2 * Real.sqrt h * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hsq_diff : Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) =
            1 / (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
          have hpos_sum : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) :=
            add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hm_pos) (Real.sqrt_nonneg _)
          rw [eq_div_iff hpos_sum.ne']
          have h1 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
          have h2 : Real.sqrt ((m - 1 : ℕ) : ℝ) ^ 2 = ((m - 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
          have h3 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm1, Nat.cast_one]
          nlinarith
        have hden_le : Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
          have : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
            Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le m 1))
          linarith
        have hinv : 1 / (2 * Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) := by
          rw [hsq_diff]
          exact one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hm_pos) (Real.sqrt_nonneg _)) hden_le
        have hrew : h / Real.sqrt ((m : ℝ) * h) = 2 * Real.sqrt h * (1 / (2 * Real.sqrt (m : ℝ))) := by
          rw [Real.sqrt_mul hm_pos.le]
          have hsh : Real.sqrt h ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
          have hsm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
          have hsqh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt hh.le
          field_simp [hsh, hsm]; linarith
        rw [hrew]; exact mul_le_mul_of_nonneg_left hinv (by positivity)
      have htele : (∑ m ∈ Finset.Icc 1 M_cut, (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ))) =
          Real.sqrt (M_cut : ℝ) := by
        have hbij2 : (∑ m ∈ Finset.Icc 1 M_cut, (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ))) =
            ∑ i ∈ Finset.range M_cut, (Real.sqrt ((i + 1 : ℕ) : ℝ) - Real.sqrt (i : ℝ)) := by
          refine Finset.sum_bij (fun m _ => m - 1) ?_ ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_Icc] at hm; simp only [Finset.mem_range]; omega
          · intro m1 hm1 m2 hm2 h; simp only [Finset.mem_Icc] at hm1 hm2; omega
          · intro i hi; simp only [Finset.mem_range] at hi
            exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro m hm; simp only [Finset.mem_Icc] at hm; rw [show m - 1 + 1 = m by omega]
        rw [hbij2, Finset.sum_range_sub (fun i : ℕ => Real.sqrt (i : ℝ))]; simp
      calc (∑ m ∈ Finset.Icc 1 M_cut, (h / Real.sqrt ((m : ℝ) * h)))
          ≤ ∑ m ∈ Finset.Icc 1 M_cut, 2 * Real.sqrt h * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = 2 * Real.sqrt h * Real.sqrt (M_cut : ℝ) := by rw [← Finset.mul_sum, htele]
        _ = 2 * Real.sqrt ((M_cut : ℝ) * h) := by rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
        _ ≤ 2 * Real.sqrt (θ * τ) := by
            refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
            have hM1 : (M_cut : ℝ) ≤ (Nat.floor (θ * ((k + 1 : ℕ) : ℝ)) : ℝ) := Nat.cast_le.mpr (min_le_right _ _)
            have hfl : (Nat.floor (θ * ((k + 1 : ℕ) : ℝ)) : ℝ) ≤ θ * ((k + 1 : ℕ) : ℝ) :=
              Nat.floor_le (by positivity)
            dsimp only [τ]; nlinarith [le_trans hM1 hfl]
    calc (∑ d ∈ (Finset.range k).filter (fun d => k - d ≤ M_cut),
            (((d + 1 : ℕ) : ℝ) * h) ^ α * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h)))
        ≤ τ ^ α * (2 * Real.sqrt (θ * τ)) :=
          le_trans hstep1 (by rw [hbij]; exact mul_le_mul_of_nonneg_left hsum_m (by positivity))
      _ = (2 * Real.sqrt θ) * (τ ^ α * Real.sqrt τ) := by rw [Real.sqrt_mul hθ_pos.le]; ring
      _ = (2 * Real.sqrt θ) * τ ^ (((r + 1 : ℕ) : ℝ) / 2) := by rw [hpow_add]
  have hpartB : (∑ d ∈ (Finset.range k).filter (fun d => ¬ (k - d ≤ M_cut)),
        (((d + 1 : ℕ) : ℝ) * h) ^ α * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) ≤
      (1 / (Real.sqrt θ * (α + 1))) * τ ^ (((r + 1 : ℕ) : ℝ) / 2) := by
    have hstep1 : (∑ d ∈ (Finset.range k).filter (fun d => ¬ (k - d ≤ M_cut)),
          (((d + 1 : ℕ) : ℝ) * h) ^ α * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) ≤
        (1 / Real.sqrt (θ * τ)) * ∑ d ∈ Finset.range k, (((d + 1 : ℕ) : ℝ) * h) ^ α * h := by
      have hsub : (∑ d ∈ (Finset.range k).filter (fun d => ¬ (k - d ≤ M_cut)),
            (((d + 1 : ℕ) : ℝ) * h) ^ α * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) ≤
          ∑ d ∈ (Finset.range k).filter (fun d => ¬ (k - d ≤ M_cut)),
            (1 / Real.sqrt (θ * τ)) * ((((d + 1 : ℕ) : ℝ) * h) ^ α * h) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hdk : d < k := Finset.mem_range.mp (Finset.mem_filter.mp hd).1
        have hnot : ¬ (k - d ≤ M_cut) := (Finset.mem_filter.mp hd).2
        have hgt : Nat.floor (θ * ((k + 1 : ℕ) : ℝ)) < k - d := by
          dsimp only [M_cut] at hnot; omega
        have hfl_lt : θ * ((k + 1 : ℕ) : ℝ) < ((k - d : ℕ) : ℝ) := by
          have h1 := Nat.lt_floor_add_one (θ * ((k + 1 : ℕ) : ℝ))
          have h2 : ((Nat.floor (θ * ((k + 1 : ℕ) : ℝ)) + 1 : ℕ) : ℝ) ≤ ((k - d : ℕ) : ℝ) :=
            Nat.cast_le.mpr (by omega)
          push_cast at h1 h2 ⊢; linarith
        have hτ_lt : θ * τ < ((k - d : ℕ) : ℝ) * h := by dsimp [τ]; nlinarith
        have hinv_le : 1 / Real.sqrt (((k - d : ℕ) : ℝ) * h) ≤ 1 / Real.sqrt (θ * τ) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr (mul_pos hθ_pos hτ)) (Real.sqrt_le_sqrt hτ_lt.le)
        calc (((d + 1 : ℕ) : ℝ) * h) ^ α * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))
            = (1 / Real.sqrt (((k - d : ℕ) : ℝ) * h)) * ((((d + 1 : ℕ) : ℝ) * h) ^ α * h) := by ring
          _ ≤ (1 / Real.sqrt (θ * τ)) * ((((d + 1 : ℕ) : ℝ) * h) ^ α * h) :=
              mul_le_mul_of_nonneg_right hinv_le (by positivity)
      refine le_trans hsub ?_
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
        (by positivity)
    have htele_pow : (∑ d ∈ Finset.range k, (((d + 1 : ℕ) : ℝ) * h) ^ α * h) ≤ τ ^ (α + 1) / (α + 1) := by
      have hterm_le : ∀ d ∈ Finset.range k,
          (((d + 1 : ℕ) : ℝ) * h) ^ α * h ≤
            ((((d + 2 : ℕ) : ℝ) * h) ^ (α + 1) - (((d + 1 : ℕ) : ℝ) * h) ^ (α + 1)) / (α + 1) := by
        intro d _
        let a0 : ℝ := ((d + 1 : ℕ) : ℝ) * h
        let b0 : ℝ := ((d + 2 : ℕ) : ℝ) * h
        have ha0 : 0 < a0 := by dsimp [a0]; positivity
        have hab : a0 < b0 := by dsimp [a0, b0]; push_cast; linarith
        have hba : b0 - a0 = h := by dsimp [a0, b0]; push_cast; ring
        have hcont : ContinuousOn (fun t : ℝ => t ^ (α + 1)) (Icc a0 b0) := fun t ht =>
          (Real.continuousAt_rpow_const t (α + 1) (Or.inl (lt_of_lt_of_le ha0 ht.1).ne')).continuousWithinAt
        have hdiff : ∀ t ∈ Ioo a0 b0, HasDerivAt (fun s : ℝ => s ^ (α + 1)) ((α + 1) * t ^ α) t := by
          intro t ht
          have ht_pos : 0 < t := lt_trans ha0 ht.1
          simpa [add_sub_cancel_right] using Real.hasDerivAt_rpow_const (p := α + 1) (Or.inl ht_pos.ne')
        obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (α + 1))
          (fun t => (α + 1) * t ^ α) hab hcont hdiff
        have hca : a0 ^ α ≤ c ^ α := Real.rpow_le_rpow ha0.le hc.1.le hα_nn
        have hmul : (α + 1) * a0 ^ α * h ≤ b0 ^ (α + 1) - a0 ^ (α + 1) := by
          have h1 : (α + 1) * c ^ α * h = b0 ^ (α + 1) - a0 ^ (α + 1) := by
            rw [hmv, ← hba, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
          nlinarith [mul_le_mul_of_nonneg_left hca hα1_pos.le]
        rw [le_div_iff₀ hα1_pos]
        linarith
      calc (∑ d ∈ Finset.range k, (((d + 1 : ℕ) : ℝ) * h) ^ α * h)
          ≤ ∑ d ∈ Finset.range k, ((((d + 2 : ℕ) : ℝ) * h) ^ (α + 1) - (((d + 1 : ℕ) : ℝ) * h) ^ (α + 1)) / (α + 1) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ d ∈ Finset.range k, ((((d + 2 : ℕ) : ℝ) * h) ^ (α + 1) - (((d + 1 : ℕ) : ℝ) * h) ^ (α + 1))) / (α + 1) :=
            (Finset.sum_div _ _ _).symm
        _ = (τ ^ (α + 1) - h ^ (α + 1)) / (α + 1) := by
            have ht := Finset.sum_range_sub (fun d : ℕ => (((d + 1 : ℕ) : ℝ) * h) ^ (α + 1)) k
            simp only [zero_add, Nat.cast_one, one_mul] at ht
            rw [ht]
        _ ≤ τ ^ (α + 1) / (α + 1) := by
            gcongr; linarith [Real.rpow_pos_of_pos hh (α + 1)]
    have hpow_div : τ ^ (α + 1) / Real.sqrt τ = τ ^ (((r + 1 : ℕ) : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hτ]
      congr 1; dsimp [α]; push_cast; ring
    calc (∑ d ∈ (Finset.range k).filter (fun d => ¬ (k - d ≤ M_cut)),
            (((d + 1 : ℕ) : ℝ) * h) ^ α * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h)))
        ≤ (1 / Real.sqrt (θ * τ)) * (τ ^ (α + 1) / (α + 1)) :=
          le_trans hstep1 (mul_le_mul_of_nonneg_left htele_pow (by positivity))
      _ = (1 / (Real.sqrt θ * (α + 1))) * (τ ^ (α + 1) / Real.sqrt τ) := by
          rw [Real.sqrt_mul hθ_pos.le]
          field_simp [(Real.sqrt_pos.mpr hθ_pos).ne', (Real.sqrt_pos.mpr hτ).ne', hα1_pos.ne']
      _ = (1 / (Real.sqrt θ * (α + 1))) * τ ^ (((r + 1 : ℕ) : ℝ) / 2) := by rw [hpow_div]
  have hconst : 2 * Real.sqrt θ + 1 / (Real.sqrt θ * (α + 1)) ≤ 5 / Real.sqrt ((r + 2 : ℕ) : ℝ) := by
    have hα1_eq : α + 1 = ((r + 2 : ℕ) : ℝ) / 2 := by dsimp [α]; push_cast; ring
    have hθ_eq : Real.sqrt θ = Real.sqrt 2 / Real.sqrt ((r + 2 : ℕ) : ℝ) := by
      dsimp only [θ]; rw [hα1_eq, one_div_div, Real.sqrt_div (by norm_num)]
    have hsum_eq : 2 * Real.sqrt θ + 1 / (Real.sqrt θ * (α + 1)) =
        (3 * Real.sqrt 2) / Real.sqrt ((r + 2 : ℕ) : ℝ) := by
      rw [hθ_eq, hα1_eq]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsr : Real.sqrt ((r + 2 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsqr : Real.sqrt ((r + 2 : ℕ) : ℝ) ^ 2 = ((r + 2 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
      field_simp [hs2, hsr]
      nlinarith [hsq2, hsqr]
    rw [hsum_eq]
    have h3s2 : 3 * Real.sqrt 2 ≤ 5 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
    gcongr
  calc _ ≤ (2 * Real.sqrt θ + 1 / (Real.sqrt θ * (α + 1))) * τ ^ (((r + 1 : ℕ) : ℝ) / 2) := by linarith
    _ ≤ (5 / Real.sqrt ((r + 2 : ℕ) : ℝ)) * τ ^ (((r + 1 : ℕ) : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hconst (by positivity)

private def betaCoeff (C1 : ℝ) : ℕ → ℝ
  | 0 => 1
  | r + 1 => betaCoeff C1 r * (5 * C1 / Real.sqrt ((r + 2 : ℕ) : ℝ))

private lemma betaCoeff_pos {C1 : ℝ} (hC1 : 0 < C1) (r : ℕ) : 0 < betaCoeff C1 r := by
  induction r with
  | zero => exact zero_lt_one
  | succ r ih => unfold betaCoeff; positivity

private lemma betaCoeff_mul_pow_le_geom {C1 T : ℝ} (hC1 : 0 < C1) (hT : 0 < T) :
    ∃ (R0 : ℕ) (B : ℝ), 0 ≤ B ∧ ∀ m : ℕ,
      betaCoeff C1 (R0 + m) * T ^ (((R0 + m : ℕ) : ℝ) / 2) ≤ B * (1 / 2 : ℝ) ^ m := by
  let R0 : ℕ := Nat.ceil ((10 * C1 * Real.sqrt T) ^ 2)
  have hbc0 : 0 < betaCoeff C1 R0 := betaCoeff_pos hC1 R0
  refine ⟨R0, betaCoeff C1 R0 * T ^ ((R0 : ℝ) / 2), by positivity, ?_⟩
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    have hstep : 5 * C1 * Real.sqrt T / Real.sqrt ((R0 + m + 2 : ℕ) : ℝ) ≤ 1 / 2 := by
      have hge : (10 * C1 * Real.sqrt T) ^ 2 ≤ ((R0 + m + 2 : ℕ) : ℝ) := by
        have h1 : (10 * C1 * Real.sqrt T) ^ 2 ≤ (R0 : ℝ) := Nat.le_ceil _
        have h2 : (R0 : ℝ) ≤ ((R0 + m + 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        linarith
      have hsq : 10 * C1 * Real.sqrt T ≤ Real.sqrt ((R0 + m + 2 : ℕ) : ℝ) := by
        calc 10 * C1 * Real.sqrt T = Real.sqrt ((10 * C1 * Real.sqrt T) ^ 2) :=
              (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((R0 + m + 2 : ℕ) : ℝ) := Real.sqrt_le_sqrt hge
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      linarith
    have hpow_step : T ^ (((R0 + (m + 1) : ℕ) : ℝ) / 2) =
        T ^ (((R0 + m : ℕ) : ℝ) / 2) * Real.sqrt T := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT]
      congr 1; push_cast; ring
    have hidx : R0 + (m + 1) = (R0 + m) + 1 := by omega
    rw [hidx, betaCoeff, ← hidx, hpow_step]
    have hbc_m : 0 ≤ betaCoeff C1 (R0 + m) := (betaCoeff_pos hC1 (R0 + m)).le
    calc betaCoeff C1 (R0 + m) * (5 * C1 / Real.sqrt ((R0 + m + 2 : ℕ) : ℝ)) *
            (T ^ (((R0 + m : ℕ) : ℝ) / 2) * Real.sqrt T)
        = (betaCoeff C1 (R0 + m) * T ^ (((R0 + m : ℕ) : ℝ) / 2)) *
            (5 * C1 * Real.sqrt T / Real.sqrt ((R0 + m + 2 : ℕ) : ℝ)) := by ring
      _ ≤ (betaCoeff C1 R0 * T ^ ((R0 : ℝ) / 2) * (1 / 2 : ℝ) ^ m) * (1 / 2 : ℝ) :=
          mul_le_mul ih hstep (by positivity) (by positivity)
      _ = betaCoeff C1 R0 * T ^ ((R0 : ℝ) / 2) * (1 / 2 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring

private lemma tendsto_betaCoeff_mul_pow_zero {C1 T : ℝ} (hC1 : 0 < C1) (hT : 0 < T) :
    Tendsto (fun r : ℕ => betaCoeff C1 r * T ^ ((r : ℝ) / 2)) atTop (𝓝 0) := by
  obtain ⟨R0, B, hB, hle⟩ := betaCoeff_mul_pow_le_geom hC1 hT
  rw [← tendsto_add_atTop_iff_nat R0]
  have hgeom : Tendsto (fun m : ℕ => B * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul B
  exact squeeze_zero (fun m => mul_nonneg (betaCoeff_pos hC1 _).le (by positivity))
    (fun m => by rw [add_comm]; exact hle m) hgeom

private lemma summable_betaCoeff_mul_pow {C1 T : ℝ} (hC1 : 0 < C1) (hT : 0 < T) :
    Summable (fun r : ℕ => betaCoeff C1 r * T ^ ((r : ℝ) / 2)) := by
  obtain ⟨R0, B, hB, hle⟩ := betaCoeff_mul_pow_le_geom hC1 hT
  rw [← summable_nat_add_iff R0]
  have hgeom : Summable (fun m : ℕ => B * (1 / 2 : ℝ) ^ m) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left B
  exact Summable.of_nonneg_of_le (fun m => mul_nonneg (betaCoeff_pos hC1 _).le (by positivity))
    (fun m => by rw [add_comm]; exact hle m) hgeom

private def Dterm (a : Coeff) (h : ℝ) : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ
  | 0, k, j, x, y => gauss (paramVar a h k j x y) (y - x)
  | r + 1, k, j, x, y =>
      ∑ d ∈ Finset.range k,
        ∫ u : ℝ, Dterm a h r d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y

private def Drem (a : Coeff) (h : ℝ) (r k j : ℕ) (x y : ℝ) : ℝ :=
  transDens a h k j x y - ∑ q ∈ Finset.range r, Dterm a h q k j x y

private lemma continuous_paramKernel_joint {T M : ℝ} {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h)
    {k m : ℕ} (hmk : ((m + k : ℕ) : ℝ) * h ≤ T) :
    Continuous (fun p : ℝ × ℝ => paramKernel a h k m p.1 p.2) := by
  have ha_c : ∀ r : ℕ, Continuous (fun y : ℝ => a ((r : ℝ) * h) y) := fun r =>
    ha.1.comp (continuous_const.prodMk continuous_id)
  have hcont_pv : Continuous (fun p : ℝ × ℝ => paramVar a h k m p.1 p.2) := by
    unfold paramVar stepVar
    have h1 : Continuous (fun p : ℝ × ℝ => h * a ((m : ℝ) * h) p.1 ^ 2) :=
      continuous_const.mul (((ha_c m).comp continuous_fst).pow 2)
    have h2 : Continuous (fun p : ℝ × ℝ => ∑ r ∈ Finset.range k, h * a (((m + 1 + r : ℕ) : ℝ) * h) p.2 ^ 2) :=
      continuous_finsetSum _ fun r _ => continuous_const.mul (((ha_c (m + 1 + r)).comp continuous_snd).pow 2)
    exact h1.add h2
  have hcont_fv : Continuous (fun p : ℝ × ℝ => frozenVar a h k m p.2) := by
    unfold frozenVar stepVar
    exact continuous_finsetSum _ fun r _ => continuous_const.mul (((ha_c (m + r)).comp continuous_snd).pow 2)
  have hpv_pos : ∀ p : ℝ × ℝ, 0 < paramVar a h k m p.1 p.2 := fun p =>
    lt_of_lt_of_le (by positivity) (paramVar_bounds ha hh hmk p.1 p.2).1
  have hfv_pos : ∀ p : ℝ × ℝ, 0 < frozenVar a h k m p.2 := fun p =>
    lt_of_lt_of_le (by positivity) (frozenVar_bounds ha hh hmk p.2).1
  unfold paramKernel frozenDens gauss
  have h1 : Continuous (fun p : ℝ × ℝ => (Real.sqrt (2 * Real.pi * paramVar a h k m p.1 p.2))⁻¹ *
      Real.exp (-((p.2 - p.1) ^ 2) / (2 * paramVar a h k m p.1 p.2))) :=
    ((Continuous.sqrt (continuous_const.mul hcont_pv)).inv₀
      (fun p => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hpv_pos p))).ne')).mul
      (Real.continuous_exp.comp
        ((((continuous_snd.sub continuous_fst).pow 2).neg).div
          (continuous_const.mul hcont_pv)
          (fun p => (mul_pos (by norm_num) (hpv_pos p)).ne')))
  have h2 : Continuous (fun p : ℝ × ℝ => (Real.sqrt (2 * Real.pi * frozenVar a h k m p.2))⁻¹ *
      Real.exp (-((p.2 - p.1) ^ 2) / (2 * frozenVar a h k m p.2))) :=
    ((Continuous.sqrt (continuous_const.mul hcont_fv)).inv₀
      (fun p => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hfv_pos p))).ne')).mul
      (Real.continuous_exp.comp
        ((((continuous_snd.sub continuous_fst).pow 2).neg).div
          (continuous_const.mul hcont_fv)
          (fun p => (mul_pos (by norm_num) (hfv_pos p)).ne')))
  exact h1.sub h2

private lemma Dterm_stronglyMeasurable {T M : ℝ} {a : Coeff} (ha : regular T M a)
    {h : ℝ} (hh : 0 < h) :
    ∀ (r k j : ℕ), ((j + k + 1 : ℕ) : ℝ) * h ≤ T →
      StronglyMeasurable (fun p : ℝ × ℝ => Dterm a h r k j p.1 p.2) := by
  intro r
  induction r with
  | zero =>
    intro k j hjk1
    have hjk : ((j + k : ℕ) : ℝ) * h ≤ T := by
      have : ((j + k : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
      nlinarith
    have hcont : Continuous (fun p : ℝ × ℝ => Dterm a h 0 k j p.1 p.2) := by
      have h1 := continuous_paramKernel_joint ha hh hjk
      have ha_c : ∀ r : ℕ, Continuous (fun y : ℝ => a ((r : ℝ) * h) y) := fun r =>
        ha.1.comp (continuous_const.prodMk continuous_id)
      have hcont_fv : Continuous (fun p : ℝ × ℝ => frozenVar a h k j p.2) := by
        unfold frozenVar stepVar
        exact continuous_finsetSum _ fun r _ => continuous_const.mul (((ha_c (j + r)).comp continuous_snd).pow 2)
      have hfv_pos : ∀ p : ℝ × ℝ, 0 < frozenVar a h k j p.2 := fun p =>
        lt_of_lt_of_le (by positivity) (frozenVar_bounds ha hh hjk p.2).1
      have h2 : Continuous (fun p : ℝ × ℝ => frozenDens a h k j p.1 p.2) := by
        unfold frozenDens gauss
        exact ((Continuous.sqrt (continuous_const.mul hcont_fv)).inv₀
          (fun p => (Real.sqrt_pos.mpr (mul_pos (by positivity) (hfv_pos p))).ne')).mul
          (Real.continuous_exp.comp
            ((((continuous_snd.sub continuous_fst).pow 2).neg).div
              (continuous_const.mul hcont_fv)
              (fun p => (mul_pos (by norm_num) (hfv_pos p)).ne')))
      have heq : (fun p : ℝ × ℝ => Dterm a h 0 k j p.1 p.2) =
          fun p => paramKernel a h k j p.1 p.2 + frozenDens a h k j p.1 p.2 := by
        funext p; unfold Dterm paramKernel; ring
      rw [heq]; exact h1.add h2
    exact hcont.stronglyMeasurable
  | succ r ih =>
    intro k j hjk1
    have hjk : ((j + k : ℕ) : ℝ) * h ≤ T := by
      have : ((j + k : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
      nlinarith
    simp only [Dterm]
    refine Finset.stronglyMeasurable_fun_sum (Finset.range k) fun d hd => ?_
    have hdk : d < k := Finset.mem_range.mp hd
    have hdj1 : ((j + d + 1 : ℕ) : ℝ) * h ≤ T := by
      have : ((j + d + 1 : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      nlinarith
    have hrem : (((j + d + 1) + (k - 1 - d) : ℕ) : ℝ) * h ≤ T := by
      have : (j + d + 1) + (k - 1 - d) = j + k := by omega
      rwa [this]
    have hsm_d : StronglyMeasurable (fun p : ℝ × ℝ => Dterm a h r d j p.1 p.2) := ih d j hdj1
    have hm1 : Measurable (fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk measurable_snd
    have h1 : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => Dterm a h r d j q.1.1 q.2) :=
      hsm_d.comp_measurable hm1
    have h2 : StronglyMeasurable (fun q : (ℝ × ℝ) × ℝ => paramKernel a h (k - 1 - d) (j + d + 1) q.2 q.1.2) :=
      ((continuous_paramKernel_joint ha hh hrem).comp
        (continuous_snd.prodMk (continuous_snd.comp continuous_fst))).stronglyMeasurable
    exact (h1.mul h2).integral_prod_right

private lemma Dterm_props {T M : ℝ} (hM : 1 ≤ M) {a : Coeff} (ha : regular T M a) {h : ℝ} (hh : 0 < h) :
    let c0 : ℝ := 4 * M ^ 2
    let C1 : ℝ := 18 * M ^ 4
    ∀ (r k j : ℕ), ((j + k + 1 : ℕ) : ℝ) * h ≤ T →
      StronglyMeasurable (fun p : ℝ × ℝ => Dterm a h r k j p.1 p.2) ∧
      ∀ x y : ℝ, |Dterm a h r k j x y| ≤
        2 * M * betaCoeff C1 r * (((k + 1 : ℕ) : ℝ) * h) ^ ((r : ℝ) / 2) *
          gauss (c0 * (((k + 1 : ℕ) : ℝ) * h)) (y - x) := by
  intro c0 C1 r
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  induction r with
  | zero =>
    intro k j hjk1
    have hjk : ((j + k : ℕ) : ℝ) * h ≤ T := by
      have : ((j + k : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
      nlinarith
    refine ⟨Dterm_stronglyMeasurable ha hh 0 k j hjk1, fun x y => ?_⟩
    let τ : ℝ := ((k + 1 : ℕ) : ℝ) * h
    have hτ : 0 < τ := by dsimp [τ]; positivity
    have ⟨hlo, hhi⟩ := paramVar_bounds ha hh hjk x y
    have hle_c0 : paramVar a h k j x y ≤ c0 * τ := by dsimp [c0]; nlinarith
    simp only [Dterm, betaCoeff, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    rw [abs_of_nonneg (gauss_nonneg (lt_of_lt_of_le hτ hlo) _)]
    calc gauss (paramVar a h k j x y) (y - x)
        ≤ Real.sqrt ((c0 * τ) / paramVar a h k j x y) * gauss (c0 * τ) (y - x) :=
          gauss_mono_var (lt_of_lt_of_le hτ hlo) hle_c0 (y - x)
      _ ≤ 2 * M * gauss (c0 * τ) (y - x) := by
          refine mul_le_mul_of_nonneg_right ?_ (gauss_nonneg (mul_pos hc0 hτ) _)
          have h1 : (c0 * τ) / paramVar a h k j x y ≤ (2 * M) ^ 2 := by
            rw [div_le_iff₀ (lt_of_lt_of_le hτ hlo)]
            dsimp [c0]; nlinarith
          calc Real.sqrt ((c0 * τ) / paramVar a h k j x y)
              ≤ Real.sqrt ((2 * M) ^ 2) := Real.sqrt_le_sqrt h1
            _ = 2 * M := Real.sqrt_sq (by linarith)
  | succ r ih =>
    intro k j hjk1
    have hjk : ((j + k : ℕ) : ℝ) * h ≤ T := by
      have : ((j + k : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
      nlinarith
    constructor
    · exact Dterm_stronglyMeasurable ha hh (r + 1) k j hjk1
    · intro x y
      let τ : ℝ := ((k + 1 : ℕ) : ℝ) * h
      have hτ : 0 < τ := by dsimp [τ]; positivity
      have hterm_d : ∀ d ∈ Finset.range k,
          |∫ u : ℝ, Dterm a h r d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y| ≤
            (2 * M * betaCoeff C1 r * C1 * gauss (c0 * τ) (y - x)) *
              ((((d + 1 : ℕ) : ℝ) * h) ^ ((r : ℝ) / 2) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) := by
        intro d hd
        have hdk : d < k := Finset.mem_range.mp hd
        have hdj1 : ((j + d + 1 : ℕ) : ℝ) * h ≤ T := by
          have : ((j + d + 1 : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          nlinarith
        have hrem : (((j + d + 1) + (k - 1 - d) : ℕ) : ℝ) * h ≤ T := by
          have : (j + d + 1) + (k - 1 - d) = j + k := by omega
          rwa [this]
        let τ1 : ℝ := ((d + 1 : ℕ) : ℝ) * h
        let τ2 : ℝ := ((k - d : ℕ) : ℝ) * h
        have hτ1 : 0 < τ1 := by dsimp [τ1]; positivity
        have hkd_pos : 0 < k - d := by omega
        have hτ2 : 0 < τ2 := mul_pos (Nat.cast_pos.mpr hkd_pos) hh
        have hτ12 : τ1 + τ2 = τ := by
          dsimp [τ1, τ2, τ]
          have : (d + 1) + (k - d) = k + 1 := by omega
          have hcast : ((d + 1 : ℕ) : ℝ) + ((k - d : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by exact_mod_cast this
          rw [← add_mul, hcast]
        have hrem_idx : k - 1 - d + 1 = k - d := by omega
        obtain ⟨hsm_d, hbd_d⟩ := ih d j hdj1
        have hpk_d : ∀ u : ℝ, |paramKernel a h (k - 1 - d) (j + d + 1) u y| ≤
            C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u) := fun u => by
          simpa [hrem_idx, τ2, c0, C1] using abs_paramKernel_le ha hM hh hrem u y
        let K_d : ℝ := 2 * M * betaCoeff C1 r * τ1 ^ ((r : ℝ) / 2) * (C1 * (h / Real.sqrt τ2))
        have hbc_pos : 0 < betaCoeff C1 r := betaCoeff_pos hC1 r
        have hKd_nn : 0 ≤ K_d := by dsimp [K_d]; positivity
        have hint_dom : Integrable (fun u : ℝ => K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))) := by
          refine ((integrable_gauss (mul_pos hc0 hτ1) x).const_mul (K_d * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹)).mono' ?_ ?_
          · have hc : Continuous (fun u : ℝ => K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))) := by
              unfold gauss; fun_prop
            exact hc.stronglyMeasurable.aestronglyMeasurable
          · refine ae_of_all _ fun u => ?_
            have hg1 : 0 ≤ gauss (c0 * τ1) (u - x) := gauss_nonneg (mul_pos hc0 hτ1) _
            have hg2 : 0 ≤ gauss (c0 * τ2) (y - u) := gauss_nonneg (mul_pos hc0 hτ2) _
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hKd_nn (mul_nonneg hg1 hg2))]
            have hgle := gauss_le_inv_sqrt (mul_pos hc0 hτ2) (y - u)
            calc K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))
                ≤ K_d * (gauss (c0 * τ1) (u - x) * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹) := by gcongr
              _ = K_d * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹ * gauss (c0 * τ1) (u - x) := by ring
        have hint_lhs : Integrable (fun u : ℝ => Dterm a h r d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) := by
          refine hint_dom.mono' ?_ ?_
          · exact ((hsm_d.comp_measurable (measurable_const.prodMk measurable_id)).mul
              (continuous_paramKernel ha hh hrem y).stronglyMeasurable).aestronglyMeasurable
          · refine ae_of_all _ fun u => ?_
            rw [Real.norm_eq_abs, abs_mul]
            have h1nn : 0 ≤ 2 * M * betaCoeff C1 r * τ1 ^ ((r : ℝ) / 2) * gauss (c0 * τ1) (u - x) :=
              mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
            calc |Dterm a h r d j x u| * |paramKernel a h (k - 1 - d) (j + d + 1) u y|
                ≤ (2 * M * betaCoeff C1 r * τ1 ^ ((r : ℝ) / 2) * gauss (c0 * τ1) (u - x)) *
                    (C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) :=
                  mul_le_mul (hbd_d x u) (hpk_d u) (abs_nonneg _) h1nn
              _ = K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by dsimp [K_d]; ring
        have hconv : (∫ u : ℝ, gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) = gauss (c0 * τ) (y - x) := by
          rw [gauss_conv (mul_pos hc0 hτ1) (mul_pos hc0 hτ2) x y, ← mul_add, hτ12]
        calc |∫ u : ℝ, Dterm a h r d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y|
            ≤ ∫ u : ℝ, |Dterm a h r d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y| := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun u : ℝ =>
                  Dterm a h r d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y)
          _ ≤ ∫ u : ℝ, K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by
              refine integral_mono hint_lhs.abs hint_dom fun u => ?_
              rw [abs_mul]
              have h1nn : 0 ≤ 2 * M * betaCoeff C1 r * τ1 ^ ((r : ℝ) / 2) * gauss (c0 * τ1) (u - x) :=
                mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
              calc |Dterm a h r d j x u| * |paramKernel a h (k - 1 - d) (j + d + 1) u y|
                  ≤ (2 * M * betaCoeff C1 r * τ1 ^ ((r : ℝ) / 2) * gauss (c0 * τ1) (u - x)) *
                      (C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) :=
                    mul_le_mul (hbd_d x u) (hpk_d u) (abs_nonneg _) h1nn
                _ = K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by dsimp [K_d]; ring
          _ = K_d * gauss (c0 * τ) (y - x) := by rw [integral_const_mul, hconv]
          _ = (2 * M * betaCoeff C1 r * C1 * gauss (c0 * τ) (y - x)) *
                (τ1 ^ ((r : ℝ) / 2) * (h / Real.sqrt τ2)) := by dsimp [K_d]; ring
      have hfac_nn : 0 ≤ 2 * M * betaCoeff C1 r * C1 * gauss (c0 * τ) (y - x) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (betaCoeff_pos hC1 r).le) hC1.le)
          (gauss_nonneg (mul_pos hc0 hτ) _)
      change |∑ d ∈ Finset.range k, ∫ u : ℝ, Dterm a h r d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y| ≤ _
      calc |∑ d ∈ Finset.range k, ∫ u : ℝ, Dterm a h r d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y|
          ≤ ∑ d ∈ Finset.range k, |∫ u : ℝ, Dterm a h r d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ (2 * M * betaCoeff C1 r * C1 * gauss (c0 * τ) (y - x)) *
              ∑ d ∈ Finset.range k,
                (((d + 1 : ℕ) : ℝ) * h) ^ ((r : ℝ) / 2) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h)) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_d
        _ ≤ (2 * M * betaCoeff C1 r * C1 * gauss (c0 * τ) (y - x)) *
              ((5 / Real.sqrt ((r + 2 : ℕ) : ℝ)) * τ ^ (((r + 1 : ℕ) : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (sum_rpow_div_sqrt_le hh r k) hfac_nn
        _ = 2 * M * betaCoeff C1 (r + 1) * τ ^ (((r + 1 : ℕ) : ℝ) / 2) * gauss (c0 * τ) (y - x) := by
            simp only [betaCoeff]; ring

private lemma Drem_props {T M : ℝ} (hT : 0 < T) (hM : 1 ≤ M) {a : Coeff} (ha : regular T M a)
    {h : ℝ} (hh : 0 < h) :
    let c0 : ℝ := 4 * M ^ 2
    let C1 : ℝ := 18 * M ^ 4
    let lam : ℝ := (6 * C1) ^ 2
    let K0 : ℝ := 2 * (2 * M + C1 * Real.sqrt T)
    ∀ (r k j : ℕ), ((j + k + 1 : ℕ) : ℝ) * h ≤ T → ∀ x y : ℝ,
      |Drem a h r k j x y| ≤
        K0 * Real.exp (lam * T) * betaCoeff C1 r * (((k + 1 : ℕ) : ℝ) * h) ^ ((r : ℝ) / 2) *
          gauss (c0 * (((k + 1 : ℕ) : ℝ) * h)) (y - x) := by
  intro c0 C1 lam K0 r
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hK0 : 0 < K0 := by dsimp [K0]; positivity
  have hDrem_rec : ∀ (q k j : ℕ), ((j + k + 1 : ℕ) : ℝ) * h ≤ T → ∀ x y : ℝ,
      Drem a h (q + 1) k j x y =
        ∑ d ∈ Finset.range k,
          ∫ u : ℝ, Drem a h q d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y := by
    intro q k j hjk1 x y
    have hjk : ((j + k : ℕ) : ℝ) * h ≤ T := by
      have : ((j + k : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
      nlinarith
    unfold Drem
    rw [Finset.sum_range_succ']
    have htd := transDens_parametrix ha hh hjk x y
    have hD0 : Dterm a h 0 k j x y = frozenDens a h k j x y + paramKernel a h k j x y := by
      unfold Dterm paramKernel; ring
    rw [htd, hD0]
    have hsum_step : ∑ s ∈ Finset.range q, Dterm a h (s + 1) k j x y =
        ∑ d ∈ Finset.range k, ∑ s ∈ Finset.range q,
          ∫ u : ℝ, Dterm a h s d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y := by
      simp only [Dterm]
      exact Finset.sum_comm
    rw [hsum_step]
    have hsub : (frozenDens a h k j x y + paramKernel a h k j x y +
          ∑ d ∈ Finset.range k, ∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) -
        ((∑ d ∈ Finset.range k, ∑ s ∈ Finset.range q,
            ∫ u : ℝ, Dterm a h s d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) +
          (frozenDens a h k j x y + paramKernel a h k j x y)) =
        ∑ d ∈ Finset.range k,
          ((∫ u : ℝ, transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) -
            ∑ s ∈ Finset.range q, ∫ u : ℝ, Dterm a h s d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) := by
      rw [Finset.sum_sub_distrib]; ring
    rw [hsub]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdk : d < k := Finset.mem_range.mp hd
    have hdj1 : ((j + d + 1 : ℕ) : ℝ) * h ≤ T := by
      have : ((j + d + 1 : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      nlinarith
    have hdj : ((j + d : ℕ) : ℝ) * h ≤ T := by
      have : ((j + d : ℕ) : ℝ) ≤ ((j + d + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
      nlinarith
    have hrem : (((j + d + 1) + (k - 1 - d) : ℕ) : ℝ) * h ≤ T := by
      have : (j + d + 1) + (k - 1 - d) = j + k := by omega
      rwa [this]
    let τ1 : ℝ := ((d + 1 : ℕ) : ℝ) * h
    let τ2 : ℝ := ((k - d : ℕ) : ℝ) * h
    have hτ1 : 0 < τ1 := by dsimp [τ1]; positivity
    have hkd_pos : 0 < k - d := by omega
    have hτ2 : 0 < τ2 := mul_pos (Nat.cast_pos.mpr hkd_pos) hh
    have hrem_idx : k - 1 - d + 1 = k - d := by omega
    have hpk_d : ∀ u : ℝ, |paramKernel a h (k - 1 - d) (j + d + 1) u y| ≤
        C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u) := fun u => by
      simpa [hrem_idx, τ2, c0, C1] using abs_paramKernel_le ha hM hh hrem u y
    have hint_g2 : ∀ (M_c : ℝ), 0 ≤ M_c →
        Integrable (fun u : ℝ => M_c * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))) := by
      intro M_c hMc
      refine ((integrable_gauss (mul_pos hc0 hτ1) x).const_mul (M_c * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹)).mono' ?_ ?_
      · have hc : Continuous (fun u : ℝ => M_c * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))) := by
          unfold gauss; fun_prop
        exact hc.stronglyMeasurable.aestronglyMeasurable
      · refine ae_of_all _ fun u => ?_
        have hg1 : 0 ≤ gauss (c0 * τ1) (u - x) := gauss_nonneg (mul_pos hc0 hτ1) _
        have hg2 : 0 ≤ gauss (c0 * τ2) (y - u) := gauss_nonneg (mul_pos hc0 hτ2) _
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hMc (mul_nonneg hg1 hg2))]
        have hgle := gauss_le_inv_sqrt (mul_pos hc0 hτ2) (y - u)
        calc M_c * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))
            ≤ M_c * (gauss (c0 * τ1) (u - x) * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹) := by gcongr
          _ = M_c * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹ * gauss (c0 * τ1) (u - x) := by ring
    obtain ⟨hnnd, _, hsmd, _, _⟩ := transDens_props ha hh d j hdj
    have hint_td : Integrable (fun u : ℝ => transDens a h d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) := by
      refine (hint_g2 (K0 * Real.exp (lam * τ1) * (C1 * (h / Real.sqrt τ2))) (by positivity)).mono' ?_ ?_
      · exact ((hsmd.comp_measurable (measurable_const.prodMk measurable_id)).mul
          (continuous_paramKernel ha hh hrem y).stronglyMeasurable).aestronglyMeasurable
      · refine ae_of_all _ fun u => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnnd x u)]
        have h1nn : 0 ≤ K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x) :=
          mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
        calc transDens a h d j x u * |paramKernel a h (k - 1 - d) (j + d + 1) u y|
            ≤ (K0 * Real.exp (lam * τ1) * gauss (c0 * τ1) (u - x)) *
                (C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) :=
              mul_le_mul (transDens_gauss_bound hT hM ha hh d j hdj1 x u) (hpk_d u) (abs_nonneg _) h1nn
          _ = K0 * Real.exp (lam * τ1) * (C1 * (h / Real.sqrt τ2)) *
                (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by ring
    have hint_s : ∀ s ∈ Finset.range q,
        Integrable (fun u : ℝ => Dterm a h s d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) := by
      intro s _
      obtain ⟨hsms, hbds⟩ := Dterm_props hM ha hh s d j hdj1
      have hbc_pos := betaCoeff_pos hC1 s
      refine (hint_g2 (2 * M * betaCoeff C1 s * τ1 ^ ((s : ℝ) / 2) * (C1 * (h / Real.sqrt τ2))) (by positivity)).mono' ?_ ?_
      · exact ((hsms.comp_measurable (measurable_const.prodMk measurable_id)).mul
          (continuous_paramKernel ha hh hrem y).stronglyMeasurable).aestronglyMeasurable
      · refine ae_of_all _ fun u => ?_
        rw [Real.norm_eq_abs, abs_mul]
        have h1nn : 0 ≤ 2 * M * betaCoeff C1 s * τ1 ^ ((s : ℝ) / 2) * gauss (c0 * τ1) (u - x) :=
          mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
        calc |Dterm a h s d j x u| * |paramKernel a h (k - 1 - d) (j + d + 1) u y|
            ≤ (2 * M * betaCoeff C1 s * τ1 ^ ((s : ℝ) / 2) * gauss (c0 * τ1) (u - x)) *
                (C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) :=
              mul_le_mul (hbds x u) (hpk_d u) (abs_nonneg _) h1nn
          _ = 2 * M * betaCoeff C1 s * τ1 ^ ((s : ℝ) / 2) * (C1 * (h / Real.sqrt τ2)) *
                (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by ring
    rw [← integral_finsetSum _ hint_s, ← integral_sub hint_td (integrable_finsetSum _ hint_s)]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [← Finset.sum_mul, ← sub_mul]
  induction r with
  | zero =>
    intro k j hjk1 x y
    have hjk : ((j + k : ℕ) : ℝ) * h ≤ T := by
      have : ((j + k : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
      nlinarith
    have hτ_le : ((k + 1 : ℕ) : ℝ) * h ≤ T := by
      have : ((k + 1 : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      nlinarith
    simp only [Drem, Finset.range_zero, Finset.sum_empty, sub_zero, betaCoeff, Nat.cast_zero,
      zero_div, Real.rpow_zero, mul_one]
    rw [abs_of_nonneg ((transDens_props ha hh k j hjk).1 x y)]
    have hexp_le : Real.exp (lam * (((k + 1 : ℕ) : ℝ) * h)) ≤ Real.exp (lam * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hτ_le hlam.le)
    have hg_nn : 0 ≤ gauss (c0 * (((k + 1 : ℕ) : ℝ) * h)) (y - x) := gauss_nonneg (by positivity) _
    calc transDens a h k j x y
        ≤ K0 * Real.exp (lam * (((k + 1 : ℕ) : ℝ) * h)) * gauss (c0 * (((k + 1 : ℕ) : ℝ) * h)) (y - x) :=
          transDens_gauss_bound hT hM ha hh k j hjk1 x y
      _ ≤ K0 * Real.exp (lam * T) * gauss (c0 * (((k + 1 : ℕ) : ℝ) * h)) (y - x) := by gcongr
  | succ r ih =>
    intro k j hjk1 x y
    let τ : ℝ := ((k + 1 : ℕ) : ℝ) * h
    have hτ : 0 < τ := by dsimp [τ]; positivity
    have hjk : ((j + k : ℕ) : ℝ) * h ≤ T := by
      have : ((j + k : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
      nlinarith
    rw [hDrem_rec r k j hjk1 x y]
    have hterm_d : ∀ d ∈ Finset.range k,
        |∫ u : ℝ, Drem a h r d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y| ≤
          (K0 * Real.exp (lam * T) * betaCoeff C1 r * C1 * gauss (c0 * τ) (y - x)) *
            ((((d + 1 : ℕ) : ℝ) * h) ^ ((r : ℝ) / 2) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h))) := by
      intro d hd
      have hdk : d < k := Finset.mem_range.mp hd
      have hdj1 : ((j + d + 1 : ℕ) : ℝ) * h ≤ T := by
        have : ((j + d + 1 : ℕ) : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        nlinarith
      have hdj : ((j + d : ℕ) : ℝ) * h ≤ T := by
        have : ((j + d : ℕ) : ℝ) ≤ ((j + d + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
        nlinarith
      have hrem : (((j + d + 1) + (k - 1 - d) : ℕ) : ℝ) * h ≤ T := by
        have : (j + d + 1) + (k - 1 - d) = j + k := by omega
        rwa [this]
      let τ1 : ℝ := ((d + 1 : ℕ) : ℝ) * h
      let τ2 : ℝ := ((k - d : ℕ) : ℝ) * h
      have hτ1 : 0 < τ1 := by dsimp [τ1]; positivity
      have hkd_pos : 0 < k - d := by omega
      have hτ2 : 0 < τ2 := mul_pos (Nat.cast_pos.mpr hkd_pos) hh
      have hτ12 : τ1 + τ2 = τ := by
        dsimp [τ1, τ2, τ]
        have : (d + 1) + (k - d) = k + 1 := by omega
        have hcast : ((d + 1 : ℕ) : ℝ) + ((k - d : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by exact_mod_cast this
        rw [← add_mul, hcast]
      have hrem_idx : k - 1 - d + 1 = k - d := by omega
      have hpk_d : ∀ u : ℝ, |paramKernel a h (k - 1 - d) (j + d + 1) u y| ≤
          C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u) := fun u => by
        simpa [hrem_idx, τ2, c0, C1] using abs_paramKernel_le ha hM hh hrem u y
      let K_d : ℝ := K0 * Real.exp (lam * T) * betaCoeff C1 r * τ1 ^ ((r : ℝ) / 2) * (C1 * (h / Real.sqrt τ2))
      have hbc_pos := betaCoeff_pos hC1 r
      have hKd_nn : 0 ≤ K_d := by dsimp [K_d]; positivity
      have hint_dom : Integrable (fun u : ℝ => K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))) := by
        refine ((integrable_gauss (mul_pos hc0 hτ1) x).const_mul (K_d * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹)).mono' ?_ ?_
        · have hc : Continuous (fun u : ℝ => K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))) := by
            unfold gauss; fun_prop
          exact hc.stronglyMeasurable.aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          have hg1 : 0 ≤ gauss (c0 * τ1) (u - x) := gauss_nonneg (mul_pos hc0 hτ1) _
          have hg2 : 0 ≤ gauss (c0 * τ2) (y - u) := gauss_nonneg (mul_pos hc0 hτ2) _
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hKd_nn (mul_nonneg hg1 hg2))]
          have hgle := gauss_le_inv_sqrt (mul_pos hc0 hτ2) (y - u)
          calc K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u))
              ≤ K_d * (gauss (c0 * τ1) (u - x) * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹) := by gcongr
            _ = K_d * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹ * gauss (c0 * τ1) (u - x) := by ring
      have hsm_rem : StronglyMeasurable (fun u : ℝ => Drem a h r d j x u) := by
        unfold Drem
        refine ((transDens_props ha hh d j hdj).2.2.1.comp_measurable (measurable_const.prodMk measurable_id)).sub ?_
        exact Finset.stronglyMeasurable_fun_sum (Finset.range r) fun s _ =>
          (Dterm_props hM ha hh s d j hdj1).1.comp_measurable (measurable_const.prodMk measurable_id)
      have hint_lhs : Integrable (fun u : ℝ => Drem a h r d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y) := by
        refine hint_dom.mono' ?_ ?_
        · exact (hsm_rem.mul (continuous_paramKernel ha hh hrem y).stronglyMeasurable).aestronglyMeasurable
        · refine ae_of_all _ fun u => ?_
          rw [Real.norm_eq_abs, abs_mul]
          have h1nn : 0 ≤ K0 * Real.exp (lam * T) * betaCoeff C1 r * τ1 ^ ((r : ℝ) / 2) * gauss (c0 * τ1) (u - x) :=
            mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
          calc |Drem a h r d j x u| * |paramKernel a h (k - 1 - d) (j + d + 1) u y|
              ≤ (K0 * Real.exp (lam * T) * betaCoeff C1 r * τ1 ^ ((r : ℝ) / 2) * gauss (c0 * τ1) (u - x)) *
                  (C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) :=
                mul_le_mul (ih d j hdj1 x u) (hpk_d u) (abs_nonneg _) h1nn
            _ = K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by dsimp [K_d]; ring
      have hconv : (∫ u : ℝ, gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) = gauss (c0 * τ) (y - x) := by
        rw [gauss_conv (mul_pos hc0 hτ1) (mul_pos hc0 hτ2) x y, ← mul_add, hτ12]
      calc |∫ u : ℝ, Drem a h r d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y|
          ≤ ∫ u : ℝ, |Drem a h r d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun u : ℝ =>
                Drem a h r d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y)
        _ ≤ ∫ u : ℝ, K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by
            refine integral_mono hint_lhs.abs hint_dom fun u => ?_
            rw [abs_mul]
            have h1nn : 0 ≤ K0 * Real.exp (lam * T) * betaCoeff C1 r * τ1 ^ ((r : ℝ) / 2) * gauss (c0 * τ1) (u - x) :=
              mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
            calc |Drem a h r d j x u| * |paramKernel a h (k - 1 - d) (j + d + 1) u y|
                ≤ (K0 * Real.exp (lam * T) * betaCoeff C1 r * τ1 ^ ((r : ℝ) / 2) * gauss (c0 * τ1) (u - x)) *
                    (C1 * (h / Real.sqrt τ2) * gauss (c0 * τ2) (y - u)) :=
                  mul_le_mul (ih d j hdj1 x u) (hpk_d u) (abs_nonneg _) h1nn
              _ = K_d * (gauss (c0 * τ1) (u - x) * gauss (c0 * τ2) (y - u)) := by dsimp [K_d]; ring
        _ = K_d * gauss (c0 * τ) (y - x) := by rw [integral_const_mul, hconv]
        _ = (K0 * Real.exp (lam * T) * betaCoeff C1 r * C1 * gauss (c0 * τ) (y - x)) *
              (τ1 ^ ((r : ℝ) / 2) * (h / Real.sqrt τ2)) := by dsimp [K_d]; ring
    have hfac_nn : 0 ≤ K0 * Real.exp (lam * T) * betaCoeff C1 r * C1 * gauss (c0 * τ) (y - x) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (betaCoeff_pos hC1 r).le) hC1.le)
        (gauss_nonneg (mul_pos hc0 hτ) _)
    calc |∑ d ∈ Finset.range k, ∫ u : ℝ, Drem a h r d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y|
        ≤ ∑ d ∈ Finset.range k, |∫ u : ℝ, Drem a h r d j x u * paramKernel a h (k - 1 - d) (j + d + 1) u y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ (K0 * Real.exp (lam * T) * betaCoeff C1 r * C1 * gauss (c0 * τ) (y - x)) *
            ∑ d ∈ Finset.range k,
              (((d + 1 : ℕ) : ℝ) * h) ^ ((r : ℝ) / 2) * (h / Real.sqrt (((k - d : ℕ) : ℝ) * h)) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_d
      _ ≤ (K0 * Real.exp (lam * T) * betaCoeff C1 r * C1 * gauss (c0 * τ) (y - x)) *
            ((5 / Real.sqrt ((r + 2 : ℕ) : ℝ)) * τ ^ (((r + 1 : ℕ) : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (sum_rpow_div_sqrt_le hh r k) hfac_nn
      _ = K0 * Real.exp (lam * T) * betaCoeff C1 (r + 1) * τ ^ (((r + 1 : ℕ) : ℝ) / 2) * gauss (c0 * τ) (y - x) := by
          simp only [betaCoeff]; ring

-- ### Section 8: Continuous Parametrix Kernel, Riemann Convergence, and `Dterm → Cterm`

private def contVar (a : Coeff) (s u y : ℝ) : ℝ :=
  ∫ ξ in s..u, (a ξ y) ^ 2

private def contFrozen (a : Coeff) (s u x y : ℝ) : ℝ :=
  gauss (contVar a s u y) (y - x)

private def contKernel (a : Coeff) (s u x y : ℝ) : ℝ :=
  ((a s x) ^ 2 - (a s y) ^ 2) * dgauss (contVar a s u y) (y - x)

private def Cterm (a : Coeff) : ℕ → ℝ → ℝ → ℝ → ℝ → ℝ
  | 0, s, u, x, y => contFrozen a s u x y
  | r + 1, s, u, x, y => ∫ ξ in Ioo s u, ∫ z : ℝ, Cterm a r s ξ x z * contKernel a ξ u z y

private lemma contVar_bounds {T M : ℝ} {a : Coeff} (ha : regular T M a)
    {s u : ℝ} (hs : 0 ≤ s) (hsu : s ≤ u) (hu : u ≤ T) (y : ℝ) :
    u - s ≤ contVar a s u y ∧ contVar a s u y ≤ M ^ 2 * (u - s) := by
  have hcont : Continuous (fun ξ : ℝ => (a ξ y) ^ 2) :=
    (ha.1.comp (continuous_id.prodMk continuous_const)).pow 2
  have hint : IntervalIntegrable (fun ξ : ℝ => (a ξ y) ^ 2) volume s u := hcont.intervalIntegrable s u
  have hmem : ∀ ξ ∈ Icc s u, 1 ≤ (a ξ y) ^ 2 ∧ (a ξ y) ^ 2 ≤ M ^ 2 := by
    intro ξ hξ
    have hξT : ξ ∈ Icc 0 T := ⟨le_trans hs hξ.1, le_trans hξ.2 hu⟩
    have ⟨hlo, hhi⟩ := (ha.2 ξ hξT).1 y
    constructor <;> nlinarith
  unfold contVar
  constructor
  · calc u - s = ∫ _ξ in s..u, (1 : ℝ) := by simp
      _ ≤ ∫ ξ in s..u, (a ξ y) ^ 2 :=
          intervalIntegral.integral_mono_on hsu intervalIntegrable_const hint fun ξ hξ => (hmem ξ hξ).1
  · calc ∫ ξ in s..u, (a ξ y) ^ 2
        ≤ ∫ _ξ in s..u, M ^ 2 :=
          intervalIntegral.integral_mono_on hsu hint intervalIntegrable_const fun ξ hξ => (hmem ξ hξ).2
      _ = M ^ 2 * (u - s) := by simp [mul_comm]

private lemma tendsto_frozenVar {T M : ℝ} {a : Coeff} (ha : regular T M a)
    {s u : ℝ} (hs : 0 ≤ s) (hsu : s < u) (hu : u ≤ T) (y : ℝ)
    {h : ℕ → ℝ} {k j : ℕ → ℕ}
    (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hjs : Tendsto (fun n => (j n : ℝ) * h n) atTop (𝓝 s))
    (hku : Tendsto (fun n => ((j n + k n + 1 : ℕ) : ℝ) * h n) atTop (𝓝 u))
    (hleT : ∀ n, ((j n + k n + 1 : ℕ) : ℝ) * h n ≤ T) :
    Tendsto (fun n => frozenVar a (h n) (k n) (j n) y) atTop (𝓝 (contVar a s u y)) := by
  let φ : ℝ → ℝ := fun ξ => (a ξ y) ^ 2
  have hφ_cont : Continuous φ := (ha.1.comp (continuous_id.prodMk continuous_const)).pow 2
  have hφ_uc : UniformContinuousOn φ (Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont.continuousOn
  have hφ_bd : ∀ ξ ∈ Icc 0 T, 0 ≤ φ ξ ∧ φ ξ ≤ M ^ 2 := by
    intro ξ hξ
    have ⟨hlo, hhi⟩ := (ha.2 ξ hξ).1 y
    dsimp only [φ]; constructor <;> nlinarith
  have hT_pos : 0 < T := lt_of_le_of_lt hs (lt_of_lt_of_le hsu hu)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε1 : 0 < ε / (2 * T) := div_pos hε (by positivity)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hφ_uc (ε / (2 * T)) hε1
  have hM2_pos : 0 < M ^ 2 := by
    have ⟨hlo, hhi⟩ := (ha.2 0 ⟨le_rfl, hT_pos.le⟩).1 y
    nlinarith
  have hev_h : ∀ᶠ n in atTop, h n < δ := hh0.eventually (gt_mem_nhds hδ_pos)
  have hev_s : ∀ᶠ n in atTop, |(j n : ℝ) * h n - s| < ε / (4 * M ^ 2) := by
    simpa [Real.dist_eq] using (Metric.tendsto_atTop.mp hjs) (ε / (4 * M ^ 2)) (by positivity)
  have hev_u : ∀ᶠ n in atTop, |((j n + k n + 1 : ℕ) : ℝ) * h n - u| < ε / (4 * M ^ 2) := by
    simpa [Real.dist_eq] using (Metric.tendsto_atTop.mp hku) (ε / (4 * M ^ 2)) (by positivity)
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hev_h.and (hev_s.and hev_u))
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨hhn, hsn, hun⟩ := hN0 n hn
  let sn : ℝ := (j n : ℝ) * h n
  let un : ℝ := ((j n + k n + 1 : ℕ) : ℝ) * h n
  have hsn_nn : 0 ≤ sn := mul_nonneg (Nat.cast_nonneg _) (hh n).le
  have hun_le : un ≤ T := hleT n
  have hsn_le_un : sn ≤ un := by
    dsimp [sn, un]
    have : (j n : ℝ) ≤ ((j n + k n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
    nlinarith [hh n]
  have hriem : |frozenVar a (h n) (k n) (j n) y - ∫ ξ in sn..un, φ ξ| ≤ ε / 2 := by
    let pt : ℕ → ℝ := fun r => ((j n + r : ℕ) : ℝ) * h n
    have hpt0 : pt 0 = sn := by simp [pt, sn]
    have hptN : pt (k n + 1) = un := by
      simp [pt, un, add_assoc]
    have hadj : ∑ r ∈ Finset.range (k n + 1), ∫ ξ in pt r..pt (r + 1), φ ξ = ∫ ξ in sn..un, φ ξ := by
      rw [← hpt0, ← hptN]
      exact intervalIntegral.sum_integral_adjacent_intervals fun r _ => hφ_cont.intervalIntegrable _ _
    have hfv_eq : frozenVar a (h n) (k n) (j n) y =
        ∑ r ∈ Finset.range (k n + 1), ∫ _ξ in pt r..pt (r + 1), φ (pt r) := by
      unfold frozenVar stepVar
      refine Finset.sum_congr rfl fun r _ => ?_
      have hdiff : pt (r + 1) - pt r = h n := by
        dsimp [pt]; push_cast; ring
      rw [intervalIntegral.integral_const, smul_eq_mul, hdiff]
    rw [hfv_eq, ← hadj, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ Finset.range (k n + 1), ((∫ _ξ in pt r..pt (r + 1), φ (pt r)) - ∫ ξ in pt r..pt (r + 1), φ ξ)|
        ≤ ∑ r ∈ Finset.range (k n + 1), |(∫ _ξ in pt r..pt (r + 1), φ (pt r)) - ∫ ξ in pt r..pt (r + 1), φ ξ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.range (k n + 1), (ε / (2 * T)) * h n := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr' : r ≤ k n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
          have hle_pt : pt r ≤ pt (r + 1) := by
            dsimp [pt]; push_cast; linarith [hh n]
          have hdiff : pt (r + 1) - pt r = h n := by
            dsimp [pt]; push_cast; ring
          rw [← intervalIntegral.integral_sub intervalIntegrable_const (hφ_cont.intervalIntegrable _ _)]
          have hbound : ∀ ξ ∈ Set.uIoc (pt r) (pt (r + 1)), ‖φ (pt r) - φ ξ‖ ≤ ε / (2 * T) := by
            intro ξ hξ
            rw [Set.uIoc_of_le hle_pt] at hξ
            have hpt_mem : pt r ∈ Icc 0 T := by
              refine ⟨mul_nonneg (Nat.cast_nonneg _) (hh n).le, ?_⟩
              have : ((j n + r : ℕ) : ℝ) ≤ ((j n + k n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
              dsimp [pt]; nlinarith [hh n, hun_le]
            have hξ_mem : ξ ∈ Icc 0 T := by
              refine ⟨le_trans hpt_mem.1 hξ.1.le, le_trans hξ.2 ?_⟩
              have : ((j n + (r + 1) : ℕ) : ℝ) ≤ ((j n + k n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
              dsimp [pt]; nlinarith [hh n, hun_le]
            have hdist : dist (pt r) ξ < δ := by
              rw [Real.dist_eq, abs_of_nonpos (by linarith [hξ.1])]
              linarith [hξ.2, hdiff]
            simpa [Real.dist_eq, Real.norm_eq_abs] using (hδ (pt r) hpt_mem ξ hξ_mem hdist).le
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbound
          rw [Real.norm_eq_abs, hdiff, abs_of_pos (hh n)] at hnorm
          exact hnorm
      _ = (ε / (2 * T)) * (un - sn) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have : ((k n + 1 : ℕ) : ℝ) * h n = un - sn := by
            dsimp [un, sn]; push_cast; ring
          calc ((k n + 1 : ℕ) : ℝ) * (ε / (2 * T) * h n) = (ε / (2 * T)) * (((k n + 1 : ℕ) : ℝ) * h n) := by ring
            _ = (ε / (2 * T)) * (un - sn) := by rw [this]
      _ ≤ (ε / (2 * T)) * T := by
          gcongr; linarith [hsn_nn, hun_le]
      _ = ε / 2 := by field_simp [hT_pos.ne']
  have hseg : ∀ p q : ℝ, p ∈ Icc 0 T → q ∈ Icc 0 T → |∫ ξ in p..q, φ ξ| ≤ M ^ 2 * |q - p| := by
    intro p q hp hq
    have hbd : ∀ ξ ∈ Set.uIoc p q, ‖φ ξ‖ ≤ M ^ 2 := by
      intro ξ hξ
      have hξT : ξ ∈ Icc 0 T := by
        rcases le_total p q with hpq | hqp
        · rw [Set.uIoc_of_le hpq] at hξ; exact ⟨le_trans hp.1 hξ.1.le, le_trans hξ.2 hq.2⟩
        · rw [Set.uIoc_of_ge hqp] at hξ; exact ⟨le_trans hq.1 hξ.1.le, le_trans hξ.2 hp.2⟩
      rw [Real.norm_eq_abs, abs_of_nonneg (hφ_bd ξ hξT).1]
      exact (hφ_bd ξ hξT).2
    simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hshift : |(∫ ξ in sn..un, φ ξ) - contVar a s u y| < ε / 2 := by
    unfold contVar
    have h1 : (∫ ξ in sn..un, φ ξ) - (∫ ξ in s..u, φ ξ) =
        (∫ ξ in u..un, φ ξ) - (∫ ξ in s..sn, φ ξ) := by
      have ha1 := intervalIntegral.integral_add_adjacent_intervals
        (hφ_cont.intervalIntegrable (μ := volume) s sn) (hφ_cont.intervalIntegrable (μ := volume) sn un)
      have ha2 := intervalIntegral.integral_add_adjacent_intervals
        (hφ_cont.intervalIntegrable (μ := volume) s u) (hφ_cont.intervalIntegrable (μ := volume) u un)
      linarith
    rw [h1]
    have hs_mem : s ∈ Icc 0 T := ⟨hs, le_trans hsu.le hu⟩
    have hu_mem : u ∈ Icc 0 T := ⟨le_trans hs hsu.le, hu⟩
    have hsn_mem : sn ∈ Icc 0 T := ⟨hsn_nn, le_trans hsn_le_un hun_le⟩
    have hun_mem : un ∈ Icc 0 T := ⟨le_trans hsn_nn hsn_le_un, hun_le⟩
    have hA : |∫ ξ in u..un, φ ξ| ≤ M ^ 2 * |un - u| := hseg u un hu_mem hun_mem
    have hB : |∫ ξ in s..sn, φ ξ| ≤ M ^ 2 * |sn - s| := hseg s sn hs_mem hsn_mem
    have htri : |(∫ ξ in u..un, φ ξ) - (∫ ξ in s..sn, φ ξ)| ≤ |∫ ξ in u..un, φ ξ| + |∫ ξ in s..sn, φ ξ| :=
      abs_sub _ _
    have hMne : M ≠ 0 := fun h0 => by simp [h0] at hM2_pos
    have hM_u : M ^ 2 * |un - u| < ε / 4 := by
      have := mul_lt_mul_of_pos_left hun hM2_pos
      have heq : M ^ 2 * (ε / (4 * M ^ 2)) = ε / 4 := by field_simp [hMne]
      rwa [heq] at this
    have hM_s : M ^ 2 * |sn - s| < ε / 4 := by
      have := mul_lt_mul_of_pos_left hsn hM2_pos
      have heq : M ^ 2 * (ε / (4 * M ^ 2)) = ε / 4 := by field_simp [hMne]
      rwa [heq] at this
    linarith
  rw [Real.dist_eq]
  have htri : |frozenVar a (h n) (k n) (j n) y - contVar a s u y| ≤
      |frozenVar a (h n) (k n) (j n) y - ∫ ξ in sn..un, φ ξ| +
      |(∫ ξ in sn..un, φ ξ) - contVar a s u y| := abs_sub_le _ _ _
  linarith

private lemma tendsto_paramVar {T M : ℝ} {a : Coeff} (ha : regular T M a)
    {s u : ℝ} (hs : 0 ≤ s) (hsu : s < u) (hu : u ≤ T) (x y : ℝ)
    {h : ℕ → ℝ} {k j : ℕ → ℕ}
    (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hjs : Tendsto (fun n => (j n : ℝ) * h n) atTop (𝓝 s))
    (hku : Tendsto (fun n => ((j n + k n + 1 : ℕ) : ℝ) * h n) atTop (𝓝 u))
    (hleT : ∀ n, ((j n + k n + 1 : ℕ) : ℝ) * h n ≤ T) :
    Tendsto (fun n => paramVar a (h n) (k n) (j n) x y) atTop (𝓝 (contVar a s u y)) := by
  have hfv := tendsto_frozenVar ha hs hsu hu y hh hh0 hjs hku hleT
  have hdiff : Tendsto (fun n => paramVar a (h n) (k n) (j n) x y - frozenVar a (h n) (k n) (j n) y)
      atTop (𝓝 0) := by
    have hax : Tendsto (fun n => (a ((j n : ℝ) * h n) x) ^ 2) atTop (𝓝 ((a s x) ^ 2)) :=
      (((ha.1.comp (continuous_id.prodMk continuous_const)).pow 2).tendsto s).comp hjs
    have hay : Tendsto (fun n => (a ((j n : ℝ) * h n) y) ^ 2) atTop (𝓝 ((a s y) ^ 2)) :=
      (((ha.1.comp (continuous_id.prodMk continuous_const)).pow 2).tendsto s).comp hjs
    have hprod : Tendsto (fun n => h n * ((a ((j n : ℝ) * h n) x) ^ 2 - (a ((j n : ℝ) * h n) y) ^ 2))
        atTop (𝓝 (0 * ((a s x) ^ 2 - (a s y) ^ 2))) := hh0.mul (hax.sub hay)
    rw [zero_mul] at hprod
    refine hprod.congr fun n => ?_
    have hdiff_eq : paramVar a (h n) (k n) (j n) x y - frozenVar a (h n) (k n) (j n) y =
        stepVar a (h n) (j n) x - stepVar a (h n) (j n) y := by
      cases k n with
      | zero => simp [paramVar_zero, frozenVar]
      | succ k' => rw [paramVar_succ, frozenVar_succ]; ring
    rw [hdiff_eq]; unfold stepVar; ring
  have hsum := hfv.add hdiff
  rw [add_zero] at hsum
  exact hsum.congr fun n => by ring

private lemma tendsto_paramKernel_div_h {T M : ℝ} {a : Coeff} (ha : regular T M a)
    {s u : ℝ} (hs : 0 ≤ s) (hsu : s < u) (hu : u ≤ T) (x y : ℝ)
    {h : ℕ → ℝ} {k j : ℕ → ℕ}
    (hh : ∀ n, 0 < h n) (hh0 : Tendsto h atTop (𝓝 0))
    (hjs : Tendsto (fun n => (j n : ℝ) * h n) atTop (𝓝 s))
    (hku : Tendsto (fun n => ((j n + k n + 1 : ℕ) : ℝ) * h n) atTop (𝓝 u))
    (hleT : ∀ n, ((j n + k n + 1 : ℕ) : ℝ) * h n ≤ T) :
    Tendsto (fun n => paramKernel a (h n) (k n) (j n) x y / h n) atTop (𝓝 (contKernel a s u x y)) := by
  have hV : 0 < contVar a s u y := lt_of_lt_of_le (by linarith) (contVar_bounds ha hs hsu.le hu y).1
  have hfv := tendsto_frozenVar ha hs hsu hu y hh hh0 hjs hku hleT
  have hpv := tendsto_paramVar ha hs hsu hu x y hh hh0 hjs hku hleT
  have hax : Tendsto (fun n => (a ((j n : ℝ) * h n) x) ^ 2) atTop (𝓝 ((a s x) ^ 2)) :=
    (((ha.1.comp (continuous_id.prodMk continuous_const)).pow 2).tendsto s).comp hjs
  have hay : Tendsto (fun n => (a ((j n : ℝ) * h n) y) ^ 2) atTop (𝓝 ((a s y) ^ 2)) :=
    (((ha.1.comp (continuous_id.prodMk continuous_const)).pow 2).tendsto s).comp hjs
  have hda : Tendsto (fun n => (a ((j n : ℝ) * h n) x) ^ 2 - (a ((j n : ℝ) * h n) y) ^ 2)
      atTop (𝓝 ((a s x) ^ 2 - (a s y) ^ 2)) := hax.sub hay
  have hint_tendsto : Tendsto (fun n =>
        ∫ θ in (0 : ℝ)..1, dgauss (frozenVar a (h n) (k n) (j n) y +
          θ * (paramVar a (h n) (k n) (j n) x y - frozenVar a (h n) (k n) (j n) y)) (y - x))
      atTop (𝓝 (dgauss (contVar a s u y) (y - x))) := by
    have hcont_dg : ContinuousAt (fun v : ℝ => dgauss v (y - x)) (contVar a s u y) :=
      (hasDerivAt_dgauss hV (y - x)).continuousAt
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_dg (ε / 2) (half_pos hε)
    have hev1 : ∀ᶠ n in atTop, |frozenVar a (h n) (k n) (j n) y - contVar a s u y| < δ := by
      simpa [Real.dist_eq] using (Metric.tendsto_atTop.mp hfv) δ hδ_pos
    have hev2 : ∀ᶠ n in atTop, |paramVar a (h n) (k n) (j n) x y - contVar a s u y| < δ := by
      simpa [Real.dist_eq] using (Metric.tendsto_atTop.mp hpv) δ hδ_pos
    obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
    refine ⟨N0, fun n hn => ?_⟩
    obtain ⟨h1n, h2n⟩ := hN0 n hn
    let V1 := paramVar a (h n) (k n) (j n) x y
    let V2 := frozenVar a (h n) (k n) (j n) y
    have hjk : ((j n + k n : ℕ) : ℝ) * h n ≤ T := by
      have : ((j n + k n : ℕ) : ℝ) ≤ ((j n + k n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
      nlinarith [hh n, hleT n]
    have hV1_pos : 0 < V1 :=
      lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (hh n)) (paramVar_bounds ha (hh n) hjk x y).1
    have hV2_pos : 0 < V2 :=
      lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (hh n)) (frozenVar_bounds ha (hh n) hjk y).1
    have hcont_fn : ContinuousOn (fun θ : ℝ => dgauss (V2 + θ * (V1 - V2)) (y - x)) (Set.uIcc 0 1) := by
      intro θ hθ
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
      have hp : 0 < V2 + θ * (V1 - V2) := by by_cases h12 : V1 ≤ V2 <;> nlinarith [hθ.1, hθ.2]
      have hlin : ContinuousAt (fun t : ℝ => V2 + t * (V1 - V2)) θ := by fun_prop
      have hd : ContinuousAt (fun t : ℝ => dgauss t (y - x)) (V2 + θ * (V1 - V2)) :=
        (hasDerivAt_dgauss hp (y - x)).continuousAt
      exact (ContinuousAt.comp (f := fun t : ℝ => V2 + t * (V1 - V2)) (g := fun t : ℝ => dgauss t (y - x))
        hd hlin).continuousWithinAt
    have hrew : (∫ θ in (0 : ℝ)..1, dgauss (V2 + θ * (V1 - V2)) (y - x)) - dgauss (contVar a s u y) (y - x) =
        ∫ θ in (0 : ℝ)..1, (dgauss (V2 + θ * (V1 - V2)) (y - x) - dgauss (contVar a s u y) (y - x)) := by
      rw [intervalIntegral.integral_sub hcont_fn.intervalIntegrable intervalIntegrable_const]
      simp
    rw [Real.dist_eq]
    change |(∫ θ in (0 : ℝ)..1, dgauss (V2 + θ * (V1 - V2)) (y - x)) - dgauss (contVar a s u y) (y - x)| < ε
    rw [hrew]
    have hbd_half : ∀ θ ∈ Set.uIoc (0 : ℝ) 1,
        ‖dgauss (V2 + θ * (V1 - V2)) (y - x) - dgauss (contVar a s u y) (y - x)‖ ≤ ε / 2 := by
      intro θ hθ
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hθ
      have hdist_v : dist (V2 + θ * (V1 - V2)) (contVar a s u y) < δ := by
        rw [Real.dist_eq]
        have hlin : V2 + θ * (V1 - V2) - contVar a s u y =
            (1 - θ) * (V2 - contVar a s u y) + θ * (V1 - contVar a s u y) := by ring
        rw [hlin]
        calc |(1 - θ) * (V2 - contVar a s u y) + θ * (V1 - contVar a s u y)|
            ≤ |(1 - θ) * (V2 - contVar a s u y)| + |θ * (V1 - contVar a s u y)| := abs_add_le _ _
          _ = (1 - θ) * |V2 - contVar a s u y| + θ * |V1 - contVar a s u y| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hθ.2]), abs_of_nonneg hθ.1.le]
          _ < (1 - θ) * δ + θ * δ := by
              have hA : (1 - θ) * |V2 - contVar a s u y| ≤ (1 - θ) * δ :=
                mul_le_mul_of_nonneg_left h1n.le (by linarith [hθ.2])
              have hB : θ * |V1 - contVar a s u y| < θ * δ :=
                mul_lt_mul_of_pos_left h2n hθ.1
              linarith
          _ = δ := by ring
      have hlt := hδ hdist_v
      rw [Real.dist_eq] at hlt
      rw [Real.norm_eq_abs]; exact hlt.le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hbd_half
    simp only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hnorm
    linarith
  have hprod := hda.mul hint_tendsto
  refine hprod.congr fun n => ?_
  have hjk : ((j n + k n : ℕ) : ℝ) * h n ≤ T := by
    have : ((j n + k n : ℕ) : ℝ) ≤ ((j n + k n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
    nlinarith [hh n, hleT n]
  have hV1 : 0 < paramVar a (h n) (k n) (j n) x y :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (hh n)) (paramVar_bounds ha (hh n) hjk x y).1
  have hV2 : 0 < frozenVar a (h n) (k n) (j n) y :=
    lt_of_lt_of_le (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (hh n)) (frozenVar_bounds ha (hh n) hjk y).1
  have hpk_int := gauss_sub_eq_integral hV1 hV2 (y - x)
  have hdiff_eq : paramVar a (h n) (k n) (j n) x y - frozenVar a (h n) (k n) (j n) y =
      h n * ((a ((j n : ℝ) * h n) x) ^ 2 - (a ((j n : ℝ) * h n) y) ^ 2) := by
    have h1 : paramVar a (h n) (k n) (j n) x y - frozenVar a (h n) (k n) (j n) y =
        stepVar a (h n) (j n) x - stepVar a (h n) (j n) y := by
      cases k n with
      | zero => simp [paramVar_zero, frozenVar]
      | succ k' => rw [paramVar_succ, frozenVar_succ]; ring
    rw [h1]; unfold stepVar; ring
  change ((a ((j n : ℝ) * h n) x) ^ 2 - (a ((j n : ℝ) * h n) y) ^ 2) *
      (∫ θ in (0 : ℝ)..1, dgauss (frozenVar a (h n) (k n) (j n) y +
        θ * (paramVar a (h n) (k n) (j n) x y - frozenVar a (h n) (k n) (j n) y)) (y - x)) =
    paramKernel a (h n) (k n) (j n) x y / h n
  unfold paramKernel frozenDens
  rw [hpk_int, intervalIntegral.integral_const_mul, hdiff_eq]
  field_simp [(hh n).ne']

private lemma integrable_inv_sqrt_sub_indicator {a b : ℝ} (_hab : a < b) :
    Integrable ((Ioo a b).indicator (fun ζ : ℝ => (Real.sqrt (b - ζ))⁻¹)) volume := by
  have hint_rpow : IntervalIntegrable (fun t : ℝ => t ^ (-1 / 2 : ℝ)) volume 0 (b - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hioo : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Ioo 0 (b - a)) volume :=
    hint_rpow.1.mono_set Ioo_subset_Ioc_self
  have hind : Integrable ((Ioo 0 (b - a)).indicator (fun t : ℝ => t ^ (-1 / 2 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioo).mpr hioo
  have hcomp := hind.comp_sub_left b
  refine hcomp.congr (ae_of_all _ fun ζ => ?_)
  by_cases hζ : ζ ∈ Ioo a b
  · have hbζ : b - ζ ∈ Ioo 0 (b - a) := ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
    simp only [Set.indicator_of_mem hζ, Set.indicator_of_mem hbζ]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by linarith [hζ.2])]
    congr 1; norm_num
  · have hbζ : b - ζ ∉ Ioo 0 (b - a) := by
      intro h; exact hζ ⟨by linarith [h.2], by linarith [h.1]⟩
    simp only [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hbζ]

private lemma Cterm_tendsto_and_props {T M : ℝ} (hT : 0 < T) (hM : 1 ≤ M) {a : Coeff} (ha : regular T M a) :
    let c0 : ℝ := 4 * M ^ 2
    let C1 : ℝ := 18 * M ^ 4
    ∀ (r : ℕ) {s u : ℝ}, 0 ≤ s → s < u → u ≤ T →
      (∀ x y : ℝ, ∀ (h : ℕ → ℝ) (k j : ℕ → ℕ),
        (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
        Tendsto (fun n => (j n : ℝ) * h n) atTop (𝓝 s) →
        Tendsto (fun n => ((j n + k n + 1 : ℕ) : ℝ) * h n) atTop (𝓝 u) →
        (∀ n, ((j n + k n + 1 : ℕ) : ℝ) * h n ≤ T) →
        Tendsto (fun n => Dterm a (h n) r (k n) (j n) x y) atTop (𝓝 (Cterm a r s u x y))) ∧
      (∀ x y : ℝ, |Cterm a r s u x y| ≤
        2 * M * betaCoeff C1 r * (u - s) ^ ((r : ℝ) / 2) * gauss (c0 * (u - s)) (y - x)) ∧
      (∀ x : ℝ, StronglyMeasurable (fun y : ℝ => Cterm a r s u x y)) := by
  intro c0 C1 r
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  -- Canonical mesh sequence for any 0 ≤ s < u ≤ T
  have hcanon : ∀ {s u : ℝ}, 0 ≤ s → s < u → u ≤ T →
      ∃ (h : ℕ → ℝ) (k j : ℕ → ℕ),
        (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧
        Tendsto (fun n => (j n : ℝ) * h n) atTop (𝓝 s) ∧
        Tendsto (fun n => ((j n + k n + 1 : ℕ) : ℝ) * h n) atTop (𝓝 u) ∧
        (∀ n, ((j n + k n + 1 : ℕ) : ℝ) * h n ≤ T) := by
    intro s u hs hsu hu
    have hu_pos : 0 < u := lt_of_le_of_lt hs hsu
    let h : ℕ → ℝ := fun n => u / ((n + 2 : ℕ) : ℝ)
    let j : ℕ → ℕ := fun n => Nat.floor (s / h n)
    let k : ℕ → ℕ := fun n => (n + 1) - j n
    have hh : ∀ n, 0 < h n := fun n => div_pos hu_pos (Nat.cast_pos.mpr (by omega))
    have hh0 : Tendsto h atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
      exact tendsto_const_nhds.div_atTop h1
    have hj_le : ∀ n, j n ≤ n + 1 := fun n => by
      dsimp only [j]
      have hlt : s / h n < ((n + 2 : ℕ) : ℝ) := by
        dsimp only [h]
        rw [div_div_eq_mul_div, div_lt_iff₀ hu_pos, mul_comm ((n + 2 : ℕ) : ℝ) u]
        exact mul_lt_mul_of_pos_right hsu (Nat.cast_pos.mpr (by omega))
      have hfl : Nat.floor (s / h n) < n + 2 := (Nat.floor_lt (div_nonneg hs (hh n).le)).mpr hlt
      omega
    have hku_eq : ∀ n, ((j n + k n + 1 : ℕ) : ℝ) * h n = u := fun n => by
      have hsum : j n + k n + 1 = n + 2 := by dsimp [k]; have := hj_le n; omega
      rw [hsum]; dsimp only [h]
      exact mul_div_cancel₀ u (Nat.cast_ne_zero.mpr (by omega))
    have hjs : Tendsto (fun n => (j n : ℝ) * h n) atTop (𝓝 s) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hh0) ε hε
      refine ⟨N0, fun n hn => ?_⟩
      have hhn : h n < ε := by
        have := hN0 n hn; rwa [Real.dist_eq, sub_zero, abs_of_pos (hh n)] at this
      have hle : (j n : ℝ) * h n ≤ s := by
        have h1 : (j n : ℝ) ≤ s / h n := Nat.floor_le (div_nonneg hs (hh n).le)
        exact (le_div_iff₀ (hh n)).mp h1
      have hgt : s - h n < (j n : ℝ) * h n := by
        have h1 : s / h n < (j n : ℝ) + 1 := Nat.lt_floor_add_one (s / h n)
        have h2 := mul_lt_mul_of_pos_right h1 (hh n)
        rw [div_mul_cancel₀ s (hh n).ne', add_mul, one_mul] at h2
        linarith
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith
    exact ⟨h, k, j, hh, hh0, hjs, by simp_rw [hku_eq]; exact tendsto_const_nhds,
      fun n => by rw [hku_eq n]; exact hu⟩
  induction r with
  | zero =>
    intro s u hs hsu hu
    have htend : ∀ x y : ℝ, ∀ (h : ℕ → ℝ) (k j : ℕ → ℕ),
        (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
        Tendsto (fun n => (j n : ℝ) * h n) atTop (𝓝 s) →
        Tendsto (fun n => ((j n + k n + 1 : ℕ) : ℝ) * h n) atTop (𝓝 u) →
        (∀ n, ((j n + k n + 1 : ℕ) : ℝ) * h n ≤ T) →
        Tendsto (fun n => Dterm a (h n) 0 (k n) (j n) x y) atTop (𝓝 (Cterm a 0 s u x y)) := by
      intro x y h k j hh hh0 hjs hku hleT
      have hpv := tendsto_paramVar ha hs hsu hu x y hh hh0 hjs hku hleT
      have hV_pos : 0 < contVar a s u y := lt_of_lt_of_le (by linarith) (contVar_bounds ha hs hsu.le hu y).1
      have hcont : ContinuousAt (fun v : ℝ => gauss v (y - x)) (contVar a s u y) :=
        (hasDerivAt_gauss hV_pos (y - x)).continuousAt
      exact hcont.tendsto.comp hpv
    refine ⟨htend, ?_, ?_⟩
    · intro x y
      obtain ⟨h, k, j, hh, hh0, hjs, hku, hleT⟩ := hcanon hs hsu hu
      have h1 := (htend x y h k j hh hh0 hjs hku hleT).abs
      have hτ : Tendsto (fun n => ((k n + 1 : ℕ) : ℝ) * h n) atTop (𝓝 (u - s)) := by
        have := hku.sub hjs
        refine this.congr fun n => ?_
        push_cast; ring
      have hcont_g : ContinuousAt (fun τ : ℝ => 2 * M * betaCoeff C1 0 * τ ^ ((0 : ℕ) / 2 : ℝ) * gauss (c0 * τ) (y - x)) (u - s) := by
        have hpos : 0 < c0 * (u - s) := mul_pos hc0 (by linarith)
        have hg := (hasDerivAt_gauss hpos (y - x)).continuousAt.comp
          (f := fun τ : ℝ => c0 * τ) (g := fun v : ℝ => gauss v (y - x)) (by fun_prop)
        simp only [Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
        exact continuousAt_const.mul hg
      exact le_of_tendsto_of_tendsto h1 (hcont_g.tendsto.comp hτ)
        (Eventually.of_forall fun n => (Dterm_props hM ha (hh n) 0 (k n) (j n) (hleT n)).2 x y)
    · intro x
      obtain ⟨h, k, j, hh, hh0, hjs, hku, hleT⟩ := hcanon hs hsu hu
      exact stronglyMeasurable_of_tendsto atTop
        (fun n => (Dterm_props hM ha (hh n) 0 (k n) (j n) (hleT n)).1.comp_measurable
          (measurable_const.prodMk measurable_id))
        (tendsto_pi_nhds.mpr fun y => htend x y h k j hh hh0 hjs hku hleT)
  | succ r ih =>
    intro s u hs hsu hu
    have htend : ∀ x y : ℝ, ∀ (h : ℕ → ℝ) (k j : ℕ → ℕ),
        (∀ n, 0 < h n) → Tendsto h atTop (𝓝 0) →
        Tendsto (fun n => (j n : ℝ) * h n) atTop (𝓝 s) →
        Tendsto (fun n => ((j n + k n + 1 : ℕ) : ℝ) * h n) atTop (𝓝 u) →
        (∀ n, ((j n + k n + 1 : ℕ) : ℝ) * h n ≤ T) →
        Tendsto (fun n => Dterm a (h n) (r + 1) (k n) (j n) x y) atTop (𝓝 (Cterm a (r + 1) s u x y)) := by
      intro x y h k j hh hh0 hjs hku hleT
      let I_n : ℕ → ℕ → Set ℝ := fun n d =>
        Ico (u - ((k n - d : ℕ) : ℝ) * h n) (u - ((k n - d - 1 : ℕ) : ℝ) * h n)
      let c_n : ℕ → ℕ → ℝ := fun n d =>
        ∫ z : ℝ, Dterm a (h n) r d (j n) x z * (paramKernel a (h n) (k n - 1 - d) (j n + d + 1) z y / h n)
      let tilde_g : ℕ → ℝ → ℝ := fun n ζ =>
        ∑ d ∈ Finset.range (k n), (I_n n d).indicator (fun _ => c_n n d) ζ
      have hD_eq_int : ∀ n, Dterm a (h n) (r + 1) (k n) (j n) x y = ∫ ζ : ℝ, tilde_g n ζ := by
        intro n
        simp only [Dterm, tilde_g]
        have hint_d : ∀ d ∈ Finset.range (k n),
            Integrable ((I_n n d).indicator (fun _ => c_n n d)) volume := fun d _ =>
          (integrable_indicator_iff measurableSet_Ico).mpr
            (continuousOn_const.integrableOn_Icc.mono_set Ico_subset_Icc_self)
        rw [integral_finsetSum _ hint_d]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hdk : d < k n := Finset.mem_range.mp hd
        rw [integral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ico]
        have hlen : (u - ((k n - d - 1 : ℕ) : ℝ) * h n) - (u - ((k n - d : ℕ) : ℝ) * h n) = h n := by
          have : ((k n - d - 1 : ℕ) : ℝ) = ((k n - d : ℕ) : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k n - d), Nat.cast_one]
          rw [this]; ring
        rw [hlen, ENNReal.toReal_ofReal (hh n).le]
        dsimp only [c_n]
        have hrew : (fun z : ℝ => Dterm a (h n) r d (j n) x z *
              (paramKernel a (h n) (k n - 1 - d) (j n + d + 1) z y / h n)) =
            fun z => (Dterm a (h n) r d (j n) x z * paramKernel a (h n) (k n - 1 - d) (j n + d + 1) z y) / h n := by
          funext z; ring
        rw [hrew, integral_div, mul_div_cancel₀ _ (hh n).ne']
      simp_rw [hD_eq_int]
      have hsm_tg : ∀ n, AEStronglyMeasurable (tilde_g n) volume := fun n =>
        (Finset.stronglyMeasurable_fun_sum (Finset.range (k n)) fun d _ =>
          stronglyMeasurable_const.indicator measurableSet_Ico).aestronglyMeasurable
      have hdisj : ∀ n (d1 d2 : ℕ), d1 < k n → d2 < k n → d1 ≠ d2 → ∀ ζ, ζ ∈ I_n n d1 → ζ ∉ I_n n d2 := by
        intro n d1 d2 hd1 hd2 hne ζ h1 h2
        dsimp only [I_n, Set.mem_Ico] at h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have : ((k n - d2 : ℕ) : ℝ) ≤ ((k n - d1 - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have hmul := mul_le_mul_of_nonneg_right this (hh n).le
          linarith [h1.1, h1.2, h2.1, h2.2]
        · have : ((k n - d1 : ℕ) : ℝ) ≤ ((k n - d2 - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          have hmul := mul_le_mul_of_nonneg_right this (hh n).le
          linarith [h1.1, h1.2, h2.1, h2.2]
      have hc_bd : ∀ n d, d < k n →
          |c_n n d| ≤ 2 * M * betaCoeff C1 r * C1 * T ^ ((r : ℝ) / 2) *
            (Real.sqrt (((k n - d : ℕ) : ℝ) * h n))⁻¹ *
            gauss (c0 * (((k n + 1 : ℕ) : ℝ) * h n)) (y - x) := by
        intro n d hdk
        have hdj1 : ((j n + d + 1 : ℕ) : ℝ) * h n ≤ T := by
          have : ((j n + d + 1 : ℕ) : ℝ) ≤ ((j n + k n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          nlinarith [hh n, hleT n]
        have hrem : (((j n + d + 1) + (k n - 1 - d) : ℕ) : ℝ) * h n ≤ T := by
          have : ((j n + d + 1 + (k n - 1 - d) : ℕ) : ℝ) ≤ ((j n + k n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          nlinarith [hh n, hleT n]
        let τ1 : ℝ := ((d + 1 : ℕ) : ℝ) * h n
        let τ2 : ℝ := ((k n - d : ℕ) : ℝ) * h n
        let τ : ℝ := ((k n + 1 : ℕ) : ℝ) * h n
        have hτ1 : 0 < τ1 := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (hh n)
        have hkd_pos : 0 < k n - d := by omega
        have hτ2 : 0 < τ2 := mul_pos (Nat.cast_pos.mpr hkd_pos) (hh n)
        have hτ : 0 < τ := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (hh n)
        have hτ12 : τ1 + τ2 = τ := by
          dsimp [τ1, τ2, τ]
          have : (d + 1) + (k n - d) = k n + 1 := by omega
          have hcast : ((d + 1 : ℕ) : ℝ) + ((k n - d : ℕ) : ℝ) = ((k n + 1 : ℕ) : ℝ) := by exact_mod_cast this
          rw [← add_mul, hcast]
        have hτ1_le_T : τ1 ≤ T := by
          have : ((d + 1 : ℕ) : ℝ) ≤ ((j n + d + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
          dsimp [τ1]; nlinarith [hh n, hdj1]
        have hrem_idx : k n - 1 - d + 1 = k n - d := by omega
        obtain ⟨hsm_d, hbd_d⟩ := Dterm_props hM ha (hh n) r d (j n) hdj1
        have hpk_d : ∀ z : ℝ, |paramKernel a (h n) (k n - 1 - d) (j n + d + 1) z y / h n| ≤
            C1 * (Real.sqrt τ2)⁻¹ * gauss (c0 * τ2) (y - z) := fun z => by
          rw [abs_div, abs_of_pos (hh n)]
          have h1 := abs_paramKernel_le ha hM (hh n) hrem z y
          rw [hrem_idx] at h1
          have h2 : |paramKernel a (h n) (k n - 1 - d) (j n + d + 1) z y| / h n ≤
              (C1 * (h n / Real.sqrt τ2) * gauss (c0 * τ2) (y - z)) / h n :=
            div_le_div_of_nonneg_right h1 (hh n).le
          refine le_trans h2 (le_of_eq ?_)
          field_simp [(hh n).ne']
        let Kd : ℝ := 2 * M * betaCoeff C1 r * T ^ ((r : ℝ) / 2) * (C1 * (Real.sqrt τ2)⁻¹)
        have hbc_pos := betaCoeff_pos hC1 r
        have hKd_nn : 0 ≤ Kd := by dsimp [Kd]; positivity
        have hint_dom : Integrable (fun z : ℝ => Kd * (gauss (c0 * τ1) (z - x) * gauss (c0 * τ2) (y - z))) := by
          refine ((integrable_gauss (mul_pos hc0 hτ1) x).const_mul (Kd * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹)).mono' ?_ ?_
          · have hc : Continuous (fun z : ℝ => Kd * (gauss (c0 * τ1) (z - x) * gauss (c0 * τ2) (y - z))) := by
              unfold gauss; fun_prop
            exact hc.stronglyMeasurable.aestronglyMeasurable
          · refine ae_of_all _ fun z => ?_
            have hg1 : 0 ≤ gauss (c0 * τ1) (z - x) := gauss_nonneg (mul_pos hc0 hτ1) _
            have hg2 : 0 ≤ gauss (c0 * τ2) (y - z) := gauss_nonneg (mul_pos hc0 hτ2) _
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hKd_nn (mul_nonneg hg1 hg2))]
            have hgle := gauss_le_inv_sqrt (mul_pos hc0 hτ2) (y - z)
            calc Kd * (gauss (c0 * τ1) (z - x) * gauss (c0 * τ2) (y - z))
                ≤ Kd * (gauss (c0 * τ1) (z - x) * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹) := by gcongr
              _ = Kd * (Real.sqrt (2 * Real.pi * (c0 * τ2)))⁻¹ * gauss (c0 * τ1) (z - x) := by ring
        have hint_z : Integrable (fun z : ℝ => Dterm a (h n) r d (j n) x z *
              (paramKernel a (h n) (k n - 1 - d) (j n + d + 1) z y / h n)) := by
          refine hint_dom.mono' ?_ ?_
          · exact ((hsm_d.comp_measurable (measurable_const.prodMk measurable_id)).mul
              ((continuous_paramKernel ha (hh n) hrem y).div_const (h n)).stronglyMeasurable).aestronglyMeasurable
          · refine ae_of_all _ fun z => ?_
            rw [Real.norm_eq_abs, abs_mul]
            have hpow : τ1 ^ ((r : ℝ) / 2) ≤ T ^ ((r : ℝ) / 2) := Real.rpow_le_rpow hτ1.le hτ1_le_T (by positivity)
            have h1 : |Dterm a (h n) r d (j n) x z| ≤
                2 * M * betaCoeff C1 r * T ^ ((r : ℝ) / 2) * gauss (c0 * τ1) (z - x) := by
              have hg1 : 0 ≤ gauss (c0 * τ1) (z - x) := gauss_nonneg (mul_pos hc0 hτ1) _
              exact le_trans (hbd_d x z) (by gcongr)
            have h1nn : 0 ≤ 2 * M * betaCoeff C1 r * T ^ ((r : ℝ) / 2) * gauss (c0 * τ1) (z - x) :=
              mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
            calc |Dterm a (h n) r d (j n) x z| * |paramKernel a (h n) (k n - 1 - d) (j n + d + 1) z y / h n|
                ≤ (2 * M * betaCoeff C1 r * T ^ ((r : ℝ) / 2) * gauss (c0 * τ1) (z - x)) *
                    (C1 * (Real.sqrt τ2)⁻¹ * gauss (c0 * τ2) (y - z)) :=
                  mul_le_mul h1 (hpk_d z) (abs_nonneg _) h1nn
              _ = Kd * (gauss (c0 * τ1) (z - x) * gauss (c0 * τ2) (y - z)) := by dsimp [Kd]; ring
        have hconv : (∫ z : ℝ, gauss (c0 * τ1) (z - x) * gauss (c0 * τ2) (y - z)) = gauss (c0 * τ) (y - x) := by
          rw [gauss_conv (mul_pos hc0 hτ1) (mul_pos hc0 hτ2) x y, ← mul_add, hτ12]
        calc |c_n n d|
            ≤ ∫ z : ℝ, |Dterm a (h n) r d (j n) x z *
                (paramKernel a (h n) (k n - 1 - d) (j n + d + 1) z y / h n)| := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun z : ℝ => Dterm a (h n) r d (j n) x z *
                  (paramKernel a (h n) (k n - 1 - d) (j n + d + 1) z y / h n))
          _ ≤ ∫ z : ℝ, Kd * (gauss (c0 * τ1) (z - x) * gauss (c0 * τ2) (y - z)) := by
              refine integral_mono hint_z.abs hint_dom fun z => ?_
              rw [abs_mul]
              have hpow : τ1 ^ ((r : ℝ) / 2) ≤ T ^ ((r : ℝ) / 2) := Real.rpow_le_rpow hτ1.le hτ1_le_T (by positivity)
              have h1 : |Dterm a (h n) r d (j n) x z| ≤
                  2 * M * betaCoeff C1 r * T ^ ((r : ℝ) / 2) * gauss (c0 * τ1) (z - x) := by
                have hg1 : 0 ≤ gauss (c0 * τ1) (z - x) := gauss_nonneg (mul_pos hc0 hτ1) _
                exact le_trans (hbd_d x z) (by gcongr)
              have h1nn : 0 ≤ 2 * M * betaCoeff C1 r * T ^ ((r : ℝ) / 2) * gauss (c0 * τ1) (z - x) :=
                mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hτ1) _)
              calc _ ≤ (2 * M * betaCoeff C1 r * T ^ ((r : ℝ) / 2) * gauss (c0 * τ1) (z - x)) *
                      (C1 * (Real.sqrt τ2)⁻¹ * gauss (c0 * τ2) (y - z)) :=
                    mul_le_mul h1 (hpk_d z) (abs_nonneg _) h1nn
                _ = Kd * (gauss (c0 * τ1) (z - x) * gauss (c0 * τ2) (y - z)) := by dsimp [Kd]; ring
          _ = Kd * gauss (c0 * τ) (y - x) := by rw [integral_const_mul, hconv]
          _ = _ := by dsimp [Kd, τ, τ2]; ring
      -- Find N0 so that for n ≥ N0: (k n + 1) * h n ≥ (u - s) / 2 and u - k n * h n > s - 1
      have hτ_lim : Tendsto (fun n => ((k n + 1 : ℕ) : ℝ) * h n) atTop (𝓝 (u - s)) := by
        refine (hku.sub hjs).congr fun n => ?_; push_cast; ring
      have hleft_lim : Tendsto (fun n => u - ((k n : ℕ) : ℝ) * h n) atTop (𝓝 s) := by
        have h1 : Tendsto (fun n => u - ((k n + 1 : ℕ) : ℝ) * h n + h n) atTop (𝓝 (u - (u - s) + 0)) :=
          (tendsto_const_nhds.sub hτ_lim).add hh0
        rw [show u - (u - s) + 0 = s by ring] at h1
        refine h1.congr fun n => ?_; push_cast; ring
      have hev_N0 : ∀ᶠ n in atTop,
          (u - s) / 2 < ((k n + 1 : ℕ) : ℝ) * h n ∧ s - 1 < u - ((k n : ℕ) : ℝ) * h n :=
        (hτ_lim.eventually (lt_mem_nhds (by linarith))).and
          (hleft_lim.eventually (lt_mem_nhds (by linarith)))
      obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hev_N0
      -- Shift index n ↦ n + N0 so domination holds for all n
      rw [← tendsto_add_atTop_iff_nat N0]
      let B_dom : ℝ := 2 * M * betaCoeff C1 r * C1 * T ^ ((r : ℝ) / 2) *
        (Real.sqrt (2 * Real.pi * (c0 * ((u - s) / 2))))⁻¹
      have hbc_pos := betaCoeff_pos hC1 r
      have hB_nn : 0 ≤ B_dom := by dsimp [B_dom]; positivity
      let bound : ℝ → ℝ := fun ζ => B_dom * (Ioo (s - 1) u).indicator (fun ζ => (Real.sqrt (u - ζ))⁻¹) ζ
      have hint_bound : Integrable bound volume :=
        (integrable_inv_sqrt_sub_indicator (by linarith : s - 1 < u)).const_mul B_dom
      have hdom : ∀ n, ∀ᵐ ζ ∂volume, ‖tilde_g (n + N0) ζ‖ ≤ bound ζ := by
        intro n
        refine ae_of_all _ fun ζ => ?_
        obtain ⟨hτ_gt, hleft_gt⟩ := hN0 (n + N0) (Nat.le_add_left N0 n)
        rw [Real.norm_eq_abs]
        by_cases hex : ∃ d ∈ Finset.range (k (n + N0)), ζ ∈ I_n (n + N0) d
        · obtain ⟨d, hd, hζd⟩ := hex
          have hdk : d < k (n + N0) := Finset.mem_range.mp hd
          have htg_eq : tilde_g (n + N0) ζ = c_n (n + N0) d := by
            dsimp only [tilde_g]
            rw [Finset.sum_eq_single d]
            · exact Set.indicator_of_mem hζd _
            · intro d' hd' hne
              exact Set.indicator_of_notMem (hdisj (n + N0) d d' hdk (Finset.mem_range.mp hd') hne.symm ζ hζd) _
            · intro habs; exact absurd hd habs
          rw [htg_eq]
          dsimp only [I_n, Set.mem_Ico] at hζd
          have hζ_mem : ζ ∈ Ioo (s - 1) u := by
            constructor
            · have : ((k (n + N0) - d : ℕ) : ℝ) ≤ ((k (n + N0) : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
              have hmul := mul_le_mul_of_nonneg_right this (hh (n + N0)).le
              linarith [hζd.1, hleft_gt]
            · have hnn : 0 ≤ ((k (n + N0) - d - 1 : ℕ) : ℝ) * h (n + N0) :=
                mul_nonneg (Nat.cast_nonneg _) (hh (n + N0)).le
              linarith [hζd.2]
          have huζ_le : u - ζ ≤ ((k (n + N0) - d : ℕ) : ℝ) * h (n + N0) := by linarith [hζd.1]
          have hinv_le : (Real.sqrt (((k (n + N0) - d : ℕ) : ℝ) * h (n + N0)))⁻¹ ≤ (Real.sqrt (u - ζ))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr (by linarith [hζ_mem.2])) (Real.sqrt_le_sqrt huζ_le)
          have hvar_pos : 0 < c0 * (((k (n + N0) + 1 : ℕ) : ℝ) * h (n + N0)) :=
            mul_pos hc0 (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (hh (n + N0)))
          have hgle : gauss (c0 * (((k (n + N0) + 1 : ℕ) : ℝ) * h (n + N0))) (y - x) ≤
              (Real.sqrt (2 * Real.pi * (c0 * ((u - s) / 2))))⁻¹ := by
            have h1 := gauss_le_inv_sqrt hvar_pos (y - x)
            refine le_trans h1 ?_
            have h2 : 0 < 2 * Real.pi * (c0 * ((u - s) / 2)) := by positivity
            exact inv_anti₀ (Real.sqrt_pos.mpr h2) (Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos]))
          dsimp only [bound]
          rw [Set.indicator_of_mem hζ_mem]
          calc |c_n (n + N0) d|
              ≤ 2 * M * betaCoeff C1 r * C1 * T ^ ((r : ℝ) / 2) *
                  (Real.sqrt (((k (n + N0) - d : ℕ) : ℝ) * h (n + N0)))⁻¹ *
                  gauss (c0 * (((k (n + N0) + 1 : ℕ) : ℝ) * h (n + N0))) (y - x) := hc_bd (n + N0) d hdk
            _ ≤ 2 * M * betaCoeff C1 r * C1 * T ^ ((r : ℝ) / 2) *
                  (Real.sqrt (u - ζ))⁻¹ * (Real.sqrt (2 * Real.pi * (c0 * ((u - s) / 2))))⁻¹ := by
                have hgnn : 0 ≤ gauss (c0 * (((k (n + N0) + 1 : ℕ) : ℝ) * h (n + N0))) (y - x) :=
                  gauss_nonneg hvar_pos _
                gcongr
            _ = B_dom * (Real.sqrt (u - ζ))⁻¹ := by dsimp [B_dom]; ring
        · push Not at hex
          have htg0 : tilde_g (n + N0) ζ = 0 := by
            dsimp only [tilde_g]
            exact Finset.sum_eq_zero fun d hd => Set.indicator_of_notMem (hex d hd) _
          rw [htg0, abs_zero]
          dsimp only [bound]
          exact mul_nonneg hB_nn (Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _)) ζ)
      have hae_lim : ∀ᵐ ζ ∂volume,
          Tendsto (fun n => tilde_g (n + N0) ζ) atTop
            (𝓝 ((Ioo s u).indicator (fun ζ => ∫ z : ℝ, Cterm a r s ζ x z * contKernel a ζ u z y) ζ)) := by
        have hnull : ({s, u} : Set ℝ)ᶜ ∈ ae volume := by
          rw [mem_ae_iff, compl_compl]
          exact (Set.toFinite ({s, u} : Set ℝ)).measure_zero volume
        filter_upwards [hnull] with ζ hζ
        have hζs : ζ ≠ s := fun heq => hζ (by simp [heq])
        have hζu : ζ ≠ u := fun heq => hζ (by simp [heq])
        refine (tendsto_add_atTop_iff_nat (f := fun m => tilde_g m ζ) N0).mpr ?_
        by_cases hmem : ζ ∈ Ioo s u
        · rw [Set.indicator_of_mem hmem]
          have hζs_pos : 0 < ζ - s := by linarith [hmem.1]
          have huζ_pos : 0 < u - ζ := by linarith [hmem.2]
          have hev_ku : ∀ᶠ n in atTop, |((j n + k n + 1 : ℕ) : ℝ) * h n - u| < (ζ - s) / 4 := by
            simpa [Real.dist_eq] using (Metric.tendsto_atTop.mp hku) ((ζ - s) / 4) (by positivity)
          have hev_js : ∀ᶠ n in atTop, |(j n : ℝ) * h n - s| < (ζ - s) / 4 := by
            simpa [Real.dist_eq] using (Metric.tendsto_atTop.mp hjs) ((ζ - s) / 4) (by positivity)
          have hev_in : ∀ᶠ n in atTop,
              u - ((k n : ℕ) : ℝ) * h n < ζ ∧
              |((j n + k n + 1 : ℕ) : ℝ) * h n - u| < (ζ - s) / 4 ∧
              |(j n : ℝ) * h n - s| < (ζ - s) / 4 ∧
              h n < (ζ - s) / 4 :=
            (hleft_lim.eventually (gt_mem_nhds hmem.1)).and
              (hev_ku.and (hev_js.and (hh0.eventually (gt_mem_nhds (by positivity : 0 < (ζ - s) / 4)))))
          obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hev_in
          let m_seq : ℕ → ℕ := fun n => Nat.ceil ((u - ζ) / h n)
          let d_seq : ℕ → ℕ := fun n => k n - m_seq n
          have hm_props : ∀ n ≥ N1, 1 ≤ m_seq n ∧ m_seq n ≤ k n ∧ d_seq n < k n ∧ ζ ∈ I_n n (d_seq n) := by
            intro n hn
            obtain ⟨hlt_ζ, _, _, _⟩ := hN1 n hn
            have hm1 : 1 ≤ m_seq n := by
              have hpos : 0 < (u - ζ) / h n := div_pos huζ_pos (hh n)
              exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos).ne'
            have hmk : m_seq n ≤ k n := by
              refine Nat.ceil_le.mpr ?_
              rw [div_le_iff₀ (hh n)]; linarith
            have hdk : d_seq n < k n := by dsimp [d_seq]; omega
            have hkmd : k n - d_seq n = m_seq n := by dsimp [d_seq]; omega
            have hmem_d : ζ ∈ I_n n (d_seq n) := by
              dsimp only [I_n, Set.mem_Ico]
              rw [hkmd]
              constructor
              · have h1 : (u - ζ) / h n ≤ (m_seq n : ℝ) := Nat.le_ceil _
                have h2 := (div_le_iff₀ (hh n)).mp h1
                linarith
              · have h1 : ((m_seq n - 1 : ℕ) : ℝ) < (u - ζ) / h n := by
                  have hlt : (m_seq n : ℝ) < (u - ζ) / h n + 1 :=
                    Nat.ceil_lt_add_one (div_nonneg huζ_pos.le (hh n).le)
                  have hsub : ((m_seq n - 1 : ℕ) : ℝ) = (m_seq n : ℝ) - 1 := by
                    rw [Nat.cast_sub hm1, Nat.cast_one]
                  linarith
                have h2 := (lt_div_iff₀ (hh n)).mp h1
                linarith
            exact ⟨hm1, hmk, hdk, hmem_d⟩
          have htg_eq_c : ∀ n ≥ N1, tilde_g n ζ = c_n n (d_seq n) := by
            intro n hn
            obtain ⟨_, _, hdk, hmem_d⟩ := hm_props n hn
            dsimp only [tilde_g]
            rw [Finset.sum_eq_single (d_seq n)]
            · exact Set.indicator_of_mem hmem_d _
            · intro d' hd' hne
              exact Set.indicator_of_notMem
                (hdisj n (d_seq n) d' hdk (Finset.mem_range.mp hd') hne.symm ζ hmem_d) _
            · intro habs; exact absurd (Finset.mem_range.mpr hdk) habs
          rw [← tendsto_add_atTop_iff_nat N1]
          have hshift_eq : (fun n => tilde_g (n + N1) ζ) = fun n => c_n (n + N1) (d_seq (n + N1)) :=
            funext fun n => htg_eq_c (n + N1) (Nat.le_add_left N1 n)
          rw [hshift_eq]
          let h' : ℕ → ℝ := fun n => h (n + N1)
          let j' : ℕ → ℕ := fun n => j (n + N1)
          let d' : ℕ → ℕ := fun n => d_seq (n + N1)
          let k2' : ℕ → ℕ := fun n => k (n + N1) - 1 - d' n
          let j2' : ℕ → ℕ := fun n => j' n + d' n + 1
          have hh' : ∀ n, 0 < h' n := fun n => hh (n + N1)
          have hh'0 : Tendsto h' atTop (𝓝 0) := hh0.comp (tendsto_add_atTop_nat N1)
          have hjs' : Tendsto (fun n => (j' n : ℝ) * h' n) atTop (𝓝 s) := hjs.comp (tendsto_add_atTop_nat N1)
          have hku' : Tendsto (fun n => ((j' n + k (n + N1) + 1 : ℕ) : ℝ) * h' n) atTop (𝓝 u) :=
            hku.comp (tendsto_add_atTop_nat N1)
          have hm_lim : Tendsto (fun n => (m_seq (n + N1) : ℝ) * h' n) atTop (𝓝 (u - ζ)) := by
            rw [Metric.tendsto_atTop]
            intro ε hε
            obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hh'0) ε hε
            refine ⟨N2, fun n hn => ?_⟩
            have hhn : h' n < ε := by
              have := hN2 n hn; rwa [Real.dist_eq, sub_zero, abs_of_pos (hh' n)] at this
            have h1 : u - ζ ≤ (m_seq (n + N1) : ℝ) * h' n := by
              exact (div_le_iff₀ (hh' n)).mp (Nat.le_ceil _)
            have h2 : (m_seq (n + N1) : ℝ) * h' n < (u - ζ) + h' n := by
              have hlt : (m_seq (n + N1) : ℝ) < (u - ζ) / h' n + 1 :=
                Nat.ceil_lt_add_one (div_nonneg huζ_pos.le (hh' n).le)
              have hmul := mul_lt_mul_of_pos_right hlt (hh' n)
              rw [add_mul, div_mul_cancel₀ _ (hh' n).ne', one_mul] at hmul
              exact hmul
            rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
          have hj2_lim : Tendsto (fun n => (j2' n : ℝ) * h' n) atTop (𝓝 ζ) := by
            have hsub := hku'.sub hm_lim
            rw [show u - (u - ζ) = ζ by ring] at hsub
            refine hsub.congr fun n => ?_
            obtain ⟨hm1, hmk, hdk, _⟩ := hm_props (n + N1) (Nat.le_add_left N1 n)
            have hnat : j' n + k (n + N1) + 1 = j2' n + m_seq (n + N1) := by
              dsimp only [j2', d', d_seq]; omega
            rw [hnat]; push_cast; ring
          have hk2u_lim : Tendsto (fun n => ((j2' n + k2' n + 1 : ℕ) : ℝ) * h' n) atTop (𝓝 u) := by
            refine hku'.congr fun n => ?_
            obtain ⟨_, _, hdk, _⟩ := hm_props (n + N1) (Nat.le_add_left N1 n)
            have hnat : j' n + k (n + N1) + 1 = j2' n + k2' n + 1 := by dsimp only [j2', k2', d']; omega
            rw [hnat]
          have hdj1' : ∀ n, ((j' n + d' n + 1 : ℕ) : ℝ) * h' n ≤ T := fun n => by
            obtain ⟨_, _, hdk, _⟩ := hm_props (n + N1) (Nat.le_add_left N1 n)
            have : ((j' n + d' n + 1 : ℕ) : ℝ) ≤ ((j' n + k (n + N1) + 1 : ℕ) : ℝ) :=
              Nat.cast_le.mpr (by dsimp only [d']; omega)
            nlinarith [hh' n, hleT (n + N1)]
          have hrem1' : ∀ n, ((j2' n + k2' n + 1 : ℕ) : ℝ) * h' n ≤ T := fun n => by
            obtain ⟨_, _, hdk, _⟩ := hm_props (n + N1) (Nat.le_add_left N1 n)
            have hnat : j2' n + k2' n + 1 = j' n + k (n + N1) + 1 := by dsimp only [j2', k2', d']; omega
            rw [hnat]; exact hleT (n + N1)
          have hrem' : ∀ n, ((j2' n + k2' n : ℕ) : ℝ) * h' n ≤ T := fun n => by
            have : ((j2' n + k2' n : ℕ) : ℝ) ≤ ((j2' n + k2' n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
            nlinarith [hh' n, hrem1' n]
          -- Uniform domination in z
          let C_z : ℝ := (2 * M * betaCoeff C1 r * T ^ ((r : ℝ) / 2) * Real.sqrt (T / ((ζ - s) / 4))) *
            (C1 * (Real.sqrt (u - ζ))⁻¹ * (Real.sqrt (2 * Real.pi * (c0 * (u - ζ))))⁻¹)
          have hCz_nn : 0 ≤ C_z := by dsimp [C_z]; positivity
          let bound_z : ℝ → ℝ := fun z => C_z * gauss (c0 * T) (z - x)
          have hint_bz : Integrable bound_z volume := (integrable_gauss (mul_pos hc0 hT) x).const_mul C_z
          have hsm_z : ∀ n, AEStronglyMeasurable (fun z : ℝ =>
              Dterm a (h' n) r (d' n) (j' n) x z * (paramKernel a (h' n) (k2' n) (j2' n) z y / h' n)) volume := fun n =>
            (((Dterm_props hM ha (hh' n) r (d' n) (j' n) (hdj1' n)).1.comp_measurable
              (measurable_const.prodMk measurable_id)).mul
              ((continuous_paramKernel ha (hh' n) (hrem' n) y).div_const (h' n)).stronglyMeasurable).aestronglyMeasurable
          have hdom_z : ∀ n, ∀ᵐ z ∂volume,
              ‖Dterm a (h' n) r (d' n) (j' n) x z * (paramKernel a (h' n) (k2' n) (j2' n) z y / h' n)‖ ≤ bound_z z := by
            intro n
            refine ae_of_all _ fun z => ?_
            obtain ⟨hm1, hmk, hdk, _⟩ := hm_props (n + N1) (Nat.le_add_left N1 n)
            obtain ⟨_, hku_n, hjs_n, hh_n⟩ := hN1 (n + N1) (Nat.le_add_left N1 n)
            let τ1 := ((d' n + 1 : ℕ) : ℝ) * h' n
            let τ2 := ((k2' n + 1 : ℕ) : ℝ) * h' n
            have hτ1_pos : 0 < τ1 := mul_pos (Nat.cast_pos.mpr (Nat.succ_pos _)) (hh' n)
            have hτ1_le_T : τ1 ≤ T := by
              have : ((d' n + 1 : ℕ) : ℝ) ≤ ((j' n + d' n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
              dsimp [τ1]; nlinarith [hh' n, hdj1' n]
            have hτ2_eq_m : τ2 = (m_seq (n + N1) : ℝ) * h' n := by
              dsimp only [τ2, k2', d', d_seq]
              congr 1; exact_mod_cast (by omega : k (n + N1) - 1 - (k (n + N1) - m_seq (n + N1)) + 1 = m_seq (n + N1))
            have hτ2_ge : u - ζ ≤ τ2 := by
              rw [hτ2_eq_m]; exact (div_le_iff₀ (hh' n)).mp (Nat.le_ceil _)
            have hτ2_lt : τ2 < (u - ζ) + h' n := by
              rw [hτ2_eq_m]
              have hlt : (m_seq (n + N1) : ℝ) < (u - ζ) / h' n + 1 :=
                Nat.ceil_lt_add_one (div_nonneg huζ_pos.le (hh' n).le)
              have hmul := mul_lt_mul_of_pos_right hlt (hh' n)
              rwa [add_mul, div_mul_cancel₀ _ (hh' n).ne', one_mul] at hmul
            have hτ1_ge : (ζ - s) / 4 ≤ τ1 := by
              have hsum : (j' n : ℝ) * h' n + τ1 + τ2 = ((j' n + k (n + N1) + 1 : ℕ) : ℝ) * h' n := by
                dsimp only [τ1, τ2, k2', d']
                have hnat : j' n + (d_seq (n + N1) + 1) + (k (n + N1) - 1 - d_seq (n + N1) + 1) =
                    j' n + k (n + N1) + 1 := by omega
                have hcast : ((j' n : ℕ) : ℝ) + ((d_seq (n + N1) + 1 : ℕ) : ℝ) +
                    ((k (n + N1) - 1 - d_seq (n + N1) + 1 : ℕ) : ℝ) = ((j' n + k (n + N1) + 1 : ℕ) : ℝ) := by
                  exact_mod_cast hnat
                rw [← add_mul, ← add_mul, hcast]
              rw [abs_lt] at hku_n hjs_n
              linarith
            have hD_bd : |Dterm a (h' n) r (d' n) (j' n) x z| ≤
                2 * M * betaCoeff C1 r * T ^ ((r : ℝ) / 2) * Real.sqrt (T / ((ζ - s) / 4)) * gauss (c0 * T) (z - x) := by
              have h1 := (Dterm_props hM ha (hh' n) r (d' n) (j' n) (hdj1' n)).2 x z
              have hpow : τ1 ^ ((r : ℝ) / 2) ≤ T ^ ((r : ℝ) / 2) := Real.rpow_le_rpow hτ1_pos.le hτ1_le_T (by positivity)
              have hg_le : gauss (c0 * τ1) (z - x) ≤ Real.sqrt (T / ((ζ - s) / 4)) * gauss (c0 * T) (z - x) := by
                have hmono := gauss_mono_var (mul_pos hc0 hτ1_pos) (mul_le_mul_of_nonneg_left hτ1_le_T hc0.le) (z - x)
                have hrat : (c0 * T) / (c0 * τ1) ≤ T / ((ζ - s) / 4) := by
                  rw [mul_div_mul_left T τ1 hc0.ne']
                  exact div_le_div_of_nonneg_left hT.le (by positivity) hτ1_ge
                have hsq := Real.sqrt_le_sqrt hrat
                exact le_trans hmono (mul_le_mul_of_nonneg_right hsq (gauss_nonneg (mul_pos hc0 hT) _))
              have hgnn : 0 ≤ gauss (c0 * T) (z - x) := gauss_nonneg (mul_pos hc0 hT) _
              calc |Dterm a (h' n) r (d' n) (j' n) x z|
                  ≤ 2 * M * betaCoeff C1 r * τ1 ^ ((r : ℝ) / 2) * gauss (c0 * τ1) (z - x) := h1
                _ ≤ 2 * M * betaCoeff C1 r * T ^ ((r : ℝ) / 2) * (Real.sqrt (T / ((ζ - s) / 4)) * gauss (c0 * T) (z - x)) := by
                    have hgnn1 : 0 ≤ gauss (c0 * τ1) (z - x) := gauss_nonneg (mul_pos hc0 hτ1_pos) _
                    gcongr
                _ = _ := by ring
            have hpk_bd : |paramKernel a (h' n) (k2' n) (j2' n) z y / h' n| ≤
                C1 * (Real.sqrt (u - ζ))⁻¹ * (Real.sqrt (2 * Real.pi * (c0 * (u - ζ))))⁻¹ := by
              rw [abs_div, abs_of_pos (hh' n)]
              have h1 := abs_paramKernel_le ha hM (hh' n) (hrem' n) z y
              have h2 : |paramKernel a (h' n) (k2' n) (j2' n) z y| / h' n ≤
                  C1 * (Real.sqrt τ2)⁻¹ * gauss (c0 * τ2) (y - z) := by
                have := div_le_div_of_nonneg_right h1 (hh' n).le
                refine le_trans this (le_of_eq ?_)
                have hsq_ne : Real.sqrt τ2 ≠ 0 := (Real.sqrt_pos.mpr (lt_of_lt_of_le huζ_pos hτ2_ge)).ne'
                dsimp only [τ2, C1, c0] at hsq_ne ⊢
                field_simp [(hh' n).ne', hsq_ne]
              have hinv1 : (Real.sqrt τ2)⁻¹ ≤ (Real.sqrt (u - ζ))⁻¹ :=
                inv_anti₀ (Real.sqrt_pos.mpr huζ_pos) (Real.sqrt_le_sqrt hτ2_ge)
              have hgle : gauss (c0 * τ2) (y - z) ≤ (Real.sqrt (2 * Real.pi * (c0 * (u - ζ))))⁻¹ := by
                have h3 := gauss_le_inv_sqrt (mul_pos hc0 (lt_of_lt_of_le huζ_pos hτ2_ge)) (y - z)
                refine le_trans h3 ?_
                exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
                  (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hτ2_ge hc0.le) (by positivity)))
              have hgnn2 : 0 ≤ gauss (c0 * τ2) (y - z) := gauss_nonneg (mul_pos hc0 (lt_of_lt_of_le huζ_pos hτ2_ge)) _
              exact le_trans h2 (by gcongr)
            rw [Real.norm_eq_abs, abs_mul]
            have h1nn : 0 ≤ 2 * M * betaCoeff C1 r * T ^ ((r : ℝ) / 2) * Real.sqrt (T / ((ζ - s) / 4)) * gauss (c0 * T) (z - x) :=
              mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 hT) _)
            calc |Dterm a (h' n) r (d' n) (j' n) x z| * |paramKernel a (h' n) (k2' n) (j2' n) z y / h' n|
                ≤ (2 * M * betaCoeff C1 r * T ^ ((r : ℝ) / 2) * Real.sqrt (T / ((ζ - s) / 4)) * gauss (c0 * T) (z - x)) *
                    (C1 * (Real.sqrt (u - ζ))⁻¹ * (Real.sqrt (2 * Real.pi * (c0 * (u - ζ))))⁻¹) :=
                  mul_le_mul hD_bd hpk_bd (abs_nonneg _) h1nn
              _ = bound_z z := by dsimp [bound_z, C_z]; ring
          have hae_z : ∀ᵐ z ∂volume, Tendsto (fun n =>
              Dterm a (h' n) r (d' n) (j' n) x z * (paramKernel a (h' n) (k2' n) (j2' n) z y / h' n))
              atTop (𝓝 (Cterm a r s ζ x z * contKernel a ζ u z y)) := by
            refine ae_of_all _ fun z => ?_
            have h1 := (ih hs hmem.1 (le_trans hmem.2.le hu)).1 x z h' d' j' hh' hh'0 hjs' hj2_lim hdj1'
            have h2 := tendsto_paramKernel_div_h ha (le_trans hs hmem.1.le) hmem.2 hu z y hh' hh'0 hj2_lim hk2u_lim hrem1'
            exact h1.mul h2
          exact tendsto_integral_of_dominated_convergence bound_z hsm_z hint_bz hdom_z hae_z
        · rw [Set.indicator_of_notMem hmem]
          rcases lt_or_gt_of_ne hζs with hlt_s | hgt_s
          · have hev_out : ∀ᶠ n in atTop, ζ < u - ((k n : ℕ) : ℝ) * h n :=
              hleft_lim.eventually (lt_mem_nhds hlt_s)
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [hev_out] with n hn
            dsimp only [tilde_g]
            symm
            refine Finset.sum_eq_zero fun d hd => Set.indicator_of_notMem (fun hmem_d => ?_) _
            dsimp only [I_n, Set.mem_Ico] at hmem_d
            have : ((k n - d : ℕ) : ℝ) ≤ ((k n : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
            have hmul := mul_le_mul_of_nonneg_right this (hh n).le
            linarith [hmem_d.1, hn]
          · have hgt_u : u < ζ := by
              rcases lt_or_gt_of_ne hζu with hlt_u | hgt_u
              · exact absurd ⟨hgt_s, hlt_u⟩ hmem
              · exact hgt_u
            refine tendsto_const_nhds.congr fun n => ?_
            dsimp only [tilde_g]
            symm
            refine Finset.sum_eq_zero fun d hd => Set.indicator_of_notMem (fun hmem_d => ?_) _
            dsimp only [I_n, Set.mem_Ico] at hmem_d
            have hnn : 0 ≤ ((k n - d - 1 : ℕ) : ℝ) * h n := mul_nonneg (Nat.cast_nonneg _) (hh n).le
            linarith [hmem_d.2, hgt_u]
      have hlim := tendsto_integral_of_dominated_convergence bound (fun n => hsm_tg (n + N0)) hint_bound hdom hae_lim
      rw [integral_indicator measurableSet_Ioo] at hlim
      exact hlim
    refine ⟨htend, ?_, ?_⟩
    · intro x y
      obtain ⟨h, k, j, hh, hh0, hjs, hku, hleT⟩ := hcanon hs hsu hu
      have h1 := (htend x y h k j hh hh0 hjs hku hleT).abs
      have hτ : Tendsto (fun n => ((k n + 1 : ℕ) : ℝ) * h n) atTop (𝓝 (u - s)) := by
        refine (hku.sub hjs).congr fun n => ?_; push_cast; ring
      have hcont_g : ContinuousAt (fun τ : ℝ =>
          2 * M * betaCoeff C1 (r + 1) * τ ^ (((r + 1 : ℕ) : ℝ) / 2) * gauss (c0 * τ) (y - x)) (u - s) := by
        have hpos : 0 < c0 * (u - s) := mul_pos hc0 (by linarith)
        have hrp : ContinuousAt (fun τ : ℝ => τ ^ (((r + 1 : ℕ) : ℝ) / 2)) (u - s) :=
          Real.continuousAt_rpow_const (u - s) _ (Or.inl (by linarith))
        have hg := (hasDerivAt_gauss hpos (y - x)).continuousAt.comp
          (f := fun τ : ℝ => c0 * τ) (g := fun v : ℝ => gauss v (y - x)) (by fun_prop)
        exact (continuousAt_const.mul hrp).mul hg
      exact le_of_tendsto_of_tendsto h1 (hcont_g.tendsto.comp hτ)
        (Eventually.of_forall fun n => (Dterm_props hM ha (hh n) (r + 1) (k n) (j n) (hleT n)).2 x y)
    · intro x
      obtain ⟨h, k, j, hh, hh0, hjs, hku, hleT⟩ := hcanon hs hsu hu
      exact stronglyMeasurable_of_tendsto atTop
        (fun n => (Dterm_props hM ha (hh n) (r + 1) (k n) (j n) (hleT n)).1.comp_measurable
          (measurable_const.prodMk measurable_id))
        (tendsto_pi_nhds.mpr fun y => htend x y h k j hh hh0 hjs hku hleT)

-- ### Section 9: Convergence of `grid a N t x` and Final Theorem

lemma main_proof : OMA.R_mo_417861_R1.H2 := by
  intro T M hT hM a ha
  let c0 : ℝ := 4 * M ^ 2
  let C1 : ℝ := 18 * M ^ 4
  let lam : ℝ := (6 * C1) ^ 2
  let K0 : ℝ := 2 * (2 * M + C1 * Real.sqrt T)
  have hc0 : 0 < c0 := by dsimp [c0]; positivity
  have hC1 : 0 < C1 := by dsimp [C1]; positivity
  have hlam : 0 < lam := by dsimp [lam]; positivity
  have hK0 : 0 < K0 := by dsimp [K0]; positivity
  let p_lim : Surface := fun t x => ∑' r : ℕ, ∫ y in Ioi (0 : ℝ), Cterm a r 0 t x y
  refine ⟨p_lim, ?_⟩
  intro t ht x
  let h : ℕ → ℝ := fun n => t / ((n + 1 : ℕ) : ℝ)
  have hh : ∀ n, 0 < h n := fun n => div_pos ht.1 (Nat.cast_pos.mpr (Nat.succ_pos n))
  have hh0 : Tendsto h atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    exact tendsto_const_nhds.div_atTop h1
  have hku_eq : ∀ n, ((0 + n + 1 : ℕ) : ℝ) * h n = t := fun n => by
    simp only [zero_add]; dsimp only [h]
    exact mul_div_cancel₀ t (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  have hleT : ∀ n, ((0 + n + 1 : ℕ) : ℝ) * h n ≤ T := fun n => by rw [hku_eq n]; exact ht.2
  have hleT0 : ∀ n, ((0 + n : ℕ) : ℝ) * h n ≤ T := fun n => by
    have : ((0 + n : ℕ) : ℝ) ≤ ((0 + n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_succ _)
    nlinarith [hh n, hleT n]
  have hterm_tendsto : ∀ r : ℕ,
      Tendsto (fun n => ∫ y in Ioi (0 : ℝ), Dterm a (h n) r n 0 x y)
        atTop (𝓝 (∫ y in Ioi (0 : ℝ), Cterm a r 0 t x y)) := by
    intro r
    let B_r : ℝ := 2 * M * betaCoeff C1 r * t ^ ((r : ℝ) / 2)
    have ht_pos : 0 < t := ht.1
    have hbc_pos := betaCoeff_pos hC1 r
    have hBr_nn : 0 ≤ B_r := by dsimp [B_r]; positivity
    let bound : ℝ → ℝ := fun y => B_r * gauss (c0 * t) (y - x)
    have hint_b : Integrable bound (volume.restrict (Ioi (0 : ℝ))) :=
      ((integrable_gauss (mul_pos hc0 ht.1) x).const_mul B_r).integrableOn
    have hsm : ∀ n, AEStronglyMeasurable (fun y : ℝ => Dterm a (h n) r n 0 x y) (volume.restrict (Ioi (0 : ℝ))) :=
      fun n => ((Dterm_props hM ha (hh n) r n 0 (hleT n)).1.comp_measurable
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    have hdom : ∀ n, ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))), ‖Dterm a (h n) r n 0 x y‖ ≤ bound y := fun n => by
      refine ae_of_all _ fun y => ?_
      rw [Real.norm_eq_abs]
      have ht_eq : ((n + 1 : ℕ) : ℝ) * h n = t := by simpa using hku_eq n
      have hbd := (Dterm_props hM ha (hh n) r n 0 (hleT n)).2 x y
      rw [ht_eq] at hbd
      exact hbd
    have hae : ∀ᵐ y ∂(volume.restrict (Ioi (0 : ℝ))),
        Tendsto (fun n => Dterm a (h n) r n 0 x y) atTop (𝓝 (Cterm a r 0 t x y)) := by
      refine ae_of_all _ fun y => ?_
      exact (Cterm_tendsto_and_props hT hM ha r le_rfl ht.1 ht.2).1 x y h (fun n => n) (fun _ => 0)
        hh hh0 (by simp)
        (by simp_rw [hku_eq]; exact tendsto_const_nhds) hleT
    exact tendsto_integral_of_dominated_convergence bound hsm hint_b hdom hae
  have hC_int_bd : ∀ r : ℕ, |∫ y in Ioi (0 : ℝ), Cterm a r 0 t x y| ≤
      (2 * M) * (betaCoeff C1 r * T ^ ((r : ℝ) / 2)) := by
    intro r
    have hbc_pos := betaCoeff_pos hC1 r
    have hpow_le : t ^ ((r : ℝ) / 2) ≤ T ^ ((r : ℝ) / 2) := Real.rpow_le_rpow ht.1.le ht.2 (by positivity)
    have hint_c : Integrable (fun y : ℝ => Cterm a r 0 t x y) (volume.restrict (Ioi (0 : ℝ))) := by
      refine (((integrable_gauss (mul_pos hc0 ht.1) x).const_mul (2 * M * betaCoeff C1 r * t ^ ((r : ℝ) / 2))).integrableOn).mono' ?_ ?_
      · exact ((Cterm_tendsto_and_props hT hM ha r le_rfl ht.1 ht.2).2.2 x).aestronglyMeasurable
      · refine ae_of_all _ fun y => ?_
        rw [Real.norm_eq_abs]
        simpa [sub_zero] using (Cterm_tendsto_and_props hT hM ha r le_rfl ht.1 ht.2).2.1 x y
    calc |∫ y in Ioi (0 : ℝ), Cterm a r 0 t x y|
        ≤ ∫ y in Ioi (0 : ℝ), |Cterm a r 0 t x y| := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ))) (fun y : ℝ => Cterm a r 0 t x y)
      _ ≤ ∫ y in Ioi (0 : ℝ), (2 * M * betaCoeff C1 r * T ^ ((r : ℝ) / 2)) * gauss (c0 * t) (y - x) := by
          refine setIntegral_mono_on hint_c.abs (((integrable_gauss (mul_pos hc0 ht.1) x).const_mul _).integrableOn)
            measurableSet_Ioi fun y _ => ?_
          have h1 := (Cterm_tendsto_and_props hT hM ha r le_rfl ht.1 ht.2).2.1 x y
          simp only [sub_zero] at h1
          have hgnn : 0 ≤ gauss (c0 * t) (y - x) := gauss_nonneg (mul_pos hc0 ht.1) _
          exact le_trans h1 (by gcongr)
      _ ≤ ∫ y : ℝ, (2 * M * betaCoeff C1 r * T ^ ((r : ℝ) / 2)) * gauss (c0 * t) (y - x) :=
          setIntegral_le_integral ((integrable_gauss (mul_pos hc0 ht.1) x).const_mul _)
            (ae_of_all _ fun y => mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 ht.1) _))
      _ = (2 * M) * (betaCoeff C1 r * T ^ ((r : ℝ) / 2)) := by
          rw [integral_const_mul, integral_gauss (mul_pos hc0 ht.1) x, mul_one]; ring
  have hC_summ : Summable (fun r : ℕ => ∫ y in Ioi (0 : ℝ), Cterm a r 0 t x y) := by
    refine Summable.of_norm_bounded (g := fun r => (2 * M) * (betaCoeff C1 r * T ^ ((r : ℝ) / 2)))
      ((summable_betaCoeff_mul_pow hC1 hT).mul_left (2 * M)) fun r => ?_
    simpa only [Real.norm_eq_abs] using hC_int_bd r
  have hDrem_int_bd : ∀ (r n : ℕ),
      |grid a n t x - ∑ q ∈ Finset.range r, ∫ y in Ioi (0 : ℝ), Dterm a (h n) q n 0 x y| ≤
        K0 * Real.exp (lam * T) * (betaCoeff C1 r * T ^ ((r : ℝ) / 2)) := by
    intro r n
    have hgrid_eq : grid a n t x = ∫ y in Ioi (0 : ℝ), transDens a (h n) n 0 x y := by
      unfold grid
      have hh' : t / (n + 1 : ℝ) = h n := by dsimp [h]; push_cast; rfl
      rw [hh']
      exact backward_eq_setIntegral_transDens ha (hh n) n 0 (hleT0 n) x
    have hint_td : Integrable (fun y : ℝ => transDens a (h n) n 0 x y) (volume.restrict (Ioi (0 : ℝ))) :=
      ((transDens_props ha (hh n) n 0 (hleT0 n)).2.2.2.1 x).integrableOn
    have hint_q : ∀ q ∈ Finset.range r,
        Integrable (fun y : ℝ => Dterm a (h n) q n 0 x y) (volume.restrict (Ioi (0 : ℝ))) := by
      intro q _
      have hbc_pos := betaCoeff_pos hC1 q
      refine (((integrable_gauss (mul_pos hc0 ht.1) x).const_mul (2 * M * betaCoeff C1 q * t ^ ((q : ℝ) / 2))).integrableOn).mono' ?_ ?_
      · exact ((Dterm_props hM ha (hh n) q n 0 (hleT n)).1.comp_measurable
          (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      · refine ae_of_all _ fun y => ?_
        rw [Real.norm_eq_abs]
        have ht_eq : ((n + 1 : ℕ) : ℝ) * h n = t := by simpa using hku_eq n
        have hbd := (Dterm_props hM ha (hh n) q n 0 (hleT n)).2 x y
        rw [ht_eq] at hbd
        exact hbd
    rw [hgrid_eq, ← integral_finsetSum _ hint_q, ← integral_sub hint_td (integrable_finsetSum _ hint_q)]
    have hbc_pos := betaCoeff_pos hC1 r
    have hpow_le : t ^ ((r : ℝ) / 2) ≤ T ^ ((r : ℝ) / 2) := Real.rpow_le_rpow ht.1.le ht.2 (by positivity)
    calc |∫ y in Ioi (0 : ℝ), (transDens a (h n) n 0 x y - ∑ q ∈ Finset.range r, Dterm a (h n) q n 0 x y)|
        ≤ ∫ y in Ioi (0 : ℝ), |Drem a (h n) r n 0 x y| := by
          simpa only [Real.norm_eq_abs, Drem] using
            norm_integral_le_integral_norm (μ := volume.restrict (Ioi (0 : ℝ)))
              (fun y : ℝ => transDens a (h n) n 0 x y - ∑ q ∈ Finset.range r, Dterm a (h n) q n 0 x y)
      _ ≤ ∫ y in Ioi (0 : ℝ), (K0 * Real.exp (lam * T) * betaCoeff C1 r * T ^ ((r : ℝ) / 2)) * gauss (c0 * t) (y - x) := by
          refine setIntegral_mono_on (hint_td.sub (integrable_finsetSum _ hint_q)).abs
            (((integrable_gauss (mul_pos hc0 ht.1) x).const_mul _).integrableOn) measurableSet_Ioi fun y _ => ?_
          have h1 := Drem_props hT hM ha (hh n) r n 0 (hleT n) x y
          have ht_eq : ((n + 1 : ℕ) : ℝ) * h n = t := by simpa using hku_eq n
          rw [ht_eq] at h1
          have hgnn : 0 ≤ gauss (c0 * t) (y - x) := gauss_nonneg (mul_pos hc0 ht.1) _
          exact le_trans h1 (by gcongr)
      _ ≤ ∫ y : ℝ, (K0 * Real.exp (lam * T) * betaCoeff C1 r * T ^ ((r : ℝ) / 2)) * gauss (c0 * t) (y - x) :=
          setIntegral_le_integral ((integrable_gauss (mul_pos hc0 ht.1) x).const_mul _)
            (ae_of_all _ fun y => mul_nonneg (by positivity) (gauss_nonneg (mul_pos hc0 ht.1) _))
      _ = K0 * Real.exp (lam * T) * (betaCoeff C1 r * T ^ ((r : ℝ) / 2)) := by
          rw [integral_const_mul, integral_gauss (mul_pos hc0 ht.1) x, mul_one]; ring
  -- Combine via ε / 3 argument
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hrem_zero : Tendsto (fun r => K0 * Real.exp (lam * T) * (betaCoeff C1 r * T ^ ((r : ℝ) / 2)))
      atTop (𝓝 0) := by
    simpa using (tendsto_betaCoeff_mul_pow_zero hC1 hT).const_mul (K0 * Real.exp (lam * T))
  have htail_zero : Tendsto (fun r => ∑ q ∈ Finset.range r, ∫ y in Ioi (0 : ℝ), Cterm a q 0 t x y)
      atTop (𝓝 (p_lim t x)) := hC_summ.hasSum.tendsto_sum_nat
  have hev_R : ∀ᶠ r in atTop,
      K0 * Real.exp (lam * T) * (betaCoeff C1 r * T ^ ((r : ℝ) / 2)) < ε / 3 ∧
      |(∑ q ∈ Finset.range r, ∫ y in Ioi (0 : ℝ), Cterm a q 0 t x y) - p_lim t x| < ε / 3 :=
    (hrem_zero.eventually (gt_mem_nhds (by linarith))).and
      (by simpa [Real.dist_eq] using (Metric.tendsto_atTop.mp htail_zero) (ε / 3) (by linarith))
  obtain ⟨R, hR1, hR2⟩ := hev_R.exists
  have hfin_lim : Tendsto (fun n => ∑ q ∈ Finset.range R, ∫ y in Ioi (0 : ℝ), Dterm a (h n) q n 0 x y)
      atTop (𝓝 (∑ q ∈ Finset.range R, ∫ y in Ioi (0 : ℝ), Cterm a q 0 t x y)) :=
    tendsto_finsetSum (Finset.range R) fun q _ => hterm_tendsto q
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hfin_lim) (ε / 3) (by linarith)
  refine ⟨N0, fun n hn => ?_⟩
  have h1 := hDrem_int_bd R n
  have h2 : |(∑ q ∈ Finset.range R, ∫ y in Ioi (0 : ℝ), Dterm a (h n) q n 0 x y) -
      ∑ q ∈ Finset.range R, ∫ y in Ioi (0 : ℝ), Cterm a q 0 t x y| < ε / 3 := by
    simpa [Real.dist_eq] using hN0 n hn
  rw [Real.dist_eq]
  have htri : |grid a n t x - p_lim t x| ≤
      |grid a n t x - ∑ q ∈ Finset.range R, ∫ y in Ioi (0 : ℝ), Dterm a (h n) q n 0 x y| +
      |(∑ q ∈ Finset.range R, ∫ y in Ioi (0 : ℝ), Dterm a (h n) q n 0 x y) -
        ∑ q ∈ Finset.range R, ∫ y in Ioi (0 : ℝ), Cterm a q 0 t x y| +
      |(∑ q ∈ Finset.range R, ∫ y in Ioi (0 : ℝ), Cterm a q 0 t x y) - p_lim t x| := by
    calc |grid a n t x - p_lim t x|
        ≤ |grid a n t x - ∑ q ∈ Finset.range R, ∫ y in Ioi (0 : ℝ), Dterm a (h n) q n 0 x y| +
          |(∑ q ∈ Finset.range R, ∫ y in Ioi (0 : ℝ), Dterm a (h n) q n 0 x y) - p_lim t x| := abs_sub_le _ _ _
      _ ≤ _ := by
          have htri2 := abs_sub_le
            (∑ q ∈ Finset.range R, ∫ y in Ioi (0 : ℝ), Dterm a (h n) q n 0 x y)
            (∑ q ∈ Finset.range R, ∫ y in Ioi (0 : ℝ), Cterm a q 0 t x y)
            (p_lim t x)
          linarith
  linarith

end
end OMA.P_mo_417861_R1_H2

theorem result : OMA.R_mo_417861_R1.H2 :=
  OMA.P_mo_417861_R1_H2.main_proof

end Child1

theorem OMA.solution : type_of% @OMA.S_mo_417861.main := OMA.R_mo_417861_R1.main Child0.result Child1.result
