import OMAStatements.S_mo_330182
import Mathlib
open Complex renaming ofRealCLM → 𝒢,conjCLE → 𝒩,conj_ofReal → 𝒬,normSq → 𝒲,normSq_nonneg → 𝒵,reCLM → 𝒷,re_ofReal_mul → 𝒽,mul_conj → 𝒿,real_smul → 𝓒,re_add_im → 𝓓,two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable → 𝓖,continuous_normSq → 𝓚,ofReal_mul → 𝓛,ofReal_add → 𝓜,conj_re → 𝓥,I_mul_I → 𝓦,conj_I → 𝓨,pos_iff → 𝓯,normSq_apply → 𝓳,ofReal_sum → 𝓷,normSq_pos → 𝓸,I_sq → 𝓹,norm_real → 𝓺,add_re → 𝓽,continuous_ofReal → 𝔀,imCLM → 𝔁,ofReal_pow → 𝔊,ofReal_one → 𝔍,zero_re → 𝔫,sub_re → 𝔬,re_sum → 𝔭,reCLM_apply → 𝔮,re → 𝔯,ofReal_zero → 𝔰,ofReal_sub → 𝔱,ofReal_injective → 𝔲,ofRealCLM_apply → 𝔳,norm_of_nonneg → 𝔴,norm_cderiv_le → 𝔵,norm_I → 𝔶,normSq_eq_norm_sq → 𝔷,ext → 𝔸,continuous_re → 𝔹,continuous_conj → 𝔾,conj_conj → 𝕀,cderiv → 𝕁
open ENNReal renaming coe_ne_top → 𝓶,toReal_pos → 𝔪
open Filter renaming Tendsto → 𝓌,atTop → 𝓎,eventually_of_mem → 𝔃,univ_mem → 𝕝
open Filter.Eventually renaming of_forall → 𝓂
open Finset renaming sum_congr → 𝒜,mul_sum → 𝒥,sum_comm → 𝒯,mem_insert_of_mem → 𝒰,sum_add_distrib → 𝒳,sum_mul → 𝒴,univ → 𝒶,sum_neg_distrib → 𝒻,mem_insert_self → 𝒾,sum_apply → 𝓁,induction_on → 𝓅,sum_sub_distrib → 𝓇,prod_insert → 𝓉,mem_univ → 𝓑,sum_eq_single → 𝓙,sum_eq_zero → 𝓪,sum_le_sum → 𝓫,sum_insert → 𝓬,mem_of_mem_erase → 𝔇,erase_insert → 𝔉,mem_insert → 𝔓,mem_erase → 𝔔,sum_div → 𝕒,sum_const_zero → 𝕓,sum_const → 𝕔,smul_sum → 𝕕,single_le_sum → 𝕖,prod_eq_zero → 𝕗,prod_congr → 𝕘,ne_of_mem_erase → 𝕙,mul_prod_erase → 𝕚,aestronglyMeasurable_fun_sum → 𝕛
open Function renaming comp_apply → 𝒱,mem_support → 𝓔,comp_def → 𝔈,support → 𝔏,ne_iff → 𝔩
open Matrix renaming mul_apply → 𝒸,map_apply → 𝒹,det_apply → 𝓀,updateRow → 𝓈,conjTranspose_apply → 𝓊,one_apply → 𝓍,updateRow_apply → 𝓏,mul_nonsing_inv → 𝓐,det_mul → 𝓗,inv_eq_right_inv → 𝓠,mul_assoc → 𝓣,transpose_apply → 𝓰,nonsing_inv_mul → 𝓱,adjugate_apply → 𝓲,inv_def → 𝓴,det_transpose → 𝓵,neg_apply → 𝓻,det → 𝓾,neg_mul → 𝓿,mulVec → 𝔂,smul_apply → 𝔑,one_mul → 𝔗,mul_one → 𝔘,mul_neg → 𝔙,det_one → 𝔚,det_neg → 𝔛,updateRow_self → 𝕃,updateRow_ne → 𝕄,transpose_one → 𝕆,transpose_mul → 𝕊,transpose → 𝕌,one_mulVec → 𝕍,mulVec_mulVec → 𝕎,map_mul → 𝕏,map → 𝕐
open Real renaming sqrt → 𝒪,log → 𝓋,hasDerivAt_sqrt → 𝓧,norm_of_nonneg → 𝓩,sqrt_pos → 𝓭,sqrt_nonneg → 𝓮,differentiableAt_log → 𝔅,continuous_sqrt → 𝔎,sqrt_le_sqrt → 𝔖,sq_sqrt → 𝔢,exp_log → 𝔣,dist_eq → 𝔤,sqrt_sq → 𝕠,norm_eq_abs → 𝕡,mul_self_sqrt → 𝕢,le_norm_self → 𝕣,hasDerivAt_log → 𝕤,exp_pos → 𝕥,exp_le_exp → 𝕦,exp_add → 𝕧,exp → 𝕨,deriv_log → 𝕩,contDiffAt_sqrt → 𝕪
open Set renaming indicator_of_mem → 𝓃,indicator_of_notMem → 𝓆,mem_univ → 𝓼,mem_iUnion → 𝔄,uIoc → 𝔐,EqOn → 𝔟,indicator → 𝔡,univ → 𝔨


/-!
# Holomorphic canonical sections on compact HKT manifolds

Source: https://mathoverflow.net/questions/330182

We prove that on every compact connected HKT manifold `(M, I, J, K, g)` whose
canonical bundle `K_M` (with respect to `I`) is holomorphically nontrivial,
every global holomorphic section of `K_M` vanishes identically. The argument is
self-contained and avoids elliptic PDE and Gauduchon metrics: combining the
integrability `N_J = 0` with the HKT closure `∂(ω_J + i ω_K) = 0` yields the
local Lee-form identity `α = θ` and curvature formula `∂∂̄ log(det H) = ∂θ̄ + ∂̄θ`,
from which a regularized square-root Bochner divergence inequality for
`v_ε = √(|s|² / det H + ε)` integrates to `O(√ε)` via a finite smooth partition
of unity and holomorphic change of variables. Letting `ε → 0⁺` gives the
first-order relation `∂F = -2 F θ` on `{F > 0}`, making `{s ≠ 0}` clopen.
-/

open scoped Manifold ContDiff ComplexConjugate Matrix ComplexOrder Pointwise Classical

namespace MO330182

open OMA.S_mo_330182 MeasureTheory Filter Topology

/-! ### Section 1: Wirtinger partial derivatives on `Fin m → ℂ` -/

section Wirtinger

variable {m : ℕ}

noncomputable def stdBasis (a : Fin m) : Fin m → ℂ := Pi.single a 1

lemma diffAt_prod {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    (u : Finset ι) {f : ι → E → 𝕜} {x : E} (hf : ∀ i ∈ u, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∏ i ∈ u, f i y) x := by
  classical
  induction u using 𝓅                   with
  | empty => simp
  | @insert j u hj ih =>
    simp_rw [𝓉                  hj]
    exact (hf j (𝒾                      j u)).mul
      (ih fun i hi => hf i (𝒰                        hi))

lemma diffAt_prodC {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : Finset ι) {f : ι → E → ℂ} {x : E} (hf : ∀ i ∈ u, DifferentiableAt ℂ (f i) x) :
    DifferentiableAt ℂ (fun y => ∏ i ∈ u, f i y) x := by
  classical
  induction u using 𝓅                   with
  | empty => simp
  | @insert j u hj ih =>
    simp_rw [𝓉                  hj]
    exact (hf j (𝒾                      j u)).mul
      (ih fun i hi => hf i (𝒰                        hi))

lemma cdOn_prod {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {U : Set E} (u : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ i ∈ u, ContDiffOn ℝ k (f i) U) :
    ContDiffOn ℝ k (fun y => ∏ i ∈ u, f i y) U := by
  classical
  induction u using 𝓅                   with
  | empty => simpa using (contDiffOn_const (c := (1 : ℂ)))
  | @insert j u hj ih =>
    have h := (hf j (𝒾                      j u)).mul
      (ih fun i hi => hf i (𝒰                        hi))
    exact h.congr fun y _ => 𝓉                  hj

lemma diffAt_divR {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hx : g x ≠ 0) : DifferentiableAt ℝ (fun y => f y / g y) x := by
  simp_rw [div_eq_mul_inv]; exact hf.mul (hg.inv hx)

/-- Holomorphic Wirtinger derivative `∂ / ∂z_a`. -/
noncomputable def dhol (a : Fin m) (φ : (Fin m → ℂ) → ℂ) (z : Fin m → ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ φ z (stdBasis a) - Complex.I * fderiv ℝ φ z (Complex.I • stdBasis a))

/-- Antiholomorphic Wirtinger derivative `∂ / ∂z̄_a`. -/
noncomputable def dbar (a : Fin m) (φ : (Fin m → ℂ) → ℂ) (z : Fin m → ℂ) : ℂ :=
  (2 : ℂ)⁻¹ * (fderiv ℝ φ z (stdBasis a) + Complex.I * fderiv ℝ φ z (Complex.I • stdBasis a))

lemma dhol_eq_half_holomorphicDirection {n : ℕ} (a : Fin (2 * n))
    (φ : Coordinates n → ℂ) (z : Coordinates n) :
    dhol a φ z = (2 : ℂ)⁻¹ * holomorphicDirection φ z (stdBasis a) := rfl

lemma dhol_const (a : Fin m) (c : ℂ) (z : Fin m → ℂ) :
    dhol a (fun _ => c) z = 0 := by
  simp [dhol]

lemma dbar_const (a : Fin m) (c : ℂ) (z : Fin m → ℂ) :
    dbar a (fun _ => c) z = 0 := by
  simp [dbar]

lemma dhol_congr {a : Fin m} {φ ψ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ} (h : φ =ᶠ[𝓝 z] ψ) :
    dhol a φ z = dhol a ψ z := by
  simp only [dhol, h.fderiv_eq]

lemma dbar_congr {a : Fin m} {φ ψ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ} (h : φ =ᶠ[𝓝 z] ψ) :
    dbar a φ z = dbar a ψ z := by
  simp only [dbar, h.fderiv_eq]

lemma dhol_add {a : Fin m} {φ ψ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) :
    dhol a (fun y => φ y + ψ y) z = dhol a φ z + dhol a ψ z := by
  simp only [dhol, fderiv_fun_add hφ hψ, add_apply]
  ring

lemma dbar_add {a : Fin m} {φ ψ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) :
    dbar a (fun y => φ y + ψ y) z = dbar a φ z + dbar a ψ z := by
  simp only [dbar, fderiv_fun_add hφ hψ, add_apply]
  ring

lemma dhol_sub {a : Fin m} {φ ψ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) :
    dhol a (fun y => φ y - ψ y) z = dhol a φ z - dhol a ψ z := by
  simp only [dhol, fderiv_fun_sub hφ hψ, sub_apply]
  ring

lemma dbar_sub {a : Fin m} {φ ψ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) :
    dbar a (fun y => φ y - ψ y) z = dbar a φ z - dbar a ψ z := by
  simp only [dbar, fderiv_fun_sub hφ hψ, sub_apply]
  ring

lemma dhol_neg (a : Fin m) (φ : (Fin m → ℂ) → ℂ) (z : Fin m → ℂ) :
    dhol a (fun y => -φ y) z = -dhol a φ z := by
  simp only [dhol, fderiv_fun_neg, neg_apply]
  ring

lemma dbar_neg (a : Fin m) (φ : (Fin m → ℂ) → ℂ) (z : Fin m → ℂ) :
    dbar a (fun y => -φ y) z = -dbar a φ z := by
  simp only [dbar, fderiv_fun_neg, neg_apply]
  ring

lemma dhol_sum {ι : Type*} (s : Finset ι) (a : Fin m) (φ : ι → (Fin m → ℂ) → ℂ)
    (z : Fin m → ℂ) (hφ : ∀ i ∈ s, DifferentiableAt ℝ (φ i) z) :
    dhol a (fun y => ∑ i ∈ s, φ i y) z = ∑ i ∈ s, dhol a (φ i) z := by
  classical
  induction s using 𝓅                   with
  | empty => simp [dhol_const]
  | @insert j s hj ih =>
    simp_rw [𝓬                 hj]
    rw [dhol_add (hφ j (𝒾                      j s))
      (DifferentiableAt.fun_sum fun i hi => hφ i (𝒰                        hi)),
      ih fun i hi => hφ i (𝒰                        hi)]

lemma dbar_sum {ι : Type*} (s : Finset ι) (a : Fin m) (φ : ι → (Fin m → ℂ) → ℂ)
    (z : Fin m → ℂ) (hφ : ∀ i ∈ s, DifferentiableAt ℝ (φ i) z) :
    dbar a (fun y => ∑ i ∈ s, φ i y) z = ∑ i ∈ s, dbar a (φ i) z := by
  classical
  induction s using 𝓅                   with
  | empty => simp [dbar_const]
  | @insert j s hj ih =>
    simp_rw [𝓬                 hj]
    rw [dbar_add (hφ j (𝒾                      j s))
      (DifferentiableAt.fun_sum fun i hi => hφ i (𝒰                        hi)),
      ih fun i hi => hφ i (𝒰                        hi)]

lemma dhol_mul {a : Fin m} {φ ψ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) :
    dhol a (fun y => φ y * ψ y) z = dhol a φ z * ψ z + φ z * dhol a ψ z := by
  simp only [dhol, fderiv_fun_mul hφ hψ, add_apply,
    smul_apply, smul_eq_mul]
  ring

lemma dbar_mul {a : Fin m} {φ ψ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) :
    dbar a (fun y => φ y * ψ y) z = dbar a φ z * ψ z + φ z * dbar a ψ z := by
  simp only [dbar, fderiv_fun_mul hφ hψ, add_apply,
    smul_apply, smul_eq_mul]
  ring

lemma dhol_const_mul (a : Fin m) (c : ℂ) {φ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) :
    dhol a (fun y => c * φ y) z = c * dhol a φ z := by
  rw [dhol_mul (differentiableAt_const c) hφ, dhol_const, zero_mul, zero_add]

lemma dbar_const_mul (a : Fin m) (c : ℂ) {φ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) :
    dbar a (fun y => c * φ y) z = c * dbar a φ z := by
  rw [dbar_mul (differentiableAt_const c) hφ, dbar_const, zero_mul, zero_add]

lemma dhol_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : Fin m) (φ : ι → (Fin m → ℂ) → ℂ)
    (z : Fin m → ℂ) (hφ : ∀ i ∈ s, DifferentiableAt ℝ (φ i) z) :
    dhol a (fun y => ∏ i ∈ s, φ i y) z =
      ∑ i ∈ s, dhol a (φ i) z * ∏ j ∈ s.erase i, φ j z := by
  classical
  induction s using 𝓅                   with
  | empty => simp [dhol_const]
  | @insert k s hk ih =>
    simp_rw [𝓉                  hk]
    rw [dhol_mul (hφ k (𝒾                      k s))
      (diffAt_prod s fun i hi => hφ i (𝒰                        hi)),
      ih fun i hi => hφ i (𝒰                        hi),
      𝓬                 hk, 𝔉                   hk, 𝒥             ]
    congr 1
    refine 𝒜                rfl fun i hi => ?_
    have hik : i ≠ k := fun h => hk (h ▸ hi)
    have her : (insert k s).erase i = insert k (s.erase i) := by
      ext x; simp only [𝔔               , 𝔓                ]; grind
    have hk' : k ∉ s.erase i := fun h => hk (𝔇                       h)
    rw [her, 𝓉                  hk']
    ring

lemma dbar_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : Fin m) (φ : ι → (Fin m → ℂ) → ℂ)
    (z : Fin m → ℂ) (hφ : ∀ i ∈ s, DifferentiableAt ℝ (φ i) z) :
    dbar a (fun y => ∏ i ∈ s, φ i y) z =
      ∑ i ∈ s, dbar a (φ i) z * ∏ j ∈ s.erase i, φ j z := by
  classical
  induction s using 𝓅                   with
  | empty => simp [dbar_const]
  | @insert k s hk ih =>
    simp_rw [𝓉                  hk]
    rw [dbar_mul (hφ k (𝒾                      k s))
      (diffAt_prod s fun i hi => hφ i (𝒰                        hi)),
      ih fun i hi => hφ i (𝒰                        hi),
      𝓬                 hk, 𝔉                   hk, 𝒥             ]
    congr 1
    refine 𝒜                rfl fun i hi => ?_
    have hik : i ≠ k := fun h => hk (h ▸ hi)
    have her : (insert k s).erase i = insert k (s.erase i) := by
      ext x; simp only [𝔔               , 𝔓                ]; grind
    have hk' : k ∉ s.erase i := fun h => hk (𝔇                       h)
    rw [her, 𝓉                  hk']
    ring

lemma dhol_inv {a : Fin m} {φ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hz : φ z ≠ 0) :
    dhol a (fun y => (φ y)⁻¹) z = -dhol a φ z / (φ z) ^ 2 := by
  have h1 : DifferentiableAt ℝ (fun y => (φ y)⁻¹) z :=
    hφ.inv hz
  have h2 : dhol a (fun y => φ y * (φ y)⁻¹) z = 0 := by
    have hev : (fun y => φ y * (φ y)⁻¹) =ᶠ[𝓝 z] fun _ => (1 : ℂ) := by
      filter_upwards [hφ.continuousAt.eventually_ne hz] with y hy using mul_inv_cancel₀ hy
    rw [dhol_congr hev, dhol_const]
  rw [dhol_mul hφ h1] at h2
  have h3 : φ z * dhol a (fun y => (φ y)⁻¹) z = -dhol a φ z * (φ z)⁻¹ := by
    linear_combination h2
  field_simp [hz] at h3 ⊢
  linear_combination h3

lemma dbar_inv {a : Fin m} {φ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hz : φ z ≠ 0) :
    dbar a (fun y => (φ y)⁻¹) z = -dbar a φ z / (φ z) ^ 2 := by
  have h1 : DifferentiableAt ℝ (fun y => (φ y)⁻¹) z :=
    hφ.inv hz
  have h2 : dbar a (fun y => φ y * (φ y)⁻¹) z = 0 := by
    have hev : (fun y => φ y * (φ y)⁻¹) =ᶠ[𝓝 z] fun _ => (1 : ℂ) := by
      filter_upwards [hφ.continuousAt.eventually_ne hz] with y hy using mul_inv_cancel₀ hy
    rw [dbar_congr hev, dbar_const]
  rw [dbar_mul hφ h1] at h2
  have h3 : φ z * dbar a (fun y => (φ y)⁻¹) z = -dbar a φ z * (φ z)⁻¹ := by
    linear_combination h2
  field_simp [hz] at h3 ⊢
  linear_combination h3

lemma dhol_div {a : Fin m} {φ ψ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) (hz : ψ z ≠ 0) :
    dhol a (fun y => φ y / ψ y) z = (dhol a φ z * ψ z - φ z * dhol a ψ z) / (ψ z) ^ 2 := by
  simp_rw [div_eq_mul_inv]
  have hinv : DifferentiableAt ℝ (fun y => (ψ y)⁻¹) z :=
    hψ.inv hz
  rw [dhol_mul hφ hinv, dhol_inv hψ hz]
  field_simp [hz]
  ring

lemma dbar_div {a : Fin m} {φ ψ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) (hz : ψ z ≠ 0) :
    dbar a (fun y => φ y / ψ y) z = (dbar a φ z * ψ z - φ z * dbar a ψ z) / (ψ z) ^ 2 := by
  simp_rw [div_eq_mul_inv]
  have hinv : DifferentiableAt ℝ (fun y => (ψ y)⁻¹) z :=
    hψ.inv hz
  rw [dbar_mul hφ hinv, dbar_inv hψ hz]
  field_simp [hz]
  ring

lemma dhol_conj (a : Fin m) {φ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) :
    dhol a (fun y => conj (φ y)) z = conj (dbar a φ z) := by
  have hf : fderiv ℝ (fun y => conj (φ y)) z = 𝒩.toContinuousLinearMap.comp               (fderiv ℝ φ z) :=
    (𝒩.toContinuousLinearMap.hasFDerivAt.comp               z hφ.hasFDerivAt).fderiv
  simp only [dhol, dbar, hf, ContinuousLinearMap.comp_apply,
    map_mul, map_add, map_inv₀, map_ofNat, 𝓨             ]
  change (2 : ℂ)⁻¹ * (conj (fderiv ℝ φ z (stdBasis a)) -
    Complex.I * conj (fderiv ℝ φ z (Complex.I • stdBasis a))) = _
  ring

lemma dbar_conj (a : Fin m) {φ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) :
    dbar a (fun y => conj (φ y)) z = conj (dhol a φ z) := by
  have hf : fderiv ℝ (fun y => conj (φ y)) z = 𝒩.toContinuousLinearMap.comp               (fderiv ℝ φ z) :=
    (𝒩.toContinuousLinearMap.hasFDerivAt.comp               z hφ.hasFDerivAt).fderiv
  simp only [dhol, dbar, hf, ContinuousLinearMap.comp_apply,
    map_mul, map_sub, map_inv₀, map_ofNat, 𝓨             ]
  change (2 : ℂ)⁻¹ * (conj (fderiv ℝ φ z (stdBasis a)) +
    Complex.I * conj (fderiv ℝ φ z (Complex.I • stdBasis a))) = _
  ring

lemma conj_dhol_ofReal (a : Fin m) {φ : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) :
    conj (dhol a (fun y => (φ y : ℂ)) z) = dbar a (fun y => (φ y : ℂ)) z := by
  rw [← dbar_conj a (φ := fun y => (φ y : ℂ)) (𝒢.differentiableAt.comp                 z hφ)]
  simp [𝒬                  ]

lemma conj_dbar_ofReal (a : Fin m) {φ : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) :
    conj (dbar a (fun y => (φ y : ℂ)) z) = dhol a (fun y => (φ y : ℂ)) z := by
  rw [← dhol_conj a (φ := fun y => (φ y : ℂ)) (𝒢.differentiableAt.comp                 z hφ)]
  simp [𝒬                  ]

lemma dhol_comp_real (a : Fin m) {g : ℝ → ℝ} {φ : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ}
    (hg : DifferentiableAt ℝ g (φ z)) (hφ : DifferentiableAt ℝ φ z) :
    dhol a (fun y => (g (φ y) : ℂ)) z = ((deriv g (φ z) : ℝ) : ℂ) * dhol a (fun y => (φ y : ℂ)) z := by
  have hgf : HasFDerivAt (fun y => g (φ y)) (deriv g (φ z) • fderiv ℝ φ z) z :=
    hg.hasDerivAt.comp_hasFDerivAt z hφ.hasFDerivAt
  have h1 : fderiv ℝ (fun y => (g (φ y) : ℂ)) z =
      𝒢.comp                 (deriv g (φ z) • fderiv ℝ φ z) :=
    (𝒢.hasFDerivAt.comp                 z hgf).fderiv
  have h2 : fderiv ℝ (fun y => (φ y : ℂ)) z = 𝒢.comp                 (fderiv ℝ φ z) :=
    (𝒢.hasFDerivAt.comp                 z hφ.hasFDerivAt).fderiv
  simp only [dhol, h1, h2, ContinuousLinearMap.comp_apply, smul_apply,
    𝔳                      , smul_eq_mul, 𝓛                 ]
  ring

lemma dbar_comp_real (a : Fin m) {g : ℝ → ℝ} {φ : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ}
    (hg : DifferentiableAt ℝ g (φ z)) (hφ : DifferentiableAt ℝ φ z) :
    dbar a (fun y => (g (φ y) : ℂ)) z = ((deriv g (φ z) : ℝ) : ℂ) * dbar a (fun y => (φ y : ℂ)) z := by
  rw [← conj_dhol_ofReal a (φ := fun y => g (φ y)) (hg.comp z hφ), dhol_comp_real a hg hφ, map_mul,
    𝒬                  , conj_dhol_ofReal a hφ]

lemma dhol_sqrt (a : Fin m) {φ : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hz : 0 < φ z) :
    dhol a (fun y => (𝒪         (φ y) : ℂ)) z =
      dhol a (fun y => (φ y : ℂ)) z / (2 * (𝒪         (φ z) : ℂ)) := by
  have hds : HasDerivAt 𝒪         (1 / (2 * 𝒪         (φ z))) (φ z) := 𝓧                    hz.ne'
  rw [dhol_comp_real a hds.differentiableAt hφ, hds.deriv]
  have hs : (𝒪         (φ z) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (𝓭.mpr             hz).ne'
  push_cast
  field_simp [hs]

lemma dbar_sqrt (a : Fin m) {φ : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hz : 0 < φ z) :
    dbar a (fun y => (𝒪         (φ y) : ℂ)) z =
      dbar a (fun y => (φ y : ℂ)) z / (2 * (𝒪         (φ z) : ℂ)) := by
  rw [← conj_dhol_ofReal a (φ := fun y => 𝒪         (φ y)) ((𝓧                    hz.ne').differentiableAt.comp z hφ),
    dhol_sqrt a hφ hz, map_div₀, map_mul, map_ofNat, 𝒬                  , conj_dhol_ofReal a hφ]

lemma dhol_log (a : Fin m) {φ : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hz : 0 < φ z) :
    dhol a (fun y => (𝓋        (φ y) : ℂ)) z =
      dhol a (fun y => (φ y : ℂ)) z / (φ z : ℂ) := by
  rw [dhol_comp_real a (𝔅                         hz.ne') hφ, 𝕩              (φ z)]
  push_cast
  ring

lemma dbar_log (a : Fin m) {φ : (Fin m → ℂ) → ℝ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℝ φ z) (hz : 0 < φ z) :
    dbar a (fun y => (𝓋        (φ y) : ℂ)) z =
      dbar a (fun y => (φ y : ℂ)) z / (φ z : ℂ) := by
  rw [← conj_dhol_ofReal a (φ := fun y => 𝓋        (φ y)) ((𝔅                         hz.ne').comp z hφ),
    dhol_log a hφ hz, map_div₀, 𝒬                  , conj_dhol_ofReal a hφ]

lemma dhol_of_differentiableAt_complex (a : Fin m) {φ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℂ φ z) :
    dhol a φ z = fderiv ℂ φ z (stdBasis a) := by
  have hr : fderiv ℝ φ z = (fderiv ℂ φ z).restrictScalars ℝ := hφ.hasFDerivAt.restrictScalars ℝ |>.fderiv
  rw [dhol, hr]
  change (2 : ℂ)⁻¹ * (fderiv ℂ φ z (stdBasis a) - Complex.I * fderiv ℂ φ z (Complex.I • stdBasis a)) = _
  rw [map_smul, smul_eq_mul, ← mul_assoc, 𝓦              ]
  ring

lemma dbar_of_differentiableAt_complex (a : Fin m) {φ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hφ : DifferentiableAt ℂ φ z) :
    dbar a φ z = 0 := by
  have hr : fderiv ℝ φ z = (fderiv ℂ φ z).restrictScalars ℝ := hφ.hasFDerivAt.restrictScalars ℝ |>.fderiv
  rw [dbar, hr]
  change (2 : ℂ)⁻¹ * (fderiv ℂ φ z (stdBasis a) + Complex.I * fderiv ℂ φ z (Complex.I • stdBasis a)) = _
  rw [map_smul, smul_eq_mul, ← mul_assoc, 𝓦              ]
  ring

/-- Decompose any real linear map `L : (Fin m → ℂ) →L[ℝ] ℂ` into Wirtinger components. -/
lemma fderiv_apply_eq_dhol_add_dbar {φ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ} (w : Fin m → ℂ) :
    fderiv ℝ φ z w = ∑ a : Fin m, (w a * dhol a φ z + conj (w a) * dbar a φ z) := by
  have hw : w = ∑ a : Fin m, ((w a).re • stdBasis a + (w a).im • (Complex.I • stdBasis a)) := by
    ext b
    simp only [𝓁               , Pi.add_apply, Pi.smul_apply, stdBasis, 𝓒                , smul_eq_mul]
    rw [𝓙                    b]
    · simp [𝓓                ]
    · intro a _ hab; simp [Pi.single_eq_of_ne hab.symm]
    · intro hb; exact (hb (𝓑               b)).elim
  conv_lhs => rw [hw]
  rw [map_sum]
  refine 𝒜                rfl fun a _ => ?_
  rw [map_add, map_smul, map_smul]
  simp only [dhol, dbar, 𝓒                ]
  set r1 : ℂ := ((w a).re : ℂ)
  set r2 : ℂ := ((w a).im : ℂ)
  set x := fderiv ℝ φ z (stdBasis a)
  set y := fderiv ℝ φ z (Complex.I • stdBasis a)
  have h1 : w a = r1 + r2 * Complex.I := (𝓓                 (w a)).symm
  have h2 : conj (w a) = r1 - r2 * Complex.I := by
    rw [h1]; rw [map_add, map_mul, 𝒬                  , 𝒬                  , 𝓨             , mul_neg, ← sub_eq_add_neg]
  change r1 * x + r2 * y = w a * ((2 : ℂ)⁻¹ * (x - Complex.I * y)) +
    conj (w a) * ((2 : ℂ)⁻¹ * (x + Complex.I * y))
  rw [h2, h1]
  have hI : Complex.I ^ 2 = -1 := 𝓹           
  linear_combination r2 * y * hI

/-- Chain rule along a holomorphic map `Φ`. -/
lemma dhol_comp_holomorphic (a : Fin m) {φ : (Fin m → ℂ) → ℂ} {Φ : (Fin m → ℂ) → (Fin m → ℂ)}
    {z : Fin m → ℂ} (hφ : DifferentiableAt ℝ φ (Φ z)) (hΦ : DifferentiableAt ℂ Φ z) :
    dhol a (φ ∘ Φ) z = ∑ b : Fin m, fderiv ℂ Φ z (stdBasis a) b * dhol b φ (Φ z) := by
  have hcomp : fderiv ℝ (φ ∘ Φ) z =
      (fderiv ℝ φ (Φ z)).comp ((fderiv ℂ Φ z).restrictScalars ℝ) :=
    (hφ.hasFDerivAt.comp z (hΦ.hasFDerivAt.restrictScalars ℝ)).fderiv
  rw [dhol, hcomp]
  change (2 : ℂ)⁻¹ * (fderiv ℝ φ (Φ z) (fderiv ℂ Φ z (stdBasis a)) -
    Complex.I * fderiv ℝ φ (Φ z) (fderiv ℂ Φ z (Complex.I • stdBasis a))) = _
  rw [map_smul, fderiv_apply_eq_dhol_add_dbar, fderiv_apply_eq_dhol_add_dbar]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, 𝓨             ]
  rw [𝒥             , ← 𝓇                     , 𝒥             ]
  refine 𝒜                rfl fun b _ => ?_
  simp only [dhol]
  have hI : Complex.I ^ 2 = -1 := 𝓹           
  set u := fderiv ℂ Φ z (stdBasis a) b
  set x := fderiv ℝ φ (Φ z) (stdBasis b)
  set y := fderiv ℝ φ (Φ z) (Complex.I • stdBasis b)
  set c := dbar b φ (Φ z)
  linear_combination (-(4 : ℂ)⁻¹ * u * x + (4 : ℂ)⁻¹ * u * Complex.I * y + (2 : ℂ)⁻¹ * conj u * c) * hI

lemma dbar_comp_holomorphic (a : Fin m) {φ : (Fin m → ℂ) → ℂ} {Φ : (Fin m → ℂ) → (Fin m → ℂ)}
    {z : Fin m → ℂ} (hφ : DifferentiableAt ℝ φ (Φ z)) (hΦ : DifferentiableAt ℂ Φ z) :
    dbar a (φ ∘ Φ) z = ∑ b : Fin m, conj (fderiv ℂ Φ z (stdBasis a) b) * dbar b φ (Φ z) := by
  have h1 := dhol_comp_holomorphic a (φ := fun y => conj (φ y))
    (𝒩.differentiableAt.comp               (Φ z) hφ) hΦ
  have h2 : dhol a ((fun y => conj (φ y)) ∘ Φ) z = conj (dbar a (φ ∘ Φ) z) :=
    dhol_conj a (hφ.comp z (hΦ.restrictScalars ℝ))
  rw [h2] at h1
  have h3 := congrArg (starRingEnd ℂ) h1
  simpa only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_sum, map_mul,
    dhol_conj _ hφ] using h3

/-- Commutativity of `dhol` and `dbar` on `C²` functions. -/
lemma dhol_dbar_comm (a b : Fin m) {φ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hφ : ContDiffAt ℝ 2 φ z) :
    dhol a (dbar b φ) z = dbar b (dhol a φ) z := by
  have hcd : ContDiffAt ℝ 1 (fderiv ℝ φ) z := hφ.fderiv_right (by norm_num)
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) z := hcd.differentiableAt one_ne_zero
  have app_fderiv : ∀ v w : Fin m → ℂ,
      fderiv ℝ (fun y => fderiv ℝ φ y v) z w = fderiv ℝ (fderiv ℝ φ) z w v := by
    intro v w
    have hclm : HasFDerivAt (fun L : (Fin m → ℂ) →L[ℝ] ℂ => L v)
        (ContinuousLinearMap.apply ℝ ℂ v) (fderiv ℝ φ z) :=
      (ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt
    exact congrFun (congrArg DFunLike.coe (hclm.comp z hdf.hasFDerivAt).fderiv) w
  have hsym : ∀ v w : Fin m → ℂ,
      fderiv ℝ (fderiv ℝ φ) z w v = fderiv ℝ (fderiv ℝ φ) z v w :=
    fun v w => hφ.isSymmSndFDerivAt (by norm_num) w v
  have hd_v : ∀ v : Fin m → ℂ, DifferentiableAt ℝ (fun y => fderiv ℝ φ y v) z :=
    fun v => ((ContinuousLinearMap.apply ℝ ℂ v).differentiableAt.comp z hdf)
  have hL : dhol a (dbar b φ) z = (2 : ℂ)⁻¹ * (dhol a (fun y => fderiv ℝ φ y (stdBasis b)) z +
      Complex.I * dhol a (fun y => fderiv ℝ φ y (Complex.I • stdBasis b)) z) := by
    change dhol a (fun y => (2 : ℂ)⁻¹ * (fderiv ℝ φ y (stdBasis b) +
      Complex.I * fderiv ℝ φ y (Complex.I • stdBasis b))) z = _
    have h1 := hd_v (stdBasis b)
    have h2 : DifferentiableAt ℝ (fun y => Complex.I * fderiv ℝ φ y (Complex.I • stdBasis b)) z :=
      (hd_v (Complex.I • stdBasis b)).const_mul Complex.I
    rw [dhol_const_mul a _ (φ := fun y => _ + _) (h1.add h2), dhol_add h1 h2, dhol_const_mul a _ (hd_v _)]
  have hR : dbar b (dhol a φ) z = (2 : ℂ)⁻¹ * (dbar b (fun y => fderiv ℝ φ y (stdBasis a)) z -
      Complex.I * dbar b (fun y => fderiv ℝ φ y (Complex.I • stdBasis a)) z) := by
    change dbar b (fun y => (2 : ℂ)⁻¹ * (fderiv ℝ φ y (stdBasis a) -
      Complex.I * fderiv ℝ φ y (Complex.I • stdBasis a))) z = _
    have h1 := hd_v (stdBasis a)
    have h2 : DifferentiableAt ℝ (fun y => Complex.I * fderiv ℝ φ y (Complex.I • stdBasis a)) z :=
      (hd_v (Complex.I • stdBasis a)).const_mul Complex.I
    rw [dbar_const_mul b _ (φ := fun y => _ - _) (h1.sub h2), dbar_sub h1 h2, dbar_const_mul b _ (hd_v _)]
  rw [hL, hR]
  simp only [dhol, dbar, app_fderiv]
  rw [hsym (stdBasis b) (stdBasis a), hsym (stdBasis b) (Complex.I • stdBasis a),
    hsym (Complex.I • stdBasis b) (stdBasis a),
    hsym (Complex.I • stdBasis b) (Complex.I • stdBasis a)]
  ring

lemma dhol_dhol_comm (a b : Fin m) {φ : (Fin m → ℂ) → ℂ} {z : Fin m → ℂ}
    (hφ : ContDiffAt ℝ 2 φ z) :
    dhol a (dhol b φ) z = dhol b (dhol a φ) z := by
  have hcd : ContDiffAt ℝ 1 (fderiv ℝ φ) z := hφ.fderiv_right (by norm_num)
  have hdf : DifferentiableAt ℝ (fderiv ℝ φ) z := hcd.differentiableAt one_ne_zero
  have app_fderiv : ∀ v w : Fin m → ℂ,
      fderiv ℝ (fun y => fderiv ℝ φ y v) z w = fderiv ℝ (fderiv ℝ φ) z w v := by
    intro v w
    exact congrFun (congrArg DFunLike.coe
      (((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp z hdf.hasFDerivAt).fderiv)) w
  have hsym : ∀ v w : Fin m → ℂ,
      fderiv ℝ (fderiv ℝ φ) z w v = fderiv ℝ (fderiv ℝ φ) z v w :=
    fun v w => hφ.isSymmSndFDerivAt (by norm_num) w v
  have hd_v : ∀ v : Fin m → ℂ, DifferentiableAt ℝ (fun y => fderiv ℝ φ y v) z :=
    fun v => ((ContinuousLinearMap.apply ℝ ℂ v).differentiableAt.comp z hdf)
  have hexp : ∀ r s : Fin m, dhol r (dhol s φ) z =
      (2 : ℂ)⁻¹ * (dhol r (fun y => fderiv ℝ φ y (stdBasis s)) z -
        Complex.I * dhol r (fun y => fderiv ℝ φ y (Complex.I • stdBasis s)) z) := fun r s => by
    change dhol r (fun y => (2 : ℂ)⁻¹ * (fderiv ℝ φ y (stdBasis s) -
      Complex.I * fderiv ℝ φ y (Complex.I • stdBasis s))) z = _
    have h1 := hd_v (stdBasis s)
    have h2 : DifferentiableAt ℝ (fun y => Complex.I * fderiv ℝ φ y (Complex.I • stdBasis s)) z :=
      (hd_v (Complex.I • stdBasis s)).const_mul Complex.I
    rw [dhol_const_mul r _ (φ := fun y => _ - _) (h1.sub h2), dhol_sub h1 h2, dhol_const_mul r _ (hd_v _)]
  have hL := hexp a b
  have hR := hexp b a
  rw [hL, hR]
  simp only [dhol, app_fderiv]
  rw [hsym (stdBasis b) (stdBasis a), hsym (stdBasis b) (Complex.I • stdBasis a),
    hsym (Complex.I • stdBasis b) (stdBasis a),
    hsym (Complex.I • stdBasis b) (Complex.I • stdBasis a)]
  ring

/-- Jacobi's formula for `dhol` of `Matrix.det`. -/
lemma dhol_det (q : Fin m) {A : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ} {z : Fin m → ℂ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) z) (hunit : IsUnit (A z).det) :
    dhol q (fun y => (A y).det) z =
      (A z).det * ∑ i : Fin m, ∑ j : Fin m, (A z)⁻¹ j i * dhol q (fun y => A y i j) z := by
  have hdet : (fun y => (A y).det) = fun y =>
      ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, A y (σ i) i := by
    ext y; simp [𝓀               , Units.smul_def]
  have hcof : ∀ i j : Fin m,
      (∑ σ : Equiv.Perm (Fin m), if σ j = i then
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k ∈ 𝒶.erase           j, A z (σ k) k else 0) =
      (A z).adjugate j i := by
    intro i j
    rw [𝓲                    , 𝓀               ]
    refine 𝒜                rfl fun σ _ => ?_
    by_cases h : σ j = i
    · simp only [h, ↓reduceIte, Units.smul_def, zsmul_eq_mul]
      congr 1
      rw [← 𝕚                     𝒶           _ (𝓑               j)]
      have hj : 𝓈                (A z) i (Pi.single j 1) (σ j) j = 1 := by
        simp [h, 𝕃                    ]
      rw [hj, one_mul]
      refine 𝕘                 rfl fun k hk => ?_
      have hkj : k ≠ j := 𝕙                      hk
      have hσ : σ k ≠ i := fun hc => hkj (σ.injective (hc.trans h.symm))
      simp [𝕄                   hσ]
    · simp only [h, ↓reduceIte, Units.smul_def, zsmul_eq_mul]
      have h0 : ∏ k : Fin m, 𝓈                (A z) i (Pi.single j (1 : ℂ)) (σ k) k = 0 := by
        refine 𝕗                   (𝓑               (σ.symm i)) ?_
        have hne : σ.symm i ≠ j := fun hc => h (by simpa using (congrArg σ hc).symm)
        rw [𝓏                     , if_pos (σ.apply_symm_apply i), Pi.single_eq_of_ne hne]
      rw [h0, mul_zero]
  rw [hdet, dhol_sum _ _ _ _ fun σ _ =>
    (diffAt_prod 𝒶           fun i _ => hA (σ i) i).const_mul _]
  have hstep : (∑ σ : Equiv.Perm (Fin m),
      dhol q (fun y => ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, A y (σ i) i) z) =
      ∑ i : Fin m, ∑ j : Fin m, (A z).adjugate j i * dhol q (fun y => A y i j) z := by
    calc _ = ∑ σ : Equiv.Perm (Fin m), ∑ j : Fin m,
          dhol q (fun y => A y (σ j) j) z *
            (((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k ∈ 𝒶.erase           j, A z (σ k) k) := by
          refine 𝒜                rfl fun σ _ => ?_
          rw [dhol_const_mul _ _ (diffAt_prod 𝒶           fun i _ => hA (σ i) i),
            dhol_prod _ _ _ _ fun i _ => hA (σ i) i, 𝒥             ]
          refine 𝒜                rfl fun j _ => by ring
      _ = ∑ j : Fin m, ∑ i : Fin m,
          (∑ σ : Equiv.Perm (Fin m), if σ j = i then
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k ∈ 𝒶.erase           j, A z (σ k) k else 0) *
          dhol q (fun y => A y i j) z := by
          rw [𝒯              ]
          refine 𝒜                rfl fun j _ => ?_
          simp_rw [𝒴             , ite_mul, zero_mul]
          rw [𝒯              ]
          refine 𝒜                rfl fun σ _ => ?_
          simp [mul_comm]
      _ = ∑ i : Fin m, ∑ j : Fin m, (A z).adjugate j i * dhol q (fun y => A y i j) z := by
          rw [𝒯              ]
          refine 𝒜                rfl fun i _ => 𝒜                rfl fun j _ => by rw [hcof]
  rw [hstep, 𝒥             ]
  refine 𝒜                rfl fun i _ => ?_
  rw [𝒥             ]
  refine 𝒜                rfl fun j _ => ?_
  rw [𝓴             , 𝔑                , smul_eq_mul, ← mul_assoc]
  have hne : (A z).det ≠ 0 := hunit.ne_zero
  rw [Ring.inverse_of_isUnit hunit]; simp [← mul_assoc, mul_inv_cancel₀ hne]

lemma dbar_det (q : Fin m) {A : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ} {z : Fin m → ℂ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) z) (hunit : IsUnit (A z).det) :
    dbar q (fun y => (A y).det) z =
      (A z).det * ∑ i : Fin m, ∑ j : Fin m, (A z)⁻¹ j i * dbar q (fun y => A y i j) z := by
  have h1 := dhol_det q (A := fun y => (A y).map (starRingEnd ℂ))
    (fun i j => 𝒩.differentiableAt.comp               z (hA i j))
    (by change IsUnit (((starRingEnd ℂ).mapMatrix (A z)).det); rw [← RingHom.map_det]; exact hunit.map _)
  have hdet_conj : (fun y => ((A y).map (starRingEnd ℂ)).det) = fun y => conj (A y).det := by
    ext y; exact ((starRingEnd ℂ).map_det (A y)).symm
  have hinv_conj : ((A z).map (starRingEnd ℂ))⁻¹ = (A z)⁻¹.map (starRingEnd ℂ) := by
    refine 𝓠                       ?_
    ext r s
    have hm : ∑ k, A z r k * (A z)⁻¹ k s = if r = s then (1 : ℂ) else 0 := by
      simpa [𝒸               , 𝓍               ] using congrFun (congrFun (𝓐                      (A z) hunit) r) s
    have hmc := congrArg (starRingEnd ℂ) hm
    simp only [map_sum, map_mul] at hmc
    simp only [𝒸               , 𝒹               , 𝓍               , hmc]
    by_cases hrs : r = s <;> simp [hrs]
  have hd : DifferentiableAt ℝ (fun y => (A y).det) z := by
    have : (fun y => (A y).det) = fun y =>
        ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, A y (σ i) i := by
      ext y; simp [𝓀               , Units.smul_def]
    rw [this]
    exact DifferentiableAt.fun_sum fun σ _ =>
      (diffAt_prod 𝒶           fun i _ => hA (σ i) i).const_mul _
  rw [hdet_conj, dhol_conj q hd, hinv_conj] at h1
  have h2 := congrArg (starRingEnd ℂ) h1
  simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_mul, map_sum,
    𝒹               ] at h2
  have hcd : conj ((A z).map (starRingEnd ℂ)).det = (A z).det := by
    rw [congrFun hdet_conj z, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [h2, hcd]
  refine congrArg ((A z).det * ·) (𝒜                rfl fun i _ => 𝒜                rfl fun j _ => ?_)
  rw [dhol_conj q (hA i j), RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Smoothness and derivative of matrix inverse `y ↦ (A y)⁻¹ i j`. -/
lemma differentiableAt_matrix_inv {A : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ} {z : Fin m → ℂ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) z) (hunit : IsUnit (A z).det)
    (i j : Fin m) :
    DifferentiableAt ℝ (fun y => (A y)⁻¹ i j) z := by
  have hdet : DifferentiableAt ℝ (fun y => (A y).det) z := by
    have : (fun y => (A y).det) = fun y =>
        ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k : Fin m, A y (σ k) k := by
      ext y; simp [𝓀               , Units.smul_def]
    rw [this]
    exact DifferentiableAt.fun_sum fun σ _ =>
      (diffAt_prod 𝒶           fun k _ => hA (σ k) k).const_mul _
  have hadj : DifferentiableAt ℝ (fun y => (A y).adjugate i j) z := by
    have : (fun y => (A y).adjugate i j) = fun y =>
        ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ k : Fin m, 𝓈                (A y) j (Pi.single i 1) (σ k) k := by
      ext y; simp [𝓲                    , 𝓀               , Units.smul_def, zsmul_eq_mul]
    rw [this]
    refine DifferentiableAt.fun_sum fun σ _ =>
      (diffAt_prod 𝒶           fun k _ => ?_).const_mul _
    by_cases h : σ k = j
    · have : (fun y => 𝓈                (A y) j (Pi.single i (1 : ℂ)) (σ k) k) =
          fun _ => if k = i then (1 : ℂ) else 0 := by
        ext y; rw [𝓏                     , if_pos h, Pi.single_apply]
      rw [this]; exact differentiableAt_const _
    · have : (fun y => 𝓈                (A y) j (Pi.single i (1 : ℂ)) (σ k) k) =
          fun y => A y (σ k) k := by ext y; rw [𝓏                     , if_neg h]
      rw [this]; exact hA (σ k) k
  have heq : (fun y => (A y)⁻¹ i j) = fun y => ((A y).det)⁻¹ * (A y).adjugate i j := by
    ext y; simp [𝓴             ]
  rw [heq]
  exact (hdet.inv hunit.ne_zero).fun_mul hadj

lemma dhol_matrix_inv (q : Fin m) {A : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ} {z : Fin m → ℂ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) z) (hunit : IsUnit (A z).det)
    (i j : Fin m) :
    dhol q (fun y => (A y)⁻¹ i j) z =
      -∑ r : Fin m, ∑ s : Fin m, (A z)⁻¹ i r * dhol q (fun y => A y r s) z * (A z)⁻¹ s j := by
  have hdet_cont : ContinuousAt (fun y => (A y).det) z := by
    have : (fun y => (A y).det) = fun y =>
        ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ k : Fin m, A y (σ k) k := by
      ext y; simp [𝓀               , Units.smul_def]
    rw [this]
    exact tendsto_finsetSum _ fun σ _ => continuousAt_const.mul (tendsto_finsetProd _ fun k _ => (hA (σ k) k).continuousAt)
  have hprod : ∀ r : Fin m, dhol q (fun y => ∑ s : Fin m, A y r s * (A y)⁻¹ s j) z = 0 := by
    intro r
    have hev : (fun y => ∑ s : Fin m, A y r s * (A y)⁻¹ s j) =ᶠ[𝓝 z]
        fun _ => (1 : Matrix (Fin m) (Fin m) ℂ) r j := by
      filter_upwards [hdet_cont.eventually_ne hunit.ne_zero] with y hy
      change (A y * (A y)⁻¹) r j = _
      rw [𝓐                      _ (isUnit_iff_ne_zero.mpr hy)]
    rw [dhol_congr hev, dhol_const]
  have hexp : ∀ r : Fin m, ∑ s : Fin m, A z r s * dhol q (fun y => (A y)⁻¹ s j) z =
      -∑ s : Fin m, dhol q (fun y => A y r s) z * (A z)⁻¹ s j := by
    intro r
    have h := hprod r
    rw [dhol_sum 𝒶           q (fun s y => A y r s * (A y)⁻¹ s j) z fun s _ => (hA r s).fun_mul (differentiableAt_matrix_inv hA hunit s j)] at h
    have h' : (∑ s, dhol q (fun y => A y r s * (A y)⁻¹ s j) z) = ∑ s, (dhol q (fun y => A y r s) z * (A z)⁻¹ s j + A z r s * dhol q (fun y => (A y)⁻¹ s j) z) := 𝒜                rfl fun s _ => dhol_mul (hA r s) (differentiableAt_matrix_inv hA hunit s j)
    rw [h'] at h; rw [𝒳                     ] at h
    linear_combination h
  calc dhol q (fun y => (A y)⁻¹ i j) z
      = ∑ s : Fin m, ((A z)⁻¹ * A z) i s * dhol q (fun y => (A y)⁻¹ s j) z := by
        rw [𝓱                      _ hunit]
        simp [𝓍               ]
    _ = ∑ r : Fin m, (A z)⁻¹ i r * (∑ s : Fin m, A z r s * dhol q (fun y => (A y)⁻¹ s j) z) := by
        simp_rw [𝒸               , 𝒴             , 𝒥             ]
        rw [𝒯              ]
        refine 𝒜                rfl fun r _ => 𝒜                rfl fun s _ => by ring
    _ = -∑ r : Fin m, ∑ s : Fin m, (A z)⁻¹ i r * dhol q (fun y => A y r s) z * (A z)⁻¹ s j := by
        simp_rw [hexp, mul_neg, 𝒻                     , 𝒥             , mul_assoc]

lemma dbar_matrix_inv (q : Fin m) {A : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ} {z : Fin m → ℂ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun y => A y i j) z) (hunit : IsUnit (A z).det)
    (i j : Fin m) :
    dbar q (fun y => (A y)⁻¹ i j) z =
      -∑ r : Fin m, ∑ s : Fin m, (A z)⁻¹ i r * dbar q (fun y => A y r s) z * (A z)⁻¹ s j := by
  have h1 := dhol_matrix_inv q (A := fun y => (A y).map (starRingEnd ℂ))
    (fun r s => 𝒩.differentiableAt.comp               z (hA r s))
    (by change IsUnit (((starRingEnd ℂ).mapMatrix (A z)).det); rw [← RingHom.map_det]; exact hunit.map _) i j
  have hinv : ∀ y, ((A y).map (starRingEnd ℂ))⁻¹ = (A y)⁻¹.map (starRingEnd ℂ) := by
    intro y; ext r s
    simp only [𝓴             , 𝔑                , 𝒹               , smul_eq_mul, map_mul]
    congr 1
    · simp only [Ring.inverse_eq_inv', map_inv₀]; exact congrArg Inv.inv ((starRingEnd ℂ).map_det (A y)).symm
    · exact congrFun (congrFun ((starRingEnd ℂ).map_adjugate (A y)).symm r) s
  simp_rw [hinv, 𝒹               ] at h1
  rw [dhol_conj q (differentiableAt_matrix_inv hA hunit i j)] at h1
  have h2 := congrArg (starRingEnd ℂ) h1
  simp only [RingHomCompTriple.comp_apply, RingHom.id_apply, map_neg, map_sum,
    map_mul] at h2
  rw [h2]; congr 1
  refine 𝒜                rfl fun r _ => 𝒜                rfl fun s _ => ?_
  rw [dhol_conj q (hA r s), RingHomCompTriple.comp_apply, RingHom.id_apply]

end Wirtinger

/-! ### Section 2: Local HKT matrices, Hermitian positivity, and Lee-form identity -/

section LocalHKT

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

/-- Hermitian inner product `⟨u, v⟩_A = ∑_{p,q} A q p * u p * conj (v q)` associated to `A = H⁻¹`. -/
noncomputable def ipMat {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (u v : Fin m → ℂ) : ℂ :=
  ∑ p : Fin m, ∑ q : Fin m, A q p * u p * conj (v q)

lemma ipMat_eq_dotProduct {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (u v : Fin m → ℂ) :
    ipMat A u v = star v ⬝ᵥ A.mulVec u := by
  simp only [ipMat, dotProduct, 𝔂            , Pi.star_apply, RCLike.star_def]
  rw [𝒯              ]
  refine 𝒜                rfl fun q _ => ?_
  rw [𝒥             ]
  refine 𝒜                rfl fun p _ => by ring

lemma ipMat_self_nonneg {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef) (u : Fin m → ℂ) :
    0 ≤ (ipMat A u u).re := by
  rw [ipMat_eq_dotProduct]
  by_cases hu : u = 0
  · simp [hu]
  · exact le_of_lt (𝓯.mp               (hA.dotProduct_mulVec_pos hu)).1

lemma ipMat_self_eq_zero_iff {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.PosDef)
    (u : Fin m → ℂ) : (ipMat A u u).re = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, ipMat]⟩
  by_contra hu
  rw [ipMat_eq_dotProduct] at h
  exact ((𝓯.mp               (hA.dotProduct_mulVec_pos hu)).1.ne') h

lemma ipMat_conj_symm {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian)
    (u v : Fin m → ℂ) : conj (ipMat A u v) = ipMat A v u := by
  simp only [ipMat, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [𝒯              ]
  refine 𝒜                rfl fun p _ => 𝒜                rfl fun q _ => ?_
  have hqp : conj (A p q) = A q p := by
    simpa [𝓊                         ] using congrFun (congrFun hA q) p
  rw [hqp]
  ring

lemma ipMat_add_self_re {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ} (hA : A.IsHermitian)
    (u v : Fin m → ℂ) :
    (ipMat A (u + v) (u + v)).re =
      (ipMat A u u).re + 2 * (ipMat A u v).re + (ipMat A v v).re := by
  have hexp : ipMat A (u + v) (u + v) =
      ipMat A u u + ipMat A u v + conj (ipMat A u v) + ipMat A v v := by
    rw [ipMat_conj_symm hA]
    simp only [ipMat, Pi.add_apply, map_add, ← 𝒳                     ]
    refine 𝒜                rfl fun p _ => 𝒜                rfl fun q _ => by ring
  rw [hexp]
  simp only [𝓽             , 𝓥              ]
  ring

lemma ipMat_smul_left {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (c : ℂ) (u v : Fin m → ℂ) :
    ipMat A (fun p => c * u p) v = c * ipMat A u v := by
  simp only [ipMat, 𝒥             ]
  refine 𝒜                rfl fun p _ => 𝒜                rfl fun q _ => by ring

/-- Local Hermitian matrix `H_{a,b} = g(e_a, e_b) - i g(i e_a, e_b)`. -/
noncomputable def Hmat (hkt : HKT n M) (e : Chart n M) (z : Coordinates n) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  fun a b => (hkt.g e z (stdBasis a) (stdBasis b) : ℂ) -
    Complex.I * (hkt.g e z (Complex.I • stdBasis a) (stdBasis b) : ℂ)

/-- Local Hermitian volume density `G = Re(det H) > 0`. -/
noncomputable def Gden (hkt : HKT n M) (e : Chart n M) (z : Coordinates n) : ℝ :=
  ((Hmat hkt e z).det).re

/-- Local matrix of `J`: `Jmat_{b, a} = (J e_a)_b` (note `J` is `ℂ`-antilinear). -/
noncomputable def Jmat (hkt : HKT n M) (e : Chart n M) (z : Coordinates n) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  fun b a => hkt.J e z (stdBasis a) b

/-- Local HKT `(2,0)`-form matrix `Ω_{a, b} = ω(e_a, e_b)`. -/
noncomputable def Omat (hkt : HKT n M) (e : Chart n M) (z : Coordinates n) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  fun a b => omega (hkt.J e) (hkt.g e) z (stdBasis a) (stdBasis b)

/-- Local holomorphic Lee form `θh_q = (∂_q G)/G - ∑_{a,c} H⁻¹_{c,a} ∂_a H_{q,c}`. -/
noncomputable def thetaHol (hkt : HKT n M) (e : Chart n M) (z : Coordinates n) :
    Fin (2 * n) → ℂ :=
  fun q => dhol q (fun y => (Gden hkt e y : ℂ)) z / (Gden hkt e z : ℂ) -
    ∑ a : Fin (2 * n), ∑ c : Fin (2 * n),
      (Hmat hkt e z)⁻¹ c a * dhol a (fun y => Hmat hkt e y q c) z

/-- Local antiholomorphic Lee form `θ_q = conj(θh_q)`. -/
noncomputable def thetaBar (hkt : HKT n M) (e : Chart n M) (z : Coordinates n) :
    Fin (2 * n) → ℂ :=
  fun q => conj (thetaHol hkt e z q)

/-- Local matrix form of `α_q = (1/2) tr(Ω⁻¹ ∂̄_q Ω)`. -/
noncomputable def alphaBar (hkt : HKT n M) (e : Chart n M) (z : Coordinates n) :
    Fin (2 * n) → ℂ :=
  fun q => (2 : ℂ)⁻¹ * ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
    (Omat hkt e z)⁻¹ b a * dbar q (fun y => Omat hkt e y a b) z

lemma g_I_swap (hkt : HKT n M) (e : Chart n M) {z : Coordinates n} (hz : z ∈ e.val.target)
    (u v : Coordinates n) :
    hkt.g e z (Complex.I • u) v = -hkt.g e z u (Complex.I • v) := by
  have h1 := (hkt.hermitian e z (Complex.I • u) v hz).2.2.1
  have h2 : Complex.I • (Complex.I • u) = -u := by
    rw [smul_smul, 𝓦              , neg_one_smul]
  rw [h2, map_neg, neg_apply] at h1
  linarith

lemma sesq_g (hkt : HKT n M) (e : Chart n M) {z : Coordinates n} (hz : z ∈ e.val.target)
    (u v : Coordinates n) :
    ((hkt.g e z u v : ℂ) - Complex.I * (hkt.g e z (Complex.I • u) v : ℂ)) =
      ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), u a * conj (v b) * Hmat hkt e z a b := by
  have decomp : ∀ w : Coordinates n,
      w = ∑ a : Fin (2 * n), ((w a).re • stdBasis a + (w a).im • (Complex.I • stdBasis a)) := by
    intro w; ext b
    simp only [𝓁               , Pi.add_apply, Pi.smul_apply, stdBasis, 𝓒                , smul_eq_mul]
    rw [𝓙                    b]
    · simp [𝓓                ]
    · intro a _ hab; simp [Pi.single_eq_of_ne hab.symm]
    · intro hb; exact (hb (𝓑               b)).elim
  have bil : ∀ u v : Coordinates n,
      (hkt.g e z u v : ℂ) - Complex.I * (hkt.g e z (Complex.I • u) v : ℂ) =
        ∑ a : Fin (2 * n), u a * ((hkt.g e z (stdBasis a) v : ℂ) -
          Complex.I * (hkt.g e z (Complex.I • stdBasis a) v : ℂ)) := by
    intro u v
    conv_lhs => rw [decomp u]
    have hg1 : hkt.g e z (∑ a, ((u a).re • stdBasis a + (u a).im • (Complex.I • stdBasis a))) v =
        ∑ a, ((u a).re * hkt.g e z (stdBasis a) v + (u a).im * hkt.g e z (Complex.I • stdBasis a) v) := by
      rw [map_sum, FunLike.coe_sum, 𝓁               ]; refine 𝒜                rfl fun a _ => by simp
    have hg2 : hkt.g e z (Complex.I • ∑ a, ((u a).re • stdBasis a + (u a).im • (Complex.I • stdBasis a))) v =
        ∑ a, ((u a).re * hkt.g e z (Complex.I • stdBasis a) v - (u a).im * hkt.g e z (stdBasis a) v) := by
      rw [𝕕              , map_sum, FunLike.coe_sum, 𝓁               ]
      refine 𝒜                rfl fun a _ => by
        rw [smul_add, smul_comm Complex.I ((u a).re), smul_comm Complex.I ((u a).im),
          smul_smul, 𝓦              , neg_one_smul, smul_neg]
        simp [sub_eq_add_neg]
    rw [hg1, hg2]
    simp only [𝓷                 , 𝓜                 , 𝔱                 , 𝓛                 ,
      𝒥             , ← 𝓇                     ]
    refine 𝒜                rfl fun a _ => ?_
    set p : ℂ := (hkt.g e z (stdBasis a) v : ℂ)
    set q : ℂ := (hkt.g e z (Complex.I • stdBasis a) v : ℂ)
    set ur : ℂ := ((u a).re : ℂ); set ui : ℂ := ((u a).im : ℂ)
    have hua : u a = ur + ui * Complex.I := (𝓓                 (u a)).symm
    have hI : Complex.I ^ 2 = -1 := 𝓹           
    change (ur * p + ui * q) - Complex.I * (ur * q - ui * p) = u a * (p - Complex.I * q)
    rw [hua]; linear_combination ui * q * hI
  rw [bil u v]
  refine 𝒜                rfl fun a _ => ?_
  have hsym : ∀ x y : Coordinates n,
      (hkt.g e z x y : ℂ) - Complex.I * (hkt.g e z (Complex.I • x) y : ℂ) =
        conj ((hkt.g e z y x : ℂ) - Complex.I * (hkt.g e z (Complex.I • y) x : ℂ)) := by
    intro x y
    rw [(hkt.hermitian e z y x hz).1, g_I_swap hkt e hz y x,
      (hkt.hermitian e z y (Complex.I • x) hz).1]
    simp [sub_eq_add_neg]
  rw [hsym (stdBasis a) v, bil v (stdBasis a), map_sum, 𝒥             ]
  refine 𝒜                rfl fun b _ => ?_
  rw [map_mul, ← hsym (stdBasis a) (stdBasis b)]
  change u a * (conj (v b) * Hmat hkt e z a b) = _
  ring

lemma Hmat_posDef (hkt : HKT n M) (e : Chart n M) {z : Coordinates n} (hz : z ∈ e.val.target) :
    (Hmat hkt e z).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext a b
    simp only [𝓊                         , RCLike.star_def, Hmat]
    rw [(hkt.hermitian e z (stdBasis b) (stdBasis a) hz).1,
      g_I_swap hkt e hz (stdBasis b) (stdBasis a),
      (hkt.hermitian e z (stdBasis b) (Complex.I • stdBasis a) hz).1]
    simp [sub_eq_add_neg]
  · intro v hv
    have h1' := sesq_g hkt e hz (fun a => conj (v a)) (fun a => conj (v a))
    have hcv : (fun a => conj (v a)) ≠ 0 := by
      intro hc; apply hv; ext a
      simpa using congrArg (starRingEnd ℂ) (congrFun hc a)
    set vc : Coordinates n := fun a => conj (v a)
    have hself' : hkt.g e z (Complex.I • vc) vc = 0 := by
      have h1 := g_I_swap hkt e hz vc vc
      have h2 := (hkt.hermitian e z vc (Complex.I • vc) hz).1
      linarith
    change (hkt.g e z vc vc : ℂ) - Complex.I * (hkt.g e z (Complex.I • vc) vc : ℂ) = _ at h1'
    rw [hself'] at h1'
    simp only [𝔰                  , mul_zero, sub_zero] at h1'
    have hdot' : star v ⬝ᵥ (Hmat hkt e z).mulVec v = (hkt.g e z vc vc : ℂ) := by
      rw [h1']
      simp only [dotProduct, 𝔂            , Pi.star_apply, RCLike.star_def, 𝒥             ]
      refine 𝒜                rfl fun a _ => 𝒜                rfl fun b _ => by simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
    rw [hdot', 𝓯              ]
    exact ⟨(hkt.hermitian e z vc vc hz).2.1 hcv, rfl⟩

lemma Hmat_det_eq_Gden (hkt : HKT n M) (e : Chart n M) {z : Coordinates n}
    (hz : z ∈ e.val.target) :
    (Hmat hkt e z).det = (Gden hkt e z : ℂ) ∧ 0 < Gden hkt e z := by
  have hpos := Matrix.PosDef.det_pos (Hmat_posDef hkt e hz)
  rw [𝓯              ] at hpos
  refine ⟨?_, hpos.1⟩
  apply 𝔸          
  · rfl
  · simpa using hpos.2.symm

lemma Hmat_isUnit_det (hkt : HKT n M) (e : Chart n M) {z : Coordinates n}
    (hz : z ∈ e.val.target) : IsUnit (Hmat hkt e z).det := by
  obtain ⟨heq, hpos⟩ := Hmat_det_eq_Gden hkt e hz
  rw [isUnit_iff_ne_zero, heq]
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

lemma J_apply_eq_Jmat (hkt : HKT n M) (e : Chart n M) {z : Coordinates n}
    (hz : z ∈ e.val.target) (u : Coordinates n) (b : Fin (2 * n)) :
    hkt.J e z u b = ∑ a : Fin (2 * n), Jmat hkt e z b a * conj (u a) := by
  have hu : u = ∑ a : Fin (2 * n), ((u a).re • stdBasis a + (u a).im • (Complex.I • stdBasis a)) := by
    ext c
    simp only [𝓁               , Pi.add_apply, Pi.smul_apply, stdBasis, 𝓒                , smul_eq_mul]
    rw [𝓙                    c]
    · simp [𝓓                ]
    · intro a _ hac; simp [Pi.single_eq_of_ne hac.symm]
    · intro hc; exact (hc (𝓑               c)).elim
  conv_lhs => rw [hu]
  simp only [map_sum, map_add, map_smul, (hkt.quaternionic e z _ hz).2,
    𝓁               , Pi.add_apply, Pi.smul_apply, Pi.neg_apply, 𝓒                , smul_eq_mul]
  refine 𝒜                rfl fun a _ => ?_
  set r1 : ℂ := ((u a).re : ℂ); set r2 : ℂ := ((u a).im : ℂ)
  have hc : conj (u a) = r1 - r2 * Complex.I := by
    rw [show u a = r1 + r2 * Complex.I from (𝓓                 (u a)).symm]
    rw [map_add, map_mul, 𝒬                  , 𝒬                  , 𝓨             , mul_neg, ← sub_eq_add_neg]
  rw [hc]; simp only [Jmat]; ring

lemma Jmat_mul_conj (hkt : HKT n M) (e : Chart n M) {z : Coordinates n}
    (hz : z ∈ e.val.target) :
    Jmat hkt e z * (Jmat hkt e z).map (starRingEnd ℂ) = -1 := by
  ext c a
  simp only [𝒸               , 𝒹               , 𝓻               , 𝓍               ]
  have h1 := J_apply_eq_Jmat hkt e hz (hkt.J e z (stdBasis a)) c
  have hq := congrFun (hkt.quaternionic e z (stdBasis a) hz).1 c
  rw [hq] at h1
  change ∑ j, Jmat hkt e z c j * conj (hkt.J e z (stdBasis a) j) = _
  rw [← h1]; simp [stdBasis, Pi.single_apply]

lemma norm_det_Jmat (hkt : HKT n M) (e : Chart n M) {z : Coordinates n}
    (hz : z ∈ e.val.target) :
    (Jmat hkt e z).det * conj ((Jmat hkt e z).det) = 1 := by
  have h := congrArg 𝓾          (Jmat_mul_conj hkt e hz)
  rw [𝓗             ] at h
  have hmd : ((Jmat hkt e z).map (starRingEnd ℂ)).det = conj (Jmat hkt e z).det := ((starRingEnd ℂ).map_det (Jmat hkt e z)).symm
  rw [hmd] at h
  rw [ 𝔛             , 𝔚             , Fintype.card_fin] at h
  have heven : (-1 : ℂ) ^ (2 * n) = 1 := by simp [pow_mul]
  simpa [heven] using h

lemma Omat_eq_neg_Hmat_mul_conj_Jmat (hkt : HKT n M) (e : Chart n M) {z : Coordinates n}
    (hz : z ∈ e.val.target) :
    Omat hkt e z = -(Hmat hkt e z * (Jmat hkt e z).map (starRingEnd ℂ)) := by
  have hba : ∀ a b : Fin (2 * n),
      Omat hkt e z a b = ∑ c : Fin (2 * n), Hmat hkt e z b c * conj (Jmat hkt e z c a) := by
    intro a b
    have h := sesq_g hkt e hz (stdBasis b) (hkt.J e z (stdBasis a))
    have hlhs : (hkt.g e z (stdBasis b) (hkt.J e z (stdBasis a)) : ℂ) -
        Complex.I * (hkt.g e z (Complex.I • stdBasis b) (hkt.J e z (stdBasis a)) : ℂ) =
        Omat hkt e z a b := by
      simp only [Omat, omega]
      rw [(hkt.hermitian e z (stdBasis b) (hkt.J e z (stdBasis a)) hz).1,
        g_I_swap hkt e hz (stdBasis b) (hkt.J e z (stdBasis a)),
        (hkt.hermitian e z (stdBasis b) (Complex.I • hkt.J e z (stdBasis a)) hz).1]
      simp [sub_eq_add_neg]
    rw [hlhs] at h
    rw [h, 𝓙                    b]
    · simp only [stdBasis, Pi.single_eq_same, one_mul]
      refine 𝒜                rfl fun c _ => by
        change conj (hkt.J e z (stdBasis a) c) * Hmat hkt e z b c = _
        rw [J_apply_eq_Jmat hkt e hz (stdBasis a) c, 𝓙                    a]
        · simp only [stdBasis, Pi.single_eq_same, map_one, mul_one]; ring
        · intro r _ hra; simp [stdBasis, Pi.single_eq_of_ne hra]
        · intro ha; exact (ha (𝓑               a)).elim
    · intro r _ hrb; simp [stdBasis, Pi.single_eq_of_ne hrb]
    · intro hb; exact (hb (𝓑               b)).elim
  ext a b
  have hskew : Omat hkt e z a b = -Omat hkt e z b a := by
    simp only [Omat, omega]
    have h1 : hkt.g e z (hkt.J e z (stdBasis a)) (stdBasis b) =
        -hkt.g e z (hkt.J e z (stdBasis b)) (stdBasis a) := by
      have := (hkt.hermitian e z (hkt.J e z (stdBasis a)) (stdBasis b) hz).2.2.2
      rw [(hkt.quaternionic e z (stdBasis a) hz).1, map_neg, neg_apply,
        (hkt.hermitian e z (stdBasis a) (hkt.J e z (stdBasis b)) hz).1] at this
      linarith
    have h2 : hkt.g e z (Complex.I • hkt.J e z (stdBasis a)) (stdBasis b) =
        -hkt.g e z (Complex.I • hkt.J e z (stdBasis b)) (stdBasis a) := by
      have := (hkt.hermitian e z (Complex.I • hkt.J e z (stdBasis a)) (stdBasis b) hz).2.2.2
      rw [(hkt.quaternionic e z _ hz).2, (hkt.quaternionic e z (stdBasis a) hz).1,
        smul_neg, neg_neg, g_I_swap hkt e hz (stdBasis a) (hkt.J e z (stdBasis b)),
        (hkt.hermitian e z (stdBasis a) (Complex.I • hkt.J e z (stdBasis b)) hz).1] at this
      linarith
    rw [h1, h2]; push_cast; ring
  rw [hskew, hba b a]
  simp [𝒸               , 𝒹               ]

lemma Omat_skew (hkt : HKT n M) (e : Chart n M) {z : Coordinates n}
    (hz : z ∈ e.val.target) (a b : Fin (2 * n)) :
    Omat hkt e z b a = -Omat hkt e z a b := by
  simp only [Omat, omega]
  have h1 : hkt.g e z (hkt.J e z (stdBasis b)) (stdBasis a) =
      -hkt.g e z (hkt.J e z (stdBasis a)) (stdBasis b) := by
    have := (hkt.hermitian e z (hkt.J e z (stdBasis b)) (stdBasis a) hz).2.2.2
    rw [(hkt.quaternionic e z (stdBasis b) hz).1, map_neg, neg_apply,
      (hkt.hermitian e z (stdBasis b) (hkt.J e z (stdBasis a)) hz).1] at this
    linarith
  have h2 : hkt.g e z (Complex.I • hkt.J e z (stdBasis b)) (stdBasis a) =
      -hkt.g e z (Complex.I • hkt.J e z (stdBasis a)) (stdBasis b) := by
    have := (hkt.hermitian e z (Complex.I • hkt.J e z (stdBasis b)) (stdBasis a) hz).2.2.2
    rw [(hkt.quaternionic e z _ hz).2, (hkt.quaternionic e z (stdBasis b) hz).1, smul_neg, neg_neg,
      g_I_swap hkt e hz (stdBasis b) (hkt.J e z (stdBasis a)),
      (hkt.hermitian e z (stdBasis b) (Complex.I • hkt.J e z (stdBasis a)) hz).1] at this
    linarith
  rw [h1, h2]
  push_cast
  ring

lemma Omat_det_and_inv (hkt : HKT n M) (e : Chart n M) {z : Coordinates n}
    (hz : z ∈ e.val.target) :
    (Omat hkt e z).det = (Gden hkt e z : ℂ) * conj ((Jmat hkt e z).det) ∧
    (Omat hkt e z).det * conj ((Omat hkt e z).det) = ((Gden hkt e z : ℂ)) ^ 2 ∧
    (Omat hkt e z).det ≠ 0 ∧
    (Omat hkt e z)⁻¹ = Jmat hkt e z * (Hmat hkt e z)⁻¹ ∧
    ((Omat hkt e z)⁻¹)ᵀ = -(Omat hkt e z)⁻¹ := by
  have hO := Omat_eq_neg_Hmat_mul_conj_Jmat hkt e hz
  obtain ⟨hHdet, hGpos⟩ := Hmat_det_eq_Gden hkt e hz
  have hJnorm := norm_det_Jmat hkt e hz
  have hdet : (Omat hkt e z).det = (Gden hkt e z : ℂ) * conj ((Jmat hkt e z).det) := by
    have heven : (-1 : ℂ) ^ (2 * n) = 1 := by simp [pow_mul]
    rw [hO, 𝔛             , Fintype.card_fin, heven, one_mul, 𝓗             , hHdet]; congr 1; exact ((starRingEnd ℂ).map_det _).symm
  have hsq : (Omat hkt e z).det * conj ((Omat hkt e z).det) = ((Gden hkt e z : ℂ)) ^ 2 := by
    rw [hdet, map_mul, 𝒬                  , RingHomCompTriple.comp_apply, RingHom.id_apply]
    calc (Gden hkt e z : ℂ) * conj (Jmat hkt e z).det * ((Gden hkt e z : ℂ) * (Jmat hkt e z).det)
        = (Gden hkt e z : ℂ) ^ 2 * ((Jmat hkt e z).det * conj (Jmat hkt e z).det) := by ring
      _ = (Gden hkt e z : ℂ) ^ 2 := by rw [hJnorm, mul_one]
  have hne : (Omat hkt e z).det ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hsq
    exact (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hGpos.ne')) hsq.symm
  have hmul : Omat hkt e z * (Jmat hkt e z * (Hmat hkt e z)⁻¹) = 1 := by
    have hJJ : (Jmat hkt e z).map (starRingEnd ℂ) * Jmat hkt e z = -1 := by
      have := congrArg (𝕐          · (starRingEnd ℂ)) (Jmat_mul_conj hkt e hz)
      have hmap : ((Jmat hkt e z).map (starRingEnd ℂ)).map (starRingEnd ℂ) = Jmat hkt e z := by
        ext i j; simp
      rw [𝕏             , hmap] at this
      ext i j; have hij := congrFun (congrFun this i) j; by_cases h : i = j
      · subst h; simpa using hij
      · simpa [𝓍               , h] using hij
    calc Omat hkt e z * (Jmat hkt e z * (Hmat hkt e z)⁻¹)
        = -(Hmat hkt e z * ((Jmat hkt e z).map (starRingEnd ℂ) * Jmat hkt e z) *
            (Hmat hkt e z)⁻¹) := by rw [hO]; noncomm_ring
      _ = 1 := by
          rw [hJJ, 𝔙             , 𝔘             , 𝓿             , neg_neg,
            𝓐                      _ (Hmat_isUnit_det hkt e hz)]
  have hinv : (Omat hkt e z)⁻¹ = Jmat hkt e z * (Hmat hkt e z)⁻¹ :=
    𝓠                       hmul
  have hOskew : (Omat hkt e z)ᵀ = -Omat hkt e z := by
    ext a b; exact Omat_skew hkt e hz a b
  have hinv_skew : ((Omat hkt e z)⁻¹)ᵀ = -(Omat hkt e z)⁻¹ := by
    have h1 : Omat hkt e z * ((Omat hkt e z)⁻¹)ᵀ = -1 := by
      have := congrArg 𝕌               
        (𝓱                      (Omat hkt e z) (isUnit_iff_ne_zero.mpr hne))
      rw [𝕊                   , hOskew, 𝓿             , 𝕆                   ] at this
      exact neg_eq_iff_eq_neg.mp this
    have h2 : (Omat hkt e z)⁻¹ = -((Omat hkt e z)⁻¹)ᵀ := 𝓠                       (by rw [𝔙             , h1, neg_neg])
    exact neg_eq_iff_eq_neg.mp h2.symm
  exact ⟨hdet, hsq, hne, hinv, hinv_skew⟩

/-! Smoothness helpers on `e.val.target`. -/

lemma contDiffOn_Hmat (hkt : HKT n M) (e : Chart n M) (a b : Fin (2 * n)) :
    ContDiffOn ℝ ∞ (fun z => Hmat hkt e z a b) e.val.target := by
  have hg : ∀ u v : Coordinates n, ContDiffOn ℝ ∞ (fun z => (hkt.g e z u v : ℂ)) e.val.target := by
    intro u v
    have h1 : ContDiffOn ℝ ∞ (fun z => hkt.g e z u) e.val.target :=
      (hkt.smoothMetric e).clm_apply contDiffOn_const
    have h2 : ContDiffOn ℝ ∞ (fun z => hkt.g e z u v) e.val.target :=
      (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp_contDiffOn h1
    exact 𝒢.contDiff.comp_contDiffOn                 h2
  exact (hg _ _).sub (contDiffOn_const.mul (hg _ _))

lemma contDiffOn_Jmat (hkt : HKT n M) (e : Chart n M) (b a : Fin (2 * n)) :
    ContDiffOn ℝ ∞ (fun z => Jmat hkt e z b a) e.val.target := by
  have h1 : ContDiffOn ℝ ∞ (fun z => hkt.J e z (stdBasis a)) e.val.target :=
    (ContinuousLinearMap.apply ℝ (Coordinates n) (stdBasis a)).contDiff.comp_contDiffOn
      (hkt.smoothJ e)
  exact (ContinuousLinearMap.proj (R := ℝ) b).contDiff.comp_contDiffOn h1

lemma contDiffOn_Omat (hkt : HKT n M) (e : Chart n M) (a b : Fin (2 * n)) :
    ContDiffOn ℝ ∞ (fun z => Omat hkt e z a b) e.val.target := by
  refine ContDiffOn.congr ?_ fun z hz =>
    congrFun (congrFun (Omat_eq_neg_Hmat_mul_conj_Jmat hkt e hz) a) b
  exact (ContDiffOn.sum fun c _ =>
    (contDiffOn_Hmat hkt e a c).mul
      (𝒩.contDiff.comp_contDiffOn               (contDiffOn_Jmat hkt e c b))).neg

lemma contDiffOn_matrix_det {m : ℕ} {U : Set (Fin m → ℂ)} {k : ℕ∞ω}
    {A : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ i j, ContDiffOn ℝ k (fun z => A z i j) U) :
    ContDiffOn ℝ k (fun z => (A z).det) U := by
  have : (fun z => (A z).det) = fun z =>
      ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, A z (σ i) i := by
    ext z; simp [𝓀               , Units.smul_def, zsmul_eq_mul]
  rw [this]
  exact ContDiffOn.sum fun σ _ =>
    contDiffOn_const.mul (cdOn_prod 𝒶           fun i _ => hA (σ i) i)

lemma contDiffOn_matrix_inv {m : ℕ} {U : Set (Fin m → ℂ)} {k : ℕ∞ω}
    {A : (Fin m → ℂ) → Matrix (Fin m) (Fin m) ℂ}
    (hA : ∀ i j, ContDiffOn ℝ k (fun z => A z i j) U)
    (hne : ∀ z ∈ U, (A z).det ≠ 0) (i j : Fin m) :
    ContDiffOn ℝ k (fun z => (A z)⁻¹ i j) U := by
  have hadj : ContDiffOn ℝ k (fun z => (A z).adjugate i j) U := by
    have : (fun z => (A z).adjugate i j) = fun z =>
        ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : Fin m, 𝓈                (A z) j (Pi.single i 1) (σ r) r := by
      ext z; simp [𝓲                    , 𝓀               , Units.smul_def, zsmul_eq_mul]
    rw [this]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (cdOn_prod 𝒶           fun r _ => ?_)
    by_cases h : σ r = j
    · have : (fun z => 𝓈                (A z) j (Pi.single i (1 : ℂ)) (σ r) r) =
          fun _ => if r = i then (1 : ℂ) else 0 := by
        ext z; rw [𝓏                     , if_pos h, Pi.single_apply]
      rw [this]; exact contDiffOn_const
    · have : (fun z => 𝓈                (A z) j (Pi.single i (1 : ℂ)) (σ r) r) =
          fun z => A z (σ r) r := by ext z; rw [𝓏                     , if_neg h]
      rw [this]; exact hA (σ r) r
  have heq : (fun z => (A z)⁻¹ i j) = fun z => ((A z).det)⁻¹ * (A z).adjugate i j := by
    ext z; simp [𝓴             ]
  rw [heq]
  exact ContDiffOn.mul (f := fun z => ((A z).det)⁻¹) ((contDiffOn_matrix_det hA).inv hne) hadj

lemma contDiffOn_Gden (hkt : HKT n M) (e : Chart n M) :
    ContDiffOn ℝ ∞ (Gden hkt e) e.val.target :=
  𝒷.contDiff.comp_contDiffOn             (contDiffOn_matrix_det (contDiffOn_Hmat hkt e))

lemma contDiffOn_dhol {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U) (a : Fin m)
    {φ : (Fin m → ℂ) → ℂ} (hφ : ContDiffOn ℝ ∞ φ U) :
    ContDiffOn ℝ ∞ (dhol a φ) U := by
  have hf : ∀ v : Fin m → ℂ, ContDiffOn ℝ ∞ (fun z => fderiv ℝ φ z v) U := fun v =>
    (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp_contDiffOn
      (hφ.fderiv_of_isOpen hU (by simp))
  exact contDiffOn_const.mul ((hf _).sub (contDiffOn_const.mul (hf _)))

lemma contDiffOn_dbar {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U) (a : Fin m)
    {φ : (Fin m → ℂ) → ℂ} (hφ : ContDiffOn ℝ ∞ φ U) :
    ContDiffOn ℝ ∞ (dbar a φ) U := by
  have hf : ∀ v : Fin m → ℂ, ContDiffOn ℝ ∞ (fun z => fderiv ℝ φ z v) U := fun v =>
    (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp_contDiffOn
      (hφ.fderiv_of_isOpen hU (by simp))
  exact contDiffOn_const.mul ((hf _).add (contDiffOn_const.mul (hf _)))

lemma contDiffOn_thetaHol (hkt : HKT n M) (e : Chart n M) (q : Fin (2 * n)) :
    ContDiffOn ℝ ∞ (fun z => thetaHol hkt e z q) e.val.target := by
  have hU := e.val.open_target
  have hGc : ContDiffOn ℝ ∞ (fun z => (Gden hkt e z : ℂ)) e.val.target :=
    𝒢.contDiff.comp_contDiffOn                 (contDiffOn_Gden hkt e)
  have hGne : ∀ z ∈ e.val.target, (Gden hkt e z : ℂ) ≠ 0 :=
    fun z hz => Complex.ofReal_ne_zero.mpr (Hmat_det_eq_Gden hkt e hz).2.ne'
  have hHne : ∀ z ∈ e.val.target, (Hmat hkt e z).det ≠ 0 :=
    fun z hz => (Hmat_isUnit_det hkt e hz).ne_zero
  exact ((contDiffOn_dhol hU q hGc).mul (hGc.inv hGne)).sub
    (ContDiffOn.sum fun a _ => ContDiffOn.sum fun c _ =>
      (contDiffOn_matrix_inv (contDiffOn_Hmat hkt e) hHne c a).mul
        (contDiffOn_dhol hU a (contDiffOn_Hmat hkt e q c)))

lemma contDiffOn_thetaBar (hkt : HKT n M) (e : Chart n M) (q : Fin (2 * n)) :
    ContDiffOn ℝ ∞ (fun z => thetaBar hkt e z q) e.val.target :=
  𝒩.contDiff.comp_contDiffOn               (contDiffOn_thetaHol hkt e q)

/-- Key consequence of vanishing Nijenhuis tensor `N_J = 0`: `∂̄_b J_{c, a} = ∂̄_a J_{c, b}`. -/
lemma dbar_Jmat_symm (hkt : HKT n M) (e : Chart n M) {z : Coordinates n}
    (hz : z ∈ e.val.target) (a b c : Fin (2 * n)) :
    dbar b (fun y => Jmat hkt e y c a) z = dbar a (fun y => Jmat hkt e y c b) z := by
  have hU := e.val.open_target
  have hdiff : ∀ u : Coordinates n, DifferentiableAt ℝ (fun y => hkt.J e y u) z := fun u =>
    ((ContinuousLinearMap.apply ℝ (Coordinates n) u).contDiff.comp_contDiffOn (hkt.smoothJ e)
      |>.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hI_fderiv : ∀ u w : Coordinates n,
      fderiv ℝ (fun y => hkt.J e y (Complex.I • u)) z w =
        -(Complex.I • fderiv ℝ (fun y => hkt.J e y u) z w) := by
    intro u w
    have hev : (fun y => hkt.J e y (Complex.I • u)) =ᶠ[𝓝 z]
        fun y => -(Complex.I • hkt.J e y u) := by
      filter_upwards [hU.mem_nhds hz] with y hy using (hkt.quaternionic e y u hy).2
    rw [hev.fderiv_eq, fderiv_fun_neg, neg_apply]
    congr 1
    have hclm : (fun y => Complex.I • hkt.J e y u) =
        (ContinuousLinearMap.lsmul ℝ ℂ (E := Coordinates n) Complex.I) ∘ (fun y => hkt.J e y u) := rfl
    have hsm := ((ContinuousLinearMap.lsmul ℝ ℂ (E := Coordinates n) Complex.I).hasFDerivAt.comp z
      (hdiff u).hasFDerivAt).fderiv
    exact congrFun (congrArg DFunLike.coe hsm) w
  have hJ_I : ∀ w : Coordinates n, hkt.J e z (Complex.I • w) = -(Complex.I • hkt.J e z w) :=
    fun w => (hkt.quaternionic e z w hz).2
  set u := stdBasis a
  set v := stdBasis b
  have n1 := (hkt.integrable e z u v hz).1
  have n2 := (hkt.integrable e z (Complex.I • u) v hz).1
  have n3 := (hkt.integrable e z u (Complex.I • v) hz).1
  have n4 := (hkt.integrable e z (Complex.I • u) (Complex.I • v) hz).1
  have hQ : nijenhuis (fun y w => hkt.J e y w) z u v -
      Complex.I • nijenhuis (fun y w => hkt.J e y w) z (Complex.I • u) v -
      Complex.I • nijenhuis (fun y w => hkt.J e y w) z u (Complex.I • v) -
      nijenhuis (fun y w => hkt.J e y w) z (Complex.I • u) (Complex.I • v) = 0 := by
    simp [n1, n2, n3, n4]
  simp only [nijenhuis, hI_fderiv, hJ_I, map_neg, smul_neg, neg_neg, sub_neg_eq_add] at hQ
  have hII : ∀ w : Coordinates n, Complex.I • (Complex.I • w) = -w := fun w => by
    rw [smul_smul, 𝓦              , neg_one_smul]
  simp only [smul_add, smul_sub, smul_neg, hII, sub_neg_eq_add, neg_neg] at hQ
  have hsimp : (2 : ℂ) • hkt.J e z (fderiv ℝ (fun y => hkt.J e y u) z v +
        Complex.I • fderiv ℝ (fun y => hkt.J e y u) z (Complex.I • v)) -
      (2 : ℂ) • hkt.J e z (fderiv ℝ (fun y => hkt.J e y v) z u +
        Complex.I • fderiv ℝ (fun y => hkt.J e y v) z (Complex.I • u)) = 0 := by
    have : hkt.J e z (fderiv ℝ (fun y => hkt.J e y u) z v +
        Complex.I • fderiv ℝ (fun y => hkt.J e y u) z (Complex.I • v)) =
        hkt.J e z (fderiv ℝ (fun y => hkt.J e y u) z v) -
          Complex.I • hkt.J e z (fderiv ℝ (fun y => hkt.J e y u) z (Complex.I • v)) := by
      rw [map_add, hJ_I, sub_eq_add_neg]
    have this2 : hkt.J e z (fderiv ℝ (fun y => hkt.J e y v) z u +
        Complex.I • fderiv ℝ (fun y => hkt.J e y v) z (Complex.I • u)) =
        hkt.J e z (fderiv ℝ (fun y => hkt.J e y v) z u) -
          Complex.I • hkt.J e z (fderiv ℝ (fun y => hkt.J e y v) z (Complex.I • u)) := by
      rw [map_add, hJ_I, sub_eq_add_neg]
    rw [this, this2]
    ext k
    have hk := congrFun hQ k
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul] at hk ⊢
    have hI : Complex.I ^ 2 = -1 := 𝓹           
    grind
  have heqJ : hkt.J e z (fderiv ℝ (fun y => hkt.J e y u) z v +
        Complex.I • fderiv ℝ (fun y => hkt.J e y u) z (Complex.I • v)) =
      hkt.J e z (fderiv ℝ (fun y => hkt.J e y v) z u +
        Complex.I • fderiv ℝ (fun y => hkt.J e y v) z (Complex.I • u)) := by
    have hsub := sub_eq_zero.mp hsimp
    ext k
    have hk := congrFun hsub k
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    exact mul_left_cancel₀ two_ne_zero hk
  have heq : fderiv ℝ (fun y => hkt.J e y u) z v +
      Complex.I • fderiv ℝ (fun y => hkt.J e y u) z (Complex.I • v) =
      fderiv ℝ (fun y => hkt.J e y v) z u +
      Complex.I • fderiv ℝ (fun y => hkt.J e y v) z (Complex.I • u) := by
    have := congrArg (hkt.J e z) heqJ
    rw [(hkt.quaternionic e z _ hz).1, (hkt.quaternionic e z _ hz).1] at this
    exact neg_injective this
  have hproj : ∀ x w : Coordinates n,
      fderiv ℝ (fun y => hkt.J e y x c) z w = fderiv ℝ (fun y => hkt.J e y x) z w c := fun x w =>
    congrFun (congrArg DFunLike.coe
      (((ContinuousLinearMap.proj (R := ℝ) c).hasFDerivAt.comp z (hdiff x).hasFDerivAt).fderiv)) w
  have hc := congrFun heq c
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc
  simp only [dbar, Jmat, hproj]
  exact congrArg ((2 : ℂ)⁻¹ * ·) hc

/-- **The HKT Lee-Form Identity**: `α_q = θ_q` (equivalently `conj(α_q) = θh_q`) for every HKT metric. -/
lemma alphaBar_eq_thetaBar (hkt : HKT n M) (e : Chart n M) {z : Coordinates n}
    (hz : z ∈ e.val.target) (q : Fin (2 * n)) :
    alphaBar hkt e z q = thetaBar hkt e z q := by
  have hU := e.val.open_target
  obtain ⟨hOdet, hOsq, hOne, hOinv, hOinv_skew⟩ := Omat_det_and_inv hkt e hz
  obtain ⟨hHdet, hGpos⟩ := Hmat_det_eq_Gden hkt e hz
  have hGne : (Gden hkt e z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hGpos.ne'
  have hdO : ∀ a b, DifferentiableAt ℝ (fun y => Omat hkt e y a b) z := fun a b =>
    ((contDiffOn_Omat hkt e a b).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hdH : ∀ a b, DifferentiableAt ℝ (fun y => Hmat hkt e y a b) z := fun a b =>
    ((contDiffOn_Hmat hkt e a b).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hdJ : ∀ a b, DifferentiableAt ℝ (fun y => Jmat hkt e y a b) z := fun a b =>
    ((contDiffOn_Jmat hkt e a b).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hdG : DifferentiableAt ℝ (fun y => (Gden hkt e y : ℂ)) z :=
    ((𝒢.contDiff.comp_contDiffOn                 (contDiffOn_Gden hkt e)).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  have hdOdet : DifferentiableAt ℝ (fun y => (Omat hkt e y).det) z :=
    ((contDiffOn_matrix_det (contDiffOn_Omat hkt e)).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  -- Step 1: α_q = (1/2) (dbar q (det Ω)) / det Ω
  have hα : alphaBar hkt e z q =
      (2 : ℂ)⁻¹ * (dbar q (fun y => (Omat hkt e y).det) z / (Omat hkt e z).det) := by
    rw [dbar_det q hdO (isUnit_iff_ne_zero.mpr hOne), mul_div_cancel_left₀ _ hOne]
    rfl
  -- Step 2: Differentiate (det Ω) * conj(det Ω) = G² with `dhol q`
  have hsq_ev : (fun y => (Omat hkt e y).det * conj ((Omat hkt e y).det)) =ᶠ[𝓝 z]
      fun y => (Gden hkt e y : ℂ) * (Gden hkt e y : ℂ) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    simpa [sq] using (Omat_det_and_inv hkt e hy).2.1
  have hdsq := dhol_congr (a := q) hsq_ev
  rw [dhol_mul (ψ := fun y => conj (Omat hkt e y).det) hdOdet (𝒩.differentiableAt.comp               z hdOdet),
    dhol_conj q hdOdet, dhol_mul hdG hdG] at hdsq
  -- Divide by 2 * G² = 2 * det Ω * conj(det Ω):
  have hrel : conj (alphaBar hkt e z q) =
      dhol q (fun y => (Gden hkt e y : ℂ)) z / (Gden hkt e z : ℂ) -
      (2 : ℂ)⁻¹ * (dhol q (fun y => (Omat hkt e y).det) z / (Omat hkt e z).det) := by
    rw [hα, map_mul, map_inv₀, map_ofNat, map_div₀]
    have hcne : conj ((Omat hkt e z).det) ≠ 0 :=
      (map_ne_zero (starRingEnd ℂ)).mpr hOne
    have hsq' : (Omat hkt e z).det * conj ((Omat hkt e z).det) =
        (Gden hkt e z : ℂ) * (Gden hkt e z : ℂ) := by simpa [sq] using hOsq
    have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
    field_simp [hGne, hOne, hcne, h2ne]
    linear_combination (Gden hkt e z : ℂ) * hdsq - 2 * dhol q (fun y => (Gden hkt e y : ℂ)) z * hsq'
  -- Step 3: Use Jacobi + HKT closedForm `∂_q Ω_{a,b} = -∂_a Ω_{b,q} - ∂_b Ω_{q,a}`
  have hhkt : ∀ a b : Fin (2 * n),
      dhol q (fun y => Omat hkt e y a b) z =
        -dhol a (fun y => Omat hkt e y b q) z - dhol b (fun y => Omat hkt e y q a) z := by
    intro a b
    have hc := hkt.closedForm e z (stdBasis q) (stdBasis a) (stdBasis b) hz
    simp only [dhol, Omat, holomorphicDirection] at hc ⊢
    linear_combination (2 : ℂ)⁻¹ * hc
  have hskew_dhol : ∀ r a b : Fin (2 * n),
      dhol r (fun y => Omat hkt e y q a) z = -dhol r (fun y => Omat hkt e y a q) z := by
    intro r a _
    have hev : (fun y => Omat hkt e y q a) =ᶠ[𝓝 z] fun y => -Omat hkt e y a q := by
      filter_upwards [hU.mem_nhds hz] with y hy using Omat_skew hkt e hy a q
    rw [dhol_congr hev, dhol_neg]
  have htr : (2 : ℂ)⁻¹ * (dhol q (fun y => (Omat hkt e y).det) z / (Omat hkt e z).det) =
      -∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        (Omat hkt e z)⁻¹ b a * dhol a (fun y => Omat hkt e y b q) z := by
    rw [dhol_det q hdO (isUnit_iff_ne_zero.mpr hOne), mul_div_cancel_left₀ _ hOne]
    have hsum2 : (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        (Omat hkt e z)⁻¹ b a * dhol b (fun y => Omat hkt e y q a) z) =
        ∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          (Omat hkt e z)⁻¹ b a * dhol a (fun y => Omat hkt e y b q) z := by
      rw [𝒯              ]
      refine 𝒜                rfl fun b _ => 𝒜                rfl fun a _ => ?_
      have hba : (Omat hkt e z)⁻¹ b a = -(Omat hkt e z)⁻¹ a b :=
        congrFun (congrFun hOinv_skew a) b
      rw [hba, hskew_dhol b a a]
      ring
    calc (2 : ℂ)⁻¹ * ∑ a, ∑ b, (Omat hkt e z)⁻¹ b a * dhol q (fun y => Omat hkt e y a b) z
        = (2 : ℂ)⁻¹ * (-(∑ a, ∑ b, (Omat hkt e z)⁻¹ b a * dhol a (fun y => Omat hkt e y b q) z) -
            (∑ a, ∑ b, (Omat hkt e z)⁻¹ b a * dhol b (fun y => Omat hkt e y q a) z)) := by
          congr 1; simp_rw [hhkt]; simp only [mul_sub, mul_neg, 𝓇                     , 𝒻                     ]
      _ = _ := by rw [hsum2]; ring
  -- Step 4: Substitute `Ω_{b,q} = ∑_c H_{q,c} conj(J_{c,b})` and kill `∂_a conj(J_{c,b})` by symmetry!
  have hdO_exp : ∀ a b : Fin (2 * n),
      dhol a (fun y => Omat hkt e y b q) z =
        ∑ c : Fin (2 * n), (dhol a (fun y => Hmat hkt e y q c) z * conj (Jmat hkt e z c b) +
          Hmat hkt e z q c * conj (dbar a (fun y => Jmat hkt e y c b) z)) := by
    intro a b
    have hev : (fun y => Omat hkt e y b q) =ᶠ[𝓝 z]
        fun y => ∑ c : Fin (2 * n), Hmat hkt e y q c * conj (Jmat hkt e y c b) := by
      filter_upwards [hU.mem_nhds hz] with y hy
      have h1 := Omat_skew hkt e hy q b
      have h2 := congrFun (congrFun (Omat_eq_neg_Hmat_mul_conj_Jmat hkt e hy) q) b
      rw [h1, h2]; simp only [𝓻               , neg_neg, 𝒸               , 𝒹               ]
    rw [dhol_congr hev, dhol_sum 𝒶           a (fun c y => Hmat hkt e y q c * conj (Jmat hkt e y c b)) z fun c _ => (hdH q c).fun_mul (𝒩.differentiableAt.comp               z (hdJ c b))]
    refine 𝒜                rfl fun c _ => ?_
    rw [dhol_mul (ψ := fun y => conj (Jmat hkt e y c b)) (hdH q c) (𝒩.differentiableAt.comp               z (hdJ c b)),
      dhol_conj a (hdJ c b)]
  have hkill : ∀ c : Fin (2 * n),
      (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        (Omat hkt e z)⁻¹ b a * conj (dbar a (fun y => Jmat hkt e y c b) z)) = 0 := by
    intro c
    have hself : (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
        (Omat hkt e z)⁻¹ b a * conj (dbar a (fun y => Jmat hkt e y c b) z)) =
        -(∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
          (Omat hkt e z)⁻¹ b a * conj (dbar a (fun y => Jmat hkt e y c b) z)) := by
      conv_lhs => rw [𝒯              ]
      rw [← 𝒻                     ]
      refine 𝒜                rfl fun a _ => ?_
      rw [← 𝒻                     ]
      refine 𝒜                rfl fun b _ => ?_
      have hba : (Omat hkt e z)⁻¹ a b = -(Omat hkt e z)⁻¹ b a :=
        congrFun (congrFun hOinv_skew b) a
      change (Omat hkt e z)⁻¹ a b = -(Omat hkt e z)⁻¹ b a at hba
      rw [hba, dbar_Jmat_symm hkt e hz a b c]
      ring
    linear_combination (2 : ℂ)⁻¹ * hself
  have hsumH : (∑ a : Fin (2 * n), ∑ b : Fin (2 * n),
      (Omat hkt e z)⁻¹ b a * dhol a (fun y => Omat hkt e y b q) z) =
      -∑ a : Fin (2 * n), ∑ c : Fin (2 * n),
        (Hmat hkt e z)⁻¹ c a * dhol a (fun y => Hmat hkt e y q c) z := by
    simp_rw [hdO_exp, 𝒥             , mul_add, 𝒳                     ]
    have hpart2 : (∑ x : Fin (2 * n), ∑ x_1 : Fin (2 * n), ∑ i : Fin (2 * n),
        (Omat hkt e z)⁻¹ x_1 x * (Hmat hkt e z q i *
          conj (dbar x (fun y => Jmat hkt e y i x_1) z))) = 0 := by
      calc _ = ∑ i : Fin (2 * n), Hmat hkt e z q i *
            (∑ x : Fin (2 * n), ∑ x_1 : Fin (2 * n),
              (Omat hkt e z)⁻¹ x_1 x * conj (dbar x (fun y => Jmat hkt e y i x_1) z)) := by
            conv_lhs => arg 2; ext x; rw [𝒯              ]
            rw [𝒯              ]
            refine 𝒜                rfl fun i _ => ?_
            simp_rw [𝒥             ]
            refine 𝒜                rfl fun x _ => 𝒜                rfl fun x_1 _ => by ring
        _ = 0 := 𝓪                  fun i _ => by rw [hkill i, mul_zero]
    rw [hpart2, add_zero, ← 𝒻                     ]
    refine 𝒜                rfl fun a _ => ?_
    rw [𝒯              , ← 𝒻                     ]
    refine 𝒜                rfl fun c _ => ?_
    have hcoeff : (∑ b : Fin (2 * n), conj (Jmat hkt e z c b) * (Omat hkt e z)⁻¹ b a) =
        -(Hmat hkt e z)⁻¹ c a := by
      change ((Jmat hkt e z).map (starRingEnd ℂ) * (Omat hkt e z)⁻¹) c a = -(Hmat hkt e z)⁻¹ c a
      have hJJ : (Jmat hkt e z).map (starRingEnd ℂ) * Jmat hkt e z = -1 := by
        ext i j
        have h := congrArg (starRingEnd ℂ) (congrFun (congrFun (Jmat_mul_conj hkt e hz) i) j)
        simp only [𝒸               , 𝒹               , map_sum, map_mul,
          RingHomCompTriple.comp_apply, RingHom.id_apply, 𝓻               , map_neg] at h ⊢
        by_cases hij : i = j
        · subst hij; simpa [𝓍               ] using h
        · simpa [𝓍               , hij] using h
      rw [show ((Jmat hkt e z).map (starRingEnd ℂ) * (Omat hkt e z)⁻¹) = -(Hmat hkt e z)⁻¹ from by rw [hOinv, ← 𝓣               , hJJ, 𝓿             , 𝔗             ]]
      rfl
    calc (∑ b, (Omat hkt e z)⁻¹ b a * (dhol a (fun y => Hmat hkt e y q c) z * conj (Jmat hkt e z c b)))
        = (∑ b, conj (Jmat hkt e z c b) * (Omat hkt e z)⁻¹ b a) *
            dhol a (fun y => Hmat hkt e y q c) z := by
          rw [𝒴             ]; refine 𝒜                rfl fun b _ => by ring
      _ = -((Hmat hkt e z)⁻¹ c a * dhol a (fun y => Hmat hkt e y q c) z) := by
          rw [hcoeff, neg_mul]
  have hconj : conj (alphaBar hkt e z q) = thetaHol hkt e z q := by
    rw [hrel, htr, hsumH, sub_neg_eq_add]; rfl
  have := congrArg (starRingEnd ℂ) hconj
  simpa [thetaBar] using this

/-- **Curvature-Lee Identity**: `∂_p ∂̄_q (log G) = ∂_p θ_q + ∂̄_q θh_p` on any HKT chart. -/
lemma dhol_dbar_log_Gden (hkt : HKT n M) (e : Chart n M) {z : Coordinates n}
    (hz : z ∈ e.val.target) (p q : Fin (2 * n)) :
    dhol p (dbar q (fun y => (𝓋        (Gden hkt e y) : ℂ))) z =
      dhol p (fun y => thetaBar hkt e y q) z + dbar q (fun y => thetaHol hkt e y p) z := by
  have hU := e.val.open_target
  have hOdet_cd : ContDiffOn ℝ ∞ (fun y => (Omat hkt e y).det) e.val.target :=
    contDiffOn_matrix_det (contDiffOn_Omat hkt e)
  -- On `e.val.target`, `dbar q (log G) = θ_q + (1/2) conj(dhol q (det Ω) / det Ω)`
  have hev : dbar q (fun y => (𝓋        (Gden hkt e y) : ℂ)) =ᶠ[𝓝 z]
      fun y => thetaBar hkt e y q +
        (2 : ℂ)⁻¹ * conj (dhol q (fun w => (Omat hkt e w).det) y / (Omat hkt e y).det) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    obtain ⟨_, hOsq, hOne, _, _⟩ := Omat_det_and_inv hkt e hy
    have hGpos := (Hmat_det_eq_Gden hkt e hy).2
    have hGne : (Gden hkt e y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hGpos.ne'
    have hdG : DifferentiableAt ℝ (Gden hkt e) y :=
      ((contDiffOn_Gden hkt e).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hdGc : DifferentiableAt ℝ (fun w => (Gden hkt e w : ℂ)) y :=
      𝒢.differentiableAt.comp                 y hdG
    have hdOdet : DifferentiableAt ℝ (fun w => (Omat hkt e w).det) y :=
      (hOdet_cd.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hdO : ∀ a b, DifferentiableAt ℝ (fun w => Omat hkt e w a b) y := fun a b =>
      ((contDiffOn_Omat hkt e a b).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    rw [dbar_log q hdG hGpos, ← alphaBar_eq_thetaBar hkt e hy q]
    have hα : alphaBar hkt e y q =
        (2 : ℂ)⁻¹ * (dbar q (fun w => (Omat hkt e w).det) y / (Omat hkt e y).det) := by
      rw [dbar_det q hdO (isUnit_iff_ne_zero.mpr hOne), mul_div_cancel_left₀ _ hOne]; rfl
    rw [hα]
    have hsq_ev : (fun w => (Omat hkt e w).det * conj ((Omat hkt e w).det)) =ᶠ[𝓝 y]
        fun w => (Gden hkt e w : ℂ) * (Gden hkt e w : ℂ) := by
      filter_upwards [hU.mem_nhds hy] with w hw
      simpa [sq] using (Omat_det_and_inv hkt e hw).2.1
    have hdsq := dbar_congr (a := q) hsq_ev
    rw [dbar_mul (ψ := fun w => conj (Omat hkt e w).det) hdOdet (𝒩.differentiableAt.comp               y hdOdet),
      dbar_conj q hdOdet, dbar_mul hdGc hdGc] at hdsq
    have hcne : conj ((Omat hkt e y).det) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hOne
    have hsq' : (Omat hkt e y).det * conj ((Omat hkt e y).det) =
        (Gden hkt e y : ℂ) * (Gden hkt e y : ℂ) := by simpa [sq] using hOsq
    rw [map_div₀]
    have h2ne : (2 : ℂ) ≠ 0 := two_ne_zero
    field_simp [hGne, hOne, hcne, h2ne]
    linear_combination -(Gden hkt e y : ℂ) * hdsq + 2 * dbar q (fun w => (Gden hkt e w : ℂ)) y * hsq'
  have hOne_all : ∀ y ∈ e.val.target, (Omat hkt e y).det ≠ 0 :=
    fun y hy => (Omat_det_and_inv hkt e hy).2.2.1
  have hquot_cd : ContDiffOn ℝ ∞
      (fun y => dhol q (fun w => (Omat hkt e w).det) y / (Omat hkt e y).det) e.val.target :=
    ((contDiffOn_dhol hU q hOdet_cd).mul (hOdet_cd.inv hOne_all))
  have hq_diff : DifferentiableAt ℝ
      (fun y => dhol q (fun w => (Omat hkt e w).det) y / (Omat hkt e y).det) z :=
    (hquot_cd.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hth_diff : DifferentiableAt ℝ (fun y => thetaBar hkt e y q) z :=
    ((contDiffOn_thetaBar hkt e q).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  rw [dhol_congr hev,
    dhol_add (ψ := fun y => (2 : ℂ)⁻¹ * conj (dhol q (fun w => (Omat hkt e w).det) y / (Omat hkt e y).det)) hth_diff ((𝒩.differentiableAt.comp               z hq_diff).const_mul _),
    dhol_const_mul p _ (φ := fun y => conj (dhol q (fun w => (Omat hkt e w).det) y / (Omat hkt e y).det)) (𝒩.differentiableAt.comp               z hq_diff),
    dhol_conj p hq_diff]
  congr 1
  -- Show `(1/2) * conj (dbar p (dhol q (det Ω) / det Ω)) = dbar q (θh_p)`
  have hd1 : DifferentiableAt ℝ (dhol q (fun w => (Omat hkt e w).det)) z :=
    ((contDiffOn_dhol hU q hOdet_cd).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (dbar p (fun w => (Omat hkt e w).det)) z :=
    ((contDiffOn_dbar hU p hOdet_cd).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hd0 : DifferentiableAt ℝ (fun w => (Omat hkt e w).det) z :=
    (hOdet_cd.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hcd2 : ContDiffAt ℝ 2 (fun w => (Omat hkt e w).det) z :=
    (hOdet_cd.contDiffAt (hU.mem_nhds hz)).of_le (by decide)
  have hOne := hOne_all z hz
  have hcomm_quot : dbar p (fun y => dhol q (fun w => (Omat hkt e w).det) y / (Omat hkt e y).det) z =
      dhol q (fun y => dbar p (fun w => (Omat hkt e w).det) y / (Omat hkt e y).det) z := by
    rw [dbar_div hd1 hd0 hOne, dhol_div hd2 hd0 hOne, ← dhol_dbar_comm q p hcd2]
    congr 1
    ring
  have hev2 : (fun y => (2 : ℂ)⁻¹ *
      (dbar p (fun w => (Omat hkt e w).det) y / (Omat hkt e y).det)) =ᶠ[𝓝 z]
      fun y => thetaBar hkt e y p := by
    filter_upwards [hU.mem_nhds hz] with y hy
    rw [← alphaBar_eq_thetaBar hkt e hy p]
    have hdOy : ∀ a b, DifferentiableAt ℝ (fun w => Omat hkt e w a b) y := fun a b =>
      ((contDiffOn_Omat hkt e a b).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    rw [dbar_det p hdOy (isUnit_iff_ne_zero.mpr (hOne_all y hy)),
      mul_div_cancel_left₀ _ (hOne_all y hy)]
    rfl
  have hquot2_diff : DifferentiableAt ℝ
      (fun y => dbar p (fun w => (Omat hkt e w).det) y / (Omat hkt e y).det) z :=
    (((contDiffOn_dbar hU p hOdet_cd).mul (hOdet_cd.inv hOne_all)).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  have hstep : (2 : ℂ)⁻¹ *
      dhol q (fun y => dbar p (fun w => (Omat hkt e w).det) y / (Omat hkt e y).det) z =
      dhol q (fun y => thetaBar hkt e y p) z := by
    rw [← dhol_const_mul q _ hquot2_diff, dhol_congr hev2]
  have hth_p : DifferentiableAt ℝ (fun y => thetaBar hkt e y p) z :=
    ((contDiffOn_thetaBar hkt e p).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  calc (2 : ℂ)⁻¹ *
        conj (dbar p (fun y => dhol q (fun w => (Omat hkt e w).det) y / (Omat hkt e y).det) z)
      = conj ((2 : ℂ)⁻¹ *
          dhol q (fun y => dbar p (fun w => (Omat hkt e w).det) y / (Omat hkt e y).det) z) := by
        rw [hcomm_quot, map_mul, map_inv₀, map_ofNat]
    _ = conj (dhol q (fun y => thetaBar hkt e y p) z) := by rw [hstep]
    _ = dbar q (fun y => thetaHol hkt e y p) z := by
        rw [← dbar_conj q hth_p]
        exact dbar_congr (Eventually.of_forall fun y => 𝕀                 (thetaHol hkt e y p))

/-- Weighted `(0,1)`-divergence `div_G(W) = (1/G) ∑_q ∂̄_q (G · W_q)`. -/
noncomputable def divG (hkt : HKT n M) (e : Chart n M)
    (W : Coordinates n → Fin (2 * n) → ℂ) (z : Coordinates n) : ℂ :=
  ((Gden hkt e z : ℂ))⁻¹ * ∑ q : Fin (2 * n), dbar q (fun y => (Gden hkt e y : ℂ) * W y q) z

/-- Divergence of `G · H⁻¹ · β` equals `∑_{p,q} H⁻¹_{q,p} (∂̄_q β_p + θ_q β_p)`. -/
lemma divG_Hinv_mul (hkt : HKT n M) (e : Chart n M) {z : Coordinates n} (hz : z ∈ e.val.target)
    {β : Coordinates n → Fin (2 * n) → ℂ}
    (hβ : ∀ p, DifferentiableAt ℝ (fun y => β y p) z) :
    divG hkt e (fun y q => ∑ p : Fin (2 * n), (Hmat hkt e y)⁻¹ q p * β y p) z =
      ∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
        (Hmat hkt e z)⁻¹ q p * (dbar q (fun y => β y p) z + thetaBar hkt e z q * β z p) := by
  have hU := e.val.open_target
  have hGpos := (Hmat_det_eq_Gden hkt e hz).2
  have hGne : (Gden hkt e z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hGpos.ne'
  have hunit := Hmat_isUnit_det hkt e hz
  have hdH : ∀ a b, DifferentiableAt ℝ (fun y => Hmat hkt e y a b) z := fun a b =>
    ((contDiffOn_Hmat hkt e a b).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hdG : DifferentiableAt ℝ (fun y => (Gden hkt e y : ℂ)) z :=
    ((𝒢.contDiff.comp_contDiffOn                 (contDiffOn_Gden hkt e)).contDiffAt
      (hU.mem_nhds hz)).differentiableAt (by simp)
  have hdInv : ∀ a b, DifferentiableAt ℝ (fun y => (Hmat hkt e y)⁻¹ a b) z :=
    fun a b => differentiableAt_matrix_inv hdH hunit a b
  -- Identity: `(1/G) ∑_q dbar q (G * H⁻¹_{q,p}) = ∑_q H⁻¹_{q,p} * θ_q`
  have hdivH : ∀ p : Fin (2 * n),
      ((Gden hkt e z : ℂ))⁻¹ *
        ∑ q : Fin (2 * n), dbar q (fun y => (Gden hkt e y : ℂ) * (Hmat hkt e y)⁻¹ q p) z =
      ∑ q : Fin (2 * n), (Hmat hkt e z)⁻¹ q p * thetaBar hkt e z q := by
    intro p
    have hHerm : ∀ y ∈ e.val.target, ∀ a b, conj (Hmat hkt e y a b) = Hmat hkt e y b a := by
      intro y hy a b
      simpa [𝓊                         ] using
        congrFun (congrFun (Hmat_posDef hkt e hy).1 b) a
    have hHerm_dbar : ∀ q r s : Fin (2 * n),
        conj (dhol q (fun y => Hmat hkt e y s r) z) = dbar q (fun y => Hmat hkt e y r s) z := by
      intro q r s
      rw [← dbar_conj q (hdH s r)]
      refine dbar_congr ?_
      filter_upwards [hU.mem_nhds hz] with y hy using hHerm y hy s r
    have hth_bar : ∀ r : Fin (2 * n),
        thetaBar hkt e z r = dbar r (fun y => (Gden hkt e y : ℂ)) z / (Gden hkt e z : ℂ) -
          ∑ q : Fin (2 * n), ∑ s : Fin (2 * n),
            (Hmat hkt e z)⁻¹ q s * dbar q (fun y => Hmat hkt e y s r) z := by
      intro r
      simp only [thetaBar, thetaHol, map_sub, map_div₀, map_sum, map_mul, 𝒬                  ]
      have hdGr : DifferentiableAt ℝ (Gden hkt e) z :=
        ((contDiffOn_Gden hkt e).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
      rw [conj_dhol_ofReal r hdGr]
      congr 1
      refine 𝒜                rfl fun q _ => 𝒜                rfl fun s _ => ?_
      have hinvH : conj ((Hmat hkt e z)⁻¹ s q) = (Hmat hkt e z)⁻¹ q s := by
        simpa [𝓊                         ] using
          congrFun (congrFun (Hmat_posDef hkt e hz).inv.1 q) s
      rw [hinvH, hHerm_dbar q s r]
    have hstep : ∀ q, dbar q (fun y => (Gden hkt e y : ℂ) * (Hmat hkt e y)⁻¹ q p) z =
        dbar q (fun y => (Gden hkt e y : ℂ)) z * (Hmat hkt e z)⁻¹ q p -
        (Gden hkt e z : ℂ) * ∑ r, ∑ s, (Hmat hkt e z)⁻¹ q r *
          dbar q (fun y => Hmat hkt e y r s) z * (Hmat hkt e z)⁻¹ s p := fun q => by
      rw [dbar_mul hdG (hdInv q p), dbar_matrix_inv q hdH hunit q p, mul_neg, sub_eq_add_neg]
    simp_rw [hstep, 𝓇                     , mul_sub, hth_bar, mul_sub, 𝓇                     ]
    congr 1
    · rw [𝒥             ]
      refine 𝒜                rfl fun q _ => ?_
      field_simp [hGne]
    · calc ((Gden hkt e z : ℂ))⁻¹ * ∑ q, (Gden hkt e z : ℂ) *
            ∑ r, ∑ s, (Hmat hkt e z)⁻¹ q r * dbar q (fun y => Hmat hkt e y r s) z *
              (Hmat hkt e z)⁻¹ s p
          = ∑ q, ∑ r, ∑ s, (Hmat hkt e z)⁻¹ q r * dbar q (fun y => Hmat hkt e y r s) z *
              (Hmat hkt e z)⁻¹ s p := by
            rw [𝒥             ]
            refine 𝒜                rfl fun q _ => inv_mul_cancel_left₀ hGne _
        _ = ∑ s, (Hmat hkt e z)⁻¹ s p *
              ∑ q, ∑ r, (Hmat hkt e z)⁻¹ q r * dbar q (fun y => Hmat hkt e y r s) z := by
            conv_lhs => arg 2; ext q; rw [𝒯              ]
            rw [𝒯              ]
            refine 𝒜                rfl fun s _ => ?_
            simp_rw [𝒥             ]
            refine 𝒜                rfl fun q _ => 𝒜                rfl fun r _ => by ring
  unfold divG
  have hexp : ∀ q : Fin (2 * n),
      dbar q (fun y => (Gden hkt e y : ℂ) * ∑ p, (Hmat hkt e y)⁻¹ q p * β y p) z =
        ∑ p, (dbar q (fun y => (Gden hkt e y : ℂ) * (Hmat hkt e y)⁻¹ q p) z * β z p +
          (Gden hkt e z : ℂ) * (Hmat hkt e z)⁻¹ q p * dbar q (fun y => β y p) z) := by
    intro q
    simp_rw [𝒥             , ← mul_assoc]
    rw [dbar_sum 𝒶           q (fun p y => (Gden hkt e y : ℂ) * (Hmat hkt e y)⁻¹ q p * β y p) z
      fun p _ => ((hdG.mul (hdInv q p)).mul (hβ p))]
    refine 𝒜                rfl fun p _ =>
      dbar_mul (φ := fun y => (Gden hkt e y : ℂ) * (Hmat hkt e y)⁻¹ q p)
        (hdG.mul (hdInv q p)) (hβ p)
  simp_rw [hexp]
  rw [𝒯              , 𝒥             ]
  refine 𝒜                rfl fun p _ => ?_
  rw [𝒳                     , mul_add]
  have h1 : ((Gden hkt e z : ℂ))⁻¹ *
      (∑ q, dbar q (fun y => (Gden hkt e y : ℂ) * (Hmat hkt e y)⁻¹ q p) z * β z p) =
      ∑ q, (Hmat hkt e z)⁻¹ q p * (thetaBar hkt e z q * β z p) := by
    rw [← 𝒴             , ← mul_assoc, hdivH p, 𝒴             ]
    refine 𝒜                rfl fun q _ => by ring
  have h2 : ((Gden hkt e z : ℂ))⁻¹ *
      (∑ q, (Gden hkt e z : ℂ) * (Hmat hkt e z)⁻¹ q p * dbar q (fun y => β y p) z) =
      ∑ q, (Hmat hkt e z)⁻¹ q p * dbar q (fun y => β y p) z := by
    rw [𝒥             ]
    refine 𝒜                rfl fun q _ => by rw [mul_assoc, inv_mul_cancel_left₀ hGne]
  rw [h1, h2, ← 𝒳                     ]
  refine 𝒜                rfl fun q _ => by ring

end LocalHKT


/-! ### Section 3: Holomorphic derivative regularity & Pointwise Zero-PDE Bochner Inequality -/

section BochnerPointwise

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]

/-- Every holomorphic `φ : (Fin m → ℂ) → ℂ` on an open set `U` has holomorphic partial
derivatives `dhol p φ` on `U` (by differentiating the 1D Cauchy integral formula). -/
lemma differentiableOn_dhol_of_holomorphic {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    {φ : (Fin m → ℂ) → ℂ} (hφ : DifferentiableOn ℂ φ U) (p : Fin m) :
    DifferentiableOn ℂ (dhol p φ) U := by
  intro z₀ hz₀
  obtain ⟨R, hR, hballU⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  set r : ℝ := R / 4
  have hr : 0 < r := by positivity
  have hcbU : Metric.closedBall z₀ (3 * r) ⊆ U := fun y hy =>
    hballU (lt_of_le_of_lt (Metric.mem_closedBall.mp hy) (by dsimp [r]; linarith))
  have hnorm_e : ‖(stdBasis p : Fin m → ℂ)‖ ≤ 1 :=
    pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun q => by
      by_cases h : q = p <;> simp [stdBasis, h]
  have hshift_mem : ∀ {y : Fin m → ℂ} {t : ℂ},
      y ∈ Metric.closedBall z₀ (2 * r) → ‖t‖ ≤ r → y + t • stdBasis p ∈ Metric.closedBall z₀ (3 * r) := by
    intro y t hy ht
    rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
    calc ‖y + t • stdBasis p - z₀‖ = ‖(y - z₀) + t • stdBasis p‖ := by congr 1; abel
      _ ≤ ‖y - z₀‖ + ‖t‖ * ‖(stdBasis p : Fin m → ℂ)‖ :=
          (norm_add_le _ _).trans (add_le_add_right (norm_smul _ _).le _)
      _ ≤ 2 * r + r * 1 := add_le_add hy (mul_le_mul_of_nonneg_left hnorm_e (norm_nonneg t) |>.trans (by linarith))
      _ = 3 * r := by ring
  -- Uniform bound on `‖φ‖` on compact `closedBall z₀ (3 * r)` gives uniform Cauchy bound on `‖fderiv ℂ φ‖` on `closedBall z₀ (2 * r)`!
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall z₀ (3 * r)).exists_bound_of_continuousOn
    (hφ.continuousOn.mono hcbU)
  set M₁ : ℝ := max M₀ 0
  have hM₁_nn : 0 ≤ M₁ := le_max_right _ _
  have hfd_bound : ∀ y ∈ Metric.closedBall z₀ (2 * r), ‖fderiv ℂ φ y‖ ≤ (m : ℝ) * (M₁ / r) := by
    intro y hy
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    have hyU : y ∈ U := hcbU (Metric.closedBall_subset_closedBall (by linarith) hy)
    have hfd := hφ.differentiableAt (hU.mem_nhds hyU)
    have hexp : fderiv ℂ φ y v = ∑ q : Fin m, v q * fderiv ℂ φ y (stdBasis q) := by
      have hv : v = ∑ q : Fin m, v q • stdBasis q := by
        ext i; simp [𝓁               , stdBasis, Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, smul_eq_mul]
    have hq_le : ∀ q : Fin m, ‖fderiv ℂ φ y (stdBasis q)‖ ≤ M₁ / r := by
      intro q
      have hne_q : ‖(stdBasis q : Fin m → ℂ)‖ ≤ 1 :=
        pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i => by
          by_cases h : i = q <;> simp [stdBasis, h]
      let g : ℂ → ℂ := fun t => φ (y + t • stdBasis q)
      have hgd : ∀ t ∈ Metric.ball (0 : ℂ) (3 * r / 2), DifferentiableAt ℂ g t := by
        intro t ht
        have hmem : y + t • stdBasis q ∈ U := hballU (by
          rw [Metric.mem_ball, dist_eq_norm]
          have hy' : ‖y - z₀‖ ≤ 2 * r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
          have ht' : ‖t‖ < 3 * r / 2 := by simpa using Metric.mem_ball.mp ht
          calc ‖y + t • stdBasis q - z₀‖ = ‖(y - z₀) + t • stdBasis q‖ := by congr 1; abel
            _ ≤ ‖y - z₀‖ + ‖t‖ * ‖(stdBasis q : Fin m → ℂ)‖ :=
                (norm_add_le _ _).trans (add_le_add_right (norm_smul _ _).le _)
            _ ≤ 2 * r + ‖t‖ * 1 := add_le_add hy' (mul_le_mul_of_nonneg_left hne_q (norm_nonneg t))
            _ < 4 * r := by linarith
            _ = R := by dsimp [r]; ring)
        have hlin : HasDerivAt (fun s : ℂ => y + s • stdBasis q) (stdBasis q) t := by
          simpa using (hasDerivAt_id t).smul_const (stdBasis q) |>.const_add y
        exact ((hφ.differentiableAt (hU.mem_nhds hmem)).hasFDerivAt.comp_hasDerivAt t hlin).differentiableAt
      have hg_d0 : HasDerivAt g (fderiv ℂ φ y (stdBasis q)) 0 := by
        have hlin : HasDerivAt (fun s : ℂ => y + s • stdBasis q) (stdBasis q) 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).smul_const (stdBasis q) |>.const_add y
        exact HasFDerivAt.comp_hasDerivAt 0 (by simpa using hfd.hasFDerivAt) hlin
      have hcd_eq : deriv g 0 = 𝕁              r g 0 := by
        symm
        exact 𝓖                                                                         
          Metric.isOpen_ball (Metric.closedBall_subset_ball (by linarith))
          (fun t ht => (hgd t ht).differentiableWithinAt) (Metric.mem_ball_self hr)
      rw [← hg_d0.deriv, hcd_eq]
      refine 𝔵                      hr fun t ht => ?_
      have ht' : ‖t‖ ≤ r := le_of_eq (by simpa using Metric.mem_sphere.mp ht)
      have hm : y + t • stdBasis q ∈ Metric.closedBall z₀ (3 * r) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hy' : ‖y - z₀‖ ≤ 2 * r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hy
        calc ‖y + t • stdBasis q - z₀‖ = ‖(y - z₀) + t • stdBasis q‖ := by congr 1; abel
          _ ≤ ‖y - z₀‖ + ‖t‖ * ‖(stdBasis q : Fin m → ℂ)‖ :=
              (norm_add_le _ _).trans (add_le_add_right (norm_smul _ _).le _)
          _ ≤ 2 * r + r * 1 := add_le_add hy' ((mul_le_mul_of_nonneg_left hne_q (norm_nonneg t)).trans (by linarith))
          _ = 3 * r := by ring
      exact (hM₀ _ hm).trans (le_max_left _ _)
    rw [hexp]
    calc ‖∑ q : Fin m, v q * fderiv ℂ φ y (stdBasis q)‖
        ≤ ∑ q : Fin m, ‖v q‖ * ‖fderiv ℂ φ y (stdBasis q)‖ :=
          (norm_sum_le _ _).trans (𝓫                 fun q _ => (norm_mul _ _).le)
      _ ≤ ∑ _q : Fin m, ‖v‖ * (M₁ / r) :=
          𝓫                 fun q _ => mul_le_mul (norm_le_pi_norm v q) (hq_le q)
            (norm_nonneg _) (norm_nonneg v)
      _ = (m : ℝ) * (M₁ / r) * ‖v‖ := by simp [𝕔               ]; ring
  -- Represent `dhol p φ y` for `y ∈ ball z₀ r` as the Cauchy circle integral and differentiate under `∫`!
  let kern : ℝ → ℂ := fun θ => deriv (circleMap 0 r) θ * ((circleMap 0 r θ) ^ 2)⁻¹
  let F : (Fin m → ℂ) → ℝ → ℂ := fun y θ => kern θ * φ (y + circleMap 0 r θ • stdBasis p)
  have hrep : ∀ y ∈ Metric.ball z₀ r,
      dhol p φ y = (2 * Real.pi * Complex.I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F y θ := by
    intro y hy
    have hyU : y ∈ U := hcbU (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy))
    rw [dhol_of_differentiableAt_complex p (hφ.differentiableAt (hU.mem_nhds hyU))]
    let g : ℂ → ℂ := fun t => φ (y + t • stdBasis p)
    have hgd : ∀ t ∈ Metric.ball (0 : ℂ) (3 * r / 2), DifferentiableAt ℂ g t := by
      intro t ht
      have hmem : y + t • stdBasis p ∈ U := hballU (by
        rw [Metric.mem_ball, dist_eq_norm]
        have hy' : ‖y - z₀‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hy
        have ht' : ‖t‖ < 3 * r / 2 := by simpa using Metric.mem_ball.mp ht
        calc ‖y + t • stdBasis p - z₀‖ = ‖(y - z₀) + t • stdBasis p‖ := by congr 1; abel
          _ ≤ ‖y - z₀‖ + ‖t‖ * ‖(stdBasis p : Fin m → ℂ)‖ :=
              (norm_add_le _ _).trans (add_le_add_right (norm_smul _ _).le _)
          _ ≤ ‖y - z₀‖ + ‖t‖ * 1 := add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm_e (norm_nonneg t))
          _ < 4 * r := by linarith
          _ = R := by dsimp [r]; ring)
      have hlin : HasDerivAt (fun s : ℂ => y + s • stdBasis p) (stdBasis p) t := by
        simpa using (hasDerivAt_id t).smul_const (stdBasis p) |>.const_add y
      exact ((hφ.differentiableAt (hU.mem_nhds hmem)).hasFDerivAt.comp_hasDerivAt t hlin).differentiableAt
    have hg0 : HasDerivAt g (fderiv ℂ φ y (stdBasis p)) 0 := by
      have hlin : HasDerivAt (fun s : ℂ => y + s • stdBasis p) (stdBasis p) 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const (stdBasis p) |>.const_add y
      exact HasFDerivAt.comp_hasDerivAt 0 (by simpa using (hφ.differentiableAt (hU.mem_nhds hyU)).hasFDerivAt) hlin
    have hcau := 𝓖                                                                         
      Metric.isOpen_ball (Metric.closedBall_subset_ball (by linarith))
      (fun t ht => (hgd t ht).differentiableWithinAt) (Metric.mem_ball_self hr)
    rw [← hg0.deriv, ← hcau, circleIntegral]
    simp only [F, kern, g, sub_zero, smul_eq_mul, mul_assoc]
  have hkern_cont : Continuous kern := by
    have hd : deriv (circleMap 0 r) = fun θ => circleMap 0 r θ * Complex.I := by
      ext θ; exact deriv_circleMap 0 r θ
    simp only [kern, hd]
    exact ((continuous_circleMap 0 r).mul continuous_const).mul
      (((continuous_circleMap 0 r).pow 2).inv₀ fun θ =>
        pow_ne_zero 2 (circleMap_ne_center hr.ne'))
  have hkern_norm : ∀ θ : ℝ, ‖kern θ‖ = r⁻¹ := fun θ => by
    simp only [kern, deriv_circleMap, norm_mul, norm_inv, norm_pow, norm_circleMap_zero,
      𝔶             , mul_one, abs_of_pos hr]
    field_simp [hr.ne']
  let F' : (Fin m → ℂ) → ℝ → ((Fin m → ℂ) →L[ℂ] ℂ) := fun y θ =>
    kern θ • fderiv ℂ φ (y + circleMap 0 r θ • stdBasis p)
  set B : ℝ := r⁻¹ * ((m : ℝ) * (M₁ / r))
  have hF_df : ∀ y ∈ Metric.ball z₀ r, ∀ θ : ℝ, HasFDerivAt (fun x => F x θ) (F' y θ) y := by
    intro y hy θ
    have hm : y + circleMap 0 r θ • stdBasis p ∈ U := hcbU (hshift_mem
      (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy))
      (by simp [abs_of_pos hr]))
    have htr : HasFDerivAt (fun x : Fin m → ℂ => x + circleMap 0 r θ • stdBasis p)
        (ContinuousLinearMap.id ℂ _) y := (hasFDerivAt_id y).add_const _
    have h1 := ((hφ.differentiableAt (hU.mem_nhds hm)).hasFDerivAt.comp y htr)
    simpa [F, F', ContinuousLinearMap.comp_id] using h1.const_mul (kern θ)
  have hF_cont : ∀ y ∈ Metric.ball z₀ r, Continuous (F y) := fun y hy =>
    hkern_cont.mul ((hφ.continuousOn.mono hcbU).comp_continuous
      (continuous_const.add ((continuous_circleMap 0 r).smul continuous_const)) fun θ =>
        hshift_mem (Metric.closedBall_subset_closedBall (by linarith)
          (Metric.ball_subset_closedBall hy)) (by simp [abs_of_pos hr]))
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (𝔐        0 (2 * Real.pi))) := by
    -- `F' z₀ θ` is the pointwise limit of continuous difference quotients along each basis vector!
    have hca : ∀ q : Fin m, AEStronglyMeasurable (fun θ => F' z₀ θ (stdBasis q))
        (volume.restrict (𝔐        0 (2 * Real.pi))) := fun q => by
      let dq : ℕ → ℝ → ℂ := fun k θ => kern θ * ((k + 1 : ℂ) *
        (φ (z₀ + circleMap 0 r θ • stdBasis p + (((k : ℝ) + 1)⁻¹ : ℂ) • stdBasis q) -
          φ (z₀ + circleMap 0 r θ • stdBasis p)))
      have hlim : ∀ θ : ℝ, 𝓌              (fun k : ℕ => dq k θ) 𝓎           
          (𝓝 (F' z₀ θ (stdBasis q))) := fun θ => by
        have hm : z₀ + circleMap 0 r θ • stdBasis p ∈ U := hcbU (hshift_mem
          (Metric.mem_closedBall_self (by linarith)) (by simp [abs_of_pos hr]))
        have hd : HasDerivAt (fun s : ℂ => φ (z₀ + circleMap 0 r θ • stdBasis p + s • stdBasis q))
            (fderiv ℂ φ (z₀ + circleMap 0 r θ • stdBasis p) (stdBasis q)) 0 := by
          have hl : HasDerivAt (fun s : ℂ => z₀ + circleMap 0 r θ • stdBasis p + s • stdBasis q)
              (stdBasis q) 0 := by
            simpa using ((hasDerivAt_id (0 : ℂ)).smul_const (stdBasis q)).const_add (z₀ + circleMap 0 r θ • stdBasis p)
          exact HasFDerivAt.comp_hasDerivAt 0 (by simpa using (hφ.differentiableAt (hU.mem_nhds hm)).hasFDerivAt) hl
        have hinv : 𝓌              (fun k : ℕ => (((k : ℝ) + 1)⁻¹ : ℂ)) 𝓎            (𝓝[≠] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa [𝔈                ] using (𝔀.continuousAt.tendsto.comp                        
              (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))))
            (𝓂                           fun k => by
              simp only [Set.mem_compl_iff, Set.mem_singleton_iff, inv_eq_zero]
              exact_mod_cast Nat.succ_ne_zero k)
        have hst := (hasDerivAt_iff_tendsto_slope.mp hd).comp hinv
        refine tendsto_const_nhds.mul (hst.congr fun k => ?_)
        simp [slope_def_field, 𝒱                  , div_eq_inv_mul]
      obtain ⟨N, hN⟩ := exists_nat_gt r⁻¹
      refine aestronglyMeasurable_of_tendsto_ae 𝓎            (f := fun k => dq (k + N)) (fun k => ?_)
        (ae_of_all _ fun θ => (hlim θ).comp (tendsto_add_atTop_nat N))
      have hkr : (((k + N : ℕ) : ℝ) + 1)⁻¹ ≤ r := by
        rw [inv_le_comm₀ (by positivity) hr]
        exact hN.le.trans (by exact_mod_cast Nat.le_trans (Nat.le_add_left N k) (Nat.le_succ _))
      set j : ℕ := k + N
      have hkr' : ((j : ℝ) + 1)⁻¹ ≤ r := hkr
      refine (hkern_cont.mul (continuous_const.mul (Continuous.sub ?_ ?_))).aestronglyMeasurable
      · refine (hφ.continuousOn.mono hcbU).comp_continuous
          ((continuous_const.add ((continuous_circleMap 0 r).smul continuous_const)).add continuous_const)
          fun θ => ?_
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hnq : ‖(stdBasis q : Fin m → ℂ)‖ ≤ 1 :=
          pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i => by
            by_cases h : i = q <;> simp [stdBasis, h]
        calc ‖z₀ + circleMap 0 r θ • stdBasis p + (((j : ℝ) + 1)⁻¹ : ℂ) • stdBasis q - z₀‖
            = ‖circleMap 0 r θ • stdBasis p + (((j : ℝ) + 1)⁻¹ : ℂ) • stdBasis q‖ := by congr 1; abel
          _ ≤ ‖circleMap 0 r θ‖ * ‖(stdBasis p : Fin m → ℂ)‖ +
              ‖(((j : ℝ) + 1)⁻¹ : ℂ)‖ * ‖(stdBasis q : Fin m → ℂ)‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_smul _ _).le (norm_smul _ _).le)
          _ ≤ r * 1 + r * 1 := by
              have hkn : ‖(((j : ℝ) + 1)⁻¹ : ℂ)‖ = ((j : ℝ) + 1)⁻¹ := by
                rw [norm_inv, ← 𝔍                 , ← 𝓜                 , 𝔴                      (by positivity)]
              rw [norm_circleMap_zero, abs_of_pos hr, hkn]
              exact add_le_add (mul_le_mul_of_nonneg_left hnorm_e hr.le)
                ((mul_le_mul_of_nonneg_left hnq (by positivity)).trans (by linarith))
          _ ≤ 3 * r := by linarith
      · exact (hφ.continuousOn.mono hcbU).comp_continuous
          (continuous_const.add ((continuous_circleMap 0 r).smul continuous_const)) fun θ =>
            hshift_mem (Metric.mem_closedBall_self (by linarith)) (by simp [abs_of_pos hr])
    -- Rewrite via `Filter.atTop` eventually so the `hkr` branch always holds!
    have heqF : F' z₀ = fun θ => ∑ q : Fin m, F' z₀ θ (stdBasis q) •
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) q := by
      ext θ v
      have hv : v = ∑ q : Fin m, v q • stdBasis q := by ext i; simp [𝓁               , stdBasis, Pi.single_apply]
      conv_lhs => rw [hv]
      simp [map_sum, map_smul, smul_eq_mul, mul_comm]
    rw [heqF]
    exact 𝕛                                   𝒶           fun q _ => (hca q).smul_const _
  have hF'_bd : ∀ᵐ θ ∂(volume.restrict (𝔐        0 (2 * Real.pi))),
      ∀ y ∈ Metric.ball z₀ r, ‖F' y θ‖ ≤ B := ae_of_all _ fun θ y hy => by
    simp only [F', norm_smul, hkern_norm θ]
    have hym : y + circleMap 0 r θ • stdBasis p ∈ Metric.closedBall z₀ (2 * r) := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hy' : ‖y - z₀‖ ≤ r := by
        have := Metric.ball_subset_closedBall hy
        rwa [Metric.mem_closedBall, dist_eq_norm] at this
      calc ‖y + circleMap 0 r θ • stdBasis p - z₀‖
          = ‖(y - z₀) + circleMap 0 r θ • stdBasis p‖ := by congr 1; abel
        _ ≤ ‖y - z₀‖ + ‖circleMap 0 r θ‖ * ‖(stdBasis p : Fin m → ℂ)‖ :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_smul _ _).le)
        _ ≤ r + r * 1 := by
            rw [norm_circleMap_zero, abs_of_pos hr]
            exact add_le_add hy' (mul_le_mul_of_nonneg_left hnorm_e hr.le)
        _ = 2 * r := by ring
    exact mul_le_mul_of_nonneg_left (hfd_bound _ hym) (inv_nonneg.mpr hr.le)
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have huIoc : 𝔐        (0 : ℝ) (2 * Real.pi) = Set.Ioc 0 (2 * Real.pi) := Set.uIoc_of_le h2pi
  rw [huIoc] at hF'_meas hF'_bd
  have hB_int : Integrable (fun _ : ℝ => B) (volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne) (hC := 𝓶                 )
  have hint_diff : DifferentiableAt ℂ (fun y => ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), F y θ) z₀ :=
    (hasFDerivAt_integral_of_dominated_of_fderiv_le
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
      (𝔃                        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
        fun y hy => (hF_cont y hy).aestronglyMeasurable)
      ((hF_cont z₀ (Metric.mem_ball_self hr)).integrableOn_Ioc)
      hF'_meas hF'_bd hB_int
      (ae_of_all _ fun θ y hy => hF_df y hy θ)).differentiableAt
  exact ((hint_diff.const_mul (2 * Real.pi * Complex.I)⁻¹).congr_of_eventuallyEq
    (𝔃                        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
      fun y hy => by rw [hrep y hy, intervalIntegral.integral_of_le h2pi])).differentiableWithinAt

/-- Every holomorphic function `φ : (Fin m → ℂ) → ℂ` on an open set `U` is `C^∞` over `ℂ`
(by induction using `differentiableOn_dhol_of_holomorphic`). -/
lemma contDiffOn_of_holomorphic {m : ℕ} {U : Set (Fin m → ℂ)} (hU : IsOpen U)
    {φ : (Fin m → ℂ) → ℂ} (hφ : DifferentiableOn ℂ φ U) :
    ContDiffOn ℂ ∞ φ U := by
  refine contDiffOn_infty.mpr fun k => ?_
  induction k generalizing φ with
  | zero => exact contDiffOn_zero.mpr hφ.continuousOn
  | succ k ih =>
    refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := (k : ℕ∞)) hU).mpr ⟨hφ, by simp, ?_⟩
    let pr : Fin m → (Fin m → ℂ) →L[ℂ] ℂ := fun q =>
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) q
    refine (ContDiffOn.sum (s := (𝒶           : Finset (Fin m))) fun q _ =>
      (ih (differentiableOn_dhol_of_holomorphic hU hφ q)).smul
        (contDiffOn_const (c := pr q))).congr fun z hz => ?_
    ext v
    have hv : v = ∑ q : Fin m, v q • stdBasis q := by ext i; simp [𝓁               , stdBasis, Pi.single_apply]
    have hd := hφ.differentiableAt (hU.mem_nhds hz)
    conv_lhs => rw [hv]
    simp [pr, map_sum, map_smul, smul_eq_mul, mul_comm, dhol_of_differentiableAt_complex _ hd]

/-- Local norm-squared `F_e(z) = ‖s_e(z)‖² / G_e(z) ≥ 0`. -/
noncomputable def Floc (hkt : HKT n M) (s : Chart n M → Coordinates n → ℂ)
    (e : Chart n M) (z : Coordinates n) : ℝ :=
  𝒲              (s e z) / Gden hkt e z

/-- Regularized square root `v_{e,ε}(z) = √(F_e(z) + ε) > 0`. -/
noncomputable def vloc (hkt : HKT n M) (s : Chart n M → Coordinates n → ℂ)
    (ε : ℝ) (e : Chart n M) (z : Coordinates n) : ℝ :=
  𝒪         (Floc hkt s e z + ε)

/-- Regularized ratio `u_{e,ε}(z) = F_e(z) / (F_e(z) + ε) ∈ [0, 1)`. -/
noncomputable def uloc (hkt : HKT n M) (s : Chart n M → Coordinates n → ℂ)
    (ε : ℝ) (e : Chart n M) (z : Coordinates n) : ℝ :=
  Floc hkt s e z / (Floc hkt s e z + ε)

/-- The single global `(1,0)`-covector `β_{ε, p} = (3 - u) ∂_p v + (1 + u) v θh_p`. -/
noncomputable def betaEps (hkt : HKT n M) (s : Chart n M → Coordinates n → ℂ)
    (ε : ℝ) (e : Chart n M) (z : Coordinates n) (p : Fin (2 * n)) : ℂ :=
  ((3 - uloc hkt s ε e z : ℝ) : ℂ) * dhol p (fun y => (vloc hkt s ε e y : ℂ)) z +
    ((1 + uloc hkt s ε e z : ℝ) * vloc hkt s ε e z : ℝ) * thetaHol hkt e z p

/-- The single global `(0,1)`-vector field `W_{ε, q} = ∑_p H⁻¹_{q, p} β_{ε, p}`. -/
noncomputable def WEps (hkt : HKT n M) (s : Chart n M → Coordinates n → ℂ)
    (ε : ℝ) (e : Chart n M) (z : Coordinates n) (q : Fin (2 * n)) : ℂ :=
  ∑ p : Fin (2 * n), (Hmat hkt e z)⁻¹ q p * betaEps hkt s ε e z p

/-- The regularized modified Lee form `th_{ε, p} = θh_p + (∂_p v) / v`. -/
noncomputable def tHolEps (hkt : HKT n M) (s : Chart n M → Coordinates n → ℂ)
    (ε : ℝ) (e : Chart n M) (z : Coordinates n) (p : Fin (2 * n)) : ℂ :=
  thetaHol hkt e z p + dhol p (fun y => (vloc hkt s ε e y : ℂ)) z / (vloc hkt s ε e z : ℂ)

/-- Smooth `ε`-independent geometric bound `C₀(e, z)` controlling the `O(√ε)` remainder. -/
noncomputable def C0loc (hkt : HKT n M) (e : Chart n M) (z : Coordinates n) : ℝ :=
  (ipMat (Hmat hkt e z)⁻¹ (thetaHol hkt e z) (thetaHol hkt e z)).re +
  (2 : ℝ)⁻¹ * |(∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
    (Hmat hkt e z)⁻¹ q p * dhol p (dbar q (fun y => (𝓋        (Gden hkt e y) : ℂ))) z).re| +
  |(∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
      (Hmat hkt e z)⁻¹ q p * dbar q (fun y => thetaHol hkt e y p) z +
    ipMat (Hmat hkt e z)⁻¹ (thetaHol hkt e z) (thetaHol hkt e z)).re|

/-- **The Zero-PDE Pointwise Bochner-Square-Root Inequality**:
for every `ε > 0` and `z ∈ e.val.target`,
`u · v · ‖th_ε‖²_{H⁻¹} ≤ Re(div_G W_ε) + √ε · C₀`. -/
lemma pointwise_bochner_sqrt (hkt : HKT n M) {s : Chart n M → Coordinates n → ℂ}
    (hs : IsCanonicalSection s) {ε : ℝ} (hε : 0 < ε) (e : Chart n M)
    {z : Coordinates n} (hz : z ∈ e.val.target) :
    uloc hkt s ε e z * vloc hkt s ε e z *
      (ipMat (Hmat hkt e z)⁻¹ (tHolEps hkt s ε e z) (tHolEps hkt s ε e z)).re ≤
      (divG hkt e (WEps hkt s ε e) z).re + 𝒪         ε * C0loc hkt e z := by
  have hU := e.val.open_target
  have hHpos := Hmat_posDef hkt e hz
  have hApos := hHpos.inv
  have hAherm := hApos.1
  have hGpos_all : ∀ y ∈ e.val.target, 0 < Gden hkt e y :=
    fun y hy => (Hmat_det_eq_Gden hkt e hy).2
  have hGpos := hGpos_all z hz
  have hGne : (Gden hkt e z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hGpos.ne'
  have hF_nn : ∀ y ∈ e.val.target, 0 ≤ Floc hkt s e y := fun y hy =>
    div_nonneg (𝒵                     _) (hGpos_all y hy).le
  have hFe_pos : ∀ y ∈ e.val.target, 0 < Floc hkt s e y + ε := fun y hy =>
    add_pos_of_nonneg_of_pos (hF_nn y hy) hε
  have hv_pos : 0 < vloc hkt s ε e z := 𝓭.mpr             (hFe_pos z hz)
  have hv_ne : (vloc hkt s ε e z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
  have hv_sq : vloc hkt s ε e z ^ 2 = Floc hkt s e z + ε :=
    𝔢            (hFe_pos z hz).le
  -- Differentiability of `s e`, `dhol p (s e)`, `G`, `F`, `v`, `u`, `θh`
  have hds_hol : ∀ p, DifferentiableOn ℂ (dhol p (s e)) e.val.target :=
    fun p => differentiableOn_dhol_of_holomorphic hU (hs.1 e) p
  have hs_diffC : ∀ y ∈ e.val.target, DifferentiableAt ℂ (s e) y :=
    fun y hy => (hs.1 e).differentiableAt (hU.mem_nhds hy)
  have hs_diffR : ∀ y ∈ e.val.target, DifferentiableAt ℝ (s e) y :=
    fun y hy => (hs_diffC y hy).restrictScalars ℝ
  have hG_diffR : ∀ y ∈ e.val.target, DifferentiableAt ℝ (Gden hkt e) y := fun y hy =>
    ((contDiffOn_Gden hkt e).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hF_diffR : ∀ y ∈ e.val.target, DifferentiableAt ℝ (Floc hkt s e) y := fun y hy => by
    have hnsq : DifferentiableAt ℝ (fun w => 𝒲              (s e w)) y := by
      have : (fun w => 𝒲              (s e w)) = fun w => (s e w).re ^ 2 + (s e w).im ^ 2 := by
        ext w; simp [𝓳                   , sq]
      rw [this]
      exact ((𝒷.differentiableAt.comp             y (hs_diffR y hy)).pow 2).add
        ((𝔁.differentiableAt.comp             y (hs_diffR y hy)).pow 2)
    exact diffAt_divR hnsq (hG_diffR y hy) (hGpos_all y hy).ne'
  have hv_diffR : ∀ y ∈ e.val.target, DifferentiableAt ℝ (vloc hkt s ε e) y := fun y hy =>
    (𝓧                    (hFe_pos y hy).ne').differentiableAt.comp y
      ((hF_diffR y hy).add (differentiableAt_const ε))
  have hu_diffR : ∀ y ∈ e.val.target, DifferentiableAt ℝ (uloc hkt s ε e) y := fun y hy =>
    diffAt_divR (hF_diffR y hy) ((hF_diffR y hy).add (differentiableAt_const ε)) (hFe_pos y hy).ne'
  -- Set `E_p(y) := ∂_p s(y) - s(y) · (∂_p G(y)) / G(y)`
  let E : Coordinates n → Fin (2 * n) → ℂ := fun y p =>
    dhol p (s e) y - s e y * (dhol p (fun w => (Gden hkt e w : ℂ)) y / (Gden hkt e y : ℂ))
  -- Formula for `∂_p F`: `dhol p F y = conj(s y) * (G y)⁻¹ * E y p`
  have hdhol_F : ∀ y ∈ e.val.target, ∀ p : Fin (2 * n),
      dhol p (fun w => (Floc hkt s e w : ℂ)) y =
        conj (s e y) * ((Gden hkt e y : ℂ))⁻¹ * E y p := by
    intro y hy p
    have hGy : (Gden hkt e y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hGpos_all y hy).ne'
    have hGc : DifferentiableAt ℝ (fun w => (Gden hkt e w : ℂ)) y :=
      𝒢.differentiableAt.comp                 y (hG_diffR y hy)
    have hfeq : (fun w => (Floc hkt s e w : ℂ)) =
        fun w => (s e w * conj (s e w)) / (Gden hkt e w : ℂ) := by
      ext w; simp [Floc, 𝒿               ]
    have hcsy : DifferentiableAt ℝ (fun w => conj (s e w)) y := 𝒩.differentiableAt.comp               y (hs_diffR y hy)
    rw [hfeq, dhol_div (φ := fun w => s e w * conj (s e w)) ((hs_diffR y hy).mul hcsy) hGc hGy, dhol_mul (hs_diffR y hy) hcsy,
      dhol_conj p (hs_diffR y hy), dbar_of_differentiableAt_complex p (hs_diffC y hy)]
    simp only [map_zero, mul_zero, add_zero, E]
    field_simp [hGy]
  -- Formula for `∂̄_q (E · p)` at `z`: `= -s z * dbar q (dhol p (log G)) z`
  have hdbar_E : ∀ p q : Fin (2 * n),
      DifferentiableAt ℝ (fun y => E y p) z ∧
      dbar q (fun y => E y p) z =
        -s e z * dhol p (dbar q (fun y => (𝓋        (Gden hkt e y) : ℂ))) z := by
    intro p q
    have hlog_cd : ContDiffOn ℝ ∞ (fun y => (𝓋        (Gden hkt e y) : ℂ)) e.val.target :=
      𝒢.contDiff.comp_contDiffOn                
        ((contDiffOn_Gden hkt e).log fun y hy => (hGpos_all y hy).ne')
    have hdl_ev : (fun y => dhol p (fun w => (Gden hkt e w : ℂ)) y / (Gden hkt e y : ℂ)) =ᶠ[𝓝 z]
        dhol p (fun y => (𝓋        (Gden hkt e y) : ℂ)) := by
      filter_upwards [hU.mem_nhds hz] with y hy using (dhol_log p (hG_diffR y hy) (hGpos_all y hy)).symm
    have hdl_diff : DifferentiableAt ℝ
        (fun y => dhol p (fun w => (Gden hkt e w : ℂ)) y / (Gden hkt e y : ℂ)) z :=
      (((contDiffOn_dhol hU p hlog_cd).contDiffAt (hU.mem_nhds hz)).differentiableAt
        (by simp)).congr_of_eventuallyEq hdl_ev
    have hsp_C : DifferentiableAt ℂ (dhol p (s e)) z := (hds_hol p).differentiableAt (hU.mem_nhds hz)
    have hmul_sd : DifferentiableAt ℝ (fun y => s e y * (dhol p (fun w => (Gden hkt e w : ℂ)) y / (Gden hkt e y : ℂ))) z :=
      (hs_diffR z hz).mul hdl_diff
    refine ⟨(hsp_C.restrictScalars ℝ).sub hmul_sd, ?_⟩
    rw [dbar_sub (hsp_C.restrictScalars ℝ) hmul_sd,
      dbar_of_differentiableAt_complex q hsp_C, zero_sub,
      dbar_mul (hs_diffR z hz) hdl_diff, dbar_of_differentiableAt_complex q (hs_diffC z hz),
      zero_mul, zero_add, dbar_congr hdl_ev,
      ← dhol_dbar_comm p q ((hlog_cd.contDiffAt (hU.mem_nhds hz)).of_le (by decide)), neg_mul]
  -- Formula for `∂̄_q (∂_p F)` at `z`: `G⁻¹ * E p * conj(E q) - F * ∂_p ∂̄_q (log G)`
  have hdbar_dholF : ∀ p q : Fin (2 * n),
      DifferentiableAt ℝ (dhol p (fun w => (Floc hkt s e w : ℂ))) z ∧
      dbar q (dhol p (fun w => (Floc hkt s e w : ℂ))) z =
        ((Gden hkt e z : ℂ))⁻¹ * (E z p * conj (E z q)) -
          (Floc hkt s e z : ℂ) * dhol p (dbar q (fun y => (𝓋        (Gden hkt e y) : ℂ))) z := by
    intro p q
    have hev : dhol p (fun w => (Floc hkt s e w : ℂ)) =ᶠ[𝓝 z]
        fun y => conj (s e y) * ((Gden hkt e y : ℂ))⁻¹ * E y p := by
      filter_upwards [hU.mem_nhds hz] with y hy using hdhol_F y hy p
    have hcs : DifferentiableAt ℝ (fun y => conj (s e y)) z :=
      𝒩.differentiableAt.comp               z (hs_diffR z hz)
    have hGc : DifferentiableAt ℝ (fun y => (Gden hkt e y : ℂ)) z :=
      𝒢.differentiableAt.comp                 z (hG_diffR z hz)
    have hGi : DifferentiableAt ℝ (fun y => ((Gden hkt e y : ℂ))⁻¹) z := hGc.inv hGne
    have hcsGi : DifferentiableAt ℝ (fun y => conj (s e y) * ((Gden hkt e y : ℂ))⁻¹) z := hcs.mul hGi
    have hEp := (hdbar_E p q).1
    refine ⟨(hcsGi.mul hEp).congr_of_eventuallyEq hev, ?_⟩
    rw [dbar_congr hev, dbar_mul hcsGi hEp, dbar_mul hcs hGi,
      dbar_conj q (hs_diffR z hz), dbar_inv hGc hGne, (hdbar_E p q).2,
      ← conj_dhol_ofReal q (hG_diffR z hz)]
    have hFdef : (Floc hkt s e z : ℂ) = s e z * conj (s e z) / (Gden hkt e z : ℂ) := by
      simp [Floc, 𝒿               ]
    rw [hFdef]
    simp only [E, map_sub, map_mul, map_div₀, 𝒬                  ]
    field_simp [hGne]
    ring
  -- Formulas for `dv`, `ddv`, `du`
  have hdhol_v : ∀ y ∈ e.val.target, ∀ p : Fin (2 * n),
      dhol p (fun w => (vloc hkt s ε e w : ℂ)) y =
        dhol p (fun w => (Floc hkt s e w : ℂ)) y / (2 * (vloc hkt s ε e y : ℂ)) := by
    intro y hy p
    have h1 := dhol_sqrt p (φ := fun w => Floc hkt s e w + ε) ((hF_diffR y hy).add (differentiableAt_const ε)) (hFe_pos y hy)
    have hadd : dhol p (fun w => ((Floc hkt s e w + ε : ℝ) : ℂ)) y =
        dhol p (fun w => (Floc hkt s e w : ℂ)) y := by
      simp_rw [𝓜                 ]
      rw [dhol_add (φ := fun w => (Floc hkt s e w : ℂ)) (𝒢.differentiableAt.comp                 y (hF_diffR y hy)) (differentiableAt_const _), dhol_const, add_zero]
    change dhol p (fun w => (𝒪         (Floc hkt s e w + ε) : ℂ)) y = _
    rw [h1, hadd]; rfl
  have hdbar_v : ∀ q : Fin (2 * n),
      dbar q (fun w => (vloc hkt s ε e w : ℂ)) z =
        conj (dhol q (fun w => (Floc hkt s e w : ℂ)) z) / (2 * (vloc hkt s ε e z : ℂ)) := by
    intro q
    rw [← conj_dhol_ofReal q (hv_diffR z hz), hdhol_v z hz q, map_div₀, map_mul, map_ofNat,
      𝒬                  ]
  have hdbar_dholv : ∀ p q : Fin (2 * n),
      DifferentiableAt ℝ (dhol p (fun w => (vloc hkt s ε e w : ℂ))) z ∧
      dbar q (dhol p (fun w => (vloc hkt s ε e w : ℂ))) z =
        dbar q (dhol p (fun w => (Floc hkt s e w : ℂ))) z / (2 * (vloc hkt s ε e z : ℂ)) -
        dhol p (fun w => (Floc hkt s e w : ℂ)) z *
          conj (dhol q (fun w => (Floc hkt s e w : ℂ)) z) /
          (4 * (vloc hkt s ε e z : ℂ) ^ 3) := by
    intro p q
    have hev : dhol p (fun w => (vloc hkt s ε e w : ℂ)) =ᶠ[𝓝 z]
        fun y => dhol p (fun w => (Floc hkt s e w : ℂ)) y / (2 * (vloc hkt s ε e y : ℂ)) := by
      filter_upwards [hU.mem_nhds hz] with y hy using hdhol_v y hy p
    have hdFp := (hdbar_dholF p q).1
    have h2v : DifferentiableAt ℝ (fun y => 2 * (vloc hkt s ε e y : ℂ)) z :=
      (𝒢.differentiableAt.comp                 z (hv_diffR z hz)).const_mul 2
    have h2v_ne : 2 * (vloc hkt s ε e z : ℂ) ≠ 0 := mul_ne_zero two_ne_zero hv_ne
    have hdv_q : DifferentiableAt ℝ (fun y => dhol p (fun w => (Floc hkt s e w : ℂ)) y / (2 * (vloc hkt s ε e y : ℂ))) z := by
      simp_rw [div_eq_mul_inv]; exact hdFp.mul (h2v.inv h2v_ne)
    refine ⟨hdv_q.congr_of_eventuallyEq hev, ?_⟩
    rw [dbar_congr hev, dbar_div (ψ := fun y => 2 * (vloc hkt s ε e y : ℂ)) hdFp h2v h2v_ne,
      dbar_const_mul q 2 (φ := fun y => (vloc hkt s ε e y : ℂ)) (𝒢.differentiableAt.comp                 z (hv_diffR z hz)),
      hdbar_v q]
    field_simp [hv_ne]; ring
  have hdbar_u : ∀ q : Fin (2 * n),
      dbar q (fun y => (uloc hkt s ε e y : ℂ)) z =
        (ε : ℂ) * conj (dhol q (fun w => (Floc hkt s e w : ℂ)) z) /
          ((vloc hkt s ε e z : ℂ) ^ 4) := by
    intro q
    have hFc : DifferentiableAt ℝ (fun w => (Floc hkt s e w : ℂ)) z :=
      𝒢.differentiableAt.comp                 z (hF_diffR z hz)
    have hFec : DifferentiableAt ℝ (fun w => (Floc hkt s e w : ℂ) + (ε : ℂ)) z :=
      hFc.add (differentiableAt_const _)
    have hFe_ne : (Floc hkt s e z : ℂ) + (ε : ℂ) ≠ 0 := by
      rw [← 𝓜                 ]; exact Complex.ofReal_ne_zero.mpr (hFe_pos z hz).ne'
    have hueq : (fun y => (uloc hkt s ε e y : ℂ)) =
        fun y => (Floc hkt s e y : ℂ) / ((Floc hkt s e y : ℂ) + (ε : ℂ)) := by
      ext y; simp [uloc]
    rw [hueq, dbar_div (ψ := fun y => (Floc hkt s e y : ℂ) + (ε : ℂ)) hFc hFec hFe_ne, dbar_add (φ := fun y => (Floc hkt s e y : ℂ)) hFc (differentiableAt_const _),
      dbar_const, add_zero, ← conj_dhol_ofReal q (hF_diffR z hz)]
    have hv2c : (Floc hkt s e z : ℂ) + (ε : ℂ) = (vloc hkt s ε e z : ℂ) ^ 2 := by
      rw [← 𝓜                 , ← hv_sq, 𝔊                 ]
    rw [hv2c]; field_simp [hv_ne]; linear_combination conj (dhol q (fun y => (Floc hkt s e y : ℂ)) z) * hv2c.symm
  -- Compute `divG hkt e (WEps hkt s ε e) z` via `divG_Hinv_mul`!
  have huc : DifferentiableAt ℝ (fun y => (uloc hkt s ε e y : ℂ)) z :=
    𝒢.differentiableAt.comp                 z (hu_diffR z hz)
  have hvc : DifferentiableAt ℝ (fun y => (vloc hkt s ε e y : ℂ)) z :=
    𝒢.differentiableAt.comp                 z (hv_diffR z hz)
  have hth_diff : ∀ p, DifferentiableAt ℝ (fun y => thetaHol hkt e y p) z := fun p =>
    ((contDiffOn_thetaHol hkt e p).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hβ_diff : ∀ p, DifferentiableAt ℝ (fun y => betaEps hkt s ε e y p) z := fun p => by
    have heq : (fun y => betaEps hkt s ε e y p) = fun y =>
        ((3 : ℂ) - (uloc hkt s ε e y : ℂ)) * dhol p (fun w => (vloc hkt s ε e w : ℂ)) y +
        (((1 : ℂ) + (uloc hkt s ε e y : ℂ)) * (vloc hkt s ε e y : ℂ)) * thetaHol hkt e y p := by
      ext y; simp [betaEps]
    rw [heq]
    exact (((differentiableAt_const _).sub huc).mul (hdbar_dholv p p).1).add
      ((((differentiableAt_const _).add huc).mul hvc).mul (hth_diff p))
  have hdiv := divG_Hinv_mul hkt e hz hβ_diff
  change divG hkt e (WEps hkt s ε e) z = _ at hdiv
  have hdbar_β : ∀ p q : Fin (2 * n),
      dbar q (fun y => betaEps hkt s ε e y p) z =
        -dbar q (fun y => (uloc hkt s ε e y : ℂ)) z *
          dhol p (fun w => (vloc hkt s ε e w : ℂ)) z +
        ((3 : ℂ) - (uloc hkt s ε e z : ℂ)) *
          dbar q (dhol p (fun w => (vloc hkt s ε e w : ℂ))) z +
        (dbar q (fun y => (uloc hkt s ε e y : ℂ)) z * (vloc hkt s ε e z : ℂ) +
          ((1 : ℂ) + (uloc hkt s ε e z : ℂ)) * dbar q (fun y => (vloc hkt s ε e y : ℂ)) z) *
          thetaHol hkt e z p +
        ((1 : ℂ) + (uloc hkt s ε e z : ℂ)) * (vloc hkt s ε e z : ℂ) *
          dbar q (fun y => thetaHol hkt e y p) z := by
    intro p q
    have heq : (fun y => betaEps hkt s ε e y p) = fun y =>
        ((3 : ℂ) - (uloc hkt s ε e y : ℂ)) * dhol p (fun w => (vloc hkt s ε e w : ℂ)) y +
        (((1 : ℂ) + (uloc hkt s ε e y : ℂ)) * (vloc hkt s ε e y : ℂ)) * thetaHol hkt e y p := by
      ext y; simp [betaEps]
    have h3u : DifferentiableAt ℝ (fun y => (3 : ℂ) - (uloc hkt s ε e y : ℂ)) z :=
      (differentiableAt_const _).sub huc
    have h1u : DifferentiableAt ℝ (fun y => (1 : ℂ) + (uloc hkt s ε e y : ℂ)) z :=
      (differentiableAt_const _).add huc
    have h1uv : DifferentiableAt ℝ (fun y => ((1 : ℂ) + (uloc hkt s ε e y : ℂ)) * (vloc hkt s ε e y : ℂ)) z :=
      h1u.mul hvc
    have ht1 : DifferentiableAt ℝ (fun y => ((3 : ℂ) - (uloc hkt s ε e y : ℂ)) * dhol p (fun w => (vloc hkt s ε e w : ℂ)) y) z :=
      h3u.mul (hdbar_dholv p q).1
    have ht2 : DifferentiableAt ℝ (fun y => (((1 : ℂ) + (uloc hkt s ε e y : ℂ)) * (vloc hkt s ε e y : ℂ)) * thetaHol hkt e y p) z :=
      h1uv.mul (hth_diff p)
    rw [heq, dbar_add ht1 ht2, dbar_mul h3u (hdbar_dholv p q).1,
      dbar_sub (differentiableAt_const _) huc, dbar_const, zero_sub,
      dbar_mul h1uv (hth_diff p), dbar_mul h1u hvc,
      dbar_add (differentiableAt_const _) huc, dbar_const, zero_add]
    ring
  -- Master algebraic identity decomposing `Re(divG W_ε)` into nonnegative squares + `O(√ε)`!
  set A := (Hmat hkt e z)⁻¹
  set Fv : ℝ := Floc hkt s e z
  set Gv : ℝ := Gden hkt e z
  set vv : ℝ := vloc hkt s ε e z
  set uv : ℝ := uloc hkt s ε e z
  set sz : ℂ := s e z
  set Ez : Fin (2 * n) → ℂ := E z
  set th0 : Fin (2 * n) → ℂ := thetaHol hkt e z
  set thE : Fin (2 * n) → ℂ := tHolEps hkt s ε e z
  let Dz : Fin (2 * n) → ℂ := fun p =>
    Ez p + sz * (th0 p - dhol p (fun w => (vloc hkt s ε e w : ℂ)) z / (vv : ℂ))
  let Qz : Fin (2 * n) → ℂ := fun p =>
    (conj sz / (2 * (Gv : ℂ) * (vv : ℂ) ^ 2)) * Ez p + th0 p
  set lapLogG : ℝ := (∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
    A q p * dhol p (dbar q (fun y => (𝓋        (Gden hkt e y) : ℂ))) z).re
  set trDth : ℂ := ∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
    A q p * dbar q (fun y => thetaHol hkt e y p) z
  -- Use `dhol_dbar_log_Gden` to get `lapLogG = 2 * trDth.re`!
  have hlap_eq : lapLogG = 2 * trDth.re := by
    have hsum : (∑ p : Fin (2 * n), ∑ q : Fin (2 * n),
        A q p * dhol p (dbar q (fun y => (𝓋        (Gden hkt e y) : ℂ))) z) =
        conj trDth + trDth := by
      simp_rw [dhol_dbar_log_Gden hkt e hz, mul_add, 𝒳                     ]
      congr 1
      simp only [trDth, map_sum, map_mul]
      rw [𝒯              ]
      refine 𝒜                rfl fun p _ => 𝒜                rfl fun q _ => ?_
      have hAqp : conj (A q p) = A p q := by
        simpa [𝓊                         ] using congrFun (congrFun hAherm p) q
      have hdt : conj (dbar q (fun y => thetaHol hkt e y p) z) =
          dhol q (fun y => thetaBar hkt e y p) z := by
        rw [← dhol_conj q (φ := fun y => thetaHol hkt e y p) (hth_diff p)]; rfl
      rw [hAqp, hdt]
    dsimp [lapLogG]
    rw [hsum, 𝓽             , 𝓥              ]
    ring
  -- Key scalar relations: `Fv = ‖sz‖² / Gv`, `uv = Fv / vv²`, `Fv + ε = vv²`
  have hF_sz : sz * conj sz = ((Fv * Gv : ℝ) : ℂ) := by
    have : 𝒲              sz = Fv * Gv := by dsimp [Fv, Floc]; exact (div_mul_cancel₀ _ hGpos.ne').symm
    rw [𝒿               , this]
  have huv_eq : uv = Fv / vv ^ 2 := by dsimp [uv, uloc]; rw [hv_sq]
  have h1mu : 1 - uv = ε / vv ^ 2 := by
    rw [huv_eq]; field_simp [hv_pos.ne']; linarith [hv_sq]
  -- Express every `(p, q)` summand in terms of `Ez`, `th0`, `dhol_dbar_logG`, `dbar th0`!
  have hdv_E : ∀ p, dhol p (fun w => (vloc hkt s ε e w : ℂ)) z =
      (conj sz / (2 * (Gv : ℂ) * (vv : ℂ))) * Ez p := by
    intro p; rw [hdhol_v z hz p, hdhol_F z hz p]; dsimp [Gv, vv, sz, Ez]; field_simp [hGne, hv_ne]
  set nE : ℝ := (ipMat A Ez Ez).re
  set nT : ℝ := (ipMat A th0 th0).re
  set ipET : ℂ := ipMat A Ez (fun q => sz * th0 q)
  -- Wait: `ipMat A (c • Ez) th0 = c * ipMat A Ez th0`!
  set ipE0 : ℂ := ipMat A Ez th0
  have hre_div : (divG hkt e (WEps hkt s ε e) z).re =
      ((3 - uv) / (2 * Gv * vv) - (3 - uv) * Fv / (4 * Gv * vv ^ 3) -
        ε * Fv / (2 * Gv * vv ^ 5)) * nE +
      ((1 + uv) * vv) * (trDth.re + nT) -
      ((3 - uv) * Fv / (2 * vv)) * lapLogG +
      ((3 - uv) / (Gv * vv)) * (conj sz * ipE0).re := by
    rw [hdiv]
    have hterm : (∑ p, ∑ q, A q p * (dbar q (fun y => betaEps hkt s ε e y p) z +
          thetaBar hkt e z q * betaEps hkt s ε e z p)) =
        ((((3 - uv) / (2 * Gv * vv) - (3 - uv) * Fv / (4 * Gv * vv ^ 3) -
          ε * Fv / (2 * Gv * vv ^ 5) : ℝ) : ℂ)) * ipMat A Ez Ez +
        (((1 + uv) * vv : ℝ) : ℂ) * (trDth + ipMat A th0 th0) -
        (((3 - uv) * Fv / (2 * vv) : ℝ) : ℂ) *
          (∑ p, ∑ q, A q p * dhol p (dbar q (fun y => (𝓋        (Gden hkt e y) : ℂ))) z) +
        (((3 - uv) / (2 * Gv * vv) : ℝ) : ℂ) * (conj sz * ipE0) +
        (((2 * ε / vv ^ 2 + (1 + uv)) / (2 * Gv * vv) : ℝ) : ℂ) * conj (conj sz * ipE0) := by
      have hconj_ip : conj (conj sz * ipE0) =
          sz * ∑ p, ∑ q, A q p * th0 p * conj (Ez q) := by
        rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, ipMat_conj_symm hAherm]
        rfl
      rw [hconj_ip]
      simp only [ipMat, ipE0, trDth, 𝒥             , mul_add,
        ← 𝒳                     , ← 𝓇                     ]
      refine 𝒜                rfl fun p _ => 𝒜                rfl fun q _ => ?_
      rw [hdbar_β p q]
      simp only [betaEps, thetaBar]
      rw [hdbar_u q, hdbar_dholv p q |>.2, hdbar_dholF p q |>.2, hdbar_v q,
        hdhol_v z hz p, hdhol_F z hz p, hdhol_F z hz q]
      simp only [map_mul, map_inv₀, 𝒬                  ,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hss : conj sz * sz = ((Fv : ℂ) * (Gv : ℂ)) := by
        rw [mul_comm, hF_sz]; push_cast; rfl
      change _ = _
      simp only [show s e z = sz from rfl, show Gden hkt e z = Gv from rfl,
        show vloc hkt s ε e z = vv from rfl, show uloc hkt s ε e z = uv from rfl,
        show E z = Ez from rfl, show thetaHol hkt e z = th0 from rfl] at hss ⊢
      push_cast
      field_simp [hGne, hv_ne]
      have hss' : conj sz * sz = (Fv : ℂ) * (Gden hkt e z : ℂ) := hss
      linear_combination (-2 * (3 - (uv : ℂ)) * (vv : ℂ) ^ 2 - 4 * (ε : ℂ)) * A q p *
        (dhol p (s e) z - sz * dhol p (fun w => (Gden hkt e w : ℂ)) z * ((Gden hkt e z : ℂ))⁻¹) *
        conj (Ez q) * hss'
    rw [hterm]
    simp only [𝓽             , 𝔬             , 𝒽                    , 𝓥              ]
    dsimp [nE, nT, lapLogG]
    have h1mu' : 2 * ε / vv ^ 2 = 2 - 2 * uv := by rw [mul_div_assoc, ← h1mu]; ring
    rw [h1mu']; ring
  -- Compute `P_ε + nonneg squares` in terms of `nE, nT, (conj sz * ipE0).re, lapLogG, trDth.re`!
  have hnT_E : uv * vv * (ipMat A thE thE).re =
      uv * vv * nT + (uv / (Gv * vv)) * (conj sz * ipE0).re +
      (uv * Fv / (4 * Gv * vv ^ 3)) * nE := by
    have hthE : thE = th0 + fun p => (conj sz / (2 * (Gv : ℂ) * (vv : ℂ) ^ 2)) * Ez p := by
      ext p; simp only [thE, tHolEps, Pi.add_apply, hdv_E p,
        show thetaHol hkt e z = th0 from rfl, show vloc hkt s ε e z = vv from rfl]
      field_simp [hGne, hv_ne]
    have hnorm_c : (ipMat A (fun p => (conj sz / (2 * (Gv : ℂ) * (vv : ℂ) ^ 2)) * Ez p)
        (fun p => (conj sz / (2 * (Gv : ℂ) * (vv : ℂ) ^ 2)) * Ez p)).re =
        (Fv / (4 * Gv * vv ^ 4)) * nE := by
      have : ipMat A (fun p => (conj sz / (2 * (Gv : ℂ) * (vv : ℂ) ^ 2)) * Ez p)
          (fun p => (conj sz / (2 * (Gv : ℂ) * (vv : ℂ) ^ 2)) * Ez p) =
          (((Fv / (4 * Gv * vv ^ 4) : ℝ) : ℂ)) * ipMat A Ez Ez := by
        simp only [ipMat, 𝒥             , map_mul, map_div₀, map_pow, map_ofNat,
          𝒬                  , RingHomCompTriple.comp_apply, RingHom.id_apply]
        refine 𝒜                rfl fun p _ => 𝒜                rfl fun q _ => ?_
        have hss : conj sz * sz = (Fv : ℂ) * (Gv : ℂ) := by
          rw [mul_comm, hF_sz]; push_cast; rfl
        push_cast; field_simp [hGne, hv_ne]
        calc A q p * conj sz * Ez p * sz * conj (Ez q) * 4
            = A q p * (conj sz * sz) * Ez p * conj (Ez q) * 4 := by ring
          _ = _ := by rw [hss]; ring
      rw [this, 𝒽                    ]
    have hcross : (conj (conj sz / (2 * (Gv : ℂ) * (vv : ℂ) ^ 2) * ipE0)).re =
        (1 / (2 * Gv * vv ^ 2)) * (conj sz * ipE0).re := by
      rw [𝓥              ]
      have : conj sz / (2 * (Gv : ℂ) * (vv : ℂ) ^ 2) * ipE0 =
          (((1 / (2 * Gv * vv ^ 2) : ℝ) : ℂ)) * (conj sz * ipE0) := by
        push_cast; field_simp [hGne, hv_ne]
      rw [this, 𝒽                    ]
    -- Fix rewrite order carefully:
    have hre := ipMat_add_self_re hAherm th0
      (fun p => (conj sz / (2 * (Gv : ℂ) * (vv : ℂ) ^ 2)) * Ez p)
    have hcr2 : (ipMat A th0 (fun p => (conj sz / (2 * (Gv : ℂ) * (vv : ℂ) ^ 2)) * Ez p)).re =
        (1 / (2 * Gv * vv ^ 2)) * (conj sz * ipE0).re := by
      rw [← 𝓥              , ipMat_conj_symm hAherm, ipMat_smul_left]
      exact hcross
    rw [hthE, hre, hcr2, hnorm_c]; dsimp only [nT]; field_simp [hGpos.ne', hv_pos.ne']
  have hnD : (1 / (Gv * vv)) * (ipMat A Dz Dz).re =
      ((1 - Fv / (2 * vv ^ 2)) ^ 2 / (Gv * vv)) * nE +
      ((2 - Fv / vv ^ 2) / (Gv * vv)) * (conj sz * ipE0).re +
      (Fv / vv) * nT := by
    have hDz : Dz = (fun p => (((1 - Fv / (2 * vv ^ 2) : ℝ) : ℂ)) * Ez p) +
        (fun p => sz * th0 p) := by
      ext p; simp only [Dz, Pi.add_apply, hdv_E p]
      have hss : sz * conj sz = (Fv : ℂ) * (Gv : ℂ) := by rw [hF_sz]; push_cast; rfl
      push_cast; field_simp [hGne, hv_ne]
      calc (Ez p * 2 * (Gv : ℂ) * (vv : ℂ) ^ 2 +
            sz * (th0 p * 2 * (Gv : ℂ) * (vv : ℂ) ^ 2 - Ez p * conj sz))
          = Ez p * (2 * (Gv : ℂ) * (vv : ℂ) ^ 2 - sz * conj sz) +
            sz * th0 p * (2 * (Gv : ℂ) * (vv : ℂ) ^ 2) := by ring
        _ = _ := by rw [hss]; ring
    have hre := ipMat_add_self_re hAherm
      (fun p => (((1 - Fv / (2 * vv ^ 2) : ℝ) : ℂ)) * Ez p) (fun p => sz * th0 p)
    have h1 : (ipMat A (fun p => (((1 - Fv / (2 * vv ^ 2) : ℝ) : ℂ)) * Ez p)
        (fun p => (((1 - Fv / (2 * vv ^ 2) : ℝ) : ℂ)) * Ez p)).re =
        (1 - Fv / (2 * vv ^ 2)) ^ 2 * nE := by
      have : ipMat A (fun p => (((1 - Fv / (2 * vv ^ 2) : ℝ) : ℂ)) * Ez p)
          (fun p => (((1 - Fv / (2 * vv ^ 2) : ℝ) : ℂ)) * Ez p) =
          ((((1 - Fv / (2 * vv ^ 2)) ^ 2 : ℝ) : ℂ)) * ipMat A Ez Ez := by
        simp only [ipMat, 𝒥             , map_mul, 𝒬                  ]
        refine 𝒜                rfl fun p _ => 𝒜                rfl fun q _ => by push_cast; ring
      rw [this, 𝒽                    ]
    have h2 : (ipMat A (fun p => (((1 - Fv / (2 * vv ^ 2) : ℝ) : ℂ)) * Ez p)
        (fun p => sz * th0 p)).re = (1 - Fv / (2 * vv ^ 2)) * (conj sz * ipE0).re := by
      have : ipMat A (fun p => (((1 - Fv / (2 * vv ^ 2) : ℝ) : ℂ)) * Ez p)
          (fun p => sz * th0 p) =
          (((1 - Fv / (2 * vv ^ 2) : ℝ) : ℂ)) * (conj sz * ipE0) := by
        simp only [ipMat, ipE0, 𝒥             , map_mul]
        refine 𝒜                rfl fun p _ => 𝒜                rfl fun q _ => by ring
      rw [this, 𝒽                    ]
    have h3 : (ipMat A (fun p => sz * th0 p) (fun p => sz * th0 p)).re = (Fv * Gv) * nT := by
      have : ipMat A (fun p => sz * th0 p) (fun p => sz * th0 p) =
          ((Fv * Gv : ℝ) : ℂ) * ipMat A th0 th0 := by
        simp only [ipMat, 𝒥             , map_mul, ← hF_sz]
        refine 𝒜                rfl fun p _ => 𝒜                rfl fun q _ => by ring
      rw [this, 𝒽                    ]
    rw [hDz, hre, h1, h2, h3]
    field_simp [hGpos.ne', hv_pos.ne']
  have hnQ : (ε / vv) * (ipMat A Qz Qz).re =
      (ε * Fv / (4 * Gv * vv ^ 5)) * nE +
      (ε / (Gv * vv ^ 3)) * (conj sz * ipE0).re +
      (ε / vv) * nT := by
    have hre := ipMat_add_self_re hAherm
      (fun p => (conj sz / (2 * (Gv : ℂ) * (vv : ℂ) ^ 2)) * Ez p) th0
    have h1 : (ipMat A (fun p => (conj sz / (2 * (Gv : ℂ) * (vv : ℂ) ^ 2)) * Ez p)
        (fun p => (conj sz / (2 * (Gv : ℂ) * (vv : ℂ) ^ 2)) * Ez p)).re =
        (Fv / (4 * Gv * vv ^ 4)) * nE := by
      have : ipMat A (fun p => (conj sz / (2 * (Gv : ℂ) * (vv : ℂ) ^ 2)) * Ez p)
          (fun p => (conj sz / (2 * (Gv : ℂ) * (vv : ℂ) ^ 2)) * Ez p) =
          (((Fv / (4 * Gv * vv ^ 4) : ℝ) : ℂ)) * ipMat A Ez Ez := by
        simp only [ipMat, 𝒥             , map_mul, map_div₀, map_pow, map_ofNat,
          𝒬                  , RingHomCompTriple.comp_apply, RingHom.id_apply]
        refine 𝒜                rfl fun p _ => 𝒜                rfl fun q _ => ?_
        have hss : conj sz * sz = (Fv : ℂ) * (Gv : ℂ) := by
          rw [mul_comm, hF_sz]; push_cast; rfl
        push_cast; field_simp [hGne, hv_ne]
        calc A q p * conj sz * Ez p * sz * conj (Ez q) * 4
            = A q p * (conj sz * sz) * Ez p * conj (Ez q) * 4 := by ring
          _ = _ := by rw [hss]; ring
      rw [this, 𝒽                    ]
    have h2 : (ipMat A (fun p => (conj sz / (2 * (Gv : ℂ) * (vv : ℂ) ^ 2)) * Ez p) th0).re =
        (1 / (2 * Gv * vv ^ 2)) * (conj sz * ipE0).re := by
      rw [ipMat_smul_left]
      have : conj sz / (2 * (Gv : ℂ) * (vv : ℂ) ^ 2) * ipE0 =
          (((1 / (2 * Gv * vv ^ 2) : ℝ) : ℂ)) * (conj sz * ipE0) := by
        push_cast; field_simp [hGne, hv_ne]
      rw [this, 𝒽                    ]
    have hQz : Qz = (fun p => (conj sz / (2 * (Gv : ℂ) * (vv : ℂ) ^ 2)) * Ez p) + th0 := rfl
    rw [hQz, hre, h1, h2]; dsimp [nT]; field_simp [hGpos.ne', hv_pos.ne']
  -- Combine into the EXACT one-line sum-of-squares identity!
  have hmaster : (divG hkt e (WEps hkt s ε e) z).re =
      uv * vv * (ipMat A thE thE).re +
      (1 / (Gv * vv)) * (ipMat A Dz Dz).re +
      (ε ^ 2 / (2 * Gv * vv ^ 5)) * nE +
      (ε / vv) * (ipMat A Qz Qz).re -
      (ε / vv) * nT -
      (ε * Fv / (2 * vv ^ 3)) * lapLogG +
      (ε / vv) * (trDth.re + nT) := by
    rw [hre_div, hnT_E, hnD, hnQ, hlap_eq, huv_eq]
    have hε_eq : ε = vv ^ 2 - Fv := by linarith [hv_sq]
    rw [hε_eq]
    field_simp [hGpos.ne', hv_pos.ne']
    ring
  -- Conclude using nonnegativity of the 3 extra square terms + `ε / vv ≤ √ε`!
  have hD_nn : 0 ≤ (1 / (Gv * vv)) * (ipMat A Dz Dz).re :=
    mul_nonneg (by positivity) (ipMat_self_nonneg hApos Dz)
  have hE_nn : 0 ≤ (ε ^ 2 / (2 * Gv * vv ^ 5)) * nE :=
    mul_nonneg (by positivity) (ipMat_self_nonneg hApos Ez)
  have hQ_nn : 0 ≤ (ε / vv) * (ipMat A Qz Qz).re :=
    mul_nonneg (by positivity) (ipMat_self_nonneg hApos Qz)
  have hvv_ge : 𝒪         ε ≤ vv := 𝔖                 (by linarith [hF_nn z hz])
  have hε_vv : ε / vv ≤ 𝒪         ε := by
    rw [div_le_iff₀ hv_pos]
    calc ε = 𝒪         ε * 𝒪         ε := (𝕢                  hε.le).symm
      _ ≤ 𝒪         ε * vv := mul_le_mul_of_nonneg_left hvv_ge (𝓮                ε)
  have hFv_vv2 : Fv / vv ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [hv_sq]
  have hFv_nn : 0 ≤ Fv := hF_nn z hz
  have hεF_vv3 : ε * Fv / vv ^ 3 ≤ 𝒪         ε := by
    calc ε * Fv / vv ^ 3 = (ε / vv) * (Fv / vv ^ 2) := by ring
      _ ≤ 𝒪         ε * 1 := mul_le_mul hε_vv hFv_vv2 (by positivity) (𝓮                ε)
      _ = 𝒪         ε := mul_one _
  have hb1 : (ε / vv) * nT ≤ 𝒪         ε * nT :=
    mul_le_mul_of_nonneg_right hε_vv (ipMat_self_nonneg hApos th0)
  have hb2 : (ε * Fv / (2 * vv ^ 3)) * lapLogG ≤ 𝒪         ε * ((2 : ℝ)⁻¹ * |lapLogG|) := by
    calc (ε * Fv / (2 * vv ^ 3)) * lapLogG
        ≤ (ε * Fv / (2 * vv ^ 3)) * |lapLogG| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
      _ = (2 : ℝ)⁻¹ * ((ε * Fv / vv ^ 3) * |lapLogG|) := by ring
      _ ≤ (2 : ℝ)⁻¹ * (𝒪         ε * |lapLogG|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hεF_vv3 (abs_nonneg _)) (by positivity)
      _ = 𝒪         ε * ((2 : ℝ)⁻¹ * |lapLogG|) := by ring
  have hb3 : -(ε / vv) * (trDth.re + nT) ≤ 𝒪         ε * |trDth.re + nT| := by
    calc -(ε / vv) * (trDth.re + nT)
        = (ε / vv) * (-(trDth.re + nT)) := by ring
      _ ≤ (ε / vv) * |trDth.re + nT| :=
          mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)
      _ ≤ 𝒪         ε * |trDth.re + nT| :=
          mul_le_mul_of_nonneg_right hε_vv (abs_nonneg _)
  have hC0 : C0loc hkt e z = nT + (2 : ℝ)⁻¹ * |lapLogG| + |trDth.re + nT| := by
    simp [C0loc, A, th0, nT, lapLogG, trDth]
  rw [hC0]
  linarith [hmaster]

end BochnerPointwise

/-! ### Section 4: Chart Transition Laws, Piola Identity, and Global Divergence Theorem -/

section GlobalDivergence

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
  [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M]

/-- Transition map `Φ_{e,f} = f ∘ e⁻¹` and its Jacobian matrix `T_{r, q} = (fderiv ℂ Φ z e_q)_r`. -/
noncomputable def transJac (e f : Chart n M) (z : Coordinates n) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℂ :=
  fun r q => fderiv ℂ (f.val ∘ e.val.symm) z (stdBasis q) r

omit [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M] in
lemma overlap_isOpen (e f : Chart n M) :
    IsOpen (e.val.target ∩ e.val.symm ⁻¹' f.val.source) :=
  e.val.continuousOn_invFun.isOpen_inter_preimage e.val.open_target f.val.open_source

lemma contDiffOn_trans (e f : Chart n M) :
    ContDiffOn ℂ ∞ (f.val ∘ e.val.symm) (e.val.target ∩ e.val.symm ⁻¹' f.val.source) := by
  have hmem := StructureGroupoid.compatible (contDiffGroupoid ∞ 𝓘(ℂ, Coordinates n)) e.2 f.2
  have hcd : ContDiffOn ℂ ∞ (e.val.symm ≫ₕ f.val)
      (e.val.symm ≫ₕ f.val).source := by
    simpa [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid] using hmem.1
  exact hcd.mono fun z hz => hz

omit [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M] in
lemma transJac_toMatrix (e f : Chart n M) (z : Coordinates n) :
    LinearMap.toMatrix (Pi.basisFun ℂ (Fin (2 * n))) (Pi.basisFun ℂ (Fin (2 * n)))
      (fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap = transJac e f z := by
  ext r q
  simp [transJac, stdBasis]

omit [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M] in
lemma transJac_det (e f : Chart n M) (z : Coordinates n) :
    (transJac e f z).det = (fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap.det := by
  rw [← transJac_toMatrix, LinearMap.det_toMatrix]

lemma transJac_mul_symm (e f : Chart n M) {p : M}
    (he : p ∈ e.val.source) (hf : p ∈ f.val.source) :
    transJac f e (f.val p) * transJac e f (e.val p) = 1 ∧
    IsUnit (transJac e f (e.val p)).det := by
  have hz : e.val p ∈ e.val.target ∩ e.val.symm ⁻¹' f.val.source :=
    ⟨e.val.map_source he, by simp [e.val.left_inv he, hf]⟩
  have hw : f.val p ∈ f.val.target ∩ f.val.symm ⁻¹' e.val.source :=
    ⟨f.val.map_source hf, by simp [f.val.left_inv hf, he]⟩
  have hd1 : DifferentiableAt ℂ (f.val ∘ e.val.symm) (e.val p) :=
    ((contDiffOn_trans e f).contDiffAt ((overlap_isOpen e f).mem_nhds hz)).differentiableAt
      (by simp)
  have hd2 : DifferentiableAt ℂ (e.val ∘ f.val.symm) (f.val p) :=
    ((contDiffOn_trans f e).contDiffAt ((overlap_isOpen f e).mem_nhds hw)).differentiableAt
      (by simp)
  have hev : (e.val ∘ f.val.symm) ∘ (f.val ∘ e.val.symm) =ᶠ[𝓝 (e.val p)] id := by
    filter_upwards [(overlap_isOpen e f).mem_nhds hz] with y hy
    simp [𝒱                  , f.val.left_inv hy.2, e.val.right_inv hy.1]
  have hcomp : (fderiv ℂ (e.val ∘ f.val.symm) (f.val p)).comp
      (fderiv ℂ (f.val ∘ e.val.symm) (e.val p)) = ContinuousLinearMap.id ℂ _ := by
    have hfp : (f.val ∘ e.val.symm) (e.val p) = f.val p := by simp [e.val.left_inv he]
    have hc := ((hfp.symm ▸ hd2.hasFDerivAt).comp (e.val p) hd1.hasFDerivAt).fderiv
    have hid : fderiv ℂ (id : Coordinates n → Coordinates n) (e.val p) =
        ContinuousLinearMap.id ℂ _ := fderiv_fun_id
    change fderiv ℂ ((e.val ∘ f.val.symm) ∘ (f.val ∘ e.val.symm)) (e.val p) = _ at hc
    rw [hfp] at hc; rw [← hc, hev.fderiv_eq]; exact hid
  have hmul : transJac f e (f.val p) * transJac e f (e.val p) = 1 := by
    rw [← transJac_toMatrix, ← transJac_toMatrix, ← LinearMap.toMatrix_comp]
    have : (fderiv ℂ (e.val ∘ f.val.symm) (f.val p)).toLinearMap.comp
        (fderiv ℂ (f.val ∘ e.val.symm) (e.val p)).toLinearMap = LinearMap.id :=
      congrArg ContinuousLinearMap.toLinearMap hcomp
    rw [this, LinearMap.toMatrix_id]
  refine ⟨hmul, isUnit_iff_ne_zero.mpr fun h0 => (one_ne_zero (α := ℂ)) ?_⟩
  have hd := congrArg 𝓾          hmul; rw [𝓗             , h0, mul_zero, 𝔚             ] at hd; exact hd.symm

lemma real_det_trans (e f : Chart n M) {z : Coordinates n}
    (hz : z ∈ e.val.target ∩ e.val.symm ⁻¹' f.val.source) :
    (fderiv ℝ (f.val ∘ e.val.symm) z).det = 𝒲              (transJac e f z).det := by
  have hd : DifferentiableAt ℂ (f.val ∘ e.val.symm) z :=
    ((contDiffOn_trans e f).contDiffAt ((overlap_isOpen e f).mem_nhds hz)).differentiableAt
      (by simp)
  have hr : fderiv ℝ (f.val ∘ e.val.symm) z =
      (fderiv ℂ (f.val ∘ e.val.symm) z).restrictScalars ℝ :=
    (hd.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [hr, ContinuousLinearMap.det, transJac_det]
  change ((fderiv ℂ (f.val ∘ e.val.symm) z).toLinearMap.restrictScalars ℝ).det = _
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]

omit [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M] in
lemma Hmat_trans (hkt : HKT n M) (e f : Chart n M) {p : M}
    (he : p ∈ e.val.source) (hf : p ∈ f.val.source) :
    Hmat hkt e (e.val p) =
      (transJac e f (e.val p))ᵀ * Hmat hkt f (f.val p) *
        (transJac e f (e.val p)).map (starRingEnd ℂ) := by
  ext a b
  have ht1 := (hkt.transition e f p (stdBasis a) (stdBasis b) he hf).2
  have ht2 := (hkt.transition e f p (Complex.I • stdBasis a) (stdBasis b) he hf).2
  have hsmI : fderiv ℂ (f.val ∘ e.val.symm) (e.val p) (Complex.I • stdBasis a) = Complex.I • fderiv ℂ (f.val ∘ e.val.symm) (e.val p) (stdBasis a) := map_smul _ _ _
  rw [hsmI] at ht2
  have hs := sesq_g hkt f (f.val.map_source hf)
    (fderiv ℂ (f.val ∘ e.val.symm) (e.val p) (stdBasis a))
    (fderiv ℂ (f.val ∘ e.val.symm) (e.val p) (stdBasis b))
  change (hkt.g e (e.val p) (stdBasis a) (stdBasis b) : ℂ) - Complex.I * (hkt.g e (e.val p) (Complex.I • stdBasis a) (stdBasis b) : ℂ) = _
  rw [ht1, ht2, hs]
  simp only [𝒸               , 𝓰                     , 𝒹               , transJac,
    𝒴             ]
  rw [𝒯              ]
  exact 𝒜                rfl fun c _ => 𝒜                rfl fun r _ => by ring

omit [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M] in
lemma Gden_trans (hkt : HKT n M) (e f : Chart n M) {p : M}
    (he : p ∈ e.val.source) (hf : p ∈ f.val.source) :
    Gden hkt e (e.val p) =
      𝒲              (transJac e f (e.val p)).det * Gden hkt f (f.val p) := by
  have h := congrArg 𝓾          (Hmat_trans hkt e f he hf)
  rw [𝓗             , 𝓗             , 𝓵                   ,
    (Hmat_det_eq_Gden hkt e (e.val.map_source he)).1,
    (Hmat_det_eq_Gden hkt f (f.val.map_source hf)).1,
    show ((transJac e f (e.val p)).map (starRingEnd ℂ)).det = conj (transJac e f (e.val p)).det from ((starRingEnd ℂ).map_det _).symm] at h
  have h2 : (Gden hkt e (e.val p) : ℂ) =
      ((𝒲              (transJac e f (e.val p)).det * Gden hkt f (f.val p) : ℝ) : ℂ) := by
    rw [h, 𝓛                 , ← 𝒿               ]; ring
  exact 𝔲                        h2

lemma Floc_trans (hkt : HKT n M) {s : Chart n M → Coordinates n → ℂ}
    (hs : IsCanonicalSection s) (e f : Chart n M) {p : M}
    (he : p ∈ e.val.source) (hf : p ∈ f.val.source) :
    Floc hkt s e (e.val p) = Floc hkt s f (f.val p) := by
  have hns : 0 < 𝒲              (transJac e f (e.val p)).det :=
    𝓸.mpr                  (transJac_mul_symm e f he hf).2.ne_zero
  have hG := Gden_trans hkt e f he hf
  have hse := hs.2 e f p he hf
  rw [← transJac_det] at hse
  simp only [Floc, hse, hG, map_mul]
  rw [mul_div_mul_left _ _ hns.ne']

omit [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M] in
lemma Omat_trans (hkt : HKT n M) (e f : Chart n M) {p : M}
    (he : p ∈ e.val.source) (hf : p ∈ f.val.source) :
    Omat hkt e (e.val p) =
      (transJac e f (e.val p))ᵀ * Omat hkt f (f.val p) * transJac e f (e.val p) := by
  ext a b
  obtain ⟨hJ1, hg1⟩ := hkt.transition e f p (hkt.J e (e.val p) (stdBasis a)) (stdBasis b) he hf
  have hJa := (hkt.transition e f p (stdBasis a) (stdBasis b) he hf).1
  have hg2 := (hkt.transition e f p (Complex.I • hkt.J e (e.val p) (stdBasis a)) (stdBasis b) he hf).2
  rw [hJa] at hg1
  have hsmJ : fderiv ℂ (f.val ∘ e.val.symm) (e.val p) (Complex.I • hkt.J e (e.val p) (stdBasis a)) = Complex.I • hkt.J f (f.val p) (fderiv ℂ (f.val ∘ e.val.symm) (e.val p) (stdBasis a)) := by rw [map_smul, hJa]
  rw [hsmJ] at hg2
  set u := fderiv ℂ (f.val ∘ e.val.symm) (e.val p) (stdBasis a)
  set v := fderiv ℂ (f.val ∘ e.val.symm) (e.val p) (stdBasis b)
  have hf_t := f.val.map_source hf
  have hom : Omat hkt e (e.val p) a b =
      (hkt.g f (f.val p) v (hkt.J f (f.val p) u) : ℂ) -
        Complex.I * (hkt.g f (f.val p) (Complex.I • v) (hkt.J f (f.val p) u) : ℂ) := by
    simp only [Omat, omega, hg1, hg2]
    rw [(hkt.hermitian f (f.val p) v _ hf_t).1,
      g_I_swap hkt f hf_t v (hkt.J f (f.val p) u),
      (hkt.hermitian f (f.val p) v _ hf_t).1]
    simp [sub_eq_add_neg]
  rw [hom, sesq_g hkt f hf_t v (hkt.J f (f.val p) u)]
  have hJu : ∀ c, conj (hkt.J f (f.val p) u c) =
      ∑ r, conj (Jmat hkt f (f.val p) c r) * u r := fun c => by
    rw [J_apply_eq_Jmat hkt f hf_t u c, map_sum]
    refine 𝒜                rfl fun r _ => by simp
  simp_rw [hJu, Omat_eq_neg_Hmat_mul_conj_Jmat hkt f hf_t]
  -- Match with `Omat_skew`: `Omat f r k = ∑_c Hmat f k c * conj(Jmat f c r)`
  have hOrk : ∀ r k, (-(Hmat hkt f (f.val p) *
      (Jmat hkt f (f.val p)).map (starRingEnd ℂ))) r k =
      ∑ c, Hmat hkt f (f.val p) k c * conj (Jmat hkt f (f.val p) c r) := by
    intro r k
    rw [← Omat_eq_neg_Hmat_mul_conj_Jmat hkt f hf_t, Omat_skew hkt f hf_t k r,
      Omat_eq_neg_Hmat_mul_conj_Jmat hkt f hf_t]
    simp [𝒸               , 𝒹               ]
  simp only [𝒸               , 𝓰                     , hOrk, transJac, u, v]
  calc (∑ k, ∑ c, v k * (∑ r, conj (Jmat hkt f (f.val p) c r) * u r) *
        Hmat hkt f (f.val p) k c)
      = ∑ k, ∑ r, u r * (∑ c, Hmat hkt f (f.val p) k c * conj (Jmat hkt f (f.val p) c r)) *
          v k := by
        refine 𝒜                rfl fun k _ => ?_
        simp_rw [𝒥             , 𝒴             ]
        rw [𝒯              ]
        refine 𝒜                rfl fun r _ => 𝒜                rfl fun c _ => by ring
    _ = _ := by
        refine 𝒜                rfl fun k _ => ?_
        rw [𝒴             ]

lemma thetaHol_trans (hkt : HKT n M) (e f : Chart n M) {p : M}
    (he : p ∈ e.val.source) (hf : p ∈ f.val.source) (q : Fin (2 * n)) :
    thetaHol hkt e (e.val p) q =
      ∑ r : Fin (2 * n), transJac e f (e.val p) r q * thetaHol hkt f (f.val p) r := by
  -- Follows in 5 lines from `alphaBar_eq_thetaBar` and `det Ω_e = (det T)² * det Ω_f` (with `det T` holomorphic)!
  have hz : e.val p ∈ e.val.target ∩ e.val.symm ⁻¹' f.val.source :=
    ⟨e.val.map_source he, by simp [e.val.left_inv he, hf]⟩
  have hev : (fun y => (Omat hkt e y).det) =ᶠ[𝓝 (e.val p)]
      fun y => (transJac e f y).det ^ 2 * (Omat hkt f (f.val (e.val.symm y))).det := by
    filter_upwards [(overlap_isOpen e f).mem_nhds hz] with y hy
    have hp' : e.val.symm y ∈ e.val.source := e.val.map_target hy.1
    have h := congrArg 𝓾          (Omat_trans hkt e f hp' hy.2)
    rw [e.val.right_inv hy.1] at h
    rw [h, 𝓗             , 𝓗             , 𝓵                   ]; ring
  have hΦ_cd := contDiffOn_trans e f
  have hΦ_diff : DifferentiableAt ℂ (f.val ∘ e.val.symm) (e.val p) :=
    (hΦ_cd.contDiffAt ((overlap_isOpen e f).mem_nhds hz)).differentiableAt (by simp)
  have hdetT_diff : DifferentiableAt ℂ (fun y => (transJac e f y).det) (e.val p) := by
    have : (fun y => (transJac e f y).det) = fun y =>
        ∑ σ : Equiv.Perm (Fin (2 * n)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin (2 * n), transJac e f y (σ i) i := by
      ext y; simp [𝓀               , Units.smul_def]
    rw [this]
    refine DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.const_mul ?_ _
    refine diffAt_prodC 𝒶           fun i _ => ?_
    have h1 : ContDiffOn ℂ ∞ (fderiv ℂ (f.val ∘ e.val.symm)) _ :=
      hΦ_cd.fderiv_of_isOpen (overlap_isOpen e f) (by simp)
    let pr : Coordinates n →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (σ i)
    let ev : (Coordinates n →L[ℂ] Coordinates n) →L[ℂ] Coordinates n :=
      ContinuousLinearMap.apply ℂ (Coordinates n) (stdBasis i)
    have h2 : ContDiffOn ℂ ∞ (fun y => transJac e f y (σ i) i)
        (e.val.target ∩ e.val.symm ⁻¹' f.val.source) :=
      (pr.contDiff : ContDiff ℂ ∞ pr).comp_contDiffOn ((ev.contDiff : ContDiff ℂ ∞ ev).comp_contDiffOn h1)
    exact (h2.contDiffAt ((overlap_isOpen e f).mem_nhds hz)).differentiableAt (by simp)
  have hdetT2_diff : DifferentiableAt ℂ (fun y => (transJac e f y).det ^ 2) (e.val p) :=
    hdetT_diff.pow 2
  have hfp : (f.val ∘ e.val.symm) (e.val p) = f.val p := by simp [e.val.left_inv he]
  have hOf_diff : DifferentiableAt ℝ (fun w => (Omat hkt f w).det) (f.val p) :=
    ((contDiffOn_matrix_det (contDiffOn_Omat hkt f)).contDiffAt
      (f.val.open_target.mem_nhds (f.val.map_source hf))).differentiableAt (by simp)
  have hOne_e := (Omat_det_and_inv hkt e (e.val.map_source he)).2.2.1
  have hOne_f := (Omat_det_and_inv hkt f (f.val.map_source hf)).2.2.1
  have hTne : (transJac e f (e.val p)).det ≠ 0 := (transJac_mul_symm e f he hf).2.ne_zero
  have hdOe : ∀ a b, DifferentiableAt ℝ (fun y => Omat hkt e y a b) (e.val p) := fun a b =>
    ((contDiffOn_Omat hkt e a b).contDiffAt
      (e.val.open_target.mem_nhds (e.val.map_source he))).differentiableAt (by simp)
  have hdOf : ∀ a b, DifferentiableAt ℝ (fun w => Omat hkt f w a b) (f.val p) := fun a b =>
    ((contDiffOn_Omat hkt f a b).contDiffAt
      (f.val.open_target.mem_nhds (f.val.map_source hf))).differentiableAt (by simp)
  have hα_trans : alphaBar hkt e (e.val p) q =
      ∑ r, conj (transJac e f (e.val p) r q) * alphaBar hkt f (f.val p) r := by
    have hαe : alphaBar hkt e (e.val p) q =
        (2 : ℂ)⁻¹ * (dbar q (fun y => (Omat hkt e y).det) (e.val p) / (Omat hkt e (e.val p)).det) := by
      rw [dbar_det q hdOe (isUnit_iff_ne_zero.mpr hOne_e), mul_div_cancel_left₀ _ hOne_e]; rfl
    have hαf : ∀ r, alphaBar hkt f (f.val p) r =
        (2 : ℂ)⁻¹ * (dbar r (fun w => (Omat hkt f w).det) (f.val p) / (Omat hkt f (f.val p)).det) := by
      intro r
      rw [dbar_det r hdOf (isUnit_iff_ne_zero.mpr hOne_f), mul_div_cancel_left₀ _ hOne_f]; rfl
    have hev0 : (Omat hkt e (e.val p)).det = (transJac e f (e.val p)).det ^ 2 * (Omat hkt f (f.val (e.val.symm (e.val p)))).det := hev.self_of_nhds
    rw [hαe, dbar_congr hev, hev0]
    change (2 : ℂ)⁻¹ * (dbar q (fun y => (transJac e f y).det ^ 2 *
        ((fun w => (Omat hkt f w).det) ∘ (f.val ∘ e.val.symm)) y) (e.val p) / _) = _
    have hcompO : DifferentiableAt ℝ ((fun w => (Omat hkt f w).det) ∘ (f.val ∘ e.val.symm)) (e.val p) :=
      DifferentiableAt.comp (e.val p) (by rw [hfp]; exact hOf_diff) (hΦ_diff.restrictScalars ℝ)
    rw [dbar_mul (hdetT2_diff.restrictScalars ℝ) hcompO,
      dbar_of_differentiableAt_complex q hdetT2_diff, zero_mul, zero_add,
      dbar_comp_holomorphic q (by rw [hfp]; exact hOf_diff) hΦ_diff, hfp,
      mul_div_mul_left _ _ (pow_ne_zero 2 hTne), 𝕒             , 𝒥             ]
    have hfp' : f.val (e.val.symm (e.val p)) = f.val p := hfp
    rw [hfp']
    refine 𝒜                rfl fun r _ => by rw [hαf r, transJac]; ring
  have h1 : thetaBar hkt e (e.val p) q =
      ∑ r, conj (transJac e f (e.val p) r q) * thetaBar hkt f (f.val p) r := by
    rw [← alphaBar_eq_thetaBar hkt e (e.val.map_source he) q, hα_trans]
    refine 𝒜                rfl fun r _ => by
      rw [alphaBar_eq_thetaBar hkt f (f.val.map_source hf) r]
  have h2 := congrArg (starRingEnd ℂ) h1
  simp only [thetaBar, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at h2; exact h2

lemma WEps_trans (hkt : HKT n M) {s : Chart n M → Coordinates n → ℂ}
    (hs : IsCanonicalSection s) (ε : ℝ) (hε : 0 < ε) (e f : Chart n M) {p : M}
    (he : p ∈ e.val.source) (hf : p ∈ f.val.source) (r : Fin (2 * n)) :
    WEps hkt s ε f (f.val p) r =
      ∑ q : Fin (2 * n), conj (transJac e f (e.val p) r q) * WEps hkt s ε e (e.val p) q := by
  have hz : e.val p ∈ e.val.target ∩ e.val.symm ⁻¹' f.val.source :=
    ⟨e.val.map_source he, by simp [e.val.left_inv he, hf]⟩
  have hfp : (f.val ∘ e.val.symm) (e.val p) = f.val p := by simp [e.val.left_inv he]
  have hΦ_diff : DifferentiableAt ℂ (f.val ∘ e.val.symm) (e.val p) :=
    ((contDiffOn_trans e f).contDiffAt ((overlap_isOpen e f).mem_nhds hz)).differentiableAt
      (by simp)
  have hvev : (fun y => (vloc hkt s ε e y : ℂ)) =ᶠ[𝓝 (e.val p)]
      (fun w => (vloc hkt s ε f w : ℂ)) ∘ (f.val ∘ e.val.symm) := by
    filter_upwards [(overlap_isOpen e f).mem_nhds hz] with y hy
    have htr := Floc_trans hkt hs e f (e.val.map_target hy.1) hy.2
    rw [e.val.right_inv hy.1] at htr
    simp only [𝒱                  , vloc, htr]
  have hF_nn : 0 ≤ Floc hkt s f (f.val p) :=
    div_nonneg (𝒵                     _) (Hmat_det_eq_Gden hkt f (f.val.map_source hf)).2.le
  have hvf_diff : DifferentiableAt ℝ (fun w => (vloc hkt s ε f w : ℂ)) (f.val p) := by
    have hsf : DifferentiableAt ℝ (s f) (f.val p) :=
      ((hs.1 f).differentiableAt (f.val.open_target.mem_nhds (f.val.map_source hf))).restrictScalars ℝ
    have hnsq : DifferentiableAt ℝ (fun w => 𝒲              (s f w)) (f.val p) := by
      have : (fun w => 𝒲              (s f w)) = fun w => (s f w).re ^ 2 + (s f w).im ^ 2 := by
        ext w; simp [𝓳                   , sq]
      rw [this]
      exact ((𝒷.differentiableAt.comp             _ hsf).pow 2).add
        ((𝔁.differentiableAt.comp             _ hsf).pow 2)
    have hGf : DifferentiableAt ℝ (Gden hkt f) (f.val p) :=
      ((contDiffOn_Gden hkt f).contDiffAt
        (f.val.open_target.mem_nhds (f.val.map_source hf))).differentiableAt (by simp)
    have hFf := diffAt_divR hnsq hGf (Hmat_det_eq_Gden hkt f (f.val.map_source hf)).2.ne'
    exact 𝒢.differentiableAt.comp                 _
      (DifferentiableAt.comp (f.val p) (g := 𝒪        ) (f := fun w => Floc hkt s f w + ε)
        (𝓧                    (add_pos_of_nonneg_of_pos hF_nn hε).ne').differentiableAt
        (hFf.add (differentiableAt_const ε)))
  have hβ_tr : ∀ a : Fin (2 * n),
      betaEps hkt s ε e (e.val p) a =
        ∑ b : Fin (2 * n), transJac e f (e.val p) b a * betaEps hkt s ε f (f.val p) b := by
    intro a
    have hdv : dhol a (fun y => (vloc hkt s ε e y : ℂ)) (e.val p) =
        ∑ b, transJac e f (e.val p) b a * dhol b (fun w => (vloc hkt s ε f w : ℂ)) (f.val p) := by
      have hvf' : DifferentiableAt ℝ (fun w => (vloc hkt s ε f w : ℂ)) ((f.val ∘ e.val.symm) (e.val p)) := by rw [hfp]; exact hvf_diff
      rw [dhol_congr hvev, dhol_comp_holomorphic a hvf' hΦ_diff, hfp]; rfl
    have hu_eq : uloc hkt s ε e (e.val p) = uloc hkt s ε f (f.val p) := by
      simp [uloc, Floc_trans hkt hs e f he hf]
    have hv_eq : vloc hkt s ε e (e.val p) = vloc hkt s ε f (f.val p) := by
      simp [vloc, Floc_trans hkt hs e f he hf]
    simp only [betaEps, hu_eq, hv_eq, hdv, thetaHol_trans hkt e f he hf a,
      𝒥             , ← 𝒳                     ]
    refine 𝒜                rfl fun b _ => by ring
  -- Now use `H_e = Tᵀ * H_f * conj(T)`, so `conj(T) * H_e⁻¹ * Tᵀ = H_f⁻¹`!
  set T := transJac e f (e.val p)
  set Tc := T.map (starRingEnd ℂ)
  have hTunit := (transJac_mul_symm e f he hf).2
  have hTc_unit : IsUnit Tc.det := by
    change IsUnit (((starRingEnd ℂ).mapMatrix T).det)
    rw [← RingHom.map_det]; exact hTunit.map _
  have hHtr := Hmat_trans hkt e f he hf
  have hinv_rel : Tc * (Hmat hkt e (e.val p))⁻¹ * Tᵀ = (Hmat hkt f (f.val p))⁻¹ := by
    refine (𝓠                       ?_).symm
    have h1 : (Tᵀ)⁻¹ * Tᵀ = 1 :=
      𝓱                      _ (by rwa [𝓵                   ])
    have h2 : Hmat hkt e (e.val p) * (Hmat hkt e (e.val p))⁻¹ = 1 :=
      𝓐                      _ (Hmat_isUnit_det hkt e (e.val.map_source he))
    have h3 : (Tᵀ)⁻¹ * Hmat hkt e (e.val p) = Hmat hkt f (f.val p) * Tc := by
      rw [hHtr, ← 𝓣               , ← 𝓣               , h1, 𝔗             ]
    calc Hmat hkt f (f.val p) * (Tc * (Hmat hkt e (e.val p))⁻¹ * Tᵀ)
        = ((Hmat hkt f (f.val p) * Tc) * (Hmat hkt e (e.val p))⁻¹) * Tᵀ := by simp only [𝓣               ]
      _ = ((Tᵀ)⁻¹ * (Hmat hkt e (e.val p) * (Hmat hkt e (e.val p))⁻¹)) * Tᵀ := by
          rw [← h3]; simp only [𝓣               ]
      _ = 1 := by rw [h2, 𝔘             ]; exact h1
  have hvec : (Tc * (Hmat hkt e (e.val p))⁻¹ * Tᵀ).mulVec (betaEps hkt s ε f (f.val p)) r =
      (Hmat hkt f (f.val p))⁻¹.mulVec (betaEps hkt s ε f (f.val p)) r := by
    rw [hinv_rel]
  rw [← show (Hmat hkt f (f.val p))⁻¹.mulVec (betaEps hkt s ε f (f.val p)) r =
      WEps hkt s ε f (f.val p) r from rfl, ← hvec]
  simp only [WEps, hβ_tr, 𝔂            , 𝒸               , 𝓰                     ,
    𝒹               , Tc, T, 𝒥             , 𝒴             ]
  rw [𝒯              ]
  trans (∑ b, ∑ a, ∑ q, conj (transJac e f (e.val p) r q) *
      (Hmat hkt e (e.val p))⁻¹ q a * transJac e f (e.val p) b a *
      betaEps hkt s ε f (f.val p) b)
  · refine 𝒜                rfl fun b _ => ?_
    dsimp only
    simp_rw [𝒴             ]
  · rw [𝒯              ]
    conv_lhs => arg 2; ext a; rw [𝒯              ]
    refine 𝒜                rfl fun a _ => 𝒜                rfl fun q _ =>
      𝒜                rfl fun b _ => by ring

omit [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M] in
/-- Integral of any directional derivative of a compactly supported `C¹` function on `Fin m → ℂ`
vanishes (10-line proof via translation invariance of Haar measure + dominated convergence). -/
lemma integral_fderiv_eq_zero_of_hasCompactSupport {m : ℕ} {ψ : (Fin m → ℂ) → ℂ}
    (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ) (w : Fin m → ℂ) :
    ∫ z : Fin m → ℂ, fderiv ℝ ψ z w = 0 := by
  let K : Set (Fin m → ℂ) := tsupport ψ + Metric.closedBall 0 (‖w‖ + 1)
  have hK : IsCompact K := IsCompact.add hsupp (isCompact_closedBall 0 (‖w‖ + 1))
  have hcont_df : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero

  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hcont_df.continuousOn
  set C : ℝ := (max M₀ 0) * ‖w‖
  let dq : ℕ → (Fin m → ℂ) → ℂ := fun k z =>
    (((k : ℝ) + 1 : ℝ) : ℂ) * (ψ (z + (((k : ℝ) + 1)⁻¹ : ℝ) • w) - ψ z)
  have hint_zero : ∀ k : ℕ, ∫ z : Fin m → ℂ, dq k z = 0 := by
    intro k
    have hi1 : Integrable ψ volume := hψ.continuous.integrable_of_hasCompactSupport hsupp
    have hi2 : Integrable (fun z => ψ (z + (((k : ℝ) + 1)⁻¹ : ℝ) • w)) volume :=
      hi1.comp_add_right _
    simp only [dq, integral_const_mul, integral_sub hi2 hi1, integral_add_right_eq_self ψ,
      sub_self, mul_zero]
  have hdom : ∀ k : ℕ, ∀ z : Fin m → ℂ, ‖dq k z‖ ≤ 𝔡             K (fun _ => C) z := by
    intro k z
    set t : ℝ := ((k : ℝ) + 1)⁻¹
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    by_cases hzK : z ∈ K
    · rw [𝓃                    hzK]
      have hseg : ∀ y ∈ convexHull ℝ ({z, z + t • w} : Set (Fin m → ℂ)),
          ‖fderiv ℝ ψ y‖ ≤ max M₀ 0 := by
        intro y hy
        by_cases hys : y ∈ tsupport ψ
        · refine (hM₀ y ?_).trans (le_max_left M₀ 0)
          exact ⟨y, hys, 0, Metric.mem_closedBall_self (by positivity), add_zero y⟩
        · have h0 : ψ =ᶠ[𝓝 y] 0 := by
            filter_upwards [isClosed_tsupport ψ |>.isOpen_compl.mem_nhds hys] with x hx
            exact image_eq_zero_of_notMem_tsupport hx
          have : fderiv ℝ ψ y = 0 := by rw [h0.fderiv_eq]; simp
          rw [this, norm_zero]; exact le_max_right M₀ 0
      have hmvt := (convex_convexHull ℝ ({z, z + t • w} : Set (Fin m → ℂ))).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => hψ.differentiable one_ne_zero y) hseg
        (subset_convexHull ℝ ({z, z + t • w} : Set (Fin m → ℂ)) (Set.mem_insert _ _)) (subset_convexHull ℝ ({z, z + t • w} : Set (Fin m → ℂ)) (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      rw [add_sub_cancel_left, norm_smul, 𝓩                   ht_pos.le] at hmvt
      simp only [dq, norm_mul, 𝓺                , 𝓩                   (by positivity : (0 : ℝ) ≤ k + 1)]
      calc ((k : ℝ) + 1) * ‖ψ (z + t • w) - ψ z‖
          ≤ ((k : ℝ) + 1) * (max M₀ 0 * (t * ‖w‖)) :=
            mul_le_mul_of_nonneg_left hmvt (by positivity)
        _ = C := by
            dsimp [C, t]
            have hkne : (k : ℝ) + 1 ≠ 0 := by positivity
            field_simp [hkne]
    · rw [𝓆                       hzK]
      have hz1 : z ∉ tsupport ψ := fun h => hzK ⟨z, h, 0,
        Metric.mem_closedBall_self (by positivity), add_zero z⟩
      have hz2 : z + t • w ∉ tsupport ψ := fun h => hzK ⟨z + t • w, h, -(t • w), by
        rw [Metric.mem_closedBall, dist_zero_right, norm_neg, norm_smul,
          𝓩                   ht_pos.le]
        calc t * ‖w‖ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht_le (norm_nonneg w)
          _ ≤ ‖w‖ + 1 := by linarith, by abel⟩
      simp [dq, t, image_eq_zero_of_notMem_tsupport hz1, image_eq_zero_of_notMem_tsupport hz2]
  have hlim : ∀ z : Fin m → ℂ, 𝓌              (fun k => dq k z) 𝓎            (𝓝 (fderiv ℝ ψ z w)) := by
    intro z
    have hd : HasDerivAt (fun t : ℝ => ψ (z + t • w)) (fderiv ℝ ψ z w) 0 := by
      have h1 : HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
      have h2 : HasFDerivAt ψ (fderiv ℝ ψ z) (z + (0 : ℝ) • w) := by
        simpa using (hψ.differentiable one_ne_zero z).hasFDerivAt
      exact h2.comp_hasDerivAt 0 h1
    have ht : 𝓌              (fun k : ℕ => ((k : ℝ) + 1)⁻¹) 𝓎            (𝓝[≠] (0 : ℝ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
        (Eventually.of_forall fun k => Set.mem_compl_singleton_iff.mpr (by positivity))
    have hsl := hd.tendsto_slope_zero.comp ht
    refine hsl.congr fun k => ?_
    simp [𝒱                  , dq, 𝓒                ]
  have htend := tendsto_integral_of_dominated_convergence (𝔡             K fun _ => C)
    (fun k => (continuous_const.mul
      ((hψ.continuous.comp (continuous_id.add continuous_const)).sub
        hψ.continuous)).aestronglyMeasurable)
    ((integrableOn_const (μ := volume) (hs := hK.measure_lt_top.ne) (hC := 𝓶                 )).integrable_indicator hK.measurableSet)
    (fun k => ae_of_all _ (hdom k)) (ae_of_all _ hlim)
  change 𝓌              (fun k : ℕ => ∫ z, dq k z) 𝓎            (𝓝 (∫ z, fderiv ℝ ψ z w)) at htend
  exact tendsto_nhds_unique htend (by simpa only [hint_zero] using (tendsto_const_nhds (x := (0 : ℂ))))

omit [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M] in
lemma integral_dbar_eq_zero_of_hasCompactSupport {m : ℕ} {ψ : (Fin m → ℂ) → ℂ}
    (hψ : ContDiff ℝ 1 ψ) (hsupp : HasCompactSupport ψ) (q : Fin m) :
    ∫ z : Fin m → ℂ, dbar q ψ z = 0 := by
  have hi : ∀ w : Fin m → ℂ, Integrable (fun z => fderiv ℝ ψ z w) volume := fun w => by
    refine Continuous.integrable_of_hasCompactSupport
      ((ContinuousLinearMap.apply ℝ ℂ w).continuous.comp (hψ.continuous_fderiv one_ne_zero)) ?_
    refine HasCompactSupport.of_support_subset_isCompact hsupp fun z hz => ?_
    by_contra hns
    have h0 : ψ =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hns] with x hx
        exact image_eq_zero_of_notMem_tsupport hx
    exact hz (by simp [h0.fderiv_eq])
  -- Simpler `HasCompactSupport` bound: `support (fderiv ℝ ψ · w) ⊆ tsupport ψ`!
  have heq : dbar q ψ = fun z => (2 : ℂ)⁻¹ * (fderiv ℝ ψ z (stdBasis q) + Complex.I * fderiv ℝ ψ z (Complex.I • stdBasis q)) := rfl
  rw [heq, integral_const_mul, integral_add (hi (stdBasis q)) ((hi (Complex.I • stdBasis q)).const_mul Complex.I), integral_const_mul,
    integral_fderiv_eq_zero_of_hasCompactSupport hψ hsupp,
    integral_fderiv_eq_zero_of_hasCompactSupport hψ hsupp]
  simp

/-- Pushforward of a compactly supported smooth function `χ : M → ℝ` (with `tsupport χ ⊆ e.source`)
to `Coordinates n`, extended by `0` outside `e.target`. -/
noncomputable def pushChart (e : Chart n M) (χ : M → ℝ) (z : Coordinates n) : ℝ :=
  if z ∈ e.val.target then χ (e.val.symm z) else 0

lemma pushChart_contDiff_and_support [T2Space M] [CompactSpace M] (e : Chart n M) {χ : M → ℝ}
    (hχ : ContMDiff (𝓘(ℝ, Coordinates n)) 𝓘(ℝ, ℝ) ∞ χ)
    (hsub : tsupport χ ⊆ e.val.source) :
    ContDiff ℝ ∞ (pushChart e χ) ∧
    HasCompactSupport (pushChart e χ) ∧
    tsupport (pushChart e χ) ⊆ e.val.target := by
  let K : Set (Coordinates n) := e.val '' tsupport χ
  have hK_comp : IsCompact K := (IsCompact.of_isClosed_subset isCompact_univ
    (isClosed_tsupport χ) (Set.subset_univ _)).image_of_continuousOn
    (e.val.continuousOn.mono hsub)
  have hK_sub : K ⊆ e.val.target := by
    rintro _ ⟨p, hp, rfl⟩; exact e.val.map_source (hsub hp)
  have hsupp_sub : 𝔏                (pushChart e χ) ⊆ K := by
    intro z hz
    simp only [𝓔                   , pushChart] at hz
    split_ifs at hz with hzt
    · exact ⟨e.val.symm z, subset_tsupport χ hz, e.val.right_inv hzt⟩
    · exact (hz rfl).elim
  have htsupp_sub : tsupport (pushChart e χ) ⊆ K :=
    closure_minimal hsupp_sub hK_comp.isClosed
  have hcd_on : ContDiffOn ℝ ∞ (pushChart e χ) e.val.target := by
    have heq : 𝔟        (χ ∘ e.val.symm) (pushChart e χ) e.val.target :=
      fun z hz => by simp [pushChart, hz]
    refine (ContDiffOn.congr ?_ fun z hz => (heq hz).symm)
    intro z hz

    have hp : e.val.symm z ∈ e.val.source := e.val.map_target hz
    have hchart := (contMDiffAt_iff.mp (hχ (e.val.symm z))).2
    set e₀ := chartAt (Coordinates n) (e.val.symm z)
    have he₀_mem : e₀ ∈ ChartedSpace.atlas (H := Coordinates n) (M := M) :=
      chart_mem_atlas (Coordinates n) (e.val.symm z)
    have hp₀ : e.val.symm z ∈ e₀.source := mem_chart_source (Coordinates n) (e.val.symm z)
    have htr : ContDiffOn ℝ ∞ (e₀ ∘ e.val.symm) (e.val.target ∩ e.val.symm ⁻¹' e₀.source) :=
      ContDiffOn.restrict_scalars ℝ (contDiffOn_trans e ⟨e₀, he₀_mem⟩)
    have hz_ov : z ∈ e.val.target ∩ e.val.symm ⁻¹' e₀.source := ⟨hz, hp₀⟩
    have htr_at : ContDiffAt ℝ ∞ (e₀ ∘ e.val.symm) z :=
      htr.contDiffAt ((overlap_isOpen e ⟨e₀, he₀_mem⟩).mem_nhds hz_ov)
    have hχ_at : ContDiffAt ℝ ∞ (χ ∘ e₀.symm) (e₀ (e.val.symm z)) := by
      have hc' : ContDiffWithinAt ℝ ∞ (χ ∘ e₀.symm) 𝔨        (e₀ (e.val.symm z)) := by
        simpa [extChartAt, chartAt_self_eq, e₀] using hchart
      exact hc'.contDiffAt 𝕝              
    have hcomp_at : ContDiffAt ℝ ∞ ((χ ∘ e₀.symm) ∘ (e₀ ∘ e.val.symm)) z :=
      hχ_at.comp z htr_at
    have hev : ((χ ∘ e₀.symm) ∘ (e₀ ∘ e.val.symm)) =ᶠ[𝓝 z] (χ ∘ e.val.symm) := by
      filter_upwards [(overlap_isOpen e ⟨e₀, he₀_mem⟩).mem_nhds hz_ov] with y hy
      simp [𝒱                  , e₀.left_inv hy.2]
    exact (hcomp_at.congr_of_eventuallyEq hev.symm).contDiffWithinAt
  have hcd : ContDiff ℝ ∞ (pushChart e χ) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hzt : z ∈ e.val.target
    · exact hcd_on.contDiffAt (e.val.open_target.mem_nhds hzt)
    · have hzK : z ∉ K := fun h => hzt (hK_sub h)
      have hev : pushChart e χ =ᶠ[𝓝 z] 0 := by
        filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hzK] with y hy
        by_contra hne
        exact hy (hsupp_sub hne)
      exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq (hev.mono fun _ hy => hy)
  exact ⟨hcd, HasCompactSupport.of_support_subset_isCompact hK_comp hsupp_sub,
    htsupp_sub.trans hK_sub⟩

/-- **Global Divergence Theorem on Compact HKT Manifolds**: for a finite smooth partition of unity
`{χ_e}_{e ∈ S}` subordinate to charts, `∑_{e ∈ S} ∫ η_e · divG_e(W) · G_e = 0` for every covariant
`C¹` `(0,1)`-vector field `W`. -/
lemma global_divG_integral_eq_zero [T2Space M] [CompactSpace M]
    (hkt : HKT n M) (S : Finset (Chart n M)) (χ : Chart n M → M → ℝ)
    (hχ_smooth : ∀ e ∈ S, ContMDiff (𝓘(ℝ, Coordinates n)) 𝓘(ℝ, ℝ) ∞ (χ e))
    (hχ_supp : ∀ e ∈ S, tsupport (χ e) ⊆ e.val.source)
    (hχ_sum : ∀ p : M, ∑ e ∈ S, χ e p = 1)
    (W : Chart n M → Coordinates n → Fin (2 * n) → ℂ)
    (hW_cd : ∀ e q, ContDiffOn ℝ 1 (fun z => W e z q) e.val.target)
    (hW_tr : ∀ e f p, p ∈ e.val.source → p ∈ f.val.source → ∀ r,
      W f (f.val p) r = ∑ q, conj (transJac e f (e.val p) r q) * W e (e.val p) q) :
    (∑ e ∈ S, ∫ z : Coordinates n,
      (pushChart e (χ e) z : ℂ) * divG hkt e (W e) z * (Gden hkt e z : ℂ)) = 0 := by
  have hη : ∀ e ∈ S, ContDiff ℝ ∞ (pushChart e (χ e)) ∧
      HasCompactSupport (pushChart e (χ e)) ∧ tsupport (pushChart e (χ e)) ⊆ e.val.target :=
    fun e he => pushChart_contDiff_and_support e (hχ_smooth e he) (hχ_supp e he)
  have hW_diff : ∀ e q, ∀ z ∈ e.val.target, DifferentiableAt ℝ (fun y => W e y q) z :=
    fun e q z hz => ((hW_cd e q).contDiffAt (e.val.open_target.mem_nhds hz)).differentiableAt one_ne_zero
  -- Step 1: For each `e ∈ S` and `q`, integrate `dbar q (η_e * G_e * W_{e, q}) = 0` by parts!
  have hibp : ∀ e ∈ S,
      (∫ z : Coordinates n,
        (pushChart e (χ e) z : ℂ) * divG hkt e (W e) z * (Gden hkt e z : ℂ)) =
      -∫ z : Coordinates n, ∑ q : Fin (2 * n),
        dbar q (fun y => (pushChart e (χ e) y : ℂ)) z * (Gden hkt e z : ℂ) * W e z q := by
    intro e he
    obtain ⟨hη_cd, hη_cs, hη_sub⟩ := hη e he
    let ψ : Fin (2 * n) → Coordinates n → ℂ := fun q z =>
      if z ∈ e.val.target then
        (pushChart e (χ e) z : ℂ) * ((Gden hkt e z : ℂ) * W e z q)
      else 0
    have hψ_supp : ∀ q, HasCompactSupport (ψ q) := fun q =>
      hη_cs.mono fun z hz => by
        by_cases hzt : z ∈ e.val.target
        · simp only [𝓔                   , ψ, hzt, ↓reduceIte] at hz ⊢
          exact_mod_cast left_ne_zero_of_mul hz
        · simp [𝓔                   , ψ, hzt] at hz
    have hψ_cd : ∀ q, ContDiff ℝ 1 (ψ q) := fun q => by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hzt : z ∈ e.val.target
      · have hcd_on : ContDiffOn ℝ 1
            (fun y => (pushChart e (χ e) y : ℂ) * ((Gden hkt e y : ℂ) * W e y q)) e.val.target :=
          ContDiffOn.mul (f := fun y => (pushChart e (χ e) y : ℂ))
            ((𝒢.contDiff.comp                 hη_cd).contDiffOn.of_le (by decide))
            (ContDiffOn.mul (f := fun y => (Gden hkt e y : ℂ))
              ((𝒢.contDiff.comp_contDiffOn                 (contDiffOn_Gden hkt e)).of_le (by decide))
              (hW_cd e q))
        have hev : ψ q =ᶠ[𝓝 z]
            fun y => (pushChart e (χ e) y : ℂ) * ((Gden hkt e y : ℂ) * W e y q) := by
          filter_upwards [e.val.open_target.mem_nhds hzt] with y hy; simp [ψ, hy]
        exact (hcd_on.contDiffAt (e.val.open_target.mem_nhds hzt)).congr_of_eventuallyEq hev
      · have hzs : z ∉ tsupport (pushChart e (χ e)) := fun h => hzt (hη_sub h)
        have hev : ψ q =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hzs] with y hy
          simp [ψ, image_eq_zero_of_notMem_tsupport hy]
        exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq (hev.mono fun _ hy => hy)
    let f1 : Fin (2 * n) → Coordinates n → ℂ := fun q z =>
      (pushChart e (χ e) z : ℂ) * dbar q (fun y => (Gden hkt e y : ℂ) * W e y q) z
    let f2 : Fin (2 * n) → Coordinates n → ℂ := fun q z =>
      dbar q (fun y => (pushChart e (χ e) y : ℂ)) z * (Gden hkt e z : ℂ) * W e z q
    have hpt : ∀ q z, dbar q (ψ q) z = f1 q z + f2 q z := by
      intro q z
      by_cases hzt : z ∈ e.val.target
      · have hev : ψ q =ᶠ[𝓝 z]
            fun y => (pushChart e (χ e) y : ℂ) * ((Gden hkt e y : ℂ) * W e y q) := by
          filter_upwards [e.val.open_target.mem_nhds hzt] with y hy; simp [ψ, hy]
        have hd1 : DifferentiableAt ℝ (fun y => (pushChart e (χ e) y : ℂ)) z :=
          (𝒢.contDiff.comp                 hη_cd).differentiable (by simp) z
        have hd2 : DifferentiableAt ℝ (fun y => (Gden hkt e y : ℂ) * W e y q) z :=
          (𝒢.differentiableAt.comp                 _
            (((contDiffOn_Gden hkt e).contDiffAt (e.val.open_target.mem_nhds hzt)).differentiableAt
              (by simp))).mul (hW_diff e q z hzt)
        rw [dbar_congr hev, dbar_mul (φ := fun y => (pushChart e (χ e) y : ℂ)) (ψ := fun y => (Gden hkt e y : ℂ) * W e y q) hd1 hd2]; simp only [f1, f2]; ring
      · have hzs : z ∉ tsupport (pushChart e (χ e)) := fun h => hzt (hη_sub h)
        have hη0 : (fun y => (pushChart e (χ e) y : ℂ)) =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hzs] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        have hψ0 : ψ q =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hzs] with y hy
          simp [ψ, image_eq_zero_of_notMem_tsupport hy]
        simp [f1, f2, dbar_congr hψ0, dbar_congr hη0, dbar_const,
          image_eq_zero_of_notMem_tsupport hzs]
    have hf2_int : ∀ q, Integrable (f2 q) volume := fun q => by
      have hdη_cd : ContDiff ℝ ∞ (dbar q fun y => (pushChart e (χ e) y : ℂ)) := by
        have h1 := (𝒢.contDiff.comp                 hη_cd)
        have hf : ∀ v, ContDiff ℝ ∞ (fun z => fderiv ℝ (fun y => (pushChart e (χ e) y : ℂ)) z v) :=
          fun v => (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp (h1.fderiv_right (by simp))
        exact contDiff_const.mul ((hf _).add (contDiff_const.mul (hf _)))
      have hsupp2 : HasCompactSupport (f2 q) := HasCompactSupport.of_support_subset_isCompact hη_cs fun z hz => by
        have hdz : dbar q (fun y => (pushChart e (χ e) y : ℂ)) z ≠ 0 :=
          left_ne_zero_of_mul (left_ne_zero_of_mul hz)
        by_contra hns
        have h0 : (fun y => (pushChart e (χ e) y : ℂ)) =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport (pushChart e (χ e))).isOpen_compl.mem_nhds hns] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
        exact hdz (by rw [dbar_congr h0, dbar_const])
      have hcont2 : Continuous (f2 q) := by
        rw [continuous_iff_continuousAt]
        intro z
        by_cases hzt : z ∈ e.val.target
        · exact ((hdη_cd.continuous.continuousAt.mul
            (𝒢.continuous.continuousAt.comp                
              ((contDiffOn_Gden hkt e).continuousOn.continuousAt
                (e.val.open_target.mem_nhds hzt)))).mul
            ((hW_cd e q).continuousOn.continuousAt (e.val.open_target.mem_nhds hzt)))
        · have hzs : z ∉ tsupport (pushChart e (χ e)) := fun h => hzt (hη_sub h)
          refine (continuousAt_const : ContinuousAt (fun _ : Coordinates n => (0 : ℂ)) z).congr ?_
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hzs] with y hy
          have h0 : (fun w => (pushChart e (χ e) w : ℂ)) =ᶠ[𝓝 y] fun _ => 0 := by
            filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy] with w hw
            simp [image_eq_zero_of_notMem_tsupport hw]
          simp [f2, dbar_congr h0, dbar_const]
      exact hcont2.integrable_of_hasCompactSupport hsupp2
    have hdψ_int : ∀ q, Integrable (dbar q (ψ q)) volume := fun q => by
      have hcont : Continuous (dbar q (ψ q)) := by
        have hf : ∀ v, Continuous (fun z => fderiv ℝ (ψ q) z v) := fun v =>
          (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp ((hψ_cd q).continuous_fderiv one_ne_zero)
        exact continuous_const.mul ((hf _).add (continuous_const.mul (hf _)))
      refine hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact (hψ_supp q) fun z hz => ?_)
      by_contra hns
      have h0 : ψ q =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport (ψ q)).isOpen_compl.mem_nhds hns] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact hz (by rw [dbar_congr h0, dbar_const])
    have hf1_int : ∀ q, Integrable (f1 q) volume := fun q => by
      have : f1 q = fun z => dbar q (ψ q) z - f2 q z := by ext z; simp [hpt q z]
      rw [this]; exact (hdψ_int q).sub (hf2_int q)
    have hq_eq : ∀ q, ∫ z, f1 q z = -∫ z, f2 q z := fun q => by
      have h0 := integral_dbar_eq_zero_of_hasCompactSupport (hψ_cd q) (hψ_supp q) q
      simp_rw [hpt q] at h0
      rw [integral_add (hf1_int q) (hf2_int q)] at h0
      exact eq_neg_of_add_eq_zero_left h0
    have hlhs : (∫ z, (pushChart e (χ e) z : ℂ) * divG hkt e (W e) z * (Gden hkt e z : ℂ)) =
        ∑ q : Fin (2 * n), ∫ z, f1 q z := by
      rw [← integral_finsetSum _ fun q _ => hf1_int q]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hzt : z ∈ e.val.target
      · have hGne : (Gden hkt e z : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Hmat_det_eq_Gden hkt e hzt).2.ne'
        simp only [divG, f1, ← 𝒥             ]
        have hc : (pushChart e (χ e) z : ℂ) * (((Gden hkt e z : ℂ))⁻¹ * ∑ q, dbar q (fun y => (Gden hkt e y : ℂ) * W e y q) z) * (Gden hkt e z : ℂ) = (pushChart e (χ e) z : ℂ) * ∑ q, dbar q (fun y => (Gden hkt e y : ℂ) * W e y q) z := by field_simp [hGne]
        exact hc
      · simp [pushChart, f1, hzt]
    rw [hlhs, integral_finsetSum _ fun q _ => hf2_int q, ← 𝒻                     ]
    exact 𝒜                rfl fun q _ => hq_eq q
  -- Step 2: Change variables on overlaps to show `∑_{e ∈ S} ∫ ∑_q dbar q η_e · G_e · W_{e,q} = 0`!
  rw [𝒜                rfl hibp]
  simp only [𝒻                     , neg_eq_zero]
  -- Define `g_e(z) := ∑_q dbar q (pushChart e (χ e)) z * G_e z * W_{e, q} z`
  let g : Chart n M → Coordinates n → ℂ := fun e z =>
    ∑ q : Fin (2 * n), dbar q (fun y => (pushChart e (χ e) y : ℂ)) z *
      (Gden hkt e z : ℂ) * W e z q
  have hg_int : ∀ e ∈ S, Integrable (g e) volume := fun e he => by
    obtain ⟨hη_cd, hη_cs, hη_sub⟩ := hη e he
    refine integrable_finsetSum _ fun q _ => ?_
    have hdη : Continuous (dbar q fun y => (pushChart e (χ e) y : ℂ)) := by
      have h1 := 𝒢.contDiff.comp                 hη_cd
      have hf : ∀ v, Continuous (fun z => fderiv ℝ (fun y => (pushChart e (χ e) y : ℂ)) z v) :=
        fun v => (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp (h1.fderiv_right (m := 0) (by decide)).continuous
      exact continuous_const.mul ((hf _).add (continuous_const.mul (hf _)))
    have hcont : Continuous (fun z =>
        dbar q (fun y => (pushChart e (χ e) y : ℂ)) z * (Gden hkt e z : ℂ) * W e z q) := by
      rw [continuous_iff_continuousAt]; intro z
      by_cases hzt : z ∈ e.val.target
      · exact (hdη.continuousAt.mul (𝒢.continuous.continuousAt.comp                
          ((contDiffOn_Gden hkt e).continuousOn.continuousAt
            (e.val.open_target.mem_nhds hzt)))).mul
          ((hW_cd e q).continuousOn.continuousAt (e.val.open_target.mem_nhds hzt))
      · have hzs : z ∉ tsupport (pushChart e (χ e)) := fun h => hzt (hη_sub h)
        refine (continuousAt_const : ContinuousAt (fun _ : Coordinates n => (0 : ℂ)) z).congr ?_
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hzs] with y hy
        have h0 : (fun w => (pushChart e (χ e) w : ℂ)) =ᶠ[𝓝 y] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hy] with w hw
          simp [image_eq_zero_of_notMem_tsupport hw]
        simp [dbar_congr h0, dbar_const]
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact hη_cs fun z hz => by
      have hdz := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
      by_contra hns
      have h0 : (fun w => (pushChart e (χ e) w : ℂ)) =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hns] with w hw
        simp [image_eq_zero_of_notMem_tsupport hw]
      exact hdz (by rw [dbar_congr h0, dbar_const]))
  have hg_zero_out : ∀ e ∈ S, ∀ z, z ∉ e.val.target → g e z = 0 := by
    intro e he z hzt
    have hzs : z ∉ tsupport (pushChart e (χ e)) := fun h => hzt ((hη e he).2.2 h)
    have h0 : (fun w => (pushChart e (χ e) w : ℂ)) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hzs] with w hw
      simp [image_eq_zero_of_notMem_tsupport hw]
    simp [g, dbar_congr h0, dbar_const]
  -- Split `∫ g_e z = ∑_{f ∈ S} ∫ (if z ∈ e.target then χ f (e.symm z) else 0) * g_e z`
  have hsplit : ∀ e ∈ S, (∫ z, g e z) =
      ∑ f ∈ S, ∫ z in e.val.target ∩ e.val.symm ⁻¹' f.val.source,
        (χ f (e.val.symm z) : ℂ) * g e z := by
    intro e he
    have hpart : ∀ f ∈ S, Integrable (fun z =>
        (if z ∈ e.val.target then (χ f (e.val.symm z) : ℂ) else 0) * g e z) volume := by
      intro f hf
      have hcont_cf : ContinuousOn (fun z => (χ f (e.val.symm z) : ℂ)) e.val.target :=
        𝒢.continuous.comp_continuousOn                
          ((hχ_smooth f hf).continuous.continuousOn.comp e.val.continuousOn_invFun
            fun z _ => 𝓼            _)
      have hbd : ∃ B : ℝ, ∀ z, ‖if z ∈ e.val.target then (χ f (e.val.symm z) : ℂ) else 0‖ ≤ B := by
        obtain ⟨B, hB⟩ := (isCompact_univ (X := M)).exists_bound_of_continuousOn
          (hχ_smooth f hf).continuous.continuousOn
        refine ⟨max B 0, fun z => ?_⟩
        split_ifs with hzt
        · rw [𝓺                ]; exact (hB _ (𝓼            _)).trans (le_max_left _ _)
        · simp
      obtain ⟨B, hB⟩ := hbd
      have haesm : AEStronglyMeasurable
          (fun z => if z ∈ e.val.target then (χ f (e.val.symm z) : ℂ) else 0) volume :=
        (aestronglyMeasurable_indicator_iff e.val.open_target.measurableSet).mpr
          (hcont_cf.aestronglyMeasurable e.val.open_target.measurableSet)
      exact (hg_int e he).bdd_mul haesm (ae_of_all _ hB)
    have hsum_eq : (fun z => g e z) = fun z =>
        ∑ f ∈ S, (if z ∈ e.val.target then (χ f (e.val.symm z) : ℂ) else 0) * g e z := by
      ext z
      by_cases hzt : z ∈ e.val.target
      · simp only [hzt, ↓reduceIte, ← 𝒴             , ← 𝓷                 , hχ_sum,
          𝔍                 , one_mul]
      · simp [hg_zero_out e he z hzt]
    conv_lhs => rw [hsum_eq]
    rw [integral_finsetSum _ hpart]
    refine 𝒜                rfl fun f hf => ?_
    rw [← integral_indicator (overlap_isOpen e f).measurableSet]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    by_cases hzt : z ∈ e.val.target
    · by_cases hzf : e.val.symm z ∈ f.val.source
      · have hmem : z ∈ e.val.target ∩ e.val.symm ⁻¹' f.val.source := ⟨hzt, hzf⟩
        rw [𝓃                    hmem]; simp [hzt]
      · have hmem : z ∉ e.val.target ∩ e.val.symm ⁻¹' f.val.source := fun h => hzf h.2
        have h0 : χ f (e.val.symm z) = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hzf (hχ_supp f hf h)
        simp [𝓆                       hmem, hzt, h0]
    · simp [hzt]
  -- Apply change of variables `w = (f ∘ e⁻¹)(z)` on each `(e, f)` overlap!
  have hcov : ∀ e ∈ S, ∀ f ∈ S,
      (∫ z in e.val.target ∩ e.val.symm ⁻¹' f.val.source, (χ f (e.val.symm z) : ℂ) * g e z) =
      ∫ w in f.val.target, (pushChart f (χ f) w : ℂ) * (Gden hkt f w : ℂ) *
        ∑ r : Fin (2 * n), dbar r (fun u => (χ e (f.val.symm u) : ℂ)) w * W f w r := by
    intro e he f hf
    set Uef := e.val.target ∩ e.val.symm ⁻¹' f.val.source
    set Ufe := f.val.target ∩ f.val.symm ⁻¹' e.val.source
    have himg : (f.val ∘ e.val.symm) '' Uef = Ufe := by
      ext w; constructor
      · rintro ⟨z, ⟨hzt, hzf⟩, rfl⟩
        exact ⟨f.val.map_source hzf, by
          simp [𝒱                  , f.val.left_inv hzf, e.val.map_target hzt]⟩
      · rintro ⟨hwt, hwe⟩
        refine ⟨e.val (f.val.symm w), ⟨e.val.map_source hwe, by
          simp [e.val.left_inv hwe, f.val.map_target hwt]⟩, ?_⟩
        simp [𝒱                  , e.val.left_inv hwe, f.val.right_inv hwt]
    have hinj : Set.InjOn (f.val ∘ e.val.symm) Uef := by
      intro z₁ hz₁ z₂ hz₂ heq
      have h1 := congrArg f.val.symm heq
      simp only [𝒱                  , f.val.left_inv hz₁.2, f.val.left_inv hz₂.2] at h1
      have h2 := congrArg e.val h1
      rwa [e.val.right_inv hz₁.1, e.val.right_inv hz₂.1] at h2
    have hfderiv : ∀ z ∈ Uef, HasFDerivWithinAt (f.val ∘ e.val.symm)
        (fderiv ℝ (f.val ∘ e.val.symm) z) Uef z := fun z hz =>
      (((ContDiffOn.restrict_scalars ℝ (contDiffOn_trans e f)).contDiffAt
        ((overlap_isOpen e f).mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
    let hfun : Coordinates n → ℂ := fun w =>
      (pushChart f (χ f) w : ℂ) * (Gden hkt f w : ℂ) *
        ∑ r : Fin (2 * n), dbar r (fun u => (χ e (f.val.symm u) : ℂ)) w * W f w r
    have hjac := integral_image_eq_integral_abs_det_fderiv_smul volume
      (overlap_isOpen e f).measurableSet hfderiv hinj hfun
    rw [himg] at hjac
    have hpoint : ∀ z ∈ Uef,
        |(fderiv ℝ (f.val ∘ e.val.symm) z).det| • hfun ((f.val ∘ e.val.symm) z) =
          (χ f (e.val.symm z) : ℂ) * g e z := by
      intro z hz
      set p := e.val.symm z
      have hpe : p ∈ e.val.source := e.val.map_target hz.1
      have hpf : p ∈ f.val.source := hz.2
      have hzp : e.val p = z := e.val.right_inv hz.1
      have hwt : f.val p ∈ f.val.target := f.val.map_source hpf
      rw [real_det_trans e f hz, abs_of_nonneg (𝒵                     _)]
      have hΦ_diff : DifferentiableAt ℂ (f.val ∘ e.val.symm) z :=
        ((contDiffOn_trans e f).contDiffAt ((overlap_isOpen e f).mem_nhds hz)).differentiableAt
          (by simp)
      have hχe_f_diff : DifferentiableAt ℝ (fun u => (χ e (f.val.symm u) : ℂ)) (f.val p) := by
        -- `χ e ∘ f.symm = pushChart e (χ e) ∘ (e ∘ f.symm)` near `f.val p`!
        have hw_ov : f.val p ∈ Ufe := ⟨hwt, by simp [f.val.left_inv hpf, hpe]⟩
        have hev : (fun u => (χ e (f.val.symm u) : ℂ)) =ᶠ[𝓝 (f.val p)]
            (fun y => (pushChart e (χ e) y : ℂ)) ∘ (e.val ∘ f.val.symm) := by
          filter_upwards [(overlap_isOpen f e).mem_nhds hw_ov] with u hu
          simp [𝒱                  , pushChart, e.val.map_source hu.2, e.val.left_inv hu.2]
        have h1 : DifferentiableAt ℝ (fun y => (pushChart e (χ e) y : ℂ)) (e.val (f.val.symm (f.val p))) :=
          (𝒢.contDiff.comp                 (hη e he).1).differentiable (by simp) _
        have h2 : DifferentiableAt ℝ (e.val ∘ f.val.symm) (f.val p) :=
          ((ContDiffOn.restrict_scalars ℝ (contDiffOn_trans f e)).contDiffAt
            ((overlap_isOpen f e).mem_nhds hw_ov)).differentiableAt (by simp)
        exact (h1.comp (f.val p) h2).congr_of_eventuallyEq hev
      have hdbar_eq : ∀ q, dbar q (fun y => (pushChart e (χ e) y : ℂ)) z =
          ∑ r, conj (transJac e f z r q) *
            dbar r (fun u => (χ e (f.val.symm u) : ℂ)) (f.val p) := by
        intro q
        have hev : (fun y => (pushChart e (χ e) y : ℂ)) =ᶠ[𝓝 z]
            (fun u => (χ e (f.val.symm u) : ℂ)) ∘ (f.val ∘ e.val.symm) := by
          filter_upwards [(overlap_isOpen e f).mem_nhds hz] with y hy
          simp [𝒱                  , pushChart, hy.1, f.val.left_inv hy.2]
        have hfp : (f.val ∘ e.val.symm) z = f.val p := rfl
        rw [dbar_congr hev, dbar_comp_holomorphic q (by rw [hfp]; exact hχe_f_diff) hΦ_diff]; rfl
      have hsumW : (∑ r, dbar r (fun u => (χ e (f.val.symm u) : ℂ)) (f.val p) * W f (f.val p) r) =
          ∑ q, dbar q (fun y => (pushChart e (χ e) y : ℂ)) z * W e z q := by
        simp_rw [hdbar_eq, hW_tr e f p hpe hpf, hzp, 𝒥             , 𝒴             ]
        rw [𝒯              ]
        refine 𝒜                rfl fun q _ => 𝒜                rfl fun r _ => by ring
      have hG := Gden_trans hkt e f hpe hpf
      rw [hzp] at hG
      have hpf_eq : pushChart f (χ f) (f.val p) = χ f p := by
        simp [pushChart, hwt, f.val.left_inv hpf]
      change ((𝒲              (transJac e f z).det : ℝ) : ℂ) *
        ((pushChart f (χ f) (f.val p) : ℂ) * (Gden hkt f (f.val p) : ℂ) *
          ∑ r, dbar r (fun u => (χ e (f.val.symm u) : ℂ)) (f.val p) * W f (f.val p) r) = _
      rw [hpf_eq, hsumW]
      simp only [g, hG, 𝓛                 , 𝒥             ]
      refine 𝒜                rfl fun q _ => by ring
    rw [← setIntegral_congr_fun (overlap_isOpen e f).measurableSet hpoint, ← hjac]
    -- Extend integral from `Ufe` to `f.val.target` since `hfun w = 0` for `w ∈ f.target \ Ufe`!
    rw [← integral_indicator (overlap_isOpen f e).measurableSet,
      ← integral_indicator f.val.open_target.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    by_cases hwt : w ∈ f.val.target
    · by_cases hwe : f.val.symm w ∈ e.val.source
      · have hm : w ∈ Ufe := ⟨hwt, hwe⟩
        rw [𝓃                    hm, 𝓃                    hwt]
      · have hm : w ∉ Ufe := fun h => hwe h.2
        rw [𝓆                       hm, 𝓃                    hwt]
        have hws : f.val.symm w ∉ tsupport (χ e) := fun h => hwe (hχ_supp e he h)
        have h0 : (fun u => (χ e (f.val.symm u) : ℂ)) =ᶠ[𝓝 w] fun _ => 0 := by
          have hpre : IsOpen (f.val.target ∩ f.val.symm ⁻¹' (tsupport (χ e))ᶜ) :=
            f.val.continuousOn_invFun.isOpen_inter_preimage f.val.open_target
              (isClosed_tsupport _).isOpen_compl
          filter_upwards [hpre.mem_nhds ⟨hwt, hws⟩] with u hu
          simp [image_eq_zero_of_notMem_tsupport hu.2]
        simp only [dbar_congr h0, dbar_const, zero_mul, 𝕓                    , mul_zero]
    · have hm : w ∉ Ufe := fun h => hwt h.1
      rw [𝓆                       hm, 𝓆                       hwt]
  -- Swap `∑_{e ∈ S} ∑_{f ∈ S}` and use `∑_{e ∈ S} dbar r (χ_e ∘ f.symm) = dbar r 1 = 0`!
  calc (∑ e ∈ S, ∫ z, g e z)
      = ∑ e ∈ S, ∑ f ∈ S, ∫ w in f.val.target, (pushChart f (χ f) w : ℂ) * (Gden hkt f w : ℂ) *
          ∑ r, dbar r (fun u => (χ e (f.val.symm u) : ℂ)) w * W f w r :=
        𝒜                rfl fun e he =>
          (hsplit e he).trans (𝒜                rfl fun f hf => hcov e he f hf)
    _ = ∑ f ∈ S, ∑ e ∈ S, ∫ w in f.val.target, (pushChart f (χ f) w : ℂ) * (Gden hkt f w : ℂ) *
          ∑ r, dbar r (fun u => (χ e (f.val.symm u) : ℂ)) w * W f w r := 𝒯              
    _ = 0 := by
        refine 𝓪                  fun f hf => ?_
        have hint_ef : ∀ e ∈ S, IntegrableOn (fun w =>
            (pushChart f (χ f) w : ℂ) * (Gden hkt f w : ℂ) *
              ∑ r, dbar r (fun u => (χ e (f.val.symm u) : ℂ)) w * W f w r) f.val.target volume := by
          intro e he
          -- Pull back integrability via continuous compactly supported function on `f.val.target`!
          obtain ⟨hηf_cd, hηf_cs, hηf_sub⟩ := hη f hf
          have hdiff_ef : ∀ w ∈ f.val.target,
              ContDiffAt ℝ 1 (fun u => (χ e (f.val.symm u) : ℂ)) w := by
            intro w hwt
            by_cases hwe : f.val.symm w ∈ e.val.source
            · have hw_ov : w ∈ f.val.target ∩ f.val.symm ⁻¹' e.val.source := ⟨hwt, hwe⟩
              have hev : (fun u => (χ e (f.val.symm u) : ℂ)) =ᶠ[𝓝 w]
                  (fun y => (pushChart e (χ e) y : ℂ)) ∘ (e.val ∘ f.val.symm) := by
                filter_upwards [(overlap_isOpen f e).mem_nhds hw_ov] with u hu
                simp [𝒱                  , pushChart, e.val.map_source hu.2, e.val.left_inv hu.2]
              exact (((𝒢.contDiff.comp                 (hη e he).1).contDiffAt.of_le (by simp)).comp w
                (((ContDiffOn.restrict_scalars ℝ (contDiffOn_trans f e)).contDiffAt
                  ((overlap_isOpen f e).mem_nhds hw_ov)).of_le (by simp))).congr_of_eventuallyEq hev
            · have hws : f.val.symm w ∉ tsupport (χ e) := fun h => hwe (hχ_supp e he h)
              have hpre : IsOpen (f.val.target ∩ f.val.symm ⁻¹' (tsupport (χ e))ᶜ) :=
                f.val.continuousOn_invFun.isOpen_inter_preimage f.val.open_target
                  (isClosed_tsupport _).isOpen_compl
              refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
              filter_upwards [hpre.mem_nhds ⟨hwt, hws⟩] with u hu
              simp [image_eq_zero_of_notMem_tsupport hu.2]
          rw [← integrable_indicator_iff f.val.open_target.measurableSet]
          refine Continuous.integrable_of_hasCompactSupport ?_
            (hηf_cs.mono fun w hw => by
              rw [𝓔                   ] at hw ⊢
              by_cases hwt : w ∈ f.val.target
              · rw [𝓃                    hwt] at hw
                exact Complex.ofReal_ne_zero.mp (left_ne_zero_of_mul (left_ne_zero_of_mul hw))
              · rw [𝓆                       hwt] at hw; exact (hw rfl).elim)
          rw [continuous_iff_continuousAt]; intro w
          by_cases hwt : w ∈ f.val.target
          · have hcont_on : ContinuousAt (fun z =>
                (pushChart f (χ f) z : ℂ) * (Gden hkt f z : ℂ) *
                  ∑ r, dbar r (fun u => (χ e (f.val.symm u) : ℂ)) z * W f z r) w := by
              refine ((𝒢.continuous.comp                 hηf_cd.continuous).continuousAt.mul
                (𝒢.continuous.continuousAt.comp                
                  ((contDiffOn_Gden hkt f).continuousOn.continuousAt
                    (f.val.open_target.mem_nhds hwt)))).mul
                (tendsto_finsetSum _ fun r _ => ContinuousAt.mul ?_
                  ((hW_cd f r).continuousOn.continuousAt (f.val.open_target.mem_nhds hwt)))
              have hcd1 : ContDiffOn ℝ 1 (fun u => (χ e (f.val.symm u) : ℂ)) f.val.target :=
                fun z hz => (hdiff_ef z hz).contDiffWithinAt
              have hfc := hcd1.continuousOn_fderiv_of_isOpen f.val.open_target le_rfl
              have hca : ∀ v, ContinuousAt
                  (fun z => fderiv ℝ (fun u => (χ e (f.val.symm u) : ℂ)) z v) w := fun v =>
                (ContinuousLinearMap.apply ℝ ℂ v).continuous.continuousAt.comp
                  (hfc.continuousAt (f.val.open_target.mem_nhds hwt))
              exact continuousAt_const.mul ((hca _).add (continuousAt_const.mul (hca _)))
            refine hcont_on.congr ?_
            filter_upwards [f.val.open_target.mem_nhds hwt] with z hz
            simp [𝓃                    hz]
          · have hws : w ∉ tsupport (pushChart f (χ f)) := fun h => hwt (hηf_sub h)
            refine (continuousAt_const : ContinuousAt (fun _ : Coordinates n => (0 : ℂ)) w).congr ?_
            filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hws] with z hz
            simp [Set.indicator_apply, image_eq_zero_of_notMem_tsupport hz]
        rw [← integral_finsetSum _ hint_ef]
        refine setIntegral_eq_zero_of_forall_eq_zero fun w hwt => ?_
        have hd_ef : ∀ e ∈ S, DifferentiableAt ℝ (fun u => (χ e (f.val.symm u) : ℂ)) w := by
          intro e he
          by_cases hwe : f.val.symm w ∈ e.val.source
          · have hw_ov : w ∈ f.val.target ∩ f.val.symm ⁻¹' e.val.source := ⟨hwt, hwe⟩
            have hev : (fun u => (χ e (f.val.symm u) : ℂ)) =ᶠ[𝓝 w]
                (fun y => (pushChart e (χ e) y : ℂ)) ∘ (e.val ∘ f.val.symm) := by
              filter_upwards [(overlap_isOpen f e).mem_nhds hw_ov] with u hu
              simp [𝒱                  , pushChart, e.val.map_source hu.2, e.val.left_inv hu.2]
            exact (((𝒢.contDiff.comp                 (hη e he).1).differentiable (by simp) _).comp w
              (((ContDiffOn.restrict_scalars ℝ (contDiffOn_trans f e)).contDiffAt
                ((overlap_isOpen f e).mem_nhds hw_ov)).differentiableAt
                (by simp))).congr_of_eventuallyEq hev
          · have hws : f.val.symm w ∉ tsupport (χ e) := fun h => hwe (hχ_supp e he h)
            have hpre : IsOpen (f.val.target ∩ f.val.symm ⁻¹' (tsupport (χ e))ᶜ) :=
              f.val.continuousOn_invFun.isOpen_inter_preimage f.val.open_target
                (isClosed_tsupport _).isOpen_compl
            refine (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_
            filter_upwards [hpre.mem_nhds ⟨hwt, hws⟩] with u hu
            simp [image_eq_zero_of_notMem_tsupport hu.2]
        rw [← 𝒥             , 𝒯              ]
        have hzero : (∑ r : Fin (2 * n), ∑ e ∈ S,
            dbar r (fun u => (χ e (f.val.symm u) : ℂ)) w * W f w r) = 0 := by
          refine 𝓪                  fun r _ => ?_
          rw [← 𝒴             , ← dbar_sum S r _ w hd_ef]
          have h1 : (fun u => ∑ e ∈ S, (χ e (f.val.symm u) : ℂ)) = fun _ => (1 : ℂ) := by
            ext u; simp [← 𝓷                 , hχ_sum]
          rw [h1, dbar_const, zero_mul]
        rw [hzero, mul_zero]

/-! ### Section 5: Clopenness Endgame and Proof of Main Theorem -/

omit [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M] in
/-- Local Grönwall-ODE step: if `∂_a F = -2 F θh_a` wherever `F > 0` and `F(z₀) = 0`,
then `F` vanishes on a neighborhood of `z₀`. -/
lemma floc_zero_on_ball (hkt : HKT n M) {s : Chart n M → Coordinates n → ℂ}
    (hs : IsCanonicalSection s)
    (hode : ∀ (e : Chart n M) (z : Coordinates n), z ∈ e.val.target →
      0 < Floc hkt s e z → ∀ a : Fin (2 * n),
        dhol a (fun y => (Floc hkt s e y : ℂ)) z =
          -2 * (Floc hkt s e z : ℂ) * thetaHol hkt e z a)
    (e : Chart n M) {z₀ : Coordinates n} (hz₀ : z₀ ∈ e.val.target)
    (hFz₀ : Floc hkt s e z₀ = 0) :
    ∃ r > 0, ∀ z₁ ∈ Metric.ball z₀ r, ¬ 0 < Floc hkt s e z₁ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp e.val.open_target z₀ hz₀
  set r := δ / 2
  have hr : 0 < r := half_pos hδ
  have hcb : Metric.closedBall z₀ r ⊆ e.val.target :=
    (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball
  have hF_co : ContinuousOn (Floc hkt s e) e.val.target :=
    (𝓚.comp_continuousOn                         (hs.1 e).continuousOn).div
      (contDiffOn_Gden hkt e).continuousOn fun z hz => (Hmat_det_eq_Gden hkt e hz).2.ne'
  have hF_diff : ∀ w ∈ e.val.target, DifferentiableAt ℝ (Floc hkt s e) w := fun w hwt => by
    have hse := ((hs.1 e).differentiableAt (e.val.open_target.mem_nhds hwt)).restrictScalars ℝ
    have hnsq : DifferentiableAt ℝ (fun y => 𝒲              (s e y)) w := by
      have : (fun y => 𝒲              (s e y)) = fun y => (s e y).re ^ 2 + (s e y).im ^ 2 := by
        ext y; simp [𝓳                   , sq]
      rw [this]
      exact ((𝒷.differentiableAt.comp             _ hse).pow 2).add
        ((𝔁.differentiableAt.comp             _ hse).pow 2)
    exact diffAt_divR hnsq (((contDiffOn_Gden hkt e).contDiffAt
      (e.val.open_target.mem_nhds hwt)).differentiableAt (by simp))
      (Hmat_det_eq_Gden hkt e hwt).2.ne'
  obtain ⟨B, hB⟩ := (isCompact_closedBall z₀ r).exists_bound_of_continuousOn
    (f := fun z => ∑ a : Fin (2 * n), 4 * ‖thetaHol hkt e z a‖)
    (continuousOn_finsetSum _ fun a _ =>
      continuousOn_const.mul ((contDiffOn_thetaHol hkt e a).continuousOn.norm.mono hcb))
  set M₁ : ℝ := max B 0
  have hM₁ : 0 ≤ M₁ := le_max_right B 0
  refine ⟨r, hr, fun z₁ hz₁ hFz₁ => ?_⟩
  let γ : ℝ → Coordinates n := fun t => (1 - t) • z₁ + t • z₀
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall z₀ r := fun t ht =>
    (convex_closedBall z₀ r) (Metric.ball_subset_closedBall hz₁)
      (Metric.mem_closedBall_self hr.le) (by linarith [ht.2]) ht.1 (by linarith)
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hFγ_cont : ContinuousOn (fun t => Floc hkt s e (γ t)) (Set.Icc 0 1) :=
    (hF_co.mono hcb).comp hγ_cont.continuousOn hγ_mem
  let Zset : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ {t | Floc hkt s e (γ t) = 0}
  have h1_mem : (1 : ℝ) ∈ Zset := ⟨⟨zero_le_one, le_rfl⟩, by simp [γ, hFz₀]⟩
  have hZ_closed : IsClosed Zset :=
    hFγ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hZ_bdd : BddBelow Zset := ⟨0, fun _ ht => ht.1.1⟩
  set t₀ : ℝ := sInf Zset
  have ht₀_mem : t₀ ∈ Zset := hZ_closed.csInf_mem ⟨1, h1_mem⟩ hZ_bdd
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 => by
    have := ht₀_mem.2; rw [← h0] at this; simp [γ] at this; linarith
  have hpos_lt : ∀ t ∈ Set.Ico (0 : ℝ) t₀, 0 < Floc hkt s e (γ t) := fun t ht =>
    lt_of_le_of_ne (div_nonneg (𝒵                     _)
      (Hmat_det_eq_Gden hkt e (hcb (hγ_mem t ⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩))).2.le)
      (Ne.symm fun h0 => not_lt.mpr (csInf_le hZ_bdd ⟨⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩, h0⟩) ht.2)
  let glog : ℝ → ℝ := fun t => 𝓋        (Floc hkt s e (γ t))
  have hgd_at : ∀ t ∈ Set.Ico (0 : ℝ) t₀,
      HasDerivAt glog ((Floc hkt s e (γ t))⁻¹ * fderiv ℝ (Floc hkt s e) (γ t) (z₀ - z₁)) t := by
    intro t ht
    have hwt : γ t ∈ e.val.target := hcb (hγ_mem t ⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩)
    have hγd : HasDerivAt γ (z₀ - z₁) t := by
      have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const z₁
      have h2 := (hasDerivAt_id t).smul_const z₀
      have h3 := h1.add h2
      have hvec : (0 - (1 : ℝ)) • z₁ + (1 : ℝ) • z₀ = z₀ - z₁ := by ext a; simp; abel
      rwa [hvec] at h3
    have h1 := (hF_diff (γ t) hwt).hasFDerivAt.comp_hasDerivAt t hγd
    have h2 := (𝕤                   (hpos_lt t ht).ne').comp t h1
    exact h2
  have hderiv_le : ∀ t ∈ Set.Ico (0 : ℝ) t₀, ‖deriv glog t‖ ≤ M₁ * ‖z₀ - z₁‖ := by
    intro t ht
    set w := γ t
    have hw_cb : w ∈ Metric.closedBall z₀ r := hγ_mem t ⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩
    have hwt : w ∈ e.val.target := hcb hw_cb
    have hFw : 0 < Floc hkt s e w := hpos_lt t ht
    have hFd := hF_diff w hwt
    rw [(hgd_at t ht).deriv]
    have hfc : (fderiv ℝ (Floc hkt s e) w (z₀ - z₁) : ℂ) =
        fderiv ℝ (fun y => (Floc hkt s e y : ℂ)) w (z₀ - z₁) :=
      (congrFun (congrArg DFunLike.coe
        (𝒢.hasFDerivAt.comp                 w hFd.hasFDerivAt).fderiv) (z₀ - z₁)).symm
    rw [← 𝓺                , 𝓛                 , hfc, fderiv_apply_eq_dhol_add_dbar]
    simp_rw [← conj_dhol_ofReal _ hFd, hode e w hwt hFw]
    have hFne : (Floc hkt s e w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hFw.ne'
    have hsimp : ((Floc hkt s e w)⁻¹ : ℂ) *
        (∑ a : Fin (2 * n), ((z₀ - z₁) a * (-2 * (Floc hkt s e w : ℂ) * thetaHol hkt e w a) +
          conj ((z₀ - z₁) a) * conj (-2 * (Floc hkt s e w : ℂ) * thetaHol hkt e w a))) =
        ∑ a : Fin (2 * n), (-2 * ((z₀ - z₁) a * thetaHol hkt e w a) +
          -2 * conj ((z₀ - z₁) a * thetaHol hkt e w a)) := by
      rw [𝒥             ]
      refine 𝒜                rfl fun a _ => by
        simp only [map_mul, map_neg, map_ofNat, 𝒬                  ]; field_simp [hFne]
    rw [show (((Floc hkt s e (γ t))⁻¹ : ℝ) : ℂ) = ((Floc hkt s e w : ℂ))⁻¹ by simp [w], hsimp]
    refine (norm_sum_le _ _).trans (le_trans (b := ∑ a : Fin (2 * n), (4 * ‖thetaHol hkt e w a‖) * ‖z₀ - z₁‖)
      (𝓫                 fun a _ => ?_) ?_)
    · calc ‖-2 * ((z₀ - z₁) a * thetaHol hkt e w a) +
              -2 * conj ((z₀ - z₁) a * thetaHol hkt e w a)‖
          ≤ ‖-2 * ((z₀ - z₁) a * thetaHol hkt e w a)‖ +
            ‖-2 * conj ((z₀ - z₁) a * thetaHol hkt e w a)‖ := norm_add_le _ _
        _ = (4 * ‖thetaHol hkt e w a‖) * ‖(z₀ - z₁) a‖ := by
            simp only [norm_mul, norm_neg, RCLike.norm_ofNat, RCLike.norm_conj]; ring
        _ ≤ (4 * ‖thetaHol hkt e w a‖) * ‖z₀ - z₁‖ :=
            mul_le_mul_of_nonneg_left (norm_le_pi_norm (z₀ - z₁) a) (by positivity)
    · rw [← 𝒴             ]
      exact mul_le_mul_of_nonneg_right ((𝕣                 _).trans ((hB w hw_cb).trans (le_max_left B 0))) (norm_nonneg _)
  have hlow_F : ∀ t ∈ Set.Ico (0 : ℝ) t₀,
      Floc hkt s e z₁ * 𝕨        (-(M₁ * ‖z₀ - z₁‖)) ≤ Floc hkt s e (γ t) := by
    intro t ht
    have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc 0 t)
      (fun u hu => (hgd_at u ⟨hu.1, hu.2.trans_lt ht.2⟩).differentiableAt)
      (fun u hu => hderiv_le u ⟨hu.1, hu.2.trans_lt ht.2⟩) (convex_Icc 0 t)
      (Set.left_mem_Icc.mpr ht.1) (Set.right_mem_Icc.mpr ht.1)
    rw [𝕡               , abs_le] at hmvt
    have ht1 : t ≤ 1 := ht.2.le.trans ht₀_mem.1.2
    have hbd : M₁ * ‖z₀ - z₁‖ * (t - 0) ≤ M₁ * ‖z₀ - z₁‖ :=
      mul_le_of_le_one_right (mul_nonneg hM₁ (norm_nonneg _)) (by linarith)
    have htnorm : ‖t - 0‖ = t - 0 := 𝓩                   (by linarith [ht.1])
    rw [htnorm] at hmvt
    have hexp := 𝕦.mpr               (show glog 0 + -(M₁ * ‖z₀ - z₁‖) ≤ glog t by linarith [hmvt.1, hbd])
    have hg0 : glog 0 = 𝓋        (Floc hkt s e z₁) := by simp [glog, γ]
    rwa [hg0, 𝕧           , 𝔣            hFz₁, 𝔣            (hpos_lt t ht)] at hexp
  let tk : ℕ → ℝ := fun k => t₀ * (1 - ((k : ℝ) + 2)⁻¹)
  have htk_mem : ∀ k, tk k ∈ Set.Ico (0 : ℝ) t₀ := fun k => by
    have hk : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
    have hk1 : ((k : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact ⟨mul_nonneg ht₀_pos.le (by linarith), mul_lt_of_lt_one_right ht₀_pos (by linarith)⟩
  have htk_lim : 𝓌              tk 𝓎            (𝓝 t₀) := by
    have h0 : 𝓌              (fun k : ℕ => ((k : ℝ) + 2)⁻¹) 𝓎            (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa [tk] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul t₀
  have hF_lim : 𝓌              (fun k => Floc hkt s e (γ (tk k))) 𝓎           
      (𝓝 (Floc hkt s e (γ t₀))) :=
    (hFγ_cont t₀ ht₀_mem.1).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      htk_lim (Eventually.of_forall fun k => ⟨(htk_mem k).1, (htk_mem k).2.le.trans ht₀_mem.1.2⟩))
  have hle_zero := ge_of_tendsto hF_lim (Eventually.of_forall fun k => hlow_F (tk k) (htk_mem k))
  rw [ht₀_mem.2] at hle_zero
  linarith [mul_pos hFz₁ (𝕥            (-(M₁ * ‖z₀ - z₁‖)))]

omit [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M] in
lemma contDiffOn_WEps (hkt : HKT n M) (s : Chart n M → Coordinates n → ℂ)
    (hs : IsCanonicalSection (n := n) (M := M) s)
    (ε : ℝ) (hε : 0 < ε) (e : Chart n M) (q : Fin (2 * n)) :
    ContDiffOn ℝ 1 (fun z => WEps hkt s ε e z q) e.val.target := by
  have hU := e.val.open_target
  have hGpos : ∀ z ∈ e.val.target, 0 < Gden hkt e z :=
    fun z hz => (Hmat_det_eq_Gden hkt e hz).2
  have hHne : ∀ z ∈ e.val.target, (Hmat hkt e z).det ≠ 0 :=
    fun z hz => (Hmat_isUnit_det hkt e hz).ne_zero
  have hhol_cd : ∀ {φ : Coordinates n → ℂ}, DifferentiableOn ℂ φ e.val.target →
      ContDiffOn ℝ 1 φ e.val.target := fun {φ} hφ =>
    ((contDiffOn_of_holomorphic hU hφ).of_le (by decide : (1 : ℕ∞ω) ≤ ∞)).restrict_scalars ℝ
  have hs_cd1 : ContDiffOn ℝ 1 (s e) e.val.target := hhol_cd (hs.1 e)
  have hds_cd1 : ∀ p, ContDiffOn ℝ 1 (dhol p (s e)) e.val.target :=
    fun p => hhol_cd (differentiableOn_dhol_of_holomorphic hU (hs.1 e) p)
  have h1le : (1 : ℕ∞ω) ≤ ∞ := by decide
  have hG_cd1 : ContDiffOn ℝ 1 (Gden hkt e) e.val.target :=
    (contDiffOn_Gden hkt e).of_le h1le
  have hF_cd1 : ContDiffOn ℝ 1 (Floc hkt s e) e.val.target :=
    ((𝒷.contDiff.comp_contDiffOn            
      (hs_cd1.mul (𝒩.contDiff.comp_contDiffOn               hs_cd1))).mul
      (hG_cd1.inv fun z hz => (hGpos z hz).ne')).congr fun z _ => by
        simp [Floc, 𝒿               , div_eq_mul_inv]
  have hFe_pos : ∀ z ∈ e.val.target, 0 < Floc hkt s e z + ε := fun z hz =>
    add_pos_of_nonneg_of_pos (div_nonneg (𝒵                     _) (hGpos z hz).le) hε
  have hv_cd1 : ContDiffOn ℝ 1 (vloc hkt s ε e) e.val.target := fun z hz =>
    ((𝕪                    (hFe_pos z hz).ne' : ContDiffAt ℝ 1 𝒪         _)).comp_contDiffWithinAt z
      (hF_cd1.add contDiffOn_const z hz)
  have hu_cd1 : ContDiffOn ℝ 1 (uloc hkt s ε e) e.val.target :=
    (hF_cd1.mul ((hF_cd1.add contDiffOn_const).inv fun z hz => (hFe_pos z hz).ne')).congr
      fun z _ => by simp [uloc, div_eq_mul_inv]
  have hGc : ContDiffOn ℝ 1 (fun z => (Gden hkt e z : ℂ)) e.val.target :=
    𝒢.contDiff.comp_contDiffOn                 hG_cd1
  have hdGc : ∀ p, ContDiffOn ℝ 1 (dhol p (fun z => (Gden hkt e z : ℂ))) e.val.target :=
    fun p => (contDiffOn_dhol hU p (𝒢.contDiff.comp_contDiffOn                
      (contDiffOn_Gden hkt e))).of_le h1le
  have hGne : ∀ z ∈ e.val.target, (Gden hkt e z : ℂ) ≠ 0 :=
    fun z hz => Complex.ofReal_ne_zero.mpr (hGpos z hz).ne'
  have hvc : ContDiffOn ℝ 1 (fun z => (vloc hkt s ε e z : ℂ)) e.val.target :=
    𝒢.contDiff.comp_contDiffOn                 hv_cd1
  have huc : ContDiffOn ℝ 1 (fun z => (uloc hkt s ε e z : ℂ)) e.val.target :=
    𝒢.contDiff.comp_contDiffOn                 hu_cd1
  have hdv_cd1 : ∀ p, ContDiffOn ℝ 1 (dhol p (fun w => (vloc hkt s ε e w : ℂ))) e.val.target := by
    intro p
    have h2v_ne : ∀ z ∈ e.val.target, (2 : ℂ) * (vloc hkt s ε e z : ℂ) ≠ 0 := fun z hz =>
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (𝓭.mpr             (hFe_pos z hz)).ne')
    refine ((((𝒩.contDiff.comp_contDiffOn               hs_cd1).mul (hGc.inv hGne)).mul
      (hds_cd1 p |>.sub (hs_cd1.mul ((hdGc p).mul (hGc.inv hGne))))).mul
      ((contDiffOn_const.mul hvc).inv h2v_ne)).congr fun z hz => ?_
    have hF_d : DifferentiableAt ℝ (Floc hkt s e) z :=
      (hF_cd1.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
    have hG_d : DifferentiableAt ℝ (Gden hkt e) z :=
      ((contDiffOn_Gden hkt e).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have hsC : DifferentiableAt ℂ (s e) z := (hs.1 e).differentiableAt (hU.mem_nhds hz)
    have hsR : DifferentiableAt ℝ (s e) z := hsC.restrictScalars ℝ
    have h1 := dhol_sqrt p (φ := fun w => Floc hkt s e w + ε)
      (hF_d.add (differentiableAt_const _)) (hFe_pos z hz)
    have hadd : dhol p (fun w => ((Floc hkt s e w + ε : ℝ) : ℂ)) z =
        dhol p (fun w => (Floc hkt s e w : ℂ)) z := by
      have hfn : (fun w => ((Floc hkt s e w + ε : ℝ) : ℂ)) =
          fun w => (Floc hkt s e w : ℂ) + (ε : ℂ) := by ext w; simp
      rw [hfn, dhol_add (φ := fun w => (Floc hkt s e w : ℂ))
        (𝒢.differentiableAt.comp                 z hF_d) (differentiableAt_const _),
        dhol_const, add_zero]
    have hfeq : (fun w => (Floc hkt s e w : ℂ)) =
        fun w => (s e w * conj (s e w)) / (Gden hkt e w : ℂ) := by
      ext w; simp [Floc, 𝒿               , 𝔷                        ]
    have hdF : dhol p (fun w => (Floc hkt s e w : ℂ)) z =
        conj (s e z) * ((Gden hkt e z : ℂ))⁻¹ *
          (dhol p (s e) z - s e z * (dhol p (fun w => (Gden hkt e w : ℂ)) z *
            ((Gden hkt e z : ℂ))⁻¹)) := by
      have hscR : DifferentiableAt ℝ (fun w => conj (s e w)) z :=
        𝒩.differentiableAt.comp               z hsR
      have hGcR : DifferentiableAt ℝ (fun w => (Gden hkt e w : ℂ)) z :=
        𝒢.differentiableAt.comp                 z hG_d
      rw [hfeq, dhol_div (φ := fun w => s e w * conj (s e w))
        (ψ := fun w => (Gden hkt e w : ℂ)) (hsR.mul hscR) hGcR (hGne z hz),
        dhol_mul (φ := s e) (ψ := fun w => conj (s e w)) hsR hscR,
        dhol_conj p hsR, dbar_of_differentiableAt_complex p hsC]
      rw [map_zero, mul_zero, add_zero]
      have hgn := hGne z hz
      field_simp [hgn]
    change dhol p (fun w => (𝒪         (Floc hkt s e w + ε) : ℂ)) z = _
    rw [h1, hadd, hdF, div_eq_mul_inv]; rfl
  have hβ_cd1 : ∀ p, ContDiffOn ℝ 1 (fun z => betaEps hkt s ε e z p) e.val.target := fun p =>
    ((((contDiffOn_const (c := (3 : ℂ))).sub huc).mul (hdv_cd1 p)).add
      ((((contDiffOn_const (c := (1 : ℂ))).add huc).mul hvc).mul
        ((contDiffOn_thetaHol hkt e p).of_le h1le))).congr fun _ _ => by simp [betaEps]
  exact ContDiffOn.sum fun p _ =>
    ((contDiffOn_matrix_inv (contDiffOn_Hmat hkt e) hHne q p).of_le h1le).mul (hβ_cd1 p)

lemma dhol_Floc_of_global_bound (hkt : HKT n M) (s : Chart n M → Coordinates n → ℂ)
    (hs : IsCanonicalSection (n := n) (M := M) s)
    (S : Finset (Chart n M)) (χ : Chart n M → M → ℝ)
    (hχ_supp : ∀ e ∈ S, tsupport (χ e) ⊆ e.val.source)
    (hχ_nn : ∀ e (p : M), 0 ≤ χ e p)
    (hχ_sum : ∀ p : M, ∑ e ∈ S, χ e p = 1)
    (hη : ∀ e ∈ S, ContDiff ℝ ∞ (pushChart e (χ e)) ∧
      HasCompactSupport (pushChart e (χ e)) ∧ tsupport (pushChart e (χ e)) ⊆ e.val.target)
    (Kconst : ℝ)
    (hglobal_bound : ∀ ε : ℝ, 0 < ε → ∀ e ∈ S,
      let fn : Coordinates n → ℝ := fun z => pushChart e (χ e) z *
        (uloc hkt s ε e z * vloc hkt s ε e z *
          (ipMat (Hmat hkt e z)⁻¹ (tHolEps hkt s ε e z) (tHolEps hkt s ε e z)).re) *
        Gden hkt e z
      Continuous fn ∧ Integrable fn volume ∧ (∀ z, 0 ≤ fn z) ∧
        (∫ z, fn z) ≤ 𝒪         ε * Kconst)
    (e : Chart n M) (z : Coordinates n) (hz : z ∈ e.val.target)
    (hFpos : 0 < Floc hkt s e z) (a : Fin (2 * n)) :
    dhol a (fun y => (Floc hkt s e y : ℂ)) z =
      -2 * (Floc hkt s e z : ℂ) * thetaHol hkt e z a := by
  let lhsFun : ℝ → Chart n M → Coordinates n → ℝ := fun ε e z =>
    pushChart e (χ e) z *
      (uloc hkt s ε e z * vloc hkt s ε e z *
        (ipMat (Hmat hkt e z)⁻¹ (tHolEps hkt s ε e z) (tHolEps hkt s ε e z)).re) *
      Gden hkt e z
  set p : M := e.val.symm z
  have hpe : p ∈ e.val.source := e.val.map_target hz
  have hzp : e.val p = z := e.val.right_inv hz
  obtain ⟨f, hfS, hfpos⟩ : ∃ f ∈ S, 0 < χ f p := by
    by_contra hall; push Not at hall
    have h0 : ∑ f ∈ S, χ f p = 0 :=
      𝓪                  fun f hf => le_antisymm (hall f hf) (hχ_nn f p)
    linarith [hχ_sum p]
  have hpf : p ∈ f.val.source := hχ_supp f hfS (subset_tsupport _ hfpos.ne')
  set w₀ : Coordinates n := f.val p
  have hwt₀ : w₀ ∈ f.val.target := f.val.map_source hpf
  have hFw₀ : 0 < Floc hkt s f w₀ := by
    have htr := Floc_trans hkt hs e f hpe hpf
    rw [hzp] at htr; exact htr ▸ hFpos
  let th0f : Coordinates n → Fin (2 * n) → ℂ := fun w b =>
    thetaHol hkt f w b + dhol b (fun y => (Floc hkt s f y : ℂ)) w / (2 * (Floc hkt s f w : ℂ))
  have hth0f_zero : th0f w₀ = 0 := by
    by_contra hne
    set c_norm : ℝ := (ipMat (Hmat hkt f w₀)⁻¹ (th0f w₀) (th0f w₀)).re
    have hc_pos : 0 < c_norm := lt_of_le_of_ne
      (ipMat_self_nonneg (Hmat_posDef hkt f hwt₀).inv (th0f w₀))
      (fun h0 => hne ((ipMat_self_eq_zero_iff (Hmat_posDef hkt f hwt₀).inv (th0f w₀)).mp h0.symm))
    have hη₀ : 0 < pushChart f (χ f) w₀ := by
      simp only [pushChart, hwt₀, w₀, f.val.left_inv hpf]; exact hfpos
    have hG₀ : 0 < Gden hkt f w₀ := (Hmat_det_eq_Gden hkt f hwt₀).2
    set L₀ : ℝ := pushChart f (χ f) w₀ * (𝒪         (Floc hkt s f w₀) * c_norm) * Gden hkt f w₀
    have hL₀ : 0 < L₀ := by positivity
    let joint : ℝ × Coordinates n → ℝ := fun q =>
      pushChart f (χ f) q.2 *
        ((Floc hkt s f q.2 / (Floc hkt s f q.2 + q.1)) * 𝒪         (Floc hkt s f q.2 + q.1) *
          (ipMat (Hmat hkt f q.2)⁻¹
            (fun b => thetaHol hkt f q.2 b +
              dhol b (fun y => (Floc hkt s f y : ℂ)) q.2 /
                (2 * ((Floc hkt s f q.2 + q.1 : ℝ) : ℂ)))
            (fun b => thetaHol hkt f q.2 b +
              dhol b (fun y => (Floc hkt s f y : ℂ)) q.2 /
                (2 * ((Floc hkt s f q.2 + q.1 : ℝ) : ℂ)))).re) *
        Gden hkt f q.2
    have hjoint_0 : joint (0, w₀) = L₀ := by
      simp only [joint, L₀, c_norm, th0f, add_zero, div_self hFw₀.ne', one_mul]
    have hjoint_eq : ∀ ε : ℝ, 0 < ε → ∀ w ∈ f.val.target, joint (ε, w) = lhsFun ε f w := by
      intro ε hε w hw
      have hFw_nn : 0 ≤ Floc hkt s f w :=
        div_nonneg (𝒵                     _) (Hmat_det_eq_Gden hkt f hw).2.le
      have hFe : 0 < Floc hkt s f w + ε := by linarith
      have hFd : DifferentiableAt ℝ (Floc hkt s f) w := by
        have hsR : DifferentiableAt ℝ (s f) w :=
          ((hs.1 f).differentiableAt (f.val.open_target.mem_nhds hw)).restrictScalars ℝ
        have hGd : DifferentiableAt ℝ (Gden hkt f) w :=
          ((contDiffOn_Gden hkt f).contDiffAt (f.val.open_target.mem_nhds hw)).differentiableAt
            (by simp)
        have hnum : DifferentiableAt ℝ (fun y => 𝒲              (s f y)) w :=
          (𝒷.differentiableAt.comp             w (hsR.mul (𝒩.differentiableAt.comp               w hsR))).congr_of_eventuallyEq
            (𝓂                           fun y => by simp [𝒿               ])
        exact (hnum.mul (hGd.inv (Hmat_det_eq_Gden hkt f hw).2.ne')).congr_of_eventuallyEq
          (𝓂                           fun y => (div_eq_mul_inv _ _).symm)
      have htv : ∀ b, thetaHol hkt f w b +
          dhol b (fun y => (Floc hkt s f y : ℂ)) w / (2 * ((Floc hkt s f w + ε : ℝ) : ℂ)) =
          tHolEps hkt s ε f w b := by
        intro b
        simp only [tHolEps, vloc]
        have h1 := dhol_sqrt b (φ := fun y => Floc hkt s f y + ε)
          (hFd.add (differentiableAt_const _)) hFe
        have hadd : dhol b (fun y => ((Floc hkt s f y + ε : ℝ) : ℂ)) w =
            dhol b (fun y => (Floc hkt s f y : ℂ)) w := by
          have hfn : (fun y => ((Floc hkt s f y + ε : ℝ) : ℂ)) =
              fun y => (Floc hkt s f y : ℂ) + (ε : ℂ) := by ext y; simp
          rw [hfn, dhol_add (φ := fun y => (Floc hkt s f y : ℂ))
            (𝒢.differentiableAt.comp                 w hFd) (differentiableAt_const _),
            dhol_const, add_zero]
        have hv2 : (𝒪         (Floc hkt s f w + ε) : ℂ) ^ 2 =
            ((Floc hkt s f w + ε : ℝ) : ℂ) := by
          rw [← 𝔊                 , 𝔢            hFe.le]
        have hvne : (𝒪         (Floc hkt s f w + ε) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (𝓭.mpr             hFe).ne'
        change _ = thetaHol hkt f w b +
          dhol b (fun y => (𝒪         (Floc hkt s f y + ε) : ℂ)) w /
            (𝒪         (Floc hkt s f w + ε) : ℂ)
        rw [h1, hadd, div_div, mul_assoc, ← sq, hv2]
      simp only [joint, lhsFun, uloc, vloc, funext htv]
    have hjoint_cont : ContinuousAt joint (0, w₀) := by
      have hUf := f.val.open_target
      have hF_ca : ContinuousAt (fun q : ℝ × Coordinates n => Floc hkt s f q.2) (0, w₀) := by
        have hs_ca : ContinuousAt (s f) w₀ :=
          (hs.1 f).continuousOn.continuousAt (hUf.mem_nhds hwt₀)
        have hG_ca : ContinuousAt (Gden hkt f) w₀ :=
          (contDiffOn_Gden hkt f).continuousOn.continuousAt (hUf.mem_nhds hwt₀)
        have hF0 : ContinuousAt (Floc hkt s f) w₀ :=
          (𝓚.continuousAt.comp                         hs_ca).div hG_ca hG₀.ne'
        exact ContinuousAt.comp (g := Floc hkt s f) (f := Prod.snd) hF0 continuousAt_snd
      have hFe_ca : ContinuousAt (fun q : ℝ × Coordinates n => Floc hkt s f q.2 + q.1) (0, w₀) :=
        hF_ca.add continuousAt_fst
      have hFe0 : Floc hkt s f w₀ + (0 : ℝ) ≠ 0 := by simpa using hFw₀.ne'
      have hdF_ca : ∀ b, ContinuousAt (fun q : ℝ × Coordinates n =>
          dhol b (fun y => (Floc hkt s f y : ℂ)) q.2) (0, w₀) := by
        intro b
        have hs_cd : ContDiffOn ℝ ∞ (s f) f.val.target :=
          (contDiffOn_of_holomorphic hUf (hs.1 f)).restrict_scalars ℝ
        have hFc_cd : ContDiffOn ℝ ∞ (fun y => (Floc hkt s f y : ℂ)) f.val.target :=
          (𝒢.contDiff.comp_contDiffOn                
            ((𝒷.contDiff.comp_contDiffOn            
              (hs_cd.mul (𝒩.contDiff.comp_contDiffOn               hs_cd))).mul
              ((contDiffOn_Gden hkt f).inv fun y hy => (Hmat_det_eq_Gden hkt f hy).2.ne'))).congr
            fun y _ => by simp [Floc, 𝒿               , div_eq_mul_inv]
        exact ContinuousAt.comp (f := Prod.snd) ((contDiffOn_dhol hUf b hFc_cd).continuousOn.continuousAt
          (hUf.mem_nhds hwt₀)) continuousAt_snd
      have hth_ca : ∀ b, ContinuousAt (fun q : ℝ × Coordinates n =>
          thetaHol hkt f q.2 b + dhol b (fun y => (Floc hkt s f y : ℂ)) q.2 /
            (2 * ((Floc hkt s f q.2 + q.1 : ℝ) : ℂ))) (0, w₀) := fun b =>
        (ContinuousAt.comp (f := Prod.snd) ((contDiffOn_thetaHol hkt f b).continuousOn.continuousAt
          (hUf.mem_nhds hwt₀)) continuousAt_snd).add
          ((hdF_ca b).div (continuousAt_const.mul
            (𝔀.continuousAt.comp                         hFe_ca))
            (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hFe0)))
      have hHne_f : ∀ y ∈ f.val.target, (Hmat hkt f y).det ≠ 0 :=
        fun y hy => (Hmat_isUnit_det hkt f hy).ne_zero
      have hinv_ca : ∀ b c, ContinuousAt (fun q : ℝ × Coordinates n =>
          (Hmat hkt f q.2)⁻¹ c b) (0, w₀) := fun b c =>
        ContinuousAt.comp (f := Prod.snd) ((contDiffOn_matrix_inv (contDiffOn_Hmat hkt f) hHne_f c b).continuousOn.continuousAt
          (hUf.mem_nhds hwt₀)) continuousAt_snd
      have hip_ca : ContinuousAt (fun q : ℝ × Coordinates n =>
          (ipMat (Hmat hkt f q.2)⁻¹
            (fun b => thetaHol hkt f q.2 b + dhol b (fun y => (Floc hkt s f y : ℂ)) q.2 /
              (2 * ((Floc hkt s f q.2 + q.1 : ℝ) : ℂ)))
            (fun b => thetaHol hkt f q.2 b + dhol b (fun y => (Floc hkt s f y : ℂ)) q.2 /
              (2 * ((Floc hkt s f q.2 + q.1 : ℝ) : ℂ)))).re) (0, w₀) :=
        𝔹.continuousAt.comp                     (tendsto_finsetSum _ fun b _ =>
          tendsto_finsetSum _ fun c _ =>
            ((hinv_ca b c).mul (hth_ca b)).mul (𝔾.continuousAt.comp                       (hth_ca c)))
      have hη_ca : ContinuousAt (fun q : ℝ × Coordinates n => pushChart f (χ f) q.2) (0, w₀) :=
        ContinuousAt.comp (f := Prod.snd) (hη f hfS).1.continuous.continuousAt continuousAt_snd
      have hG_ca : ContinuousAt (fun q : ℝ × Coordinates n => Gden hkt f q.2) (0, w₀) :=
        ContinuousAt.comp (f := Prod.snd) ((contDiffOn_Gden hkt f).continuousOn.continuousAt
          (hUf.mem_nhds hwt₀)) continuousAt_snd
      have hmid_ca := ((hF_ca.div hFe_ca hFe0).mul
        (𝔎.continuousAt.comp                    hFe_ca)).mul hip_ca
      exact (hη_ca.mul hmid_ca).mul hG_ca
    obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousAt_iff.mp hjoint_cont (L₀ / 2) (half_pos hL₀)
    obtain ⟨δ₂, hδ₂, hsub_f⟩ := Metric.isOpen_iff.mp f.val.open_target w₀ hwt₀
    set δ : ℝ := min δ₁ δ₂
    have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hvol_pos : 0 < (volume (Metric.ball w₀ δ)).toReal :=
      𝔪                  (Metric.measure_ball_pos volume w₀ hδ).ne'
        (measure_ball_lt_top (x := w₀) (r := δ)).ne
    set c_low : ℝ := (L₀ / 2) * (volume (Metric.ball w₀ δ)).toReal
    have hc_low : 0 < c_low := mul_pos (half_pos hL₀) hvol_pos
    set Kpos : ℝ := max Kconst 1
    have hKp_pos : 0 < Kpos := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set ε₀ : ℝ := min (δ / 2) ((c_low / (2 * Kpos)) ^ 2)
    have hε₀ : 0 < ε₀ := lt_min (half_pos hδ) (sq_pos_of_pos (by positivity))
    have hε_lt : ε₀ < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
    obtain ⟨_, hint_f, hnn_f, hup⟩ := hglobal_bound ε₀ hε₀ f hfS
    have hlow : c_low ≤ ∫ w, lhsFun ε₀ f w := by
      have hball_le : ∀ w ∈ Metric.ball w₀ δ, L₀ / 2 ≤ lhsFun ε₀ f w := by
        intro w hw
        have hwf : w ∈ f.val.target := hsub_f (Metric.mem_ball.mpr (lt_of_lt_of_le (Metric.mem_ball.mp hw) (min_le_right _ _)))
        have hd : dist (ε₀, w) (0, w₀) < δ₁ := by
          rw [Prod.dist_eq]
          refine max_lt ?_ (lt_of_lt_of_le hw (min_le_left _ _))
          rw [𝔤           , sub_zero, abs_of_pos hε₀]
          exact lt_of_lt_of_le hε_lt (min_le_left _ _)
        have hc := hclose hd
        rw [hjoint_0, hjoint_eq ε₀ hε₀ w hwf, 𝔤           ] at hc
        linarith [(abs_lt.mp hc).1]
      calc c_low = ∫ _ in Metric.ball w₀ δ, (L₀ / 2) := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
        _ ≤ ∫ w in Metric.ball w₀ δ, lhsFun ε₀ f w :=
              setIntegral_mono_on (integrableOn_const (μ := volume) (hs := measure_ball_lt_top.ne) (hC := 𝓶                 ))
                hint_f.integrableOn Metric.isOpen_ball.measurableSet hball_le
        _ ≤ ∫ w, lhsFun ε₀ f w :=
              setIntegral_le_integral hint_f (ae_of_all _ hnn_f)
    have hs1 : 𝒪         ε₀ ≤ c_low / (2 * Kpos) := by
      calc 𝒪         ε₀ ≤ 𝒪         ((c_low / (2 * Kpos)) ^ 2) :=
            𝔖                 (min_le_right _ _)
        _ = c_low / (2 * Kpos) := 𝕠            (by positivity)
    have hup2 : 𝒪         ε₀ * Kconst < c_low := by
      calc 𝒪         ε₀ * Kconst ≤ 𝒪         ε₀ * Kpos :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (𝓮                _)
        _ ≤ (c_low / (2 * Kpos)) * Kpos :=
            mul_le_mul_of_nonneg_right hs1 hKp_pos.le
        _ = c_low / 2 := by
            have hKp : Kpos ≠ 0 := hKp_pos.ne'
            field_simp [hKp]
        _ < c_low := half_lt_self hc_low
    linarith
  have htr_dF : dhol a (fun y => (Floc hkt s e y : ℂ)) z =
      ∑ b : Fin (2 * n), transJac e f (e.val p) b a *
        dhol b (fun y => (Floc hkt s f y : ℂ)) w₀ := by
    have hev : (fun y => (Floc hkt s e y : ℂ)) =ᶠ[𝓝 (e.val p)]
        (fun w => (Floc hkt s f w : ℂ)) ∘ (f.val ∘ e.val.symm) := by
      filter_upwards [(overlap_isOpen e f).mem_nhds ⟨e.val.map_source hpe, by change e.val.symm (e.val p) ∈ f.val.source; rwa [e.val.left_inv hpe]⟩] with y hy
      have hq_e : e.val.symm y ∈ e.val.source := e.val.map_target hy.1
      have htr' := Floc_trans hkt hs e f hq_e hy.2
      rw [e.val.right_inv hy.1] at htr'
      exact congrArg (fun r : ℝ => (r : ℂ)) htr'
    have hFf_d : DifferentiableAt ℝ (fun y => (Floc hkt s f y : ℂ)) (f.val (e.val.symm (e.val p))) := by
      rw [e.val.left_inv hpe]
      have hsR : DifferentiableAt ℝ (s f) w₀ :=
        ((hs.1 f).differentiableAt (f.val.open_target.mem_nhds hwt₀)).restrictScalars ℝ
      have hGd : DifferentiableAt ℝ (Gden hkt f) w₀ :=
        ((contDiffOn_Gden hkt f).contDiffAt (f.val.open_target.mem_nhds hwt₀)).differentiableAt
          (by simp)
      have hnum : DifferentiableAt ℝ (fun y => 𝒲              (s f y)) w₀ :=
        (𝒷.differentiableAt.comp             w₀ (hsR.mul (𝒩.differentiableAt.comp               w₀ hsR))).congr_of_eventuallyEq
          (𝓂                           fun y => by simp [𝒿               ])
      have hq : DifferentiableAt ℝ (Floc hkt s f) w₀ :=
        (hnum.mul (hGd.inv (Hmat_det_eq_Gden hkt f hwt₀).2.ne')).congr_of_eventuallyEq
          (𝓂                           fun y => (div_eq_mul_inv _ _).symm)
      exact 𝒢.differentiableAt.comp                 w₀ hq
    have hΦ_d : DifferentiableAt ℂ (f.val ∘ e.val.symm) (e.val p) :=
      ((contDiffOn_trans e f).differentiableOn (by simp)).differentiableAt
        ((overlap_isOpen e f).mem_nhds ⟨e.val.map_source hpe, by change e.val.symm (e.val p) ∈ f.val.source; rwa [e.val.left_inv hpe]⟩)
    rw [← hzp, dhol_congr hev, dhol_comp_holomorphic a hFf_d hΦ_d]
    simp only [𝒱                  , e.val.left_inv hpe, transJac, w₀]
  have hdF_f : ∀ b, dhol b (fun y => (Floc hkt s f y : ℂ)) w₀ =
      -2 * (Floc hkt s f w₀ : ℂ) * thetaHol hkt f w₀ b := by
    intro b
    have hb : thetaHol hkt f w₀ b +
        dhol b (fun y => (Floc hkt s f y : ℂ)) w₀ / (2 * (Floc hkt s f w₀ : ℂ)) = 0 :=
      congrFun hth0f_zero b
    have hFne : (2 : ℂ) * (Floc hkt s f w₀ : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hFw₀.ne')
    rw [add_eq_zero_iff_eq_neg] at hb
    rw [hb]; field_simp [hFne]
  have hF_eq : Floc hkt s e z = Floc hkt s f w₀ := by
    simpa [hzp, w₀] using Floc_trans hkt hs e f hpe hpf
  have hth_eq := thetaHol_trans hkt e f hpe hpf a
  rw [hzp] at hth_eq
  rw [htr_dF, hF_eq, hth_eq, 𝒥             ]
  refine 𝒜                rfl fun b _ => by rw [hdF_f b, hzp]; dsimp only [w₀]; ring

lemma main_proof :
    ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [CompactSpace M] [T2Space M]
      [ConnectedSpace M] [SecondCountableTopology M] [ChartedSpace (Coordinates n) M]
      [IsManifold (𝓘(ℂ, Coordinates n)) ∞ M],
      Nonempty (HKT n M) →
      (¬ ∃ s, IsCanonicalSection (n := n) (M := M) s ∧
        ∀ e, ∀ x ∈ e.val.target, s e x ≠ 0) →
      ∀ s, IsCanonicalSection (n := n) (M := M) s → ∀ e, ∀ x ∈ e.val.target, s e x = 0 := by
  intro n M _ _ _ _ _ _ _ ⟨hkt⟩ hno s hs
  -- Real `C^∞` manifold structure on `M` induced by the complex `C^∞` manifold structure
  have : HasGroupoid M (contDiffGroupoid ∞ (𝓘(ℝ, Coordinates n))) := ⟨by
    intro e f he hf
    have h1 : ContDiffOn ℝ ∞ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' f.source) :=
      ContDiffOn.restrict_scalars ℝ (contDiffOn_trans ⟨e, he⟩ ⟨f, hf⟩)
    have h2 : ContDiffOn ℝ ∞ (e ∘ f.symm) (f.target ∩ f.symm ⁻¹' e.source) :=
      ContDiffOn.restrict_scalars ℝ (contDiffOn_trans ⟨f, hf⟩ ⟨e, he⟩)
    refine mem_groupoid_of_pregroupoid.mpr ⟨?_, ?_⟩
    · simpa [contDiffPregroupoid] using h1
    · simpa [contDiffPregroupoid] using h2⟩
  have : IsManifold (𝓘(ℝ, Coordinates n)) ∞ M := ⟨⟩
  -- Build a finite smooth partition of unity subordinate to the atlas `{e.val.source}`!
  have hcover : (𝔨        : Set M) ⊆ ⋃ e : Chart n M, e.val.source := by
    intro p _
    exact 𝔄.mpr              ⟨⟨chartAt (Coordinates n) p, chart_mem_atlas _ p⟩,
      mem_chart_source _ p⟩
  obtain ⟨pou, hpou⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ, Coordinates n))
    isClosed_univ (fun e : Chart n M => e.val.source) (fun e => e.val.open_source) hcover
  have hfin : (𝔏                fun e : Chart n M => (pou e : M → ℝ)).Finite := by
    have hlf := pou.locallyFinite
    choose U hU_nhds hU_fin using hlf
    choose V hVU hV_open hpV using fun p => mem_nhds_iff.mp (hU_nhds p)
    obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover V hV_open
      (fun p _ => 𝔄.mpr              ⟨p, hpV p⟩)
    refine (t.finite_toSet.biUnion fun p _ => hU_fin p).subset ?_
    intro e he
    obtain ⟨q, hq⟩ := 𝔩.mp               he
    obtain ⟨p, hpt, hqV⟩ := Set.mem_iUnion₂.mp (ht (𝓼            q))
    exact Set.mem_biUnion hpt ⟨q, hq, hVU p hqV⟩
  set S : Finset (Chart n M) := hfin.toFinset
  have hχ_smooth : ∀ e ∈ S, ContMDiff (𝓘(ℝ, Coordinates n)) 𝓘(ℝ, ℝ) ∞ (pou e) :=
    fun e _ => (pou e).contMDiff
  have hχ_supp : ∀ e ∈ S, tsupport (pou e : M → ℝ) ⊆ e.val.source := fun e _ => hpou e
  have hχ_nn : ∀ e (p : M), 0 ≤ pou e p := fun e p => pou.nonneg e p
  have hχ_sum : ∀ p : M, ∑ e ∈ S, pou e p = 1 := by
    intro p
    rw [← pou.sum_eq_one (𝓼            p)]
    exact (finsum_eq_sum_of_support_subset (fun e => pou e p) fun e he => by
      change e ∈ hfin.toFinset; rw [Set.Finite.mem_toFinset, 𝓔                   ]
      intro h0; exact he (congrFun h0 p)).symm
  -- Regularity of `WEps` for every `ε > 0`
  have hWEps_cd := contDiffOn_WEps hkt s hs
  let lhsFun : ℝ → Chart n M → Coordinates n → ℝ := fun ε e z =>
    pushChart e (pou e) z * (uloc hkt s ε e z * vloc hkt s ε e z *
      (ipMat (Hmat hkt e z)⁻¹ (tHolEps hkt s ε e z) (tHolEps hkt s ε e z)).re) * Gden hkt e z
  let c0Fun : Chart n M → Coordinates n → ℝ := fun e z =>
    pushChart e (pou e) z * C0loc hkt e z * Gden hkt e z
  have hη : ∀ e ∈ S, ContDiff ℝ ∞ (pushChart e (pou e)) ∧
      HasCompactSupport (pushChart e (pou e)) ∧ tsupport (pushChart e (pou e)) ⊆ e.val.target :=
    fun e he => pushChart_contDiff_and_support e (hχ_smooth e he) (hχ_supp e he)
  have hη_nn : ∀ e z, 0 ≤ pushChart e (pou e) z := fun e z => by
    simp only [pushChart]; split_ifs with h
    · exact hχ_nn e _
    · exact le_rfl
  have hc0_int : ∀ e ∈ S, Integrable (c0Fun e) volume := fun e he => by
    obtain ⟨hη_cd, hη_cs, hη_sub⟩ := hη e he
    have hcont : Continuous (c0Fun e) := by
      rw [continuous_iff_continuousAt]; intro z
      by_cases hzt : z ∈ e.val.target
      · have hU := e.val.open_target
        have hHne : ∀ y ∈ e.val.target, (Hmat hkt e y).det ≠ 0 :=
          fun y hy => (Hmat_isUnit_det hkt e hy).ne_zero
        have hlogG : ContDiffOn ℝ ∞ (fun y => (𝓋        (Gden hkt e y) : ℂ)) e.val.target :=
          𝒢.contDiff.comp_contDiffOn                
            ((contDiffOn_Gden hkt e).log fun y hy => (Hmat_det_eq_Gden hkt e hy).2.ne')
        have hC0_cont : ContinuousOn (C0loc hkt e) e.val.target := by
          have hip : ContinuousOn (fun y =>
              (ipMat (Hmat hkt e y)⁻¹ (thetaHol hkt e y) (thetaHol hkt e y)).re) e.val.target :=
            𝒷.continuous.comp_continuousOn             (continuousOn_finsetSum _ fun p _ =>
              continuousOn_finsetSum _ fun q _ =>
                (((contDiffOn_matrix_inv (contDiffOn_Hmat hkt e) hHne q p).continuousOn).mul
                  (contDiffOn_thetaHol hkt e p).continuousOn).mul
                (𝒩.continuous.comp_continuousOn              
                  (contDiffOn_thetaHol hkt e q).continuousOn))
          have hlap : ContinuousOn (fun y => |(∑ p, ∑ q, (Hmat hkt e y)⁻¹ q p *
              dhol p (dbar q fun w => (𝓋        (Gden hkt e w) : ℂ)) y).re|) e.val.target :=
            continuous_abs.comp_continuousOn (𝒷.continuous.comp_continuousOn            
              (continuousOn_finsetSum _ fun p _ => continuousOn_finsetSum _ fun q _ =>
                ((contDiffOn_matrix_inv (contDiffOn_Hmat hkt e) hHne q p).continuousOn).mul
                  (contDiffOn_dhol hU p (contDiffOn_dbar hU q hlogG)).continuousOn))
          have htr : ContinuousOn (fun y => |(∑ p, ∑ q, (Hmat hkt e y)⁻¹ q p *
                dbar q (fun w => thetaHol hkt e w p) y +
              ipMat (Hmat hkt e y)⁻¹ (thetaHol hkt e y) (thetaHol hkt e y)).re|) e.val.target :=
            continuous_abs.comp_continuousOn (𝒷.continuous.comp_continuousOn            
              ((continuousOn_finsetSum _ fun p _ => continuousOn_finsetSum _ fun q _ =>
                ((contDiffOn_matrix_inv (contDiffOn_Hmat hkt e) hHne q p).continuousOn).mul
                  (contDiffOn_dbar hU q (contDiffOn_thetaHol hkt e p)).continuousOn).add
                (continuousOn_finsetSum _ fun p _ => continuousOn_finsetSum _ fun q _ =>
                  (((contDiffOn_matrix_inv (contDiffOn_Hmat hkt e) hHne q p).continuousOn).mul
                    (contDiffOn_thetaHol hkt e p).continuousOn).mul
                  (𝒩.continuous.comp_continuousOn              
                    (contDiffOn_thetaHol hkt e q).continuousOn))))
          exact (hip.add (continuousOn_const.mul hlap)).add htr
        exact (hη_cd.continuous.continuousAt.mul
          (hC0_cont.continuousAt (hU.mem_nhds hzt))).mul
          ((contDiffOn_Gden hkt e).continuousOn.continuousAt (hU.mem_nhds hzt))
      · have hzs : z ∉ tsupport (pushChart e (pou e)) := fun h => hzt (hη_sub h)
        have h0c : ContinuousAt (fun _ : Coordinates n => (0 : ℝ)) z := continuousAt_const
        exact ContinuousAt.congr h0c (by
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hzs] with y hy
          simp [c0Fun, image_eq_zero_of_notMem_tsupport hy])
    exact hcont.integrable_of_hasCompactSupport
      (hη_cs.mono fun z hz => left_ne_zero_of_mul (left_ne_zero_of_mul hz))
  set Kconst : ℝ := ∑ e ∈ S, ∫ z, c0Fun e z
  have hglobal_bound : ∀ ε : ℝ, 0 < ε →
      ∀ e ∈ S, Continuous (lhsFun ε e) ∧ Integrable (lhsFun ε e) volume ∧
        (∀ z, 0 ≤ lhsFun ε e z) ∧
        ∫ z, lhsFun ε e z ≤ 𝒪         ε * Kconst := by
    intro ε hε
    have hlhs_props : ∀ e ∈ S, Continuous (lhsFun ε e) ∧
        Integrable (lhsFun ε e) volume ∧ (∀ z, 0 ≤ lhsFun ε e z) := by
      intro e he
      obtain ⟨hη_cd, hη_cs, hη_sub⟩ := hη e he
      have hcont : Continuous (lhsFun ε e) := by
        rw [continuous_iff_continuousAt]; intro z
        by_cases hzt : z ∈ e.val.target
        · have hU := e.val.open_target
          have hGpos : ∀ y ∈ e.val.target, 0 < Gden hkt e y :=
            fun y hy => (Hmat_det_eq_Gden hkt e hy).2
          have hHne : ∀ y ∈ e.val.target, (Hmat hkt e y).det ≠ 0 :=
            fun y hy => (Hmat_isUnit_det hkt e hy).ne_zero
          have hF_co : ContinuousOn (Floc hkt s e) e.val.target :=
            (𝓚.comp_continuousOn                         (hs.1 e).continuousOn).div
              (contDiffOn_Gden hkt e).continuousOn fun y hy => (hGpos y hy).ne'
          have hFe_pos : ∀ y ∈ e.val.target, 0 < Floc hkt s e y + ε := fun y hy =>
            add_pos_of_nonneg_of_pos (div_nonneg (𝒵                     _) (hGpos y hy).le) hε
          have hv_co : ContinuousOn (vloc hkt s ε e) e.val.target :=
            𝔎.comp_continuousOn                    (hF_co.add continuousOn_const)
          have hu_co : ContinuousOn (uloc hkt s ε e) e.val.target :=
            hF_co.div (hF_co.add continuousOn_const) fun y hy => (hFe_pos y hy).ne'
          -- `dhol p v` continuous on `e.val.target` from `betaEps` = `H * WEps`!
          have hdv_co : ∀ p, ContinuousOn (dhol p fun y => (vloc hkt s ε e y : ℂ)) e.val.target := by
            intro p
            have hβ_co : ContinuousOn (fun y => betaEps hkt s ε e y p) e.val.target := by
              have heq : 𝔟        (fun y => ∑ q, Hmat hkt e y p q * WEps hkt s ε e y q)
                  (fun y => betaEps hkt s ε e y p) e.val.target := fun y hy => by
                change ((Hmat hkt e y).mulVec ((Hmat hkt e y)⁻¹.mulVec (betaEps hkt s ε e y))) p = _
                rw [𝕎                   , 𝓐                      _ (Hmat_isUnit_det hkt e hy),
                  𝕍                ]
              exact (continuousOn_finsetSum _ fun q _ =>
                (contDiffOn_Hmat hkt e p q).continuousOn.mul
                  (hWEps_cd ε hε e q).continuousOn).congr fun y hy => (heq hy).symm
            have h3mu : ∀ y ∈ e.val.target, ((3 - uloc hkt s ε e y : ℝ) : ℂ) ≠ 0 := by
              intro y hy; refine Complex.ofReal_ne_zero.mpr ?_
              have : uloc hkt s ε e y ≤ 1 := div_le_one_of_le₀
                (by linarith) (hFe_pos y hy).le
              linarith
            have heq : 𝔟        (fun y => (betaEps hkt s ε e y p -
                (((1 + uloc hkt s ε e y) * vloc hkt s ε e y : ℝ) : ℂ) * thetaHol hkt e y p) /
                ((3 - uloc hkt s ε e y : ℝ) : ℂ))
                (dhol p fun y => (vloc hkt s ε e y : ℂ)) e.val.target := fun y hy => by
              simp only [betaEps, add_sub_cancel_right, mul_div_cancel_left₀ _ (h3mu y hy)]
            exact ((hβ_co.sub ((𝒢.continuous.comp_continuousOn                
              ((continuousOn_const.add hu_co).mul hv_co)).mul
              (contDiffOn_thetaHol hkt e p).continuousOn)).div
              (𝒢.continuous.comp_continuousOn                 (continuousOn_const.sub hu_co))
              h3mu).congr fun y hy => (heq hy).symm
          have hth_co : ∀ p, ContinuousOn (fun y => tHolEps hkt s ε e y p) e.val.target :=
            fun p => (contDiffOn_thetaHol hkt e p).continuousOn.add
              ((hdv_co p).div (𝒢.continuous.comp_continuousOn                 hv_co) fun y hy =>
                Complex.ofReal_ne_zero.mpr (𝓭.mpr             (hFe_pos y hy)).ne')
          have hip_co : ContinuousOn (fun y =>
              (ipMat (Hmat hkt e y)⁻¹ (tHolEps hkt s ε e y) (tHolEps hkt s ε e y)).re)
              e.val.target :=
            𝒷.continuous.comp_continuousOn             (continuousOn_finsetSum _ fun p _ =>
              continuousOn_finsetSum _ fun q _ =>
                (((contDiffOn_matrix_inv (contDiffOn_Hmat hkt e) hHne q p).continuousOn).mul
                  (hth_co p)).mul (𝒩.continuous.comp_continuousOn               (hth_co q)))
          exact (hη_cd.continuous.continuousAt.mul
            (((hu_co.mul hv_co).mul hip_co).continuousAt (hU.mem_nhds hzt))).mul
            ((contDiffOn_Gden hkt e).continuousOn.continuousAt (hU.mem_nhds hzt))
        · have hzs : z ∉ tsupport (pushChart e (pou e)) := fun h => hzt (hη_sub h)
          refine (continuousAt_const : ContinuousAt (fun _ : Coordinates n => (0 : ℝ)) z).congr ?_
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hzs] with y hy
          simp [lhsFun, image_eq_zero_of_notMem_tsupport hy]
      have hint : Integrable (lhsFun ε e) volume :=
        hcont.integrable_of_hasCompactSupport
          (hη_cs.mono fun z hz => left_ne_zero_of_mul (left_ne_zero_of_mul hz))
      have hnn : ∀ z, 0 ≤ lhsFun ε e z := fun z => by
        by_cases hzt : z ∈ e.val.target
        · have hGp := (Hmat_det_eq_Gden hkt e hzt).2
          have hFn : 0 ≤ Floc hkt s e z := div_nonneg (𝒵                     _) hGp.le
          have hu_n : 0 ≤ uloc hkt s ε e z := div_nonneg hFn (by linarith)
          have hv_n : 0 ≤ vloc hkt s ε e z := 𝓮                _
          exact mul_nonneg (mul_nonneg (hη_nn e z)
            (mul_nonneg (mul_nonneg hu_n hv_n)
              (ipMat_self_nonneg (Hmat_posDef hkt e hzt).inv _))) hGp.le
        · simp [lhsFun, pushChart, hzt]
      exact ⟨hcont, hint, hnn⟩
    have hdiv_int : ∀ e ∈ S, Integrable (fun z =>
        pushChart e (pou e) z * (divG hkt e (WEps hkt s ε e) z).re * Gden hkt e z) volume := by
      intro e he
      obtain ⟨hη_cd, hη_cs, hη_sub⟩ := hη e he
      have hcont : Continuous (fun z =>
          pushChart e (pou e) z * (divG hkt e (WEps hkt s ε e) z).re * Gden hkt e z) := by
        rw [continuous_iff_continuousAt]; intro z
        by_cases hzt : z ∈ e.val.target
        · have hU := e.val.open_target
          have hdiv_co : ContinuousOn (divG hkt e (WEps hkt s ε e)) e.val.target := by
            refine ContinuousOn.mul (by
              have hc : ContinuousOn (fun y => (Gden hkt e y : ℂ)) e.val.target :=
                𝒢.continuous.comp_continuousOn                 (contDiffOn_Gden hkt e).continuousOn
              exact hc.inv₀ fun y hy => Complex.ofReal_ne_zero.mpr (Hmat_det_eq_Gden hkt e hy).2.ne')
              (continuousOn_finsetSum _ fun q _ => ?_)
            have hprod : ContDiffOn ℝ 1
                (fun y => (Gden hkt e y : ℂ) * WEps hkt s ε e y q) e.val.target :=
              ((𝒢.contDiff.comp_contDiffOn                 (contDiffOn_Gden hkt e)).of_le
                (by simp)).mul (hWEps_cd ε hε e q)
            have hfc := hprod.continuousOn_fderiv_of_isOpen hU le_rfl
            have ha : ∀ v, ContinuousOn
                (fun y => fderiv ℝ (fun w => (Gden hkt e w : ℂ) * WEps hkt s ε e w q) y v)
                e.val.target := fun v =>
              (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp_continuousOn hfc
            exact continuousOn_const.mul ((ha _).add (continuousOn_const.mul (ha _)))
          exact (hη_cd.continuous.continuousAt.mul
            (𝒷.continuous.continuousAt.comp            
              (hdiv_co.continuousAt (hU.mem_nhds hzt)))).mul
            ((contDiffOn_Gden hkt e).continuousOn.continuousAt (hU.mem_nhds hzt))
        · have hzs : z ∉ tsupport (pushChart e (pou e)) := fun h => hzt (hη_sub h)
          refine (continuousAt_const : ContinuousAt (fun _ : Coordinates n => (0 : ℝ)) z).congr ?_
          filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hzs] with y hy
          simp [image_eq_zero_of_notMem_tsupport hy]
      exact hcont.integrable_of_hasCompactSupport
        (hη_cs.mono fun z hz => left_ne_zero_of_mul (left_ne_zero_of_mul hz))
    have hdiv_zero : (∑ e ∈ S, ∫ z,
        pushChart e (pou e) z * (divG hkt e (WEps hkt s ε e) z).re * Gden hkt e z) = 0 := by
      have h0 := congrArg 𝔯          (global_divG_integral_eq_zero hkt S (fun e => pou e)
        hχ_smooth hχ_supp hχ_sum (WEps hkt s ε) (hWEps_cd ε hε)
        (fun e f p he hf r => WEps_trans hkt hs ε hε e f he hf r))
      rw [𝔫              , 𝔭             ] at h0
      rw [← h0]
      refine 𝒜                rfl fun e heS => ?_
      have hci : ∀ e' ∈ S, Integrable (fun z =>
          (pushChart e' (pou e') z : ℂ) * divG hkt e' (WEps hkt s ε e') z *
            (Gden hkt e' z : ℂ)) volume := fun e' he' => by
        obtain ⟨hη_cd, hη_cs, hη_sub⟩ := hη e' he'
        have hcont : Continuous (fun z =>
            (pushChart e' (pou e') z : ℂ) * divG hkt e' (WEps hkt s ε e') z *
              (Gden hkt e' z : ℂ)) := by
          rw [continuous_iff_continuousAt]; intro z
          by_cases hzt : z ∈ e'.val.target
          · have hU := e'.val.open_target
            have hdiv_co : ContinuousOn (divG hkt e' (WEps hkt s ε e')) e'.val.target := by
              refine ContinuousOn.mul (by
                have hc : ContinuousOn (fun y => (Gden hkt e' y : ℂ)) e'.val.target :=
                  𝒢.continuous.comp_continuousOn                 (contDiffOn_Gden hkt e').continuousOn
                exact hc.inv₀ fun y hy => Complex.ofReal_ne_zero.mpr (Hmat_det_eq_Gden hkt e' hy).2.ne')
                (continuousOn_finsetSum _ fun q _ => ?_)
              have hprod : ContDiffOn ℝ 1
                  (fun y => (Gden hkt e' y : ℂ) * WEps hkt s ε e' y q) e'.val.target :=
                ((𝒢.contDiff.comp_contDiffOn                 (contDiffOn_Gden hkt e')).of_le
                  (by simp)).mul (hWEps_cd ε hε e' q)
              have hfc := hprod.continuousOn_fderiv_of_isOpen hU le_rfl
              have ha : ∀ v, ContinuousOn
                  (fun y => fderiv ℝ (fun w => (Gden hkt e' w : ℂ) * WEps hkt s ε e' w q) y v)
                  e'.val.target := fun v =>
                (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp_continuousOn hfc
              exact continuousOn_const.mul ((ha _).add (continuousOn_const.mul (ha _)))
            exact ((𝒢.continuous.comp                 hη_cd.continuous).continuousAt.mul
              (hdiv_co.continuousAt (hU.mem_nhds hzt))).mul
              (𝒢.continuous.continuousAt.comp                
                ((contDiffOn_Gden hkt e').continuousOn.continuousAt (hU.mem_nhds hzt)))
          · have hzs : z ∉ tsupport (pushChart e' (pou e')) := fun h => hzt (hη_sub h)
            refine (continuousAt_const : ContinuousAt (fun _ : Coordinates n => (0 : ℂ)) z).congr ?_
            filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hzs] with y hy
            simp [image_eq_zero_of_notMem_tsupport hy]
        exact hcont.integrable_of_hasCompactSupport
          (hη_cs.mono fun z hz => by
            have := left_ne_zero_of_mul (left_ne_zero_of_mul hz); exact_mod_cast this)
      have hrc := 𝒷.integral_comp_comm             (hci e heS)
      dsimp only [𝔈                , 𝔮                  ] at hrc
      rw [← hrc]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      have hre : ∀ (a b : ℝ) (c : ℂ), ((a : ℂ) * c * (b : ℂ)).re = a * c.re * b := by
        intro a b c; simp [mul_comm, mul_left_comm]
      exact (hre _ _ _).symm
    have hsum_le : (∑ e ∈ S, ∫ z, lhsFun ε e z) ≤ 𝒪         ε * Kconst := by
      calc (∑ e ∈ S, ∫ z, lhsFun ε e z)
          ≤ ∑ e ∈ S, ∫ z, (pushChart e (pou e) z * (divG hkt e (WEps hkt s ε e) z).re *
              Gden hkt e z + 𝒪         ε * c0Fun e z) := by
            refine 𝓫                 fun e he =>
              integral_mono (hlhs_props e he).2.1
                ((hdiv_int e he).add ((hc0_int e he).const_mul _)) fun z => ?_
            by_cases hzt : z ∈ e.val.target
            · have hb := pointwise_bochner_sqrt hkt hs hε e hzt
              have hfac : 0 ≤ pushChart e (pou e) z * Gden hkt e z :=
                mul_nonneg (hη_nn e z) (Hmat_det_eq_Gden hkt e hzt).2.le
              have := mul_le_mul_of_nonneg_left hb hfac
              dsimp only [lhsFun, c0Fun]; linarith
            · simp [lhsFun, c0Fun, pushChart, hzt]
        _ = (∑ e ∈ S, ∫ z, pushChart e (pou e) z * (divG hkt e (WEps hkt s ε e) z).re *
              Gden hkt e z) + 𝒪         ε * Kconst := by
            rw [𝒜                rfl fun e he =>
              integral_add (hdiv_int e he) ((hc0_int e he).const_mul _),
              𝒳                     ]
            congr 1
            simp_rw [integral_const_mul, ← 𝒥             ]; rfl
        _ = 𝒪         ε * Kconst := by rw [hdiv_zero, zero_add]
    intro e he
    refine ⟨(hlhs_props e he).1, (hlhs_props e he).2.1, (hlhs_props e he).2.2, ?_⟩
    refine le_trans ?_ hsum_le
    exact 𝕖                    (f := fun f => ∫ z, lhsFun ε f z) (fun f hf => integral_nonneg (hlhs_props f hf).2.2) he
  -- Step 3: Letting `ε → 0⁺` shows `∂_a F = -2 F θh_a` at every point where `F > 0`!
  have hode := dhol_Floc_of_global_bound hkt s hs S (fun e => pou e)
    hχ_supp hχ_nn hχ_sum hη Kconst hglobal_bound
  let Pos : Set M := {p : M |
    s ⟨chartAt (Coordinates n) p, chart_mem_atlas _ p⟩ (chartAt (Coordinates n) p p) ≠ 0}
  have hPos_iff : ∀ (e : Chart n M) (p : M), p ∈ e.val.source →
      (p ∈ Pos ↔ 0 < Floc hkt s e (e.val p)) := by
    intro e p hpe
    set e₀ : Chart n M := ⟨chartAt (Coordinates n) p, chart_mem_atlas _ p⟩
    have hp₀ : p ∈ e₀.val.source := mem_chart_source _ p
    have hF_eq : Floc hkt s e₀ (e₀.val p) = Floc hkt s e (e.val p) :=
      Floc_trans hkt hs e₀ e hp₀ hpe
    have hG₀ : 0 < Gden hkt e₀ (e₀.val p) := (Hmat_det_eq_Gden hkt e₀ (e₀.val.map_source hp₀)).2
    change s e₀ (e₀.val p) ≠ 0 ↔ _
    rw [← hF_eq, Floc, div_pos_iff_of_pos_right hG₀, 𝓸                 ]
  have hPos_open : IsOpen Pos := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    set e : Chart n M := ⟨chartAt (Coordinates n) p, chart_mem_atlas _ p⟩
    have hpe : p ∈ e.val.source := mem_chart_source _ p
    have hFpos : 0 < Floc hkt s e (e.val p) := (hPos_iff e p hpe).mp hp
    have hcont : ContinuousOn (fun q => Floc hkt s e (e.val q)) e.val.source :=
      ((𝓚.comp_continuousOn                         (hs.1 e).continuousOn).div
        (contDiffOn_Gden hkt e).continuousOn fun z hz =>
          (Hmat_det_eq_Gden hkt e hz).2.ne').comp e.val.continuousOn e.val.mapsTo
    filter_upwards [e.val.open_source.mem_nhds hpe,
      (hcont.continuousAt (e.val.open_source.mem_nhds hpe)).eventually (lt_mem_nhds hFpos)]
      with q hqe hqF using (hPos_iff e q hqe).mpr hqF
  have hPos_closed : IsClosed Pos := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p hp
    set e : Chart n M := ⟨chartAt (Coordinates n) p, chart_mem_atlas _ p⟩
    have hpe : p ∈ e.val.source := mem_chart_source _ p
    set z₀ := e.val p
    have hz₀ : z₀ ∈ e.val.target := e.val.map_source hpe
    have hFz₀ : Floc hkt s e z₀ = 0 := le_antisymm
      (not_lt.mp fun h => hp ((hPos_iff e p hpe).mpr h))
      (div_nonneg (𝒵                     _) (Hmat_det_eq_Gden hkt e hz₀).2.le)
    obtain ⟨r, hr, hball_zero⟩ := floc_zero_on_ball hkt hs hode e hz₀ hFz₀
    have hpre : e.val.source ∩ e.val ⁻¹' Metric.ball z₀ r ∈ 𝓝 p :=
      (e.val.continuousOn.isOpen_inter_preimage e.val.open_source Metric.isOpen_ball).mem_nhds
        ⟨hpe, Metric.mem_ball_self hr⟩
    filter_upwards [hpre] with q ⟨hqe, hqb⟩ hqPos
    exact hball_zero (e.val q) hqb ((hPos_iff e q hqe).mp hqPos)
  -- Connectedness dichotomy: `Pos = ∅` or `Pos = Set.univ`!
  rcases isClopen_iff.mp ⟨hPos_closed, hPos_open⟩ with hEmpty | hUniv
  · intro e x hx
    have hpe : e.val.symm x ∈ e.val.source := e.val.map_target hx
    have hnot : e.val.symm x ∉ Pos := by simp [hEmpty]
    have hnotF : ¬ 0 < Floc hkt s e x := by
      rw [← e.val.right_inv hx]; exact fun h => hnot ((hPos_iff e _ hpe).mpr h)
    have hGpos := (Hmat_det_eq_Gden hkt e hx).2
    by_contra hsx
    exact hnotF (div_pos (𝓸.mpr                  hsx) hGpos)
  · exfalso; apply hno
    refine ⟨s, hs, fun e x hx => ?_⟩
    have hpe : e.val.symm x ∈ e.val.source := e.val.map_target hx
    have hmem : e.val.symm x ∈ Pos := by simp [hUniv]
    have hFpos : 0 < Floc hkt s e x := by
      simpa [e.val.right_inv hx] using (hPos_iff e _ hpe).mp hmem
    intro h0; simp [Floc, h0] at hFpos

end GlobalDivergence

end MO330182

theorem OMA.solution : type_of% @OMA.S_mo_330182.main :=
  MO330182.main_proof
