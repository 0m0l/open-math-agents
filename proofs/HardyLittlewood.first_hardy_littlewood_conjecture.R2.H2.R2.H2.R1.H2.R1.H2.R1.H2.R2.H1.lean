import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib
open ArithmeticFunction renaming vonMangoldt → 𝒜,vonMangoldt_nonneg → 𝒰,vonMangoldt_le_log → 𝕖,vonMangoldt_apply_prime → 𝕗,map_zero → 𝕘
open Complex renaming norm_real → 𝒾,re → 𝓶,measurable_ofReal → 𝓺,im → 𝔀,ofReal_natCast → 𝔧,exp → 𝔭,norm_I → 𝕒,I → 𝕣,ofReal_sum → 𝕰,ofReal_mul → 𝕱,ofReal_div → 𝕲,norm_natCast → 𝕳,norm_exp → 𝕴,integral_boundary_rect_eq_zero_of_differentiableOn → 𝕵,ext → 𝕶,dist_eq → 𝕷,continuous_re → 𝕸
open Filter renaming eventually_ge_atTop → 𝒱,atTop → 𝓙,eventually_all_finset → 𝔘,Tendsto → ā
open Finset renaming mem_filter → 𝒝,univ → 𝒞,sum_congr → 𝒢,Ioc → 𝒣,mem_univ → 𝒥,mem_Icc → 𝒦,range → 𝒨,mem_powerset → 𝒩,Icc → 𝒪,sum_le_sum_of_subset_of_nonneg → 𝒬,mem_range → 𝒭,mem_image → 𝒲,mem_sdiff → 𝒴,mul_sum → 𝒵,sum_le_sum → 𝒶,sum_filter → 𝒸,mem_product → 𝒹,prod_const → 𝒻,Nonempty → 𝒼,mem_Ioc → 𝓂,lcm_dvd → 𝓃,mem_erase → 𝓄,sum_comm → 𝓇,filter_subset → 𝓈,disjoint_left → 𝓉,card_le_card → 𝓍,prod_ne_zero_iff → 𝓎,prod_insert → 𝓑,mem_insert_self → 𝓒,nonempty_iff_ne_empty → 𝓓,prod_congr → 𝓖,dvd_lcm → 𝓗,mem_singleton → 𝓘,induction_on → 𝓚,sum_filter_add_sum_filter_not → 𝓛,mem_insert_of_mem → 𝓡,sum_nonneg → 𝓩,sum_image → 𝓭,prod_dvd_prod_of_subset → 𝓮,le_sup → 𝓯,prod_one_add → 𝓴,prod_le_prod → 𝓵,card_image_of_injOn → 𝓹,prod_div_distrib → 𝓿,prod_pos → 𝔂,sum_mul → 𝔅,sum_bij → 𝔆,notMem_empty → 𝔇,sum_mul_sum → 𝔉,sum_eq_zero → 𝔊,prod_nonneg → 𝔋,prod_union → 𝔎,prod_empty → 𝔏,card_range → 𝔐,card_empty → 𝔑,not_nonempty_iff_eq_empty → 𝔒,sum_const → 𝔕,card_univ → 𝔖,card_union_of_disjoint → 𝔗,prod_mul_distrib → 𝔦,sum_add_distrib → 𝔫,dvd_prod_of_mem → 𝔬,sum_singleton → 𝔰,single_le_sum → 𝔱,prod_le_prod' → 𝔲,filter_filter → 𝔳,sum_product' → 𝔵,prod_eq_zero → 𝔶,subset_univ → 𝔹,mem_biUnion → 𝔺,sum_insert → 𝕄,mem_insert → 𝕅,mem_union → 𝕊,sum_nbij → 𝕐,prod_add → 𝕑,sum_div → 𝕕,union_subset → 𝕹,union_sdiff_of_subset → 𝕺,sup_le_iff → 𝕻,sum_sub_distrib → 𝕼,sum_range_succ → 𝕽,sum_neg_distrib → 𝕾,sum_fiberwise_of_maps_to → 𝕿,sum_biUnion → 𝖀,sum_attach → 𝖁,subset_iff → 𝖂,singleton_union → 𝖃,sdiff_eq_empty_iff_subset → 𝖄,prod_univ_sum → 𝖅,prod_nbij → 𝖆,prod_inv_distrib → 𝖇,prod_filter_mul_prod_filter_not → 𝖈,prod_filter → 𝖉,prod_coe_sort → 𝖊,mul_prod_erase → 𝖋,mem_inter → 𝖌,mem_attach → 𝖍,lcm_insert → 𝖎,empty_subset → 𝖏,empty_mem_powerset → 𝖐,disjoint_sdiff → 𝖑,card_union_add_card_inter → 𝖒,card_singleton → 𝖓,card_sdiff_add_card_eq_card → 𝖔,card_product → 𝖕,card_ne_zero → 𝖖,card_le_card_of_injOn → 𝖗,card_insert_of_notMem → 𝖘,card_image_of_injective → 𝖙,card_erase_of_mem → 𝖚,card_bij → 𝖛,card_biUnion → 𝖜,add_sum_erase → 𝖝,abs_sum_le_sum_abs → 𝖞,abs_prod → 𝖟,Icc_subset_Icc → Ā
open Fintype renaming piFinset → 𝓀,mem_piFinset → 𝓰,card_fin → 𝔓,prod_equiv → 𝕯
open Function renaming Injective → 𝓏,onFun → 𝕉,comp → 𝕏,update_of_ne → 𝕭,comp_apply → 𝕮
open Nat renaming mem_primeFactors → 𝒠,Coprime → 𝒤,sqrt → 𝒧,mem_divisors → 𝒳,pos_of_ne_zero → 𝒷,cast_nonneg → 𝒺,eq_of_mul_eq_mul_left → 𝓁,gcd_dvd_left → 𝓅,isUnit_iff → 𝓆,div_add_mod → 𝓊,gcd_dvd_right → 𝓌,ModEq → 𝓐,modEq_zero_iff_dvd → 𝓔,cast_ne_zero → 𝓜,pow_le_pow_left → 𝓢,mul_le_mul_left → 𝓣,le_of_dvd → 𝓦,cast_mul → 𝓫,mul_le_mul → 𝓬,mul_pos → 𝓱,dvd_gcd → 𝓲,mul_le_mul_right → 𝓳,lcm_dvd_mul → 𝓷,le_sqrt → 𝓼,primeCounting → 𝓽,floor_natCast → 𝓾,dvd_antisymm → 𝔁,cast_add → 𝔄,primeFactors_mul → 𝔈,div_mul_le_self → 𝔍,primeFactors → 𝔚,mod_eq_of_lt → 𝔛,lt_succ_sqrt → 𝔜,lcm_ne_zero → 𝔟,lcm_dvd_iff → 𝔡,mod_lt → 𝔣,mul_div_le → 𝔤,eq_of_mul_eq_mul_right → 𝔥,support_factorization → 𝔪,exists_prime_and_dvd → 𝔮,le_div_iff_mul_le → 𝔸,sqrt_le → 𝔾,dvd_one → 𝔿,gcd_ne_zero_left → 𝕁,coprime_one_left → 𝕂,add_right_cancel → 𝕃,mul_div_cancel' → 𝕇,lt_mul_div_succ → 𝕈,modEq_iff_dvd' → 𝕍,eq_zero_or_pos → 𝕎,succ_le_of_lt → 𝕔,succ_ne_zero → 𝕚,le_of_not_lt → 𝕛,totient_pos → 𝕜,gcd_mul_lcm → 𝕝,dvd_gcd_iff → 𝕞,mod_modEq → 𝕢,succ_pos → 𝕥,floor → 𝕩,cast → 𝕫
open Nat.Coprime renaming prod_left → 𝔝,prod_right → 𝕨
open Nat.ModEq renaming add_left → 𝓠,dvd_iff → 𝓨,refl → 𝕬
open Real renaming log → 𝒡,sqrt → 𝒯,norm_eq_abs → 𝒽,exp → 𝒿,rpow_natCast → 𝓋,rpow_mul → 𝓥,log_nonneg → 𝓧,exp_pos → 𝓸,tendsto_log_atTop → 𝔃,rpow_one → 𝔌,arctan → 𝔙,log_le_sub_one_of_pos → 𝔢,sqrt_pos → 𝔨,log_pos → 𝔯,pi_pos → 𝔷,mul_self_sqrt → 𝕆,rpow_le_rpow → 𝕌,sqrt_nonneg → 𝕓,log_le_log → 𝕙,log_pow → 𝕠,exp_add → 𝕡,volume_Ioc → Ą,tendsto_sqrt_atTop → ą,tendsto_exp_neg_atTop_nhds_zero → Ć,sqrt_mul → ć,sqrt_le_sqrt → Ĉ,sq_sqrt → ĉ,rpow_pos_of_pos → Ċ,rpow_nonneg → ċ,rpow_le_rpow_of_exponent_le → Č,rpow_def_of_pos → č,one_rpow → Ď,log_rpow → ď,log_le_rpow_div → Đ,log_div → đ,hasDerivAt_arctan → Ē,exp_eq_one_iff → ē,arctan_neg → Ĕ,arctan_inv_of_pos → ĕ,add_one_le_exp → Ė
open Set renaming InjOn → 𝓻,PairwiseDisjoint → 𝕀
open ZMod renaming val_natCast_of_lt → 𝓪,natCast_self → 𝔔,natCast_eq_zero_iff → 𝔩,natCast_zmod_val → 𝔴,val_lt → 𝕤,val_injective → Ă,val → ă


section kitPNT
/-!
# Prime Number Theorem kit (namespace `OMAPNT`), self-contained, pinned Mathlib

Route: Newman's analytic theorem (Zagier's version) in Mellin form, with the contour replaced by
rectangles, so only Mathlib's Cauchy-Goursat for rectangles is needed.

* `RI_pole`: rectangle Cauchy formula `∮ H(z)/z dz = 2πi H(0)` for `[-a,c]×[-b,b]`, `0<a≤c`.
* `newman` / `newman_real`: if `a` is bounded measurable on `[1,∞)` and `∫_1^∞ a(x)x^{-z-1}dx`
  extends holomorphically to an open set containing `Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges.
* `taub`: monotone `S` with convergent `∫_1^X (S(x)/x - c)/x dx` has `S(x)/x → c`.
* `tendsto_psiAP`: PNT in arithmetic progressions, `ψ(x;q,b)/x → 1/φ(q)` for `b` a unit
  (input: Mathlib's `LFunctionResidueClassAux` and non-vanishing of Dirichlet L-functions).
* `tendsto_psi_div`, `tendsto_theta_div`, `tendsto_primeCounting_div`,
  `primeCounting_isEquivalent`, `tendsto_primeCounting_nat`: the PNT.
-/

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval

namespace OMAPNT

/-! ## Rectangle integrals -/

/-- Boundary integral of `f` over the rectangle `[x0,x1] × [y0,y1]` (counterclockwise). -/
noncomputable def RI (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))

theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := 𝕵 f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this

theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * 𝔙 (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => 𝔙 (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Ē (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Ĕ]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity

theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg 𝔀 h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg 𝔀 h; simp at this; linarith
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
    intro h; have := congrArg 𝓶 h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg 𝓶 h; simp at this; linarith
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
    have := congrArg 𝔀 h; simp at this; exact hc this)

theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg 𝓶 h; simp at this; exact hc this)

theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * 𝔙 (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ii_inv_horiz (by linarith) _ _)
      (ii_inv_horiz hb.ne' _ _)]
    simp_rw [inv_sub_inv_horiz _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * 𝔙 (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_inv_vert ha.ne' _ _).const_mul _)
        ((ii_inv_vert (by linarith) _ _).const_mul _)]
    simp_rw [inv_sub_inv_vert _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, ĕ (div_pos ha hb)]
  push_cast
  ring

/-- Integrability of `f` on the four sides of a rectangle. -/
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
    | (have := congrArg 𝔀 h; simp at this; tauto)
    | (have := congrArg 𝓶 h; simp at this; tauto)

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
    h _ (fun h' => by have := congrArg 𝔀 h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 → ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg 𝓶 h'; simp at this; exact hc this)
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

/-! ## Newman's analytic theorem, Mellin form -/

/-- Truncated Mellin transform `∫_1^X a(x) x^{-z-1} dx`. -/
noncomputable def GX (a : ℝ → ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)

/-- Mellin transform `∫_1^∞ a(x) x^{-z-1} dx`. -/
noncomputable def Gint (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (a x : ℂ) * (x : ℂ) ^ (-z - 1)

section analytic

variable {a : ℝ → ℝ} {B : ℝ}

theorem norm_integrand_le (hbd : ∀ x, 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1) := by
  rw [norm_mul, 𝒾, 𝒽, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (ċ (by linarith) _)

theorem aesm_integrand (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (𝓺.comp hmeas).mul (𝓺.pow_const _)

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
        rw [show -z.re - 1 + 1 = -z.re by ring, Ď]
    _ ≤ B * (X ^ (-z.re) / (-z.re)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith

theorem rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * 𝒿 (σ * 𝒡 X) = 1 := by
  rw [č hX, ← 𝕡]
  simp only [mul_neg, ē]
  ring

theorem tail_bound_exp (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * 𝒿 (z.re * 𝒡 X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (tail_bound hmeas hbd hz hX)
    (𝓸 (z.re * 𝒡 X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * 𝒿 (z.re * 𝒡 X)) := by ring
    _ = B / z.re := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem head_bound_exp (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * 𝒿 (z.re * 𝒡 X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (head_bound hbd hz hX)
    (𝓸 (z.re * 𝒡 X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * 𝒿 (z.re * 𝒡 X)) := by ring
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
      refine Measure.integrableOn_of_bounded (M := B) (by simp [Ą])
        (𝓺.comp hmeas).aestronglyMeasurable ?_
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

/-! ## Kernel estimates -/

/-- Newman's kernel numerator `X^z (1 + z^2/R^2)` with `L = log X`. -/
noncomputable def KN (L R : ℝ) (z : ℂ) : ℂ := 𝔭 (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)

theorem KN_zero (L R : ℝ) : KN L R 0 = 1 := by simp [KN]

theorem KN_differentiable (L R : ℝ) : Differentiable ℂ (KN L R) := by
  unfold KN; fun_prop

theorem norm_PK (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * 𝒿 (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold KN
  rw [norm_div, norm_mul, norm_mul, 𝕴]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring

theorem pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * 𝒿 (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e := by
  rw [norm_PK]
  have h1 : 0 ≤ ‖P‖ * 𝒿 (z.re * L) := by positivity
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
    simp [𝒾]
  rw [norm_pow, 𝒾, 𝒽, abs_of_pos hR,
    div_le_div_iff₀ (by positivity) hR]
  have hx0 := abs_nonneg x
  rw [hy] at hn
  nlinarith [mul_le_mul_of_nonneg_left hx hx0]

theorem q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
  have hzn : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [𝒾]
      _ ≤ 2 * R := by linarith
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, 𝒾, 𝒽, abs_of_pos hR,
          norm_one]
    _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
        gcongr
    _ = 5 := by field_simp; ring

theorem abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * 𝒿 (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := Ė (-(x * L))
  have h2 : 𝒿 (-(x * L)) * 𝒿 (x * L) = 1 := by
    rw [← 𝕡]; simp
  have h3 := 𝓸 (x * L)
  nlinarith

/-! ## Newman's contour estimate -/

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
  have := congrArg 𝔀 (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg 𝓶 (mem_singleton_iff.mp h); simp at this; exact hc0 this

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
  have hI : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, 𝕒, one_mul]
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
        32 * B / R + C / 𝒡 X + C * 𝒿 (-(δ * 𝒡 X)) := by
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
      · rw [𝕷]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply 𝕶 <;> simp
        rw [this, 𝒾, 𝒽, abs_of_neg (by linarith)]
        linarith [hz.1.1]
  have hDc : IsCompact ([[-δ, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hDc.exists_bound_of_continuousOn (hG.continuousOn.mono hDU)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGM : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]], ‖G z‖ ≤ M :=
    fun z hz => (hM0 z hz).trans (le_max_left _ _)
  refine ⟨6 * M * δ / R ^ 2 + 10 * M * R / δ, δ, hδ, fun X hX => ?_⟩
  set L := 𝒡 X with hLdef
  have hL : 0 < L := 𝔯 hX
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
  -- integrability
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
  -- decomposition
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
  -- pointwise bounds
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
    have hP : ‖G z‖ * 𝒿 (z.re * L) ≤ M * 𝒿 (z.re * L) :=
      mul_le_mul_of_nonneg_right (hGM z hzD) (𝓸 _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP (q_top hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := abs_mul_exp_le h2 hL
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 3 * M / R ^ 2 * (|z.re| * 𝒿 (z.re * L)) := by field_simp
      _ ≤ 3 * M / R ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * M / (R ^ 2 * L) := by field_simp
  have pFv : ∀ z : ℂ, z.re = -δ → |z.im| ≤ R → ‖f z‖ ≤ 5 * M * 𝒿 (-(δ * L)) / δ := by
    intro z h1 h3
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h3⟩
    have hP : ‖G z‖ * 𝒿 (z.re * L) ≤ M * 𝒿 (-(δ * L)) := by
      rw [h1, neg_mul]
      exact mul_le_mul_of_nonneg_right (hGM z hzD) (𝓸 _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP
      (q_box hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * 𝒿 (-(δ * L)) / δ := by ring
  -- integral bounds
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
      5 * M * 𝒿 (-(δ * L)) / δ * (R - -R) :=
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
    rw [norm_mul, norm_mul, norm_mul, 𝕒, 𝒾, 𝒽,
      abs_of_pos 𝔷]
    simp
  rw [← hnorm, key]
  refine (norm9 _ _ _ _ _ _ _ _ _).trans ?_
  set e := 𝒿 (-(δ * L)) with hedef
  have he : 0 ≤ e := (𝓸 _).le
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

/-- **Newman's analytic theorem** (Mellin form): if `a` is bounded and measurable on `[1,∞)` and
its Mellin transform `∫_1^∞ a(x) x^{-z-1} dx` extends holomorphically to an open set containing
`Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges to the value at `0`. -/
theorem newman (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hpe : 0 < Real.pi * ε := mul_pos 𝔷 hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := newman_core hmeas hbd hU hHP hG hGeq hR
  have hT : Tendsto (fun X => C / 𝒡 X + C * 𝒿 (-(δ * 𝒡 X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => C / 𝒡 X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop 𝔃
    have h2 : Tendsto (fun X => 𝒿 (-(δ * 𝒡 X))) atTop (𝓝 0) :=
      Ć.comp (𝔃.const_mul_atTop hδ)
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
  nlinarith [𝔷]

/-- Real form of Newman's theorem. -/
theorem newman_real (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (𝕸.tendsto _).comp (newman hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [𝕏, GX]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]

end newmanthm

/-! ## Tauberian step: convergence of `∫ (S(x)/x - c)/x` forces `S(x)/x → c` -/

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
  -- upper bound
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
  -- lower bound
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

/-! ## Primes in arithmetic progressions and the Prime Number Theorem -/

section application

open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter

variable {q : ℕ}

/-- Chebyshev's `ψ` restricted to the residue class `b` mod `q`. -/
noncomputable def psiAP (b : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ 𝒪 1 ⌊x⌋₊, residueClass b k

theorem psiAP_nonneg (b : ZMod q) (x : ℝ) : 0 ≤ psiAP b x := 𝓩 fun k _ => residueClass_nonneg b k

theorem psiAP_mono (b : ZMod q) : Monotone (psiAP b) := by
  intro x y hxy
  apply 𝒬
    (Ā le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k

theorem Icc_one_eq_Ioc_zero (n : ℕ) : 𝒪 1 n = 𝒣 0 n := by
  ext k; simp only [𝒦, 𝓂]; omega

theorem psiAP_le (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (𝒡 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, psiAP, Icc_one_eq_Ioc_zero]
  exact 𝒶 fun k _ => residueClass_le b k

theorem psiAP_measurable (b : ZMod q) : Measurable (psiAP b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ 𝒪 1 n, residueClass b k)).comp
    Nat.measurable_floor

theorem psiAP_div_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ 𝒡 4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (psiAP_nonneg b x) hx0.le), div_le_iff₀ hx0]
  exact psiAP_le b hx0.le

theorem A_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ 𝒡 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h1 := psiAP_div_bound b hx
  have h2 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc _ ≤ |psiAP b x / x| + |(q.totient : ℝ)⁻¹| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h2]; linarith

theorem A_measurable (b : ZMod q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) :=
  ((psiAP_measurable b).div measurable_id).sub measurable_const

variable [NeZero q]

/-- The open set on which the auxiliary function is holomorphic (shifted by one). -/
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
  · simp only [LFunctionTrivChar₁, 𝕭 h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)

theorem mem_Uq {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, LFunctionTrivChar₁_ne_zero hs⟩, ?_⟩
  · intro h; have := congrArg 𝓶 h; simp at this; linarith
  · simp only [mem_iInter₂, mem_ofPred_eq]
    intro χ hχ
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

/-- The shifted auxiliary function `(Aux(z+1) - 1/φ(q)) / (z+1)`. -/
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
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ 𝒪 1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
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
  have hO : (fun n : ℕ => ∑ k ∈ 𝒪 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (𝒡 4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ 𝒪 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((psiAP b n : ℝ) : ℂ) := by
      simp [psiAP, 𝓾]
    rw [e, 𝒾, 𝒽, abs_of_nonneg (psiAP_nonneg b _), 𝔌, 𝒽, abs_of_nonneg (𝒺 _)]
    exact psiAP_le b (𝒺 _)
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

/-- **Prime number theorem in arithmetic progressions**: `ψ(x; q, b) / x → 1/φ(q)`. -/
theorem tendsto_psiAP (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := 𝕜.mpr (𝒷 (NeZero.ne q))
    positivity
  exact taub hc (psiAP_mono b)
    (newman_real (A_measurable b) (fun x hx => A_bound b hx) Uq_open (fun z hz => mem_Uq hz)
      (Gq_differentiableOn b) (fun z hz => Gq_eq b hb hz))

end application

/-! ## The Prime Number Theorem -/

section pnt

theorem psiAP_one (x : ℝ) : psiAP (1 : ZMod 1) x = Chebyshev.psi x := by
  rw [psiAP, Chebyshev.psi, Icc_one_eq_Ioc_zero]
  refine 𝒢 rfl fun k _ => ?_
  exact Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 1) = 1}) (Subsingleton.elim _ _) _

/-- `ψ(x) / x → 1`. -/
theorem tendsto_psi_div : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have := tendsto_psiAP (q := 1) (1 : ZMod 1) isUnit_one
  simpa [psiAP_one] using this

/-- `θ(x) / x → 1`. -/
theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h0 : Tendsto (fun x => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => C / 𝒯 x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ą
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hs : 0 < 𝒯 x := 𝔨.mpr hx
      have hsq : 𝒯 x * 𝒯 x = x := 𝕆 hx.le
      calc (Chebyshev.psi x - Chebyshev.theta x) / x ≤ C * 𝒯 x / x :=
            div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / 𝒯 x := by
            rw [div_eq_div_iff hx.ne' hs.ne', mul_assoc, hsq]
  have := tendsto_psi_div.sub h0
  simp only [sub_zero] at this
  refine this.congr fun x => ?_
  ring

/-- **Prime Number Theorem**: `π(x) / (x / log x) → 1`. -/
theorem tendsto_primeCounting_div : Tendsto
    (fun x : ℝ => (𝓽 ⌊x⌋₊ : ℝ) / (x / 𝒡 x)) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.bound
  have hE : Tendsto (fun x => ((𝓽 ⌊x⌋₊ : ℝ) - Chebyshev.theta x / 𝒡 x) *
      (𝒡 x / x)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => |C| / 𝒡 x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop 𝔃
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hC, eventually_gt_atTop 1] with x hx hx1
    have hl : 0 < 𝒡 x := 𝔯 hx1
    have hx0 : 0 < x := by linarith
    rw [norm_mul, 𝒽 (𝒡 x / x), abs_of_pos (by positivity)]
    rw [𝒽 (x / 𝒡 x ^ 2), abs_of_pos (by positivity)] at hx
    calc _ ≤ C * (x / 𝒡 x ^ 2) * (𝒡 x / x) :=
          mul_le_mul_of_nonneg_right hx (by positivity)
      _ = C / 𝒡 x := by field_simp
      _ ≤ |C| / 𝒡 x := div_le_div_of_nonneg_right (le_abs_self C) hl.le
  have := tendsto_theta_div.add hE
  simp only [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < 𝒡 x := 𝔯 hx
  have hx0 : 0 < x := by linarith
  field_simp
  ring

/-- **Prime Number Theorem**, asymptotic-equivalence form: `π(x) ~ x / log x`. -/
theorem primeCounting_isEquivalent : (fun x : ℝ => (𝓽 ⌊x⌋₊ : ℝ)) ~[atTop]
    (fun x : ℝ => x / 𝒡 x) :=
  isEquivalent_of_tendsto_one tendsto_primeCounting_div

/-- **Prime Number Theorem** for natural numbers: `π(n) / (n / log n) → 1`. -/
theorem tendsto_primeCounting_nat : Tendsto
    (fun n : ℕ => (𝓽 n : ℝ) / ((n : ℝ) / 𝒡 n)) atTop (𝓝 1) := by
  have := tendsto_primeCounting_div.comp tendsto_natCast_atTop_atTop
  refine this.congr fun n => ?_
  simp [𝕏, 𝓾]

end pnt

end OMAPNT

end kitPNT


section kitSelberg
/-!
# General k-Dimensional Selberg Upper-Bound Sieve for Admissible k-Tuples

Standalone, unconditional Lean 4 proof of the general `k`-dimensional Selberg upper-bound sieve
for any `k ≥ 1`, any injective tuple `m : Fin k → ℕ`, any wheel `W > 0` divisible by all primes
`p ≤ k + Finset.univ.sup m`, and any residue class `r : ZMod W`:

```
∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
  (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ k *
    (((Finset.Ioc 0 N).filter (fun n : ℕ =>
      (n : ZMod W) = r ∧ ∀ i : Fin k, (n + m i).Prime)).card : ℝ) ≤ C
```
-/

open Filter Finset
open scoped Topology

namespace SelbergKTuple

/-! ## Section 1: Elementary arithmetic & squarefree helpers -/

private lemma prod_primeFactors_eq_of_squarefree {n : ℕ} (hn : Squarefree n) :
    ∏ p ∈ n.primeFactors, p = n := by
  have hne : n ≠ 0 := hn.ne_zero
  have hfac := Nat.prod_factorization_pow_eq_self hne
  rw [Finsupp.prod, 𝔪] at hfac
  have heq : ∏ p ∈ n.primeFactors, p ^ n.factorization p = ∏ p ∈ n.primeFactors, p := by
    apply 𝓖 rfl
    intro p hp
    have hp_prime : p.Prime := (𝒠.mp hp).1
    have hpos : 0 < n.factorization p := 𝒷 (Finsupp.mem_support_iff.mp (by simpa [𝔪] using hp))
    have hle : n.factorization p ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ n.factorization p := by omega
      have hdvd : p ^ 2 ∣ n := (hp_prime.pow_dvd_iff_le_factorization hne).mpr h2
      rw [sq] at hdvd
      exact hp_prime.ne_one (𝓆.mp (hn p hdvd))
    have h1 : n.factorization p = 1 := by omega
    rw [h1, pow_one]
  rw [← heq, hfac]

private lemma primeFactors_prod_of_primes {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    (∏ p ∈ t, p).primeFactors = t := by
  classical
  induction t using 𝓚 with
  | empty => simp
  | insert a s ha ih =>
    have ha_prime : a.Prime := ht a (𝓒 a s)
    have hs_prime : ∀ p ∈ s, p.Prime := fun p hp => ht p (𝓡 hp)
    have hprod_ne : (∏ p ∈ s, p) ≠ 0 :=
      𝓎.mpr (fun p hp => (hs_prime p hp).ne_zero)
    rw [𝓑 ha, 𝔈 ha_prime.ne_zero hprod_ne,
      ih hs_prime, ha_prime.primeFactors, 𝖃]

private lemma primeFactors_lcm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [𝒠, 𝕊, ne_eq, 𝔟 ha hb,
    ha, hb, not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hdvd⟩
    have hdvd_mul : p ∣ a * b := dvd_trans hdvd (𝓷 a b)
    rcases hp.dvd_mul.mp hdvd_mul with h | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr ⟨hp, h⟩
  · rintro (⟨hp, h⟩ | ⟨hp, h⟩)
    · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_left a b)⟩
    · exact ⟨hp, dvd_trans h (Nat.dvd_lcm_right a b)⟩

private lemma primeFactors_gcd {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.gcd a b).primeFactors = a.primeFactors ∩ b.primeFactors := by
  ext p
  simp only [𝒠, 𝖌, ne_eq, 𝕁 ha,
    ha, hb, not_false_eq_true, and_true, 𝕞]
  tauto

private lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  intro d hdd
  by_contra hnu
  have hlcm_ne : Nat.lcm a b ≠ 0 := 𝔟 ha.ne_zero hb.ne_zero
  have hd_ne0 : d ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_dvd_iff] at hdd
    exact hlcm_ne hdd
  have hd_ne1 : d ≠ 1 := fun h1 => hnu (by simp [h1])
  obtain ⟨p, hp_prime, hpd⟩ := 𝔮 hd_ne1
  have hpp : p * p ∣ Nat.lcm a b := dvd_trans (mul_dvd_mul hpd hpd) hdd
  by_cases hpa : p ∣ a
  · by_cases hpb : p ∣ b
    · rcases hpa with ⟨a', rfl⟩
      rcases hpb with ⟨b', rfl⟩
      have hpg : p ∣ Nat.gcd (p * a') (p * b') := 𝓲 (dvd_mul_right p a') (dvd_mul_right p b')
      have hmul : p * (p * p) ∣ Nat.gcd (p * a') (p * b') * Nat.lcm (p * a') (p * b') :=
        mul_dvd_mul hpg hpp
      rw [𝕝] at hmul
      have hmul' : p * p * p ∣ p * p * (a' * b') := by
        simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
      have hpab : p ∣ a' * b' :=
        (mul_dvd_mul_iff_left (mul_ne_zero hp_prime.ne_zero hp_prime.ne_zero)).mp hmul'
      rcases hp_prime.dvd_mul.mp hpab with ha' | hb'
      · exact hp_prime.ne_one (𝓆.mp (ha p (mul_dvd_mul_left p ha')))
      · exact hp_prime.ne_one (𝓆.mp (hb p (mul_dvd_mul_left p hb')))
    · have hcop : 𝒤 (p * p) b :=
        (hp_prime.coprime_iff_not_dvd.mpr hpb).mul_left (hp_prime.coprime_iff_not_dvd.mpr hpb)
      have hdiv : p * p ∣ a * b := dvd_trans hpp (𝓷 a b)
      have hdiv_a : p * p ∣ a := hcop.dvd_of_dvd_mul_right hdiv
      exact hp_prime.ne_one (𝓆.mp (ha p hdiv_a))
  · have hcop : 𝒤 (p * p) a :=
      (hp_prime.coprime_iff_not_dvd.mpr hpa).mul_left (hp_prime.coprime_iff_not_dvd.mpr hpa)
    have hdiv : p * p ∣ a * b := dvd_trans hpp (𝓷 a b)
    have hdiv_b : p * p ∣ b := hcop.dvd_of_dvd_mul_left hdiv
    exact hp_prime.ne_one (𝓆.mp (hb p hdiv_b))

private lemma squarefree_finset_lcm {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hf : ∀ i ∈ s, Squarefree (f i)) : Squarefree (s.lcm f) := by
  induction s using 𝓚 with
  | empty => simp
  | insert a t hat ih =>
    rw [𝖎]
    exact squarefree_lcm (hf a (𝓒 a t))
      (ih (fun i hi => hf i (𝓡 hi)))

private lemma squarefree_mul_of_coprime {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hcop : 𝒤 a b) : Squarefree (a * b) := by
  intro x hx
  have hga_sq : Nat.gcd x a * Nat.gcd x a ∣ a := by
    have h1 : Nat.gcd x a * Nat.gcd x a ∣ a * b :=
      dvd_trans (mul_dvd_mul (𝓅 x a) (𝓅 x a)) hx
    have hcop_ga_b : 𝒤 (Nat.gcd x a * Nat.gcd x a) b :=
      (hcop.coprime_dvd_left (𝓌 x a)).mul_left
        (hcop.coprime_dvd_left (𝓌 x a))
    exact hcop_ga_b.dvd_of_dvd_mul_right h1
  have hgb_sq : Nat.gcd x b * Nat.gcd x b ∣ b := by
    have h1 : Nat.gcd x b * Nat.gcd x b ∣ a * b :=
      dvd_trans (mul_dvd_mul (𝓅 x b) (𝓅 x b)) hx
    have hcop_gb_a : 𝒤 (Nat.gcd x b * Nat.gcd x b) a :=
      (hcop.symm.coprime_dvd_left (𝓌 x b)).mul_left
        (hcop.symm.coprime_dvd_left (𝓌 x b))
    exact hcop_gb_a.dvd_of_dvd_mul_left h1
  have hxa : 𝒤 x a := 𝓆.mp (ha _ hga_sq)
  have hxb : 𝒤 x b := 𝓆.mp (hb _ hgb_sq)
  have hxab : 𝒤 x (a * b) := hxa.mul_right hxb
  have hxdvd : x ∣ Nat.gcd x (a * b) := 𝓲 dvd_rfl (dvd_trans (dvd_mul_right x x) hx)
  rw [hxab.gcd_eq_one] at hxdvd
  exact 𝓆.mpr (𝔿.mp hxdvd)

private lemma gcd_mul_eq_left_of_dvd_of_coprime {e m d : ℕ}
    (hed : e ∣ d) (hdm : 𝒤 d m) :
    Nat.gcd (e * m) d = e := by
  apply 𝔁
  · have hcop : 𝒤 (Nat.gcd (e * m) d) m :=
      hdm.coprime_dvd_left (𝓌 (e * m) d)
    exact hcop.dvd_of_dvd_mul_right (𝓅 (e * m) d)
  · exact 𝓲 (dvd_mul_right e m) hed

private lemma lt_of_mem_primeFactors_of_coprime {W M n p : ℕ}
    (hW_primes : ∀ q : ℕ, q.Prime → q ≤ M → q ∣ W)
    (hcop : 𝒤 n W) (hp : p ∈ n.primeFactors) : M < p := by
  have hp_prime : p.Prime := (𝒠.mp hp).1
  have hp_dvd : p ∣ n := (𝒠.mp hp).2.1
  by_contra hle
  have hpW : p ∣ W := hW_primes p hp_prime (𝕛 hle)
  have h1 : p ∣ Nat.gcd n W := 𝓲 hp_dvd hpW
  rw [hcop.gcd_eq_one] at h1
  exact hp_prime.not_dvd_one h1

private lemma pow_card_primeFactors_le_self {k q : ℕ} (hq : Squarefree q)
    (hgt : ∀ p ∈ q.primeFactors, k < p) :
    k ^ q.primeFactors.card ≤ q := by
  calc
    k ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, k := (𝒻 k).symm
    _ ≤ ∏ p ∈ q.primeFactors, p := 𝔲 (fun p hp => (hgt p hp).le)
    _ = q := prod_primeFactors_eq_of_squarefree hq

/-! ## Section 2: Periodic interval counting & exact CRT root counting -/

private lemma card_Ioc_mod_bounds (N M x : ℕ) (hM : 0 < M) (hx : x < M) :
    N / M ≤ ((𝒣 0 N).filter (fun n => n % M = x)).card ∧
    ((𝒣 0 N).filter (fun n => n % M = x)).card ≤ N / M + 1 := by
  constructor
  · by_cases hx0 : x = 0
    · subst hx0
      have hinj : 𝓻 (fun k => (k + 1) * M) (𝒨 (N / M) : Set ℕ) := by
        intro k₁ _ k₂ _ h
        have h1 : k₁ + 1 = k₂ + 1 := 𝔥 hM h
        omega
      have hsub :
          (𝒨 (N / M)).image (fun k => (k + 1) * M) ⊆
            (𝒣 0 N).filter (fun n => n % M = 0) := by
        intro n hn
        rcases 𝒲.mp hn with ⟨k, hk, rfl⟩
        have hklt : k < N / M := 𝒭.mp hk
        have hle : (k + 1) * M ≤ N :=
          le_trans (𝓳 M (𝕔 hklt)) (𝔍 N M)
        refine 𝒝.mpr ⟨𝓂.mpr ⟨𝓱 (𝕥 k) hM, hle⟩, ?_⟩
        exact Nat.mul_mod_left (k + 1) M
      calc
        N / M = (𝒨 (N / M)).card := (𝔐 _).symm
        _ = ((𝒨 (N / M)).image (fun k => (k + 1) * M)).card :=
          (𝓹 hinj).symm
        _ ≤ ((𝒣 0 N).filter (fun n => n % M = 0)).card := 𝓍 hsub
    · have hxpos : 0 < x := 𝒷 hx0
      have hinj : 𝓻 (fun k => k * M + x) (𝒨 (N / M) : Set ℕ) := by
        intro k₁ _ k₂ _ h
        have h1 : k₁ * M = k₂ * M := 𝕃 h
        exact 𝔥 hM h1
      have hsub :
          (𝒨 (N / M)).image (fun k => k * M + x) ⊆
            (𝒣 0 N).filter (fun n => n % M = x) := by
        intro n hn
        rcases 𝒲.mp hn with ⟨k, hk, rfl⟩
        have hklt : k < N / M := 𝒭.mp hk
        have hlt : k * M + x < (k + 1) * M := by
          rw [Nat.succ_mul]
          omega
        have hle : k * M + x ≤ N :=
          le_trans (le_of_lt hlt)
            (le_trans (𝓳 M (𝕔 hklt)) (𝔍 N M))
        refine 𝒝.mpr ⟨𝓂.mpr ⟨by omega, hle⟩, ?_⟩
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, 𝔛 hx]
      calc
        N / M = (𝒨 (N / M)).card := (𝔐 _).symm
        _ = ((𝒨 (N / M)).image (fun k => k * M + x)).card :=
          (𝓹 hinj).symm
        _ ≤ ((𝒣 0 N).filter (fun n => n % M = x)).card := 𝓍 hsub
  · have hmaps :
        ∀ n ∈ (𝒣 0 N).filter (fun n => n % M = x),
          n / M ∈ 𝒨 (N / M + 1) := by
      intro n hn
      have hnN : n ≤ N := (𝓂.mp (𝒝.mp hn).1).2
      exact 𝒭.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnN))
    have hinj :
        𝓻 (fun n => n / M)
          (((𝒣 0 N).filter (fun n => n % M = x) : Finset ℕ) : Set ℕ) := by
      intro n₁ hn₁ n₂ hn₂ hdiv
      dsimp only at hdiv
      have h1 : n₁ % M = x := (𝒝.mp hn₁).2
      have h2 : n₂ % M = x := (𝒝.mp hn₂).2
      have heq1 := 𝓊 n₁ M
      have heq2 := 𝓊 n₂ M
      rw [h1] at heq1
      rw [h2] at heq2
      rw [← heq1, ← heq2, hdiv]
    calc
      ((𝒣 0 N).filter (fun n => n % M = x)).card
          ≤ (𝒨 (N / M + 1)).card := 𝖗 (fun n => n / M) hmaps hinj
      _ = N / M + 1 := 𝔐 _

private lemma card_Ioc_periodic_sub_le (N M : ℕ) (hM : 0 < M) (P : ℕ → Prop)
    [DecidablePred P] (hP : ∀ n, P n ↔ P (n % M)) :
    |((((𝒣 0 N).filter P).card : ℝ) -
      ((N : ℝ) / (M : ℝ)) * (((𝒨 M).filter P).card : ℝ))| ≤
      (((𝒨 M).filter P).card : ℝ) := by
  set R := (𝒨 M).filter P
  have hpart :
      (𝒣 0 N).filter P =
        R.biUnion (fun x => (𝒣 0 N).filter (fun n => n % M = x)) := by
    ext n
    simp only [R, 𝒝, 𝔺, 𝒭]
    constructor
    · intro ⟨hn, hPn⟩
      exact ⟨n % M, ⟨𝔣 n hM, (hP n).mp hPn⟩, hn, rfl⟩
    · rintro ⟨x, ⟨_, hPx⟩, hn, rfl⟩
      exact ⟨hn, (hP n).mpr hPx⟩
  have hdisj :
      𝕀 (R : Set ℕ)
        (fun x => (𝒣 0 N).filter (fun n => n % M = x)) := by
    intro x₁ _ x₂ _ hne
    dsimp only [𝕉]
    rw [𝓉]
    intro n hn₁ hn₂
    exact hne ((𝒝.mp hn₁).2.symm.trans (𝒝.mp hn₂).2)
  have hcard_eq :
      ((𝒣 0 N).filter P).card =
        ∑ x ∈ R, ((𝒣 0 N).filter (fun n => n % M = x)).card := by
    rw [hpart, 𝖜 hdisj]
  have hlow_nat : R.card * (N / M) ≤ ((𝒣 0 N).filter P).card := by
    rw [hcard_eq]
    calc
      R.card * (N / M) = ∑ _x ∈ R, (N / M) := by simp
      _ ≤ ∑ x ∈ R, ((𝒣 0 N).filter (fun n => n % M = x)).card := by
        apply 𝒶
        intro x hx
        exact (card_Ioc_mod_bounds N M x hM (𝒭.mp (𝒝.mp hx).1)).1
  have hhigh_nat : ((𝒣 0 N).filter P).card ≤ R.card * (N / M + 1) := by
    rw [hcard_eq]
    calc
      ∑ x ∈ R, ((𝒣 0 N).filter (fun n => n % M = x)).card
          ≤ ∑ _x ∈ R, (N / M + 1) := by
        apply 𝒶
        intro x hx
        exact (card_Ioc_mod_bounds N M x hM (𝒭.mp (𝒝.mp hx).1)).2
      _ = R.card * (N / M + 1) := by simp
  have hMposR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hdiv_le : ((N / M : ℕ) : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hMposR]
    exact_mod_cast 𝔍 N M
  have hdiv_ge : (N : ℝ) / (M : ℝ) - 1 ≤ ((N / M : ℕ) : ℝ) := by
    have hlt : N < M * (N / M + 1) := 𝕈 N hM
    have hltR : (N : ℝ) < (M : ℝ) * (((N / M : ℕ) : ℝ) + 1) := by exact_mod_cast hlt
    have hdiv_lt : (N : ℝ) / (M : ℝ) < ((N / M : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hMposR]
      linarith
    linarith
  have hlowR : (R.card : ℝ) * ((N / M : ℕ) : ℝ) ≤ (((𝒣 0 N).filter P).card : ℝ) := by
    exact_mod_cast hlow_nat
  have hhighR :
      (((𝒣 0 N).filter P).card : ℝ) ≤ (R.card : ℝ) * (((N / M : ℕ) : ℝ) + 1) := by
    exact_mod_cast hhigh_nat
  have hRnn : (0 : ℝ) ≤ (R.card : ℝ) := 𝒺 _
  rw [abs_le]
  constructor
  · have h1 : (R.card : ℝ) * ((N : ℝ) / (M : ℝ) - 1) ≤ (R.card : ℝ) * ((N / M : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hdiv_ge hRnn
    linarith
  · have h2 : (R.card : ℝ) * (((N / M : ℕ) : ℝ) + 1) ≤ (R.card : ℝ) * ((N : ℝ) / (M : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hRnn
    linarith

private lemma prod_shift_modeq {k : ℕ} (m : Fin k → ℕ) {a b q : ℕ} (h : a ≡ b [MOD q]) :
    (∏ i : Fin k, (a + m i)) ≡ (∏ i : Fin k, (b + m i)) [MOD q] := by
  classical
  have : ∀ s : Finset (Fin k),
      (∏ i ∈ s, (a + m i)) ≡ (∏ i ∈ s, (b + m i)) [MOD q] := by
    intro s
    induction s using 𝓚 with
    | empty => simp [𝕬]
    | insert i s his ih =>
      rw [𝓑 his, 𝓑 his]
      exact (h.add_right (m i)).mul ih
  exact this 𝒞

private lemma card_roots_mod_prime {k : ℕ} (m : Fin k → ℕ) (hinj : 𝓏 m)
    {p : ℕ} (hp : p.Prime) (hgt : 𝒞.sup m < p) :
    ((𝒨 p).filter (fun z : ℕ => p ∣ ∏ i : Fin k, (z + m i))).card = k := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hfilt_eq :
      (𝒨 p).filter (fun z : ℕ => p ∣ ∏ i : Fin k, (z + m i)) =
        𝒞.image (fun i : Fin k => (-(m i : ZMod p)).val) := by
    ext z
    simp only [𝒝, 𝒭, 𝒲, 𝒥, true_and]
    constructor
    · rintro ⟨hzp, hdvd⟩
      rw [hp.prime.dvd_finsetProd_iff] at hdvd
      rcases hdvd with ⟨i, _, hi⟩
      refine ⟨i, ?_⟩
      have hzero : ((z + m i : ℕ) : ZMod p) = 0 := (𝔩 (z + m i) p).mpr hi
      have hzeq : (z : ZMod p) = -(m i : ZMod p) := by
        rw [𝔄] at hzero
        exact eq_neg_of_add_eq_zero_left hzero
      rw [← hzeq, 𝓪 hzp]
    · rintro ⟨i, rfl⟩
      refine ⟨𝕤 _, ?_⟩
      rw [hp.prime.dvd_finsetProd_iff]
      refine ⟨i, 𝒥 i, ?_⟩
      rw [← 𝔩]
      rw [𝔄, 𝔴, neg_add_cancel]
  have himg_inj :
      𝓻 (fun i : Fin k => (-(m i : ZMod p)).val) ((𝒞 : Finset (Fin k)) : Set (Fin k)) := by
    intro i _ j _ hval
    have hneg : -(m i : ZMod p) = -(m j : ZMod p) := Ă p hval
    have hcast : (m i : ZMod p) = (m j : ZMod p) := neg_injective hneg
    have hmi_lt : m i < p := lt_of_le_of_lt (𝓯 (𝒥 i)) hgt
    have hmj_lt : m j < p := lt_of_le_of_lt (𝓯 (𝒥 j)) hgt
    have hmeq : m i = m j := by
      have h := congrArg ă hcast
      rwa [𝓪 hmi_lt, 𝓪 hmj_lt] at h
    exact hinj hmeq
  rw [hfilt_eq, 𝓹 himg_inj, 𝔖, 𝔓]

private lemma card_roots_crt_step {k : ℕ} (m : Fin k → ℕ) {W q' p : ℕ} (r : ZMod W)
    (hW : 0 < W) (hq' : 0 < q') (hp : p.Prime)
    (hcop_W : 𝒤 W p) (hcop_q' : 𝒤 q' p) :
    ((𝒨 (W * (p * q'))).filter (fun x : ℕ =>
      (x : ZMod W) = r ∧ p * q' ∣ ∏ i : Fin k, (x + m i))).card =
    ((𝒨 (W * q')).filter (fun y : ℕ =>
      (y : ZMod W) = r ∧ q' ∣ ∏ i : Fin k, (y + m i))).card *
    ((𝒨 p).filter (fun z : ℕ => p ∣ ∏ i : Fin k, (z + m i))).card := by
  set M := W * q'
  have hM_pos : 0 < M := 𝓱 hW hq'
  have hcop_Mp : 𝒤 M p := hcop_W.mul_left hcop_q'
  have hrange_eq : W * (p * q') = M * p := by ring
  rw [hrange_eq, ← 𝖕]
  apply 𝖛 (fun x _ => (x % M, x % p))
  · intro x hx
    rcases 𝒝.mp hx with ⟨_, hxr, hdiv⟩
    have hdiv_mod := 𝓊 x M
    have hzmod : ((x % M : ℕ) : ZMod W) = (x : ZMod W) := by
      have hcast : ((W * q' * (x / M) + x % M : ℕ) : ZMod W) = (x : ZMod W) := by
        simpa [M] using congrArg (𝕫 (R := ZMod W)) hdiv_mod
      rw [𝔄, 𝓫, 𝓫, 𝔔, zero_mul, zero_mul,
        zero_add] at hcast
      exact hcast
    have hmodeq_q' : x % M ≡ x [MOD q'] := by
      have h1 : q' ∣ M * (x / M) := dvd_mul_of_dvd_left (dvd_mul_left q' W) _
      have h2 : x % M + 0 ≡ x % M + M * (x / M) [MOD q'] := 𝓠 _ (𝓔.mpr h1).symm
      rw [add_zero, add_comm, hdiv_mod] at h2
      exact h2
    have hmodeq_p : x % p ≡ x [MOD p] := 𝕢 x p
    refine 𝒹.mpr ⟨𝒝.mpr ⟨𝒭.mpr (𝔣 x hM_pos), ?_, ?_⟩,
      𝒝.mpr ⟨𝒭.mpr (𝔣 x hp.pos), ?_⟩⟩
    · rw [hzmod, hxr]
    · exact (𝓨 (prod_shift_modeq m hmodeq_q') dvd_rfl).mpr
        (dvd_trans (dvd_mul_left q' p) hdiv)
    · exact (𝓨 (prod_shift_modeq m hmodeq_p) dvd_rfl).mpr
        (dvd_trans (dvd_mul_right p q') hdiv)
  · intro x₁ hx₁ x₂ hx₂ heq
    rcases Prod.mk.inj heq with ⟨hM_eq, hp_eq⟩
    have hx₁_lt : x₁ < M * p := 𝒭.mp (𝒝.mp hx₁).1
    have hx₂_lt : x₂ < M * p := 𝒭.mp (𝒝.mp hx₂).1
    have haux : ∀ a b, a < M * p → b < M * p → a % M = b % M → a % p = b % p → a ≤ b → a = b := by
      intro a b _ hb hM_ab hp_ab hab
      have hM_dvd : M ∣ b - a := by
        have h := (𝕍 hab).mp hM_ab
        exact h
      have hp_dvd : p ∣ b - a := by
        have h := (𝕍 hab).mp hp_ab
        exact h
      have hMp_dvd : M * p ∣ b - a := hcop_Mp.mul_dvd_of_dvd_of_dvd hM_dvd hp_dvd
      have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hMp_dvd (by omega)
      omega
    rcases le_total x₁ x₂ with hle | hle
    · exact haux x₁ x₂ hx₁_lt hx₂_lt hM_eq hp_eq hle
    · exact (haux x₂ x₁ hx₂_lt hx₁_lt hM_eq.symm hp_eq.symm hle).symm
  · intro yz hyz
    rcases 𝒹.mp hyz with ⟨hy, hz⟩
    rcases 𝒝.mp hy with ⟨hy_lt, hyr, hy_div⟩
    rcases 𝒝.mp hz with ⟨hz_lt, hz_div⟩
    have hyM : yz.1 < M := 𝒭.mp hy_lt
    have hzp : yz.2 < p := 𝒭.mp hz_lt
    let cr := Nat.chineseRemainder hcop_Mp yz.1 yz.2
    set x := cr.1 % (M * p)
    have hx_lt : x < M * p := 𝔣 _ (𝓱 hM_pos hp.pos)
    have hx_mod_M : x % M = yz.1 := by
      have h1 : x ≡ cr.1 [MOD M] := by
        have hdiv := 𝓊 cr.1 (M * p)
        have hd : M ∣ M * p * (cr.1 / (M * p)) := dvd_mul_of_dvd_left (dvd_mul_right M p) _
        have h2 : x + 0 ≡ x + M * p * (cr.1 / (M * p)) [MOD M] := 𝓠 _ (𝓔.mpr hd).symm
        rw [add_zero, add_comm, hdiv] at h2
        exact h2
      have h2 : x ≡ yz.1 [MOD M] := h1.trans cr.2.1
      simpa [𝓐, 𝔛 hyM] using h2
    have hx_mod_p : x % p = yz.2 := by
      have h1 : x ≡ cr.1 [MOD p] := by
        have hdiv := 𝓊 cr.1 (M * p)
        have hd : p ∣ M * p * (cr.1 / (M * p)) := dvd_mul_of_dvd_left (dvd_mul_left p M) _
        have h2 : x + 0 ≡ x + M * p * (cr.1 / (M * p)) [MOD p] := 𝓠 _ (𝓔.mpr hd).symm
        rw [add_zero, add_comm, hdiv] at h2
        exact h2
      have h2 : x ≡ yz.2 [MOD p] := h1.trans cr.2.2
      simpa [𝓐, 𝔛 hzp] using h2
    refine ⟨x, 𝒝.mpr ⟨𝒭.mpr hx_lt, ?_, ?_⟩, Prod.ext hx_mod_M hx_mod_p⟩
    · have hdiv_mod := 𝓊 x M
      have hcast : ((W * q' * (x / M) + x % M : ℕ) : ZMod W) = (x : ZMod W) := by
        simpa [M] using congrArg (𝕫 (R := ZMod W)) hdiv_mod
      rw [𝔄, 𝓫, 𝓫, 𝔔, zero_mul, zero_mul,
        zero_add, hx_mod_M, hyr] at hcast
      exact hcast.symm
    · have hmodeq_q' : yz.1 ≡ x [MOD q'] := by
        rw [← hx_mod_M]
        have hdiv_mod := 𝓊 x M
        have h1 : q' ∣ M * (x / M) := dvd_mul_of_dvd_left (dvd_mul_left q' W) _
        have h2 : x % M + 0 ≡ x % M + M * (x / M) [MOD q'] := 𝓠 _ (𝓔.mpr h1).symm
        rw [add_zero, add_comm, hdiv_mod] at h2
        exact h2
      have hmodeq_p : yz.2 ≡ x [MOD p] := by
        rw [← hx_mod_p]
        exact 𝕢 x p
      have hq'_dvd : q' ∣ ∏ i : Fin k, (x + m i) :=
        (𝓨 (prod_shift_modeq m hmodeq_q') dvd_rfl).mp hy_div
      have hp_dvd : p ∣ ∏ i : Fin k, (x + m i) :=
        (𝓨 (prod_shift_modeq m hmodeq_p) dvd_rfl).mp hz_div
      exact hcop_q'.symm.mul_dvd_of_dvd_of_dvd hp_dvd hq'_dvd

private lemma card_roots_eq_pow_card_primeFactors {k : ℕ} (m : Fin k → ℕ)
    (hinj : 𝓏 m) {W : ℕ} (hW : 0 < W)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ k + 𝒞.sup m → p ∣ W)
    (r : ZMod W) {q : ℕ} (hq_sqf : Squarefree q) (hq_cop : 𝒤 q W) :
    ((𝒨 (W * q)).filter (fun x : ℕ =>
      (x : ZMod W) = r ∧ q ∣ ∏ i : Fin k, (x + m i))).card = k ^ q.primeFactors.card := by
  have hprod : ∏ p ∈ q.primeFactors, p = q := prod_primeFactors_eq_of_squarefree hq_sqf
  suffices h : ∀ t : Finset ℕ, (∀ p ∈ t, p.Prime ∧ ¬ (p ∣ W)) →
      ((𝒨 (W * ∏ p ∈ t, p)).filter (fun x : ℕ =>
        (x : ZMod W) = r ∧ (∏ p ∈ t, p) ∣ ∏ i : Fin k, (x + m i))).card = k ^ t.card by
    have ht : ∀ p ∈ q.primeFactors, p.Prime ∧ ¬ (p ∣ W) := by
      intro p hp
      refine ⟨(𝒠.mp hp).1, ?_⟩
      intro hpW
      have h1 : p ∣ Nat.gcd q W := 𝓲 (𝒠.mp hp).2.1 hpW
      rw [hq_cop.gcd_eq_one] at h1
      exact (𝒠.mp hp).1.not_dvd_one h1
    simpa [hprod] using h q.primeFactors ht
  intro t ht
  classical
  induction t using 𝓚 with
  | empty =>
    have : NeZero W := ⟨hW.ne'⟩
    simp only [𝔏, mul_one, one_dvd, and_true, 𝔑, pow_zero]
    have hfilt : (𝒨 W).filter (fun x : ℕ => (x : ZMod W) = r) = {r.val} := by
      ext x
      simp only [𝒝, 𝒭, 𝓘]
      constructor
      · rintro ⟨hxW, hxr⟩
        rw [← hxr, 𝓪 hxW]
      · rintro rfl
        exact ⟨𝕤 r, 𝔴 r⟩
    rw [hfilt, 𝖓]
  | insert p s hps ih =>
    have hp : p.Prime := (ht p (𝓒 p s)).1
    have hp_notW : ¬ (p ∣ W) := (ht p (𝓒 p s)).2
    have hs : ∀ q ∈ s, q.Prime ∧ ¬ (q ∣ W) := fun q hq => ht q (𝓡 hq)
    set q' := ∏ q ∈ s, q
    have hq'_pos : 0 < q' := 𝔂 (fun q hq => (hs q hq).1.pos)
    have hcop_W : 𝒤 W p := (hp.coprime_iff_not_dvd.mpr hp_notW).symm
    have hcop_q' : 𝒤 q' p := by
      refine 𝔝 fun q hq => ?_
      have hqp : p ≠ q := fun heq => hps (heq ▸ hq)
      exact ((hp.coprime_iff_not_dvd.mpr (fun hdvd =>
        hqp (((hs q hq).1.dvd_iff_eq hp.ne_one).mp hdvd).symm))).symm
    have hp_gt : 𝒞.sup m < p := by
      by_contra hle
      have hle' : p ≤ k + 𝒞.sup m := by omega
      exact hp_notW (hW_primes p hp hle')
    rw [𝓑 hps, 𝖘 hps, pow_succ]
    rw [card_roots_crt_step m r hW hq'_pos hp hcop_W hcop_q']
    rw [ih hs, card_roots_mod_prime m hinj hp hp_gt]

/-! ## Section 3: General k-dimensional Selberg diagonalization & weight boundedness -/

private noncomputable def selbergF (k n : ℕ) : ℝ :=
  (n : ℝ) / (k : ℝ) ^ n.primeFactors.card

private noncomputable def selbergH (k n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, ((p : ℝ) - (k : ℝ)) / (k : ℝ)

private noncomputable def selbergG (k n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors, (k : ℝ) / ((p : ℝ) - (k : ℝ))

private lemma inv_selbergH_eq (k n : ℕ) :
    (selbergH k n)⁻¹ = selbergG k n := by
  unfold selbergH selbergG
  rw [← 𝖇]
  apply 𝓖 rfl
  intro p _
  rw [inv_div]

private lemma selbergG_mul_of_coprime {k a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : 𝒤 a b) :
    selbergG k (a * b) = selbergG k a * selbergG k b := by
  unfold selbergG
  rw [𝔈 ha hb]
  apply 𝔎
  refine 𝓉.mpr ?_
  intro p hpa hpb
  have hp_prime : p.Prime := (𝒠.mp hpa).1
  have hdvd : p ∣ Nat.gcd a b := 𝓲 (𝒠.mp hpa).2.1 (𝒠.mp hpb).2.1
  rw [hcop.gcd_eq_one] at hdvd
  exact hp_prime.ne_one (𝔿.mp hdvd)

private lemma lcm_density_eq {k a b : ℕ} (hk : 1 ≤ k) (ha : a ≠ 0) (hb : b ≠ 0) :
    (k : ℝ) ^ (Nat.lcm a b).primeFactors.card / ((Nat.lcm a b : ℕ) : ℝ) =
      selbergF k (Nat.gcd a b) / (selbergF k a * selbergF k b) := by
  unfold selbergF
  have hk_ne : (k : ℝ) ≠ 0 := 𝓜.mpr (by omega)
  have haR : (a : ℝ) ≠ 0 := 𝓜.mpr ha
  have hbR : (b : ℝ) ≠ 0 := 𝓜.mpr hb
  have hlcm_ne : (Nat.lcm a b : ℝ) ≠ 0 := 𝓜.mpr (𝔟 ha hb)
  have hmul_nat : (Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ) = (a : ℝ) * (b : ℝ) := by
    exact_mod_cast 𝕝 a b
  have hcard :
      (Nat.lcm a b).primeFactors.card + (Nat.gcd a b).primeFactors.card =
        a.primeFactors.card + b.primeFactors.card := by
    rw [primeFactors_lcm ha hb, primeFactors_gcd ha hb]
    exact 𝖒 a.primeFactors b.primeFactors
  have hpow :
      (k : ℝ) ^ (Nat.lcm a b).primeFactors.card * (k : ℝ) ^ (Nat.gcd a b).primeFactors.card =
        (k : ℝ) ^ a.primeFactors.card * (k : ℝ) ^ b.primeFactors.card := by
    rw [← pow_add, ← pow_add, hcard]
  have hka : (k : ℝ) ^ a.primeFactors.card ≠ 0 := pow_ne_zero _ hk_ne
  have hkb : (k : ℝ) ^ b.primeFactors.card ≠ 0 := pow_ne_zero _ hk_ne
  have hkg : (k : ℝ) ^ (Nat.gcd a b).primeFactors.card ≠ 0 := pow_ne_zero _ hk_ne
  field_simp
  calc
    (k : ℝ) ^ (Nat.lcm a b).primeFactors.card *
        (k : ℝ) ^ (Nat.gcd a b).primeFactors.card * (a : ℝ) * (b : ℝ)
      = ((k : ℝ) ^ (Nat.lcm a b).primeFactors.card *
          (k : ℝ) ^ (Nat.gcd a b).primeFactors.card) * ((a : ℝ) * (b : ℝ)) := by ring
    _ = ((k : ℝ) ^ a.primeFactors.card * (k : ℝ) ^ b.primeFactors.card) *
          ((Nat.gcd a b : ℝ) * (Nat.lcm a b : ℝ)) := by rw [hpow, hmul_nat]
    _ = (Nat.lcm a b : ℝ) * (Nat.gcd a b : ℝ) *
          (k : ℝ) ^ a.primeFactors.card * (k : ℝ) ^ b.primeFactors.card := by ring

private lemma f_eq_sum_divisors_h {k n : ℕ} (hk : 1 ≤ k) (hn : Squarefree n) :
    selbergF k n = ∑ d ∈ n.divisors, selbergH k d := by
  unfold selbergF selbergH
  have hk_ne : (k : ℝ) ≠ 0 := 𝓜.mpr (by omega)
  have hprod_nat : ∏ p ∈ n.primeFactors, p = n := prod_primeFactors_eq_of_squarefree hn
  have hprod_real : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← hprod_nat]
    push_cast
    rfl
  have hkpow : (k : ℝ) ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, (k : ℝ) := by
    rw [𝒻]
  have hstep1 :
      (n : ℝ) / (k : ℝ) ^ n.primeFactors.card =
        ∏ p ∈ n.primeFactors, (1 + ((p : ℝ) - (k : ℝ)) / (k : ℝ)) := by
    rw [hprod_real, hkpow, ← 𝓿]
    apply 𝓖 rfl
    intro p _
    field_simp [hk_ne]
    ring
  rw [hstep1, 𝓴]
  apply 𝔆 (fun t _ => ∏ p ∈ t, p)
  · intro t ht
    have hsub : t ⊆ n.primeFactors := 𝒩.mp ht
    have hdvd : (∏ p ∈ t, p) ∣ ∏ p ∈ n.primeFactors, p := 𝓮 t n.primeFactors id hsub
    rw [hprod_nat] at hdvd
    exact 𝒳.mpr ⟨hdvd, hn.ne_zero⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : ∀ p ∈ t₁, p.Prime := fun p hp =>
      (𝒠.mp (𝒩.mp ht₁ hp)).1
    have h2 : ∀ p ∈ t₂, p.Prime := fun p hp =>
      (𝒠.mp (𝒩.mp ht₂ hp)).1
    have := congrArg 𝔚 heq
    rwa [primeFactors_prod_of_primes h1, primeFactors_prod_of_primes h2] at this
  · intro d hd
    have hdn : d ∣ n := (𝒳.mp hd).1
    have hd_sqf : Squarefree d := hn.squarefree_of_dvd hdn
    refine ⟨d.primeFactors, ?_, prod_primeFactors_eq_of_squarefree hd_sqf⟩
    rw [𝒩]
    intro p hp
    exact 𝒠.mpr ⟨(𝒠.mp hp).1,
      dvd_trans (𝒠.mp hp).2.1 hdn, hn.ne_zero⟩
  · intro t ht
    have ht_prime : ∀ p ∈ t, p.Prime := fun p hp =>
      (𝒠.mp (𝒩.mp ht hp)).1
    rw [primeFactors_prod_of_primes ht_prime]

private lemma f_mul_selbergG_eq_sum_divisors {k d : ℕ} (hk : 1 ≤ k) (hd_sqf : Squarefree d)
    (hgt : ∀ p ∈ d.primeFactors, k < p) :
    selbergF k d * selbergG k d = ∑ e ∈ d.divisors, selbergG k e := by
  unfold selbergF selbergG
  have hk_ne : (k : ℝ) ≠ 0 := 𝓜.mpr (by omega)
  have hprod_nat : ∏ p ∈ d.primeFactors, p = d := prod_primeFactors_eq_of_squarefree hd_sqf
  have hprod_real : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    conv_lhs => rw [← hprod_nat]
    push_cast
    rfl
  have hkpow : (k : ℝ) ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, (k : ℝ) := by
    rw [𝒻]
  have hstep :
      ((d : ℝ) / (k : ℝ) ^ d.primeFactors.card) *
          (∏ p ∈ d.primeFactors, (k : ℝ) / ((p : ℝ) - (k : ℝ))) =
        ∏ p ∈ d.primeFactors, (1 + (k : ℝ) / ((p : ℝ) - (k : ℝ))) := by
    rw [hprod_real, hkpow, ← 𝓿, ← 𝔦]
    apply 𝓖 rfl
    intro p hp
    have hpk : (k : ℝ) < (p : ℝ) := by exact_mod_cast hgt p hp
    have hne : (p : ℝ) - (k : ℝ) ≠ 0 := by linarith
    field_simp [hk_ne, hne]
    ring
  rw [hstep, 𝓴]
  apply 𝔆 (fun t _ => ∏ p ∈ t, p)
  · intro t ht
    have hsub : t ⊆ d.primeFactors := 𝒩.mp ht
    have hdvd : (∏ p ∈ t, p) ∣ ∏ p ∈ d.primeFactors, p := 𝓮 t d.primeFactors id hsub
    rw [hprod_nat] at hdvd
    exact 𝒳.mpr ⟨hdvd, hd_sqf.ne_zero⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    have h1 : ∀ p ∈ t₁, p.Prime := fun p hp =>
      (𝒠.mp (𝒩.mp ht₁ hp)).1
    have h2 : ∀ p ∈ t₂, p.Prime := fun p hp =>
      (𝒠.mp (𝒩.mp ht₂ hp)).1
    have := congrArg 𝔚 heq
    rwa [primeFactors_prod_of_primes h1, primeFactors_prod_of_primes h2] at this
  · intro e he
    have hed : e ∣ d := (𝒳.mp he).1
    have he_sqf : Squarefree e := hd_sqf.squarefree_of_dvd hed
    refine ⟨e.primeFactors, ?_, prod_primeFactors_eq_of_squarefree he_sqf⟩
    rw [𝒩]
    intro p hp
    exact 𝒠.mpr ⟨(𝒠.mp hp).1,
      dvd_trans (𝒠.mp hp).2.1 hed, hd_sqf.ne_zero⟩
  · intro t ht
    have ht_prime : ∀ p ∈ t, p.Prime := fun p hp =>
      (𝒠.mp (𝒩.mp ht hp)).1
    rw [primeFactors_prod_of_primes ht_prime]

private lemma sum_powerset_neg_one_pow (s : Finset ℕ) :
    ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = if s = ∅ then 1 else 0 := by
  have h1 : ∑ t ∈ s.powerset, (-1 : ℝ) ^ t.card = ∑ t ∈ s.powerset, ∏ _p ∈ t, (-1 : ℝ) := by
    apply 𝒢 rfl
    intro t _
    rw [𝒻]
  rw [h1, ← 𝓴]
  have h0 : ∏ _p ∈ s, (1 + (-1 : ℝ)) = (0 : ℝ) ^ s.card := by
    simp [𝒻]
  rw [h0]
  by_cases hs : s = ∅
  · simp [hs]
  · have hpos : s.card ≠ 0 := 𝖖.mpr (𝓓.mpr hs)
    simp [hs, zero_pow hpos]

private lemma sum_divisors_between_neg_one_pow {j m : ℕ} (hm : Squarefree m) (hjm : j ∣ m) :
    ∑ d ∈ m.divisors.filter (fun d => j ∣ d), (-1 : ℝ) ^ d.primeFactors.card =
      if j = m then (-1 : ℝ) ^ j.primeFactors.card else 0 := by
  have hj_sqf : Squarefree j := hm.squarefree_of_dvd hjm
  have hj_ne : j ≠ 0 := hj_sqf.ne_zero
  have hm_ne : m ≠ 0 := hm.ne_zero
  have hsub_jm : j.primeFactors ⊆ m.primeFactors := by
    intro p hp
    exact 𝒠.mpr ⟨(𝒠.mp hp).1,
      dvd_trans (𝒠.mp hp).2.1 hjm, hm_ne⟩
  have hbij :
      ∑ d ∈ m.divisors.filter (fun d => j ∣ d), (-1 : ℝ) ^ d.primeFactors.card =
        ∑ t ∈ (m.primeFactors \ j.primeFactors).powerset,
          (-1 : ℝ) ^ j.primeFactors.card * (-1 : ℝ) ^ t.card := by
    symm
    apply 𝔆 (fun t _ => j * ∏ p ∈ t, p)
    · intro t ht
      have ht_sub : t ⊆ m.primeFactors \ j.primeFactors := 𝒩.mp ht
      have hdisj : Disjoint j.primeFactors t :=
        𝓉.mpr (fun p hpj hpt => (𝒴.mp (ht_sub hpt)).2 hpj)
      have hunion_sub : j.primeFactors ∪ t ⊆ m.primeFactors := 𝕹 hsub_jm (fun p hp => (𝒴.mp (ht_sub hp)).1)
      have hprod_eq : j * ∏ p ∈ t, p = ∏ p ∈ j.primeFactors ∪ t, p := by
        rw [𝔎 hdisj, prod_primeFactors_eq_of_squarefree hj_sqf]
      have hdvd_m : j * ∏ p ∈ t, p ∣ m := by
        rw [hprod_eq, ← prod_primeFactors_eq_of_squarefree hm]
        exact 𝓮 _ _ id hunion_sub
      exact 𝒝.mpr ⟨𝒳.mpr ⟨hdvd_m, hm_ne⟩, dvd_mul_right j _⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have ht₁_sub : t₁ ⊆ m.primeFactors \ j.primeFactors := 𝒩.mp ht₁
      have ht₂_sub : t₂ ⊆ m.primeFactors \ j.primeFactors := 𝒩.mp ht₂
      have h1 : ∀ p ∈ t₁, p.Prime := fun p hp =>
        (𝒠.mp (𝒴.mp (ht₁_sub hp)).1).1
      have h2 : ∀ p ∈ t₂, p.Prime := fun p hp =>
        (𝒠.mp (𝒴.mp (ht₂_sub hp)).1).1
      have hmul : ∏ p ∈ t₁, p = ∏ p ∈ t₂, p := 𝓁 (𝒷 hj_ne) heq
      have := congrArg 𝔚 hmul
      rwa [primeFactors_prod_of_primes h1, primeFactors_prod_of_primes h2] at this
    · intro d hd
      have hd_div : d ∣ m := (𝒳.mp (𝒝.mp hd).1).1
      have hjd : j ∣ d := (𝒝.mp hd).2
      have hd_sqf : Squarefree d := hm.squarefree_of_dvd hd_div
      have hsub_jd : j.primeFactors ⊆ d.primeFactors := by
        intro p hp
        exact 𝒠.mpr ⟨(𝒠.mp hp).1,
          dvd_trans (𝒠.mp hp).2.1 hjd, hd_sqf.ne_zero⟩
      have hsub_dm : d.primeFactors ⊆ m.primeFactors := by
        intro p hp
        exact 𝒠.mpr ⟨(𝒠.mp hp).1,
          dvd_trans (𝒠.mp hp).2.1 hd_div, hm_ne⟩
      refine ⟨d.primeFactors \ j.primeFactors, ?_, ?_⟩
      · rw [𝒩]
        intro p hp
        exact 𝒴.mpr ⟨hsub_dm (𝒴.mp hp).1, (𝒴.mp hp).2⟩
      · have hdisj : Disjoint j.primeFactors (d.primeFactors \ j.primeFactors) := 𝖑
        have hunion : j.primeFactors ∪ (d.primeFactors \ j.primeFactors) = d.primeFactors := 𝕺 hsub_jd
        calc
          j * ∏ p ∈ d.primeFactors \ j.primeFactors, p
            = (∏ p ∈ j.primeFactors, p) * ∏ p ∈ d.primeFactors \ j.primeFactors, p := by
                rw [prod_primeFactors_eq_of_squarefree hj_sqf]
          _ = ∏ p ∈ j.primeFactors ∪ (d.primeFactors \ j.primeFactors), p := by
                rw [← 𝔎 hdisj]
          _ = ∏ p ∈ d.primeFactors, p := by rw [hunion]
          _ = d := prod_primeFactors_eq_of_squarefree hd_sqf
    · intro t ht
      have ht_sub : t ⊆ m.primeFactors \ j.primeFactors := 𝒩.mp ht
      have ht_prime : ∀ p ∈ t, p.Prime := fun p hp =>
        (𝒠.mp (𝒴.mp (ht_sub hp)).1).1
      have hprod_ne : (∏ p ∈ t, p) ≠ 0 :=
        𝓎.mpr (fun p hp => (ht_prime p hp).ne_zero)
      have hdisj : Disjoint j.primeFactors t :=
        𝓉.mpr (fun p hpj hpt => (𝒴.mp (ht_sub hpt)).2 hpj)
      rw [𝔈 hj_ne hprod_ne, primeFactors_prod_of_primes ht_prime, 𝔗 hdisj, pow_add]
  rw [hbij, ← 𝒵, sum_powerset_neg_one_pow]
  have hsdiff_iff : m.primeFactors \ j.primeFactors = ∅ ↔ j = m := by
    constructor
    · intro hempty
      have hsub_mj : m.primeFactors ⊆ j.primeFactors := 𝖄.mp hempty
      have heq_pf : j.primeFactors = m.primeFactors := Finset.Subset.antisymm hsub_jm hsub_mj
      rw [← prod_primeFactors_eq_of_squarefree hj_sqf, ← prod_primeFactors_eq_of_squarefree hm, heq_pf]
    · intro heq
      subst heq
      simp
  by_cases h : j = m
  · rw [if_pos (hsdiff_iff.mpr h), if_pos h, mul_one]
  · rw [if_neg (fun hs => h (hsdiff_iff.mp hs)), if_neg h, mul_zero]

private lemma selberg_weight_boundedness {k W z d : ℕ} (hk : 1 ≤ k)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ W)
    (hd : d ∈ (𝒪 1 z).filter (fun n => Squarefree n ∧ 𝒤 n W)) :
    selbergF k d *
      (∑ n ∈ ((𝒪 1 z).filter (fun n => Squarefree n ∧ 𝒤 n W)).filter (fun n => d ∣ n),
        selbergG k n) ≤
      ∑ n ∈ (𝒪 1 z).filter (fun n => Squarefree n ∧ 𝒤 n W),
        selbergG k n := by
  have hd_icc : 1 ≤ d ∧ d ≤ z := 𝒦.mp (𝒝.mp hd).1
  have hd_pos : 0 < d := hd_icc.1
  have hd_sqf : Squarefree d := (𝒝.mp hd).2.1
  have hd_cop : 𝒤 d W := (𝒝.mp hd).2.2
  set S : Finset ℕ := (𝒪 1 z).filter (fun n => Squarefree n ∧ 𝒤 n W)
  set Sd : Finset ℕ := S.filter (fun n => d ∣ n)
  set M : Finset ℕ :=
    (𝒪 1 (z / d)).filter (fun m => Squarefree m ∧ 𝒤 m W ∧ 𝒤 d m)
  have hSd_eq : ∑ n ∈ Sd, selbergG k n = selbergG k d * ∑ m ∈ M, selbergG k m := by
    rw [𝒵]
    symm
    apply 𝔆 (fun m _ => d * m)
    · intro m hm
      have hm_icc := 𝒦.mp (𝒝.mp hm).1
      have hm_rest := (𝒝.mp hm).2
      refine 𝒝.mpr ⟨𝒝.mpr ⟨𝒦.mpr ⟨?_, ?_⟩, ?_, ?_⟩,
        dvd_mul_right d m⟩
      · exact 𝓱 hd_icc.1 hm_icc.1
      · exact le_trans (𝓣 d hm_icc.2) (𝔤 z d)
      · exact squarefree_mul_of_coprime hd_sqf hm_rest.1 hm_rest.2.2
      · exact hd_cop.mul_left hm_rest.2.1
    · intro m₁ _ m₂ _ heq
      exact 𝓁 hd_pos heq
    · intro n hn
      have hnS := (𝒝.mp hn).1
      have hn_icc := 𝒦.mp (𝒝.mp hnS).1
      have hn_rest := (𝒝.mp hnS).2
      obtain ⟨m, rfl⟩ := (𝒝.mp hn).2
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        omega
      have hm_le : m ≤ z / d :=
        (𝔸 hd_pos).mpr (by simpa [mul_comm] using hn_icc.2)
      have hm_sqf : Squarefree m := hn_rest.1.squarefree_of_dvd (dvd_mul_left m d)
      have hm_cop : 𝒤 m W := hn_rest.2.coprime_dvd_left (dvd_mul_left m d)
      have hdm : 𝒤 d m := by
        have hsq : Nat.gcd d m * Nat.gcd d m ∣ d * m :=
          mul_dvd_mul (𝓅 d m) (𝓌 d m)
        exact 𝓆.mp (hn_rest.1 _ hsq)
      exact ⟨m, 𝒝.mpr ⟨𝒦.mpr ⟨hm_pos, hm_le⟩, hm_sqf, hm_cop, hdm⟩, rfl⟩
    · intro m hm
      have hm_pos : 0 < m := (𝒦.mp (𝒝.mp hm).1).1
      have hdm : 𝒤 d m := (𝒝.mp hm).2.2.2
      exact (selbergG_mul_of_coprime hd_pos.ne' hm_pos.ne' hdm).symm
  have hd_gt : ∀ p ∈ d.primeFactors, k < p := fun p hp =>
    lt_of_mem_primeFactors_of_coprime hW_primes hd_cop hp
  have hprod_eq :
      selbergF k d * (∑ n ∈ Sd, selbergG k n) =
        ∑ p ∈ d.divisors ×ˢ M, selbergG k (p.1 * p.2) := by
    rw [hSd_eq, ← mul_assoc, f_mul_selbergG_eq_sum_divisors hk hd_sqf hd_gt, 𝔉, ← 𝔵]
    apply 𝒢 rfl
    intro p hp
    have he_div : p.1 ∣ d := (𝒳.mp (𝒹.mp hp).1).1
    have he_ne : p.1 ≠ 0 := fun h0 => by
      rw [h0, zero_dvd_iff] at he_div
      exact hd_pos.ne' he_div
    have hm_mem := (𝒹.mp hp).2
    have hm_pos : 0 < p.2 := (𝒦.mp (𝒝.mp hm_mem).1).1
    have hdm : 𝒤 d p.2 := (𝒝.mp hm_mem).2.2.2
    exact (selbergG_mul_of_coprime he_ne hm_pos.ne' (hdm.coprime_dvd_left he_div)).symm
  rw [hprod_eq]
  set I : Finset ℕ := (d.divisors ×ˢ M).image (fun p => p.1 * p.2)
  have hI_sum : ∑ p ∈ d.divisors ×ˢ M, selbergG k (p.1 * p.2) = ∑ n ∈ I, selbergG k n := by
    symm
    apply 𝓭
    intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    have he₁_div : p₁.1 ∣ d := (𝒳.mp (𝒹.mp hp₁).1).1
    have he₂_div : p₂.1 ∣ d := (𝒳.mp (𝒹.mp hp₂).1).1
    have hdm₁ : 𝒤 d p₁.2 := (𝒝.mp (𝒹.mp hp₁).2).2.2.2
    have hdm₂ : 𝒤 d p₂.2 := (𝒝.mp (𝒹.mp hp₂).2).2.2.2
    have h1 : p₁.1 = p₂.1 := by
      have hg1 := gcd_mul_eq_left_of_dvd_of_coprime he₁_div hdm₁
      have hg2 := gcd_mul_eq_left_of_dvd_of_coprime he₂_div hdm₂
      rw [← hg1, heq, hg2]
    have he₁_pos : 0 < p₁.1 := 𝒷 fun h0 => by
      rw [h0, zero_dvd_iff] at he₁_div
      exact hd_pos.ne' he₁_div
    have h2 : p₁.2 = p₂.2 := by
      rw [h1] at heq
      exact 𝓁 (h1 ▸ he₁_pos) heq
    exact Prod.ext h1 h2
  rw [hI_sum]
  apply 𝒬
  · intro n hn
    obtain ⟨⟨e, m⟩, hmem, rfl⟩ := 𝒲.mp hn
    have he_div : e ∣ d := (𝒳.mp (𝒹.mp hmem).1).1
    have he_pos : 1 ≤ e := 𝒷 fun h0 => by
      rw [h0, zero_dvd_iff] at he_div
      exact hd_pos.ne' he_div
    have he_le : e ≤ d := 𝓦 hd_pos he_div
    have hm_mem := (𝒹.mp hmem).2
    have hm_icc := 𝒦.mp (𝒝.mp hm_mem).1
    have hm_rest := (𝒝.mp hm_mem).2
    refine 𝒝.mpr ⟨𝒦.mpr ⟨?_, ?_⟩, ?_, ?_⟩
    · exact 𝓱 he_pos hm_icc.1
    · exact le_trans (𝓬 he_le hm_icc.2) (𝔤 z d)
    · exact squarefree_mul_of_coprime (hd_sqf.squarefree_of_dvd he_div) hm_rest.1
        (hm_rest.2.2.coprime_dvd_left he_div)
    · exact (hd_cop.coprime_dvd_left he_div).mul_left hm_rest.2.1
  · intro n hn _
    unfold selbergG
    apply 𝔋
    intro p hp
    have hpk : (k : ℝ) < (p : ℝ) := by
      exact_mod_cast lt_of_mem_primeFactors_of_coprime hW_primes (𝒝.mp hn).2.2 hp
    exact div_nonneg (𝒺 k) (by linarith)

private lemma selberg_optimal_weights {k W z : ℕ} (hk : 1 ≤ k) (hz1 : 1 ≤ z)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ W) :
    let S := (𝒪 1 z).filter (fun n => Squarefree n ∧ 𝒤 n W)
    let G := ∑ n ∈ S, selbergG k n
    0 < G ∧ ∃ lam : ℕ → ℝ, lam 1 = 1 ∧ (∀ d, |lam d| ≤ 1) ∧
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        lam d₁ * lam d₂ *
          ((k : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) = 1 / G := by
  intro S G
  have h1_mem : 1 ∈ S :=
    𝒝.mpr ⟨𝒦.mpr ⟨le_rfl, hz1⟩, squarefree_one, 𝕂 _⟩
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hh_pos : ∀ n ∈ S, 0 < selbergH k n := fun n hn => by
    unfold selbergH
    apply 𝔂
    intro p hp
    have hpk : (k : ℝ) < (p : ℝ) := by
      exact_mod_cast lt_of_mem_primeFactors_of_coprime hW_primes (𝒝.mp hn).2.2 hp
    exact div_pos (by linarith) hk_posR
  have hg_pos : ∀ n ∈ S, 0 < selbergG k n := fun n hn => by
    rw [← inv_selbergH_eq]
    exact inv_pos.mpr (hh_pos n hn)
  have hG_pos : 0 < G := by
    have hterm : selbergG k 1 ≤ G := 𝔱 (fun n hn => (hg_pos n hn).le) h1_mem
    linarith [hg_pos 1 h1_mem]
  have hf_pos : ∀ d ∈ S, 0 < selbergF k d := fun d hd => by
    unfold selbergF
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      exact_mod_cast (𝒦.mp (𝒝.mp hd).1).1
    exact div_pos hd_pos (pow_pos hk_posR _)
  let lam : ℕ → ℝ := fun d =>
    if d ∈ S then
      ((-1 : ℝ) ^ d.primeFactors.card) * selbergF k d *
        (∑ m ∈ S.filter (fun m => d ∣ m), selbergG k m) / G
    else 0
  refine ⟨hG_pos, lam, ?_, ?_, ?_⟩
  · simp only [lam, if_pos h1_mem]
    have hf1 : selbergF k 1 = 1 := by simp [selbergF]
    have hfilt1 : S.filter (fun m => 1 ∣ m) = S := by
      ext m
      simp
    rw [Nat.primeFactors_one, 𝔑, pow_zero, hf1, hfilt1]
    field_simp [hG_pos.ne']
    rfl
  · intro d
    by_cases hd : d ∈ S
    · simp only [lam, if_pos hd]
      have hGd_nn : 0 ≤ ∑ m ∈ S.filter (fun m => d ∣ m), selbergG k m := 𝓩 (fun m hm => (hg_pos m (𝒝.mp hm).1).le)
      have hnum_nn : 0 ≤ selbergF k d * (∑ m ∈ S.filter (fun m => d ∣ m), selbergG k m) :=
        mul_nonneg (hf_pos d hd).le hGd_nn
      have habs :
          |((-1 : ℝ) ^ d.primeFactors.card) * selbergF k d *
              (∑ m ∈ S.filter (fun m => d ∣ m), selbergG k m) / G| =
            selbergF k d * (∑ m ∈ S.filter (fun m => d ∣ m), selbergG k m) / G := by
        rw [abs_div, abs_of_pos hG_pos, mul_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul, abs_of_nonneg hnum_nn]
      rw [habs, div_le_one hG_pos]
      exact selberg_weight_boundedness hk hW_primes hd
    · simp [lam, hd]
  · have hdiag :
        ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          lam d₁ * lam d₂ *
            ((k : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) =
          ∑ n ∈ S, selbergH k n * (∑ d ∈ S.filter (fun d => n ∣ d), lam d / selbergF k d) ^ 2 := by
      have hstep :
          ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            lam d₁ * lam d₂ *
              ((k : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card / ((Nat.lcm d₁ d₂ : ℕ) : ℝ)) =
            ∑ d₁ ∈ S, ∑ d₂ ∈ S,
              (lam d₁ / selbergF k d₁) * (lam d₂ / selbergF k d₂) *
                ∑ n ∈ S, if n ∣ d₁ ∧ n ∣ d₂ then selbergH k n else 0 := by
        apply 𝒢 rfl
        intro d₁ hd₁
        apply 𝒢 rfl
        intro d₂ hd₂
        have hd₁_pos : 0 < d₁ := (𝒦.mp (𝒝.mp hd₁).1).1
        have hd₂_pos : 0 < d₂ := (𝒦.mp (𝒝.mp hd₂).1).1
        have hg_sqf : Squarefree (Nat.gcd d₁ d₂) :=
          (𝒝.mp hd₁).2.1.squarefree_of_dvd (𝓅 d₁ d₂)
        rw [lcm_density_eq hk hd₁_pos.ne' hd₂_pos.ne']
        have hrearr :
            lam d₁ * lam d₂ * (selbergF k (Nat.gcd d₁ d₂) / (selbergF k d₁ * selbergF k d₂)) =
              (lam d₁ / selbergF k d₁) * (lam d₂ / selbergF k d₂) * selbergF k (Nat.gcd d₁ d₂) := by
          ring
        rw [hrearr, f_eq_sum_divisors_h hk hg_sqf]
        congr 1
        have hdiv_eq : (Nat.gcd d₁ d₂).divisors = S.filter (fun n => n ∣ d₁ ∧ n ∣ d₂) := by
          ext n
          simp only [𝒳, 𝕞, ne_eq, 𝕁 hd₁_pos.ne', not_false_eq_true, and_true, 𝒝, S, 𝒦]
          constructor
          · rintro ⟨hn1, hn2⟩
            have hn_pos : 1 ≤ n := 𝒷 (fun h0 => by
              rw [h0, zero_dvd_iff] at hn1; exact hd₁_pos.ne' hn1)
            have hn_le : n ≤ z := le_trans (𝓦 hd₁_pos hn1)
              (𝒦.mp (𝒝.mp hd₁).1).2
            have hn_sqf : Squarefree n := (𝒝.mp hd₁).2.1.squarefree_of_dvd hn1
            have hn_cop : 𝒤 n W :=
              (𝒝.mp hd₁).2.2.coprime_dvd_left hn1
            exact ⟨⟨⟨hn_pos, hn_le⟩, hn_sqf, hn_cop⟩, hn1, hn2⟩
          · rintro ⟨_, hn1, hn2⟩
            exact ⟨hn1, hn2⟩
        rw [hdiv_eq, 𝒸]
      rw [hstep]
      calc
        ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            (lam d₁ / selbergF k d₁) * (lam d₂ / selbergF k d₂) *
              (∑ n ∈ S, if n ∣ d₁ ∧ n ∣ d₂ then selbergH k n else 0)
          = ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ n ∈ S,
              if n ∣ d₁ ∧ n ∣ d₂ then
                (lam d₁ / selbergF k d₁) * (lam d₂ / selbergF k d₂) * selbergH k n
              else 0 := by
            apply 𝒢 rfl
            intro d₁ _
            apply 𝒢 rfl
            intro d₂ _
            rw [𝒵]
            apply 𝒢 rfl
            intro n _
            split_ifs <;> ring
        _ = ∑ d₁ ∈ S, ∑ n ∈ S, ∑ d₂ ∈ S,
              if n ∣ d₁ ∧ n ∣ d₂ then
                (lam d₁ / selbergF k d₁) * (lam d₂ / selbergF k d₂) * selbergH k n
              else 0 := by
            apply 𝒢 rfl
            intro d₁ _
            rw [𝓇]
        _ = ∑ n ∈ S, ∑ d₁ ∈ S, ∑ d₂ ∈ S,
              if n ∣ d₁ ∧ n ∣ d₂ then
                (lam d₁ / selbergF k d₁) * (lam d₂ / selbergF k d₂) * selbergH k n
              else 0 := by
            rw [𝓇]
        _ = ∑ n ∈ S, selbergH k n * (∑ d ∈ S.filter (fun d => n ∣ d), lam d / selbergF k d) ^ 2 := by
            apply 𝒢 rfl
            intro n _
            rw [sq, 𝔅, 𝒵]
            simp only [𝒸]
            apply 𝒢 rfl
            intro d₁ _
            by_cases h1 : n ∣ d₁
            · simp only [h1, true_and, if_true, 𝒵]
              apply 𝒢 rfl
              intro d₂ _
              by_cases h2 : n ∣ d₂
              · simp only [h2, if_true]; ring
              · simp [h2]
            · simp [h1]
    have hy_eval :
        ∀ n ∈ S,
          ∑ d ∈ S.filter (fun d => n ∣ d), lam d / selbergF k d =
            ((-1 : ℝ) ^ n.primeFactors.card) * selbergG k n / G := by
      intro n hn
      have hterm_eq :
          ∑ d ∈ S.filter (fun d => n ∣ d), lam d / selbergF k d =
            (∑ d ∈ S.filter (fun d => n ∣ d),
              ((-1 : ℝ) ^ d.primeFactors.card) *
                (∑ m ∈ S.filter (fun m => d ∣ m), selbergG k m)) / G := by
        rw [𝕕]
        apply 𝒢 rfl
        intro d hd
        have hdS : d ∈ S := (𝒝.mp hd).1
        have hfd : selbergF k d ≠ 0 := (hf_pos d hdS).ne'
        simp only [lam, if_pos hdS]
        field_simp [hfd, hG_pos.ne']
      rw [hterm_eq]
      congr 1
      calc
        ∑ d ∈ S.filter (fun d => n ∣ d),
            ((-1 : ℝ) ^ d.primeFactors.card) *
              (∑ m ∈ S.filter (fun m => d ∣ m), selbergG k m)
          = ∑ d ∈ S, ∑ m ∈ S,
              if n ∣ d ∧ d ∣ m then ((-1 : ℝ) ^ d.primeFactors.card) * selbergG k m else 0 := by
            simp only [𝒸]
            apply 𝒢 rfl
            intro d _
            by_cases hnd : n ∣ d
            · simp only [hnd, true_and, if_true, 𝒵]
              apply 𝒢 rfl
              intro m _
              split_ifs <;> ring
            · simp [hnd]
        _ = ∑ m ∈ S, ∑ d ∈ S,
              if n ∣ d ∧ d ∣ m then ((-1 : ℝ) ^ d.primeFactors.card) * selbergG k m else 0 := by
            rw [𝓇]
        _ = ∑ m ∈ S, if n = m then ((-1 : ℝ) ^ n.primeFactors.card) * selbergG k m else 0 := by
            apply 𝒢 rfl
            intro m hm
            by_cases hnm : n ∣ m
            · have hm_sqf : Squarefree m := (𝒝.mp hm).2.1
              have hm_pos : 0 < m := (𝒦.mp (𝒝.mp hm).1).1
              have hinner_eq :
                  (∑ d ∈ S, if n ∣ d ∧ d ∣ m then ((-1 : ℝ) ^ d.primeFactors.card) * selbergG k m else 0) =
                    (∑ d ∈ m.divisors.filter (fun d => n ∣ d), (-1 : ℝ) ^ d.primeFactors.card) * selbergG k m := by
                rw [𝔅, ← 𝒸]
                apply 𝒢 _ (fun _ _ => rfl)
                ext d
                simp only [𝒝, 𝒳, ne_eq, hm_pos.ne',
                  not_false_eq_true, and_true, S, 𝒦]
                constructor
                · rintro ⟨_, hnd, hdm⟩
                  exact ⟨hdm, hnd⟩
                · rintro ⟨hdm, hnd⟩
                  have hd_pos : 1 ≤ d := 𝒷 (fun h0 => by
                    rw [h0, zero_dvd_iff] at hdm; exact hm_pos.ne' hdm)
                  have hd_le : d ≤ z := le_trans (𝓦 hm_pos hdm)
                    (𝒦.mp (𝒝.mp hm).1).2
                  have hd_sqf : Squarefree d := hm_sqf.squarefree_of_dvd hdm
                  have hd_cop : 𝒤 d W :=
                    (𝒝.mp hm).2.2.coprime_dvd_left hdm
                  exact ⟨⟨⟨hd_pos, hd_le⟩, hd_sqf, hd_cop⟩, hnd, hdm⟩
              rw [hinner_eq, sum_divisors_between_neg_one_pow hm_sqf hnm]
              split_ifs <;> ring
            · have hne : n ≠ m := fun heq => hnm (heq ▸ dvd_rfl)
              rw [if_neg hne]
              apply 𝔊
              intro d _
              rw [if_neg]
              rintro ⟨hnd, hdm⟩
              exact hnm (dvd_trans hnd hdm)
        _ = ((-1 : ℝ) ^ n.primeFactors.card) * selbergG k n := by
            simp [hn]
    rw [hdiag]
    have hsum_step :
        ∑ n ∈ S, selbergH k n * (∑ d ∈ S.filter (fun d => n ∣ d), lam d / selbergF k d) ^ 2 =
          ∑ n ∈ S, selbergG k n / G ^ 2 := by
      apply 𝒢 rfl
      intro n hn
      rw [hy_eval n hn]
      have hhn_ne : selbergH k n ≠ 0 := (hh_pos n hn).ne'
      have hmul : selbergH k n * selbergG k n = 1 := by
        rw [← inv_selbergH_eq]
        exact mul_inv_cancel₀ hhn_ne
      have hneg_sq : ((-1 : ℝ) ^ n.primeFactors.card) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      calc
        selbergH k n * (((-1 : ℝ) ^ n.primeFactors.card) * selbergG k n / G) ^ 2
          = (selbergH k n * selbergG k n) * ((-1 : ℝ) ^ n.primeFactors.card) ^ 2 *
              (selbergG k n / G ^ 2) := by ring
        _ = selbergG k n / G ^ 2 := by rw [hmul, hneg_sq]; ring
    rw [hsum_step, ← 𝕕]
    field_simp [hG_pos.ne']
    rfl

/-! ## Section 4: General k-dimensional Mertens lower bound for G_k(z) -/

private lemma bernoulli_local_bound {k p : ℕ} (hk : 1 ≤ k) (hkp : k < p) :
    (1 + 1 / (p : ℝ)) ^ k - 1 ≤ (k : ℝ) / ((p : ℝ) - (k : ℝ)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hk_lt_p : (k : ℝ) < (p : ℝ) := by exact_mod_cast hkp
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have h1_div_p_le : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 hp_pos.le
  have hbern : 1 + (k : ℝ) * (-(1 / (p : ℝ))) ≤ (1 + (-(1 / (p : ℝ)))) ^ k :=
    one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(1 / (p : ℝ))) k
  have hbern' : 1 - (k : ℝ) / (p : ℝ) ≤ (1 - 1 / (p : ℝ)) ^ k := by
    have h1 : 1 + (k : ℝ) * (-(1 / (p : ℝ))) = 1 - (k : ℝ) / (p : ℝ) := by ring
    have h2 : 1 + (-(1 / (p : ℝ))) = 1 - 1 / (p : ℝ) := by ring
    rw [h1, h2] at hbern
    exact hbern
  have hpos_pow : 0 ≤ (1 + 1 / (p : ℝ)) ^ k := by positivity
  have hmul : (1 - (k : ℝ) / (p : ℝ)) * (1 + 1 / (p : ℝ)) ^ k ≤ 1 := by
    calc
      (1 - (k : ℝ) / (p : ℝ)) * (1 + 1 / (p : ℝ)) ^ k
          ≤ (1 - 1 / (p : ℝ)) ^ k * (1 + 1 / (p : ℝ)) ^ k :=
            mul_le_mul_of_nonneg_right hbern' hpos_pow
      _ = ((1 - 1 / (p : ℝ)) * (1 + 1 / (p : ℝ))) ^ k := (mul_pow _ _ k).symm
      _ = (1 - 1 / (p : ℝ) ^ 2) ^ k := by ring
      _ ≤ 1 ^ k := by
            apply pow_le_pow_left₀
            · have : 1 / (p : ℝ) ^ 2 ≤ 1 := by
                rw [div_le_one (pow_pos hp_pos 2)]
                nlinarith
              linarith
            · have : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 2 := by positivity
              linarith
      _ = 1 := one_pow k
  have hden_pos : 0 < 1 - (k : ℝ) / (p : ℝ) := by
    have : (k : ℝ) / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr hk_lt_p
    linarith
  have hle : (1 + 1 / (p : ℝ)) ^ k ≤ 1 / (1 - (k : ℝ) / (p : ℝ)) := by
    rw [le_div_iff₀ hden_pos, mul_comm]
    exact hmul
  have hident : 1 / (1 - (k : ℝ) / (p : ℝ)) - 1 = (k : ℝ) / ((p : ℝ) - (k : ℝ)) := by
    have hpk_ne : (p : ℝ) - (k : ℝ) ≠ 0 := by linarith
    field_simp [hp_pos.ne', hpk_ne]
    ring
  linarith

private lemma finset_lcm_mul_of_coprime {k : ℕ} {p d' : ℕ} (hcop : 𝒤 p d')
    {a b : Fin k → ℕ} (ha : ∀ i, a i ∣ p) (hb : ∀ i, b i ∣ d') :
    𝒞.lcm (fun i => a i * b i) = 𝒞.lcm a * 𝒞.lcm b := by
  have hcop_lcm : 𝒤 (𝒞.lcm a) (𝒞.lcm b) := by
    have hla : 𝒞.lcm a ∣ p := 𝓃 (fun i _ => ha i)
    have hlb : 𝒞.lcm b ∣ d' := 𝓃 (fun i _ => hb i)
    exact (hcop.coprime_dvd_left hla).coprime_dvd_right hlb
  apply 𝔁
  · refine 𝓃 fun i _ => ?_
    exact mul_dvd_mul (𝓗 (𝒥 i)) (𝓗 (𝒥 i))
  · apply hcop_lcm.mul_dvd_of_dvd_of_dvd
    · refine 𝓃 fun i _ => ?_
      exact dvd_trans (dvd_mul_right (a i) (b i)) (𝓗 (f := fun i => a i * b i) (𝒥 i))
    · refine 𝓃 fun i _ => ?_
      exact dvd_trans (dvd_mul_left (b i) (a i)) (𝓗 (f := fun i => a i * b i) (𝒥 i))

private lemma lcm_tuples_sum_eq_prod {k : ℕ} {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    let d := ∏ p ∈ t, p
    ∑ a ∈ (𝓀 (fun _ : Fin k => d.divisors)).filter (fun a => 𝒞.lcm a = d),
      ∏ i : Fin k, (1 : ℝ) / (a i : ℝ) =
    ∏ p ∈ t, ((1 + 1 / (p : ℝ)) ^ k - 1) := by
  classical
  induction t using 𝓚 with
  | empty =>
    simp only [𝔏, Nat.divisors_one]
    have hfilt :
        (𝓀 (fun _ : Fin k => ({1} : Finset ℕ))).filter
            (fun a => 𝒞.lcm a = 1) = {fun _ => 1} := by
      ext a
      simp only [𝒝, 𝓰, 𝓘]
      constructor
      · intro ⟨ha, _⟩
        funext i
        exact ha i
      · rintro rfl
        refine ⟨fun _ => rfl, ?_⟩
        apply 𝔿.mp
        exact 𝓃 (fun _ _ => dvd_rfl)
    rw [hfilt, 𝔰]
    simp
  | insert p s hps ih =>
    have hp : p.Prime := ht p (𝓒 p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => ht q (𝓡 hq)
    set d' := ∏ q ∈ s, q
    have hd'_ne : d' ≠ 0 := 𝓎.mpr (fun q hq => (hs q hq).ne_zero)
    have hd'_pos : 0 < d' := 𝒷 hd'_ne
    have hcop : 𝒤 p d' := by
      refine 𝕨 fun q hq => ?_
      have hq_prime : q.Prime := hs q hq
      have hpq : p ≠ q := fun h => hps (h ▸ hq)
      exact (hp.coprime_iff_not_dvd).mpr (fun hdvd => hpq ((hq_prime.dvd_iff_eq hp.ne_one).mp hdvd).symm)
    have hd_eq : ∏ q ∈ insert p s, q = p * d' := 𝓑 hps
    have hpd_ne : p * d' ≠ 0 := mul_ne_zero hp.ne_zero hd'_ne
    set F : ℕ → Finset (Fin k → ℕ) := fun n =>
      (𝓀 (fun _ : Fin k => n.divisors)).filter (fun a => 𝒞.lcm a = n)
    change ∑ a ∈ F (∏ q ∈ insert p s, q), ∏ i : Fin k, (1 : ℝ) / (a i : ℝ) =
      ∏ q ∈ insert p s, ((1 + 1 / (q : ℝ)) ^ k - 1)
    rw [hd_eq, 𝓑 hps, ← ih hs]
    set NE : Finset (Finset (Fin k)) := (𝒞 : Finset (Fin k)).powerset.filter 𝒼
    let φ : Finset (Fin k) → (Fin k → ℕ) → (Fin k → ℕ) :=
      fun J a i => if i ∈ J then p * a i else a i
    have hmem_F : ∀ {n} {a : Fin k → ℕ}, n ≠ 0 →
        (a ∈ F n ↔ (∀ i : Fin k, a i ∣ n) ∧ 𝒞.lcm a = n) := by
      intro n a hn
      simp only [F, 𝒝, 𝓰, 𝒳, ne_eq, hn,
        not_false_eq_true, and_true]
    have hnot_dvd_of_mem : ∀ a ∈ F d', ∀ i : Fin k, ¬ (p ∣ a i) := by
      intro a ha i hpa
      have hai : a i ∣ d' := ((hmem_F hd'_ne).mp ha).1 i
      have h1 : p ∣ Nat.gcd p d' := 𝓲 dvd_rfl (dvd_trans hpa hai)
      rw [hcop.gcd_eq_one] at h1
      exact hp.not_dvd_one h1
    have hdecomp : F (p * d') = NE.biUnion (fun J => (F d').image (φ J)) := by
      ext a
      rw [hmem_F hpd_ne, 𝔺]
      constructor
      · rintro ⟨ha_dvd, ha_lcm⟩
        set J : Finset (Fin k) := 𝒞.filter (fun i => p ∣ a i)
        have hJ_ne : J.Nonempty := by
          by_contra hempty
          rw [𝔒] at hempty
          have hall : ∀ i : Fin k, a i ∣ d' := by
            intro i
            have hnp : ¬ (p ∣ a i) := by
              intro hpai
              have hiJ : i ∈ J := 𝒝.mpr ⟨𝒥 i, hpai⟩
              rw [hempty] at hiJ
              exact 𝔇 i hiJ
            exact (hp.coprime_iff_not_dvd.mpr hnp).symm.dvd_of_dvd_mul_left (ha_dvd i)
          have hpd_dvd : p * d' ∣ d' := ha_lcm ▸ 𝓃 (fun i _ => hall i)
          have hle : p * d' ≤ d' := 𝓦 hd'_pos hpd_dvd
          have hp2 : 2 ≤ p := hp.two_le
          nlinarith
        let a' : Fin k → ℕ := fun i => if i ∈ J then a i / p else a i
        have ha'_eq : φ J a' = a := by
          funext i
          dsimp [φ, a']
          by_cases hi : i ∈ J
          · simp only [if_pos hi]
            exact 𝕇 (𝒝.mp hi).2
          · simp only [if_neg hi]
        have ha'_dvd : ∀ i : Fin k, a' i ∣ d' := by
          intro i
          dsimp [a']
          by_cases hi : i ∈ J
          · simp only [if_pos hi]
            have hpai : p ∣ a i := (𝒝.mp hi).2
            have h1 : p * (a i / p) ∣ p * d' := by
              rw [𝕇 hpai]
              exact ha_dvd i
            exact (mul_dvd_mul_iff_left hp.ne_zero).mp h1
          · simp only [if_neg hi]
            have hnp : ¬ (p ∣ a i) := fun hpai => hi (𝒝.mpr ⟨𝒥 i, hpai⟩)
            exact (hp.coprime_iff_not_dvd.mpr hnp).symm.dvd_of_dvd_mul_left (ha_dvd i)
        have ha'_lcm : 𝒞.lcm a' = d' := by
          let u : Fin k → ℕ := fun i => if i ∈ J then p else 1
          have hu_dvd : ∀ i, u i ∣ p := fun i => by dsimp [u]; split_ifs <;> simp
          have hu_lcm : 𝒞.lcm u = p := by
            apply 𝔁
            · exact 𝓃 (fun i _ => hu_dvd i)
            · rcases hJ_ne with ⟨i₀, hi₀⟩
              have : u i₀ = p := if_pos hi₀
              rw [← this]
              exact 𝓗 (𝒥 i₀)
          have hmul : (fun i => u i * a' i) = a := by
            funext i
            rw [← ha'_eq]
            dsimp [u, φ]
            split_ifs <;> simp
          have hlcm := finset_lcm_mul_of_coprime hcop hu_dvd ha'_dvd
          rw [hmul, ha_lcm, hu_lcm] at hlcm
          exact 𝓁 hp.pos hlcm.symm
        refine ⟨J, 𝒝.mpr ⟨𝒩.mpr (𝔹 J), hJ_ne⟩, ?_⟩
        exact 𝒲.mpr ⟨a', (hmem_F hd'_ne).mpr ⟨ha'_dvd, ha'_lcm⟩, ha'_eq⟩
      · rintro ⟨J, hJ, ha_img⟩
        rcases 𝒝.mp hJ with ⟨_, hJ_ne⟩
        rcases 𝒲.mp ha_img with ⟨a', ha', rfl⟩
        rcases (hmem_F hd'_ne).mp ha' with ⟨ha'_dvd, ha'_lcm⟩
        refine ⟨fun i => ?_, ?_⟩
        · dsimp [φ]
          split_ifs
          · exact mul_dvd_mul_left p (ha'_dvd i)
          · exact dvd_mul_of_dvd_right (ha'_dvd i) p
        · let u : Fin k → ℕ := fun i => if i ∈ J then p else 1
          have hu_dvd : ∀ i, u i ∣ p := fun i => by dsimp [u]; split_ifs <;> simp
          have hu_lcm : 𝒞.lcm u = p := by
            apply 𝔁
            · exact 𝓃 (fun i _ => hu_dvd i)
            · rcases hJ_ne with ⟨i₀, hi₀⟩
              have : u i₀ = p := if_pos hi₀
              rw [← this]
              exact 𝓗 (𝒥 i₀)
          have hmul : (fun i => u i * a' i) = φ J a' := by
            funext i
            dsimp [u, φ]
            split_ifs <;> simp
          have hlcm := finset_lcm_mul_of_coprime hcop hu_dvd ha'_dvd
          rw [hmul, hu_lcm, ha'_lcm] at hlcm
          exact hlcm
    have hdisj : 𝕀 (NE : Set (Finset (Fin k))) (fun J => (F d').image (φ J)) := by
      intro J₁ _ J₂ _ hne
      dsimp only [𝕉]
      rw [𝓉]
      intro a h1 h2
      rcases 𝒲.mp h1 with ⟨a₁, ha₁, rfl⟩
      rcases 𝒲.mp h2 with ⟨a₂, ha₂, hEq⟩
      apply hne
      ext i
      have hval := congrFun hEq i
      dsimp [φ] at hval
      constructor
      · intro hi1
        by_contra hi2
        rw [if_pos hi1, if_neg hi2] at hval
        exact hnot_dvd_of_mem a₂ ha₂ i ⟨a₁ i, hval⟩
      · intro hi2
        by_contra hi1
        rw [if_neg hi1, if_pos hi2] at hval
        exact hnot_dvd_of_mem a₁ ha₁ i ⟨a₂ i, hval.symm⟩
    have hinj : ∀ J ∈ NE, 𝓻 (φ J) (F d') := by
      intro J _ a₁ _ a₂ _ hEq
      funext i
      have hval := congrFun hEq i
      dsimp [φ] at hval
      split_ifs at hval with hi
      · exact 𝓁 hp.pos hval
      · exact hval
    rw [hdecomp, 𝖀 hdisj]
    have hterm :
        ∀ J ∈ NE,
          ∑ a ∈ (F d').image (φ J), ∏ i : Fin k, (1 : ℝ) / (a i : ℝ) =
            (1 / (p : ℝ)) ^ J.card * ∑ a ∈ F d', ∏ i : Fin k, (1 : ℝ) / (a i : ℝ) := by
      intro J hJ
      rw [𝓭 (hinj J hJ), 𝒵]
      apply 𝒢 rfl
      intro a _
      have hprod :
          ∏ i : Fin k, (1 : ℝ) / ((φ J a i : ℕ) : ℝ) =
            (∏ i : Fin k, if i ∈ J then (1 / (p : ℝ)) else 1) *
              ∏ i : Fin k, (1 : ℝ) / (a i : ℝ) := by
        rw [← 𝔦]
        apply 𝓖 rfl
        intro i _
        dsimp [φ]
        split_ifs
        · push_cast; ring
        · ring
      rw [hprod]
      congr 1
      rw [← 𝖉, 𝒻]
      congr 2
      ext i
      simp
    rw [𝒢 rfl hterm, ← 𝔅]
    congr 1
    have hpowerset_sum :
        ∑ J ∈ (𝒞 : Finset (Fin k)).powerset, (1 / (p : ℝ)) ^ J.card =
          (1 + 1 / (p : ℝ)) ^ k := by
      have h1 :
          ∑ J ∈ (𝒞 : Finset (Fin k)).powerset, (1 / (p : ℝ)) ^ J.card =
            ∑ J ∈ (𝒞 : Finset (Fin k)).powerset, ∏ _i ∈ J, (1 / (p : ℝ)) := by
        apply 𝒢 rfl
        intro J _
        rw [𝒻]
      rw [h1, ← 𝓴, 𝒻, 𝔖, 𝔓]
    have hNE_eq : NE = (𝒞 : Finset (Fin k)).powerset.erase ∅ := by
      ext J
      simp [NE, 𝓓]
    have hempty_mem : (∅ : Finset (Fin k)) ∈ (𝒞 : Finset (Fin k)).powerset := 𝖐 _
    have hadd := 𝖝 (𝒞 : Finset (Fin k)).powerset
      (fun J => (1 / (p : ℝ)) ^ J.card) hempty_mem
    rw [𝔑, pow_zero] at hadd
    rw [hNE_eq]
    linarith

private lemma kpow_selberg_bound {k W z : ℕ} (hk : 1 ≤ k)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ W) :
    let M := 𝕩 ((z : ℝ) ^ (1 / (k : ℝ)))
    let A := (𝒪 1 M).filter (fun a => Squarefree a ∧ 𝒤 a W)
    let S := (𝒪 1 z).filter (fun d => Squarefree d ∧ 𝒤 d W)
    (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ k ≤ ∑ d ∈ S, selbergG k d := by
  intro M A S
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hMk_le : M ^ k ≤ z := by
    have hM_le : (M : ℝ) ≤ (z : ℝ) ^ (1 / (k : ℝ)) := Nat.floor_le (by positivity)
    have hpow : (M : ℝ) ^ k ≤ ((z : ℝ) ^ (1 / (k : ℝ))) ^ k :=
      pow_le_pow_left₀ (𝒺 M) hM_le k
    have hrpow : ((z : ℝ) ^ (1 / (k : ℝ))) ^ k = (z : ℝ) := by
      rw [← 𝓋, ← 𝓥 (𝒺 z)]
      have h1 : (1 / (k : ℝ)) * (k : ℝ) = 1 := one_div_mul_cancel hk_posR.ne'
      rw [h1, 𝔌]
    rw [hrpow] at hpow
    exact_mod_cast hpow
  have hpow_eq :
      (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ k =
        ∑ a ∈ 𝓀 (fun _ : Fin k => A), ∏ i : Fin k, (1 : ℝ) / (a i : ℝ) := by
    rw [← 𝖅 (t := fun _ : Fin k => A) (f := fun _ a => (1 : ℝ) / (a : ℝ))]
    simp [𝒻]
  rw [hpow_eq]
  have hmaps : ∀ a ∈ 𝓀 (fun _ : Fin k => A), 𝒞.lcm a ∈ S := by
    intro a ha
    have hai : ∀ i : Fin k, a i ∈ A := fun i => 𝓰.mp ha i
    have hprod_pos : 0 < ∏ i : Fin k, a i := 𝔂 (fun i _ => (𝒦.mp (𝒝.mp (hai i)).1).1)
    have hlcm_dvd_prod : 𝒞.lcm a ∣ ∏ i : Fin k, a i := 𝓃 (fun i _ => 𝔬 a (𝒥 i))
    have hlcm_pos : 1 ≤ 𝒞.lcm a := 𝒷 fun h0 => by
      rw [h0, zero_dvd_iff] at hlcm_dvd_prod
      exact hprod_pos.ne' hlcm_dvd_prod
    have hlcm_le : 𝒞.lcm a ≤ z := by
      calc
        𝒞.lcm a ≤ ∏ i : Fin k, a i := 𝓦 hprod_pos hlcm_dvd_prod
        _ ≤ ∏ _i : Fin k, M := 𝔲 (fun i _ => (𝒦.mp (𝒝.mp (hai i)).1).2)
        _ = M ^ k := by simp [𝒻]
        _ ≤ z := hMk_le
    have hlcm_sqf : Squarefree (𝒞.lcm a) :=
      squarefree_finset_lcm 𝒞 a (fun i _ => (𝒝.mp (hai i)).2.1)
    have hlcm_cop : 𝒤 (𝒞.lcm a) W := by
      have hprod_cop : 𝒤 (∏ i : Fin k, a i) W := 𝔝 (fun i _ => (𝒝.mp (hai i)).2.2)
      exact hprod_cop.coprime_dvd_left hlcm_dvd_prod
    exact 𝒝.mpr ⟨𝒦.mpr ⟨hlcm_pos, hlcm_le⟩, hlcm_sqf, hlcm_cop⟩
  rw [← 𝕿 hmaps]
  apply 𝒶
  intro d hd
  rcases 𝒝.mp hd with ⟨_, hd_sqf, hd_cop⟩
  have hd_ne : d ≠ 0 := hd_sqf.ne_zero
  have hsub :
      (𝓀 (fun _ : Fin k => A)).filter (fun a => 𝒞.lcm a = d) ⊆
        (𝓀 (fun _ : Fin k => d.divisors)).filter (fun a => 𝒞.lcm a = d) := by
    intro a ha
    rcases 𝒝.mp ha with ⟨_, hlcm⟩
    refine 𝒝.mpr ⟨𝓰.mpr (fun i => ?_), hlcm⟩
    exact 𝒳.mpr ⟨hlcm ▸ 𝓗 (𝒥 i), hd_ne⟩
  have hle1 :
      ∑ a ∈ (𝓀 (fun _ : Fin k => A)).filter (fun a => 𝒞.lcm a = d),
          ∏ i : Fin k, (1 : ℝ) / (a i : ℝ) ≤
        ∑ a ∈ (𝓀 (fun _ : Fin k => d.divisors)).filter (fun a => 𝒞.lcm a = d),
          ∏ i : Fin k, (1 : ℝ) / (a i : ℝ) := by
    apply 𝒬 hsub
    intro a _ _
    exact 𝔋 (fun i _ => by positivity)
  have hprod_d : ∏ p ∈ d.primeFactors, p = d := prod_primeFactors_eq_of_squarefree hd_sqf
  have heval :
      ∑ a ∈ (𝓀 (fun _ : Fin k => d.divisors)).filter (fun a => 𝒞.lcm a = d),
          ∏ i : Fin k, (1 : ℝ) / (a i : ℝ) =
        ∏ p ∈ d.primeFactors, ((1 + 1 / (p : ℝ)) ^ k - 1) := by
    have h := lcm_tuples_sum_eq_prod (k := k) (t := d.primeFactors)
      (fun p hp => (𝒠.mp hp).1)
    simpa [hprod_d] using h
  have hle2 :
      ∏ p ∈ d.primeFactors, ((1 + 1 / (p : ℝ)) ^ k - 1) ≤ selbergG k d := by
    unfold selbergG
    apply 𝓵
    · intro p _
      have : (1 : ℝ) ≤ (1 + 1 / (p : ℝ)) ^ k :=
        one_le_pow₀ (by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity])
      linarith
    · intro p hp
      exact bernoulli_local_bound hk (lt_of_mem_primeFactors_of_coprime hW_primes hd_cop hp)
  exact le_trans hle1 (heval.le.trans hle2)

private lemma exists_squarefree_mul_sq (n : ℕ) (hn : 0 < n) :
    ∃ a s : ℕ, Squarefree a ∧ 1 ≤ s ∧ n = a * s ^ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsq : Squarefree n
    · exact ⟨n, 1, hsq, le_rfl, by ring⟩
    · rw [Squarefree] at hsq
      push Not at hsq
      rcases hsq with ⟨d, hdvd, hnu⟩
      have hd_ne0 : d ≠ 0 := by
        intro h0
        rw [h0, zero_mul, zero_dvd_iff] at hdvd
        omega
      have hd_ne1 : d ≠ 1 := fun h1 => hnu (by simp [h1])
      have hd2 : 2 ≤ d := by omega
      rcases hdvd with ⟨m, rfl⟩
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        subst hm0
        simp at hn
      have hdd : 4 ≤ d * d := by nlinarith
      have hm_lt : m < d * d * m := by nlinarith
      rcases ih m hm_lt hm_pos with ⟨a, s, ha, hs, rfl⟩
      refine ⟨a, d * s, ha, by nlinarith, ?_⟩
      ring

private lemma sum_inv_sq_le_two (M : ℕ) :
    ∑ s ∈ 𝒪 1 M, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 := by
  suffices h : ∀ n : ℕ, 1 ≤ n → ∑ s ∈ 𝒪 1 n, (1 : ℝ) / (s : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ) by
    rcases 𝕎 M with rfl | hM
    · simp
    · have h1 := h M hM
      have hpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
      linarith
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases 𝕎 m with rfl | hm
    · norm_num
    · have hIcc : 𝒪 1 (m + 1) = insert (m + 1) (𝒪 1 m) := by
        ext x
        simp only [𝒦, 𝕅]
        omega
      have hnotmem : m + 1 ∉ 𝒪 1 m := by simp
      rw [hIcc, 𝕄 hnotmem]
      have ihm := ih hm
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have hstep : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
        have hdiff : (1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
          field_simp [hm_pos.ne', hm1_pos.ne']
          ring
        rw [hdiff, div_le_div_iff₀ (pow_pos hm1_pos 2) (mul_pos hm_pos hm1_pos)]
        nlinarith
      push_cast
      linarith

private lemma harmonic_coprime_le_two_mul_squarefree (W M : ℕ) :
    ∑ n ∈ (𝒪 1 M).filter (fun n => 𝒤 n W), (1 : ℝ) / (n : ℝ) ≤
      2 * ∑ a ∈ (𝒪 1 M).filter (fun a => Squarefree a ∧ 𝒤 a W),
        (1 : ℝ) / (a : ℝ) := by
  classical
  set B := (𝒪 1 M).filter (fun n => 𝒤 n W)
  set A := (𝒪 1 M).filter (fun a => Squarefree a ∧ 𝒤 a W)
  have hex : ∀ n ∈ B, ∃ p ∈ A ×ˢ 𝒪 1 M, p.1 * p.2 ^ 2 = n := by
    intro n hn
    rcases 𝒝.mp hn with ⟨hnI, hncop⟩
    rcases 𝒦.mp hnI with ⟨hn1, hnM⟩
    rcases exists_squarefree_mul_sq n (by omega) with ⟨a, s, ha_sqf, hs1, hEq⟩
    have ha1 : 1 ≤ a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      subst ha0
      simp at hEq
      omega
    have haM : a ≤ M := by
      have : a ≤ a * s ^ 2 := Nat.le_mul_of_pos_right a (by positivity)
      omega
    have hsM : s ≤ M := by
      have h1 : s ≤ s ^ 2 := by nlinarith
      have h2 : s ^ 2 ≤ a * s ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have ha_cop : 𝒤 a W := hncop.coprime_dvd_left ⟨s ^ 2, hEq⟩
    refine ⟨(a, s), 𝒹.mpr ⟨?_, 𝒦.mpr ⟨hs1, hsM⟩⟩, hEq.symm⟩
    exact 𝒝.mpr ⟨𝒦.mpr ⟨ha1, haM⟩, ha_sqf, ha_cop⟩
  let φ : ℕ → ℕ × ℕ := fun n =>
    if h : n ∈ B then Classical.choose (hex n h) else (0, 0)
  have hφ_mem : ∀ n ∈ B, φ n ∈ A ×ˢ 𝒪 1 M := fun n hn => by
    simp only [φ, dif_pos hn]
    exact (Classical.choose_spec (hex n hn)).1
  have hφ_eq : ∀ n ∈ B, (φ n).1 * (φ n).2 ^ 2 = n := fun n hn => by
    simp only [φ, dif_pos hn]
    exact (Classical.choose_spec (hex n hn)).2
  have hφ_inj : 𝓻 φ B := by
    intro n₁ hn₁ n₂ hn₂ hEq
    have h1 := hφ_eq n₁ hn₁
    have h2 := hφ_eq n₂ hn₂
    rw [hEq] at h1
    omega
  have hstep1 : ∑ n ∈ B, (1 : ℝ) / (n : ℝ) =
      ∑ p ∈ B.image φ, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) := by
    rw [𝓭 hφ_inj]
    apply 𝒢 rfl
    intro n hn
    have hnat : ((φ n).1 * (φ n).2 ^ 2 : ℝ) = (n : ℝ) := by exact_mod_cast hφ_eq n hn
    rw [← hnat]
  have hsub : B.image φ ⊆ A ×ˢ 𝒪 1 M := by
    intro p hp
    rcases 𝒲.mp hp with ⟨n, hn, rfl⟩
    exact hφ_mem n hn
  have hstep2 : ∑ p ∈ B.image φ, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) ≤
      ∑ p ∈ A ×ˢ 𝒪 1 M, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) := by
    apply 𝒬 hsub
    intro p _ _
    positivity
  have hstep3 : ∑ p ∈ A ×ˢ 𝒪 1 M, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) =
      (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ s ∈ 𝒪 1 M, (1 : ℝ) / (s : ℝ) ^ 2) := by
    rw [𝔉, ← 𝔵]
    apply 𝒢 rfl
    intro p _
    ring
  have hA_nn : 0 ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := 𝓩 (fun a _ => by positivity)
  calc
    ∑ n ∈ B, (1 : ℝ) / (n : ℝ)
      = ∑ p ∈ B.image φ, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) := hstep1
    _ ≤ ∑ p ∈ A ×ˢ 𝒪 1 M, (1 : ℝ) / ((p.1 : ℝ) * (p.2 : ℝ) ^ 2) := hstep2
    _ = (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * (∑ s ∈ 𝒪 1 M, (1 : ℝ) / (s : ℝ) ^ 2) := hstep3
    _ ≤ (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two M) hA_nn
    _ = 2 * ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := by ring

private lemma log_le_harmonic (K : ℕ) :
    𝒡 ((K : ℝ) + 1) ≤ ∑ m ∈ 𝒨 K, (1 : ℝ) / ((m : ℝ) + 1) := by
  induction K with
  | zero => simp
  | succ k ih =>
    rw [𝕽]
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlog_step : 𝒡 (((k : ℝ) + 2) / ((k : ℝ) + 1)) ≤ 1 / ((k : ℝ) + 1) := by
      have h := 𝔢 (div_pos hk2_pos hk1_pos)
      have hsub : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = 1 / ((k : ℝ) + 1) := by
        field_simp [hk1_pos.ne']
        ring
      linarith
    rw [đ hk2_pos.ne' hk1_pos.ne'] at hlog_step
    have hcast : (((k + 1 : ℕ) : ℝ) + 1) = (k : ℝ) + 2 := by push_cast; ring
    rw [hcast]
    linarith

private lemma ap_harmonic_lower_bound {W M : ℕ} (hW : 0 < W) :
    (1 / (W : ℝ)) * 𝒡 (((M / W : ℕ) : ℝ) + 1) ≤
      ∑ n ∈ (𝒪 1 M).filter (fun n => 𝒤 n W), (1 : ℝ) / (n : ℝ) := by
  set K := M / W
  set B := (𝒪 1 M).filter (fun n => 𝒤 n W)
  let g : ℕ → ℕ := fun m => W * m + 1
  have hg_inj : 𝓻 g (𝒨 K) := by
    intro m₁ _ m₂ _ hEq
    dsimp [g] at hEq
    have hmul : W * m₁ = W * m₂ := by omega
    exact 𝓁 hW hmul
  have hg_sub : (𝒨 K).image g ⊆ B := by
    intro n hn
    rcases 𝒲.mp hn with ⟨m, hm, rfl⟩
    dsimp [g]
    have hmK : m < K := 𝒭.mp hm
    refine 𝒝.mpr ⟨𝒦.mpr ⟨by omega, ?_⟩, ?_⟩
    · have h1 : W * m + 1 ≤ W * (m + 1) := by nlinarith
      have h2 : W * (m + 1) ≤ W * K := 𝓣 W hmK
      have h3 : W * K ≤ M := 𝔤 M W
      omega
    · rw [Nat.coprime_iff_gcd_eq_one]
      apply Nat.eq_one_of_dvd_one
      have hd1 : Nat.gcd (W * m + 1) W ∣ W * m + 1 := 𝓅 _ _
      have hd2 : Nat.gcd (W * m + 1) W ∣ W * m := dvd_mul_of_dvd_left (𝓌 _ _) m
      exact (Nat.dvd_add_right hd2).mp hd1
  have hstep1 : ∑ m ∈ 𝒨 K, (1 : ℝ) / ((g m : ℕ) : ℝ) ≤ ∑ n ∈ B, (1 : ℝ) / (n : ℝ) := by
    have himg : ∑ n ∈ (𝒨 K).image g, (1 : ℝ) / (n : ℝ) =
        ∑ m ∈ 𝒨 K, (1 : ℝ) / ((g m : ℕ) : ℝ) := 𝓭 hg_inj
    rw [← himg]
    apply 𝒬 hg_sub
    intro n _ _
    positivity
  have hstep2 : (1 / (W : ℝ)) * ∑ m ∈ 𝒨 K, (1 : ℝ) / ((m : ℝ) + 1) ≤
      ∑ m ∈ 𝒨 K, (1 : ℝ) / ((g m : ℕ) : ℝ) := by
    rw [𝒵]
    apply 𝒶
    intro m _
    have hg_pos : (0 : ℝ) < ((g m : ℕ) : ℝ) := by dsimp [g]; positivity
    have hg_le : ((g m : ℕ) : ℝ) ≤ (W : ℝ) * ((m : ℝ) + 1) := by
      dsimp [g]
      have hW1 : (1 : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
      push_cast
      nlinarith
    rw [one_div_mul_one_div]
    exact one_div_le_one_div_of_le hg_pos hg_le
  have hstep3 := mul_le_mul_of_nonneg_left (log_le_harmonic K) (by positivity : (0 : ℝ) ≤ 1 / (W : ℝ))
  exact le_trans hstep3 (le_trans hstep2 hstep1)

private lemma selberg_G_mertens_lower_bound {k W : ℕ} (hk : 1 ≤ k) (hW : 0 < W)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ W) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      let z := 𝒧 (𝒧 (𝒧 N))
      c * (𝒡 ((N : ℝ) + 2)) ^ k ≤
        ∑ d ∈ (𝒪 1 z).filter (fun d => Squarefree d ∧ 𝒤 d W),
          selbergG k d := by
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hW_posR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  refine ⟨(1 / (32 * (k : ℝ) * (W : ℝ))) ^ k, by positivity, ?_⟩
  filter_upwards [𝒱 (((2 * W ^ 2) ^ k) ^ 8)] with N hN
  set z := 𝒧 (𝒧 (𝒧 N))
  set M := 𝕩 ((z : ℝ) ^ (1 / (k : ℝ)))
  set K := M / W
  have hsqrt1 : ((2 * W ^ 2) ^ k) ^ 4 ≤ 𝒧 N := by
    apply 𝓼.mpr
    calc
      ((2 * W ^ 2) ^ k) ^ 4 * ((2 * W ^ 2) ^ k) ^ 4 = ((2 * W ^ 2) ^ k) ^ 8 := by ring
      _ ≤ N := hN
  have hsqrt2 : ((2 * W ^ 2) ^ k) ^ 2 ≤ 𝒧 (𝒧 N) := by
    apply 𝓼.mpr
    calc
      ((2 * W ^ 2) ^ k) ^ 2 * ((2 * W ^ 2) ^ k) ^ 2 = ((2 * W ^ 2) ^ k) ^ 4 := by ring
      _ ≤ 𝒧 N := hsqrt1
  have hz_ge : (2 * W ^ 2) ^ k ≤ z := by
    apply 𝓼.mpr
    calc
      (2 * W ^ 2) ^ k * (2 * W ^ 2) ^ k = ((2 * W ^ 2) ^ k) ^ 2 := by ring
      _ ≤ 𝒧 (𝒧 N) := hsqrt2
  have hM_ge : 2 * W ^ 2 ≤ M := by
    rw [Nat.le_floor_iff (by positivity)]
    have hz_geR : ((2 * W ^ 2 : ℕ) : ℝ) ^ k ≤ (z : ℝ) := by exact_mod_cast hz_ge
    calc
      ((2 * W ^ 2 : ℕ) : ℝ) = (((2 * W ^ 2 : ℕ) : ℝ) ^ k) ^ (1 / (k : ℝ)) := by
        rw [← 𝓋, ← 𝓥 (𝒺 _),
          mul_one_div_cancel hk_posR.ne', 𝔌]
      _ ≤ (z : ℝ) ^ (1 / (k : ℝ)) := 𝕌 (by positivity) hz_geR (by positivity)
  have hK_ge : 2 * W ≤ K := by
    rw [𝔸 hW]
    nlinarith
  have hM_lt : M + 1 ≤ W * (K + 1) := by
    have hlt : M < W * (K + 1) := 𝕈 M hW
    omega
  have hz_lt_Mk : z + 1 ≤ (M + 1) ^ k := by
    have hltR : (z : ℝ) ^ (1 / (k : ℝ)) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow : ((z : ℝ) ^ (1 / (k : ℝ))) ^ k < ((M : ℝ) + 1) ^ k :=
      pow_lt_pow_left₀ hltR (by positivity) (by omega : k ≠ 0)
    have hrpow : ((z : ℝ) ^ (1 / (k : ℝ))) ^ k = (z : ℝ) := by
      rw [← 𝓋, ← 𝓥 (𝒺 z),
        one_div_mul_cancel hk_posR.ne', 𝔌]
    rw [hrpow] at hpow
    have hlt_nat : z < (M + 1) ^ k := by exact_mod_cast hpow
    omega
  have hN_le : N + 1 ≤ (z + 1) ^ 8 := by
    have h1 : 𝒧 (𝒧 N) + 1 ≤ (z + 1) ^ 2 := by
      simpa [sq] using 𝔜 (𝒧 (𝒧 N))
    have h2 : 𝒧 N + 1 ≤ (z + 1) ^ 4 := by
      have hlt : 𝒧 N + 1 ≤ (𝒧 (𝒧 N) + 1) ^ 2 := by
        simpa [sq] using 𝔜 (𝒧 N)
      calc
        𝒧 N + 1 ≤ (𝒧 (𝒧 N) + 1) ^ 2 := hlt
        _ ≤ ((z + 1) ^ 2) ^ 2 := 𝓢 h1 2
        _ = (z + 1) ^ 4 := by ring
    have h3 : N + 1 ≤ (𝒧 N + 1) ^ 2 := by
      simpa [sq] using 𝔜 N
    calc
      N + 1 ≤ (𝒧 N + 1) ^ 2 := h3
      _ ≤ ((z + 1) ^ 4) ^ 2 := 𝓢 h2 2
      _ = (z + 1) ^ 8 := by ring
  have hN2_le : N + 2 ≤ (K + 1) ^ (16 * k) := by
    have hpow_le : 2 * W ^ (8 * k) ≤ (K + 1) ^ (8 * k) := by
      have h2W : 2 * W ≤ K + 1 := by omega
      have h1 : (2 * W) ^ (8 * k) ≤ (K + 1) ^ (8 * k) := 𝓢 h2W (8 * k)
      have h2 : 2 ≤ 2 ^ (8 * k) := by
        calc
          2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ (8 * k) := Nat.pow_le_pow_right (by norm_num) (by omega)
      calc
        2 * W ^ (8 * k) ≤ 2 ^ (8 * k) * W ^ (8 * k) := 𝓳 _ h2
        _ = (2 * W) ^ (8 * k) := (mul_pow 2 W (8 * k)).symm
        _ ≤ (K + 1) ^ (8 * k) := h1
    calc
      N + 2 ≤ 2 * (N + 1) := by omega
      _ ≤ 2 * (z + 1) ^ 8 := 𝓣 2 hN_le
      _ ≤ 2 * ((M + 1) ^ k) ^ 8 := 𝓣 2 (𝓢 hz_lt_Mk 8)
      _ = 2 * (M + 1) ^ (8 * k) := by rw [← pow_mul, mul_comm k 8]
      _ ≤ 2 * (W * (K + 1)) ^ (8 * k) := 𝓣 2 (𝓢 hM_lt (8 * k))
      _ = (2 * W ^ (8 * k)) * (K + 1) ^ (8 * k) := by rw [mul_pow]; ring
      _ ≤ (K + 1) ^ (8 * k) * (K + 1) ^ (8 * k) := 𝓳 _ hpow_le
      _ = (K + 1) ^ (16 * k) := by rw [← pow_add]; congr 1; omega
  have hN2_leR : (N : ℝ) + 2 ≤ ((K : ℝ) + 1) ^ (16 * k) := by exact_mod_cast hN2_le
  have hlog_le : (1 / (16 * (k : ℝ))) * 𝒡 ((N : ℝ) + 2) ≤ 𝒡 ((K : ℝ) + 1) := by
    have hN2_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have h := 𝕙 hN2_pos hN2_leR
    rw [𝕠] at h
    push_cast at h
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity : (0 : ℝ) < 16 * (k : ℝ))]
    linarith
  set A := (𝒪 1 M).filter (fun a => Squarefree a ∧ 𝒤 a W)
  have hstep3 := ap_harmonic_lower_bound (M := M) hW
  have hstep2 := harmonic_coprime_le_two_mul_squarefree W M
  have hA_lb :
      (1 / (32 * (k : ℝ) * (W : ℝ))) * 𝒡 ((N : ℝ) + 2) ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := by
    have h1 :
        (1 / (W : ℝ)) * ((1 / (16 * (k : ℝ))) * 𝒡 ((N : ℝ) + 2)) ≤
          (1 / (W : ℝ)) * 𝒡 ((K : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have h2 :
        (1 / (W : ℝ)) * ((1 / (16 * (k : ℝ))) * 𝒡 ((N : ℝ) + 2)) ≤
          2 * ∑ a ∈ A, (1 : ℝ) / (a : ℝ) :=
      le_trans h1 (le_trans hstep3 hstep2)
    have h3 :
        (1 / (W : ℝ)) * ((1 / (16 * (k : ℝ))) * 𝒡 ((N : ℝ) + 2)) =
          2 * ((1 / (32 * (k : ℝ) * (W : ℝ))) * 𝒡 ((N : ℝ) + 2)) := by
      field_simp [hW_posR.ne', hk_posR.ne']
      ring
    linarith
  have hlog_nn : 0 ≤ 𝒡 ((N : ℝ) + 2) := 𝓧 (by linarith [𝒺 (α := ℝ) N])
  have hpow_lb :
      (1 / (32 * (k : ℝ) * (W : ℝ))) ^ k * (𝒡 ((N : ℝ) + 2)) ^ k ≤
        (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) hlog_nn) hA_lb k
  exact le_trans hpow_lb (kpow_selberg_bound hk hW_primes)

/-! ## Section 5: Sieve quadratic expansion & asymptotic remainder bound -/

private lemma divisors_prod_prime_filter_le {k z : ℕ} {f : Fin k → ℕ}
    (hpr : ∀ i : Fin k, (f i).Prime) (hz1 : 1 ≤ z) (hgt : ∀ i : Fin k, z < f i) :
    (∏ i : Fin k, f i).divisors.filter (· ≤ z) = {1} := by
  have hprod_ne : (∏ i : Fin k, f i) ≠ 0 :=
    𝓎.mpr (fun i _ => (hpr i).ne_zero)
  ext d
  simp only [𝒝, 𝒳, 𝓘]
  constructor
  · rintro ⟨⟨hd, _⟩, hdz⟩
    by_contra hd1
    have hd0 : d ≠ 0 := fun h0 => hprod_ne (zero_dvd_iff.mp (h0 ▸ hd))
    obtain ⟨p, hp, hpd⟩ := 𝔮 hd1
    have hp_prod : p ∣ ∏ i : Fin k, f i := dvd_trans hpd hd
    rw [hp.prime.dvd_finsetProd_iff] at hp_prod
    rcases hp_prod with ⟨i, _, hpi⟩
    have hpeq : p = f i := ((hpr i).dvd_iff_eq hp.ne_one).mp hpi |>.symm
    have hple : p ≤ d := 𝓦 (𝒷 hd0) hpd
    have := hgt i
    omega
  · rintro rfl
    exact ⟨⟨one_dvd _, hprod_ne⟩, hz1⟩

private lemma card_prime_tuples_le_small_add_selberg {k N z : ℕ} {m : Fin k → ℕ}
    {S_N S : Finset ℕ} {lam : ℕ → ℝ}
    (hSN : S_N ⊆ 𝒣 0 N) (hz1 : 1 ≤ z) (hS_le : ∀ d ∈ S, d ≤ z)
    (h1S : 1 ∈ S) (hlam1 : lam 1 = 1) :
    ((S_N.filter (fun n => ∀ i : Fin k, (n + m i).Prime)).card : ℝ) ≤
      (z : ℝ) + ∑ n ∈ S_N,
        (∑ d ∈ S.filter (fun d => d ∣ ∏ i : Fin k, (n + m i)), lam d) ^ 2 := by
  set P := S_N.filter (fun n => ∀ i : Fin k, (n + m i).Prime)
  set P_small := P.filter (fun n => ∃ i : Fin k, n + m i ≤ z)
  set P_large := P.filter (fun n => ¬ ∃ i : Fin k, n + m i ≤ z)
  have hcard : P.card = P_small.card + P_large.card := by
    rw [← 𝔗]
    · congr 1
      ext n
      simp only [P_small, P_large, 𝕊, 𝒝]
      tauto
    · rw [𝓉]
      intro n h1 h2
      simp only [P_small, P_large, 𝒝] at h1 h2
      exact h2.2 h1.2
  have hsmall : P_small.card ≤ z := by
    have hsub : P_small ⊆ 𝒣 0 z := by
      intro n hn
      have hnP : n ∈ P := (𝒝.mp hn).1
      obtain ⟨i, hi⟩ := (𝒝.mp hn).2
      have hnSN : n ∈ S_N := (𝒝.mp hnP).1
      have hn0 : 0 < n := (𝓂.mp (hSN hnSN)).1
      exact 𝓂.mpr ⟨hn0, by omega⟩
    calc
      P_small.card ≤ (𝒣 0 z).card := 𝓍 hsub
      _ = z := by simp
  have hlarge :
      (P_large.card : ℝ) ≤
        ∑ n ∈ S_N, (∑ d ∈ S.filter (fun d => d ∣ ∏ i : Fin k, (n + m i)), lam d) ^ 2 := by
    have heq :
        (P_large.card : ℝ) =
          ∑ n ∈ P_large, (∑ d ∈ S.filter (fun d => d ∣ ∏ i : Fin k, (n + m i)), lam d) ^ 2 := by
      calc
        (P_large.card : ℝ) = ∑ _n ∈ P_large, (1 : ℝ) := by simp
        _ = ∑ n ∈ P_large, (∑ d ∈ S.filter (fun d => d ∣ ∏ i : Fin k, (n + m i)), lam d) ^ 2 := by
          apply 𝒢 rfl
          intro n hn
          have hnP : n ∈ P := (𝒝.mp hn).1
          have hcond : ¬ ∃ i : Fin k, n + m i ≤ z := (𝒝.mp hn).2
          have hpr : ∀ i : Fin k, (n + m i).Prime := (𝒝.mp hnP).2
          have hgt : ∀ i : Fin k, z < n + m i := fun i => by
            by_contra hle
            exact hcond ⟨i, 𝕛 hle⟩
          have hdiv := divisors_prod_prime_filter_le hpr hz1 hgt
          have hfilt_eq : S.filter (fun d => d ∣ ∏ i : Fin k, (n + m i)) = {1} := by
            ext d
            simp only [𝒝, 𝓘]
            constructor
            · rintro ⟨hdS, hdvd⟩
              have hprod_ne : (∏ i : Fin k, (n + m i)) ≠ 0 :=
                𝓎.mpr (fun i _ => (hpr i).ne_zero)
              have hd_mem : d ∈ (∏ i : Fin k, (n + m i)).divisors.filter (· ≤ z) :=
                𝒝.mpr ⟨𝒳.mpr ⟨hdvd, hprod_ne⟩, hS_le d hdS⟩
              rw [hdiv, 𝓘] at hd_mem
              exact hd_mem
            · rintro rfl
              exact ⟨h1S, one_dvd _⟩
          rw [hfilt_eq, 𝔰, hlam1]
          norm_num
    rw [heq]
    apply 𝒬
    · intro n hn
      exact (𝒝.mp (𝒝.mp hn).1).1
    · intro n _ _
      exact sq_nonneg _
  have hcardR : (P.card : ℝ) = (P_small.card : ℝ) + (P_large.card : ℝ) := by exact_mod_cast hcard
  have hsmallR : (P_small.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hsmall
  linarith

private lemma selberg_quadratic_expansion {k : ℕ} {m : Fin k → ℕ} {S_N S : Finset ℕ}
    {lam : ℕ → ℝ} :
    ∑ n ∈ S_N, (∑ d ∈ S.filter (fun d => d ∣ ∏ i : Fin k, (n + m i)), lam d) ^ 2 =
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        lam d₁ * lam d₂ *
          ((S_N.filter (fun n => Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ) := by
  have hterm : ∀ n ∈ S_N,
      (∑ d ∈ S.filter (fun d => d ∣ ∏ i : Fin k, (n + m i)), lam d) ^ 2 =
        ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          if Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i) then lam d₁ * lam d₂ else 0 := by
    intro n _
    set M := ∏ i : Fin k, (n + m i)
    rw [sq, 𝔉, 𝒸]
    apply 𝒢 rfl
    intro d₁ _
    by_cases h1 : d₁ ∣ M
    · rw [if_pos h1, 𝒸]
      apply 𝒢 rfl
      intro d₂ _
      by_cases h2 : d₂ ∣ M
      · rw [if_pos h2, if_pos (𝔡.mpr ⟨h1, h2⟩)]
      · rw [if_neg h2, if_neg (fun h => h2 (𝔡.mp h).2)]
    · rw [if_neg h1]
      symm
      apply 𝔊
      intro d₂ _
      rw [if_neg (fun h => h1 (𝔡.mp h).1)]
  rw [𝒢 rfl hterm, 𝓇]
  apply 𝒢 rfl
  intro d₁ _
  rw [𝓇]
  apply 𝒢 rfl
  intro d₂ _
  rw [← 𝒸, 𝔕, nsmul_eq_mul, mul_comm]

private lemma remainder_asymptotic_le_one {k W N : ℕ} (hk : 1 ≤ k)
    (hN : max 2 (2 * (W * (4 * k) ^ k) ^ 4) ≤ N) :
    (W : ℝ) / (N : ℝ) * (𝒡 ((N : ℝ) + 2)) ^ k *
      ((𝒧 (𝒧 (𝒧 N)) : ℕ) : ℝ) ^ 4 ≤ 1 := by
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hNW : 2 * (W * (4 * k) ^ k) ^ 4 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_posR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set x : ℝ := (N : ℝ) + 2
  have hx_pos : 0 < x := by dsimp [x]; positivity
  set a : ℝ := 4 * (k : ℝ)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  set u : ℝ := x ^ (1 / a)
  have hu_pos : 0 < u := Ċ hx_pos _
  have hlog_nn : 0 ≤ 𝒡 x := 𝓧 (by dsimp [x]; linarith [𝒺 (α := ℝ) N])
  have hlog_le : 𝒡 x ≤ a * u := by
    have hlu : 𝒡 u ≤ u - 1 := 𝔢 hu_pos
    have hlog_u : 𝒡 u = (1 / a) * 𝒡 x := by
      dsimp [u]
      rw [ď hx_pos]
    have hmul : a * 𝒡 u = 𝒡 x := by
      rw [hlog_u]
      field_simp [ha_pos.ne']
    nlinarith
  have hlog_pow : (𝒡 x) ^ k ≤ a ^ k * x ^ (1 / 4 : ℝ) := by
    have h1 : (𝒡 x) ^ k ≤ (a * u) ^ k := pow_le_pow_left₀ hlog_nn hlog_le k
    have huk : u ^ k = x ^ (1 / 4 : ℝ) := by
      dsimp [u, a]
      rw [← 𝓋, ← 𝓥 hx_pos.le]
      congr 1
      field_simp [hk_posR.ne']
    rw [mul_pow, huk] at h1
    exact h1
  set z : ℕ := 𝒧 (𝒧 (𝒧 N))
  have hz8_nat : z ^ 8 ≤ N := by
    have h1 : z * z ≤ 𝒧 (𝒧 N) := 𝔾 _
    have h2 : 𝒧 (𝒧 N) * 𝒧 (𝒧 N) ≤ 𝒧 N := 𝔾 _
    have h3 : 𝒧 N * 𝒧 N ≤ N := 𝔾 N
    calc
      z ^ 8 = ((z * z) * (z * z)) * ((z * z) * (z * z)) := by ring
      _ ≤ (𝒧 (𝒧 N) * 𝒧 (𝒧 N)) *
            (𝒧 (𝒧 N) * 𝒧 (𝒧 N)) := 𝓬 (𝓬 h1 h1) (𝓬 h1 h1)
      _ ≤ 𝒧 N * 𝒧 N := 𝓬 h2 h2
      _ ≤ N := h3
  have hz8 : (z : ℝ) ^ 8 ≤ (N : ℝ) := by exact_mod_cast hz8_nat
  have hNW_real : 2 * ((W : ℝ) * a ^ k) ^ 4 ≤ (N : ℝ) := by
    dsimp [a]
    exact_mod_cast hNW
  have hN2_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hx_pow4 : (x ^ (1 / 4 : ℝ)) ^ 4 = x := by
    rw [← 𝓋, ← 𝓥 hx_pos.le]
    norm_num
  have hpow4 : ((W : ℝ) * a ^ k * x ^ (1 / 4 : ℝ) * (z : ℝ) ^ 4) ^ 4 ≤ (N : ℝ) ^ 4 := by
    have heq :
        ((W : ℝ) * a ^ k * x ^ (1 / 4 : ℝ) * (z : ℝ) ^ 4) ^ 4 =
          ((W : ℝ) * a ^ k) ^ 4 * (x ^ (1 / 4 : ℝ)) ^ 4 * ((z : ℝ) ^ 8) ^ 2 := by ring
    rw [heq, hx_pow4]
    have hx_le : x ≤ 2 * (N : ℝ) := by dsimp [x]; linarith
    have hz16 : ((z : ℝ) ^ 8) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hz8 2
    calc
      ((W : ℝ) * a ^ k) ^ 4 * x * ((z : ℝ) ^ 8) ^ 2
          ≤ ((W : ℝ) * a ^ k) ^ 4 * (2 * (N : ℝ)) * (N : ℝ) ^ 2 := by
            have h1 : ((W : ℝ) * a ^ k) ^ 4 * x ≤ ((W : ℝ) * a ^ k) ^ 4 * (2 * (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hx_le (by positivity)
            exact mul_le_mul h1 hz16 (by positivity) (by positivity)
      _ = (2 * ((W : ℝ) * a ^ k) ^ 4) * (N : ℝ) ^ 3 := by ring
      _ ≤ (N : ℝ) * (N : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hNW_real (by positivity)
      _ = (N : ℝ) ^ 4 := by ring
  have hleN : (W : ℝ) * a ^ k * x ^ (1 / 4 : ℝ) * (z : ℝ) ^ 4 ≤ (N : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) hNpos.le hpow4
  have hstep :
      (W : ℝ) / (N : ℝ) * (𝒡 x) ^ k * (z : ℝ) ^ 4 ≤
        (W : ℝ) / (N : ℝ) * (a ^ k * x ^ (1 / 4 : ℝ)) * (z : ℝ) ^ 4 := by
    have h1 :
        (W : ℝ) / (N : ℝ) * (𝒡 x) ^ k ≤
          (W : ℝ) / (N : ℝ) * (a ^ k * x ^ (1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog_pow (by positivity)
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  calc
    (W : ℝ) / (N : ℝ) * (𝒡 x) ^ k * (z : ℝ) ^ 4
        ≤ (W : ℝ) / (N : ℝ) * (a ^ k * x ^ (1 / 4 : ℝ)) * (z : ℝ) ^ 4 := hstep
    _ = ((W : ℝ) * a ^ k * x ^ (1 / 4 : ℝ) * (z : ℝ) ^ 4) / (N : ℝ) := by ring
    _ ≤ (N : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hleN hNpos.le
    _ = 1 := div_self hNpos.ne'

/-! ## Section 6: Main Theorem — General k-Dimensional Selberg Upper-Bound Sieve -/

/-- **General `k`-Dimensional Selberg Upper-Bound Sieve for Admissible `k`-Tuples.**
For any `k ≥ 1`, any injective tuple `m : Fin k → ℕ`, any `W > 0` divisible by all primes
`p ≤ k + Finset.univ.sup m`, and any residue class `r : ZMod W`, there exists `C > 0` such that
eventually in `N`,
`(W / N) * (log (N + 2))^k * |{n ∈ (0, N] : n ≡ r (mod W) ∧ ∀ i, (n + m i).Prime}| ≤ C`. -/
theorem selberg_ktuple_upper_bound
    {k : ℕ} (hk : 1 ≤ k) (m : Fin k → ℕ) (hinj : 𝓏 m)
    {W : ℕ} (hW : 0 < W)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ k + 𝒞.sup m → p ∣ W)
    (r : ZMod W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (W : ℝ) / (N : ℝ) * (𝒡 ((N : ℝ) + 2)) ^ k *
        (((𝒣 0 N).filter (fun n : ℕ =>
          (n : ZMod W) = r ∧ ∀ i : Fin k, (n + m i).Prime)).card : ℝ) ≤ C := by
  have hW_k : ∀ p : ℕ, p.Prime → p ≤ k → p ∣ W := fun p hp hpk =>
    hW_primes p hp (le_trans hpk (Nat.le_add_right k _))
  obtain ⟨c, hc_pos, hG_ev⟩ := selberg_G_mertens_lower_bound hk hW hW_k
  refine ⟨1 / c + 2, by positivity, ?_⟩
  filter_upwards [hG_ev, 𝒱 (max 2 (2 * (W * (4 * k) ^ k) ^ 4))] with N hG_lb hNbig
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hNbig
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hWposR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  set z : ℕ := 𝒧 (𝒧 (𝒧 N))
  have hz1 : 1 ≤ z := by
    have h1 : 1 ≤ 𝒧 N := 𝓼.mpr (by omega)
    have h2 : 1 ≤ 𝒧 (𝒧 N) := 𝓼.mpr (by omega)
    exact 𝓼.mpr (by omega)
  set S : Finset ℕ := (𝒪 1 z).filter (fun d => Squarefree d ∧ 𝒤 d W)
  set G : ℝ := ∑ d ∈ S, selbergG k d
  obtain ⟨hG_pos, lam, hlam1, hlam_bd, hquad_eq⟩ := selberg_optimal_weights hk hz1 hW_k
  set S_N : Finset ℕ := (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  have hSN_sub : S_N ⊆ 𝒣 0 N := 𝓈 _ _
  have hS_le : ∀ d ∈ S, d ≤ z := fun d hd => (𝒦.mp (𝒝.mp hd).1).2
  have h1S : 1 ∈ S :=
    𝒝.mpr ⟨𝒦.mpr ⟨le_rfl, hz1⟩, squarefree_one, 𝕂 _⟩
  have hfilt_pr :
      (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r ∧ ∀ i : Fin k, (n + m i).Prime) =
        S_N.filter (fun n => ∀ i : Fin k, (n + m i).Prime) := by
    dsimp only [S_N]
    rw [𝔳]
  have hcard_le :
      (((𝒣 0 N).filter (fun n : ℕ =>
        (n : ZMod W) = r ∧ ∀ i : Fin k, (n + m i).Prime)).card : ℝ) ≤
      (z : ℝ) + ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        lam d₁ * lam d₂ *
          (((𝒣 0 N).filter (fun n : ℕ =>
            (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ) := by
    rw [hfilt_pr]
    calc
      ((S_N.filter (fun n => ∀ i : Fin k, (n + m i).Prime)).card : ℝ)
          ≤ (z : ℝ) + ∑ n ∈ S_N,
              (∑ d ∈ S.filter (fun d => d ∣ ∏ i : Fin k, (n + m i)), lam d) ^ 2 :=
            card_prime_tuples_le_small_add_selberg hSN_sub hz1 hS_le h1S hlam1
      _ = (z : ℝ) + ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            lam d₁ * lam d₂ *
              ((S_N.filter (fun n => Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ) := by
            rw [selberg_quadratic_expansion]
      _ = (z : ℝ) + ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            lam d₁ * lam d₂ *
              (((𝒣 0 N).filter (fun n : ℕ =>
                (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ) := by
            congr 1
            apply 𝒢 rfl
            intro d₁ _
            apply 𝒢 rfl
            intro d₂ _
            congr 2
            dsimp only [S_N]
            rw [𝔳]
  set cN : ℝ := (W : ℝ) / (N : ℝ) * (𝒡 ((N : ℝ) + 2)) ^ k
  have hlog_nn : 0 ≤ 𝒡 ((N : ℝ) + 2) := 𝓧 (by linarith [𝒺 (α := ℝ) N])
  have hcN0 : 0 ≤ cN := mul_nonneg (div_nonneg hWposR.le hNpos.le) (pow_nonneg hlog_nn k)
  have hasymp : cN * (z : ℝ) ^ 4 ≤ 1 := remainder_asymptotic_le_one hk hNbig
  have hsmall : cN * (z : ℝ) ≤ 1 := by
    have hz1R : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    have hz_le_z4 : (z : ℝ) ≤ (z : ℝ) ^ 4 := by
      calc
        (z : ℝ) = (z : ℝ) * 1 ^ 3 := by ring
        _ ≤ (z : ℝ) * (z : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hz1R 3) (by positivity)
        _ = (z : ℝ) ^ 4 := by ring
    exact le_trans (mul_le_mul_of_nonneg_left hz_le_z4 hcN0) hasymp
  have hterm_rem : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
      |((((𝒣 0 N).filter (fun n : ℕ =>
          (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ) -
        ((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
          ((k : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card))| ≤ (z : ℝ) ^ 2 := by
    intro d₁ hd₁ d₂ hd₂
    have hd₁_icc := 𝒦.mp (𝒝.mp hd₁).1
    have hd₂_icc := 𝒦.mp (𝒝.mp hd₂).1
    have hd₁_rest := (𝒝.mp hd₁).2
    have hd₂_rest := (𝒝.mp hd₂).2
    set q := Nat.lcm d₁ d₂
    have hq_pos : 0 < q := Nat.lcm_pos hd₁_icc.1 hd₂_icc.1
    have hq_sqf : Squarefree q := squarefree_lcm hd₁_rest.1 hd₂_rest.1
    have hq_cop : 𝒤 q W :=
      (hd₁_rest.2.mul_left hd₂_rest.2).coprime_dvd_left (𝓷 d₁ d₂)
    have hM_pos : 0 < W * q := 𝓱 hW hq_pos
    have hper : ∀ n : ℕ,
        ((n : ZMod W) = r ∧ q ∣ ∏ i : Fin k, (n + m i)) ↔
        (((n % (W * q) : ℕ) : ZMod W) = r ∧ q ∣ ∏ i : Fin k, (n % (W * q) + m i)) := by
      intro n
      have hdiv_mod := 𝓊 n (W * q)
      have hzmod : ((n % (W * q) : ℕ) : ZMod W) = (n : ZMod W) := by
        have hcast : ((W * q * (n / (W * q)) + n % (W * q) : ℕ) : ZMod W) = (n : ZMod W) := by
          rw [hdiv_mod]
        rw [𝔄, 𝓫, 𝓫, 𝔔, zero_mul, zero_mul,
          zero_add] at hcast
        exact hcast
      have hmodeq : n % (W * q) ≡ n [MOD q] := by
        have h1 : q ∣ W * q * (n / (W * q)) := dvd_mul_of_dvd_left (dvd_mul_left q W) _
        have h2 : n % (W * q) + 0 ≡ n % (W * q) + W * q * (n / (W * q)) [MOD q] := 𝓠 _ (𝓔.mpr h1).symm
        rw [add_zero, add_comm, hdiv_mod] at h2
        exact h2
      rw [hzmod, 𝓨 (prod_shift_modeq m hmodeq) dvd_rfl]
    have hbound1 :=
      card_Ioc_periodic_sub_le N (W * q) hM_pos
        (fun n => (n : ZMod W) = r ∧ q ∣ ∏ i : Fin k, (n + m i)) hper
    rw [𝓫] at hbound1
    have hroots := card_roots_eq_pow_card_primeFactors m hinj hW hW_primes r hq_sqf hq_cop
    rw [hroots] at hbound1
    push_cast at hbound1
    have hpow_le_q : k ^ q.primeFactors.card ≤ q :=
      pow_card_primeFactors_le_self hq_sqf (fun p hp => lt_of_mem_primeFactors_of_coprime hW_k hq_cop hp)
    have hq_le : q ≤ z * z := by
      calc
        q ≤ d₁ * d₂ := 𝓦 (𝓱 hd₁_icc.1 hd₂_icc.1) (𝓷 d₁ d₂)
        _ ≤ z * z := 𝓬 hd₁_icc.2 hd₂_icc.2
    have hpow_leR : (k : ℝ) ^ q.primeFactors.card ≤ (z : ℝ) ^ 2 := by
      have : k ^ q.primeFactors.card ≤ z ^ 2 := by
        calc
          k ^ q.primeFactors.card ≤ q := hpow_le_q
          _ ≤ z * z := hq_le
          _ = z ^ 2 := (sq z).symm
      exact_mod_cast this
    exact le_trans hbound1 hpow_leR
  have hsum_le :
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        lam d₁ * lam d₂ *
          (((𝒣 0 N).filter (fun n : ℕ =>
            (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ) ≤
      (∑ d₁ ∈ S, ∑ d₂ ∈ S,
        lam d₁ * lam d₂ *
          (((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
            ((k : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card))) +
      (∑ d₁ ∈ S, ∑ d₂ ∈ S, (z : ℝ) ^ 2) := by
    rw [← 𝔫]
    apply 𝒶
    intro d₁ hd₁
    rw [← 𝔫]
    apply 𝒶
    intro d₂ hd₂
    set A := (((𝒣 0 N).filter (fun n : ℕ =>
      (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ)
    set B := ((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
      ((k : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card)
    have hlam_prod : |lam d₁ * lam d₂| ≤ 1 := by
      rw [abs_mul]
      calc
        |lam d₁| * |lam d₂| ≤ 1 * 1 :=
          mul_le_mul (hlam_bd d₁) (hlam_bd d₂) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    have hrem : lam d₁ * lam d₂ * (A - B) ≤ (z : ℝ) ^ 2 := by
      calc
        lam d₁ * lam d₂ * (A - B) ≤ |lam d₁ * lam d₂ * (A - B)| := le_abs_self _
        _ = |lam d₁ * lam d₂| * |A - B| := abs_mul _ _
        _ ≤ 1 * |A - B| := mul_le_mul_of_nonneg_right hlam_prod (abs_nonneg _)
        _ = |A - B| := one_mul _
        _ ≤ (z : ℝ) ^ 2 := hterm_rem d₁ hd₁ d₂ hd₂
    linarith
  have hmain_eq :
      cN * ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        lam d₁ * lam d₂ *
          (((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
            ((k : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card)) =
      (𝒡 ((N : ℝ) + 2)) ^ k * (1 / G) := by
    rw [← hquad_eq]
    dsimp only [cN]
    rw [mul_comm ((W : ℝ) / (N : ℝ)), mul_assoc]
    congr 1
    rw [𝒵]
    apply 𝒢 rfl
    intro d₁ _
    rw [𝒵]
    apply 𝒢 rfl
    intro d₂ _
    have hWne : (W : ℝ) ≠ 0 := hWposR.ne'
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    field_simp [hWne, hNne]
  have hmain_le : (𝒡 ((N : ℝ) + 2)) ^ k * (1 / G) ≤ 1 / c := by
    rw [mul_one_div, div_le_div_iff₀ hG_pos hc_pos, one_mul]
    linarith
  have hrem_sum_le : ∑ _d₁ ∈ S, ∑ _d₂ ∈ S, (z : ℝ) ^ 2 ≤ (z : ℝ) ^ 4 := by
    have hScard : S.card ≤ z := by
      calc
        S.card ≤ (𝒪 1 z).card := 𝓍 (𝓈 _ _)
        _ = z := by simp
    have hScardR : (S.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hScard
    have hS2 : (S.card : ℝ) * (S.card : ℝ) ≤ (z : ℝ) * (z : ℝ) :=
      mul_le_mul hScardR hScardR (𝒺 _) (𝒺 _)
    simp only [𝔕, nsmul_eq_mul]
    calc
      (S.card : ℝ) * ((S.card : ℝ) * (z : ℝ) ^ 2)
          = ((S.card : ℝ) * (S.card : ℝ)) * (z : ℝ) ^ 2 := by ring
      _ ≤ ((z : ℝ) * (z : ℝ)) * (z : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hS2 (sq_nonneg _)
      _ = (z : ℝ) ^ 4 := by ring
  have hrem_total : cN * (∑ _d₁ ∈ S, ∑ _d₂ ∈ S, (z : ℝ) ^ 2) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hrem_sum_le hcN0) hasymp
  have hquad_total :
      cN * ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        lam d₁ * lam d₂ *
          (((𝒣 0 N).filter (fun n : ℕ =>
            (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ) ≤
      1 / c + 1 := by
    calc
      cN * ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          lam d₁ * lam d₂ *
            (((𝒣 0 N).filter (fun n : ℕ =>
              (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ)
          ≤ cN * ((∑ d₁ ∈ S, ∑ d₂ ∈ S,
              lam d₁ * lam d₂ *
                (((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
                  ((k : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card))) +
            (∑ _d₁ ∈ S, ∑ _d₂ ∈ S, (z : ℝ) ^ 2)) := mul_le_mul_of_nonneg_left hsum_le hcN0
      _ = cN * (∑ d₁ ∈ S, ∑ d₂ ∈ S,
              lam d₁ * lam d₂ *
                (((N : ℝ) / ((W : ℝ) * ((Nat.lcm d₁ d₂ : ℕ) : ℝ))) *
                  ((k : ℝ) ^ (Nat.lcm d₁ d₂).primeFactors.card))) +
          cN * (∑ _d₁ ∈ S, ∑ _d₂ ∈ S, (z : ℝ) ^ 2) := mul_add _ _ _
      _ ≤ 1 / c + 1 := by
            rw [hmain_eq]
            exact add_le_add hmain_le hrem_total
  have htotal :
      cN * (((𝒣 0 N).filter (fun n : ℕ =>
        (n : ZMod W) = r ∧ ∀ i : Fin k, (n + m i).Prime)).card : ℝ) ≤
      cN * (z : ℝ) + cN * ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        lam d₁ * lam d₂ *
          (((𝒣 0 N).filter (fun n : ℕ =>
            (n : ZMod W) = r ∧ Nat.lcm d₁ d₂ ∣ ∏ i : Fin k, (n + m i))).card : ℝ) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left hcard_le hcN0
  linarith

end SelbergKTuple
end kitSelberg


section higherOrderBoundaryH1

open Filter Finset ArithmeticFunction Complex
open scoped Topology

private lemma sum_Ioc_nonprime_vonMangoldt_eq_psi_sub_theta (M : ℕ) :
    ∑ u ∈ (𝒣 0 M).filter (fun u => ¬ u.Prime), 𝒜 u =
      Chebyshev.psi (M : ℝ) - Chebyshev.theta (M : ℝ) := by
  have hsplit := 𝓛 (𝒣 0 M) (fun u : ℕ => u.Prime)
    (fun u => 𝒜 u)
  have htheta :
      ∑ u ∈ (𝒣 0 M).filter (fun u : ℕ => u.Prime), 𝒜 u =
        Chebyshev.theta (M : ℝ) := by
    simp only [Chebyshev.theta, 𝓾]
    apply 𝒢 rfl
    intro u hu
    exact 𝕗 (𝒝.mp hu).2
  have hpsi : ∑ u ∈ 𝒣 0 M, 𝒜 u = Chebyshev.psi (M : ℝ) := by
    simp [Chebyshev.psi]
  linarith

private lemma sum_Ioc_nonprime_vonMangoldt_shift_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (c N : ℕ), c ≤ N →
      ∑ n ∈ (𝒣 0 N).filter (fun n => ¬ (n + c).Prime), 𝒜 (n + c) ≤ C₀ * 𝒯 (2 * (N : ℝ)) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max C 1, by positivity, ?_⟩
  intro c N hcN
  have hinj :
      𝓻 (fun n : ℕ => n + c)
        (((𝒣 0 N).filter (fun n => ¬ (n + c).Prime) : Finset ℕ) : Set ℕ) := by
    intro a _ b _ h
    exact 𝕃 h
  have hsub :
      ((𝒣 0 N).filter (fun n => ¬ (n + c).Prime)).image (fun n : ℕ => n + c) ⊆
        (𝒣 0 (N + c)).filter (fun u => ¬ u.Prime) := by
    intro u hu
    rcases 𝒲.mp hu with ⟨n, hn, rfl⟩
    rcases 𝒝.mp hn with ⟨hnIoc, hnp⟩
    rcases 𝓂.mp hnIoc with ⟨hn0, hnN⟩
    exact 𝒝.mpr ⟨𝓂.mpr ⟨by omega, by omega⟩, hnp⟩
  have hsum_le :
      ∑ n ∈ (𝒣 0 N).filter (fun n => ¬ (n + c).Prime), 𝒜 (n + c) ≤
      Chebyshev.psi ((N + c : ℕ) : ℝ) - Chebyshev.theta ((N + c : ℕ) : ℝ) := by
    rw [← 𝓭 hinj, ← sum_Ioc_nonprime_vonMangoldt_eq_psi_sub_theta]
    exact 𝒬 hsub
      (fun _ _ _ => 𝒰)
  have hNc : ((N + c : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have : N + c ≤ 2 * N := by omega
    exact_mod_cast this
  have hsqrt_le : 𝒯 ((N + c : ℕ) : ℝ) ≤ 𝒯 (2 * (N : ℝ)) := Ĉ hNc
  calc
    ∑ n ∈ (𝒣 0 N).filter (fun n => ¬ (n + c).Prime), 𝒜 (n + c)
        ≤ Chebyshev.psi ((N + c : ℕ) : ℝ) - Chebyshev.theta ((N + c : ℕ) : ℝ) := hsum_le
    _ ≤ C * 𝒯 ((N + c : ℕ) : ℝ) := hC ((N + c : ℕ) : ℝ)
    _ ≤ max C 1 * 𝒯 ((N + c : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (𝕓 _)
    _ ≤ max C 1 * 𝒯 (2 * (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)

private lemma eventually_log_pow_div_sqrt_le_one (d : ℕ) :
    ∀ᶠ N : ℕ in 𝓙, (𝒡 ((N : ℝ) + 2)) ^ d / 𝒯 (N : ℝ) ≤ 1 := by
  set a : ℝ := 4 * ((d : ℝ) + 1)
  have ha_pos : 0 < a := by positivity
  set N₀ : ℕ := max 2 ⌈(a ^ d) ^ 4 * 2⌉₊
  filter_upwards [𝒱 N₀] with N hN
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ceil : ⌈(a ^ d) ^ 4 * 2⌉₊ ≤ N := le_trans (le_max_right _ _) hN
  have hN_ge : (a ^ d) ^ 4 * 2 ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hN_ceil)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsqrt_pos : 0 < 𝒯 (N : ℝ) := 𝔨.mpr hNpos
  set x : ℝ := (N : ℝ) + 2
  have hx1 : (1 : ℝ) ≤ x := by dsimp [x]; linarith
  have hx_pos : (0 : ℝ) < x := by linarith
  have hlog_nn : 0 ≤ 𝒡 x := 𝓧 hx1
  have hlog_le : 𝒡 x ≤ a * x ^ a⁻¹ := by
    have h := Đ hx_pos.le (inv_pos.mpr ha_pos)
    rwa [div_inv_eq_mul, mul_comm] at h
  have hpow_le : (𝒡 x) ^ d ≤ a ^ d * x ^ (1 / 4 : ℝ) := by
    have h1 : (𝒡 x) ^ d ≤ (a * x ^ a⁻¹) ^ d := pow_le_pow_left₀ hlog_nn hlog_le d
    have h2 : (a * x ^ a⁻¹) ^ d = a ^ d * x ^ ((d : ℝ) * a⁻¹) := by
      rw [mul_pow, ← 𝓋 (x ^ a⁻¹), ← 𝓥 hx_pos.le, mul_comm a⁻¹]
    have hexp_le : (d : ℝ) * a⁻¹ ≤ 1 / 4 := by
      dsimp only [a]
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have h3 : x ^ ((d : ℝ) * a⁻¹) ≤ x ^ (1 / 4 : ℝ) := Č hx1 hexp_le
    calc
      (𝒡 x) ^ d ≤ (a * x ^ a⁻¹) ^ d := h1
      _ = a ^ d * x ^ ((d : ℝ) * a⁻¹) := h2
      _ ≤ a ^ d * x ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hx_le_2N : x ≤ 2 * (N : ℝ) := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    dsimp [x]
    linarith
  have hx_rpow_le : x ^ (1 / 4 : ℝ) ≤ (2 * (N : ℝ)) ^ (1 / 4 : ℝ) := 𝕌 hx_pos.le hx_le_2N (by norm_num)
  have hpow4 : (a ^ d * (2 * (N : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 ≤ (𝒯 (N : ℝ)) ^ 4 := by
    have h2N_pow4 : ((2 * (N : ℝ)) ^ (1 / 4 : ℝ)) ^ 4 = 2 * (N : ℝ) := by
      rw [← 𝓋, ← 𝓥 (by positivity)]
      norm_num
    have hsqrt_pow4 : (𝒯 (N : ℝ)) ^ 4 = (N : ℝ) ^ 2 := by
      have : (𝒯 (N : ℝ)) ^ 4 = ((𝒯 (N : ℝ)) ^ 2) ^ 2 := by ring
      rw [this, ĉ hNpos.le]
    rw [mul_pow, h2N_pow4, hsqrt_pow4]
    have hmul : (a ^ d) ^ 4 * 2 * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right hN_ge hNpos.le
    nlinarith
  have hnum_le : a ^ d * (2 * (N : ℝ)) ^ (1 / 4 : ℝ) ≤ 𝒯 (N : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (𝕓 _) hpow4
  have hfinal : (𝒡 x) ^ d ≤ 𝒯 (N : ℝ) :=
    le_trans hpow_le (le_trans (mul_le_mul_of_nonneg_left hx_rpow_le (by positivity)) hnum_le)
  rw [div_le_one hsqrt_pos]
  exact hfinal

private lemma vonMangoldt_shift_le_two_log (c N n : ℕ) (hN2 : 2 ≤ N) (hcN : c ≤ N) (hnN : n ≤ N) :
    𝒜 (n + c) ≤ 2 * 𝒡 ((N : ℝ) + 2) := by
  have hle_log := 𝕖 (n := n + c)
  by_cases h0 : n + c = 0
  · rw [h0]
    simp only [𝕘]
    have : 0 ≤ 𝒡 ((N : ℝ) + 2) := 𝓧 (by linarith)
    linarith
  · have hpos : (0 : ℝ) < ((n + c : ℕ) : ℝ) := by exact_mod_cast (𝒷 h0)
    have hle_sq : ((n + c : ℕ) : ℝ) ≤ ((N : ℝ) + 2) ^ 2 := by
      have h1 : n + c ≤ 2 * N := by omega
      have h2 : ((n + c : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h1
      nlinarith
    calc
      𝒜 (n + c) ≤ 𝒡 ((n + c : ℕ) : ℝ) := hle_log
      _ ≤ 𝒡 (((N : ℝ) + 2) ^ 2) := 𝕙 hpos hle_sq
      _ = 2 * 𝒡 ((N : ℝ) + 2) := by rw [𝕠]; norm_num

private lemma selberg_vonMangoldt_prod_bound
    {k' : ℕ} (hk' : 1 ≤ k') (t : Fin k' → ℕ) (hinj : 𝓏 t)
    {W : ℕ} (hW : 0 < W)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ k' + 𝒞.sup t → p ∣ W)
    (r : ZMod W) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in 𝓙,
      (W : ℝ) / (N : ℝ) *
        ∑ n ∈ (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ∏ j : Fin k', 𝒜 (n + t j) ≤ C := by
  obtain ⟨Cs, hCs_pos, hCs_ev⟩ :=
    SelbergKTuple.selberg_ktuple_upper_bound hk' t hinj hW hW_primes r
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := sum_Ioc_nonprime_vonMangoldt_shift_le
  set M := 𝒞.sup t
  set C_np : ℝ := (W : ℝ) * (k' : ℝ) * C₀ * 2 ^ (k' - 1) * 𝒯 2
  refine ⟨2 ^ k' * Cs + C_np + 1, by positivity, ?_⟩
  filter_upwards [hCs_ev, eventually_log_pow_div_sqrt_le_one (k' - 1), 𝒱 (max 2 M)] with N hCsN hlogN hNbig
  have hN2 : 2 ≤ N := le_trans (le_max_left _ _) hNbig
  have hNM : M ≤ N := le_trans (le_max_right _ _) hNbig
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hlog_nn : 0 ≤ 𝒡 ((N : ℝ) + 2) := 𝓧 (by linarith)
  set A := (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  have hsplit := 𝓛 A
    (fun n => ∀ j : Fin k', (n + t j).Prime)
    (fun n => ∏ j : Fin k', 𝒜 (n + t j))
  have hprime_part :
      (W : ℝ) / (N : ℝ) *
        ∑ n ∈ A.filter (fun n => ∀ j : Fin k', (n + t j).Prime),
          ∏ j : Fin k', 𝒜 (n + t j) ≤ 2 ^ k' * Cs := by
    have hterm :
        ∀ n ∈ A.filter (fun n => ∀ j : Fin k', (n + t j).Prime),
          ∏ j : Fin k', 𝒜 (n + t j) ≤
            2 ^ k' * (𝒡 ((N : ℝ) + 2)) ^ k' := by
      intro n hn
      have hnN : n ≤ N := (𝓂.mp (𝒝.mp (𝒝.mp hn).1).1).2
      calc
        ∏ j : Fin k', 𝒜 (n + t j)
            ≤ ∏ _j : Fin k', (2 * 𝒡 ((N : ℝ) + 2)) := by
              apply 𝓵
              · intro j _; exact 𝒰
              · intro j _
                have htj : t j ≤ N := le_trans (𝓯 (𝒥 j)) hNM
                exact vonMangoldt_shift_le_two_log (t j) N n hN2 htj hnN
        _ = (2 * 𝒡 ((N : ℝ) + 2)) ^ k' := by simp
        _ = 2 ^ k' * (𝒡 ((N : ℝ) + 2)) ^ k' := mul_pow _ _ _
    have hfilt_eq :
        A.filter (fun n => ∀ j : Fin k', (n + t j).Prime) =
          (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r ∧ ∀ j : Fin k', (n + t j).Prime) := by
      dsimp only [A]
      ext n
      simp only [𝒝]
      tauto
    have hsum_le :
        ∑ n ∈ A.filter (fun n => ∀ j : Fin k', (n + t j).Prime),
          ∏ j : Fin k', 𝒜 (n + t j) ≤
        ((A.filter (fun n => ∀ j : Fin k', (n + t j).Prime)).card : ℝ) *
          (2 ^ k' * (𝒡 ((N : ℝ) + 2)) ^ k') := by
      calc
        ∑ n ∈ A.filter (fun n => ∀ j : Fin k', (n + t j).Prime),
            ∏ j : Fin k', 𝒜 (n + t j)
            ≤ ∑ _n ∈ A.filter (fun n => ∀ j : Fin k', (n + t j).Prime),
                (2 ^ k' * (𝒡 ((N : ℝ) + 2)) ^ k') := 𝒶 hterm
        _ = ((A.filter (fun n => ∀ j : Fin k', (n + t j).Prime)).card : ℝ) *
              (2 ^ k' * (𝒡 ((N : ℝ) + 2)) ^ k') := by simp
    calc
      (W : ℝ) / (N : ℝ) *
          ∑ n ∈ A.filter (fun n => ∀ j : Fin k', (n + t j).Prime),
            ∏ j : Fin k', 𝒜 (n + t j)
          ≤ (W : ℝ) / (N : ℝ) *
              (((A.filter (fun n => ∀ j : Fin k', (n + t j).Prime)).card : ℝ) *
                (2 ^ k' * (𝒡 ((N : ℝ) + 2)) ^ k')) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = 2 ^ k' *
            ((W : ℝ) / (N : ℝ) * (𝒡 ((N : ℝ) + 2)) ^ k' *
              (((𝒣 0 N).filter (fun n : ℕ =>
                (n : ZMod W) = r ∧ ∀ j : Fin k', (n + t j).Prime)).card : ℝ)) := by
            rw [hfilt_eq]; ring
      _ ≤ 2 ^ k' * Cs := mul_le_mul_of_nonneg_left hCsN (by positivity)
  have hnonprime_part :
      (W : ℝ) / (N : ℝ) *
        ∑ n ∈ A.filter (fun n => ¬ ∀ j : Fin k', (n + t j).Prime),
          ∏ j : Fin k', 𝒜 (n + t j) ≤ C_np := by
    have hterm_np :
        ∀ n ∈ A.filter (fun n => ¬ ∀ j : Fin k', (n + t j).Prime),
          ∏ j : Fin k', 𝒜 (n + t j) ≤
            (2 * 𝒡 ((N : ℝ) + 2)) ^ (k' - 1) *
              ∑ j : Fin k', if ¬ (n + t j).Prime then 𝒜 (n + t j) else 0 := by
      intro n hn
      have hnN : n ≤ N := (𝓂.mp (𝒝.mp (𝒝.mp hn).1).1).2
      have hnotall : ¬ ∀ j : Fin k', (n + t j).Prime := (𝒝.mp hn).2
      push Not at hnotall
      obtain ⟨j₀, hj₀⟩ := hnotall
      have hprod_split :
          ∏ j : Fin k', 𝒜 (n + t j) = 𝒜 (n + t j₀) *
              ∏ j ∈ (𝒞 : Finset (Fin k')).erase j₀, 𝒜 (n + t j) :=
        (𝖋 𝒞 (fun j => 𝒜 (n + t j))
          (𝒥 j₀)).symm
      have herase_le :
          ∏ j ∈ (𝒞 : Finset (Fin k')).erase j₀, 𝒜 (n + t j) ≤
            (2 * 𝒡 ((N : ℝ) + 2)) ^ (k' - 1) := by
        calc
          ∏ j ∈ (𝒞 : Finset (Fin k')).erase j₀, 𝒜 (n + t j)
              ≤ ∏ _j ∈ (𝒞 : Finset (Fin k')).erase j₀,
                  (2 * 𝒡 ((N : ℝ) + 2)) := by
                apply 𝓵
                · intro j _; exact 𝒰
                · intro j _
                  have htj : t j ≤ N := le_trans (𝓯 (𝒥 j)) hNM
                  exact vonMangoldt_shift_le_two_log (t j) N n hN2 htj hnN
          _ = (2 * 𝒡 ((N : ℝ) + 2)) ^ (((𝒞 : Finset (Fin k')).erase j₀).card) := by
                simp
          _ = (2 * 𝒡 ((N : ℝ) + 2)) ^ (k' - 1) := by
                rw [𝖚 (𝒥 j₀), 𝔖, 𝔓]
      have hsingle_le :
          𝒜 (n + t j₀) ≤
            ∑ j : Fin k', if ¬ (n + t j).Prime then 𝒜 (n + t j) else 0 := by
        have hmem := 𝔱
          (f := fun j : Fin k' => if ¬ (n + t j).Prime then 𝒜 (n + t j) else 0)
          (fun j _ => by split_ifs <;> [exact le_rfl; exact 𝒰])
          (𝒥 j₀)
        simpa [hj₀] using hmem
      rw [hprod_split]
      calc
        𝒜 (n + t j₀) *
            ∏ j ∈ (𝒞 : Finset (Fin k')).erase j₀, 𝒜 (n + t j)
            ≤ 𝒜 (n + t j₀) * (2 * 𝒡 ((N : ℝ) + 2)) ^ (k' - 1) :=
          mul_le_mul_of_nonneg_left herase_le 𝒰
        _ = (2 * 𝒡 ((N : ℝ) + 2)) ^ (k' - 1) * 𝒜 (n + t j₀) :=
          mul_comm _ _
        _ ≤ (2 * 𝒡 ((N : ℝ) + 2)) ^ (k' - 1) *
              ∑ j : Fin k', if ¬ (n + t j).Prime then 𝒜 (n + t j) else 0 :=
          mul_le_mul_of_nonneg_left hsingle_le (by positivity)
    have hsub_Ioc : A.filter (fun n => ¬ ∀ j : Fin k', (n + t j).Prime) ⊆ 𝒣 0 N :=
      Finset.Subset.trans (𝓈 _ _) (𝓈 _ _)
    have hsum_np_le :
        ∑ n ∈ A.filter (fun n => ¬ ∀ j : Fin k', (n + t j).Prime),
          ∏ j : Fin k', 𝒜 (n + t j) ≤
        (2 * 𝒡 ((N : ℝ) + 2)) ^ (k' - 1) * ((k' : ℝ) * (C₀ * 𝒯 (2 * (N : ℝ)))) := by
      calc
        ∑ n ∈ A.filter (fun n => ¬ ∀ j : Fin k', (n + t j).Prime),
            ∏ j : Fin k', 𝒜 (n + t j)
            ≤ ∑ n ∈ A.filter (fun n => ¬ ∀ j : Fin k', (n + t j).Prime),
                ((2 * 𝒡 ((N : ℝ) + 2)) ^ (k' - 1) *
                  ∑ j : Fin k', if ¬ (n + t j).Prime then 𝒜 (n + t j) else 0) := 𝒶 hterm_np
        _ = (2 * 𝒡 ((N : ℝ) + 2)) ^ (k' - 1) *
              ∑ n ∈ A.filter (fun n => ¬ ∀ j : Fin k', (n + t j).Prime),
                ∑ j : Fin k', if ¬ (n + t j).Prime then 𝒜 (n + t j) else 0 := by
              rw [← 𝒵]
        _ ≤ (2 * 𝒡 ((N : ℝ) + 2)) ^ (k' - 1) *
              ∑ n ∈ 𝒣 0 N,
                ∑ j : Fin k', if ¬ (n + t j).Prime then 𝒜 (n + t j) else 0 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply 𝒬 hsub_Ioc
              intro n _ _
              apply 𝓩
              intro j _
              split_ifs
              · exact le_rfl
              · exact 𝒰
        _ = (2 * 𝒡 ((N : ℝ) + 2)) ^ (k' - 1) *
              ∑ j : Fin k', ∑ n ∈ (𝒣 0 N).filter (fun n => ¬ (n + t j).Prime), 𝒜 (n + t j) := by
              congr 1
              rw [𝓇]
              apply 𝒢 rfl
              intro j _
              rw [𝒸]
        _ ≤ (2 * 𝒡 ((N : ℝ) + 2)) ^ (k' - 1) *
              ∑ _j : Fin k', (C₀ * 𝒯 (2 * (N : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply 𝒶
              intro j _
              exact hC₀ (t j) N (le_trans (𝓯 (𝒥 j)) hNM)
        _ = (2 * 𝒡 ((N : ℝ) + 2)) ^ (k' - 1) * ((k' : ℝ) * (C₀ * 𝒯 (2 * (N : ℝ)))) := by
              simp
    have hsqrt_div : 𝒯 (2 * (N : ℝ)) / (N : ℝ) = 𝒯 2 / 𝒯 (N : ℝ) := by
      rw [ć (by norm_num : (0 : ℝ) ≤ 2)]
      have hsq : 𝒯 (N : ℝ) * 𝒯 (N : ℝ) = (N : ℝ) := 𝕆 hNpos.le
      have hne : 𝒯 (N : ℝ) ≠ 0 := (𝔨.mpr hNpos).ne'
      field_simp [hne]
      linarith
    calc
      (W : ℝ) / (N : ℝ) *
          ∑ n ∈ A.filter (fun n => ¬ ∀ j : Fin k', (n + t j).Prime),
            ∏ j : Fin k', 𝒜 (n + t j)
          ≤ (W : ℝ) / (N : ℝ) *
              ((2 * 𝒡 ((N : ℝ) + 2)) ^ (k' - 1) *
                ((k' : ℝ) * (C₀ * 𝒯 (2 * (N : ℝ))))) :=
            mul_le_mul_of_nonneg_left hsum_np_le (by positivity)
      _ = (W : ℝ) * (k' : ℝ) * C₀ * 2 ^ (k' - 1) *
            ((𝒡 ((N : ℝ) + 2)) ^ (k' - 1) * (𝒯 (2 * (N : ℝ)) / (N : ℝ))) := by
            rw [mul_pow]; ring
      _ = C_np * ((𝒡 ((N : ℝ) + 2)) ^ (k' - 1) / 𝒯 (N : ℝ)) := by
            rw [hsqrt_div]; dsimp only [C_np]; ring
      _ ≤ C_np * 1 := mul_le_mul_of_nonneg_left hlogN (by positivity)
      _ = C_np := mul_one _
  calc
    (W : ℝ) / (N : ℝ) * ∑ n ∈ A, ∏ j : Fin k', 𝒜 (n + t j)
        = (W : ℝ) / (N : ℝ) *
            ∑ n ∈ A.filter (fun n => ∀ j : Fin k', (n + t j).Prime),
              ∏ j : Fin k', 𝒜 (n + t j) +
          (W : ℝ) / (N : ℝ) *
            ∑ n ∈ A.filter (fun n => ¬ ∀ j : Fin k', (n + t j).Prime),
              ∏ j : Fin k', 𝒜 (n + t j) := by
          rw [← hsplit, mul_add]
    _ ≤ 2 ^ k' * Cs + C_np := add_le_add hprime_part hnonprime_part
    _ ≤ 2 ^ k' * Cs + C_np + 1 := by linarith

private lemma abs_f_le_vonMangoldt_add_one {W : ℕ} (hW : 0 < W) (n : ℕ) :
    |(W.totient : ℝ) / (W : ℝ) * 𝒜 n - 1| ≤ 𝒜 n + 1 := by
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  have hα_le : (W.totient : ℝ) / (W : ℝ) ≤ 1 := by
    rw [div_le_one hWpos]
    exact_mod_cast Nat.totient_le W
  have hα_nn : 0 ≤ (W.totient : ℝ) / (W : ℝ) := by positivity
  have hΛ_nn : 0 ≤ 𝒜 n := 𝒰
  calc
    |(W.totient : ℝ) / (W : ℝ) * 𝒜 n - 1|
        ≤ |(W.totient : ℝ) / (W : ℝ) * 𝒜 n| + |(-1 : ℝ)| := by
          simpa [sub_eq_add_neg] using
            abs_add_le ((W.totient : ℝ) / (W : ℝ) * 𝒜 n) (-1)
    _ = (W.totient : ℝ) / (W : ℝ) * 𝒜 n + 1 := by
          rw [abs_of_nonneg (mul_nonneg hα_nn hΛ_nn), abs_neg, abs_one]
    _ ≤ 1 * 𝒜 n + 1 := by
          linarith [mul_le_mul_of_nonneg_right hα_le hΛ_nn]
    _ = 𝒜 n + 1 := by ring



private lemma sum_powerset_neg_one_pow {J : Type*} [DecidableEq J] (S : Finset J) :
    ∑ Z ∈ S.powerset, (-1 : ℂ) ^ Z.card = if S = ∅ then 1 else 0 := by
  have hprod : ∏ _j ∈ S, ((-1 : ℂ) + 1) = ∑ Z ∈ S.powerset, (-1 : ℂ) ^ Z.card := by
    rw [𝕑]
    apply 𝒢 rfl
    intro Z _
    simp
  rw [← hprod]
  by_cases hS : S = ∅
  · subst hS; simp
  · rw [if_neg hS]
    obtain ⟨j, hj⟩ := 𝓓.mpr hS
    exact 𝔶 hj (by ring)

private lemma sum_filter_exists_zero {J : Type*} [Fintype J] [DecidableEq J]
    (N : ℕ) (F : (J → Fin (N + 1)) → ℂ) :
    ∑ ξ ∈ (𝒞 : Finset (J → Fin (N + 1))).filter (fun ξ => ∃ j : J, (ξ j).val = 0), F ξ =
      - ∑ Z ∈ (𝒞 : Finset J).powerset.filter 𝒼,
          ((-1 : ℂ) ^ Z.card) *
            ∑ ξ ∈ (𝒞 : Finset (J → Fin (N + 1))).filter (fun ξ => ∀ j ∈ Z, (ξ j).val = 0), F ξ := by
  classical
  set P : Finset (Finset J) := (𝒞 : Finset J).powerset.filter 𝒼
  have hrhs :
      ∑ Z ∈ P, ((-1 : ℂ) ^ Z.card) *
          ∑ ξ ∈ (𝒞 : Finset (J → Fin (N + 1))).filter (fun ξ => ∀ j ∈ Z, (ξ j).val = 0), F ξ =
      ∑ ξ : J → Fin (N + 1),
        (∑ Z ∈ P, if (∀ j ∈ Z, (ξ j).val = 0) then (-1 : ℂ) ^ Z.card else 0) * F ξ := by
    calc
      ∑ Z ∈ P, ((-1 : ℂ) ^ Z.card) *
          ∑ ξ ∈ (𝒞 : Finset (J → Fin (N + 1))).filter (fun ξ => ∀ j ∈ Z, (ξ j).val = 0), F ξ
          = ∑ Z ∈ P, ∑ ξ : J → Fin (N + 1),
              (if (∀ j ∈ Z, (ξ j).val = 0) then (-1 : ℂ) ^ Z.card else 0) * F ξ := by
            apply 𝒢 rfl
            intro Z _
            rw [𝒸, 𝒵]
            apply 𝒢 rfl
            intro ξ _
            split_ifs <;> ring
      _ = ∑ ξ : J → Fin (N + 1), ∑ Z ∈ P,
            (if (∀ j ∈ Z, (ξ j).val = 0) then (-1 : ℂ) ^ Z.card else 0) * F ξ := 𝓇
      _ = ∑ ξ : J → Fin (N + 1),
            (∑ Z ∈ P, if (∀ j ∈ Z, (ξ j).val = 0) then (-1 : ℂ) ^ Z.card else 0) * F ξ := by
            apply 𝒢 rfl
            intro ξ _
            rw [𝔅]
  rw [hrhs, ← 𝕾, 𝒸]
  apply 𝒢 rfl
  intro ξ _
  set S : Finset J := 𝒞.filter (fun j : J => (ξ j).val = 0)
  have hfilter_eq :
      P.filter (fun Z => ∀ j ∈ Z, (ξ j).val = 0) = S.powerset.filter 𝒼 := by
    ext Z
    simp only [P, S, 𝒝, 𝒩, 𝖂, 𝒥,
      true_and]
    constructor
    · rintro ⟨⟨_, hZne⟩, hZ0⟩
      exact ⟨fun j hj => hZ0 j hj, hZne⟩
    · rintro ⟨hZ0, hZne⟩
      exact ⟨⟨fun _ _ => trivial, hZne⟩, fun j hj => hZ0 j hj⟩
  have hinner :
      ∑ Z ∈ P, (if (∀ j ∈ Z, (ξ j).val = 0) then (-1 : ℂ) ^ Z.card else 0) =
        ∑ Z ∈ S.powerset.filter 𝒼, (-1 : ℂ) ^ Z.card := by
    rw [← 𝒸, hfilter_eq]
  have hpow_split :
      S.powerset = insert ∅ (S.powerset.filter 𝒼) := by
    ext Z
    simp only [𝒩, 𝕅, 𝒝]
    constructor
    · intro hZS
      by_cases hZ : Z = ∅
      · exact Or.inl hZ
      · exact Or.inr ⟨hZS, 𝓓.mpr hZ⟩
    · rintro (rfl | ⟨hZS, _⟩)
      · exact 𝖏 S
      · exact hZS
  have hempty_not : (∅ : Finset J) ∉ S.powerset.filter 𝒼 := by
    simp
  have hsum_nonempty :
      1 + ∑ Z ∈ S.powerset.filter 𝒼, (-1 : ℂ) ^ Z.card =
        if S = ∅ then 1 else 0 := by
    have h1 := sum_powerset_neg_one_pow S
    rw [hpow_split, 𝕄 hempty_not] at h1
    simpa using h1
  rw [hinner]
  by_cases hex : ∃ j : J, (ξ j).val = 0
  · have hSne : S ≠ ∅ := by
      intro hS
      obtain ⟨j, hj⟩ := hex
      have hjS : j ∈ S := 𝒝.mpr ⟨𝒥 j, hj⟩
      rw [hS] at hjS
      exact 𝔇 j hjS
    rw [if_neg hSne] at hsum_nonempty
    rw [if_pos hex]
    have hval : ∑ Z ∈ S.powerset.filter 𝒼, (-1 : ℂ) ^ Z.card = -1 := by
      linear_combination hsum_nonempty
    rw [hval]
    ring
  · have hSe : S = ∅ := by
      ext j
      simp only [S, 𝒝, 𝒥, true_and, 𝔇, iff_false]
      intro hj
      exact hex ⟨j, hj⟩
    rw [if_pos hSe] at hsum_nonempty
    rw [if_neg hex]
    have hval : ∑ Z ∈ S.powerset.filter 𝒼, (-1 : ℂ) ^ Z.card = 0 := by
      linear_combination hsum_nonempty
    rw [hval]
    ring

private lemma card_erase_sdiff_eq {α : Type*} [DecidableEq α]
    (I : Finset α) (i₀ : α) (Z : Finset (I.erase i₀)) :
    (I.erase i₀).card = Z.card + ((I \ Z.image Subtype.val).erase i₀).card := by
  have hsub_eq : (I \ Z.image Subtype.val).erase i₀ = (I.erase i₀) \ Z.image Subtype.val := by
    ext x
    simp only [𝓄, 𝒴]
    tauto
  have hsub : Z.image Subtype.val ⊆ I.erase i₀ := by
    intro x hx
    rcases 𝒲.mp hx with ⟨j, _, rfl⟩
    exact j.2
  have hcard_img : (Z.image Subtype.val).card = Z.card := 𝖙 Z Subtype.val_injective
  rw [hsub_eq, ← hcard_img, add_comm, 𝖔 hsub]

private lemma mem_sdiff_image_erase {α : Type*} [DecidableEq α]
    (I : Finset α) (i₀ : α) (hi₀ : i₀ ∈ I) (Z : Finset (I.erase i₀)) :
    i₀ ∈ I \ Z.image Subtype.val := by
  refine 𝒴.mpr ⟨hi₀, ?_⟩
  intro hmem
  rcases 𝒲.mp hmem with ⟨j, _, hj⟩
  exact (𝓄.mp j.2).1 hj

private lemma sum_filter_forall_zero_eq {α : Type*} [DecidableEq α]
    (I : Finset α) (i₀ : α) (hi₀ : i₀ ∈ I)
    (N : ℕ) (A : Finset ℕ) (hA : A ⊆ 𝒣 0 N) (f : α → ℕ → ℝ)
    (Z : Finset (I.erase i₀)) :
    let I' : Finset α := I \ Z.image Subtype.val
    let E : α → ℂ → ℂ := fun i x =>
      ∑ n ∈ A, (f i n : ℂ) * 𝔭 (2 * Real.pi * 𝕣 * (x * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
    ∑ ξ ∈ (𝒞 : Finset ((I.erase i₀) → Fin (N + 1))).filter
        (fun ξ => ∀ j ∈ Z, (ξ j).val = 0),
        (∏ j : I.erase i₀, E j.1 ((ξ j).val : ℂ)) *
          starRingEnd ℂ (E i₀ (∑ j : I.erase i₀, ((ξ j).val : ℂ))) =
      (∏ j ∈ Z, E j.1 0) *
        (((N + 1 : ℕ) : ℂ) ^ (I'.erase i₀).card * ((∑ n ∈ A, ∏ i ∈ I', f i n : ℝ) : ℂ)) := by
  classical
  intro I' E
  let J := I.erase i₀
  let J' := I'.erase i₀
  have hi₀' : i₀ ∈ I' := mem_sdiff_image_erase I i₀ hi₀ Z
  have hmemJ' : ∀ j : J, j ∉ Z → j.1 ∈ J' := by
    intro j hj
    have hj_ne : j.1 ≠ i₀ := (𝓄.mp j.2).1
    have hj_I : j.1 ∈ I := (𝓄.mp j.2).2
    refine 𝓄.mpr ⟨hj_ne, 𝒴.mpr ⟨hj_I, ?_⟩⟩
    intro hmem
    rcases 𝒲.mp hmem with ⟨j', hj'Z, hj'eq⟩
    have : j' = j := Subtype.ext hj'eq
    subst this
    exact hj hj'Z
  have hmemJ : ∀ j' : J', j'.1 ∈ J := by
    intro j'
    have h1 := 𝓄.mp j'.2
    have h2 := 𝒴.mp h1.2
    exact 𝓄.mpr ⟨h1.1, h2.1⟩
  have hnotZ : ∀ j' : J', (⟨j'.1, hmemJ j'⟩ : J) ∉ Z := by
    intro j' hmem
    have h2 := (𝒴.mp (𝓄.mp j'.2).2).2
    exact h2 (𝒲.mpr ⟨⟨j'.1, hmemJ j'⟩, hmem, rfl⟩)
  let ext_ξ : (J' → Fin (N + 1)) → (J → Fin (N + 1)) := fun η j =>
    if hj : j ∈ Z then ⟨0, 𝕥 N⟩ else η ⟨j.1, hmemJ' j hj⟩
  have hbij :
      ∑ ξ ∈ (𝒞 : Finset (J → Fin (N + 1))).filter (fun ξ => ∀ j ∈ Z, (ξ j).val = 0),
          (∏ j : J, E j.1 ((ξ j).val : ℂ)) *
            starRingEnd ℂ (E i₀ (∑ j : J, ((ξ j).val : ℂ))) =
      ∑ η : J' → Fin (N + 1),
          (∏ j : J, E j.1 ((ext_ξ η j).val : ℂ)) *
            starRingEnd ℂ (E i₀ (∑ j : J, ((ext_ξ η j).val : ℂ))) := by
    symm
    refine 𝕐 ext_ξ ?_ ?_ ?_ ?_
    · intro η _
      refine 𝒝.mpr ⟨𝒥 _, fun j hj => ?_⟩
      simp [ext_ξ, hj]
    · intro η₁ _ η₂ _ h
      funext j'
      have hj := congrFun h ⟨j'.1, hmemJ j'⟩
      have hnz := hnotZ j'
      simpa [ext_ξ, hnz] using hj
    · intro ξ hξ
      have hξ0 : ∀ j ∈ Z, (ξ j).val = 0 := (𝒝.mp hξ).2
      refine ⟨fun j' => ξ ⟨j'.1, hmemJ j'⟩, 𝒥 _, ?_⟩
      funext j
      by_cases hj : j ∈ Z
      · simp only [ext_ξ, dif_pos hj]
        exact Fin.ext (hξ0 j hj).symm
      · simp [ext_ξ, hj]
    · intro η _
      rfl
  rw [hbij]
  have hterm : ∀ η : J' → Fin (N + 1),
      (∏ j : J, E j.1 ((ext_ξ η j).val : ℂ)) *
        starRingEnd ℂ (E i₀ (∑ j : J, ((ext_ξ η j).val : ℂ))) =
      (∏ j ∈ Z, E j.1 0) *
        ((∏ j' : J', E j'.1 ((η j').val : ℂ)) *
          starRingEnd ℂ (E i₀ (∑ j' : J', ((η j').val : ℂ)))) := by
    intro η
    have hprod_split :
        ∏ j : J, E j.1 ((ext_ξ η j).val : ℂ) =
          (∏ j ∈ Z, E j.1 0) * ∏ j' : J', E j'.1 ((η j').val : ℂ) := by
      have h1 := (𝖈 (𝒞 : Finset J)
        (fun j : J => j ∈ Z) (fun j : J => E j.1 ((ext_ξ η j).val : ℂ))).symm
      rw [h1]
      congr 1
      · have hfilt : (𝒞 : Finset J).filter (fun j : J => j ∈ Z) = Z := by
          ext j; simp
        rw [hfilt]
        apply 𝓖 rfl
        intro j hj
        simp [ext_ξ, hj]
      · symm
        refine 𝖆 (fun j' : J' => (⟨j'.1, hmemJ j'⟩ : J)) ?_ ?_ ?_ ?_
        · intro j' _
          exact 𝒝.mpr ⟨𝒥 _, hnotZ j'⟩
        · intro a _ b _ h
          exact Subtype.ext (congrArg (fun x : J => x.1) h)
        · intro j hj
          have hnz : j ∉ Z := (𝒝.mp hj).2
          exact ⟨⟨j.1, hmemJ' j hnz⟩, 𝒥 _, Subtype.ext rfl⟩
        · intro j' _
          simp only [ext_ξ, dif_neg (hnotZ j')]
    have hsum_split :
        ∑ j : J, ((ext_ξ η j).val : ℂ) = ∑ j' : J', ((η j').val : ℂ) := by
      have h1 := (𝓛 (𝒞 : Finset J)
        (fun j : J => j ∈ Z) (fun j : J => ((ext_ξ η j).val : ℂ))).symm
      rw [h1]
      have hzero : ∑ j ∈ (𝒞 : Finset J).filter (fun j : J => j ∈ Z),
          ((ext_ξ η j).val : ℂ) = 0 := by
        apply 𝔊
        intro j hj
        have hjZ : j ∈ Z := (𝒝.mp hj).2
        simp [ext_ξ, hjZ]
      rw [hzero, zero_add]
      symm
      refine 𝕐 (fun j' : J' => (⟨j'.1, hmemJ j'⟩ : J)) ?_ ?_ ?_ ?_
      · intro j' _
        exact 𝒝.mpr ⟨𝒥 _, hnotZ j'⟩
      · intro a _ b _ h
        exact Subtype.ext (congrArg (fun x : J => x.1) h)
      · intro j hj
        have hnz : j ∉ Z := (𝒝.mp hj).2
        exact ⟨⟨j.1, hmemJ' j hnz⟩, 𝒥 _, Subtype.ext rfl⟩
      · intro j' _
        simp only [ext_ξ, dif_neg (hnotZ j')]
    rw [hprod_split, hsum_split, mul_assoc]
  simp_rw [hterm]
  rw [← 𝒵]
  congr 1
  have hfour :=
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1.discrete_multilinear_fourier
      I' i₀ hi₀' N A hA f
  have hM0 : ((N + 1 : ℕ) : ℂ) ^ J'.card ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast 𝕚 N)
  have hfour' :
      ((N + 1 : ℕ) : ℂ) ^ J'.card * ((∑ n ∈ A, ∏ i ∈ I', f i n : ℝ) : ℂ) =
        ∑ η : J' → Fin (N + 1),
          (∏ j' : J', E j'.1 ((η j').val : ℂ)) *
            starRingEnd ℂ (E i₀ (∑ j' : J', ((η j').val : ℂ))) := by
    rw [hfour, ← mul_assoc, mul_one_div_cancel hM0, one_mul]
  exact hfour'.symm

private lemma bounded_f_prod
    {k : ℕ} (m : Fin (k + 2) → ℕ) (hinj : 𝓏 m)
    {W : ℕ} (hW : 0 < W)
    (hW_primes : ∀ p : ℕ, p.Prime → p ≤ (k + 2) + 𝒞.sup m → p ∣ W)
    (r : ZMod W) (I' : Finset (Fin (k + 2))) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in 𝓙,
      |(W : ℝ) / (N : ℝ) *
        ∑ n ∈ (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ∏ i ∈ I', ((W.totient : ℝ) / (W : ℝ) * 𝒜 (n + m i) - 1)| ≤ C := by
  classical
  have hsub_bound : ∀ T ∈ I'.powerset,
      ∃ C_T : ℝ, 0 < C_T ∧ ∀ᶠ N : ℕ in 𝓙,
        (W : ℝ) / (N : ℝ) *
          ∑ n ∈ (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ∏ i ∈ T, 𝒜 (n + m i) ≤ C_T := by
    intro T _
    by_cases hT : T.Nonempty
    · let k' : ℕ := T.card
      have hk' : 1 ≤ k' := 𝒼.card_pos hT
      let e : Fin k' ≃ T := T.equivFin.symm
      let t : Fin k' → ℕ := fun j => m (e j).1
      have ht_inj : 𝓏 t := fun a b hab =>
        e.injective (Subtype.ext (hinj hab))
      have hk'_le : k' ≤ k + 2 := by
        calc
          k' = T.card := rfl
          _ ≤ (𝒞 : Finset (Fin (k + 2))).card := 𝓍 (𝔹 T)
          _ = k + 2 := by simp
      have hsup_le : 𝒞.sup t ≤ 𝒞.sup m := by
        rw [𝕻]
        intro j _
        exact 𝓯 (𝒥 (e j).1)
      obtain ⟨CT, hCT_pos, hCT_ev⟩ :=
        selberg_vonMangoldt_prod_bound hk' t ht_inj hW
          (fun p hp hle => hW_primes p hp (by omega)) r
      refine ⟨CT, hCT_pos, ?_⟩
      filter_upwards [hCT_ev] with N hN
      have hprod_eq : ∀ n : ℕ,
          ∏ i ∈ T, 𝒜 (n + m i) =
            ∏ j : Fin k', 𝒜 (n + t j) := by
        intro n
        rw [← 𝖊 T]
        exact (𝕯 e _ _ (fun j => rfl)).symm
      simpa only [hprod_eq] using hN
    · have hTe : T = ∅ := 𝔒.mp hT
      subst hTe
      refine ⟨(W : ℝ) + 1, by positivity, ?_⟩
      filter_upwards [𝒱 1] with N hN1
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
      set A := (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
      have hA_card : (A.card : ℝ) ≤ (N : ℝ) := by
        have hle : A.card ≤ N := by
          calc
            A.card ≤ (𝒣 0 N).card := 𝓍 (𝓈 _ _)
            _ = N := by simp
        exact_mod_cast hle
      have hsum : ∑ _n ∈ A, (1 : ℝ) = (A.card : ℝ) := by simp
      simp only [𝔏, hsum]
      calc
        (W : ℝ) / (N : ℝ) * (A.card : ℝ) ≤ (W : ℝ) / (N : ℝ) * (N : ℝ) :=
          mul_le_mul_of_nonneg_left hA_card (by positivity)
        _ = (W : ℝ) := div_mul_cancel₀ _ hNpos.ne'
        _ ≤ (W : ℝ) + 1 := by linarith
  choose C_T hC_T_pos hC_T_ev using hsub_bound
  refine ⟨(∑ T ∈ I'.powerset.attach, C_T T.1 T.2) + 1, ?_, ?_⟩
  · have hsum_nn : 0 ≤ ∑ T ∈ I'.powerset.attach, C_T T.1 T.2 := 𝓩 (fun T _ => (hC_T_pos T.1 T.2).le)
    linarith
  · have hall : ∀ᶠ N : ℕ in 𝓙,
        ∀ T ∈ I'.powerset.attach,
          (W : ℝ) / (N : ℝ) *
            ∑ n ∈ (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              ∏ i ∈ T.1, 𝒜 (n + m i) ≤ C_T T.1 T.2 := 𝔘 I'.powerset.attach |>.mpr (fun T _ => hC_T_ev T.1 T.2)
    filter_upwards [hall, 𝒱 1] with N hN hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    set A := (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (W : ℝ) / (N : ℝ))]
    have hsum_le :
        |∑ n ∈ A, ∏ i ∈ I', ((W.totient : ℝ) / (W : ℝ) * 𝒜 (n + m i) - 1)| ≤
          ∑ T ∈ I'.powerset, ∑ n ∈ A, ∏ i ∈ T, 𝒜 (n + m i) := by
      calc
        |∑ n ∈ A, ∏ i ∈ I', ((W.totient : ℝ) / (W : ℝ) * 𝒜 (n + m i) - 1)|
            ≤ ∑ n ∈ A, |∏ i ∈ I', ((W.totient : ℝ) / (W : ℝ) * 𝒜 (n + m i) - 1)| := 𝖞 _ _
        _ = ∑ n ∈ A, ∏ i ∈ I', |(W.totient : ℝ) / (W : ℝ) * 𝒜 (n + m i) - 1| := by
              apply 𝒢 rfl; intro n _; exact 𝖟 _ _
        _ ≤ ∑ n ∈ A, ∏ i ∈ I', (𝒜 (n + m i) + 1) := by
              apply 𝒶; intro n _
              apply 𝓵 (fun i _ => abs_nonneg _)
                (fun i _ => abs_f_le_vonMangoldt_add_one hW (n + m i))
        _ = ∑ n ∈ A, ∑ T ∈ I'.powerset, ∏ i ∈ T, 𝒜 (n + m i) := by
              apply 𝒢 rfl; intro n _
              rw [𝕑]
              apply 𝒢 rfl; intro T _; simp
        _ = ∑ T ∈ I'.powerset, ∑ n ∈ A, ∏ i ∈ T, 𝒜 (n + m i) := 𝓇
    calc
      (W : ℝ) / (N : ℝ) *
          |∑ n ∈ A, ∏ i ∈ I', ((W.totient : ℝ) / (W : ℝ) * 𝒜 (n + m i) - 1)|
          ≤ (W : ℝ) / (N : ℝ) *
              ∑ T ∈ I'.powerset, ∑ n ∈ A, ∏ i ∈ T, 𝒜 (n + m i) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = ∑ T ∈ I'.powerset, (W : ℝ) / (N : ℝ) *
            ∑ n ∈ A, ∏ i ∈ T, 𝒜 (n + m i) := 𝒵 _ _ _
      _ = ∑ T ∈ I'.powerset.attach, (W : ℝ) / (N : ℝ) *
            ∑ n ∈ A, ∏ i ∈ T.1, 𝒜 (n + m i) :=
            (𝖁 I'.powerset _).symm
      _ ≤ ∑ T ∈ I'.powerset.attach, C_T T.1 T.2 := 𝒶 (fun T hT => hN T hT)
      _ ≤ (∑ T ∈ I'.powerset.attach, C_T T.1 T.2) + 1 := by linarith

private lemma tendsto_E0_norm_div_succ {W : ℕ} (hW : 0 < W) (r : ZMod W) (c : ℕ)
    (hu : IsUnit (r + (c : ZMod W))) :
    Tendsto (fun N : ℕ =>
      ‖(∑ n ∈ (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (((W.totient : ℝ) / (W : ℝ) * 𝒜 (n + c) - 1 : ℝ) : ℂ)) /
        ((N + 1 : ℕ) : ℂ)‖) atTop (𝓝 0) := by
  have hAP : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.H1 := by
    intro q hq a ha
    have : NeZero q := ⟨hq.ne'⟩
    have hT : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (𝕜.mpr hq).ne'
    have h := ((OMAPNT.tendsto_psiAP a ha).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (q.totient : ℝ)
    rw [mul_inv_cancel₀ hT] at h
    refine h.congr' ?_
    filter_upwards with N
    simp only [𝕮, OMAPNT.psiAP, 𝓾, OMAPNT.Icc_one_eq_Ioc_zero,
      𝒜.residueClass, Set.indicator, Set.mem_ofPred_eq, 𝒸, mul_div_assoc, div_mul_eq_mul_div]
  have hWne : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have h1 := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.tendsto_shift_psiAP
    hAP W hW r c hu
  have h2 := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.tendsto_residue_class_density
    W hW r
  have hsub := (h1.sub h2).const_mul (1 / (W : ℝ))
  rw [sub_self, mul_zero] at hsub
  have hreal : Tendsto (fun N : ℕ =>
      (∑ n ∈ (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
        ((W.totient : ℝ) / (W : ℝ) * 𝒜 (n + c) - 1)) / (N : ℝ))
      atTop (𝓝 0) := by
    refine hsub.congr' ?_
    filter_upwards with N
    rw [𝕼, ← 𝒵, 𝔕, nsmul_eq_mul, mul_one]
    field_simp [hWne]
  have habs : Tendsto (fun N : ℕ =>
      |∑ n ∈ (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
        ((W.totient : ℝ) / (W : ℝ) * 𝒜 (n + c) - 1)| / (N : ℝ))
      atTop (𝓝 0) := by
    have hnorm := hreal.abs
    rw [abs_zero] at hnorm
    refine hnorm.congr' ?_
    filter_upwards [𝒱 1] with N hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    rw [abs_div, abs_of_pos hNpos]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ habs
  filter_upwards [𝒱 1] with N hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hNle : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
  rw [norm_div, ← 𝕰, 𝒾, 𝒽, 𝕳]
  exact div_le_div_of_nonneg_left (abs_nonneg _) hNpos hNle

end higherOrderBoundaryH1

theorem OMA.solution :
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro k m _ _ hinj _ I _ i₀ hi₀ ε hε
  classical
  set M : ℕ := (k + 2) + 𝒞.sup m
  let P_prime : ℕ → Prop := fun p => p.Prime ∧ 3 ≤ p
  let s₀ : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} :=
    ((𝒨 (M + 1)).filter P_prime).attach.image
      (fun x => ⟨x.1, by exact (𝒝.mp x.2).2⟩)
  filter_upwards [𝒱 s₀] with s hs
  intro W r hr
  have hW : 0 < W := by
    change 0 < 2 * ∏ q ∈ s, (q : ℕ)
    have hprod : 0 < ∏ q ∈ s, (q : ℕ) := 𝔂 fun q _ => q.2.1.pos
    omega
  have hW_primes : ∀ p : ℕ, p.Prime → p ≤ M → p ∣ W := by
    intro p hp hpM
    change p ∣ 2 * ∏ q ∈ s, (q : ℕ)
    by_cases hp2 : p = 2
    · subst hp2
      exact dvd_mul_right 2 _
    · have hp3 : 3 ≤ p := by
        have := hp.two_le
        omega
      let q : {q : ℕ // q.Prime ∧ 3 ≤ q} := ⟨p, hp, hp3⟩
      have hqs₀ : q ∈ s₀ := by
        dsimp only [s₀]
        refine 𝒲.mpr ?_
        have hmem : p ∈ (𝒨 (M + 1)).filter P_prime :=
          𝒝.mpr ⟨𝒭.mpr (by omega), hp, hp3⟩
        exact ⟨⟨p, hmem⟩, 𝖍 _ _, rfl⟩
      have hqs : q ∈ s := hs hqs₀
      exact dvd_mul_of_dvd_right
        (𝔬 (fun q : {q : ℕ // q.Prime ∧ 3 ≤ q} => (q : ℕ)) hqs) 2
  set J := I.erase i₀
  set P : Finset (Finset J) := (𝒞 : Finset J).powerset.filter 𝒼
  set δ : ℝ := ε / ((P.card : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  set f : Fin (k + 2) → ℕ → ℝ := fun i n =>
    (W.totient : ℝ) / (W : ℝ) * 𝒜 (n + m i) - 1
  have hZ_small : ∀ Z ∈ P,
      ∀ᶠ N : ℕ in 𝓙,
        let A := (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
        let I' := I \ Z.image Subtype.val
        (∏ j ∈ Z, ‖(∑ n ∈ A, (f j.1 n : ℂ)) / ((N + 1 : ℕ) : ℂ)‖) *
          |(W : ℝ) / (N : ℝ) * ∑ n ∈ A, ∏ i ∈ I', f i n| < δ := by
    intro Z hZP
    have hZne : Z.Nonempty := (𝒝.mp hZP).2
    set I' := I \ Z.image Subtype.val
    obtain ⟨CZ, hCZ_pos, hCZ_ev⟩ := bounded_f_prod m hinj hW hW_primes r I'
    have hprod_zero :
        ā (fun N : ℕ =>
          ∏ j ∈ Z, ‖(∑ n ∈ (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (f j.1 n : ℂ)) / ((N + 1 : ℕ) : ℂ)‖) 𝓙 (nhds 0) := by
      have h0 : (∏ _j ∈ Z, (0 : ℝ)) = 0 := by
        obtain ⟨j₀, hj₀⟩ := hZne
        exact 𝔶 hj₀ rfl
      rw [← h0]
      exact tendsto_finsetProd Z (fun j _ => tendsto_E0_norm_div_succ hW r (m j.1) (hr j.1))
    have hprod_small :
        ∀ᶠ N : ℕ in 𝓙,
          ∏ j ∈ Z, ‖(∑ n ∈ (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (f j.1 n : ℂ)) / ((N + 1 : ℕ) : ℂ)‖ < δ / CZ :=
      hprod_zero.eventually (gt_mem_nhds (div_pos hδ_pos hCZ_pos))
    filter_upwards [hCZ_ev, hprod_small] with N hCZ_N hprod_N
    have hprod_nn : 0 ≤ ∏ j ∈ Z, ‖(∑ n ∈ (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
        (f j.1 n : ℂ)) / ((N + 1 : ℕ) : ℂ)‖ := 𝔋 (fun _ _ => norm_nonneg _)
    calc
      (∏ j ∈ Z, ‖(∑ n ∈ (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (f j.1 n : ℂ)) / ((N + 1 : ℕ) : ℂ)‖) *
        |(W : ℝ) / (N : ℝ) *
          ∑ n ∈ (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r), ∏ i ∈ I', f i n|
          ≤ (∏ j ∈ Z, ‖(∑ n ∈ (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (f j.1 n : ℂ)) / ((N + 1 : ℕ) : ℂ)‖) * CZ :=
            mul_le_mul_of_nonneg_left hCZ_N hprod_nn
      _ < (δ / CZ) * CZ := mul_lt_mul_of_pos_right hprod_N hCZ_pos
      _ = δ := div_mul_cancel₀ δ hCZ_pos.ne'
  have hall_Z := (𝔘 P).mpr hZ_small
  filter_upwards [hall_Z, 𝒱 1] with N hN_Z hN1
  set A := (𝒣 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set E : Fin (k + 2) → ℂ → ℂ := fun i x =>
    ∑ n ∈ A, (f i n : ℂ) * 𝔭 (2 * Real.pi * 𝕣 * (x * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
  have hE0 : ∀ i : Fin (k + 2), E i 0 = ∑ n ∈ A, (f i n : ℂ) := by
    intro i; simp [E]
  have hM0 : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast 𝕚 N
  have hIE := sum_filter_exists_zero N (fun ξ : J → Fin (N + 1) =>
    (∏ j : J, E j.1 ((ξ j).val : ℂ)) *
      starRingEnd ℂ (E i₀ (∑ j : J, ((ξ j).val : ℂ))))
  have hgoal_rw :
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ J.card)) *
        ∑ ξ ∈ (𝒞 : Finset (J → Fin (N + 1))).filter (fun ξ => ∃ j : J, (ξ j).val = 0),
          (∏ j : J, E j.1 ((ξ j).val : ℂ)) *
            starRingEnd ℂ (E i₀ (∑ j : J, ((ξ j).val : ℂ))) =
      - ∑ Z ∈ P, ((-1 : ℂ) ^ Z.card) *
          (((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ J.card)) *
            ∑ ξ ∈ (𝒞 : Finset (J → Fin (N + 1))).filter (fun ξ => ∀ j ∈ Z, (ξ j).val = 0),
              (∏ j : J, E j.1 ((ξ j).val : ℂ)) *
                starRingEnd ℂ (E i₀ (∑ j : J, ((ξ j).val : ℂ)))) := by
    rw [hIE, mul_neg, 𝒵]
    congr 1
    apply 𝒢 rfl
    intro Z _
    ring
  change ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ J.card)) *
        ∑ ξ ∈ (𝒞 : Finset (J → Fin (N + 1))).filter (fun ξ => ∃ j : J, (ξ j).val = 0),
          (∏ j : J, E j.1 ((ξ j).val : ℂ)) *
            starRingEnd ℂ (E i₀ (∑ j : J, ((ξ j).val : ℂ)))‖ < ε
  rw [hgoal_rw, norm_neg]
  calc
    ‖∑ Z ∈ P, ((-1 : ℂ) ^ Z.card) *
        (((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ J.card)) *
          ∑ ξ ∈ (𝒞 : Finset (J → Fin (N + 1))).filter (fun ξ => ∀ j ∈ Z, (ξ j).val = 0),
            (∏ j : J, E j.1 ((ξ j).val : ℂ)) *
              starRingEnd ℂ (E i₀ (∑ j : J, ((ξ j).val : ℂ))))‖
        ≤ ∑ Z ∈ P, ‖((-1 : ℂ) ^ Z.card) *
            (((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ J.card)) *
              ∑ ξ ∈ (𝒞 : Finset (J → Fin (N + 1))).filter (fun ξ => ∀ j ∈ Z, (ξ j).val = 0),
                (∏ j : J, E j.1 ((ξ j).val : ℂ)) *
                  starRingEnd ℂ (E i₀ (∑ j : J, ((ξ j).val : ℂ))))‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _Z ∈ P, δ := by
          apply 𝒶
          intro Z hZP
          set I' := I \ Z.image Subtype.val
          have hslice := sum_filter_forall_zero_eq I i₀ hi₀ N A (𝓈 _ _) f Z
          have hcard := card_erase_sdiff_eq I i₀ Z
          have hMJ'0 : ((N + 1 : ℕ) : ℂ) ^ (I'.erase i₀).card ≠ 0 := pow_ne_zero _ hM0
          have hnorm_term :
              ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ J.card)) *
                ∑ ξ ∈ (𝒞 : Finset (J → Fin (N + 1))).filter (fun ξ => ∀ j ∈ Z, (ξ j).val = 0),
                  (∏ j : J, E j.1 ((ξ j).val : ℂ)) *
                    starRingEnd ℂ (E i₀ (∑ j : J, ((ξ j).val : ℂ))) =
              (∏ j ∈ Z, (E j.1 0 / ((N + 1 : ℕ) : ℂ))) *
                (((W : ℝ) / (N : ℝ) * ∑ n ∈ A, ∏ i ∈ I', f i n : ℝ) : ℂ) := by
            rw [hslice, hcard, pow_add, 𝓿, 𝒻, 𝕱, 𝕲, 𝔧, 𝔧]
            field_simp [hMJ'0]
            dsimp only [E, I']
            simp only [mul_zero, zero_mul, zero_div]
            rfl
          rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hnorm_term, norm_mul,
            norm_prod, 𝒾, 𝒽]
          simp_rw [hE0]
          exact (hN_Z Z hZP).le
    _ = (P.card : ℝ) * δ := by simp
    _ < ε := by
          dsimp only [δ]
          have hpos : (0 : ℝ) < (P.card : ℝ) + 1 := by positivity
          rw [mul_div_assoc', div_lt_iff₀ hpos]
          nlinarith

