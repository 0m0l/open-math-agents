import OMAStatements.S_oeis_a106628
open ArithmeticFunction renaming prodPrimeFactors_apply → 𝓒,prodPrimeFactors → 𝓜,moebius_apply_of_squarefree → 𝓷,zeta → 𝔑,zeta_apply → 𝕦,one_apply → 𝕨,mul_apply → 𝕩,moebius_mul_coe_zeta → 𝕪,isMultiplicative_moebius → 𝕫
open ArithmeticFunction.IsMultiplicative renaming prodPrimeFactors → 𝓚
open Complex renaming norm_real → 𝓉,re → 𝓼,measurable_ofReal → 𝔀,im → 𝔇,norm_I → 𝕢,norm_exp → 𝖆,integral_boundary_rect_eq_zero_of_differentiableOn → 𝖇,ext → 𝖈,exp → 𝖉,dist_eq → 𝖊,continuous_re → 𝖋
open Filter renaming atTop → 𝓣,Tendsto → 𝓰,eventually_gt_atTop → 𝔥,tendsto_id → 𝕔,tendsto_congr' → ć,tendsto_atTop_add_const_right → Ĉ
open Finset renaming mem_filter → 𝒜,Icc → 𝒢,mem_Icc → 𝒥,sum_le_sum_of_subset_of_nonneg → 𝒦,sum_congr → 𝒬,Ico → 𝒱,sum_le_sum → 𝒷,squarefree_prod_of_pairwise_isCoprime → 𝓂,prod_dvd_prod_of_subset → 𝓆,mem_Ico → 𝓇,mem_image → 𝓋,mul_sum → 𝓍,univ → 𝓐,disjoint_left → 𝓑,card_le_card → 𝓔,mem_coe → 𝓖,prod_nonneg → 𝓘,mem_product → 𝓙,mem_univ → 𝓛,filter_subset → 𝓢,sum_image → 𝓥,sum_Icc_succ_top → 𝓬,sum_nonneg → 𝓱,sum_filter → 𝓲,prod_congr → 𝓳,card_union_of_disjoint → 𝓹,prod_le_prod → 𝓻,card_image_of_injOn → 𝓿,abs_sum_le_sum_abs → 𝔁,prod_pos → 𝔉,Ico_disjoint_Ico_consecutive → 𝔐,mem_biUnion → 𝔓,prod_union → 𝔖,sum_fiberwise_of_maps_to → 𝔘,disjoint_filter_filter → 𝔜,sum_comm → 𝔡,Ico_union_Ico_eq_Ico → 𝔣,prod_mul_distrib → 𝔨,prod_div_distrib → 𝔩,prod_singleton → 𝔳,card_singleton → 𝔴,prod_coe_sort → 𝔷,mem_singleton → 𝔸,sum_product' → 𝔾,filter_union → 𝕀,card_biUnion → 𝕁,sum_mul_sum → 𝕃,sum_ite_eq' → 𝕄,sum_eq_zero → 𝕆,sum_subset → 𝕐,prod_sdiff → 𝕒,prod_const → 𝕓,sum_empty → 𝕙,sum_const → 𝕚,mem_union → 𝕛,mem_sdiff → 𝕝,mem_range → 𝕞,image → 𝕰,sum_sub_distrib → 𝖌,sum_singleton → 𝖍,sum_prod_piFinset → 𝖎,sum_mul → 𝖏,sum_div → 𝖐,sum_boole → 𝖑,sum_bij → 𝖒,sum_biUnion → 𝖓,single_le_sum → 𝖔,prod_pow → 𝖕,prod_le_prod' → 𝖖,notMem_empty → 𝖗,mem_insert → 𝖘,mem_Ioc → 𝖙,filter_subset_filter → 𝖚,eq_univ_of_card → 𝖛,card_union_le → 𝖜,card_range → 𝖝,card_product → 𝖞,card_pair → 𝖟,card_filter_add_card_filter_not → Ā,card_bij → ā,Ioc → Ă,Ico_subset_Ico_right → ă,Icc_subset_Icc → Ą,Icc_self → ą,Icc_eq_empty → Ć
open Function renaming comp_def → 𝓠,comp_apply → 𝔲,onFun → 𝕘,comp → 𝕡,update_of_ne → 𝖂,Injective → 𝖃
open Nat renaming primeCounting' → 𝒪,mem_divisors → 𝒯,dvd_of_mem_divisors → 𝒰,prime_of_mem_primeFactors → 𝒳,prod_primeFactors_of_squarefree → 𝒶,pos_of_ne_zero → 𝒸,primeCounting → 𝒻,dvd_of_mem_primeFactors → 𝒽,mul_div_cancel' → 𝒾,count → 𝒿,le_of_dvd → 𝓀,cast_nonneg → 𝓁,primesLE → 𝓈,prime_of_mem_primesBelow → 𝓊,exists_infinite_primes → 𝓎,primeFactors_prod → 𝓏,gcd_dvd_right → 𝓓,mem_primesLE → 𝓗,nthRoot → 𝓦,coprime_iff_isRelPrime → 𝓧,cast_one → 𝓩,coprime_primes → 𝓮,prod_factorization_pow_eq_self → 𝓯,cast_add → 𝓵,squarefree_mul_iff → 𝓶,primeFactors_mono → 𝓸,pow_le_pow_right → 𝓺,mem_primesBelow → 𝓾,cast_ofNat → 𝔂,modEq_iff_dvd' → 𝔃,tendsto_primeCounting' → 𝔄,prime_dvd_prime_iff_eq → 𝔅,gcd_dvd_left → 𝔈,count_succ → 𝔎,div_le_div_right → 𝔏,pow_log_le_self → 𝔔,div_dvd_of_dvd → 𝔗,lt_of_succ_le → 𝔛,dvd_gcd → 𝔤,infinite_setOfPred_prime → 𝔦,support_factorization → 𝔫,coprime_prod_left_iff → 𝔬,find_spec → 𝔭,lt_pow_succ_log_self → 𝔯,exists_prime_and_dvd → 𝔰,add_two_le_nth_prime → 𝔱,cast_mul → 𝔹,mul_le_mul_right → 𝕌,le_log_of_pow_le → 𝕍,dvd_add_iff_left → 𝕎,add_le_add_right → 𝕏,add_le_add_left → 𝕗,nth_strictMono → 𝕠,floor_natCast → 𝕥,mul_lt_mul'' → 𝕭,div_add_mod → 𝕯,find_min' → 𝕵,cast_prod → 𝕶,ne_of_gt → 𝕸,cast_sub → 𝕹,mul_pos → 𝕺,mul_one → 𝕻,mul_add → 𝕼,lcm_dvd → 𝕽,Coprime → 𝕾,ModEq → 𝕿
open Real renaming log → 𝒞,exp → 𝒩,sqrt → 𝒲,log_le_log → 𝒴,log_pos → 𝒵,norm_eq_abs → 𝒹,isLittleO_log_id_atTop → 𝓃,exp_pos → 𝓅,tendsto_log_atTop → 𝓌,log_pow → 𝓨,log_nonneg → 𝓫,exp_one_lt_d9 → 𝓭,lt_log_iff_exp_lt → 𝓴,log_mul → 𝓽,le_sqrt_of_sq_le → 𝔊,rpow_pos_of_pos → 𝔍,sqrt_div_self' → 𝔒,sqrt_eq_rpow → 𝔙,rpow_natCast → 𝔚,exp_nat_mul → 𝔟,arctan → 𝔢,log_le_sub_one_of_pos → 𝔧,sqrt_pos → 𝔪,tendsto_sqrt_atTop → 𝔮,exp_add → 𝔶,pi_pos → 𝕂,add_one_le_exp → 𝕊,mul_self_sqrt → 𝕕,exp_one_gt_d9 → 𝕖,rpow_le_rpow → 𝕟,sqrt_nonneg → 𝕣,rpow_nonneg → 𝕤,rpow_ofNat → 𝕬,one_rpow → 𝕱,log_exp → 𝕲,log_div → 𝕳,dist_eq → 𝕴,volume_Ioc → ċ,tendsto_exp_neg_atTop_nhds_zero → Č,sqrt_mul → č,sqrt_le_sqrt → Ď,rpow_one → ď,rpow_mul → Đ,rpow_def_of_pos → đ,one_sub_inv_le_log_of_pos → Ē,one_le_rpow → ē,log_two_lt_d9 → Ĕ,log_two_gt_d9 → ĕ,log_rpow → Ė,log_prod → ė,log_natCast_nonneg → Ę,log_lt_iff_lt_exp → ę,log_le_log_iff → Ě,log_inv → ě,le_log_iff_exp_le → Ĝ,hasDerivAt_arctan → ĝ,exp_zero → Ğ,exp_sum → ğ,exp_neg → Ġ,exp_le_exp → ġ,exp_eq_one_iff → Ģ,div_rpow → ģ,continuousAt_rpow_const → Ĥ,arctan_neg → ĥ,arctan_inv_of_pos → Ħ
open Set renaming InjOn → 𝔵,mem_univ → 𝕷
open ZMod renaming natCast_eq_zero_iff → 𝓪,val_natCast → 𝔞,val → 𝕮,chineseRemainder → ĉ,card → Ċ


-- Problem: oeis-a106628 (statement written in this run, statements/oeis-a106628.lean)
-- Credit: @julianibarz


-- PNT kit reused from the local HardyLittlewood R2.H1 submission.
-- Credit: hoodbroskillson; Newman analytic proof via rectangular contours.

section kitPNT
/-!
 Prime Number Theorem kit (namespace `OMAPNT`), self-contained, pinned Mathlib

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

/-!  Rectangle integrals -/

/-- Boundary integral of `f` over the rectangle `[x0,x1] × [y0,y1]` (counterclockwise). -/
noncomputable def RI (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))

theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := 𝖇                                                          f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this

theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * 𝔢           (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => 𝔢           (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (ĝ                      (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, ĥ              ]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity

theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg 𝔇          h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg 𝔇          h; simp at this; linarith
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
    intro h; have := congrArg 𝓼          h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg 𝓼          h; simp at this; linarith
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
    have := congrArg 𝔇          h; simp at this; exact hc this)

theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg 𝓼          h; simp at this; exact hc this)

theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * 𝔢           (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ii_inv_horiz (by linarith) _ _)
      (ii_inv_horiz hb.ne' _ _)]
    simp_rw [inv_sub_inv_horiz _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * 𝔢           (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_inv_vert ha.ne' _ _).const_mul _)
        ((ii_inv_vert (by linarith) _ _).const_mul _)]
    simp_rw [inv_sub_inv_vert _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Ħ                      (div_pos ha hb)]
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
    | (have := congrArg 𝔇          h; simp at this; tauto)
    | (have := congrArg 𝓼          h; simp at this; tauto)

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
    h _ (fun h' => by have := congrArg 𝔇          h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 → ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg 𝓼          h'; simp at this; exact hc this)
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

/-!  Newman's analytic theorem, Mellin form -/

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
  rw [norm_mul, 𝓉                , 𝒹               , norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (𝕤                (by linarith) _)

theorem aesm_integrand (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (𝔀.comp                         hmeas).mul (𝔀.pow_const                         _)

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
        rw [show -z.re - 1 + 1 = -z.re by ring, 𝕱            ]
    _ ≤ B * (X ^ (-z.re) / (-z.re)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith

theorem rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * 𝒩        (σ * 𝒞        X) = 1 := by
  rw [đ                    hX, ← 𝔶           ]
  simp only [mul_neg, Ģ                  ]
  ring

theorem tail_bound_exp (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * 𝒩        (z.re * 𝒞        X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (tail_bound hmeas hbd hz hX)
    (𝓅            (z.re * 𝒞        X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * 𝒩        (z.re * 𝒞        X)) := by ring
    _ = B / z.re := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem head_bound_exp (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * 𝒩        (z.re * 𝒞        X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (head_bound hbd hz hX)
    (𝓅            (z.re * 𝒞        X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * 𝒩        (z.re * 𝒞        X)) := by ring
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
      refine Measure.integrableOn_of_bounded (M := B) (by simp [ċ              ])
        (𝔀.comp                         hmeas).aestronglyMeasurable ?_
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

/-!  Kernel estimates -/

/-- Newman's kernel numerator `X^z (1 + z^2/R^2)` with `L = log X`. -/
noncomputable def KN (L R : ℝ) (z : ℂ) : ℂ := 𝖉           (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)

theorem KN_zero (L R : ℝ) : KN L R 0 = 1 := by simp [KN]

theorem KN_differentiable (L R : ℝ) : Differentiable ℂ (KN L R) := by
  unfold KN; fun_prop

theorem norm_PK (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * 𝒩        (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold KN
  rw [norm_div, norm_mul, norm_mul, 𝖆               ]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring

theorem pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * 𝒩        (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e := by
  rw [norm_PK]
  have h1 : 0 ≤ ‖P‖ * 𝒩        (z.re * L) := by positivity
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
    simp [𝓉                ]
  rw [norm_pow, 𝓉                , 𝒹               , abs_of_pos hR,
    div_le_div_iff₀ (by positivity) hR]
  have hx0 := abs_nonneg x
  rw [hy] at hn
  nlinarith [mul_le_mul_of_nonneg_left hx hx0]

theorem q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
  have hzn : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [𝓉                ]
      _ ≤ 2 * R := by linarith
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, 𝓉                , 𝒹               , abs_of_pos hR,
          norm_one]
    _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
        gcongr
    _ = 5 := by field_simp; ring

theorem abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * 𝒩        (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := 𝕊                   (-(x * L))
  have h2 : 𝒩        (-(x * L)) * 𝒩        (x * L) = 1 := by
    rw [← 𝔶           ]; simp
  have h3 := 𝓅            (x * L)
  nlinarith

/-!  Newman's contour estimate -/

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
  have := congrArg 𝔇          (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg 𝓼          (mem_singleton_iff.mp h); simp at this; exact hc0 this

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
  have hI : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, 𝕢             , one_mul]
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
        32 * B / R + C / 𝒞        X + C * 𝒩        (-(δ * 𝒞        X)) := by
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
      · rw [𝖊              ]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply 𝖈           <;> simp
        rw [this, 𝓉                , 𝒹               , abs_of_neg (by linarith)]
        linarith [hz.1.1]
  have hDc : IsCompact ([[-δ, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hDc.exists_bound_of_continuousOn (hG.continuousOn.mono hDU)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGM : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]], ‖G z‖ ≤ M :=
    fun z hz => (hM0 z hz).trans (le_max_left _ _)
  refine ⟨6 * M * δ / R ^ 2 + 10 * M * R / δ, δ, hδ, fun X hX => ?_⟩
  set L := 𝒞        X with hLdef
  have hL : 0 < L := 𝒵            hX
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
    have hP : ‖G z‖ * 𝒩        (z.re * L) ≤ M * 𝒩        (z.re * L) :=
      mul_le_mul_of_nonneg_right (hGM z hzD) (𝓅            _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP (q_top hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := abs_mul_exp_le h2 hL
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 3 * M / R ^ 2 * (|z.re| * 𝒩        (z.re * L)) := by field_simp
      _ ≤ 3 * M / R ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * M / (R ^ 2 * L) := by field_simp
  have pFv : ∀ z : ℂ, z.re = -δ → |z.im| ≤ R → ‖f z‖ ≤ 5 * M * 𝒩        (-(δ * L)) / δ := by
    intro z h1 h3
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h3⟩
    have hP : ‖G z‖ * 𝒩        (z.re * L) ≤ M * 𝒩        (-(δ * L)) := by
      rw [h1, neg_mul]
      exact mul_le_mul_of_nonneg_right (hGM z hzD) (𝓅            _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP
      (q_box hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * 𝒩        (-(δ * L)) / δ := by ring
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
      5 * M * 𝒩        (-(δ * L)) / δ * (R - -R) :=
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
    rw [norm_mul, norm_mul, norm_mul, 𝕢             , 𝓉                , 𝒹               ,
      abs_of_pos 𝕂          ]
    simp
  rw [← hnorm, key]
  refine (norm9 _ _ _ _ _ _ _ _ _).trans ?_
  set e := 𝒩        (-(δ * L)) with hedef
  have he : 0 ≤ e := (𝓅            _).le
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
  have hpe : 0 < Real.pi * ε := mul_pos 𝕂           hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := newman_core hmeas hbd hU hHP hG hGeq hR
  have hT : Tendsto (fun X => C / 𝒞        X + C * 𝒩        (-(δ * 𝒞        X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => C / 𝒞        X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop 𝓌                     
    have h2 : Tendsto (fun X => 𝒩        (-(δ * 𝒞        X))) atTop (𝓝 0) :=
      Č.comp                                    (𝓌.const_mul_atTop                      hδ)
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
  nlinarith [𝕂          ]

/-- Real form of Newman's theorem. -/
theorem newman_real (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (𝖋.tendsto                     _).comp (newman hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [𝕡            , GX]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]

end newmanthm

/-!  Tauberian step: convergence of `∫ (S(x)/x - c)/x` forces `S(x)/x → c` -/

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

/-!  Primes in arithmetic progressions and the Prime Number Theorem -/

section application

open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter

variable {q : ℕ}

/-- Chebyshev's `ψ` restricted to the residue class `b` mod `q`. -/
noncomputable def psiAP (b : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ 𝒢          1 ⌊x⌋₊, residueClass b k

theorem psiAP_nonneg (b : ZMod q) (x : ℝ) : 0 ≤ psiAP b x :=
  𝓱                 fun k _ => residueClass_nonneg b k

theorem psiAP_mono (b : ZMod q) : Monotone (psiAP b) := by
  intro x y hxy
  apply 𝒦                                    
    (Ą                     le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k

theorem Icc_one_eq_Ioc_zero (n : ℕ) : 𝒢          1 n = Ă          0 n := by
  ext k; simp only [𝒥             , 𝖙             ]; omega

theorem psiAP_le (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (𝒞        4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, psiAP, Icc_one_eq_Ioc_zero]
  exact 𝒷                 fun k _ => residueClass_le b k

theorem psiAP_measurable (b : ZMod q) : Measurable (psiAP b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ 𝒢          1 n, residueClass b k)).comp
    Nat.measurable_floor

theorem psiAP_div_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ 𝒞        4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (psiAP_nonneg b x) hx0.le), div_le_iff₀ hx0]
  exact psiAP_le b hx0.le

theorem A_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ 𝒞        4 + 4 + (q.totient : ℝ)⁻¹ := by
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
  · simp only [LFunctionTrivChar₁, 𝖂                     h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)

theorem mem_Uq {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, LFunctionTrivChar₁_ne_zero hs⟩, ?_⟩
  · intro h; have := congrArg 𝓼          h; simp at this; linarith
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
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ 𝒢          1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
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
  have hO : (fun n : ℕ => ∑ k ∈ 𝒢          1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (𝒞        4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ 𝒢          1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((psiAP b n : ℝ) : ℂ) := by
      simp [psiAP, 𝕥                ]
    rw [e, 𝓉                , 𝒹               , abs_of_nonneg (psiAP_nonneg b _),
      ď            , 𝒹               , abs_of_nonneg (𝓁               _)]
    exact psiAP_le b (𝓁               _)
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
    have : 0 < q.totient := Nat.totient_pos.mpr (𝒸                  (NeZero.ne q))
    positivity
  exact taub hc (psiAP_mono b)
    (newman_real (A_measurable b) (fun x hx => A_bound b hx) Uq_open (fun z hz => mem_Uq hz)
      (Gq_differentiableOn b) (fun z hz => Gq_eq b hb hz))

end application

/-!  The Prime Number Theorem -/

section pnt

theorem psiAP_one (x : ℝ) : psiAP (1 : ZMod 1) x = Chebyshev.psi x := by
  rw [psiAP, Chebyshev.psi, Icc_one_eq_Ioc_zero]
  refine 𝒬                rfl fun k _ => ?_
  exact Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 1) = 1}) (Subsingleton.elim _ _) _

/-- `ψ(x) / x → 1`. -/
theorem tendsto_psi_div : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have := tendsto_psiAP (q := 1) (1 : ZMod 1) isUnit_one
  simpa [psiAP_one] using this

/-- `θ(x) / x → 1`. -/
theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h0 : Tendsto (fun x => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => C / 𝒲         x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop 𝔮                      
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hs : 0 < 𝒲         x := 𝔪.mpr             hx
      have hsq : 𝒲         x * 𝒲         x = x := 𝕕                  hx.le
      calc (Chebyshev.psi x - Chebyshev.theta x) / x ≤ C * 𝒲         x / x :=
            div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / 𝒲         x := by
            rw [div_eq_div_iff hx.ne' hs.ne', mul_assoc, hsq]
  have := tendsto_psi_div.sub h0
  simp only [sub_zero] at this
  refine this.congr fun x => ?_
  ring

/-- **Prime Number Theorem**: `π(x) / (x / log x) → 1`. -/
theorem tendsto_primeCounting_div : Tendsto
    (fun x : ℝ => (𝒻                 ⌊x⌋₊ : ℝ) / (x / 𝒞        x)) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.bound
  have hE : Tendsto (fun x => ((𝒻                 ⌊x⌋₊ : ℝ) - Chebyshev.theta x / 𝒞        x) *
      (𝒞        x / x)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => |C| / 𝒞        x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop 𝓌                     
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hC, eventually_gt_atTop 1] with x hx hx1
    have hl : 0 < 𝒞        x := 𝒵            hx1
    have hx0 : 0 < x := by linarith
    rw [norm_mul, 𝒹                (𝒞        x / x), abs_of_pos (by positivity)]
    rw [𝒹                (x / 𝒞        x ^ 2), abs_of_pos (by positivity)] at hx
    calc _ ≤ C * (x / 𝒞        x ^ 2) * (𝒞        x / x) :=
          mul_le_mul_of_nonneg_right hx (by positivity)
      _ = C / 𝒞        x := by field_simp
      _ ≤ |C| / 𝒞        x := div_le_div_of_nonneg_right (le_abs_self C) hl.le
  have := tendsto_theta_div.add hE
  simp only [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hl : 0 < 𝒞        x := 𝒵            hx
  have hx0 : 0 < x := by linarith
  field_simp
  ring

/-- **Prime Number Theorem**, asymptotic-equivalence form: `π(x) ~ x / log x`. -/
theorem primeCounting_isEquivalent : (fun x : ℝ => (𝒻                 ⌊x⌋₊ : ℝ)) ~[atTop]
    (fun x : ℝ => x / 𝒞        x) :=
  isEquivalent_of_tendsto_one tendsto_primeCounting_div

/-- **Prime Number Theorem** for natural numbers: `π(n) / (n / log n) → 1`. -/
theorem tendsto_primeCounting_nat : Tendsto
    (fun n : ℕ => (𝒻                 n : ℝ) / ((n : ℝ) / 𝒞        n)) atTop (𝓝 1) := by
  have := tendsto_primeCounting_div.comp tendsto_natCast_atTop_atTop
  refine this.congr fun n => ?_
  simp [𝕡            , 𝕥                ]

end pnt

end OMAPNT

end kitPNT



-- Logarithm of the nth prime: local Erdos5 merikoski_measure R1.H2 proof.
-- The Chebyshev helper credits mucoucah and the Erdos32 Ruzsa proof.

open Filter Real
open scoped Topology

namespace OMA.P2bErdos5H2

lemma eventually_theta_ge_half : ∀ᶠ x : ℝ in atTop, x / 2 ≤ Chebyshev.theta x := by
  have hsqrt : 𝒲         =o[atTop] (id : ℝ → ℝ) := by
    refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
    filter_upwards [eventually_ge_atTop ((1 / ε) ^ 2)] with x hx
    have hx0 : 0 ≤ x := (sq_nonneg _).trans hx
    have hh : 1 / ε ≤ 𝒲         x := 𝔊                     hx
    have he : 1 ≤ ε * 𝒲         x := by
      rw [div_le_iff₀ hε] at hh
      simpa [mul_comm] using hh
    simp only [id_eq, 𝒹               , abs_of_nonneg hx0,
      abs_of_nonneg (𝕣                x)]
    calc
      𝒲         x = 1 * 𝒲         x := (one_mul _).symm
      _ ≤ (ε * 𝒲         x) * 𝒲         x :=
        mul_le_mul_of_nonneg_right he (𝕣                x)
      _ = ε * x := by rw [mul_assoc, 𝕕                  hx0]
  have herr := (Chebyshev.isBigO_psi_sub_theta_sqrt.trans_isLittleO hsqrt).bound
    (show (0 : ℝ) < 1 / 16 by norm_num)
  have hlog := 𝓃.bound                           (show (0 : ℝ) < 1 / 32 by norm_num)
  filter_upwards [herr, hlog, eventually_ge_atTop (32 : ℝ)] with x he hl hx
  have hx0 : 0 ≤ x := by linarith
  simp only [id_eq, 𝒹               , abs_of_nonneg hx0] at he hl
  have hl' := (le_abs_self (𝒞        x)).trans hl
  have hlogadd : 𝒞        (x + 2) ≤ 𝒞        2 + 𝒞        x := by
    rw [← 𝓽            (by norm_num) (by positivity)]
    exact 𝒴               (by positivity) (by linarith)
  have hpsi := Chebyshev.psi_ge' hx0
  have hdiff := (le_abs_self (Chebyshev.psi x - Chebyshev.theta x)).trans he
  have hprod := mul_le_mul_of_nonneg_left
    (show (2 / 3 : ℝ) ≤ 𝒞        2 by linarith [ĕ                 ]) (show 0 ≤ x - 1 by linarith)
  linarith [Ĕ                 ]

lemma pi_lower : ∀ᶠ x : ℝ in atTop, x / (2 * 𝒞        x) ≤ (𝒻                 ⌊x⌋₊ : ℝ) := by
  filter_upwards [eventually_theta_ge_half, eventually_ge_atTop (3 : ℝ)] with x hx hx3
  have hlog : 0 < 𝒞        x := 𝒵            (by linarith)
  have h1 := Chebyshev.theta_le_psi x
  have h2 := Chebyshev.psi_le_primeCounting_mul_log' x
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma tendsto_x : Tendsto (fun n : ℕ => 5 * (n : ℝ) * 𝒞        n) atTop atTop := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun n : ℕ => 𝒞        n) atTop atTop := 𝓌.comp                      h1
  have h3 := h1.atTop_mul_atTop₀ h2
  have h4 := h3.const_mul_atTop (show (0:ℝ) < 5 by norm_num)
  refine h4.congr fun n => ?_
  ring

lemma nth_le : ∀ᶠ n : ℕ in atTop, (Nat.nth Nat.Prime n : ℝ) ≤ 5 * n * 𝒞        n := by
  have hA := tendsto_x.eventually pi_lower
  have hB : ∀ᶠ n : ℕ in atTop, 𝒞        n ≤ 1 / 5 * n := by
    have := 𝓃.bound                           (show (0 : ℝ) < 1 / 5 by norm_num)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually this] with n hn
    simp only [id_eq, 𝒹               ] at hn
    have h0 : (0:ℝ) ≤ n := 𝓁               n
    rw [abs_of_nonneg h0] at hn
    exact (le_abs_self _).trans hn
  filter_upwards [hA, hB, eventually_ge_atTop 4] with n hA hB hn4
  have hn : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hlogn : 1 < 𝒞        n := by
    rw [𝓴                      (by linarith)]
    linarith [𝓭                 ]
  set x := 5 * (n : ℝ) * 𝒞        n with hxdef
  have hxpos : 0 < x := by positivity
  have hx2 : x ≤ (n : ℝ) ^ 2 := by
    rw [hxdef, sq]; nlinarith
  have hlogx : 𝒞        x ≤ 2 * 𝒞        n := by
    have := 𝒴               hxpos hx2
    rwa [𝓨           , 𝔂             ] at this
  have hlogxpos : 0 < 𝒞        x := 𝒵            (by nlinarith)
  have hcount : (n : ℝ) + 1 ≤ (𝒻                 ⌊x⌋₊ : ℝ) := by
    refine le_trans ?_ hA
    rw [le_div_iff₀ (by positivity)]
    have : 2 * 𝒞        x ≤ 4 * 𝒞        n := by linarith
    calc ((n:ℝ) + 1) * (2 * 𝒞        x) ≤ ((n:ℝ) + 1) * (4 * 𝒞        n) := by
          apply mul_le_mul_of_nonneg_left this; positivity
      _ ≤ x := by rw [hxdef]; nlinarith
  have hlt : n < 𝒿         Nat.Prime (⌊x⌋₊ + 1) := by
    have : n + 1 ≤ 𝒻                 ⌊x⌋₊ := by exact_mod_cast hcount
    unfold 𝒻                 𝒪                  at this
    omega
  have := Nat.nth_lt_of_lt_count hlt
  have h3 : Nat.nth Nat.Prime n ≤ ⌊x⌋₊ := by omega
  calc (Nat.nth Nat.Prime n : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h3
    _ ≤ x := Nat.floor_le hxpos.le

theorem sol : Tendsto (fun n : ℕ => log (Nat.nth Nat.Prime n : ℝ) / log n) atTop (𝓝 1) := by
  have hL : Tendsto (fun n : ℕ => 𝒞        n) atTop atTop :=
    𝓌.comp                      tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun y : ℝ => (𝒞        5 + 𝒞        y) / y) atTop (𝓝 0) := by
    have a := (tendsto_const_nhds (x := 𝒞        5)).div_atTop tendsto_id
    have b := 𝓃.tendsto_div_nhds_zero                          
    have := a.add b
    simp only [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp [add_div]
  have hup : Tendsto (fun n : ℕ => 1 + (𝒞        5 + 𝒞        (𝒞        n)) / 𝒞        n) atTop (𝓝 1) := by
    simpa using (hsmall.comp hL).const_add 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 0 < 𝒞        n := 𝒵            (by linarith)
    rw [le_div_iff₀ hlog, one_mul]
    apply 𝒴               (by linarith)
    have := 𝔱                        n
    exact_mod_cast (by omega : n ≤ Nat.nth Nat.Prime n)
  · filter_upwards [nth_le, eventually_ge_atTop 3] with n hp hn
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 1 < 𝒞        n := by
      rw [𝓴                      (by linarith)]
      linarith [𝓭                 ]
    have hppos : (0 : ℝ) < Nat.nth Nat.Prime n := by
      have := 𝔱                        n
      exact_mod_cast (by omega : 0 < Nat.nth Nat.Prime n)
    have h1 : 𝒞        (Nat.nth Nat.Prime n) ≤ 𝒞        (5 * n * 𝒞        n) :=
      𝒴               hppos hp
    rw [𝓽            (by positivity) (by positivity), 𝓽            (by norm_num) (by positivity)] at h1
    rw [div_le_iff₀ (by linarith), add_mul, one_mul, div_mul_cancel₀ _ (by linarith)]
    linarith

end OMA.P2bErdos5H2


namespace OMA.A106628PNT

open Filter

lemma nth_asymptotic : Tendsto
    (fun n : ℕ => (Nat.nth Nat.Prime n : ℝ) / ((n : ℝ) * 𝒞        (n : ℝ)))
    atTop (nhds 1) := by
  have hp_top : Tendsto (Nat.nth Nat.Prime) atTop atTop :=
    (𝕠                  𝔦                           ).tendsto_atTop
  have hc0 := OMAPNT.tendsto_primeCounting_nat.comp hp_top
  have hc : Tendsto
      (fun n : ℕ => ((n : ℝ) + 1) /
        ((Nat.nth Nat.Prime n : ℝ) / 𝒞        (Nat.nth Nat.Prime n : ℝ)))
      atTop (nhds 1) := by
    apply hc0.congr
    intro n
    simp only [𝔲                  , 𝒻                , 𝒪                 ,
      Nat.count_nth_succ_of_infinite 𝔦                           , 𝓵           , 𝓩           ]
  have hinv : Tendsto
      (fun n : ℕ => ((Nat.nth Nat.Prime n : ℝ) / 𝒞        (Nat.nth Nat.Prime n : ℝ)) /
        ((n : ℝ) + 1)) atTop (nhds 1) := by
    simpa only [inv_div, inv_one] using hc.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have hindex : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (nhds 1) := by
    have h : Tendsto (fun n : ℕ => (1 : ℝ) + (1 : ℝ) / n) atTop (nhds 1) := by
      simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [add_div, div_self hn0]
  have hproduct := (hinv.mul OMA.P2bErdos5H2.sol).mul hindex
  simp only [one_mul, mul_one] at hproduct
  apply hproduct.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hnreal : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hp2 : (2 : ℝ) ≤ Nat.nth Nat.Prime n := by
    exact_mod_cast (Nat.prime_nth_prime n).two_le
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hnl : 𝒞        (n : ℝ) ≠ 0 := (𝒵            hnreal).ne'
  have hpl : 𝒞        (Nat.nth Nat.Prime n : ℝ) ≠ 0 :=
    (𝒵            (by linarith)).ne'
  field_simp

end OMA.A106628PNT



-- Selberg kit adapted from the local Erdos682 exceptional_count proof.
-- Original proof credits Ayla Gafni and Terence Tao, and Montgomery and Soundararajan.
-- The progression modulus is changed to the gap, with sieve cutoff max 4 h.

namespace OMA.A106628PairSieve


section Mod1
open Finset Real Nat


lemma one_div_le_log_div_succ (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℝ) / (k + 1 : ℕ) ≤ 𝒞        ((k + 1 : ℕ) : ℝ) - 𝒞        (k : ℝ) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [← 𝕳            hk1_pos.ne' hk_pos.ne']
  have h1 : (1 : ℝ) - (k : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
      𝒞        (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
    have hinv := Ē                              (div_pos hk1_pos hk_pos)
    simpa [inv_div] using hinv
  have h2 : (1 : ℝ) - (k : ℝ) / ((k + 1 : ℕ) : ℝ) = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp
    ring
  linarith

lemma log_div_succ_le_one_div (k : ℕ) (hk : 1 ≤ k) :
    𝒞        ((k + 1 : ℕ) : ℝ) - 𝒞        (k : ℝ) ≤ (1 : ℝ) / k := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [← 𝕳            hk1_pos.ne' hk_pos.ne']
  have h1 : 𝒞        (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤
      ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 :=
    𝔧                          (div_pos hk1_pos hk_pos)
  have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = (1 : ℝ) / k := by
    push_cast
    field_simp
    ring
  linarith

lemma sum_one_div_Icc_le_one_add_log (n : ℕ) :
    ∑ k ∈ 𝒢          1 n, (1 : ℝ) / k ≤ 1 + 𝒞        (max 1 n : ℕ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rcases m with _ | m
    · simp
    · rw [𝓬                       (by omega)]
      have hm1 : 1 ≤ m + 1 := by omega
      have hstep := one_div_le_log_div_succ (m + 1) hm1
      have hmax1 : max 1 (m + 1) = m + 1 := by omega
      have hmax2 : max 1 (m + 2) = m + 2 := by omega
      rw [hmax1] at ih
      rw [hmax2]
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by norm_cast
      rw [hcast] at hstep
      linarith

lemma log_le_sum_one_div_Icc (n : ℕ) (hn : 1 ≤ n) :
    𝒞        (n + 1 : ℝ) ≤ ∑ k ∈ 𝒢          1 n, (1 : ℝ) / k := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · simp only [zero_add, ą              , 𝖍                   , 𝓩           , div_one]
      have h := 𝔧                          (show (0 : ℝ) < 2 by norm_num)
      norm_num at h ⊢
      linarith
    · rw [𝓬                       (by omega)]
      have hih := ih (by omega)
      have hstep := log_div_succ_le_one_div (m + 2) (by omega)
      have hcast1 : ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      have hcast2 : ((m + 2 + 1 : ℕ) : ℝ) = ((m + 1 + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have hcast3 : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast1] at hih
      rw [hcast2] at hstep
      rw [hcast3]
      linarith

lemma sum_one_div_odd_ge (B : ℕ) (hB : 3 ≤ B) :
    (1 / 2 : ℝ) * 𝒞        ((B : ℝ) / 2) ≤
      ∑ k ∈ (𝒢          1 B).filter Odd, (1 : ℝ) / k := by
  set m := (B + 1) / 2
  have hm_ge : 2 ≤ m := by omega
  have hlog : 𝒞        ((B : ℝ) / 2) ≤ 𝒞        (m + 1 : ℝ) := by
    apply 𝒴               (by positivity)
    have : B ≤ 2 * m := by omega
    have hcast : (B : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast this
    linarith
  have hharm : 𝒞        (m + 1 : ℝ) ≤ ∑ j ∈ 𝒢          1 m, (1 : ℝ) / j :=
    log_le_sum_one_div_Icc m (by omega)
  have hsub : (𝒢          1 m).image (fun j => 2 * j - 1) ⊆ (𝒢          1 B).filter Odd := by
    intro x hx
    simp only [𝓋               , 𝒥             ] at hx
    rcases hx with ⟨j, ⟨hj1, hjm⟩, rfl⟩
    simp only [𝒜                , 𝒥             ]
    refine ⟨⟨by omega, by omega⟩, ⟨j - 1, by omega⟩⟩
  have hsum_le : ∑ j ∈ 𝒢          1 m, (1 : ℝ) / (2 * j) ≤
      ∑ k ∈ (𝒢          1 B).filter Odd, (1 : ℝ) / k := by
    calc ∑ j ∈ 𝒢          1 m, (1 : ℝ) / (2 * j)
        ≤ ∑ j ∈ 𝒢          1 m, (1 : ℝ) / (2 * j - 1 : ℕ) := by
          apply 𝒷                
          intro j hj
          simp only [𝒥             ] at hj
          have hpos : (0 : ℝ) < (2 * j - 1 : ℕ) := by exact_mod_cast (show 0 < 2 * j - 1 by omega)
          have hle : ((2 * j - 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
            have : 2 * j - 1 ≤ 2 * j := by omega
            exact_mod_cast this
          exact one_div_le_one_div_of_le hpos hle
      _ = ∑ k ∈ (𝒢          1 m).image (fun j : ℕ => (2 * j - 1 : ℕ)), (1 : ℝ) / (k : ℝ) := by
          rw [𝓥                (f := fun k : ℕ => (1 : ℝ) / (k : ℝ))
              (g := fun j : ℕ => (2 * j - 1 : ℕ))]
          intro a ha b hb hab
          simp only [𝓖             , 𝒥             ] at ha hb
          dsimp only at hab
          omega
      _ ≤ ∑ k ∈ (𝒢          1 B).filter Odd, (1 : ℝ) / k := by
          apply 𝒦                                     hsub
          intro k _ _
          positivity
  have hhalf : ∑ j ∈ 𝒢          1 m, (1 : ℝ) / (2 * j) =
      (1 / 2 : ℝ) * ∑ j ∈ 𝒢          1 m, (1 : ℝ) / j := by
    rw [𝓍             ]
    apply 𝒬                rfl
    intro j _
    ring
  linarith

lemma sum_inv_sq_Icc_le (N M : ℕ) (hN : 2 ≤ N) :
    ∑ k ∈ 𝒢          N M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((N : ℝ) - 1) := by
  have hterm : ∀ k ∈ 𝒢          N M,
      (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ) := by
    intro k hk
    simp only [𝒥             ] at hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (hN.trans hk.1)
    have h1 : (0 : ℝ) < k - 1 := by linarith
    have h2 : (0 : ℝ) < k := by linarith
    rw [div_sub_div _ _ h1.ne' h2.ne']
    have : 1 * (k : ℝ) - (k - 1) * 1 = 1 := by ring
    rw [this]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc ∑ k ∈ 𝒢          N M, (1 : ℝ) / (k : ℝ) ^ 2
      ≤ ∑ k ∈ 𝒢          N M, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) := 𝒷                 hterm
    _ ≤ 1 / ((N : ℝ) - 1) := by
        by_cases hNM : N ≤ M
        · clear hterm
          have htel : ∑ k ∈ 𝒢          N M, (1 / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
              1 / ((N : ℝ) - 1) - 1 / (M : ℝ) := by
            induction M, hNM using Nat.le_induction with
            | base => simp
            | succ m hm ih =>
              rw [𝓬                       (by omega), ih]
              push_cast
              ring
          rw [htel]
          have hMpos : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
          linarith
        · rw [Ć                   (by omega), 𝕙               ]
          have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
            have : (2 : ℝ) ≤ N := by exact_mod_cast hN
            linarith
          positivity

lemma dyadic_prime_recip_sum (k : ℕ) (hk : 1 ≤ k) :
    ∑ p ∈ (𝒱          (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / p ≤ 4 / k := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hlog2 : (0 : ℝ) < 𝒞        2 := 𝒵            (by norm_num)
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hstep : ∑ p ∈ (𝒱          (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / p ≤
      (1 / ((2 : ℝ) ^ k * (k * 𝒞        2))) *
        ∑ p ∈ (𝒱          (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, 𝒞        p := by
    rw [𝓍             ]
    apply 𝒷                
    intro p hp
    simp only [𝒜                , 𝓇             ] at hp
    have hp_ge : (2 : ℝ) ^ k ≤ p := by exact_mod_cast hp.1.1
    have hp_pos : (0 : ℝ) < p := lt_of_lt_of_le h2k_pos hp_ge
    have hlogp : k * 𝒞        2 ≤ 𝒞        p := by
      have h1 : 𝒞        ((2 : ℝ) ^ k) ≤ 𝒞        p := 𝒴               h2k_pos hp_ge
      rwa [𝓨           ] at h1
    rw [one_div_mul_eq_div, div_le_div_iff₀ hp_pos (by positivity)]
    have hmul := mul_le_mul hp_ge hlogp (by positivity) (by positivity)
    linarith
  have htheta : ∑ p ∈ (𝒱          (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, 𝒞        p ≤
      Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    apply 𝒦                                    
    · intro p hp
      simp only [𝒜                , 𝓇             ] at hp
      exact 𝓗.mpr                ⟨le_of_lt hp.1.2, hp.2⟩
    · intro p _ _
      exact Ę                       p
  have hcheb : Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) ≤ 𝒞        4 * (2 ^ (k + 1) : ℕ) :=
    Chebyshev.theta_le_log4_mul_x (by positivity)
  have hlog4 : 𝒞        4 = 2 * 𝒞        2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝓨           ]
    ring
  calc ∑ p ∈ (𝒱          (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / p
      ≤ (1 / ((2 : ℝ) ^ k * (k * 𝒞        2))) * (𝒞        4 * (2 ^ (k + 1) : ℕ)) := by
        calc _ ≤ (1 / ((2 : ℝ) ^ k * (k * 𝒞        2))) *
              ∑ p ∈ (𝒱          (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, 𝒞        p := hstep
          _ ≤ (1 / ((2 : ℝ) ^ k * (k * 𝒞        2))) *
              Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) := by gcongr
          _ ≤ _ := by gcongr
    _ = 4 / k := by
        rw [hlog4]
        push_cast
        rw [pow_succ]
        field_simp
        ring

lemma sum_inv_primesBelow_le (n : ℕ) :
    ∑ p ∈ n.primesBelow, (1 : ℝ) / p ≤ 4 * 𝒞        (𝒞        (n + 10 : ℕ)) + 10 := by
  have hlog10_gt2 : 2 < 𝒞        (n + 10 : ℕ) := by
    have h1 : 𝒩        2 < (n + 10 : ℕ) := by
      have hexp : 𝒩        2 < 8 := by
        have h1 := 𝓭                 
        have h0 := 𝓅            1
        rw [show (2 : ℝ) = 1 + 1 by norm_num, 𝔶           ]
        nlinarith
      have h10 : (10 : ℝ) ≤ (n + 10 : ℕ) := by exact_mod_cast (show 10 ≤ n + 10 by omega)
      linarith
    exact (𝓴                      (by positivity)).mpr h1
  have hloglog_pos : 0 < 𝒞        (𝒞        (n + 10 : ℕ)) := 𝒵            (by linarith)
  by_cases hn : n ≤ 2
  · have hemp : n.primesBelow = ∅ := by
      ext p
      simp only [𝓾                  , 𝖗                  , iff_false, not_and]
      intro hlt hp
      have := hp.two_le
      omega
    rw [hemp, 𝕙               ]
    linarith
  · push Not at hn
    set K := Nat.log 2 n + 1
    have hK_ge : 2 ≤ K := by
      have : 1 ≤ Nat.log 2 n := 𝕍                    (by norm_num) (by omega)
      omega
    have hsub : n.primesBelow ⊆
        (𝒢          1 K).biUnion (fun k => (𝒱          (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
      intro p hp
      rw [𝓾                  ] at hp
      rw [𝔓                 ]
      refine ⟨Nat.log 2 p, ?_, ?_⟩
      · rw [𝒥             ]
        refine ⟨𝕍                    (by norm_num) (by simpa using hp.2.two_le), ?_⟩
        exact (Nat.log_mono_right hp.1.le).trans (Nat.le_succ _)
      · rw [𝒜                , 𝓇             ]
        exact ⟨⟨𝔔                   2 hp.2.ne_zero, 𝔯                        (by norm_num) p⟩, hp.2⟩
    have hpw : Set.PairwiseDisjoint (↑(𝒢          1 K) : Set ℕ)
        (fun k => (𝒱          (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) := by
      intro k1 _ k2 _ hne
      rw [𝕘             , 𝓑                   ]
      intro p hp1 hp2
      simp only [𝒜                , 𝓇             ] at hp1 hp2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : 2 ^ (k1 + 1) ≤ 2 ^ k2 := 𝓺                    (by norm_num) hlt
        omega
      · have hle : 2 ^ (k2 + 1) ≤ 2 ^ k1 := 𝓺                    (by norm_num) hgt
        omega
    have hsum1 : ∑ p ∈ n.primesBelow, (1 : ℝ) / p ≤
        ∑ k ∈ 𝒢          1 K,
          ∑ p ∈ (𝒱          (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / p := by
      calc ∑ p ∈ n.primesBelow, (1 : ℝ) / p
          ≤ ∑ p ∈ (𝒢          1 K).biUnion
              (fun k => (𝒱          (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime), (1 : ℝ) / p :=
            𝒦                                     hsub (fun _ _ _ => by positivity)
        _ = ∑ k ∈ 𝒢          1 K,
              ∑ p ∈ (𝒱          (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / p :=
            𝖓                  hpw
    have hsum2 : ∑ k ∈ 𝒢          1 K,
        ∑ p ∈ (𝒱          (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, (1 : ℝ) / p ≤
        4 * (1 + 𝒞        K) := by
      calc _ ≤ ∑ k ∈ 𝒢          1 K, (4 : ℝ) / k := by
              apply 𝒷                
              intro k hk
              exact dyadic_prime_recip_sum k (𝒥.mp              hk).1
        _ = 4 * ∑ k ∈ 𝒢          1 K, (1 : ℝ) / k := by
              rw [𝓍             ]
              apply 𝒬                rfl
              intro k _
              ring
        _ ≤ 4 * (1 + 𝒞        (max 1 K : ℕ)) := by
              gcongr
              exact sum_one_div_Icc_le_one_add_log K
        _ = 4 * (1 + 𝒞        K) := by
              rw [show max 1 K = K by omega]
    have hK_bound : (K : ℝ) ≤ 4 * 𝒞        (n + 10 : ℕ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
        exact_mod_cast 𝔔                   2 (by omega)
      have hlog_le : (Nat.log 2 n : ℝ) * 𝒞        2 ≤ 𝒞        (n + 10 : ℕ) := by
        calc (Nat.log 2 n : ℝ) * 𝒞        2 = 𝒞        ((2 : ℝ) ^ (Nat.log 2 n)) := by
              rw [𝓨           ]
          _ ≤ 𝒞        (n : ℝ) := 𝒴               (by positivity) hpow
          _ ≤ 𝒞        (n + 10 : ℕ) := by
              apply 𝒴               (by exact_mod_cast (show 0 < n by omega))
              exact_mod_cast (show n ≤ n + 10 by omega)
      have hlog2_ge : (1 / 2 : ℝ) < 𝒞        2 := by
        have h := 𝓭                 
        have h2 : 𝒩        (1 / 2 : ℝ) < 2 := by
          have hsq : (𝒩        (1 / 2 : ℝ)) ^ 2 = 𝒩        1 := by
            rw [← 𝔟               ]; norm_num
          nlinarith [𝓅            (1 / 2 : ℝ)]
        exact (𝓴                      (by norm_num)).mpr h2
      have hnatlog : (Nat.log 2 n : ℝ) ≤ 2 * 𝒞        (n + 10 : ℕ) := by nlinarith
      have hK_eq : (K : ℝ) = (Nat.log 2 n : ℝ) + 1 := by
        simp only [K, 𝓵           , 𝓩           ]
      linarith
    have hlogK : 𝒞        K ≤ 𝒞        4 + 𝒞        (𝒞        (n + 10 : ℕ)) := by
      calc 𝒞        K ≤ 𝒞        (4 * 𝒞        (n + 10 : ℕ)) :=
            𝒴               (by exact_mod_cast (show 0 < K by omega)) hK_bound
        _ = 𝒞        4 + 𝒞        (𝒞        (n + 10 : ℕ)) :=
            𝓽            (by norm_num) (by linarith)
    have hlog4_lt : 𝒞        4 < 3 / 2 := by
      have h1 : (4 : ℝ) < 𝒩        (3 / 2 : ℝ) := by
        have he : (2.7182818283 : ℝ) < 𝒩        1 := 𝕖                 
        have hsq : (𝒩        (3 / 2 : ℝ)) ^ 2 = (𝒩        1) ^ 3 := by
          rw [← 𝔟               , ← 𝔟               ]; norm_num
        nlinarith [𝓅            (3 / 2 : ℝ), sq_nonneg (𝒩        1)]
      exact (ę                      (by norm_num)).mpr h1
    linarith

lemma neg_log_one_sub_le_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    -𝒞        (1 - t) ≤ 2 * t := by
  have h1 : 0 < 1 - t := by linarith
  have h2 : 𝒩        (-2 * t) ≤ 1 - t := by
    have hconv : 𝒩        (-2 * t) ≤ (1 - 2 * t) * 𝒩        0 + (2 * t) * 𝒩        (-1) := by
      have h := convexOn_exp.2 (𝕷            (0 : ℝ)) (𝕷            (-1 : ℝ))
        (show 0 ≤ 1 - 2 * t by linarith) (show 0 ≤ 2 * t by linarith) (by ring)
      simpa [smul_eq_mul] using h
    have hexp1 : 𝒩        (-1 : ℝ) ≤ 1 / 2 := by
      rw [Ġ           , inv_le_comm₀ (𝓅            1) (by norm_num)]
      linarith [𝕖                 ]
    rw [Ğ            ] at hconv
    nlinarith
  have h3 := 𝒴               (𝓅            _) h2
  rw [𝕲           ] at h3
  linarith

lemma prod_inv_one_sub_inv_primesBelow_le (n : ℕ) :
    ∏ p ∈ n.primesBelow, (1 - (1 : ℝ) / p)⁻¹ ≤ 𝒩        20 * (𝒞        (n + 10 : ℕ)) ^ 8 := by
  have hpos : ∀ p ∈ n.primesBelow, 0 < 1 - (1 : ℝ) / p := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝓊                            hp).two_le
    have : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hprod_pos : 0 < ∏ p ∈ n.primesBelow, (1 - (1 : ℝ) / p)⁻¹ :=
    𝔉               fun p hp => inv_pos.mpr (hpos p hp)
  have hlog10_pos : 0 < 𝒞        (n + 10 : ℕ) :=
    𝒵            (by exact_mod_cast (show 1 < n + 10 by omega))
  rw [← Ě                   hprod_pos (by positivity)]
  rw [𝓽            (𝓅            _).ne' (by positivity), 𝕲           , 𝓨           ]
  rw [ė             (fun p hp => (inv_pos.mpr (hpos p hp)).ne')]
  have hstep : ∑ p ∈ n.primesBelow, 𝒞        ((1 - (1 : ℝ) / p)⁻¹) ≤
      2 * ∑ p ∈ n.primesBelow, (1 : ℝ) / p := by
    rw [𝓍             ]
    apply 𝒷                
    intro p hp
    rw [ě           ]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝓊                            hp).two_le
    exact neg_log_one_sub_le_two_mul (by positivity) (one_div_le_one_div_of_le (by norm_num) hp2)
  linarith [sum_inv_primesBelow_le n]

lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  simpa using 𝓻                   (s := s) (f := fun _ => (1 : ℝ)) (g := f)
    (fun _ _ => zero_le_one) hf

lemma prod_inv_one_sub_two_div_primes_le (n : ℕ) :
    ∏ p ∈ n.primesBelow.filter (fun p => 3 ≤ p), (1 - (2 : ℝ) / p)⁻¹ ≤
      𝒩        2 * (∏ p ∈ n.primesBelow, (1 - (1 : ℝ) / p)⁻¹) ^ 2 := by
  set S := n.primesBelow.filter (fun p => 3 ≤ p)
  have hS_sub : S ⊆ n.primesBelow := 𝓢                    _ _
  have hfactor : ∀ p ∈ S,
      (1 - (2 : ℝ) / p)⁻¹ = (1 - (1 : ℝ) / p)⁻¹ ^ 2 * (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (𝒜.mp                 hp).2
    have hne1 : (p : ℝ) ≠ 0 := by linarith
    have hne2 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hne3 : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
    ring
  rw [𝓳                 rfl hfactor, 𝔨                      , 𝖕              ]
  have hS_nonneg : 0 ≤ ∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹ := by
    apply 𝓘                 
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝓊                            (hS_sub hp)).two_le
    have : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have hpos : 0 < 1 - (1 : ℝ) / p := by linarith
    positivity
  have h1 : (∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹) ^ 2 ≤
      (∏ p ∈ n.primesBelow, (1 - (1 : ℝ) / p)⁻¹) ^ 2 := by
    apply pow_le_pow_left₀ hS_nonneg
    rw [← 𝕒                 hS_sub]
    apply le_mul_of_one_le_left hS_nonneg
    apply one_le_prod_real
    intro p hp
    have hp_mem := (𝕝.mp                hp).1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝓊                            hp_mem).two_le
    have hpos : 0 < 1 - (1 : ℝ) / p := by
      have : (1 : ℝ) / p ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
      linarith
    exact (one_le_inv₀ hpos).mpr (by linarith [show (0 : ℝ) < 1 / p by positivity])
  have h2 : ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) ≤ 𝒩        2 := by
    calc ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))
        ≤ ∏ p ∈ S, 𝒩        (1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
          apply 𝓻                  
          · intro p hp
            have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (𝒜.mp                 hp).2
            have hp2pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
            positivity
          · intro p _
            linarith [𝕊                   (1 / ((p : ℝ) * ((p : ℝ) - 2)))]
      _ = 𝒩        (∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by rw [ğ           ]
      _ ≤ 𝒩        2 := by
          apply ġ.mpr              
          have hsub2 : S ⊆ 𝒢          3 n := by
            intro p hp
            simp only [S, 𝒜                , 𝓾                  ] at hp
            exact 𝒥.mpr              ⟨hp.2, hp.1.1.le⟩
          calc ∑ p ∈ S, 1 / ((p : ℝ) * ((p : ℝ) - 2))
              ≤ ∑ k ∈ 𝒢          3 n, 1 / ((k : ℝ) * ((k : ℝ) - 2)) := by
                apply 𝒦                                     hsub2
                intro k hk _
                have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (𝒥.mp              hk).1
                have hk2pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
                positivity
            _ ≤ ∑ k ∈ 𝒢          3 n, 2 / ((k - 1 : ℕ) : ℝ) ^ 2 := by
                apply 𝒷                
                intro k hk
                have hk3 : 3 ≤ k := (𝒥.mp              hk).1
                have hk3r : (3 : ℝ) ≤ k := by exact_mod_cast hk3
                have hk2pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
                have hk1pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
                have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
                  rw [𝕹            (by omega), 𝓩           ]
                rw [hcast, div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith
            _ = 2 * ∑ k ∈ 𝒢          3 n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 := by
                rw [𝓍             ]
                apply 𝒬                rfl
                intro k _
                ring
            _ ≤ 2 * ∑ j ∈ 𝒢          2 n, (1 : ℝ) / (j : ℝ) ^ 2 := by
                gcongr
                have himg : ∑ k ∈ 𝒢          3 n, (1 : ℝ) / ((k - 1 : ℕ) : ℝ) ^ 2 =
                    ∑ j ∈ (𝒢          3 n).image (fun k : ℕ => (k - 1 : ℕ)), (1 : ℝ) / (j : ℝ) ^ 2 := by
                  rw [𝓥                (f := fun j : ℕ => (1 : ℝ) / (j : ℝ) ^ 2)
                      (g := fun k : ℕ => (k - 1 : ℕ))]
                  intro a ha b hb hab
                  simp only [𝓖             , 𝒥             ] at ha hb
                  dsimp only at hab
                  omega
                rw [himg]
                apply 𝒦                                    
                · intro j hj
                  simp only [𝓋               , 𝒥             ] at hj ⊢
                  rcases hj with ⟨k, ⟨hk1, hk2⟩, rfl⟩
                  omega
                · intro _ _ _; positivity
            _ ≤ 2 * (1 / ((2 : ℝ) - 1)) := by
                gcongr
                exact sum_inv_sq_Icc_le 2 n le_rfl
            _ = 2 := by norm_num
  have hprod2_nonneg : 0 ≤ ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2))) := by
    apply 𝓘                 
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (𝒜.mp                 hp).2
    have hp2pos : (0 : ℝ) < (p : ℝ) - 2 := by linarith
    positivity
  calc (∏ p ∈ S, (1 - (1 : ℝ) / p)⁻¹) ^ 2 * ∏ p ∈ S, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 2)))
      ≤ (∏ p ∈ n.primesBelow, (1 - (1 : ℝ) / p)⁻¹) ^ 2 * 𝒩        2 :=
        mul_le_mul h1 h2 hprod2_nonneg (sq_nonneg _)
    _ = 𝒩        2 * (∏ p ∈ n.primesBelow, (1 - (1 : ℝ) / p)⁻¹) ^ 2 := mul_comm _ _

lemma log_pow_le_const_mul_rpow {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (𝒞        (x + 10)) ^ a ≤ C * x ^ δ := by
  have hlim : 𝓰              (fun x : ℝ => (𝒞        (x + 10)) ^ a / x ^ δ)
      𝓣            (nhds 0) := by
    have h1 := isLittleO_log_rpow_rpow_atTop a hδ
    have hshift : 𝓰              (fun x : ℝ => x + 10) 𝓣            𝓣            :=
      Ĉ                                    _ 10 𝕔                
    have hcomp := h1.tendsto_div_nhds_zero.comp hshift
    have hratio : 𝓰              (fun x : ℝ => ((x + 10) / x) ^ δ) 𝓣            (nhds 1) := by
      have hdiv : 𝓰              (fun x : ℝ => (x + 10) / x) 𝓣            (nhds 1) := by
        have h : ∀ᶠ x : ℝ in 𝓣           , (x + 10) / x = 1 + 10 / x := by
          filter_upwards [𝔥                          (0 : ℝ)] with x hx
          field_simp
        rw [ć                     h]
        have h10 : 𝓰              (fun x : ℝ => (10 : ℝ) / x) 𝓣            (nhds 0) :=
          tendsto_const_nhds.div_atTop 𝕔                
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h10
      have hc : ContinuousAt (fun t : ℝ => t ^ δ) 1 :=
        Ĥ                            1 δ (Or.inl one_ne_zero)
      have hcomp2 : 𝓰              ((fun t : ℝ => t ^ δ) ∘ fun x : ℝ => (x + 10) / x)
          𝓣            (nhds ((1 : ℝ) ^ δ)) := hc.tendsto.comp hdiv
      simpa [𝓠                , 𝕱            ] using hcomp2
    have hmul := hcomp.mul hratio
    simp only [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [𝔥                          (0 : ℝ)] with x hx
    simp only [𝔲                  ]
    rw [ģ             (by linarith) hx.le]
    have hne : (x + 10) ^ δ ≠ 0 := (𝔍                    (by linarith) δ).ne'
    field_simp
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨M, hM⟩ := hlim 1 zero_lt_one
  set M' := max 1 M
  set C := max 1 ((𝒞        (M' + 10)) ^ a)
  refine ⟨C, by positivity, fun x hx => ?_⟩
  by_cases hxM : x ≤ M'
  · have h1 : (𝒞        (x + 10)) ^ a ≤ (𝒞        (M' + 10)) ^ a := by
      apply 𝕟                 (𝓫               (by linarith))
      · exact 𝒴               (by linarith) (by linarith)
      · exact ha
    have h2 : (1 : ℝ) ≤ x ^ δ := ē                hx hδ.le
    calc (𝒞        (x + 10)) ^ a ≤ (𝒞        (M' + 10)) ^ a := h1
      _ ≤ C := le_max_right _ _
      _ ≤ C * x ^ δ := le_mul_of_one_le_right (by positivity) h2
  · push Not at hxM
    have hdist := hM x (le_trans (le_max_right 1 M) hxM.le)
    rw [𝕴           , sub_zero, abs_of_nonneg (by
      apply div_nonneg (𝕤                (𝓫               (by linarith)) a) (by positivity))] at hdist
    have hdiv : (𝒞        (x + 10)) ^ a / x ^ δ ≤ C :=
      le_trans hdist.le (le_max_left _ _)
    exact (div_le_iff₀ (𝔍                    (by linarith) δ)).mp hdiv


end Mod1


section Mod2
open Finset Real Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius


section SelbergOptimal

variable (s : BoundingSieve)

noncomputable def selbergSum (D : ℕ) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ D), s.selbergTerms l

lemma one_le_selbergSum {D : ℕ} (hD : 1 ≤ D) : 1 ≤ selbergSum s D := by
  have h1mem : 1 ∈ s.prodPrimes.divisors.filter (· ≤ D) := by
    simp only [𝒜                , 𝒯               ]
    exact ⟨⟨one_dvd _, s.prodPrimes_ne_zero⟩, hD⟩
  have h1eq : s.selbergTerms 1 = 1 := s.selbergTerms_isMultiplicative.map_one
  calc (1 : ℝ) = s.selbergTerms 1 := h1eq.symm
    _ ≤ selbergSum s D := by
        apply 𝖔                    _ h1mem
        intro l hl
        exact (s.selbergTerms_pos (𝒰                       (𝒜.mp                 hl).1)).le

lemma selbergSum_pos {D : ℕ} (hD : 1 ≤ D) : 0 < selbergSum s D :=
  lt_of_lt_of_le zero_lt_one (one_le_selbergSum s hD)

noncomputable def selbergWeights (D : ℕ) (d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes ∧ d ≤ D then
    ((μ d : ℤ) : ℝ) / (selbergSum s D * s.nu d) *
      ∑ l ∈ s.prodPrimes.divisors.filter (fun l => l ≤ D ∧ d ∣ l), s.selbergTerms l
  else 0

lemma selbergWeights_one {D : ℕ} (hD : 1 ≤ D) : selbergWeights s D 1 = 1 := by
  unfold selbergWeights
  rw [if_pos ⟨one_dvd _, hD⟩]
  have hS : selbergSum s D ≠ 0 := (selbergSum_pos s hD).ne'
  have hnu : s.nu 1 = 1 := s.nu_mult.map_one
  have hmu : (μ 1 : ℤ) = 1 := by simp
  have hfilt : s.prodPrimes.divisors.filter (fun l => l ≤ D ∧ 1 ∣ l) =
      s.prodPrimes.divisors.filter (· ≤ D) := by
    ext l; simp
  rw [hnu, hmu, hfilt]
  simp only [Int.cast_one, mul_one, one_div]
  change (selbergSum s D)⁻¹ * selbergSum s D = 1
  exact inv_mul_cancel₀ hS

lemma selbergWeights_eq_zero_of_not {D d : ℕ} (h : ¬ (d ∣ s.prodPrimes ∧ d ≤ D)) :
    selbergWeights s D d = 0 := by
  unfold selbergWeights
  rw [if_neg h]

lemma sum_moebius_divisors_mul_eq {m l : ℕ} (hm : Squarefree m) (hlm : l ∣ m) :
    ∑ d ∈ m.divisors.filter (l ∣ ·), ((μ d : ℤ) : ℝ) =
      if m = l then ((μ l : ℤ) : ℝ) else 0 := by
  have hm0 : m ≠ 0 := hm.ne_zero
  have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero hm0 hlm
  set q := m / l
  have hmq : l * q = m := 𝒾                   hlm
  have hq0 : q ≠ 0 := fun h => hm0 (by rw [← hmq, h, mul_zero])
  have hcop : l.Coprime q := (𝓶.mp                      (hmq ▸ hm)).1
  have hbij : ∑ d ∈ m.divisors.filter (l ∣ ·), ((μ d : ℤ) : ℝ) =
      ∑ e ∈ q.divisors, ((μ (l * e) : ℤ) : ℝ) := by
    refine 𝖒              (fun d _ => d / l) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [𝒜                , 𝒯               ] at hd ⊢
      refine ⟨?_, hq0⟩
      have h1 : l * (d / l) ∣ l * q := by rw [𝒾                   hd.2, hmq]; exact hd.1.1
      exact (mul_dvd_mul_iff_left hl0).mp h1
    · intro d1 hd1 d2 hd2 heq
      simp only [𝒜                ] at hd1 hd2
      rw [← 𝒾                   hd1.2, ← 𝒾                   hd2.2, heq]
    · intro e he
      simp only [𝒯               ] at he
      refine ⟨l * e, ?_, Nat.mul_div_right e (𝒸                  hl0)⟩
      simp only [𝒜                , 𝒯               ]
      exact ⟨⟨hmq ▸ mul_dvd_mul_left l he.1, hm0⟩, dvd_mul_right l e⟩
    · intro d hd
      simp only [𝒜                ] at hd
      rw [𝒾                   hd.2]
  rw [hbij]
  have hmul : ∀ e ∈ q.divisors, ((μ (l * e) : ℤ) : ℝ) = ((μ l : ℤ) : ℝ) * ((μ e : ℤ) : ℝ) := by
    intro e he
    have heq : e ∣ q := 𝒰                       he
    have hle : l.Coprime e := hcop.coprime_dvd_right heq
    rw [𝕫.map_mul_of_coprime                                           hle]
    push_cast
    rfl
  rw [𝒬                rfl hmul, ← 𝓍             ]
  have hzeta : (∑ e ∈ q.divisors, (μ e : ℤ)) = if q = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f q) 𝕪                                      
    rw [𝕩                           , 𝕨                           ] at h
    have hsum : ∑ x ∈ q.divisorsAntidiagonal, (μ x.1 : ℤ) * ((𝔑                       x.2 : ℕ) : ℤ) =
        ∑ e ∈ q.divisors, (μ e : ℤ) := by
      rw [Nat.sum_divisorsAntidiagonal (f := fun a b => (μ a : ℤ) * ((𝔑                       b : ℕ) : ℤ))]
      apply 𝒬                rfl; intro e he
      have he0 : e ≠ 0 := ne_zero_of_dvd_ne_zero hq0 (𝒰                       he)
      have hdiv0 : q / e ≠ 0 :=
        (Nat.div_pos (𝓀             (𝒸                  hq0) (𝒰                       he))
          (𝒸                  he0)).ne'
      simp [𝕦                            , hdiv0]
    exact hsum.symm.trans h
  have hcast : (∑ e ∈ q.divisors, ((μ e : ℤ) : ℝ)) = if q = 1 then 1 else 0 := by
    rw [← Int.cast_sum, hzeta]
    split_ifs <;> simp
  rw [hcast]
  have hiff : q = 1 ↔ m = l := by
    constructor
    · intro h1; rw [← hmq, h1, mul_one]
    · intro h2; subst h2; exact Nat.div_self (𝒸                  hl0)
  by_cases hml : m = l
  · rw [if_pos (hiff.mpr hml), if_pos hml, mul_one]
  · rw [if_neg (mt hiff.mp hml), if_neg hml, mul_zero]

lemma selbergWeights_diag {D l : ℕ} (hD : 1 ≤ D) (hl : l ∈ s.prodPrimes.divisors) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeights s D d else 0) =
      if l ≤ D then ((μ l : ℤ) : ℝ) * s.selbergTerms l / selbergSum s D else 0 := by
  have hS : selbergSum s D ≠ 0 := (selbergSum_pos s hD).ne'
  by_cases hlD : l ≤ D
  · rw [if_pos hlD]
    have hstep1 : (∑ d ∈ s.prodPrimes.divisors,
        if l ∣ d then s.nu d * selbergWeights s D d else 0) =
      (selbergSum s D)⁻¹ * ∑ d ∈ s.prodPrimes.divisors.filter (fun d => d ≤ D ∧ l ∣ d),
        ((μ d : ℤ) : ℝ) *
          ∑ m ∈ s.prodPrimes.divisors.filter (fun m => m ≤ D ∧ d ∣ m), s.selbergTerms m := by
      rw [𝓍             , ← 𝓲                ]
      have hsub : s.prodPrimes.divisors.filter (fun d => d ≤ D ∧ l ∣ d) ⊆
          s.prodPrimes.divisors.filter (l ∣ ·) := by
        intro d hd; simp only [𝒜                ] at hd ⊢; exact ⟨hd.1, hd.2.2⟩
      rw [← 𝕐                 hsub]
      · apply 𝒬                rfl
        intro d hd
        simp only [𝒜                , 𝒯               ] at hd
        unfold selbergWeights
        rw [if_pos ⟨hd.1.1, hd.2.1⟩]
        have hnu0 : s.nu d ≠ 0 := s.nu_ne_zero hd.1.1
        field_simp
      · intro d hd1 hd2
        simp only [𝒜                , 𝒯               ] at hd1 hd2
        have hnot : ¬ (d ∣ s.prodPrimes ∧ d ≤ D) := by
          intro h; exact hd2 ⟨hd1.1, h.2, hd1.2⟩
        rw [selbergWeights_eq_zero_of_not s hnot, mul_zero]
    rw [hstep1]
    have hswap : ∑ d ∈ s.prodPrimes.divisors.filter (fun d => d ≤ D ∧ l ∣ d),
        ((μ d : ℤ) : ℝ) *
          ∑ m ∈ s.prodPrimes.divisors.filter (fun m => m ≤ D ∧ d ∣ m), s.selbergTerms m =
      ∑ m ∈ s.prodPrimes.divisors.filter (fun m => m ≤ D ∧ l ∣ m),
        s.selbergTerms m * ∑ d ∈ m.divisors.filter (l ∣ ·), ((μ d : ℤ) : ℝ) := by
      simp_rw [𝓍             ]
      trans ∑ d ∈ s.prodPrimes.divisors.filter (fun d => d ≤ D ∧ l ∣ d),
          ∑ m ∈ s.prodPrimes.divisors.filter (fun m => m ≤ D ∧ l ∣ m),
            if d ∣ m then ((μ d : ℤ) : ℝ) * s.selbergTerms m else 0
      · apply 𝒬                rfl
        intro d hd
        simp only [𝒜                ] at hd
        rw [← 𝓲                ]
        apply 𝒬                _ (fun _ _ => rfl)
        ext m
        simp only [𝒜                ]
        exact ⟨fun h => ⟨⟨h.1, h.2.1, hd.2.2.trans h.2.2⟩, h.2.2⟩,
          fun h => ⟨h.1.1, h.1.2.1, h.2⟩⟩
      · rw [𝔡              ]
        apply 𝒬                rfl
        intro m hm
        simp only [𝒜                , 𝒯               ] at hm
        rw [← 𝓲                ]
        apply 𝒬                _ (fun d _ => mul_comm _ _)
        ext d
        simp only [𝒜                , 𝒯               ]
        constructor
        · rintro ⟨⟨⟨hdP, _⟩, hdD, hld⟩, hdm⟩
          exact ⟨⟨hdm, ne_zero_of_dvd_ne_zero hm.1.2 hm.1.1⟩, hld⟩
        · rintro ⟨⟨hdm, _⟩, hld⟩
          have hmpos : 0 < m := 𝒸                  (ne_zero_of_dvd_ne_zero hm.1.2 hm.1.1)
          exact ⟨⟨⟨hdm.trans hm.1.1, hm.1.2⟩, (𝓀             hmpos hdm).trans hm.2.1, hld⟩, hdm⟩
    rw [hswap]
    have hcollapse : ∑ m ∈ s.prodPrimes.divisors.filter (fun m => m ≤ D ∧ l ∣ m),
        s.selbergTerms m * ∑ d ∈ m.divisors.filter (l ∣ ·), ((μ d : ℤ) : ℝ) =
      s.selbergTerms l * ((μ l : ℤ) : ℝ) := by
      have hterm : ∀ m ∈ s.prodPrimes.divisors.filter (fun m => m ≤ D ∧ l ∣ m),
          s.selbergTerms m * ∑ d ∈ m.divisors.filter (l ∣ ·), ((μ d : ℤ) : ℝ) =
            if m = l then s.selbergTerms l * ((μ l : ℤ) : ℝ) else 0 := by
        intro m hm
        simp only [𝒜                ] at hm
        rw [sum_moebius_divisors_mul_eq (s.squarefree_of_mem_divisors_prodPrimes hm.1) hm.2.2]
        split_ifs with hml
        · subst hml; rfl
        · ring
      rw [𝒬                rfl hterm, 𝕄                 ]
      rw [if_pos]
      simp only [𝒜                ]
      exact ⟨hl, hlD, dvd_refl l⟩
    rw [hcollapse]
    ring
  · rw [if_neg hlD]
    apply 𝕆                 
    intro d hd
    split_ifs with hld
    · have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (𝒯.mp                hd).2 (𝒰                       hd)
      have hle : l ≤ d := 𝓀             (𝒸                  hd0) hld
      have hnot : ¬ (d ∣ s.prodPrimes ∧ d ≤ D) := by intro h; omega
      rw [selbergWeights_eq_zero_of_not s hnot, mul_zero]
    · rfl

lemma mainSum_lambdaSquared_selbergWeights {D : ℕ} (hD : 1 ≤ D) :
    s.mainSum (BoundingSieve.lambdaSquared (selbergWeights s D)) = (selbergSum s D)⁻¹ := by
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hS : selbergSum s D ≠ 0 := (selbergSum_pos s hD).ne'
  have hterm : ∀ l ∈ s.prodPrimes.divisors,
      (s.selbergTerms l)⁻¹ *
        (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergWeights s D d else 0) ^ 2 =
      if l ≤ D then s.selbergTerms l / (selbergSum s D) ^ 2 else 0 := by
    intro l hl
    rw [selbergWeights_diag s hD hl]
    split_ifs with hlD
    · have hsq : Squarefree l := s.squarefree_of_mem_divisors_prodPrimes hl
      have hmu_sq : (((μ l : ℤ) : ℝ)) ^ 2 = 1 := by
        rw [𝓷                                              hsq]
        norm_cast
        rw [← pow_mul, mul_comm, pow_mul]
        simp
      have hgpos : s.selbergTerms l ≠ 0 :=
        (s.selbergTerms_pos (𝒰                       hl)).ne'
      calc (s.selbergTerms l)⁻¹ * (((μ l : ℤ) : ℝ) * s.selbergTerms l / selbergSum s D) ^ 2
          = (s.selbergTerms l)⁻¹ * ((((μ l : ℤ) : ℝ)) ^ 2 * (s.selbergTerms l) ^ 2 /
              (selbergSum s D) ^ 2) := by ring
        _ = (s.selbergTerms l)⁻¹ * (1 * (s.selbergTerms l) ^ 2 / (selbergSum s D) ^ 2) := by
              rw [hmu_sq]
        _ = s.selbergTerms l / (selbergSum s D) ^ 2 := by field_simp
    · simp
  rw [𝒬                rfl hterm, ← 𝓲                , ← 𝖐             ]
  change selbergSum s D / (selbergSum s D) ^ 2 = (selbergSum s D)⁻¹
  field_simp

lemma abs_selbergWeights_le {D d : ℕ} (hD : 1 ≤ D) :
    |selbergWeights s D d| ≤ if d ∣ s.prodPrimes ∧ d ≤ D then s.selbergTerms d / s.nu d else 0 := by
  by_cases hd : d ∣ s.prodPrimes ∧ d ≤ D
  · rw [if_pos hd]
    unfold selbergWeights
    rw [if_pos hd]
    have hSpos : 0 < selbergSum s D := selbergSum_pos s hD
    have hnupos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hd.1
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd.1
    have hsum_le : ∑ l ∈ s.prodPrimes.divisors.filter (fun l => l ≤ D ∧ d ∣ l), s.selbergTerms l ≤
        s.selbergTerms d * selbergSum s D := by
      have hbij : ∑ l ∈ s.prodPrimes.divisors.filter (fun l => l ≤ D ∧ d ∣ l), s.selbergTerms l =
          ∑ m ∈ (s.prodPrimes.divisors.filter (fun l => l ≤ D ∧ d ∣ l)).image (· / d),
            s.selbergTerms d * s.selbergTerms m := by
        rw [𝓥               ]
        · apply 𝒬                rfl
          intro l hl
          simp only [𝒜                , 𝒯               ] at hl
          have hl_eq : d * (l / d) = l := 𝒾                   hl.2.2
          have hsq : Squarefree l := s.squarefree_of_dvd_prodPrimes hl.1.1
          have hsq_mul : Squarefree (d * (l / d)) := by rw [hl_eq]; exact hsq
          have hcop : d.Coprime (l / d) := (𝓶.mp                      hsq_mul).1
          rw [← s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop, hl_eq]
        · intro l1 hl1 l2 hl2 heq
          simp only [𝓖             , 𝒜                ] at hl1 hl2
          dsimp only at heq
          rw [← 𝒾                   hl1.2.2, ← 𝒾                   hl2.2.2, heq]
      rw [hbij, ← 𝓍             ]
      have hsub : (s.prodPrimes.divisors.filter (fun l => l ≤ D ∧ d ∣ l)).image (· / d) ⊆
          s.prodPrimes.divisors.filter (· ≤ D) := by
        intro m hm
        simp only [𝓋               , 𝒜                , 𝒯               ] at hm ⊢
        rcases hm with ⟨l, ⟨⟨hlP, hP0⟩, hlD, hdl⟩, rfl⟩
        exact ⟨⟨(𝔗                  hdl).trans hlP, hP0⟩, (Nat.div_le_self l d).trans hlD⟩
      gcongr
      · exact (s.selbergTerms_pos hd.1).le
      · apply 𝒦                                     hsub
        intro m hm _
        exact (s.selbergTerms_pos (𝒰                       (𝒜.mp                 hm).1)).le
    have hsum_nonneg : 0 ≤ ∑ l ∈ s.prodPrimes.divisors.filter (fun l => l ≤ D ∧ d ∣ l),
        s.selbergTerms l := by
      apply 𝓱                
      intro l hl
      exact (s.selbergTerms_pos (𝒰                       (𝒜.mp                 hl).1)).le
    have hmu_le : |((μ d : ℤ) : ℝ)| ≤ 1 := by
      have hsq : Squarefree d := s.squarefree_of_dvd_prodPrimes hd.1
      rw [𝓷                                              hsq]
      simp
    rw [abs_mul, abs_div, abs_of_pos (mul_pos hSpos hnupos), abs_of_nonneg hsum_nonneg]
    calc |((μ d : ℤ) : ℝ)| / (selbergSum s D * s.nu d) *
          ∑ l ∈ s.prodPrimes.divisors.filter (fun l => l ≤ D ∧ d ∣ l), s.selbergTerms l
        ≤ 1 / (selbergSum s D * s.nu d) * (s.selbergTerms d * selbergSum s D) := by
          gcongr
      _ = s.selbergTerms d / s.nu d := by
          field_simp [hSpos.ne', hnupos.ne']
  · rw [if_neg hd, selbergWeights_eq_zero_of_not s hd, abs_zero]

lemma errSum_lambdaSquared_selbergWeights_le {D : ℕ} (hD : 1 ≤ D)
    (hw : ∀ d, d ∣ s.prodPrimes → d ≤ D → s.selbergTerms d / s.nu d ≤ (d : ℝ))
    (hrem : ∀ d, d ∣ s.prodPrimes → |s.rem d| ≤ (d : ℝ)) :
    s.errSum (BoundingSieve.lambdaSquared (selbergWeights s D)) ≤ (D : ℝ) ^ 6 := by
  set w := selbergWeights s D
  set A := s.prodPrimes.divisors.filter (· ≤ D)
  have hcard : A.card ≤ D := by
    have hsub : A ⊆ 𝒢          1 D := by
      intro d hd
      simp only [A, 𝒜                , 𝒯               , 𝒥             ] at hd ⊢
      exact ⟨𝒸                  (ne_zero_of_dvd_ne_zero hd.1.2 hd.1.1), hd.2⟩
    simpa using 𝓔                   hsub
  have hw_le : ∀ d ∈ A, |w d| ≤ (D : ℝ) := by
    intro d hd
    simp only [A, 𝒜                , 𝒯               ] at hd
    calc |w d| ≤ s.selbergTerms d / s.nu d := by
          have := abs_selbergWeights_le s hD (d := d)
          rwa [if_pos ⟨hd.1.1, hd.2⟩] at this
      _ ≤ (d : ℝ) := hw d hd.1.1 hd.2
      _ ≤ (D : ℝ) := by exact_mod_cast hd.2
  have hstep1 : s.errSum (BoundingSieve.lambdaSquared w) ≤
      ∑ d ∈ s.prodPrimes.divisors,
        ∑ d1 ∈ A, ∑ d2 ∈ A,
          if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0 := by
    unfold BoundingSieve.errSum
    apply 𝒷                
    intro d hd
    unfold BoundingSieve.lambdaSquared
    calc |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
            if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| * |s.rem d|
        ≤ (∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
            if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0) * |s.rem d| := by
          gcongr
          calc |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
                  if d = Nat.lcm d1 d2 then w d1 * w d2 else 0|
              ≤ ∑ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors,
                  if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| := 𝔁                         _ _
            _ ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
                  |if d = Nat.lcm d1 d2 then w d1 * w d2 else 0| := by
                apply 𝒷                
                intro d1 _
                exact 𝔁                         _ _
            _ = ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
                  if d = Nat.lcm d1 d2 then |w d1| * |w d2| else 0 := by
                apply 𝒬                rfl; intro d1 _
                apply 𝒬                rfl; intro d2 _
                split_ifs <;> simp [abs_mul]
      _ = ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
            if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0 := by
          simp_rw [𝖏             , ite_mul, zero_mul]
      _ ≤ ∑ d1 ∈ A, ∑ d2 ∈ A,
            if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0 := by
          have h1 : ∀ d1 ∈ d.divisors,
              (∑ d2 ∈ d.divisors,
                if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0) ≤
              if d1 ∈ A then
                (∑ d2 ∈ A, if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0)
              else 0 := by
            intro d1 _
            by_cases hd1A : d1 ∈ A
            · rw [if_pos hd1A]
              calc (∑ d2 ∈ d.divisors,
                      (if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else (0 : ℝ)))
                  = ∑ d2 ∈ d.divisors.filter (· ∈ A),
                      (if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else (0 : ℝ)) := by
                    symm
                    apply 𝕐                 (𝓢                    _ _)
                    intro d2 hd2 hd2not
                    have hnotA : d2 ∉ A := by
                      intro h; exact hd2not (𝒜.mpr                 ⟨hd2, h⟩)
                    have hnot : ¬ (d2 ∣ s.prodPrimes ∧ d2 ≤ D) := by
                      intro h
                      exact hnotA (𝒜.mpr                
                        ⟨𝒯.mpr                ⟨h.1, s.prodPrimes_ne_zero⟩, h.2⟩)
                    simp [w, selbergWeights_eq_zero_of_not s hnot]
                _ ≤ ∑ d2 ∈ A,
                      (if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else (0 : ℝ)) := by
                    apply 𝒦                                    
                    · intro x hx; exact (𝒜.mp                 hx).2
                    · intro x _ _; split_ifs <;> positivity
            · rw [if_neg hd1A]
              have hnot : ¬ (d1 ∣ s.prodPrimes ∧ d1 ≤ D) := by
                intro h
                exact hd1A (𝒜.mpr                
                  ⟨𝒯.mpr                ⟨h.1, s.prodPrimes_ne_zero⟩, h.2⟩)
              apply le_of_eq
              apply 𝕆                 
              intro d2 _
              simp [w, selbergWeights_eq_zero_of_not s hnot]
          calc (∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
                  (if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else (0 : ℝ)))
              ≤ ∑ d1 ∈ d.divisors, (if d1 ∈ A then
                  (∑ d2 ∈ A, (if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else (0 : ℝ)))
                else (0 : ℝ)) := 𝒷                 h1
            _ = ∑ d1 ∈ d.divisors.filter (· ∈ A),
                  ∑ d2 ∈ A, (if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else (0 : ℝ)) := by
                rw [𝓲                ]
            _ ≤ ∑ d1 ∈ A,
                  ∑ d2 ∈ A, (if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else (0 : ℝ)) := by
                apply 𝒦                                    
                · intro x hx; exact (𝒜.mp                 hx).2
                · intro x _ _
                  apply 𝓱                
                  intro y _; split_ifs <;> positivity
  have hstep2 : (∑ d ∈ s.prodPrimes.divisors,
      ∑ d1 ∈ A, ∑ d2 ∈ A,
        if d = Nat.lcm d1 d2 then |w d1| * |w d2| * |s.rem d| else 0) =
      ∑ d1 ∈ A, ∑ d2 ∈ A, |w d1| * |w d2| * |s.rem (Nat.lcm d1 d2)| := by
    rw [𝔡              ]
    apply 𝒬                rfl
    intro d1 hd1
    rw [𝔡              ]
    apply 𝒬                rfl
    intro d2 hd2
    have hlcm : Nat.lcm d1 d2 ∈ s.prodPrimes.divisors := by
      simp only [A, 𝒜                , 𝒯               ] at hd1 hd2 ⊢
      exact ⟨𝕽           hd1.1.1 hd2.1.1, s.prodPrimes_ne_zero⟩
    rw [𝕄                  _ (Nat.lcm d1 d2), if_pos hlcm]
  calc s.errSum (BoundingSieve.lambdaSquared w)
      ≤ ∑ d1 ∈ A, ∑ d2 ∈ A, |w d1| * |w d2| * |s.rem (Nat.lcm d1 d2)| := hstep2 ▸ hstep1
    _ ≤ ∑ _d1 ∈ A, ∑ _d2 ∈ A, (D : ℝ) ^ 4 := by
        apply 𝒷                ; intro d1 hd1
        apply 𝒷                ; intro d2 hd2
        have h1 := hw_le d1 hd1
        have h2 := hw_le d2 hd2
        have hd1P := 𝒰                       (𝒜.mp                 hd1).1
        have hd2P := 𝒰                       (𝒜.mp                 hd2).1
        have hd1D : (d1 : ℝ) ≤ D := by exact_mod_cast (𝒜.mp                 hd1).2
        have hd2D : (d2 : ℝ) ≤ D := by exact_mod_cast (𝒜.mp                 hd2).2
        have h3 : |s.rem (Nat.lcm d1 d2)| ≤ (D : ℝ) ^ 2 := by
          calc |s.rem (Nat.lcm d1 d2)| ≤ (Nat.lcm d1 d2 : ℝ) :=
                hrem _ (𝕽           hd1P hd2P)
            _ ≤ ((d1 * d2 : ℕ) : ℝ) := by
                have hd10 : 0 < d1 := 𝒸                  (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd1P)
                have hd20 : 0 < d2 := 𝒸                  (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hd2P)
                exact_mod_cast 𝓀             (𝕺           hd10 hd20) (Nat.lcm_dvd_mul d1 d2)
            _ = (d1 : ℝ) * (d2 : ℝ) := by push_cast; rfl
            _ ≤ (D : ℝ) * (D : ℝ) := by gcongr
            _ = (D : ℝ) ^ 2 := by ring
        calc |w d1| * |w d2| * |s.rem (Nat.lcm d1 d2)|
            ≤ (D : ℝ) * (D : ℝ) * (D : ℝ) ^ 2 := by gcongr
          _ = (D : ℝ) ^ 4 := by ring
    _ = (A.card : ℝ) * (A.card : ℝ) * (D : ℝ) ^ 4 := by
        simp [mul_assoc]
    _ ≤ (D : ℝ) * (D : ℝ) * (D : ℝ) ^ 4 := by gcongr
    _ = (D : ℝ) ^ 6 := by ring

end SelbergOptimal

section SelbergDenominator

noncomputable def g2 (l : ℕ) : ℝ :=
  ∏ p ∈ l.primeFactors, (2 : ℝ) / ((p : ℝ) - 2)

lemma g2_nonneg (l : ℕ) (hl : ∀ p ∈ l.primeFactors, 3 ≤ p) : 0 ≤ g2 l := by
  unfold g2
  apply 𝓘                 
  intro p hp
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hl p hp
  have hp2 : (0 : ℝ) < (p : ℝ) - 2 := by linarith
  positivity

lemma g2_mul_of_coprime {a b : ℕ} (h : a.Coprime b) : g2 (a * b) = g2 a * g2 b := by
  unfold g2
  rw [h.primeFactors_mul, 𝔖                 h.disjoint_primeFactors]

lemma sum_e_add_one_div_pow_le {q : ℕ} (hq : 3 ≤ q) (E : ℕ) :
    ∑ e ∈ 𝒢          1 E, ((e + 1 : ℕ) : ℝ) / (q : ℝ) ^ e ≤ 2 / ((q : ℝ) - 2) := by
  set x : ℝ := (1 : ℝ) / q
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hxpos : 0 < x := by positivity
  have hxle : x ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hq3
  have hid : (1 - x) ^ 2 * ∑ e ∈ 𝒢          1 E, ((e + 1 : ℕ) : ℝ) * x ^ e =
      2 * x - x ^ 2 - ((E + 2 : ℕ) : ℝ) * x ^ (E + 1) + ((E + 1 : ℕ) : ℝ) * x ^ (E + 2) := by
    induction E with
    | zero => simp
    | succ m ih =>
      rw [𝓬                       (by omega), mul_add, ih]
      push_cast
      ring
  have hrem_nonneg : 0 ≤ ((E + 2 : ℕ) : ℝ) * x ^ (E + 1) - ((E + 1 : ℕ) : ℝ) * x ^ (E + 2) := by
    have hfactor : ((E + 2 : ℕ) : ℝ) * x ^ (E + 1) - ((E + 1 : ℕ) : ℝ) * x ^ (E + 2) =
        x ^ (E + 1) * (((E + 2 : ℕ) : ℝ) - ((E + 1 : ℕ) : ℝ) * x) := by ring
    rw [hfactor]
    apply mul_nonneg (by positivity)
    push_cast
    nlinarith
  have hbound1 : (1 - x) ^ 2 * ∑ e ∈ 𝒢          1 E, ((e + 1 : ℕ) : ℝ) * x ^ e ≤
      2 * x - x ^ 2 := by linarith
  have hsum_eq : ∑ e ∈ 𝒢          1 E, ((e + 1 : ℕ) : ℝ) / (q : ℝ) ^ e =
      ∑ e ∈ 𝒢          1 E, ((e + 1 : ℕ) : ℝ) * x ^ e := by
    apply 𝒬                rfl
    intro e _
    simp [x, div_eq_mul_inv, inv_pow]
  rw [hsum_eq]
  have h1mx : 0 < (1 - x) ^ 2 := by nlinarith
  have hbound2 : ∑ e ∈ 𝒢          1 E, ((e + 1 : ℕ) : ℝ) * x ^ e ≤
      (2 * x - x ^ 2) / (1 - x) ^ 2 := (le_div_iff₀' h1mx).mpr hbound1
  have hbound3 : (2 * x - x ^ 2) / (1 - x) ^ 2 ≤ 2 / ((q : ℝ) - 2) := by
    have hq0 : (q : ℝ) ≠ 0 := by linarith
    have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
    have hq2 : (q : ℝ) - 2 ≠ 0 := by linarith
    have heq : (2 * x - x ^ 2) / (1 - x) ^ 2 = (2 * (q : ℝ) - 1) / ((q : ℝ) - 1) ^ 2 := by
      simp only [x]
      field_simp
    rw [heq, div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith
  exact hbound2.trans hbound3

def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

lemma rad_dvd (n : ℕ) : rad n ∣ n := Nat.prod_primeFactors_dvd n

lemma rad_primeFactors (n : ℕ) : (rad n).primeFactors = n.primeFactors := by
  unfold rad
  exact 𝓏                     fun p hp => 𝒳                             hp

lemma sum_divisors_div_self_of_rad_eq (D l : ℕ)
    (hl_odd : ∀ p ∈ l.primeFactors, 3 ≤ p) :
    ∑ n ∈ (𝒢          1 D).filter (fun n => rad n = l), ((n.divisors.card : ℝ) / n) ≤ g2 l := by
  set S := (𝒢          1 D).filter (fun n => rad n = l)
  set P := l.primeFactors
  set box := Fintype.piFinset (fun _ : P => 𝒢          1 D)
  let facFn : ℕ → (P → ℕ) := fun n p => n.factorization p.1
  have hmaps : ∀ n ∈ S, facFn n ∈ box := by
    intro n hn
    simp only [S, 𝒜                , 𝒥             ] at hn
    have hn0 : n ≠ 0 := by omega
    have hpf : n.primeFactors = P := by
      rw [← rad_primeFactors n, hn.2]
    rw [Fintype.mem_piFinset]
    intro p
    rw [𝒥             ]
    have hp_mem : p.1 ∈ n.primeFactors := by rw [hpf]; exact p.2
    have hpos : 0 < n.factorization p.1 :=
      Nat.Prime.factorization_pos_of_dvd (𝒳                             hp_mem) hn0
        (𝒽                           hp_mem)
    have hle : n.factorization p.1 ≤ D := by
      have hp2 : 2 ≤ p.1 := (𝒳                             hp_mem).two_le
      have hpow : p.1 ^ (n.factorization p.1) ≤ n :=
        𝓀             (𝒸                  hn0) (Nat.ordProj_dvd n p.1)
      have hlin : n.factorization p.1 ≤ 2 ^ (n.factorization p.1) := Nat.lt_two_pow_self.le
      have hpow2 : 2 ^ (n.factorization p.1) ≤ p.1 ^ (n.factorization p.1) :=
        Nat.pow_le_pow_left hp2 _
      omega
    exact ⟨hpos, hle⟩
  have hinj : 𝔵         facFn (↑S : Set ℕ) := by
    intro n1 hn1 n2 hn2 heq
    simp only [S, 𝓖             , 𝒜                , 𝒥             ] at hn1 hn2
    have hn10 : n1 ≠ 0 := by omega
    have hn20 : n2 ≠ 0 := by omega
    have hpf1 : n1.primeFactors = P := by rw [← rad_primeFactors n1, hn1.2]
    have hpf2 : n2.primeFactors = P := by rw [← rad_primeFactors n2, hn2.2]
    rw [← 𝓯                                  hn10, ← 𝓯                                  hn20]
    simp only [Finsupp.prod, 𝔫                        , hpf1, hpf2]
    apply 𝓳                 rfl
    intro p hp
    have := congrFun heq ⟨p, hp⟩
    simp only [facFn] at this
    rw [this]
  have hval : ∀ n ∈ S, ((n.divisors.card : ℝ) / n) =
      ∏ p : P, ((facFn n p + 1 : ℕ) : ℝ) / (p.1 : ℝ) ^ (facFn n p) := by
    intro n hn
    simp only [S, 𝒜                , 𝒥             ] at hn
    have hn0 : n ≠ 0 := by omega
    have hpf : n.primeFactors = P := by rw [← rad_primeFactors n, hn.2]
    have hcard : n.divisors.card = ∏ p ∈ P, (n.factorization p + 1) := by
      rw [Nat.card_divisors hn0, hpf]
    have hn_eq : n = ∏ p ∈ P, p ^ (n.factorization p) := by
      conv_lhs => rw [← 𝓯                                  hn0]
      simp only [Finsupp.prod, 𝔫                        , hpf]
    calc ((n.divisors.card : ℝ) / (n : ℝ))
        = (((∏ p ∈ P, (n.factorization p + 1)) : ℕ) : ℝ) /
            (((∏ p ∈ P, p ^ (n.factorization p)) : ℕ) : ℝ) :=
          congrArg₂ (· / ·) (by exact_mod_cast hcard) (by exact_mod_cast hn_eq)
      _ = ∏ p ∈ P, ((n.factorization p + 1 : ℕ) : ℝ) / (p : ℝ) ^ (n.factorization p) := by
          push_cast; rw [← 𝔩                      ]
      _ = ∏ p : P, ((facFn n p + 1 : ℕ) : ℝ) / (p.1 : ℝ) ^ (facFn n p) := by
          rw [← 𝔷                    P]
  calc ∑ n ∈ S, ((n.divisors.card : ℝ) / n)
      = ∑ n ∈ S, ∏ p : P, ((facFn n p + 1 : ℕ) : ℝ) / (p.1 : ℝ) ^ (facFn n p) :=
        𝒬                rfl hval
    _ = ∑ f ∈ S.image facFn, ∏ p : P, ((f p + 1 : ℕ) : ℝ) / (p.1 : ℝ) ^ (f p) :=
        (𝓥                (f := fun f : P → ℕ =>
          ∏ p : P, ((f p + 1 : ℕ) : ℝ) / (p.1 : ℝ) ^ (f p)) hinj).symm
    _ ≤ ∑ f ∈ box, ∏ p : P, ((f p + 1 : ℕ) : ℝ) / (p.1 : ℝ) ^ (f p) := by
        apply 𝒦                                    
        · intro f hf
          rcases 𝓋.mp                hf with ⟨n, hn, rfl⟩
          exact hmaps n hn
        · intro f _ _
          apply 𝓘                 
          intro p _; positivity
    _ = ∏ p : P, ∑ e ∈ 𝒢          1 D, ((e + 1 : ℕ) : ℝ) / (p.1 : ℝ) ^ e :=
        𝖎                        (𝒢          1 D) (fun (p : P) (e : ℕ) =>
          ((e + 1 : ℕ) : ℝ) / (p.1 : ℝ) ^ e)
    _ ≤ ∏ p : P, (2 : ℝ) / ((p.1 : ℝ) - 2) := by
        apply 𝓻                  
        · intro p _
          apply 𝓱                ; intro e _; positivity
        · intro p _
          exact sum_e_add_one_div_pow_le (hl_odd p.1 p.2) D
    _ = g2 l := by
        unfold g2
        exact 𝔷                    P (fun p => (2 : ℝ) / ((p : ℝ) - 2))

lemma selberg_denom_full_ge (D : ℕ) (hD : 100 ≤ D) :
    (1 / 64 : ℝ) * (𝒞        D) ^ 2 ≤
      ∑ l ∈ (∏ p ∈ (𝒢          3 D).filter Nat.Prime, p).divisors.filter (· ≤ D), g2 l := by
  set P_odd := ∏ p ∈ (𝒢          3 D).filter Nat.Prime, p
  have hP_pos : 0 < P_odd := 𝔉               fun p hp => (𝒜.mp                 hp).2.pos
  have hP_pf : P_odd.primeFactors = (𝒢          3 D).filter Nat.Prime :=
    𝓏                     fun p hp => (𝒜.mp                 hp).2
  set Lset := P_odd.divisors.filter (· ≤ D)
  have hsum_ge_odd : ∑ n ∈ (𝒢          1 D).filter Odd, ((n.divisors.card : ℝ) / n) ≤
      ∑ l ∈ Lset, g2 l := by
    have hmaps : ∀ n ∈ (𝒢          1 D).filter Odd, rad n ∈ Lset := by
      intro n hn
      simp only [𝒜                , 𝒥             ] at hn
      simp only [Lset, 𝒜                , 𝒯               ]
      refine ⟨⟨?_, hP_pos.ne'⟩, (𝓀             (by omega) (rad_dvd n)).trans hn.1.2⟩
      unfold rad
      apply 𝓆                             
      intro p hp
      have hp_prime := 𝒳                             hp
      have hp_dvd := 𝒽                           hp
      have hp_ne2 : p ≠ 2 := by
        intro h2; subst h2
        rcases hn.2 with ⟨k, hk⟩
        omega
      have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
      have hpD : p ≤ D := (𝓀             (by omega) hp_dvd).trans hn.1.2
      exact 𝒜.mpr                 ⟨𝒥.mpr              ⟨hp3, hpD⟩, hp_prime⟩
    rw [← 𝔘                               hmaps]
    apply 𝒷                
    intro l hl
    have hlP : l ∣ P_odd := 𝒰                       (𝒜.mp                 hl).1
    have hl_odd : ∀ p ∈ l.primeFactors, 3 ≤ p := by
      intro p hp
      have hpP : p ∈ P_odd.primeFactors :=
        𝓸                     hlP hP_pos.ne' hp
      rw [hP_pf] at hpP
      exact (𝒥.mp              (𝒜.mp                 hpP).1).1
    calc ∑ n ∈ ((𝒢          1 D).filter Odd).filter (fun n => rad n = l),
            ((n.divisors.card : ℝ) / n)
        ≤ ∑ n ∈ (𝒢          1 D).filter (fun n => rad n = l),
            ((n.divisors.card : ℝ) / n) := by
          apply 𝒦                                    
          · intro n hn
            simp only [𝒜                ] at hn ⊢
            exact ⟨hn.1.1, hn.2⟩
          · intro n _ _; positivity
      _ ≤ g2 l := sum_divisors_div_self_of_rad_eq D l hl_odd
  set B := Nat.sqrt D
  have hB_ge : 10 ≤ B := by
    rw [Nat.le_sqrt]
    omega
  set O := (𝒢          1 B).filter Odd
  have hsq_le : (∑ a ∈ O, (1 : ℝ) / a) ^ 2 ≤
      ∑ n ∈ (𝒢          1 D).filter Odd, ((n.divisors.card : ℝ) / n) := by
    rw [sq, 𝕃                 , ← 𝔾                  ]
    have hmaps : ∀ ab ∈ O ×ˢ O, ab.1 * ab.2 ∈ (𝒢          1 D).filter Odd := by
      intro ab hab
      simp only [𝓙                 , O, 𝒜                , 𝒥             ] at hab ⊢
      refine ⟨⟨𝕺           (by omega) (by omega), ?_⟩, hab.1.2.mul hab.2.2⟩
      exact (Nat.mul_le_mul hab.1.1.2 hab.2.1.2).trans (Nat.sqrt_le D)
    rw [← 𝔘                               hmaps]
    apply 𝒷                
    intro n hn
    have hterm_eq : ∀ ab ∈ (O ×ˢ O).filter (fun ab => ab.1 * ab.2 = n),
        (1 : ℝ) / ab.1 * ((1 : ℝ) / ab.2) = (1 : ℝ) / n := by
      intro ab hab
      have heq := (𝒜.mp                 hab).2
      rw [← heq]
      push_cast
      ring
    rw [𝒬                rfl hterm_eq, 𝕚               , nsmul_eq_mul, mul_one_div]
    gcongr
    have hsub : ((O ×ˢ O).filter (fun ab => ab.1 * ab.2 = n)).image Prod.fst ⊆ n.divisors := by
      intro a ha
      simp only [𝓋               , 𝒜                ] at ha
      rcases ha with ⟨⟨a, b⟩, ⟨_, hab⟩, rfl⟩
      simp only [𝒜                , 𝒥             ] at hn
      exact 𝒯.mpr                ⟨⟨b, hab.symm⟩, by omega⟩
    have hinj : 𝔵         Prod.fst (↑((O ×ˢ O).filter (fun ab => ab.1 * ab.2 = n)) : Set (ℕ × ℕ)) := by
      intro x hx y hy hxy
      simp only [𝓖             , 𝒜                , 𝓙                 , O, 𝒥             ] at hx hy
      have hx1 : 0 < x.1 := by omega
      ext
      · exact hxy
      · have : x.1 * x.2 = x.1 * y.2 := by rw [hx.2, ← hy.2, hxy]
        exact Nat.eq_of_mul_eq_mul_left hx1 this
    rw [← 𝓿                          hinj]
    exact_mod_cast 𝓔                   hsub
  have hodd_ge : (1 / 2 : ℝ) * 𝒞        ((B : ℝ) / 2) ≤ ∑ a ∈ O, (1 : ℝ) / a :=
    sum_one_div_odd_ge B (by omega)
  have hlog_ge : (1 / 4 : ℝ) * 𝒞        D ≤ 𝒞        ((B : ℝ) / 2) := by
    have hD_pos : (0 : ℝ) < D := by positivity
    have hB_pos : (0 : ℝ) < (B : ℝ) / 2 := by
      have : (10 : ℝ) ≤ B := by exact_mod_cast hB_ge
      linarith
    have hB_lower : (D : ℝ) ^ (1 / 4 : ℝ) ≤ (B : ℝ) / 2 := by
      have hD_le : (D : ℝ) ≤ ((B + 1 : ℕ) : ℝ) ^ 2 := by
        have h1 : D < (B + 1) ^ 2 := by
          simpa [sq] using Nat.lt_succ_sqrt D
        exact_mod_cast h1.le
      have hB1 : ((B + 1 : ℕ) : ℝ) ≤ (11 / 10 : ℝ) * B := by
        have hB10 : (10 : ℝ) ≤ B := by exact_mod_cast hB_ge
        push_cast
        linarith
      have hpow4 : (D : ℝ) ≤ ((B : ℝ) / 2) ^ 4 := by
        have hB10 : (10 : ℝ) ≤ B := by exact_mod_cast hB_ge
        calc (D : ℝ) ≤ ((B + 1 : ℕ) : ℝ) ^ 2 := hD_le
          _ ≤ ((11 / 10 : ℝ) * B) ^ 2 := by gcongr
          _ ≤ ((B : ℝ) / 2) ^ 4 := by nlinarith [sq_nonneg ((B : ℝ) - 10)]
      have := 𝕟                 hD_pos.le hpow4 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rw [← 𝔚                 ((B : ℝ) / 2) 4, ← Đ             hB_pos.le] at this
      norm_num at this
      exact this
    have hlog := 𝒴               (𝔍                    hD_pos _) hB_lower
    rwa [Ė             hD_pos] at hlog
  have hD_log_nonneg : 0 ≤ 𝒞        D := 𝓫               (by exact_mod_cast (show 1 ≤ D by omega))
  have hsq_final : (1 / 64 : ℝ) * (𝒞        D) ^ 2 ≤ (∑ a ∈ O, (1 : ℝ) / a) ^ 2 := by
    have hlin : (1 / 8 : ℝ) * 𝒞        D ≤ ∑ a ∈ O, (1 : ℝ) / a := by linarith
    nlinarith
  exact hsq_final.trans (hsq_le.trans hsum_ge_odd)

lemma selberg_denom_factor_ge (h D : ℕ) (hh : 4 ≤ h) (hD : 100 ≤ D) :
    (1 / 64 : ℝ) * (𝒞        D) ^ 2 ≤
      (∏ p ∈ h.primesBelow.filter (fun p => 3 ≤ p), (1 - (2 : ℝ) / p)⁻¹) *
        ∑ l ∈ (∏ p ∈ (𝒢          h D).filter Nat.Prime, p).divisors.filter (· ≤ D), g2 l := by
  set P_all := ∏ p ∈ (𝒢          3 D).filter Nat.Prime, p
  set P_lo := ∏ p ∈ (𝒢          3 (min (h - 1) D)).filter Nat.Prime, p
  set P_hi := ∏ p ∈ (𝒢          h D).filter Nat.Prime, p
  have hdisj : Disjoint ((𝒢          3 (min (h - 1) D)).filter Nat.Prime)
      ((𝒢          h D).filter Nat.Prime) := by
    rw [𝓑                   ]
    intro p hp1 hp2
    simp only [𝒜                , 𝒥             ] at hp1 hp2
    omega
  have hunion : (𝒢          3 D).filter Nat.Prime =
      (𝒢          3 (min (h - 1) D)).filter Nat.Prime ∪ (𝒢          h D).filter Nat.Prime := by
    ext p
    simp only [𝒜                , 𝒥             , 𝕛               ]
    constructor
    · rintro ⟨⟨h3, hD'⟩, hp⟩
      by_cases hph : p < h
      · left; exact ⟨⟨h3, by omega⟩, hp⟩
      · right; exact ⟨⟨by omega, hD'⟩, hp⟩
    · rintro (⟨⟨h3, hle⟩, hp⟩ | ⟨⟨hge, hD'⟩, hp⟩)
      · exact ⟨⟨h3, by omega⟩, hp⟩
      · exact ⟨⟨by omega, hD'⟩, hp⟩
  have hP_eq : P_all = P_lo * P_hi := by
    simp only [P_all, P_lo, P_hi, hunion, 𝔖                 hdisj]
  have hcop : P_lo.Coprime P_hi := by
    apply 𝔬.mpr                        ; intro p hp
    apply Nat.coprime_prod_right_iff.mpr; intro q hq
    have hpq : p ≠ q := fun heq => 𝓑.mp                    hdisj hp (heq ▸ hq)
    exact (𝓮                  (𝒜.mp                 hp).2 (𝒜.mp                 hq).2).mpr hpq
  have hP_lo_sq : Squarefree P_lo := by
    apply 𝓂                                           
    · intro p hp q hq hpq
      exact 𝓧.mp                         
        ((𝓮                  (𝒜.mp                 hp).2 (𝒜.mp                 hq).2).mpr hpq)
    · intro p hp; exact (𝒜.mp                 hp).2.squarefree
  have hP_lo_pf : P_lo.primeFactors = (𝒢          3 (min (h - 1) D)).filter Nat.Prime :=
    𝓏                     fun p hp => (𝒜.mp                 hp).2
  have hsum_lo : ∑ l1 ∈ P_lo.divisors, g2 l1 =
      ∏ p ∈ (𝒢          3 (min (h - 1) D)).filter Nat.Prime, (1 - (2 : ℝ) / p)⁻¹ := by
    let f : ArithmeticFunction ℝ := 𝓜                                   (fun p => (2 : ℝ) / ((p : ℝ) - 2))
    have hf_mult : f.IsMultiplicative := 𝓚                                                    _
    have hf_eq : ∀ d ∈ P_lo.divisors, g2 d = f d := by
      intro d hd
      have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hP_lo_sq.ne_zero (𝒰                       hd)
      simp [g2, f, 𝓒                                         hd0]
    rw [𝒬                rfl hf_eq]
    have hprod := hf_mult.prodPrimeFactors_one_add_of_squarefree hP_lo_sq
    rw [← hprod, hP_lo_pf]
    apply 𝓳                 rfl
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (𝒥.mp              (𝒜.mp                 hp).1).1
    have hp0 : p ≠ 0 := by have := (𝒜.mp                 hp).2.pos; omega
    have hne : (p : ℝ) - 2 ≠ 0 := by linarith
    have hfp : f p = (2 : ℝ) / ((p : ℝ) - 2) := by
      rw [show f p = ∏ q ∈ p.primeFactors, (2 : ℝ) / ((q : ℝ) - 2) from
        𝓒                                         hp0]
      rw [(𝒜.mp                 hp).2.primeFactors, 𝔳                    ]
    rw [hfp]
    field_simp
    ring
  have hlo_le : ∏ p ∈ (𝒢          3 (min (h - 1) D)).filter Nat.Prime, (1 - (2 : ℝ) / p)⁻¹ ≤
      ∏ p ∈ h.primesBelow.filter (fun p => 3 ≤ p), (1 - (2 : ℝ) / p)⁻¹ := by
    have hsub : (𝒢          3 (min (h - 1) D)).filter Nat.Prime ⊆
        h.primesBelow.filter (fun p => 3 ≤ p) := by
      intro p hp
      simp only [𝒜                , 𝒥             , 𝓾                  ] at hp ⊢
      exact ⟨⟨by omega, hp.2⟩, hp.1.1⟩
    rw [← 𝕒                 hsub]
    apply le_mul_of_one_le_left
    · apply 𝓘                 
      intro p hp
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (𝒥.mp              (𝒜.mp                 hp).1).1
      have hpos : 0 < 1 - (2 : ℝ) / p := by
        have : (2 : ℝ) / p ≤ 2 / 3 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      positivity
    · apply one_le_prod_real
      intro p hp
      have hp_mem := (𝕝.mp                hp).1
      have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (𝒜.mp                 hp_mem).2
      have hpos : 0 < 1 - (2 : ℝ) / p := by
        have : (2 : ℝ) / p ≤ 2 / 3 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        linarith
      exact (one_le_inv₀ hpos).mpr (by linarith [show (0 : ℝ) < 2 / p by positivity])
  have hsplit : ∑ l ∈ P_all.divisors.filter (· ≤ D), g2 l ≤
      (∑ l1 ∈ P_lo.divisors, g2 l1) * ∑ l2 ∈ P_hi.divisors.filter (· ≤ D), g2 l2 := by
    rw [𝕃                 , ← 𝔾                  ]
    have hmap : ∀ l ∈ P_all.divisors.filter (· ≤ D),
        (l.gcd P_lo, l.gcd P_hi) ∈ P_lo.divisors ×ˢ P_hi.divisors.filter (· ≤ D) := by
      intro l hl
      simp only [𝒜                , 𝒯               ] at hl
      simp only [𝓙                 , 𝒜                , 𝒯               ]
      have hl0 : 0 < l := 𝒸                  (ne_zero_of_dvd_ne_zero hl.1.2 hl.1.1)
      have hP_lo0 : P_lo ≠ 0 := hP_lo_sq.ne_zero
      have hP_hi0 : P_hi ≠ 0 := (𝔉               fun p hp => (𝒜.mp                 hp).2.pos).ne'
      exact ⟨⟨𝓓                 l P_lo, hP_lo0⟩,
        ⟨⟨𝓓                 l P_hi, hP_hi0⟩, (𝓀             hl0 (𝔈                l P_hi)).trans hl.2⟩⟩
    have hP_all_sq : Squarefree P_all := by
      apply 𝓂                                           
      · intro p hp q hq hpq
        exact 𝓧.mp                         
          ((𝓮                  (𝒜.mp                 hp).2 (𝒜.mp                 hq).2).mpr hpq)
      · intro p hp; exact (𝒜.mp                 hp).2.squarefree
    have hl_factor : ∀ l ∈ P_all.divisors.filter (· ≤ D),
        l.gcd P_lo * l.gcd P_hi = l := by
      intro l hl
      have hlP : l ∣ P_lo * P_hi := hP_eq ▸ 𝒰                       (𝒜.mp                 hl).1
      have hlsq : Squarefree l := hP_all_sq.squarefree_of_dvd (𝒰                       (𝒜.mp                 hl).1)
      have hcop_g : (l.gcd P_lo).Coprime (l.gcd P_hi) :=
        hcop.coprime_dvd_left (𝓓                 l P_lo) |>.coprime_dvd_right (𝓓                 l P_hi)
      have hdvd1 : l.gcd P_lo * l.gcd P_hi ∣ l :=
        hcop_g.mul_dvd_of_dvd_of_dvd (𝔈                l P_lo) (𝔈                l P_hi)
      have hdvd2 : l ∣ l.gcd P_lo * l.gcd P_hi := by
        have hpart : l.primeFactors =
            l.primeFactors.filter (· ∣ P_lo) ∪ l.primeFactors.filter (fun p => ¬ p ∣ P_lo) := by
          ext p; simp only [𝕛               , 𝒜                ]; tauto
        have hdj : Disjoint (l.primeFactors.filter (· ∣ P_lo))
            (l.primeFactors.filter (fun p => ¬ p ∣ P_lo)) := by
          rw [𝓑                   ]; intro p h1 h2
          exact (𝒜.mp                 h2).2 (𝒜.mp                 h1).2
        conv_lhs => rw [← 𝒶                                   hlsq, hpart, 𝔖                 hdj]
        apply mul_dvd_mul
        · have h1 : ∏ p ∈ l.primeFactors.filter (· ∣ P_lo), p ∣ l := by
            conv_rhs => rw [← 𝒶                                   hlsq]
            exact 𝓆                              _ _ _ (𝓢                    _ _)
          have h2 : ∏ p ∈ l.primeFactors.filter (· ∣ P_lo), p ∣ P_lo := by
            have hP_lo_pf' : l.primeFactors.filter (· ∣ P_lo) ⊆ P_lo.primeFactors := by
              intro p hp
              have hp1 := (𝒜.mp                 hp).1
              have hp2 := (𝒜.mp                 hp).2
              exact (𝒳                             hp1).mem_primeFactors hp2 hP_lo_sq.ne_zero
            conv_rhs => rw [← 𝒶                                   hP_lo_sq]
            exact 𝓆                              _ _ _ hP_lo_pf'
          exact 𝔤           h1 h2
        · have hP_hi_sq : Squarefree P_hi := by
            apply 𝓂                                           
            · intro p hp q hq hpq
              exact 𝓧.mp                         
                ((𝓮                  (𝒜.mp                 hp).2 (𝒜.mp                 hq).2).mpr hpq)
            · intro p hp; exact (𝒜.mp                 hp).2.squarefree
          have h1 : ∏ p ∈ l.primeFactors.filter (fun p => ¬ p ∣ P_lo), p ∣ l := by
            conv_rhs => rw [← 𝒶                                   hlsq]
            exact 𝓆                              _ _ _ (𝓢                    _ _)
          have h2 : ∏ p ∈ l.primeFactors.filter (fun p => ¬ p ∣ P_lo), p ∣ P_hi := by
            have hsub : l.primeFactors.filter (fun p => ¬ p ∣ P_lo) ⊆ P_hi.primeFactors := by
              intro p hp
              have hp1 := (𝒜.mp                 hp).1
              have hp_not := (𝒜.mp                 hp).2
              have hp_prime := 𝒳                             hp1
              have hp_dvd_mul : p ∣ P_lo * P_hi := (𝒽                           hp1).trans hlP
              rcases hp_prime.dvd_mul.mp hp_dvd_mul with hlo | hhi
              · exact absurd hlo hp_not
              · exact hp_prime.mem_primeFactors hhi hP_hi_sq.ne_zero
            conv_rhs => rw [← 𝒶                                   hP_hi_sq]
            exact 𝓆                              _ _ _ hsub
          exact 𝔤           h1 h2
      exact Nat.dvd_antisymm hdvd1 hdvd2
    have hinj : 𝔵         (fun l : ℕ => (l.gcd P_lo, l.gcd P_hi))
        (↑(P_all.divisors.filter (· ≤ D)) : Set ℕ) := by
      intro l1 hl1 l2 hl2 heq
      dsimp only at heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      rw [← hl_factor l1 (𝓖.mp              hl1), ← hl_factor l2 (𝓖.mp              hl2), h1, h2]
    have hval : ∀ l ∈ P_all.divisors.filter (· ≤ D),
        g2 l = g2 (l.gcd P_lo) * g2 (l.gcd P_hi) := by
      intro l hl
      have hcop_g : (l.gcd P_lo).Coprime (l.gcd P_hi) :=
        hcop.coprime_dvd_left (𝓓                 l P_lo) |>.coprime_dvd_right (𝓓                 l P_hi)
      rw [← g2_mul_of_coprime hcop_g, hl_factor l hl]
    calc ∑ l ∈ P_all.divisors.filter (· ≤ D), g2 l
        = ∑ l ∈ P_all.divisors.filter (· ≤ D), g2 (l.gcd P_lo) * g2 (l.gcd P_hi) :=
          𝒬                rfl hval
      _ = ∑ ab ∈ (P_all.divisors.filter (· ≤ D)).image (fun l : ℕ => (l.gcd P_lo, l.gcd P_hi)),
            g2 ab.1 * g2 ab.2 := (𝓥                (f := fun ab : ℕ × ℕ => g2 ab.1 * g2 ab.2) hinj).symm
      _ ≤ ∑ ab ∈ P_lo.divisors ×ˢ P_hi.divisors.filter (· ≤ D), g2 ab.1 * g2 ab.2 := by
          apply 𝒦                                    
          · intro ab hab
            rcases 𝓋.mp                hab with ⟨l, hl, rfl⟩
            exact hmap l hl
          · intro ab hab _
            simp only [𝓙                 , 𝒜                , 𝒯               ] at hab
            apply mul_nonneg
            · apply g2_nonneg
              intro p hp
              have hpP : p ∈ P_lo.primeFactors :=
                𝓸                     hab.1.1 hab.1.2 hp
              rw [hP_lo_pf] at hpP
              exact (𝒥.mp              (𝒜.mp                 hpP).1).1
            · apply g2_nonneg
              intro p hp
              have hP_hi_pf : P_hi.primeFactors = (𝒢          h D).filter Nat.Prime :=
                𝓏                     fun q hq => (𝒜.mp                 hq).2
              have hpP : p ∈ P_hi.primeFactors :=
                𝓸                     hab.2.1.1 hab.2.1.2 hp
              rw [hP_hi_pf] at hpP
              have := (𝒥.mp              (𝒜.mp                 hpP).1).1
              omega
  have hhi_nonneg : 0 ≤ ∑ l2 ∈ P_hi.divisors.filter (· ≤ D), g2 l2 := by
    apply 𝓱                
    intro l2 hl2
    have hP_hi_pf : P_hi.primeFactors = (𝒢          h D).filter Nat.Prime :=
      𝓏                     fun q hq => (𝒜.mp                 hq).2
    apply g2_nonneg
    intro p hp
    have hl2_div := 𝒯.mp                (𝒜.mp                 hl2).1
    have hpP : p ∈ P_hi.primeFactors := 𝓸                     hl2_div.1 hl2_div.2 hp
    rw [hP_hi_pf] at hpP
    have := (𝒥.mp              (𝒜.mp                 hpP).1).1
    omega
  calc (1 / 64 : ℝ) * (𝒞        D) ^ 2
      ≤ ∑ l ∈ P_all.divisors.filter (· ≤ D), g2 l := selberg_denom_full_ge D hD
    _ ≤ (∑ l1 ∈ P_lo.divisors, g2 l1) * ∑ l2 ∈ P_hi.divisors.filter (· ≤ D), g2 l2 := hsplit
    _ = (∏ p ∈ (𝒢          3 (min (h - 1) D)).filter Nat.Prime, (1 - (2 : ℝ) / p)⁻¹) *
          ∑ l2 ∈ P_hi.divisors.filter (· ≤ D), g2 l2 := by rw [hsum_lo]
    _ ≤ (∏ p ∈ h.primesBelow.filter (fun p => 3 ≤ p), (1 - (2 : ℝ) / p)⁻¹) *
          ∑ l2 ∈ P_hi.divisors.filter (· ≤ D), g2 l2 := by gcongr

end SelbergDenominator

section PairSieve

lemma count_Ico_mod_eq (K N d : ℕ) (hd : 0 < d) (r : ZMod d) :
    |(((𝒱          K (K + N)).filter (fun k : ℕ => (k : ZMod d) = r)).card : ℝ) - (N : ℝ) / d| ≤ 1 := by
  have : NeZero d := ⟨hd.ne'⟩
  set q := N / d
  set rem := N % d
  have hN : N = q * d + rem := by rw [mul_comm]; exact (𝕯               N d).symm
  have hrem : rem < d := Nat.mod_lt N hd
  have hblock : ∀ m : ℕ, ((𝒱          m (m + d)).filter (fun k : ℕ => (k : ZMod d) = r)).card = 1 := by
    intro m
    let f : ℕ → ZMod d := fun k => (k : ZMod d)
    have hbij : 𝕰            f (𝒱          m (m + d)) = 𝓐           := by
      apply 𝖛                     
      rw [𝓿                         ]
      · simp [Ċ        ]
      · intro a ha b hb hab
        simp only [𝓖             , 𝓇             ] at ha hb
        have hmod : a ≡ b [MOD d] := by
          have := congrArg 𝕮        hab
          simpa [f, 𝕿        , 𝔞               ] using this
        rcases le_total a b with hle | hle
        · have hsub : d ∣ b - a := (𝔃                  hle).mp hmod
          rcases eq_or_ne (b - a) 0 with h0 | hne
          · omega
          · exact absurd (𝓀             (by omega) hsub) (by omega)
        · have hsub : d ∣ a - b := (𝔃                  hle).mp hmod.symm
          rcases eq_or_ne (a - b) 0 with h0 | hne
          · omega
          · exact absurd (𝓀             (by omega) hsub) (by omega)
    have hex : ∃ k ∈ 𝒱          m (m + d), (k : ZMod d) = r := by
      have : r ∈ 𝕰            f (𝒱          m (m + d)) := hbij ▸ 𝓛               r
      simpa [f] using this
    rcases hex with ⟨k0, hk0, hr0⟩
    have hsing : (𝒱          m (m + d)).filter (fun k : ℕ => (k : ZMod d) = r) = {k0} := by
      ext k
      simp only [𝒜                , 𝔸                   ]
      constructor
      · intro ⟨hk, hkr⟩
        simp only [𝓇             ] at hk hk0
        have hmod : k ≡ k0 [MOD d] := by
          have := congrArg 𝕮        (hkr.trans hr0.symm)
          simpa [𝕿        , 𝔞               ] using this
        rcases le_total k k0 with hle | hle
        · have hsub : d ∣ k0 - k := (𝔃                  hle).mp hmod
          rcases eq_or_ne (k0 - k) 0 with h0 | hne
          · omega
          · exact absurd (𝓀             (by omega) hsub) (by omega)
        · have hsub : d ∣ k - k0 := (𝔃                  hle).mp hmod.symm
          rcases eq_or_ne (k - k0) 0 with h0 | hne
          · omega
          · exact absurd (𝓀             (by omega) hsub) (by omega)
      · rintro rfl; exact ⟨hk0, hr0⟩
    rw [hsing, 𝔴                    ]
  have hblocks : ∀ t : ℕ,
      ((𝒱          K (K + t * d)).filter (fun k : ℕ => (k : ZMod d) = r)).card = t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hsplit : 𝒱          K (K + (t + 1) * d) =
          𝒱          K (K + t * d) ∪ 𝒱          (K + t * d) (K + t * d + d) := by
        rw [show K + (t + 1) * d = K + t * d + d by ring]
        exact (𝔣                           (by omega) (by omega)).symm
      rw [hsplit, 𝕀                  , 𝓹                            ]
      · rw [ih, hblock]
      · exact 𝔜                             (𝔐                                   _ _ _)
  have hfull_split : 𝒱          K (K + N) =
      𝒱          K (K + q * d) ∪ 𝒱          (K + q * d) (K + q * d + rem) := by
    rw [show K + N = K + q * d + rem by omega]
    exact (𝔣                           (by omega) (by omega)).symm
  have hrem_le : ((𝒱          (K + q * d) (K + q * d + rem)).filter
      (fun k : ℕ => (k : ZMod d) = r)).card ≤ 1 := by
    calc _ ≤ ((𝒱          (K + q * d) (K + q * d + d)).filter
            (fun k : ℕ => (k : ZMod d) = r)).card := by
          apply 𝓔                  
          apply 𝖚                          
          exact ă                           (by omega)
      _ = 1 := hblock (K + q * d)
  have hcard_eq : ((𝒱          K (K + N)).filter (fun k : ℕ => (k : ZMod d) = r)).card =
      q + ((𝒱          (K + q * d) (K + q * d + rem)).filter (fun k : ℕ => (k : ZMod d) = r)).card := by
    rw [hfull_split, 𝕀                  , 𝓹                            , hblocks]
    exact 𝔜                             (𝔐                                   _ _ _)
  set c := ((𝒱          (K + q * d) (K + q * d + rem)).filter (fun k : ℕ => (k : ZMod d) = r)).card
  have hc_le : (c : ℝ) ≤ 1 := by exact_mod_cast hrem_le
  have hrem_div : (rem : ℝ) / d < 1 := (div_lt_one (by exact_mod_cast hd)).mpr (by exact_mod_cast hrem)
  have hNd : (N : ℝ) / d = (q : ℝ) + (rem : ℝ) / d := by
    have : (N : ℝ) = (q : ℝ) * d + rem := by exact_mod_cast hN
    rw [this]
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
  rw [hcard_eq, 𝓵           , hNd]
  rw [show (q : ℝ) + c - ((q : ℝ) + (rem : ℝ) / d) = (c : ℝ) - (rem : ℝ) / d by ring]
  rw [abs_le]
  have hc_nn : (0 : ℝ) ≤ (c : ℝ) := 𝓁               c
  have hrem_nn : (0 : ℝ) ≤ (rem : ℝ) / d := div_nonneg (𝓁               rem) (𝓁               d)
  constructor <;> linarith

lemma card_roots_pair_mod_sqfree (W b h d : ℕ) [NeZero d] (hd_sq : Squarefree d)
    (hcopW : d.Coprime W) (hcoph : d.Coprime h) :
    (𝓐.filter           (fun r : ZMod d =>
      ((W : ZMod d) * r + b) * ((W : ZMod d) * r + b + h) = 0)).card =
      2 ^ d.primeFactors.card := by
  suffices ∀ m : ℕ, ∀ [NeZero m], Squarefree m → m.Coprime W → m.Coprime h →
      (𝓐.filter           (fun r : ZMod m =>
        ((W : ZMod m) * r + b) * ((W : ZMod m) * r + b + h) = 0)).card =
        2 ^ m.primeFactors.card from this d hd_sq hcopW hcoph
  intro d
  induction d using Nat.strong_induction_on with | h d ih =>
  intro _ hd_sq hcopW hcoph
  by_cases hd1 : d = 1
  · subst hd1
    have h1 : 𝓐.filter           (fun r : ZMod 1 =>
        ((W : ZMod 1) * r + (b : ZMod 1)) * ((W : ZMod 1) * r + (b : ZMod 1) + (h : ZMod 1)) = 0) =
        𝓐           := by
      ext r; simp [Subsingleton.elim _ (0 : ZMod 1)]
    rw [h1]
    simp
  · have hd_pos : 0 < d := 𝒸                  hd_sq.ne_zero
    obtain ⟨q, hq_prime, hqd⟩ := 𝔰                        hd1
    set d' := d / q
    have hd_eq : q * d' = d := 𝒾                   hqd
    have hcop_qd' : q.Coprime d' := (𝓶.mp                      (hd_eq ▸ hd_sq)).1
    have hd'_sq : Squarefree d' := (𝓶.mp                      (hd_eq ▸ hd_sq)).2.2
    have hd'_lt : d' < d := Nat.div_lt_self hd_pos hq_prime.one_lt
    have hcopW_q : q.Coprime W := hcopW.coprime_dvd_left hqd
    have hcopW_d' : d'.Coprime W := hcopW.coprime_dvd_left (𝔗                  hqd)
    have hcoph_q : q.Coprime h := hcoph.coprime_dvd_left hqd
    have hcoph_d' : d'.Coprime h := hcoph.coprime_dvd_left (𝔗                  hqd)
    have : NeZero q := ⟨hq_prime.ne_zero⟩
    have : NeZero d' := ⟨hd'_sq.ne_zero⟩
    have hcard_q : (𝓐.filter           (fun r : ZMod q =>
        ((W : ZMod q) * r + (b : ZMod q)) * ((W : ZMod q) * r + (b : ZMod q) + (h : ZMod q)) = 0)).card = 2 := by
      have : Fact q.Prime := ⟨hq_prime⟩
      have hW0 : (W : ZMod q) ≠ 0 := by
        intro h0
        have hdvd : q ∣ W := (𝓪                        W q).mp h0
        have := 𝔤           (dvd_refl q) hdvd
        rw [hcopW_q.gcd_eq_one] at this
        exact hq_prime.not_dvd_one this
      have hh0 : (h : ZMod q) ≠ 0 := by
        intro h0
        have hdvd : q ∣ h := (𝓪                        h q).mp h0
        have := 𝔤           (dvd_refl q) hdvd
        rw [hcoph_q.gcd_eq_one] at this
        exact hq_prime.not_dvd_one this
      set r1 : ZMod q := -(W : ZMod q)⁻¹ * (b : ZMod q)
      set r2 : ZMod q := -(W : ZMod q)⁻¹ * ((b : ZMod q) + (h : ZMod q))
      have hr12 : r1 ≠ r2 := by
        intro heq
        have hdiff : (W : ZMod q) * (r1 - r2) = 0 := by rw [heq, sub_self, mul_zero]
        have hcalc : (W : ZMod q) * (r1 - r2) = (h : ZMod q) := by
          simp only [r1, r2]
          have : (W : ZMod q) * (W : ZMod q)⁻¹ = 1 := mul_inv_cancel₀ hW0
          linear_combination ((h : ZMod q)) * this
        exact hh0 (hcalc.symm.trans hdiff)
      have hset : 𝓐.filter           (fun r : ZMod q =>
          ((W : ZMod q) * r + (b : ZMod q)) * ((W : ZMod q) * r + (b : ZMod q) + (h : ZMod q)) = 0) =
          {r1, r2} := by
        ext r
        simp only [𝒜                , 𝓛              , true_and, 𝖘                ,
          𝔸                   , _root_.mul_eq_zero]
        constructor
        · rintro (h1 | h2)
          · left
            have : (W : ZMod q) * r = -(b : ZMod q) := eq_neg_of_add_eq_zero_left h1
            calc r = (W : ZMod q)⁻¹ * ((W : ZMod q) * r) := by rw [inv_mul_cancel_left₀ hW0]
              _ = r1 := by rw [this]; simp [r1]
          · right
            have : (W : ZMod q) * r = -((b : ZMod q) + (h : ZMod q)) := by
              linear_combination h2
            calc r = (W : ZMod q)⁻¹ * ((W : ZMod q) * r) := by rw [inv_mul_cancel_left₀ hW0]
              _ = r2 := by rw [this]; simp only [r2]; ring
        · rintro (rfl | rfl)
          · left; simp [r1, mul_neg, mul_inv_cancel_left₀ hW0]
          · right; simp [r2, mul_neg, mul_inv_cancel_left₀ hW0]
      rw [hset, 𝖟                hr12]
    have hcard_d' := ih d' hd'_lt hd'_sq hcopW_d' hcoph_d'
    have hpf : d.primeFactors.card = 1 + d'.primeFactors.card := by
      rw [← hd_eq, hcop_qd'.primeFactors_mul, 𝓹                             hcop_qd'.disjoint_primeFactors,
        hq_prime.primeFactors, 𝔴                    ]
    rw [hpf, pow_add, pow_one, ← hcard_d', ← hcard_q]
    let eEq : ZMod d ≃+* ZMod (q * d') := hd_eq.symm ▸ RingEquiv.refl (ZMod d)
    let eRing : ZMod d ≃+* ZMod q × ZMod d' := eEq.trans (ĉ                     hcop_qd')
    set Sq := 𝓐.filter           (fun r : ZMod q =>
        ((W : ZMod q) * r + (b : ZMod q)) * ((W : ZMod q) * r + (b : ZMod q) + (h : ZMod q)) = 0)
    set Sd' := 𝓐.filter           (fun r : ZMod d' =>
        ((W : ZMod d') * r + (b : ZMod d')) * ((W : ZMod d') * r + (b : ZMod d') + (h : ZMod d')) = 0)
    set S := 𝓐.filter           (fun r : ZMod d =>
        ((W : ZMod d) * r + (b : ZMod d)) *
          ((W : ZMod d) * r + (b : ZMod d) + (h : ZMod d)) = 0)
    rw [← 𝖞                  ]
    apply ā               (fun r _ => eRing r)
    · intro r hr
      simp only [S, 𝒜                , 𝓛              , true_and] at hr
      simp only [𝓙                 , Sq, Sd', 𝒜                , 𝓛              , true_and]
      have h0 := congrArg eRing hr
      simp only [map_mul, map_add, map_natCast, _root_.map_zero, Prod.ext_iff, Prod.fst_mul,
        Prod.fst_add, Prod.snd_mul, Prod.snd_add, Prod.fst_zero, Prod.snd_zero,
        Prod.fst_natCast, Prod.snd_natCast] at h0
      exact h0
    · intro r1 _ r2 _ heq; exact eRing.injective heq
    · intro p hp
      refine ⟨eRing.symm p, ?_, eRing.apply_symm_apply p⟩
      simp only [𝓙                 , Sq, Sd', 𝒜                , 𝓛              , true_and] at hp
      simp only [S, 𝒜                , 𝓛              , true_and]
      apply eRing.injective
      simp only [map_mul, map_add, map_natCast, _root_.map_zero, eRing.apply_symm_apply,
        Prod.ext_iff, Prod.fst_mul, Prod.fst_add, Prod.snd_mul, Prod.snd_add,
        Prod.fst_zero, Prod.snd_zero, Prod.fst_natCast, Prod.snd_natCast]
      exact hp

noncomputable def primePairs (X h D : ℕ) (b : ZMod (h)) : Finset ℕ :=
  (𝒢          (D + 1) X).filter (fun m : ℕ =>
    m.Prime ∧ (m + h).Prime ∧ (m : ZMod (h)) = b)

lemma primePairs_card_le_selberg (X h D : ℕ) (hh : 2 ≤ h) (heven : Even h)
    (hD : 100 ≤ D) (hDX : D < X) (hW_le : h ≤ X)
    (b : ZMod (h)) :
    ((primePairs X h D b).card : ℝ) ≤
      (2 * (X : ℝ) / (h : ℝ)) *
        (64 * 𝒩        2 * (∏ p ∈ (max 4 h).primesBelow, (1 - (1 : ℝ) / p)⁻¹) ^ 2 / (𝒞        D) ^ 2) +
      (D : ℝ) ^ 6 := by
  let W := h
  let H := max 4 h
  have hH4 : 4 ≤ H := le_max_left _ _
  have hHh : h ≤ H := le_max_right _ _
  have hW_pos : 0 < W := by dsimp [W]; omega
  have : NeZero W := ⟨hW_pos.ne'⟩
  set P := ∏ p ∈ (𝒢          H D).filter Nat.Prime, p
  have hP_sq : Squarefree P := by
    apply 𝓂                                           
    · intro p hp q hq hpq
      exact 𝓧.mp                         
        ((𝓮                  (𝒜.mp                 hp).2 (𝒜.mp                 hq).2).mpr hpq)
    · intro p hp; exact (𝒜.mp                 hp).2.squarefree
  have hP_pos : 0 < P := 𝔉               fun p hp => (𝒜.mp                 hp).2.pos
  have hP_pf : P.primeFactors = (𝒢          H D).filter Nat.Prime :=
    𝓏                     fun p hp => (𝒜.mp                 hp).2
  set K0 := (D + 1) / W
  set N := X / W - (D + 1) / W + 1
  have hN_le : (N : ℝ) ≤ 2 * (X : ℝ) / (W : ℝ) := by
    have hN_nat : N * W ≤ 2 * X := by
      have h1 : X / W * W ≤ X := Nat.div_mul_le_self X W
      have hNle : N ≤ X / W + 1 := 𝕏                    (Nat.sub_le (X / W) ((D + 1) / W)) 1
      calc
        N * W ≤ (X / W + 1) * W := 𝕌                    W hNle
        _ = X / W * W + W := by ring
        _ ≤ X + W := 𝕏                    h1 W
        _ ≤ X + X := 𝕗                   hW_le X
        _ = 2 * X := by omega
    rw [le_div_iff₀ (by exact_mod_cast hW_pos)]
    exact_mod_cast hN_nat
  let val : ℕ → ℕ := fun k => (W * k + b.val) * (W * k + b.val + h)
  have hval_inj : 𝖃                  val := by
    intro k1 k2 heq
    have hmono : StrictMono val := by
      intro a c hac
      have h1 : W * a + b.val < W * c + b.val := by nlinarith
      have h2 : W * a + b.val + h < W * c + b.val + h := by omega
      exact 𝕭                h1 h2
    exact hmono.injective heq
  let nu : ArithmeticFunction ℝ :=
    𝓜                                   (fun p => if p ∈ P.primeFactors then (2 : ℝ) / p else 0)
  have hnu_mult : nu.IsMultiplicative := 𝓚                                                    _
  have hnu_prime : ∀ p : ℕ, p.Prime → p ∣ P → nu p = (2 : ℝ) / p := by
    intro p hp hpP
    have hmem : p ∈ P.primeFactors := hp.mem_primeFactors hpP hP_pos.ne'
    change 𝓜                                  
      (fun q => if q ∈ P.primeFactors then (2 : ℝ) / q else 0) p = (2 : ℝ) / p
    rw [𝓒                                         hp.ne_zero, hp.primeFactors,
      𝔳                    , if_pos hmem]
  have hprime_ge5 : ∀ p : ℕ, p.Prime → p ∣ P → 5 ≤ p := by
    intro p hp hpP
    have hmem : p ∈ P.primeFactors := hp.mem_primeFactors hpP hP_pos.ne'
    rw [hP_pf, 𝒜                , 𝒥             ] at hmem
    have hp_ne4 : p ≠ 4 := by intro h4; subst h4; exact absurd hp (by decide)
    omega
  let s : BoundingSieve := {
    support := (𝒱          K0 (K0 + N)).image val
    prodPrimes := P
    prodPrimes_squarefree := hP_sq
    weights := fun _ => 1
    weights_nonneg := fun _ => zero_le_one
    totalMass := (N : ℝ)
    nu := nu
    nu_mult := hnu_mult
    nu_pos_of_prime := fun p hp hpP => by
      rw [hnu_prime p hp hpP]
      have := hp.pos
      positivity
    nu_lt_one_of_prime := fun p hp hpP => by
      rw [hnu_prime p hp hpP]
      have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hprime_ge5 p hp hpP
      rw [div_lt_one (by linarith)]
      linarith
  }
  have hcards_le : ((primePairs X h D b).card : ℝ) ≤ s.siftedSum := by
    have hsub : (primePairs X h D b).image (fun m => m * (m + h)) ⊆
        s.support.filter (𝕾           P) := by
      intro x hx
      rcases 𝓋.mp                hx with ⟨m, hm, rfl⟩
      simp only [primePairs, 𝒜                , 𝒥             ] at hm
      simp only [𝒜                , s, 𝓋               , 𝓇             ]
      refine ⟨⟨m / W, ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact 𝔏                    hm.1.1
      · have hle : m / W ≤ X / W := 𝔏                    hm.1.2
        have hK0le : K0 ≤ X / W := 𝔏                    (by omega)
        omega
      · have hmod : m % W = b.val := by
          have := congrArg 𝕮        hm.2.2.2
          simpa [W, 𝔞               ] using this
        have hm_eq : W * (m / W) + b.val = m := by rw [← hmod]; exact 𝕯               m W
        simp [val, hm_eq]
      · apply 𝔬.mpr                        
        intro q hq
        simp only [𝒜                , 𝒥             ] at hq
        rw [hq.2.coprime_iff_not_dvd]
        intro hdvd
        rcases hq.2.dvd_mul.mp hdvd with hqm | hqmh
        · have := (𝔅                          hq.2 hm.2.1).mp hqm
          omega
        · have := (𝔅                          hq.2 hm.2.2.1).mp hqmh
          omega
    have hinj : 𝔵         (fun m => m * (m + h)) (↑(primePairs X h D b) : Set ℕ) := by
      intro m1 _ m2 _ heq
      have hmono : StrictMono (fun m : ℕ => m * (m + h)) := by
        intro a c hac; exact 𝕭                hac (by omega)
      exact hmono.injective heq
    have hsifted : s.siftedSum = ((s.support.filter (𝕾           P)).card : ℝ) := by
      simp [BoundingSieve.siftedSum, s]
    rw [hsifted, ← 𝓿                          hinj]
    exact_mod_cast 𝓔                   hsub
  have hselberg_eq : ∀ d, d ∣ P → s.selbergTerms d = g2 d := by
    intro d hd
    rw [s.selbergTerms_apply, ← s.prod_primeFactors_nu hd]
    rw [← 𝔨                      ]
    unfold g2
    apply 𝓳                 rfl
    intro p hp
    have hp_prime := 𝒳                             hp
    have hpP : p ∣ P := (𝒽                           hp).trans hd
    rw [show s.nu p = (2 : ℝ) / p from hnu_prime p hp_prime hpP]
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hprime_ge5 p hp_prime hpP
    have hne : (p : ℝ) - 2 ≠ 0 := by linarith
    field_simp
  have hS_eq : selbergSum s D = ∑ l ∈ P.divisors.filter (· ≤ D), g2 l := by
    unfold selbergSum
    apply 𝒬                rfl
    intro l hl
    exact hselberg_eq l (𝒰                       (𝒜.mp                 hl).1)
  have hrem_bound : ∀ d, d ∣ P → |s.rem d| ≤ (d : ℝ) := by
    intro d hd
    have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hP_pos.ne' hd
    have hd_pos : 0 < d := 𝒸                  hd0
    have hd_sq : Squarefree d := hP_sq.squarefree_of_dvd hd
    have : NeZero d := ⟨hd0⟩
    have hcoph : d.Coprime h := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨q, hq_prime, hqg⟩ := 𝔰                        hne
      have hqd : q ∣ d := hqg.trans (𝔈                d h)
      have hqh : q ∣ h := hqg.trans (𝓓                 d h)
      have hqP : q ∈ P.primeFactors := hq_prime.mem_primeFactors (hqd.trans hd) hP_pos.ne'
      rw [hP_pf, 𝒜                , 𝒥             ] at hqP
      have hqle : q ≤ h := 𝓀             (by omega) hqh
      have hqeq : q = h := by omega
      subst hqeq
      rcases heven with ⟨k, hk⟩
      have h2dvd : 2 ∣ q := ⟨k, by omega⟩
      have := (𝔅                          Nat.prime_two hq_prime).mp h2dvd
      omega
    have hcopW : d.Coprime W := hcoph
    set Rd := 𝓐.filter           (fun r : ZMod d =>
      ((W : ZMod d) * r + (b.val : ZMod d)) * ((W : ZMod d) * r + (b.val : ZMod d) + (h : ZMod d)) = 0)
    have hRd_card : Rd.card = 2 ^ d.primeFactors.card :=
      card_roots_pair_mod_sqfree W b.val h d hd_sq hcopW hcoph
    have hnu_d : s.nu d = (Rd.card : ℝ) / d := by
      rw [← s.prod_primeFactors_nu hd, hRd_card]
      have hprod_eq : ∏ p ∈ d.primeFactors, s.nu p = ∏ p ∈ d.primeFactors, ((2 : ℝ) / p) := by
        apply 𝓳                 rfl
        intro p hp
        exact hnu_prime p (𝒳                             hp)
          ((𝒽                           hp).trans hd)
      rw [hprod_eq, 𝔩                      , 𝕓                , ← 𝕶            ,
        𝒶                                   hd_sq]
      push_cast
      rfl
    have hmult_eq : s.multSum d =
        ∑ r ∈ Rd, (((𝒱          K0 (K0 + N)).filter (fun k : ℕ => (k : ZMod d) = r)).card : ℝ) := by
      simp only [BoundingSieve.multSum, s, 𝓥                (fun a _ c _ h => hval_inj h),
        𝖑               ]
      norm_cast
      have hfilt_eq : (𝒱          K0 (K0 + N)).filter (fun k : ℕ => d ∣ val k) =
          Rd.biUnion (fun r => (𝒱          K0 (K0 + N)).filter (fun k : ℕ => (k : ZMod d) = r)) := by
        ext k
        simp only [𝒜                , 𝔓                 , Rd, 𝓛              , true_and]
        constructor
        · intro ⟨hk, hdvd⟩
          refine ⟨(k : ZMod d), ?_, hk, rfl⟩
          have h0 : (val k : ZMod d) = 0 := (𝓪                        (val k) d).mpr hdvd
          simpa [val] using h0
        · rintro ⟨r, hr, hk, rfl⟩
          refine ⟨hk, (𝓪                        (val k) d).mp ?_⟩
          simpa [val] using hr
      rw [hfilt_eq, 𝕁                  ]
      intro r1 _ r2 _ hne
      rw [𝕘             , 𝓑                   ]
      intro k hk1 hk2
      exact hne ((𝒜.mp                 hk1).2.symm.trans (𝒜.mp                 hk2).2)
    have hrem_eq : s.rem d =
        ∑ r ∈ Rd, ((((𝒱          K0 (K0 + N)).filter (fun k : ℕ => (k : ZMod d) = r)).card : ℝ) -
          (N : ℝ) / d) := by
      simp only [BoundingSieve.rem, hmult_eq, hnu_d, s, 𝖌                     , 𝕚               ,
        nsmul_eq_mul]
      ring
    rw [hrem_eq]
    calc |∑ r ∈ Rd, ((((𝒱          K0 (K0 + N)).filter (fun k : ℕ => (k : ZMod d) = r)).card : ℝ) -
            (N : ℝ) / d)|
        ≤ ∑ r ∈ Rd, |(((𝒱          K0 (K0 + N)).filter (fun k : ℕ => (k : ZMod d) = r)).card : ℝ) -
            (N : ℝ) / d| := 𝔁                         _ _
      _ ≤ ∑ _r ∈ Rd, (1 : ℝ) := 𝒷                 fun r _ => count_Ico_mod_eq K0 N d hd_pos r
      _ = (Rd.card : ℝ) := by simp
      _ ≤ (d : ℝ) := by
          rw [hRd_card]
          have hle : 2 ^ d.primeFactors.card ≤ d := by
            conv_rhs => rw [← 𝒶                                   hd_sq]
            rw [← 𝕓                ]
            exact 𝖖                    fun p hp => (𝒳                             hp).two_le
          exact_mod_cast hle
  have hw_bound : ∀ d, d ∣ P → d ≤ D → s.selbergTerms d / s.nu d ≤ (d : ℝ) := by
    intro d hd _
    have hd_sq : Squarefree d := hP_sq.squarefree_of_dvd hd
    rw [s.selbergTerms_apply, mul_div_cancel_left₀ _ (s.nu_ne_zero hd)]
    have hprod_le : ∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹ ≤ ∏ p ∈ d.primeFactors, (p : ℝ) := by
      apply 𝓻                  
      · intro p hp
        have hp_prime := 𝒳                             hp
        have hpP := (𝒽                           hp).trans hd
        have := s.nu_lt_one_of_prime p hp_prime hpP
        positivity
      · intro p hp
        have hp_prime := 𝒳                             hp
        have hpP := (𝒽                           hp).trans hd
        rw [show s.nu p = (2 : ℝ) / p from hnu_prime p hp_prime hpP]
        have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast hprime_ge5 p hp_prime hpP
        have hpos : 0 < 1 - (2 : ℝ) / p := by
          have : (2 : ℝ) / p < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          linarith
        rw [inv_le_iff_one_le_mul₀ hpos]
        have hcalc : (p : ℝ) * (1 - (2 : ℝ) / p) = p - 2 := by field_simp
        rw [hcalc]
        linarith
    calc ∏ p ∈ d.primeFactors, (1 - s.nu p)⁻¹ ≤ ∏ p ∈ d.primeFactors, (p : ℝ) := hprod_le
      _ = (d : ℝ) := by rw [← 𝕶            , 𝒶                                   hd_sq]
  have hsieve := s.siftedSum_le_mainSum_errSum_of_upperMoebius
    (BoundingSieve.lambdaSquared (selbergWeights s D))
    (BoundingSieve.upperMoebius_lambdaSquared _ (selbergWeights_one s (by omega)))
  rw [mainSum_lambdaSquared_selbergWeights s (by omega)] at hsieve
  have herr := errSum_lambdaSquared_selbergWeights_le s (by omega) hw_bound hrem_bound
  have hlogD_pos : 0 < 𝒞        D := 𝒵            (by exact_mod_cast (show 1 < D by omega))
  have hS_pos : 0 < selbergSum s D := selbergSum_pos s (by omega)
  have hS_lower : (1 / 64 : ℝ) * (𝒞        D) ^ 2 ≤
      (𝒩        2 * (∏ p ∈ (max 4 h).primesBelow, (1 - (1 : ℝ) / p)⁻¹) ^ 2) * selbergSum s D := by
    rw [hS_eq]
    have h1 := selberg_denom_factor_ge H D hH4 hD
    have h2 := prod_inv_one_sub_two_div_primes_le H
    have h3 : 0 ≤ ∑ l ∈ P.divisors.filter (· ≤ D), g2 l := hS_eq ▸ hS_pos.le
    exact h1.trans (mul_le_mul_of_nonneg_right h2 h3)
  have hinvS : (selbergSum s D)⁻¹ ≤
      64 * 𝒩        2 * (∏ p ∈ (max 4 h).primesBelow, (1 - (1 : ℝ) / p)⁻¹) ^ 2 / (𝒞        D) ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ hS_pos]
    have : 64 * 𝒩        2 * (∏ p ∈ (max 4 h).primesBelow, (1 - (1 : ℝ) / p)⁻¹) ^ 2 / (𝒞        D) ^ 2 *
        selbergSum s D =
      (64 / (𝒞        D) ^ 2) *
        ((𝒩        2 * (∏ p ∈ (max 4 h).primesBelow, (1 - (1 : ℝ) / p)⁻¹) ^ 2) * selbergSum s D) := by ring
    rw [this]
    have hmul := mul_le_mul_of_nonneg_left hS_lower (show 0 ≤ 64 / (𝒞        D) ^ 2 by positivity)
    have hleft : 64 / (𝒞        D) ^ 2 * ((1 / 64 : ℝ) * (𝒞        D) ^ 2) = 1 := by
      field_simp [hlogD_pos.ne']
    linarith
  have hmain_le : s.totalMass * (selbergSum s D)⁻¹ ≤
      (2 * (X : ℝ) / (W : ℝ)) *
        (64 * 𝒩        2 * (∏ p ∈ (max 4 h).primesBelow, (1 - (1 : ℝ) / p)⁻¹) ^ 2 / (𝒞        D) ^ 2) := by
    change (N : ℝ) * (selbergSum s D)⁻¹ ≤ _
    exact mul_le_mul hN_le hinvS (inv_nonneg.mpr hS_pos.le) (by positivity)
  linarith

end PairSieve


end Mod2

end OMA.A106628PairSieve



namespace OMA.A106628Partial

open OMA.S_oeis_a106628 Filter

noncomputable instance : DecidablePred IsTerm := Classical.decPred _

lemma nextPrime_spec (p : ℕ) : p < nextPrime p ∧ (nextPrime p).Prime := by
  have h := 𝔭             (𝓎                          (p + 1))
  exact ⟨𝔛                 h.1, h.2⟩

lemma nextPrime_le {p q : ℕ} (h : p < q) (hq : q.Prime) : nextPrime p ≤ q := by
  exact 𝕵             (𝓎                          (p + 1)) ⟨by omega, hq⟩

lemma count_partition (x : ℕ) :
    𝒿         IsTerm x + 𝒿         (fun p => p.Prime ∧ ¬ IsTerm p) x =
      𝒪                  x := by
  classical
  induction x with
  | zero => simp [𝒪                 ]
  | succ x ih =>
    simp only [𝒪                 ] at ih ⊢
    rw [𝔎             , 𝔎             , 𝔎             ]
    by_cases ht : IsTerm x
    · have hp := ht.1
      simp [ht, hp]
      omega
    · by_cases hp : x.Prime <;> simp [ht, hp] <;> omega

lemma density_of_exception_density
    (hbad : Tendsto
      (fun x : ℕ => (𝒿         (fun p => p.Prime ∧ ¬ IsTerm p) x : ℝ) /
        (𝒪                  x : ℝ)) atTop (nhds 0)) :
    Tendsto (fun x : ℕ => (𝒿         IsTerm x : ℝ) / (𝒪                  x : ℝ))
      atTop (nhds 1) := by
  have hlim : Tendsto
      (fun x : ℕ => (1 : ℝ) - (𝒿         (fun p => p.Prime ∧ ¬ IsTerm p) x : ℝ) /
        (𝒪                  x : ℝ)) atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad
  apply hlim.congr'
  filter_upwards [𝔄.eventually_gt_atTop                          0] with x hx
  have hn : (𝒪                  x : ℝ) ≠ 0 := by exact_mod_cast (𝕸            hx)
  have hc : (𝒿         IsTerm x : ℝ) +
      (𝒿         (fun p => p.Prime ∧ ¬ IsTerm p) x : ℝ) = (𝒪                  x : ℝ) := by
    exact_mod_cast count_partition x
  field_simp
  linarith

end OMA.A106628Partial



namespace OMA.A106628Arithmetic

open OMA.S_oeis_a106628

lemma nextPrime_spec (p : ℕ) : p < nextPrime p ∧ (nextPrime p).Prime := by
  have h := 𝔭             (𝓎                          (p + 1))
  exact ⟨𝔛                 h.1, h.2⟩

lemma gap_dvd_minus_iff {p : ℕ} (hp : 1 ≤ p) :
    nextPrime p - p ∣ nextPrime p - 1 ↔ nextPrime p - p ∣ p - 1 := by
  have hlt := (nextPrime_spec p).1
  have hsplit : nextPrime p - 1 = (p - 1) + (nextPrime p - p) := by omega
  rw [hsplit]
  exact (𝕎                    (dvd_refl (nextPrime p - p))).symm

lemma gap_dvd_plus_iff (p : ℕ) :
    nextPrime p - p ∣ nextPrime p + 1 ↔ nextPrime p - p ∣ p + 1 := by
  have hlt := (nextPrime_spec p).1
  have hsplit : nextPrime p + 1 = (p + 1) + (nextPrime p - p) := by omega
  rw [hsplit]
  exact (𝕎                    (dvd_refl (nextPrime p - p))).symm

lemma isTerm_iff_gap (p : ℕ) : IsTerm p ↔
    p.Prime ∧ ¬ (nextPrime p - p ∣ p - 1) ∧ ¬ (nextPrime p - p ∣ p + 1) := by
  by_cases hp : p.Prime
  · simp only [IsTerm, hp, true_and, gap_dvd_minus_iff hp.one_le, gap_dvd_plus_iff]
  · simp [IsTerm, hp]

lemma nonterm_parameters {p : ℕ} (hp : p.Prime) (ht : ¬ IsTerm p) :
    ∃ d k : ℕ, 0 < d ∧ nextPrime p = p + d ∧
      ((p = d * k + 1 ∧ nextPrime p = d * (k + 1) + 1) ∨
        (p + 1 = d * k ∧ nextPrime p + 1 = d * (k + 1))) := by
  let d := nextPrime p - p
  have hlt := (nextPrime_spec p).1
  have hpos : 0 < d := by dsimp [d]; omega
  have hsum : nextPrime p = p + d := by dsimp [d]; omega
  have hbad : d ∣ p - 1 ∨ d ∣ p + 1 := by
    by_contra h
    exact ht ((isTerm_iff_gap p).mpr ⟨hp, by tauto, by tauto⟩)
  rcases hbad with ⟨k, hk⟩ | ⟨k, hk⟩
  · refine ⟨d, k, hpos, hsum, Or.inl ?_⟩
    have hp2 := hp.two_le
    constructor
    · omega
    · rw [𝕼          , 𝕻          ]
      omega
  · refine ⟨d, k, hpos, hsum, Or.inr ⟨hk, ?_⟩⟩
    rw [𝕼          , 𝕻          ]
    omega

noncomputable def smallBadPrimes (x T : ℕ) : Finset ℕ := by
  classical
  exact (𝓈            x).filter (fun p => ¬ IsTerm p ∧ nextPrime p - p ≤ T)

end OMA.A106628Arithmetic



namespace OMA.A106628Gaps

open OMA.S_oeis_a106628 Finset

lemma nextPrime_spec (p : ℕ) : p < nextPrime p ∧ (nextPrime p).Prime := by
  have h := 𝔭             (𝓎                          (p + 1))
  exact ⟨𝔛                 h.1, h.2⟩

lemma nextPrime_le {p q : ℕ} (h : p < q) (hq : q.Prime) : nextPrime p ≤ q := by
  exact 𝕵             (𝓎                          (p + 1)) ⟨by omega, hq⟩

lemma nextPrime_mono : Monotone nextPrime := by
  intro p x hpx
  exact nextPrime_le (lt_of_le_of_lt hpx (nextPrime_spec x).1) (nextPrime_spec x).2

lemma intervals_disjoint (x : ℕ) :
    (↑(𝓈            x) : Set ℕ).PairwiseDisjoint
      (fun p => Ico p (nextPrime p)) := by
  intro p hp r hr hne
  apply 𝓑.mpr                   
  intro v hvp hvr
  have hpv := 𝓇.mp              hvp
  have hrv := 𝓇.mp              hvr
  have hpprime := (𝓗.mp                hp).2
  have hrprime := (𝓗.mp                hr).2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := nextPrime_le hlt hrprime
    omega
  · have hle := nextPrime_le hgt hpprime
    omega

lemma sum_gaps_le (x : ℕ) :
    ∑ p ∈ 𝓈            x, (nextPrime p - p) ≤ nextPrime x := by
  have hcard : (∑ p ∈ 𝓈            x, (nextPrime p - p)) =
      ((𝓈            x).biUnion (fun p => Ico p (nextPrime p))).card := by
    rw [𝕁                   (intervals_disjoint x)]
    simp
  rw [hcard]
  apply le_trans (𝓔                   ?_) (𝖝                 _).le
  intro v hv
  obtain ⟨p, hp, hv⟩ := 𝔓.mp                  hv
  apply 𝕞.mpr               
  have hp_le := (𝓗.mp                hp).1
  have hvp := (𝓇.mp              hv).2
  exact lt_of_lt_of_le hvp (nextPrime_mono hp_le)

lemma large_gap_count_bound (x T : ℕ) :
    ((𝓈            x).filter (fun p => T ≤ nextPrime p - p)).card * T ≤ nextPrime x := by
  let s := (𝓈            x).filter (fun p => T ≤ nextPrime p - p)
  calc
    s.card * T = ∑ _p ∈ s, T := by simp [Nat.mul_comm]
    _ ≤ ∑ p ∈ s, (nextPrime p - p) := by
      apply 𝒷                
      intro p hp
      exact (𝒜.mp                 hp).2
    _ ≤ ∑ p ∈ 𝓈            x, (nextPrime p - p) := by
      apply 𝒦                                     (𝓢                    _ _)
      intro p hp hnot
      omega
    _ ≤ nextPrime x := sum_gaps_le x

lemma nextPrime_le_two_mul {x : ℕ} (hx : x ≠ 0) : nextPrime x ≤ 2 * x := by
  obtain ⟨p, hp, hxp, hbound⟩ := Nat.exists_prime_lt_and_le_two_mul x hx
  exact (nextPrime_le hxp hp).trans hbound

lemma large_gap_count_bound_explicit {x : ℕ} (hx : x ≠ 0) (T : ℕ) :
    ((𝓈            x).filter (fun p => T ≤ nextPrime p - p)).card * T ≤ 2 * x :=
  (large_gap_count_bound x T).trans (nextPrime_le_two_mul hx)

end OMA.A106628Gaps


namespace OMA.A106628Split

open OMA.S_oeis_a106628 OMA.A106628Arithmetic OMA.A106628Gaps Finset

noncomputable def badPrimes (x : ℕ) : Finset ℕ := by
  classical
  exact (𝓈            x).filter (fun p => ¬ IsTerm p)

end OMA.A106628Split



namespace OMA.A106628Weight

open Finset

end OMA.A106628Weight



namespace OMA.A106628Reduction

open Filter Asymptotics OMA.S_oeis_a106628
open scoped Topology

noncomputable instance : DecidablePred IsTerm := Classical.decPred _

lemma denominator_eventually_ne :
    ∀ᶠ n : ℕ in atTop, (n : ℝ) * 𝒞        (n : ℝ) ≠ 0 := by
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  exact mul_ne_zero (by positivity) (𝒵            h).ne'

lemma reindex_prime_asymptotic
    (prime_asymptotic : Tendsto
      (fun k : ℕ => (Nat.nth Nat.Prime k : ℝ) / ((k : ℝ) * 𝒞        (k : ℝ)))
      atTop (nhds 1))
    (b : ℕ → ℕ)
    (rank_asymptotic : Tendsto (fun n : ℕ => (b n : ℝ) / (n : ℝ)) atTop (nhds 1))
    (hmatch : ∀ᶠ n : ℕ in atTop, a n = Nat.nth Nat.Prime (b n)) :
    Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ) * 𝒞        (n : ℝ)))
      atTop (nhds 1) := by
  have he : (fun n : ℕ => (b n : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ)) :=
    isEquivalent_of_tendsto_one rank_asymptotic
  have hb_real : Tendsto (fun n : ℕ => (b n : ℝ)) atTop atTop :=
    he.symm.tendsto_atTop tendsto_natCast_atTop_atTop
  have hb : Tendsto b atTop atTop := tendsto_natCast_atTop_iff.mp hb_real
  have hp : (fun k : ℕ => (Nat.nth Nat.Prime k : ℝ)) ~[atTop]
      (fun k : ℕ => (k : ℝ) * 𝒞        (k : ℝ)) :=
    isEquivalent_of_tendsto_one prime_asymptotic
  have hcomp : (fun n : ℕ => (Nat.nth Nat.Prime (b n) : ℝ)) ~[atTop]
      (fun n : ℕ => (b n : ℝ) * 𝒞        (b n : ℝ)) := hp.comp_tendsto hb
  have hprod : (fun n : ℕ => (b n : ℝ) * 𝒞        (b n : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ) * 𝒞        (n : ℝ)) :=
    he.mul (he.log tendsto_natCast_atTop_atTop)
  apply (isEquivalent_iff_tendsto_one denominator_eventually_ne).mp
  apply (hcomp.trans hprod).congr_left
  filter_upwards [hmatch] with n hn
  simp [hn]

lemma sub_one_equivalent :
    (fun n : ℕ => ((n - 1 : ℕ) : ℝ)) ~[atTop] (fun n : ℕ => (n : ℝ)) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) - 1) / (n : ℝ)) atTop (nhds 1) := by
    have hi : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have hs : Tendsto (fun n : ℕ => (1 : ℝ) - (1 : ℝ) / n) atTop (nhds 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hi
    apply hs.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp [sub_div, div_self hn0]
  apply (isEquivalent_of_tendsto_one h).congr_left
  filter_upwards [eventually_ge_atTop 1] with n hn
  simpa only [𝓩           ] using (𝕹            (R := ℝ) hn).symm

lemma density_requires_infinite
    (density : Tendsto
      (fun x : ℕ => (𝒿         IsTerm x : ℝ) / (𝒪                  x : ℝ))
      atTop (nhds 1)) : (Set.ofPred IsTerm).Infinite := by
  classical
  have he : (fun x : ℕ => (𝒿         IsTerm x : ℝ)) ~[atTop]
      (fun x : ℕ => (𝒪                  x : ℝ)) :=
    isEquivalent_of_tendsto_one density
  have hc : Tendsto (fun x : ℕ => (𝒿         IsTerm x : ℝ)) atTop atTop :=
    he.symm.tendsto_atTop
      (tendsto_natCast_atTop_atTop.comp 𝔄                         )
  intro hf
  obtain ⟨x, hx⟩ := (hc.eventually_gt_atTop (hf.toFinset.card : ℝ)).exists
  have hbound : (𝒿         IsTerm x : ℝ) ≤ hf.toFinset.card := by
    exact_mod_cast Nat.count_le_card hf x
  exact (not_lt_of_ge hbound) hx

lemma solution_from_prime_asymptotic_and_density
    (prime_asymptotic : Tendsto
      (fun k : ℕ => (Nat.nth Nat.Prime k : ℝ) / ((k : ℝ) * 𝒞        (k : ℝ)))
      atTop (nhds 1))
    (density : Tendsto
      (fun x : ℕ => (𝒿         IsTerm x : ℝ) / (𝒪                  x : ℝ))
      atTop (nhds 1)) :
    Tendsto (fun n : ℕ => (a n : ℝ) / ((n : ℝ) * 𝒞        (n : ℝ)))
      atTop (nhds 1) := by
  have hi := density_requires_infinite density
  have ha : Tendsto a atTop atTop :=
    (𝕠                  hi).tendsto_atTop.comp (tendsto_sub_atTop_nat 1)
  have he : (fun x : ℕ => (𝒿         IsTerm x : ℝ)) ~[atTop]
      (fun x : ℕ => (𝒪                  x : ℝ)) :=
    isEquivalent_of_tendsto_one density
  have hc : (fun n : ℕ => ((n - 1 : ℕ) : ℝ)) ~[atTop]
      (fun n : ℕ => (𝒪                  (a n) : ℝ)) := by
    apply (he.comp_tendsto ha).congr_left
    exact Eventually.of_forall fun n => by
      simp [a, Nat.count_nth_of_infinite hi]
  have hr : (fun n : ℕ => (𝒪                  (a n) : ℝ)) ~[atTop]
      (fun n : ℕ => (n : ℝ)) := hc.symm.trans sub_one_equivalent
  apply reindex_prime_asymptotic prime_asymptotic (fun n => 𝒪                  (a n))
  · apply (isEquivalent_iff_tendsto_one ?_).mp hr
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact_mod_cast (show n ≠ 0 by omega)
  · exact Eventually.of_forall fun n =>
      (Nat.nth_count (Nat.nth_mem_of_infinite hi (n - 1)).1).symm

end OMA.A106628Reduction


namespace OMA.A106628Analytic

open Filter OMA.S_oeis_a106628

noncomputable instance : DecidablePred IsTerm := Classical.decPred _

lemma strict_prime_count_asymptotic : Tendsto
    (fun x : ℕ => (𝒪                  x : ℝ) / ((x : ℝ) / 𝒞        (x : ℝ)))
    atTop (nhds 1) := by
  have hone : Tendsto (fun x : ℕ => (1 : ℝ) / ((x : ℝ) / 𝒞        (x : ℝ)))
      atTop (nhds 0) := by
    simpa only [one_div_div, 𝓠                , id_eq] using
      𝓃.tendsto_div_nhds_zero.comp                          
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hind : Tendsto
      (fun x : ℕ => (if x.Prime then (1 : ℝ) else 0) / ((x : ℝ) / 𝒞        (x : ℝ)))
      atTop (nhds 0) := by
    apply squeeze_zero' _ _ hone
    · filter_upwards [eventually_ge_atTop 2] with x hx
      have hxreal : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
      apply div_nonneg _ (div_pos (by positivity) (𝒵            hxreal)).le
      split_ifs <;> norm_num
    · filter_upwards [eventually_ge_atTop 2] with x hx
      have hxreal : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
      apply div_le_div_of_nonneg_right _ (div_pos (by positivity) (𝒵            hxreal)).le
      split_ifs <;> norm_num
  have h := OMAPNT.tendsto_primeCounting_nat.sub hind
  simp only [sub_zero] at h
  apply h.congr
  intro x
  have heq : (𝒻                 x : ℝ) = (𝒪                  x : ℝ) +
      (if x.Prime then (1 : ℝ) else 0) := by
    unfold 𝒻                 𝒪                 
    rw [𝔎             ]
    push_cast
    split_ifs <;> norm_num
  rw [heq, add_div]
  ring

lemma density_of_scaled_exception_count
    (hbad : Tendsto
      (fun x : ℕ => (𝒿         (fun p => p.Prime ∧ ¬ IsTerm p) x : ℝ) /
        ((x : ℝ) / 𝒞        (x : ℝ))) atTop (nhds 0)) :
    Tendsto (fun x : ℕ => (𝒿         IsTerm x : ℝ) / (𝒪                  x : ℝ))
      atTop (nhds 1) := by
  apply OMA.A106628Partial.density_of_exception_density
  have h := hbad.div strict_prime_count_asymptotic (by norm_num : (1 : ℝ) ≠ 0)
  simp only [zero_div] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 2,
    𝔄.eventually_gt_atTop                          0] with x hx hp
  have hxreal : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hscale : (x : ℝ) / 𝒞        (x : ℝ) ≠ 0 :=
    (div_pos (by positivity) (𝒵            hxreal)).ne'
  have hpne : (𝒪                  x : ℝ) ≠ 0 := by exact_mod_cast (𝕸            hp)
  change ((𝒿         (fun p => p.Prime ∧ ¬ IsTerm p) x : ℝ) /
      ((x : ℝ) / 𝒞        (x : ℝ))) /
      ((𝒪                  x : ℝ) / ((x : ℝ) / 𝒞        (x : ℝ))) =
    (𝒿         (fun p => p.Prime ∧ ¬ IsTerm p) x : ℝ) / (𝒪                  x : ℝ)
  field_simp [(𝒵            hxreal).ne']

end OMA.A106628Analytic


namespace OMA.A106628Global

open Finset OMA.S_oeis_a106628 OMA.A106628Arithmetic
open OMA.A106628PairSieve OMA.A106628Split OMA.A106628Gaps

noncomputable def gapResiduePairs (x h D : ℕ) : Finset ℕ := by
  classical
  exact if Even h then primePairs x h D 1 ∪ primePairs x h D (-1) else ∅

lemma smallBad_residue_cover (x T D : ℕ) (hD : 100 ≤ D) :
    smallBadPrimes x T ⊆ range (D + 1) ∪ (Icc 2 T).biUnion (fun h => gapResiduePairs x h D) := by
  classical
  intro p hp
  have hdata := 𝒜.mp                 hp
  have hpx := (𝓗.mp                hdata.1).1
  have hprime := (𝓗.mp                hdata.1).2
  by_cases hpD : p ≤ D
  · exact mem_union_left _ (mem_range.mpr (by omega))
  · apply mem_union_right
    obtain ⟨d, k, hd, hnext, hcases⟩ := nonterm_parameters hprime hdata.2.1
    have hqprime := (OMA.A106628Arithmetic.nextPrime_spec p).2
    have hpodd := hprime.eq_two_or_odd
    have hqodd := hqprime.eq_two_or_odd
    have hmod : d % 2 = 0 := by omega
    have heven : Even d := ⟨d / 2, by omega⟩
    have hd2 : 2 ≤ d := by omega
    have hdT : d ≤ T := by have hh := hdata.2.2; omega
    apply mem_biUnion.mpr
    refine ⟨d, mem_Icc.mpr ⟨hd2, hdT⟩, ?_⟩
    simp only [gapResiduePairs, if_pos heven]
    have hpair : p ∈ Icc (D + 1) x ∧ p.Prime ∧ (p + d).Prime :=
      ⟨mem_Icc.mpr ⟨by omega, hpx⟩, hprime, hnext ▸ hqprime⟩
    rcases hcases with ⟨hpk, hqk⟩ | ⟨hpk, hqk⟩
    · apply mem_union_left
      apply mem_filter.mpr
      refine ⟨hpair.1, hpair.2.1, hpair.2.2, ?_⟩
      rw [hpk]
      simp
    · apply mem_union_right
      apply mem_filter.mpr
      refine ⟨hpair.1, hpair.2.1, hpair.2.2, ?_⟩
      apply (eq_neg_iff_add_eq_zero).mpr
      have hz : ((p + 1 : ℕ) : ZMod d) = 0 := by rw [hpk]; simp
      simpa using hz

lemma smallBad_card_residue_bound (x T D : ℕ) (hD : 100 ≤ D) :
    (smallBadPrimes x T).card ≤ D + 1 +
      ∑ h ∈ Icc 2 T, (gapResiduePairs x h D).card := by
  classical
  calc
    _ ≤ (range (D + 1) ∪ (Icc 2 T).biUnion (fun h => gapResiduePairs x h D)).card :=
      card_le_card (smallBad_residue_cover x T D hD)
    _ ≤ (range (D + 1)).card + ((Icc 2 T).biUnion (fun h => gapResiduePairs x h D)).card :=
      card_union_le _ _
    _ ≤ D + 1 + ∑ h ∈ Icc 2 T, (gapResiduePairs x h D).card := by
      simp only [card_range]
      exact 𝕗                   card_biUnion_le _

lemma bad_card_residue_bound {x T D : ℕ} (hx : x ≠ 0) (hT : 0 < T) (hD : 100 ≤ D) :
    (badPrimes x).card ≤ D + 1 + (∑ h ∈ Icc 2 T, (gapResiduePairs x h D).card) +
      (2 * x) / T := by
  classical
  let small := (badPrimes x).filter (fun p => nextPrime p - p ≤ T)
  let large := (badPrimes x).filter (fun p => ¬ (nextPrime p - p ≤ T))
  have hsplit : small.card + large.card = (badPrimes x).card :=
    Ā                                      _
  have hsmall : small = smallBadPrimes x T := by
    ext p
    simp only [small, badPrimes, smallBadPrimes, mem_filter]
    tauto
  have hlarge_subset : large ⊆ (𝓈            x).filter (fun p => T ≤ nextPrime p - p) := by
    intro p hp
    obtain ⟨hbad, hgap⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp hbad).1, by omega⟩
  have hlarge : large.card ≤ (2 * x) / T := by
    apply (Nat.le_div_iff_mul_le hT).mpr
    calc
      large.card * T ≤ ((𝓈            x).filter (fun p => T ≤ nextPrime p - p)).card * T :=
        𝕌                    T (card_le_card hlarge_subset)
      _ ≤ 2 * x := large_gap_count_bound_explicit hx T
  rw [← hsplit]
  apply Nat.add_le_add _ hlarge
  rw [hsmall]
  exact smallBad_card_residue_bound x T D hD

noncomputable def sieveFactor (T D : ℕ) : ℝ :=
  256 * 𝒩        2 * (𝒩        20) ^ 2 * (𝒞        (T + 10 : ℕ)) ^ 16 /
    (𝒞        (D : ℝ)) ^ 2

lemma sieveFactor_nonneg (T D : ℕ) : 0 ≤ sieveFactor T D := by
  unfold sieveFactor
  positivity

lemma gapResiduePairs_bound {x h T D : ℕ} (hh : 2 ≤ h) (hhT : h ≤ T)
    (hT : 4 ≤ T) (hTx : T ≤ x) (hD : 100 ≤ D) (hDx : D < x) :
    ((gapResiduePairs x h D).card : ℝ) ≤
      sieveFactor T D * ((x : ℝ) / h) + 2 * (D : ℝ) ^ 6 := by
  classical
  by_cases heven : Even h
  · have hb1 := primePairs_card_le_selberg x h D hh heven hD hDx (by omega) 1
    have hb2 := primePairs_card_le_selberg x h D hh heven hD hDx (by omega) (-1)
    let P : ℝ := ∏ p ∈ (max 4 h).primesBelow, (1 - (1 : ℝ) / p)⁻¹
    let L : ℝ := 𝒞        (T + 10 : ℕ)
    have hP0 : 0 ≤ P := by
      apply 𝓘                 
      intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝓊                            hp).two_le
      apply inv_nonneg.mpr
      have : (1 : ℝ) / p ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith
    have hL0 : 0 ≤ L := 𝓫               (by exact_mod_cast (show 1 ≤ T + 10 by omega))
    have hHT : max 4 h ≤ T := max_le hT hhT
    have hPbound : P ≤ 𝒩        20 * L ^ 8 := by
      apply (prod_inv_one_sub_inv_primesBelow_le (max 4 h)).trans
      apply mul_le_mul_of_nonneg_left _ (𝓅            20).le
      apply pow_le_pow_left₀ (𝓫               (by exact_mod_cast (show 1 ≤ max 4 h + 10 by omega)))
      apply 𝒴               (by positivity)
      exact_mod_cast (show max 4 h + 10 ≤ T + 10 by omega)
    have hPsq : P ^ 2 ≤ (𝒩        20 * L ^ 8) ^ 2 := by gcongr
    have hmain : (2 * (x : ℝ) / h) *
        (64 * 𝒩        2 * P ^ 2 / (𝒞        D) ^ 2) ≤
        (sieveFactor T D / 2) * ((x : ℝ) / h) := by
      calc
        _ ≤ (2 * (x : ℝ) / h) *
            (64 * 𝒩        2 * (𝒩        20 * L ^ 8) ^ 2 / (𝒞        D) ^ 2) := by
          gcongr
        _ = _ := by
          dsimp [sieveFactor, L]
          rw [mul_pow, ← pow_mul]
          norm_num
          ring
    have hcard : ((gapResiduePairs x h D).card : ℝ) ≤
        (primePairs x h D 1).card + (primePairs x h D (-1)).card := by
      simp only [gapResiduePairs, if_pos heven]
      exact_mod_cast (𝖜                    (primePairs x h D 1) (primePairs x h D (-1)))
    change ((primePairs x h D 1).card : ℝ) ≤
      (2 * (x : ℝ) / h) * (64 * 𝒩        2 * P ^ 2 / (𝒞        D) ^ 2) + (D : ℝ) ^ 6 at hb1
    change ((primePairs x h D (-1)).card : ℝ) ≤
      (2 * (x : ℝ) / h) * (64 * 𝒩        2 * P ^ 2 / (𝒞        D) ^ 2) + (D : ℝ) ^ 6 at hb2
    linarith
  · simp only [gapResiduePairs, if_neg heven, card_empty, Nat.cast_zero]
    exact add_nonneg (mul_nonneg (sieveFactor_nonneg T D) (by positivity)) (by positivity)

lemma sum_gapResiduePairs_bound {x T D : ℕ} (hT : 4 ≤ T) (hTx : T ≤ x)
    (hD : 100 ≤ D) (hDx : D < x) :
    (∑ h ∈ Icc 2 T, ((gapResiduePairs x h D).card : ℝ)) ≤
      sieveFactor T D * (x : ℝ) * (1 + 𝒞        T) + 2 * (T : ℝ) * (D : ℝ) ^ 6 := by
  classical
  have hsum : (∑ h ∈ Icc 2 T, (1 : ℝ) / h) ≤ 1 + 𝒞        T := by
    calc
      _ ≤ ∑ h ∈ Icc 1 T, (1 : ℝ) / h := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro h hh
          have := mem_Icc.mp hh
          exact mem_Icc.mpr ⟨by omega, this.2⟩
        · intro h hh hnot
          positivity
      _ ≤ _ := by
        simpa only [max_eq_right (show 1 ≤ T by omega)] using sum_one_div_Icc_le_one_add_log T
  have hcard : ((Icc 2 T).card : ℝ) ≤ T := by
    have hc : (Icc 2 T).card ≤ T := by simp
    exact_mod_cast hc
  calc
    _ ≤ ∑ h ∈ Icc 2 T, (sieveFactor T D * ((x : ℝ) / h) + 2 * (D : ℝ) ^ 6) := by
      apply sum_le_sum
      intro h hh
      have hh' := mem_Icc.mp hh
      exact gapResiduePairs_bound hh'.1 hh'.2 hT hTx hD hDx
    _ = sieveFactor T D * (x : ℝ) * (∑ h ∈ Icc 2 T, (1 : ℝ) / h) +
        (Icc 2 T).card * (2 * (D : ℝ) ^ 6) := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
      rw [mul_sum]
      congr 1
      apply sum_congr rfl
      intro h hh
      ring
    _ ≤ _ := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hsum
          (mul_nonneg (sieveFactor_nonneg T D) (𝓁               x))
      · have hm := mul_le_mul_of_nonneg_right hcard (show 0 ≤ 2 * (D : ℝ) ^ 6 by positivity)
        nlinarith

lemma bad_card_real_bound {x T D : ℕ} (hT : 4 ≤ T) (hTx : T ≤ x)
    (hD : 100 ≤ D) (hDx : D < x) :
    ((badPrimes x).card : ℝ) ≤ (D : ℝ) + 1 +
      sieveFactor T D * (x : ℝ) * (1 + 𝒞        T) + 2 * (T : ℝ) * (D : ℝ) ^ 6 +
      2 * (x : ℝ) / T := by
  have h0 := bad_card_residue_bound (x := x) (T := T) (D := D) (by omega) (by omega) hD
  have h1 : ((badPrimes x).card : ℝ) ≤ (D : ℝ) + 1 +
      (∑ h ∈ Icc 2 T, ((gapResiduePairs x h D).card : ℝ)) + ((2 * x) / T : ℕ) := by
    exact_mod_cast h0
  have h2 := sum_gapResiduePairs_bound hT hTx hD hDx
  have h3 : (((2 * x) / T : ℕ) : ℝ) ≤ 2 * (x : ℝ) / T := by
    simpa only [𝔹           , 𝔂             ] using (Nat.cast_div_le (α := ℝ) (m := 2 * x) (n := T))
  linarith

end OMA.A106628Global


namespace OMA.A106628Parameters

open Filter

def cutoff (C x : ℕ) : ℕ := C * (Nat.log 2 x + 1)

lemma cutoff_ge (C x : ℕ) : C ≤ cutoff C x :=
  Nat.le_mul_of_pos_right C (by omega)

lemma nat_log_bounds {x : ℕ} (hx : 2 ≤ x) :
    (Nat.log 2 x : ℝ) * 𝒞        2 ≤ 𝒞        (x : ℝ) ∧
      𝒞        (x : ℝ) ≤ ((Nat.log 2 x : ℝ) + 1) * 𝒞        2 := by
  have hlo := 𝔔                   2 (show x ≠ 0 by omega)
  have hhi := 𝔯                        (by decide : 1 < 2) x
  constructor
  · have h : ((2 : ℝ) ^ Nat.log 2 x) ≤ (x : ℝ) := by exact_mod_cast hlo
    have hl := 𝒴               (by positivity) h
    simpa only [𝓨           , 𝔂             ] using hl
  · have h : (x : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 x + 1) := by exact_mod_cast hhi.le
    have hl := 𝒴               (by positivity) h
    simpa only [𝓨           , 𝓵           , 𝓩           , 𝔂             ] using hl

lemma cutoff_bounds (C : ℕ) {x : ℕ} (hx : 2 ≤ x) :
    (C : ℝ) * 𝒞        (x : ℝ) ≤ (cutoff C x : ℝ) * 𝒞        2 ∧
      (cutoff C x : ℝ) * 𝒞        2 ≤ 2 * (C : ℝ) * 𝒞        (x : ℝ) := by
  have h := nat_log_bounds hx
  have hl2 : 𝒞        2 ≤ 𝒞        (x : ℝ) :=
    𝒴               (by norm_num) (by exact_mod_cast hx)
  constructor
  · have hm := mul_le_mul_of_nonneg_left h.2 (𝓁               C : (0 : ℝ) ≤ C)
    simpa only [cutoff, 𝔹           , 𝓵           , 𝓩           , mul_assoc] using hm
  · have hb : ((Nat.log 2 x : ℝ) + 1) * 𝒞        2 ≤ 2 * 𝒞        (x : ℝ) := by linarith
    have hm := mul_le_mul_of_nonneg_left hb (𝓁               C : (0 : ℝ) ≤ C)
    simpa only [cutoff, 𝔹           , 𝓵           , 𝓩           , mul_assoc, mul_left_comm, mul_comm] using hm

lemma cutoff_le_eventually (C : ℕ) : ∀ᶠ x : ℕ in atTop, cutoff C x ≤ x := by
  let K : ℝ := 2 * (C : ℝ) / 𝒞        2
  have hl : Tendsto (fun x : ℕ => K * 𝒞        (x : ℝ) / (x : ℝ)) atTop (nhds 0) := by
    have h := 𝓃.tendsto_div_nhds_zero.comp                          
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [𝓠                , id_eq, mul_zero, mul_div_assoc] using h.const_mul K
  filter_upwards [hl.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop 2] with x hlt hx
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hK : (cutoff C x : ℝ) ≤ K * 𝒞        (x : ℝ) := by
    apply (mul_le_mul_iff_left₀ (𝒵            (by norm_num : (1 : ℝ) < 2))).mp
    have heq : K * 𝒞        (x : ℝ) * 𝒞        2 = 2 * (C : ℝ) * 𝒞        (x : ℝ) := by
      dsimp [K]
      field_simp
    rw [heq]
    exact (cutoff_bounds C hx).2
  have hxlt : K * 𝒞        (x : ℝ) < x := (div_lt_one hx0).mp hlt
  exact_mod_cast (hK.trans hxlt.le)

lemma root_tendsto : Tendsto (𝓦           16) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  exact ⟨K ^ 16, fun x hx => (Nat.le_nthRoot_iff (by decide : (16 : ℕ) ≠ 0)).mpr hx⟩

lemma root_bounds {x : ℕ} (hx : 2 ≤ 𝓦           16 x) :
    (𝓦           16 x : ℝ) ≤ 𝒲         (x : ℝ) ∧
      (𝓦           16 x : ℝ) ^ 6 ≤ 𝒲         (x : ℝ) ∧
      𝒞        (x : ℝ) ≤ 32 * 𝒞        (𝓦           16 x : ℝ) ∧
      𝓦           16 x < x := by
  let d := 𝓦           16 x
  have hd : 2 ≤ d := hx
  have hp : d ^ 16 ≤ x := Nat.pow_nthRoot_le (Or.inl (by decide : (16 : ℕ) ≠ 0))
  have hp2 : d ^ 2 ≤ x := (𝓺                    (show 1 ≤ d by omega) (by decide : 2 ≤ 16)).trans hp
  have hp12 : d ^ 12 ≤ x := (𝓺                    (show 1 ≤ d by omega) (by decide : 12 ≤ 16)).trans hp
  have hsqrt : (d : ℝ) ≤ 𝒲         x := 𝔊                     (by exact_mod_cast hp2)
  have hpow : (d : ℝ) ^ 6 ≤ 𝒲         x := by
    apply 𝔊                    
    simpa only [← pow_mul] using (show (d : ℝ) ^ 12 ≤ x by exact_mod_cast hp12)
  have hdx : d < x := by nlinarith
  have hupper : (x : ℝ) ≤ ((d : ℝ) + 1) ^ 16 := by
    exact_mod_cast (Nat.lt_pow_nthRoot_add_one (by decide : (16 : ℕ) ≠ 0) x).le
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hl := 𝒴               hx0 hupper
  rw [𝓨           ] at hl
  have hstep : 𝒞        ((d : ℝ) + 1) ≤ 𝒞        2 + 𝒞        (d : ℝ) := by
    rw [← 𝓽            (by norm_num) hd0.ne']
    apply 𝒴               (by positivity)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    linarith
  have hl2 : 𝒞        2 ≤ 𝒞        (d : ℝ) :=
    𝒴               (by norm_num) (by exact_mod_cast hd)
  exact ⟨hsqrt, hpow, by norm_num at hl; linarith, hdx⟩

end OMA.A106628Parameters


namespace OMA.A106628Limit

open Filter OMA.S_oeis_a106628 OMA.A106628Global OMA.A106628Parameters
open OMA.A106628Split OMA.A106628PairSieve

noncomputable def rate (C : ℕ) : ℝ := 2 * (C : ℝ) / 𝒞        2

noncomputable def err (C : ℕ) (B : ℝ) (x : ℕ) : ℝ :=
  𝒞        (x : ℝ) / 𝒲         x + 𝒞        (x : ℝ) / x +
    2 * rate C * (𝒞        (x : ℝ)) ^ 2 / 𝒲         x +
    B / 𝒲         (𝒞        (x : ℝ))

lemma cutoff_real_upper (C : ℕ) {x : ℕ} (hx : 2 ≤ x) :
    (cutoff C x : ℝ) ≤ rate C * 𝒞        (x : ℝ) := by
  apply (mul_le_mul_iff_left₀ (𝒵            (by norm_num : (1 : ℝ) < 2))).mp
  have heq : rate C * 𝒞        (x : ℝ) * 𝒞        2 = 2 * (C : ℝ) * 𝒞        (x : ℝ) := by
    unfold rate
    field_simp
  rw [heq]
  exact (cutoff_bounds C hx).2

lemma normalized_bound (C : ℕ) (hC : 4 ≤ C) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ x : ℕ in atTop,
      ((badPrimes x).card : ℝ) / ((x : ℝ) / 𝒞        (x : ℝ)) ≤
        err C B x + 2 * 𝒞        2 / C := by
  obtain ⟨M, hM, hMb⟩ := log_pow_le_const_mul_rpow
    (a := (17 : ℝ)) (δ := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  let A : ℝ := 256 * 𝒩        2 * (𝒩        20) ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  let K : ℝ := rate C
  have hK : 0 < K := by dsimp [K, rate]; positivity
  let B : ℝ := 2048 * A * M * 𝒲         K
  have hB : 0 < B := by dsimp [B, A]; positivity
  refine ⟨B, hB, ?_⟩
  filter_upwards [root_tendsto.eventually_ge_atTop 100, cutoff_le_eventually C,
    eventually_ge_atTop 2] with x hroot hTx hx
  let d := 𝓦           16 x
  let t := cutoff C x
  let l : ℝ := 𝒞        (x : ℝ)
  let z : ℝ := 𝒲         (x : ℝ)
  let L : ℝ := 𝒞        (t + 10 : ℕ)
  have hd : 100 ≤ d := hroot
  have ht4 : 4 ≤ t := hC.trans (cutoff_ge C x)
  have htpos : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hl : 0 < l := 𝒵            (by exact_mod_cast (show 1 < x by omega))
  have hz : 0 < z := 𝔪.mpr             hxpos
  have hsl : 0 < 𝒲         l := 𝔪.mpr             hl
  have hCpos : (0 : ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have hrootbounds := root_bounds (x := x) (show 2 ≤ 𝓦           16 x by omega)
  have hdlog : 0 < 𝒞        (d : ℝ) := 𝒵            (by exact_mod_cast (show 1 < d by omega))
  have hld : l / 32 ≤ 𝒞        (d : ℝ) := by have hh := hrootbounds.2.2.1; dsimp [l, d]; linarith
  have htupper : (t : ℝ) ≤ K * l := cutoff_real_upper C hx
  have htlower : (C : ℝ) * l ≤ (t : ℝ) * 𝒞        2 := (cutoff_bounds C hx).1
  have hL1 : 1 ≤ L := by
    apply (Ĝ                      (by positivity)).mpr
    have he := 𝓭                 
    have ht10 : (14 : ℝ) ≤ (t + 10 : ℕ) := by exact_mod_cast (show 14 ≤ t + 10 by omega)
    linarith
  have hL0 : 0 ≤ L := by linarith
  have hlogt : 𝒞        (t : ℝ) ≤ L := 𝒴               htpos (by exact_mod_cast (show t ≤ t + 10 by omega))
  have hlogt0 : 0 ≤ 𝒞        (t : ℝ) := 𝓫               (by exact_mod_cast (show 1 ≤ t by omega))
  have hL17 : L ^ 17 ≤ M * 𝒲         (t : ℝ) := by
    have hh := hMb (t : ℝ) (by exact_mod_cast (show 1 ≤ t by omega))
    simpa only [L, 𝔙                , 𝔚                , 𝕬              , 𝓵           , 𝔂             ] using hh
  have hsqrtT : 𝒲         (t : ℝ) ≤ 𝒲         K * 𝒲         l := by
    have hh := Ď                 htupper
    simpa only [č             hK.le] using hh
  have hlogsq : (l / 32) ^ 2 ≤ (𝒞        (d : ℝ)) ^ 2 := by gcongr
  have hF : sieveFactor t d ≤ A * L ^ 16 / (l / 32) ^ 2 := by
    change A * L ^ 16 / (𝒞        (d : ℝ)) ^ 2 ≤ A * L ^ 16 / (l / 32) ^ 2
    exact div_le_div_of_nonneg_left (mul_nonneg hA.le (pow_nonneg hL0 16))
      (sq_pos_of_pos (by positivity)) hlogsq
  have hpoly : L ^ 16 * (1 + 𝒞        (t : ℝ)) ≤ 2 * L ^ 17 := by
    calc
      _ ≤ L ^ 16 * (2 * L) :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hL0 16)
      _ = _ := by ring
  have hmain : sieveFactor t d * (1 + 𝒞        (t : ℝ)) * l ≤ B / 𝒲         l := by
    calc
      _ ≤ (A * L ^ 16 / (l / 32) ^ 2) * (1 + 𝒞        (t : ℝ)) * l := by gcongr
      _ = 1024 * A * (L ^ 16 * (1 + 𝒞        (t : ℝ))) / l := by field_simp <;> ring
      _ ≤ 2048 * A * L ^ 17 / l := by
        calc
          _ ≤ (1024 * A * (2 * L ^ 17)) / l :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpoly (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1024) hA.le)) hl.le
          _ = _ := by ring
      _ ≤ 2048 * A * (M * (𝒲         K * 𝒲         l)) / l := by
        gcongr
        exact hL17.trans (mul_le_mul_of_nonneg_left hsqrtT hM.le)
      _ = B / 𝒲         l := by
        calc
          _ = B * (𝒲         l / l) := by dsimp [B]; ring
          _ = B / 𝒲         l := by rw [𝔒                  ]; ring
  have hboundary : ((d : ℝ) + 1) * (l / x) ≤ l / z + l / x := by
    calc
      _ ≤ (z + 1) * (l / x) := by gcongr; exact hrootbounds.1
      _ = l * (𝒲         (x : ℝ) / x) + l / x := by dsimp [z]; ring
      _ = _ := by rw [𝔒                  ]; ring
  have herror : (2 * (t : ℝ) * (d : ℝ) ^ 6) * (l / x) ≤ 2 * K * l ^ 2 / z := by
    calc
      _ ≤ (2 * (K * l) * z) * (l / x) := by gcongr; exact hrootbounds.2.1
      _ = 2 * K * l ^ 2 * (𝒲         (x : ℝ) / x) := by dsimp [z]; ring
      _ = _ := by rw [𝔒                  ]; ring
  have hlarge : (2 * (x : ℝ) / t) * (l / x) ≤ 2 * 𝒞        2 / C := by
    calc
      _ = 2 * l / t := by field_simp <;> ring
      _ ≤ _ := by
        apply (div_le_div_iff₀ htpos hCpos).mpr
        calc
          2 * l * (C : ℝ) = 2 * ((C : ℝ) * l) := by ring
          _ ≤ 2 * ((t : ℝ) * 𝒞        2) := mul_le_mul_of_nonneg_left htlower (by norm_num)
          _ = _ := by ring
  have hcount := mul_le_mul_of_nonneg_right
    (bad_card_real_bound ht4 hTx hd hrootbounds.2.2.2) (div_nonneg hl.le hxpos.le)
  change ((badPrimes x).card : ℝ) / ((x : ℝ) / l) ≤ _
  have hmain' : (sieveFactor t d * (x : ℝ) * (1 + 𝒞        (t : ℝ))) * (l / x) ≤ B / 𝒲         l := by
    calc
      _ = sieveFactor t d * (1 + 𝒞        (t : ℝ)) * l := by field_simp <;> ring
      _ ≤ _ := hmain
  have hnorm : ((badPrimes x).card : ℝ) / ((x : ℝ) / l) = ((badPrimes x).card : ℝ) * (l / x) := by simp only [div_div_eq_mul_div, mul_div_assoc]
  rw [hnorm]
  dsimp [err]
  change ((badPrimes x).card : ℝ) * (l / x) ≤
    l / z + l / x + 2 * K * l ^ 2 / z + B / 𝒲         l + 2 * 𝒞        2 / C
  calc
    _ ≤ (((d : ℝ) + 1) + sieveFactor t d * (x : ℝ) * (1 + 𝒞        (t : ℝ)) +
        2 * (t : ℝ) * (d : ℝ) ^ 6 + 2 * (x : ℝ) / t) * (l / x) := hcount
    _ = (((d : ℝ) + 1) * (l / x) +
        (sieveFactor t d * (x : ℝ) * (1 + 𝒞        (t : ℝ))) * (l / x) +
        (2 * (t : ℝ) * (d : ℝ) ^ 6) * (l / x)) +
        (2 * (x : ℝ) / t) * (l / x) := by ring
    _ ≤ ((l / z + l / x) + B / 𝒲         l + 2 * K * l ^ 2 / z) + 2 * 𝒞        2 / C :=
      add_le_add (add_le_add (add_le_add hboundary hmain') herror) hlarge
    _ = _ := by ring

lemma err_tendsto (C : ℕ) (B : ℝ) : Tendsto (err C B) atTop (nhds 0) := by
  have h1 : Tendsto (fun x : ℕ => 𝒞        (x : ℝ) / 𝒲         x) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [𝓠                , 𝔙                ] using h
  have h2 : Tendsto (fun x : ℕ => 𝒞        (x : ℝ) / x) atTop (nhds 0) := by
    simpa only [𝓠                , id_eq] using
      𝓃.tendsto_div_nhds_zero.comp                           (tendsto_natCast_atTop_atTop (R := ℝ))
  have h3 : Tendsto (fun x : ℕ => (𝒞        (x : ℝ)) ^ 2 / 𝒲         x) atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_rpow_atTop (2 : ℝ)
      (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [𝓠                , 𝔙                , 𝔚                , 𝕬              ] using h
  have h4 : Tendsto (fun x : ℕ => B / 𝒲         (𝒞        (x : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (𝔮.comp                      
      (𝓌.comp                      (tendsto_natCast_atTop_atTop (R := ℝ))))
  have h := ((h1.add h2).add (h3.const_mul (2 * rate C))).add h4
  simp only [add_zero, mul_zero] at h
  apply h.congr
  intro x
  dsimp [err]
  ring

lemma bad_scaled_tendsto : Tendsto
    (fun x : ℕ => ((badPrimes x).card : ℝ) / ((x : ℝ) / 𝒞        (x : ℝ)))
    atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC⟩ := exists_nat_gt (max (4 : ℝ) (4 * 𝒞        2 / ε))
  have hC4real : (4 : ℝ) < C := lt_of_le_of_lt (le_max_left _ _) hC
  have hC4 : 4 ≤ C := by exact_mod_cast hC4real.le
  have hCpos : (0 : ℝ) < C := by linarith
  have hCe : 4 * 𝒞        2 / ε < (C : ℝ) := lt_of_le_of_lt (le_max_right _ _) hC
  have hlarge : 2 * 𝒞        2 / (C : ℝ) < ε / 2 := by
    have hh := (div_lt_iff₀ hε).mp hCe
    apply (div_lt_iff₀ hCpos).mpr
    nlinarith
  obtain ⟨B, hB, hb⟩ := normalized_bound C hC4
  have he := (err_tendsto C B).eventually (Iio_mem_nhds (half_pos hε))
  have hev : ∀ᶠ x : ℕ in atTop,
      dist (((badPrimes x).card : ℝ) / ((x : ℝ) / 𝒞        (x : ℝ))) 0 < ε := by
    filter_upwards [hb, he, eventually_ge_atTop 2] with x hbx hex hx
    have hxreal : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
    have hnonneg : 0 ≤ ((badPrimes x).card : ℝ) / ((x : ℝ) / 𝒞        (x : ℝ)) :=
      div_nonneg (𝓁               _) (div_pos (by positivity) (𝒵            hxreal)).le
    rw [𝕴           , sub_zero, abs_of_nonneg hnonneg]
    linarith
  exact eventually_atTop.mp hev

lemma count_bad_le (x : ℕ) : 𝒿         (fun p => p.Prime ∧ ¬ IsTerm p) x ≤ (badPrimes x).card := by
  classical
  rw [Nat.count_eq_card_filter_range]
  apply 𝓔                  
  intro p hp
  have hh := 𝒜.mp                 hp
  apply 𝒜.mpr                
  exact ⟨𝓗.mpr                ⟨(𝕞.mp                hh.1).le, hh.2.1⟩, hh.2.2⟩

lemma scaled_exception_tendsto : Tendsto
    (fun x : ℕ => (𝒿         (fun p => p.Prime ∧ ¬ IsTerm p) x : ℝ) /
      ((x : ℝ) / 𝒞        (x : ℝ))) atTop (nhds 0) := by
  apply squeeze_zero' _ _ bad_scaled_tendsto
  · filter_upwards [eventually_ge_atTop 2] with x hx
    have hxreal : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
    exact div_nonneg (𝓁               _) (div_pos (by positivity) (𝒵            hxreal)).le
  · filter_upwards [eventually_ge_atTop 2] with x hx
    have hxreal : (1 : ℝ) < x := by exact_mod_cast (show 1 < x by omega)
    apply div_le_div_of_nonneg_right (Nat.cast_le.mpr (count_bad_le x))
      (div_pos (by positivity) (𝒵            hxreal)).le

end OMA.A106628Limit


theorem OMA.solution : type_of% @OMA.S_oeis_a106628.main := by
  apply OMA.A106628Reduction.solution_from_prime_asymptotic_and_density
  · exact OMA.A106628PNT.nth_asymptotic
  · exact OMA.A106628Analytic.density_of_scaled_exception_count OMA.A106628Limit.scaled_exception_tendsto
