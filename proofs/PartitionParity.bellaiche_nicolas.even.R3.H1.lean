import OMAReductions.R_PartitionParity_bellaiche_nicolas_even_R3
open ArithmeticFunction renaming log → 𝔒,add_apply → 𝔶,sigma_le_pow_succ → Ĕ,map_zero → ĕ
open Complex renaming exp → 𝒩,norm_real → 𝒱,exp_nat_mul → 𝒹,exp_int_mul_two_pi_mul_I → 𝒾,exp_ne_zero → 𝓆,exp_add → 𝓌,norm_natCast → 𝓨,norm_exp → 𝓪,norm_exp_ofReal_mul_I → 𝓭,continuous_ofReal → 𝓴,ofReal_zero → 𝔐,ofReal_mul → 𝔙,norm_conj → 𝔞,exp_two_pi_mul_I → 𝔢,exp_eq_one_iff → 𝔫,ofReal_sum → 𝕓,ofReal_exp → 𝕔,exp_zero → 𝕡,exp_neg → 𝕰,cpow_ofNat_inv_pow → 𝕸,normSq_eq_norm_sq → 𝕽,continuous_re → 𝖅,exp_int_mul → 𝖒,conj_ofReal → 𝖓,ofReal_sub → 𝖗,ofReal_one → 𝖘,real_smul → 𝖟,mul_conj → ĉ,zero_re → Č,norm_I → Đ,cos → Ġ,two_cos → Œ,summable_ofReal → œ,ofReal_re → Ŕ,ofReal_natCast → ŕ,ofReal_injective → Ŗ,ofReal_add → ŗ,norm_ofNat → Ř,natCast_log → ř,mul_re → Ś,measurable_ofReal → ś,exp_mul_I → Ŝ,exp_conj → ŝ,div_ofNat_im → Ş,div_natCast_im → ş,differentiableOn_tsum_of_summable_norm → Š,cpow_nat_inv_pow → š,cpow_def_of_ne_zero → Ţ
open ENNReal renaming ofReal → 𝔾,continuous_ofReal → 𝕼,ofReal_lt_top → ŏ,ofReal_le_ofReal → Ő,le_of_forall_nnreal_lt → ő
open Filter renaming Eventually → 𝔡,Tendsto → 𝕂
open Filter.Eventually renaming of_forall → 𝕍
open Finset renaming range → 𝒞,sum_congr → 𝒪,mem_filter → 𝒬,mem_range → 𝒯,sum_filter_add_sum_filter_not → 𝓊,mul_sum → 𝓋,sum_eq_zero → 𝓏,mem_product → 𝓗,sum_le_sum → 𝓚,card_le_card → 𝓛,Icc → 𝓩,mem_image → 𝓫,card_range → 𝓱,filter_congr → 𝓵,mem_antidiagonal → 𝓺,mem_coe → 𝓻,sum_sub_distrib → 𝓽,Ioc → 𝔄,sum_const → 𝔅,sum_eq_single → 𝔇,filter_filter → 𝔈,card_product → 𝔓,sum_mul → 𝔚,mem_Icc → 𝕁,mem_singleton → 𝕄,filter_subset → 𝕆,card_image_le → 𝕊,sum_image → 𝕥,mem_erase → 𝕦,card_image_of_injective → 𝕧,card_union_of_disjoint → 𝕱,sum_comm → 𝕴,card_le_card_of_injOn → 𝕵,mem_Ioc → 𝕺,natCast_card_filter → 𝕻,sum_add_distrib → 𝖄,sum_singleton → 𝖐,add_sum_erase → 𝖑,range_eq_Ico → 𝖖,Ico → 𝖙,sum_ite_eq → ć,coe_filter → Ĉ,mem_sigma → ċ,mem_Ico → ē
open Finset.HasAntidiagonal renaming mem_antidiagonal → 𝔎,antidiagonal → Ā
open Finset.Nat renaming sum_antidiagonal_eq_sum_range_succ_mk → 𝔗,sum_antidiagonal_succ' → 𝕎,antidiagonal_zero → 𝕝,sum_antidiagonal_eq_sum_range_succ → Ņ
open Function renaming comp_apply → 𝒶,mem_support → 𝖃,Injective → 𝖏,support → 𝖞,uncurry_apply_pair → ň,extend_apply' → ŉ,extend → Ŋ,const → ŋ,comp_def → Ō,comp → ō
open Function.Periodic renaming qParam → 𝓜,qParam_right_inv → ě,invQParam → Ĝ,im_invQParam_pos_of_norm_lt_one → ĝ
open Int renaming castRingHom → 𝒥,fract → 𝒻,eq_ofNat_of_zero_le → 𝓼,ModEq → 𝔰,fract_nonneg → 𝔲,coe_negOnePow → 𝕮,fract_lt_one → 𝕷,cast_zero → 𝖇,mul_ediv_cancel_left → 𝖉,units_eq_one_or → Ċ,negOnePow → ħ,natAbs_sq → Ĩ
open Int.ModEq renaming refl → 𝕯,dvd → Ň
open Matrix renaming det_fin_two_of → 𝔃,det_fin_two → 𝖝
open Matrix.SpecialLinearGroup renaming fin_two_induction → 𝓿,det_coe → 𝔖,map → 𝖊
open MeasureTheory renaming volume → 𝓯
open Nat renaming Coprime → 𝒲,count → 𝒴,Prime → 𝒵,cast_nonneg → 𝒸,count_eq_card_filter_range → 𝓉,eq_zero_or_pos → 𝓐,primesLE → 𝓓,pos_of_ne_zero → 𝓦,le_div_iff_mul_le → 𝓧,sqrt → 𝓮,infinite_setOfPred_prime → 𝓲,floor_le → 𝓶,le_floor_iff → 𝓷,le_floor → 𝔂,succ_ne_zero → 𝔍,lt_succ_iff → 𝔘,div_mul_le_self → 𝔛,card_Ioc → 𝔜,eq_of_mul_eq_mul_left → 𝔣,count_nth_of_infinite → 𝔤,cast_zero → 𝔩,mem_divisors → 𝔱,strong_induction_on → 𝔳,mul_div_cancel_left → 𝔴,cast_sub → 𝔷,cast_one → 𝔸,div_le_self → 𝕀,lt_floor_add_one → 𝕒,mul_le_mul_left → 𝕘,add_one_ne_zero → 𝕙,count_monotone → 𝕟,coprime_primes → 𝕠,primesLE_card_eq_primeCounting → 𝕢,sub_self → 𝕨,mul_comm → 𝕩,cast_sum → 𝕪,cast_add → 𝕫,nth_injective → 𝕬,lt_succ_of_le → 𝕭,mod_eq_of_lt → 𝕶,zero_le → 𝕹,mod_lt → 𝖁,le_of_dvd → 𝖆,add_two_le_nth_prime → 𝖈,exists_eq_add_of_le → 𝖍,add_sub_cancel_left → 𝖎,le_mul_of_pos_left → 𝖕,sub_eq_zero_of_le → 𝖛,count_strict_mono → 𝖜,ceil_le → Ă,cast_le → ă,mul_le_mul_right → Ć,nth_strictMono → Ď,floor_le_floor → ď,primeCounting → đ,floor_natCast → Ē,mem_primesLE → ė,div_div_self → Ę,prime_three → Ğ,cast_div_le → ğ,count_succ → ģ,nth_count → Ħ,gcd_comm → ī,cast_mul → Ĭ,totient → į,mul_pos → İ,mul_mod → ı,le_sqrt → Ĳ,le_ceil → ĳ,gcd_rec → Ĵ,dvd_gcd → ĵ,ModEq → ķ,ceil → ņ
open Nat.Coprime renaming mul_dvd_of_dvd_of_dvd → 𝕌,mul_left → Ķ
open Nat.Partition renaming genFun → 𝔥,hasProd_genFun → ĭ,coeff_genFun → Į
open Polynomial renaming C → 𝒳,X → 𝒷,mapRingHom → 𝓒,aeval → 𝓳,aeval_def → 𝔁,aeval_C → 𝔏,finsetSum_coeff → 𝔑,aeval_X → 𝕃,leadingCoeff_eq_zero → 𝕕,coeff_C_mul_X_pow → 𝕛,natDegree_sum_le_of_forall_le → ĸ,natDegree_sub_eq_left_of_natDegree_lt → Ĺ,natDegree_mul' → ĺ,natDegree_add_le_of_degree_le → Ļ,natDegree_X → ļ,natDegree_C_mul_le → Ľ,natDegree_C → ľ,monic_X → Ŀ,eq_C_of_natDegree_eq_zero → ŀ,degree_lt_degree → Ł,coeff_sub → ł,coe_mapRingHom → Ń,aeval_eq_sum_range → ń
open Real renaming sqrt → 𝒜,log → 𝒢,norm_of_nonneg → 𝒰,sqrt_le_sqrt → 𝒽,norm_eq_abs → 𝒿,log_pos → 𝓀,rpow_le_rpow_of_exponent_le → 𝓁,exp → 𝓂,log_le_log → 𝓃,sqrt_nonneg → 𝓅,sqrt_eq_rpow → 𝓇,log_natCast_nonneg → 𝓈,rpow_add → 𝓍,log_nonneg → 𝓎,rpow_mul → 𝓑,pi_pos → 𝓔,sq_sqrt → 𝓠,sqrt_pos → 𝓢,rpow_one → 𝓣,rpow_nonneg → 𝓥,sin → 𝓬,mul_self_sqrt → 𝓰,mul_rpow → 𝓸,rpow_natCast → 𝔀,sin_pos_of_pos_of_lt_pi → 𝔔,nat_sqrt_le_real_sqrt → 𝔟,sqrt_mul → 𝔦,log_zero → 𝔧,cos → 𝔬,one_le_sqrt → 𝔭,tendsto_sqrt_atTop → 𝔮,tendsto_log_atTop → 𝔵,tendsto_pow_log_div_mul_add_atTop → 𝕏,rpow_two → 𝕖,div_rpow → 𝕗,exp_pos → 𝕣,rpow_le_rpow → 𝕤,one_le_rpow → 𝕳,rpow_le_rpow_of_nonpos → 𝕿,rpow_add' → 𝖀,lt_log_iff_exp_lt → 𝖌,hasDerivAt_sqrt → 𝖚,exp_lt_one_iff → Ą,exp_le_one_iff → ą,rpow_neg_one → č,mul_le_sin → Ė,log_sqrt → ġ,exp_zero → Ģ,sqrt_sq → ĥ
open Set renaming range → 𝔊,mem_ofPred_eq → 𝔨,ofPred → 𝕞,uIcc_of_le → 𝖂,mem_Ico → ā
open ZMod renaming natCast_eq_zero_iff → 𝓹,intCast_zmod_eq_zero_iff_dvd → 𝓾,natCast_mod → 𝕲,intCast_eq_intCast_iff → 𝕾,val_natCast_of_lt → 𝖋,val_one → Ĥ,val_lt → Ī


/-!
The even partition estimate follows from Liuquan Wang, New lower bounds for even and odd
values of the partition function, arXiv:2611.10899v2, Proposition 3.4 and Remark 4.
The analytic and power-series lemmas below are adapted from the accompanying Lean formalization
by AxiomProver, published at https://github.com/mathlqwang/Partition-Parity-Lean/releases/tag/v1.0.0.
The Euler-function lemmas are adapted from Weiyi Wang, Mathlib v4.34.0, Apache License 2.0.
-/

/- Formalization.Analytic.Defs -/
section Formalization_Analytic_Defs

namespace Formalization

open Filter Topology

open scoped Classical in
def IsEquidistributedModOne (x : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
    Tendsto (fun N : ℕ => (((𝒞            N).filter fun n => 𝒻         (x n) ∈ Set.Ico a b).card
      : ℝ) / N) atTop (𝓝 (b - a))

open scoped Classical in
theorem isEquidistributedModOne_iff (x : ℕ → ℝ) : IsEquidistributedModOne x ↔
    ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
      Tendsto (fun N : ℕ => (((𝒞            N).filter fun n => 𝒻         (x n) ∈ Set.Ico a b).card
        : ℝ) / N) atTop (𝓝 (b - a)) := Iff.rfl

noncomputable def primeCountingAP (m r : ℕ) (x : ℝ) : ℕ :=
  ((𝒞            (⌊x⌋₊ + 1)).filter fun p => p.Prime ∧ p % m = r % m).card

theorem primeCountingAP_def (m r : ℕ) (x : ℝ) : primeCountingAP m r x =
    ((𝒞            (⌊x⌋₊ + 1)).filter fun p => p.Prime ∧ p % m = r % m).card := (rfl)

noncomputable def primesIcc (Y : ℝ) : Finset ℕ :=
  (𝓩          ⌈Y⌉₊ ⌊2 * Y⌋₊).filter 𝒵        

theorem primesIcc_def (Y : ℝ) :
    primesIcc Y = (𝓩          ⌈Y⌉₊ ⌊2 * Y⌋₊).filter 𝒵         := (rfl)

theorem mem_primesIcc {Y : ℝ} (hY : 0 ≤ Y) {t : ℕ} :
    t ∈ primesIcc Y ↔ t.Prime ∧ Y ≤ t ∧ (t : ℝ) ≤ 2 * Y := by
  rw [primesIcc, 𝒬                , 𝕁             , Ă          ,
    𝓷                (by linarith)]
  tauto

end Formalization

end Formalization_Analytic_Defs

/- Formalization.Tauberian.FejerKernel -/
section Formalization_Tauberian_FejerKernel

namespace Formalization.WienerIkehara

open Real MeasureTheory Set

noncomputable def fejerKernel (v : ℝ) : ℝ := sinc (v / 2) ^ 2

noncomputable def triangleFun (lam t : ℝ) : ℝ := max 0 (1 - |t| / lam)

lemma fejerKernel_nonneg (v : ℝ) : 0 ≤ fejerKernel v := sq_nonneg _

lemma continuous_fejerKernel : Continuous fejerKernel :=
  (continuous_sinc.comp (continuous_id.div_const 2)).pow 2

lemma fejerKernel_zero : fejerKernel 0 = 1 := by simp [fejerKernel]

lemma fejerKernel_le_one (v : ℝ) : fejerKernel v ≤ 1 := by
  have := abs_sinc_le_one (v / 2)
  unfold fejerKernel
  nlinarith [abs_nonneg (sinc (v / 2)), sq_abs (sinc (v / 2))]

lemma sinc_sq_le (x : ℝ) : sinc x ^ 2 ≤ 2 / (1 + x ^ 2) := by
  rw [le_div_iff₀ (by positivity)]
  have h1 : sinc x ^ 2 ≤ 1 := by
    have := abs_sinc_le_one x
    nlinarith [abs_nonneg (sinc x), sq_abs (sinc x)]
  have h2 : sinc x ^ 2 * x ^ 2 ≤ 1 := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · rw [sinc_of_ne_zero hx, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hx)]
      nlinarith [sin_sq_add_cos_sq x, sq_nonneg (cos x)]
  nlinarith

lemma fejerKernel_le (v : ℝ) : fejerKernel v ≤ 2 / (1 + (v / 2) ^ 2) := sinc_sq_le _

lemma integrable_fejerKernel : Integrable fejerKernel := by
  have hi : Integrable fun v : ℝ => 2 * (1 + (v / 2) ^ 2)⁻¹ :=
    ((integrable_inv_one_add_sq).comp_div (by norm_num : (2 : ℝ) ≠ 0)).const_mul 2
  refine hi.mono' continuous_fejerKernel.aestronglyMeasurable (𝕍                           ?_)
  intro v
  rw [𝒰                   (fejerKernel_nonneg v), ← div_eq_mul_inv]
  exact fejerKernel_le v

lemma triangleFun_nonneg (lam t : ℝ) : 0 ≤ triangleFun lam t := le_max_left _ _

lemma triangleFun_le_one {lam : ℝ} (hlam : 0 < lam) (t : ℝ) : triangleFun lam t ≤ 1 := by
  unfold triangleFun
  refine max_le zero_le_one ?_
  have : 0 ≤ |t| / lam := div_nonneg (abs_nonneg t) hlam.le
  linarith

lemma continuous_triangleFun (lam : ℝ) : Continuous (triangleFun lam) :=
  continuous_const.max (continuous_const.sub (continuous_abs.div_const lam))

lemma triangleFun_eq_zero {lam : ℝ} (hlam : 0 < lam) {t : ℝ} (ht : t ∉ Icc (-lam) lam) :
    triangleFun lam t = 0 := by
  unfold triangleFun
  refine max_eq_left ?_
  have : lam ≤ |t| := by
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [sub_nonpos, le_div_iff₀ hlam]
  linarith

lemma hasCompactSupport_triangleFun {lam : ℝ} (hlam : 0 < lam) :
    HasCompactSupport (triangleFun lam) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht => by
    by_contra h
    exact ht (triangleFun_eq_zero hlam h)

lemma integrable_triangleFun {lam : ℝ} (hlam : 0 < lam) : Integrable (triangleFun lam) :=
  (continuous_triangleFun lam).integrable_of_hasCompactSupport (hasCompactSupport_triangleFun hlam)

lemma hasDerivAt_triangle_antideriv {lam : ℝ} (hlam : lam ≠ 0) {c : ℂ} (hc : c ≠ 0) (ε : ℂ)
    (t : ℝ) :
    HasDerivAt (fun t : ℝ => (1 - ε * t / lam) * 𝒩           (c * t) / c +
        ε * 𝒩           (c * t) / (lam * c ^ 2))
      ((1 - ε * t / lam) * 𝒩           (c * t)) t := by
  have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
  have hexp : HasDerivAt (fun t : ℝ => 𝒩           (c * t)) (𝒩           (c * t) * (c * 1)) t :=
    (hid.const_mul c).cexp
  have h1 : HasDerivAt (fun t : ℝ => (1 - ε * t / lam : ℂ)) (-(ε * 1 / lam)) t := by
    simpa using ((hid.const_mul ε).div_const (lam : ℂ)).const_sub 1
  have hl : (lam : ℂ) ≠ 0 := by exact_mod_cast hlam
  have h := ((h1.mul hexp).div_const c).add ((hexp.const_mul ε).div_const ((lam : ℂ) * c ^ 2))
  have hd : (-(ε * 1 / lam) * 𝒩           (c * t) +
        (1 - ε * t / lam) * (𝒩           (c * t) * (c * 1))) / c +
        ε * (𝒩           (c * t) * (c * 1)) / ((lam : ℂ) * c ^ 2) =
      (1 - ε * t / lam) * 𝒩           (c * t) := by
    field_simp [hc, hl]
    ring
  rw [hd] at h
  exact h

lemma integral_triangle_half {lam : ℝ} (hlam : lam ≠ 0) {c : ℂ} (hc : c ≠ 0) (ε : ℂ)
    (a b : ℝ) :
    ∫ t in a..b, (1 - ε * t / lam) * 𝒩           (c * t) =
      ((1 - ε * b / lam) * 𝒩           (c * b) / c + ε * 𝒩           (c * b) / (lam * c ^ 2)) -
      ((1 - ε * a / lam) * 𝒩           (c * a) / c + ε * 𝒩           (c * a) / (lam * c ^ 2)) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_triangle_antideriv hlam hc ε t)
    (by
      apply Continuous.intervalIntegrable
      fun_prop)

lemma lam_mul_fejerKernel {lam v : ℝ} (hlam : lam ≠ 0) (hv : v ≠ 0) :
    lam * fejerKernel (lam * v) = 2 * (1 - cos (lam * v)) / (lam * v ^ 2) := by
  have hx : lam * v / 2 ≠ 0 := by positivity
  rw [fejerKernel, sinc_of_ne_zero hx, div_pow, sin_sq_eq_half_sub]
  have : 2 * (lam * v / 2) = lam * v := by ring
  rw [this]
  field_simp

theorem integral_triangleFun_mul_exp {lam : ℝ} (hlam : 0 < lam) (v : ℝ) :
    ∫ t, (triangleFun lam t : ℂ) * 𝒩           (↑(v * t) * Complex.I) =
      ((lam * fejerKernel (lam * v) : ℝ) : ℂ) := by
  have hl : lam ≠ 0 := hlam.ne'
  set c : ℂ := v * Complex.I with hc_def
  have hcont : Continuous fun t : ℝ =>
      (triangleFun lam t : ℂ) * 𝒩           (↑(v * t) * Complex.I) :=
    (𝓴.comp                         (continuous_triangleFun lam)).mul (by fun_prop)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-lam) lam) (fun t ht => by
    simp [triangleFun_eq_zero hlam ht]), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hneg : ∫ t in -lam..0, (triangleFun lam t : ℂ) * 𝒩           (↑(v * t) * Complex.I) =
      ∫ t in -lam..0, (1 - (-1) * t / lam) * 𝒩           (c * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith), mem_Icc] at ht
    have h1 : triangleFun lam t = 1 + t / lam := by
      unfold triangleFun
      rw [abs_of_nonpos ht.2, max_eq_right]
      · ring
      · rw [neg_div, sub_neg_eq_add, ← sub_nonneg]
        have : -1 ≤ t / lam := by rw [le_div_iff₀ hlam]; linarith
        linarith
    simp only [h1, hc_def]
    push_cast
    ring_nf
  have hpos : ∫ t in (0:ℝ)..lam, (triangleFun lam t : ℂ) * 𝒩           (↑(v * t) * Complex.I) =
      ∫ t in (0:ℝ)..lam, (1 - 1 * t / lam) * 𝒩           (c * t) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le hlam.le, mem_Icc] at ht
    have h1 : triangleFun lam t = 1 - t / lam := by
      unfold triangleFun
      rw [abs_of_nonneg ht.1, max_eq_right]
      rw [sub_nonneg, div_le_one hlam]
      exact ht.2
    simp only [h1, hc_def]
    push_cast
    ring_nf
  rw [hneg, hpos]
  rcases eq_or_ne v 0 with rfl | hv
  · simp only [hc_def, 𝔐                  , zero_mul, 𝕡               , mul_one, mul_zero,
      fejerKernel_zero]
    have hd : ∀ (ε : ℂ) (t : ℝ), HasDerivAt (fun t : ℝ => (t : ℂ) - ε * t ^ 2 / (2 * lam))
        (1 - ε * t / lam) t := by
      intro ε t
      have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
      have hl' : (lam : ℂ) ≠ 0 := by exact_mod_cast hl
      have h := hid.sub (((hid.pow 2).const_mul ε).div_const (2 * (lam : ℂ)))
      have he : (1 : ℂ) - ε * (↑(2 : ℕ) * (t : ℂ) ^ (2 - 1) * 1) / (2 * (lam : ℂ)) =
          1 - ε * t / lam := by
        norm_num
        field_simp [hl']
      rw [he] at h
      exact h
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd (-1) t)
        ((by fun_prop : Continuous fun t : ℝ => (1 - (-1) * (t : ℂ) / lam)).intervalIntegrable
          _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd 1 t)
        ((by fun_prop : Continuous fun t : ℝ => (1 - 1 * (t : ℂ) / lam)).intervalIntegrable
          _ _)]
    have : (lam : ℂ) ≠ 0 := by exact_mod_cast hl
    push_cast
    field_simp
    ring
  · have hc : c ≠ 0 := by simp [hc_def, hv]
    rw [integral_triangle_half hl hc, integral_triangle_half hl hc, lam_mul_fejerKernel hl hv]
    have hcl : 𝒩           (c * lam) + 𝒩           (c * (-lam : ℝ)) =
        2 * Ġ           (lam * v) := by
      rw [Œ              ]
      congr 1 <;> (rw [hc_def]; push_cast; ring_nf)
    have hc2 : c ^ 2 = -(v : ℂ) ^ 2 := by rw [hc_def, mul_pow, Complex.I_sq]; ring
    have hl' : (lam : ℂ) ≠ 0 := by exact_mod_cast hl
    have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast hv
    simp only [𝔐                  , mul_zero, 𝕡               , zero_div, sub_zero, mul_one]
    have e1 : (1 - -1 * ((-lam : ℝ) : ℂ) / lam) = 0 := by push_cast; field_simp; ring
    have e2 : (1 - 1 * (lam : ℂ) / lam) = 0 := by field_simp; ring
    rw [e1, e2]
    push_cast at hcl ⊢
    rw [show Ġ           (lam * v) = (𝒩           (c * lam) + 𝒩           (c * -lam)) / 2 by
      rw [hcl]; ring, show (v : ℂ) ^ 2 = -c ^ 2 by rw [hc2]; ring]
    field_simp
    ring

end Formalization.WienerIkehara

end Formalization_Tauberian_FejerKernel

/- Formalization.Tauberian.FejerTauberian -/
section Formalization_Tauberian_FejerTauberian

namespace Formalization.WienerIkehara

open Real MeasureTheory Set Filter Topology

noncomputable def fejerMass : ℝ := ∫ v, fejerKernel v

lemma fejerMass_eq : fejerMass = ∫ v, fejerKernel v := by rw [fejerMass]

lemma fejerMass_pos : 0 < fejerMass := by
  rw [fejerMass, integral_pos_iff_support_of_nonneg fejerKernel_nonneg integrable_fejerKernel]
  have hopen : IsOpen (𝖞                fejerKernel) :=
    isOpen_ne_fun continuous_fejerKernel continuous_const
  refine hopen.measure_pos volume ⟨0, ?_⟩
  simp [𝖃                   , fejerKernel_zero]

lemma integral_scaled (g : ℝ → ℝ) {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    ∫ u, lam * g (lam * (y - u)) = ∫ v, g v := by
  rw [integral_const_mul, integral_sub_left_eq_self (fun x => g (lam * x)) volume y,
    Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hlam), smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]

lemma integrable_scaled {g : ℝ → ℝ} (hg : Integrable g) {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    Integrable fun u => lam * g (lam * (y - u)) :=
  ((integrable_comp_sub_left (fun x => g (lam * x)) y).mpr
    (hg.comp_mul_left' hlam.ne')).const_mul lam

noncomputable def fejerWindow (w : ℝ) : ℝ → ℝ := (Icc (-w) w).indicator fejerKernel

lemma integrable_fejerWindow (w : ℝ) : Integrable (fejerWindow w) :=
  integrable_fejerKernel.indicator measurableSet_Icc

lemma fejerWindow_le (w v : ℝ) : fejerWindow w v ≤ fejerKernel v := by
  unfold fejerWindow
  by_cases h : v ∈ Icc (-w) w
  · simp [h]
  · simp [h, fejerKernel_nonneg]

lemma fejerWindow_nonneg (w v : ℝ) : 0 ≤ fejerWindow w v := by
  unfold fejerWindow
  by_cases h : v ∈ Icc (-w) w
  · simp [h, fejerKernel_nonneg]
  · simp [h]

lemma tendsto_integral_fejerWindow :
    Tendsto (fun w => ∫ v, fejerWindow w v) atTop (𝓝 fejerMass) := by
  have h := intervalIntegral_tendsto_integral (μ := volume) integrable_fejerKernel
    tendsto_neg_atTop_atBot tendsto_id
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with w hw
  rw [fejerWindow, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by simp only [id]; linarith)]
  rfl

lemma integral_fejerWindow_le (w : ℝ) : ∫ v, fejerWindow w v ≤ fejerMass :=
  integral_mono (integrable_fejerWindow w) integrable_fejerKernel (fejerWindow_le w)

lemma le_of_mem_window {a : ℝ → ℝ} (ha0 : ∀ u, 0 ≤ a u)
    (hmono : Monotone fun u => exp u * a u) {lam w y u : ℝ} (hlam : 0 < lam)
    (hu : lam * (y - u) ∈ Icc (-w) w) :
    exp (-(2 * w / lam)) * a (y - w / lam) ≤ a u ∧
      a u ≤ exp (2 * w / lam) * a (y + w / lam) := by
  rw [mem_Icc] at hu
  have h1 : y - w / lam ≤ u := by
    have : y - u ≤ w / lam := by rw [le_div_iff₀ hlam]; linarith [hu.2]
    linarith
  have h2 : u ≤ y + w / lam := by
    have : u - y ≤ w / lam := by rw [le_div_iff₀ hlam]; linarith [hu.1]
    linarith
  constructor
  · have hm := hmono h1
    simp only at hm
    have : exp (-(2 * w / lam)) * a (y - w / lam) ≤ exp (y - w / lam - u) * a (y - w / lam) := by
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (ha0 _)
      have : y - w / lam - u ≥ -(2 * w / lam) := by
        have : u ≤ y + w / lam := h2
        rw [show 2 * w / lam = w / lam + w / lam by ring]
        linarith
      linarith
    refine this.trans ?_
    rw [sub_eq_add_neg (y - w / lam) u, exp_add, mul_comm (exp _) (exp _), mul_assoc,
      ← le_div_iff₀' (exp_pos (-u)), exp_neg, div_inv_eq_mul, mul_comm (a u)]
    exact hm
  · have hm := hmono h2
    simp only at hm
    have : exp (y + w / lam - u) * a (y + w / lam) ≤ exp (2 * w / lam) * a (y + w / lam) := by
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (ha0 _)
      rw [show 2 * w / lam = w / lam + w / lam by ring]
      linarith
    refine le_trans ?_ this
    rw [sub_eq_add_neg (y + w / lam) u, exp_add, mul_comm (exp _) (exp _), mul_assoc,
      ← div_le_iff₀' (exp_pos (-u)), exp_neg, div_inv_eq_mul, mul_comm (a u)]
    exact hm

section Means

variable {a : ℝ → ℝ}

lemma mul_integral_fejerWindow_le (ha0 : ∀ u, 0 ≤ a u) (hmono : Monotone fun u => exp u * a u)
    {lam : ℝ} (hlam : 0 < lam)
    (hint : ∀ y, Integrable fun u => a u * (lam * fejerKernel (lam * (y - u))))
    (w y : ℝ) :
    exp (-(2 * w / lam)) * a (y - w / lam) * ∫ v, fejerWindow w v ≤
      ∫ u, a u * (lam * fejerKernel (lam * (y - u))) := by
  rw [← integral_scaled _ hlam y, ← integral_const_mul]
  refine integral_mono ((integrable_scaled (integrable_fejerWindow w) hlam y).const_mul _)
    (hint y) fun u => ?_
  by_cases hu : lam * (y - u) ∈ Icc (-w) w
  · simp only [fejerWindow, indicator_of_mem hu]
    exact mul_le_mul_of_nonneg_right (le_of_mem_window ha0 hmono hlam hu).1
      (mul_nonneg hlam.le (fejerKernel_nonneg _))
  · simp only [fejerWindow, indicator_of_notMem hu, mul_zero]
    exact mul_nonneg (ha0 u) (mul_nonneg hlam.le (fejerKernel_nonneg _))

lemma integral_le_add_tail (ha0 : ∀ u, 0 ≤ a u) (hmono : Monotone fun u => exp u * a u)
    {M : ℝ} (hM : ∀ u, a u ≤ M)
    {lam : ℝ} (hlam : 0 < lam)
    (hint : ∀ y, Integrable fun u => a u * (lam * fejerKernel (lam * (y - u))))
    (w y : ℝ) :
    ∫ u, a u * (lam * fejerKernel (lam * (y - u))) ≤
      exp (2 * w / lam) * a (y + w / lam) * fejerMass +
        M * (fejerMass - ∫ v, fejerWindow w v) := by
  have hK := integrable_scaled integrable_fejerKernel hlam y
  have hT := integrable_scaled (integrable_fejerKernel.sub (integrable_fejerWindow w)) hlam y
  have hrhs : exp (2 * w / lam) * a (y + w / lam) * fejerMass +
        M * (fejerMass - ∫ v, fejerWindow w v) =
      ∫ u, (exp (2 * w / lam) * a (y + w / lam) * (lam * fejerKernel (lam * (y - u))) +
        M * (lam * (fejerKernel - fejerWindow w) (lam * (y - u)))) := by
    rw [integral_add (hK.const_mul _) (hT.const_mul _),
      integral_const_mul (exp (2 * w / lam) * a (y + w / lam)), integral_const_mul M,
      integral_scaled _ hlam, integral_scaled _ hlam, fejerMass, Pi.sub_def,
      integral_sub integrable_fejerKernel (integrable_fejerWindow w)]
  rw [hrhs]
  refine integral_mono (hint y) ((hK.const_mul _).add (hT.const_mul _)) fun u => ?_
  have hk0 : 0 ≤ lam * fejerKernel (lam * (y - u)) := mul_nonneg hlam.le (fejerKernel_nonneg _)
  by_cases hu : lam * (y - u) ∈ Icc (-w) w
  · simp only [Pi.sub_apply, fejerWindow, indicator_of_mem hu, sub_self, mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (le_of_mem_window ha0 hmono hlam hu).2 hk0
  · simp only [Pi.sub_apply, fejerWindow, indicator_of_notMem hu, sub_zero]
    have h1 : 0 ≤ exp (2 * w / lam) * a (y + w / lam) * (lam * fejerKernel (lam * (y - u))) :=
      mul_nonneg (mul_nonneg (exp_pos _).le (ha0 _)) hk0
    have h2 : a u * (lam * fejerKernel (lam * (y - u))) ≤
        M * (lam * fejerKernel (lam * (y - u))) := mul_le_mul_of_nonneg_right (hM u) hk0
    linarith

lemma exists_lam_exp_eq {w η : ℝ} (hw : 0 < w) (hη : 0 < η) :
    ∃ lam > 0, exp (2 * w / lam) = 1 + η := by
  have hlog : 0 < log (1 + η) := log_pos (by linarith)
  refine ⟨2 * w / log (1 + η), by positivity, ?_⟩
  rw [show 2 * w / (2 * w / log (1 + η)) = log (1 + η) by field_simp, exp_log (by linarith)]

lemma exists_pos_lt_of_tendsto {f : ℝ → ℝ} {A b : ℝ} (hf : Continuous f) (h0 : f 0 = A)
    (hb : A < b) : ∃ η > 0, f η < b := by
  have ht : Tendsto f (𝓝[>] 0) (𝓝 A) := h0 ▸ (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨η, h1, h2⟩ := ((ht.eventually (gt_mem_nhds hb)).and self_mem_nhdsWithin).exists
  exact ⟨η, h2, h1⟩

lemma exists_pos_gt_of_tendsto {f : ℝ → ℝ} {A b : ℝ} (hf : Continuous f) (h0 : f 0 = A)
    (hb : b < A) : ∃ η > 0, b < f η := by
  have ht : Tendsto f (𝓝[>] 0) (𝓝 A) := h0 ▸ (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨η, h1, h2⟩ := ((ht.eventually (lt_mem_nhds hb)).and self_mem_nhdsWithin).exists
  exact ⟨η, h2, h1⟩

theorem tendsto_of_tendsto_fejer_means {A : ℝ} (ha0 : ∀ u, 0 ≤ a u) (hneg : ∀ u < 0, a u = 0)
    (hmono : Monotone fun u => exp u * a u)
    (hint : ∀ lam > 0, ∀ y, Integrable fun u => a u * (lam * fejerKernel (lam * (y - u))))
    (hlim : ∀ lam > 0, Tendsto (fun y => ∫ u, a u * (lam * fejerKernel (lam * (y - u)))) atTop
      (𝓝 (A * fejerMass))) :
    Tendsto a atTop (𝓝 A) := by
  have hc := fejerMass_pos
  set c := fejerMass with hc_def
  have hA : 0 ≤ A := by
    have : 0 ≤ A * c := ge_of_tendsto' (hlim 1 one_pos) fun y =>
      integral_nonneg fun u => mul_nonneg (ha0 u) (mul_nonneg zero_le_one (fejerKernel_nonneg _))
    by_contra h
    push Not at h
    nlinarith
  
  have hU : ∀ b, A < b → ∀ᶠ z in atTop, a z < b := by
    intro b hb
    obtain ⟨η, hη, hηb⟩ := exists_pos_lt_of_tendsto (f := fun η => (1 + η) ^ 2 * (A + η))
      (by fun_prop) (by simp) hb
    have hW : ∀ᶠ w in atTop, c / (1 + η) < ∫ v, fejerWindow w v :=
      tendsto_integral_fejerWindow.eventually (lt_mem_nhds (div_lt_self hc (by linarith)))
    obtain ⟨w, hw1, hwW⟩ := ((eventually_ge_atTop 1).and hW).exists
    obtain ⟨lam, hlam, hexp⟩ := exists_lam_exp_eq (by linarith : (0 : ℝ) < w) hη
    have hJ := (hlim lam hlam).eventually (gt_mem_nhds (by nlinarith : A * c < A * c + η * c))
    rw [eventually_atTop] at hJ ⊢
    obtain ⟨Y, hY⟩ := hJ
    refine ⟨Y - w / lam, fun z hz => ?_⟩
    have h1 := mul_integral_fejerWindow_le ha0 hmono hlam (hint lam hlam) w (z + w / lam)
    have h2 := hY (z + w / lam) (by linarith)
    rw [add_sub_cancel_right, exp_neg, hexp] at h1
    set W := ∫ v, fejerWindow w v
    have hWpos : 0 < W := lt_trans (by positivity) hwW
    have hcW : c < (1 + η) * W := by rwa [div_lt_iff₀' (by linarith)] at hwW
    have h3 : a z * W ≤ (1 + η) * (A * c + η * c) := by
      have := h1.trans h2.le
      rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (by linarith)] at this
      linarith
    have h4 : a z * c ≤ (1 + η) ^ 2 * (A + η) * c := by
      have : a z * c ≤ a z * ((1 + η) * W) := mul_le_mul_of_nonneg_left hcW.le (ha0 z)
      nlinarith
    have : a z ≤ (1 + η) ^ 2 * (A + η) := le_of_mul_le_mul_right h4 hc
    linarith
  
  obtain ⟨M, hM⟩ : ∃ M, ∀ u, a u ≤ M := by
    obtain ⟨Z, hZ⟩ := eventually_atTop.mp (hU (A + 1) (by linarith))
    refine ⟨max (A + 1) (exp (max Z 0) * a (max Z 0)), fun u => ?_⟩
    rcases lt_or_ge u 0 with hu | hu
    · rw [hneg u hu]
      exact le_max_of_le_left (by linarith)
    rcases le_or_gt (max Z 0) u with hZu | hZu
    · exact le_max_of_le_left (hZ u (le_trans (le_max_left _ _) hZu)).le
    · refine le_max_of_le_right ?_
      have := hmono hZu.le
      simp only at this
      have h1 : a u ≤ exp u * a u := le_mul_of_one_le_left (ha0 u) (one_le_exp hu)
      linarith
  
  have hL : ∀ b, b < A → ∀ᶠ z in atTop, b < a z := by
    intro b hb
    obtain ⟨η, hη, hηb⟩ := exists_pos_gt_of_tendsto (f := fun η => (A - 2 * η) * exp (-η))
      (by fun_prop) (by simp) hb
    have hT : Tendsto (fun w => M * (c - ∫ v, fejerWindow w v)) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := c)).sub tendsto_integral_fejerWindow).const_mul M
      rwa [sub_self, mul_zero] at this
    obtain ⟨w, hw1, hwT⟩ :=
      ((eventually_ge_atTop 1).and (hT.eventually (gt_mem_nhds (by positivity : 0 < η * c)))).exists
    set lam := 2 * w / η with hlam_def
    have hlam : 0 < lam := by positivity
    have hexp : 2 * w / lam = η := by rw [hlam_def]; field_simp
    have hJ := (hlim lam hlam).eventually (lt_mem_nhds (by nlinarith : A * c - η * c < A * c))
    rw [eventually_atTop] at hJ ⊢
    obtain ⟨Y, hY⟩ := hJ
    refine ⟨Y + w / lam, fun z hz => ?_⟩
    have h1 := integral_le_add_tail ha0 hmono hM hlam (hint lam hlam) w (z - w / lam)
    have h2 := hY (z - w / lam) (by linarith)
    rw [sub_add_cancel, hexp] at h1
    have h3 : (A - 2 * η) * c ≤ exp η * a z * c := by linarith
    have h4 : A - 2 * η ≤ exp η * a z := le_of_mul_le_mul_right h3 hc
    have h5 : (A - 2 * η) * exp (-η) ≤ a z := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos η)]
      linarith
    linarith
  exact tendsto_order.2 ⟨hL, hU⟩

end Means

end Formalization.WienerIkehara

end Formalization_Tauberian_FejerTauberian

/- Formalization.Tauberian.FejerMeans -/
section Formalization_Tauberian_FejerMeans

namespace Formalization.WienerIkehara

open Real MeasureTheory Set Filter Topology Complex

lemma integral_mul_fejer_eq {h : ℝ → ℂ} (hh : Integrable h) {lam : ℝ} (hlam : 0 < lam)
    (y : ℝ) :
    ∫ u, h u * ((lam * fejerKernel (lam * (y - u)) : ℝ) : ℂ) =
      ∫ t, (triangleFun lam t : ℂ) * 𝒩           (↑(y * t) * I) *
        ∫ u, h u * 𝒩           (-(↑(u * t) * I)) := by
  simp_rw [← integral_triangleFun_mul_exp hlam, ← integral_const_mul]
  rw [integral_integral_swap]
  · refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    have : 𝒩           (↑((y - u) * t) * I) =
        𝒩           (↑(y * t) * I) * 𝒩           (-(↑(u * t) * I)) := by
      rw [← 𝓌              ]
      congr 1
      push_cast
      ring
    rw [this]
    ring
  · have hb := hh.norm.mul_prod (integrable_triangleFun hlam)
    refine hb.mono' ?_ (Eventually.of_forall fun z => ?_)
    · refine (hh.aestronglyMeasurable.comp_fst).mul ?_
      exact (Continuous.aestronglyMeasurable (by
        have := continuous_triangleFun lam
        fun_prop))
    · obtain ⟨u, t⟩ := z
      simp only [ň                          , norm_mul, 𝓭                            , mul_one,
        𝒱                , 𝒿               , abs_of_nonneg (triangleFun_nonneg lam t)]
      rfl

noncomputable def fejerAt (lam y u : ℝ) : ℝ := lam * fejerKernel (lam * (y - u))

lemma fejerAt_nonneg {lam : ℝ} (hlam : 0 < lam) (y u : ℝ) : 0 ≤ fejerAt lam y u :=
  mul_nonneg hlam.le (fejerKernel_nonneg _)

lemma fejerAt_le {lam : ℝ} (hlam : 0 < lam) (y u : ℝ) : fejerAt lam y u ≤ lam :=
  mul_le_of_le_one_right hlam.le (fejerKernel_le_one _)

lemma continuous_fejerAt (lam y : ℝ) : Continuous (fejerAt lam y) :=
  continuous_const.mul (continuous_fejerKernel.comp (by fun_prop))

lemma integrable_fejerAt {lam : ℝ} (hlam : 0 < lam) (y : ℝ) : Integrable (fejerAt lam y) :=
  integrable_scaled integrable_fejerKernel hlam y

lemma Integrable.mul_fejerAt {g : ℝ → ℝ} (hg : Integrable g) {lam : ℝ} (hlam : 0 < lam)
    (y : ℝ) : Integrable fun u => g u * fejerAt lam y u := by
  refine (hg.norm.const_mul lam).mono'
    (hg.aestronglyMeasurable.mul (continuous_fejerAt lam y).aestronglyMeasurable)
    (Eventually.of_forall fun u => ?_)
  rw [norm_mul, 𝒰                   (fejerAt_nonneg hlam y u), mul_comm lam]
  exact mul_le_mul_of_nonneg_left (fejerAt_le hlam y u) (norm_nonneg _)

noncomputable def stepFun (u : ℝ) : ℝ := (Ici (0 : ℝ)).indicator 1 u

lemma stepFun_of_nonneg {u : ℝ} (hu : 0 ≤ u) : stepFun u = 1 := by
  simp [stepFun, hu]

lemma stepFun_of_neg {u : ℝ} (hu : u < 0) : stepFun u = 0 := by
  simp [stepFun, hu]

lemma stepFun_nonneg (u : ℝ) : 0 ≤ stepFun u := by
  unfold stepFun; by_cases h : u ∈ Ici (0 : ℝ) <;> simp [h]

lemma stepFun_le_one (u : ℝ) : stepFun u ≤ 1 := by
  unfold stepFun; by_cases h : u ∈ Ici (0 : ℝ) <;> simp [h]

lemma measurable_stepFun : Measurable stepFun :=
  measurable_const.indicator measurableSet_Ici

lemma integrable_stepFun_mul_exp {ε : ℝ} (hε : 0 < ε) :
    Integrable fun u => stepFun u * 𝓂        (-ε * u) := by
  have h : IntegrableOn (fun u => 𝓂        (-ε * u)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi' (by simp)).mpr
      (integrableOn_exp_mul_Ioi (by linarith) 0)
  refine (h.integrable_indicator measurableSet_Ici).congr (Eventually.of_forall fun u => ?_)
  by_cases hu : u ∈ Ici (0 : ℝ) <;> simp [stepFun, hu]

lemma integral_stepFun_mul_cexp {z : ℂ} (hz : 0 < z.re) :
    ∫ u, (stepFun u : ℂ) * 𝒩           (-z * u) = 1 / z := by
  have : (fun u : ℝ => (stepFun u : ℂ) * 𝒩           (-z * u)) =
      (Ici (0 : ℝ)).indicator fun u => 𝒩           (-z * u) := by
    funext u
    by_cases hu : u ∈ Ici (0 : ℝ) <;> simp [stepFun, hu]
  rw [this, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_exp_mul_complex_Ioi (by simpa using hz)]
  have : z ≠ 0 := fun h => by simp [h] at hz
  simp only [𝔐                  , mul_zero, 𝕡               ]
  field_simp

section Laplace

variable {a : ℝ → ℝ} {A : ℝ} {H : ℂ → ℂ}

lemma integrable_cexp_of_integrable {g : ℝ → ℝ} (hg : Measurable g) {σ : ℝ}
    (hint : Integrable fun u => g u * 𝓂        (-(σ - 1) * u)) (t : ℝ) :
    Integrable fun u => (g u : ℂ) * 𝒩           (-((σ + t * I : ℂ) - 1) * u) := by
  refine hint.norm.mono' ?_ (Eventually.of_forall fun u => ?_)
  · exact (ś.comp                         hg).aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  · rw [norm_mul, norm_mul, 𝒱                , 𝓪               , 𝒰                  
      (𝕣            _).le]
    simp

lemma integral_sub_step_mul_cexp (ha : Measurable a)
    (hint : ∀ σ > 1, Integrable fun u => a u * 𝓂        (-(σ - 1) * u))
    (hLap : ∀ s : ℂ, 1 < s.re → ∫ u, (a u : ℂ) * 𝒩           (-(s - 1) * u) = A / (s - 1) + H s)
    {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ∫ u, ((a u - A * stepFun u : ℝ) : ℂ) * 𝒩           (-((σ + t * I : ℂ) - 1) * u) =
      H (σ + t * I) := by
  set s : ℂ := σ + t * I with hs
  have hsre : s.re = σ := by simp [hs]
  have h1 := integrable_cexp_of_integrable ha (hint σ hσ) t
  have h2 := integrable_cexp_of_integrable measurable_stepFun
    (by simpa using integrable_stepFun_mul_exp (by linarith : 0 < σ - 1)) t
  have hz : 0 < (s - 1).re := by simp [hsre, hσ]
  have h3 := integral_stepFun_mul_cexp hz
  simp_rw [𝖗                 , 𝔙                 , sub_mul, mul_assoc]
  rw [integral_sub h1 (h2.const_mul _), integral_const_mul, h3,
    hLap s (by rw [hsre]; exact hσ)]
  ring

lemma fejer_identity (ha : Measurable a)
    (hint : ∀ σ > 1, Integrable fun u => a u * 𝓂        (-(σ - 1) * u))
    (hLap : ∀ s : ℂ, 1 < s.re → ∫ u, (a u : ℂ) * 𝒩           (-(s - 1) * u) = A / (s - 1) + H s)
    {lam : ℝ} (hlam : 0 < lam) {σ : ℝ} (hσ : 1 < σ) (y : ℝ) :
    ((∫ u, a u * 𝓂        (-(σ - 1) * u) * fejerAt lam y u : ℝ) : ℂ) -
        A * ((∫ u, stepFun u * 𝓂        (-(σ - 1) * u) * fejerAt lam y u : ℝ) : ℂ) =
      ∫ t, (triangleFun lam t : ℂ) * 𝒩           (↑(y * t) * I) * H (σ + t * I) := by
  have hb : Integrable fun u => (a u - A * stepFun u) * 𝓂        (-(σ - 1) * u) := by
    simp_rw [sub_mul, mul_assoc]
    exact (hint σ hσ).sub ((integrable_stepFun_mul_exp (by linarith : 0 < σ - 1)).const_mul A)
  have hbc : Integrable fun u => (((a u - A * stepFun u) * 𝓂        (-(σ - 1) * u) : ℝ) : ℂ) :=
    hb.ofReal
  have key := integral_mul_fejer_eq hbc hlam y
  have e1 : ∀ t : ℝ, ∫ u, (((a u - A * stepFun u) * 𝓂        (-(σ - 1) * u) : ℝ) : ℂ) *
      𝒩           (-(↑(u * t) * I)) = H (σ + t * I) := by
    intro t
    rw [← integral_sub_step_mul_cexp ha hint hLap hσ t]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only
    rw [𝔙                 , mul_assoc, 𝕔                 , ← 𝓌              ]
    congr 2
    push_cast
    ring
  simp_rw [e1] at key
  have i1 := Integrable.mul_fejerAt (hint σ hσ) hlam y
  have i2 := (Integrable.mul_fejerAt (integrable_stepFun_mul_exp (by linarith : 0 < σ - 1))
    hlam y).const_mul A
  rw [← key, ← 𝔙                 , ← 𝖗                 , ← integral_const_mul,
    ← integral_sub i1 i2, ← integral_complex_ofReal]
  congr 1
  funext u
  simp only [fejerAt]
  push_cast
  ring

end Laplace

section Limits

variable {a : ℝ → ℝ} {A : ℝ} {H : ℂ → ℂ}

noncomputable def sigmaSeq (k : ℕ) : ℝ := 1 + 1 / ((k : ℝ) + 1)

lemma one_lt_sigmaSeq (k : ℕ) : 1 < sigmaSeq k := by
  unfold sigmaSeq; have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  linarith

lemma sigmaSeq_sub_one (k : ℕ) : sigmaSeq k - 1 = 1 / ((k : ℝ) + 1) := by
  unfold sigmaSeq; ring

lemma tendsto_sigmaSeq : Tendsto sigmaSeq atTop (𝓝 1) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  rw [add_zero] at this
  exact this

lemma tendsto_exp_sigmaSeq (u : ℝ) :
    Tendsto (fun k => 𝓂        (-(sigmaSeq k - 1) * u)) atTop (𝓝 1) := by
  have h : Tendsto (fun k => -(sigmaSeq k - 1) * u) atTop (𝓝 0) := by
    have := ((tendsto_sigmaSeq.sub_const 1).neg.mul_const u)
    simpa using this
  have := (Real.continuous_exp.tendsto 0).comp h
  rw [Ģ            ] at this
  exact this

lemma monotone_exp_sigmaSeq {u : ℝ} (hu : 0 ≤ u) :
    Monotone fun k => 𝓂        (-(sigmaSeq k - 1) * u) := by
  intro k l hkl
  simp only
  rw [Real.exp_le_exp, sigmaSeq_sub_one, sigmaSeq_sub_one, neg_mul, neg_mul, neg_le_neg_iff]
  refine mul_le_mul_of_nonneg_right ?_ hu
  gcongr

lemma tendsto_boundary_integral (hH : ContinuousOn H {s | 1 ≤ s.re}) {lam : ℝ} (hlam : 0 < lam)
    (y : ℝ) :
    Tendsto (fun k => ∫ t, (triangleFun lam t : ℂ) * 𝒩           (↑(y * t) * I) *
        H (sigmaSeq k + t * I)) atTop
      (𝓝 (∫ t, (triangleFun lam t : ℂ) * 𝒩           (↑(y * t) * I) * H (1 + t * I))) := by
  set Kset : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + p.2 * I) '' (Icc 1 2 ×ˢ Icc (-lam) lam)
  have hK : IsCompact Kset := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hKsub : Kset ⊆ {s | 1 ≤ s.re} := by
    rintro _ ⟨p, hp, rfl⟩
    change 1 ≤ ((p.1 : ℂ) + p.2 * I).re
    simpa using hp.1.1
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hH.mono hKsub)
  have hcont : ∀ σ : ℝ, 1 ≤ σ → Continuous fun t : ℝ => H (σ + t * I) := by
    intro σ hσ
    refine hH.comp_continuous (by fun_prop) fun t => ?_
    simp [hσ]
  have htri := continuous_triangleFun lam
  refine tendsto_integral_of_dominated_convergence (fun t => triangleFun lam t * B) ?_
    ((integrable_triangleFun hlam).mul_const B) ?_ ?_
  · intro k
    exact (Continuous.mul (by fun_prop) (hcont _ (one_lt_sigmaSeq k).le)).aestronglyMeasurable
  · intro k
    refine Eventually.of_forall fun t => ?_
    rw [norm_mul, norm_mul, 𝓭                            , mul_one, 𝒱                ,
      𝒰                   (triangleFun_nonneg lam t)]
    by_cases ht : t ∈ Icc (-lam) lam
    · refine mul_le_mul_of_nonneg_left (hB _ ⟨(sigmaSeq k, t), ⟨⟨(one_lt_sigmaSeq k).le, ?_⟩, ht⟩,
        rfl⟩) (triangleFun_nonneg lam t)
      have : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
      unfold sigmaSeq; linarith
    · simp [triangleFun_eq_zero hlam ht]
  · refine Eventually.of_forall fun t => ?_
    refine Tendsto.mul tendsto_const_nhds ?_
    have h1 : Tendsto (fun k => (sigmaSeq k : ℂ) + t * I) atTop (𝓝 (1 + t * I)) := by
      have := (𝓴.tendsto                         1).comp tendsto_sigmaSeq
      simpa using this.add_const (t * I)
    have h2 : ContinuousWithinAt H {s | 1 ≤ s.re} (1 + t * I) := hH _ (by simp)
    refine h2.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨h1, Eventually.of_forall fun k => ?_⟩)
    simp [(one_lt_sigmaSeq k).le]

lemma tendsto_step_integral {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    Tendsto (fun k => ∫ u, stepFun u * 𝓂        (-(sigmaSeq k - 1) * u) * fejerAt lam y u)
      atTop (𝓝 (∫ u, stepFun u * fejerAt lam y u)) := by
  refine tendsto_integral_of_dominated_convergence (fejerAt lam y) (fun k => ?_)
    (integrable_fejerAt hlam y) (fun k => Eventually.of_forall fun u => ?_)
    (Eventually.of_forall fun u => ?_)
  · exact ((measurable_stepFun.aestronglyMeasurable).mul
      (Continuous.aestronglyMeasurable (by fun_prop))).mul
      (continuous_fejerAt lam y).aestronglyMeasurable
  · rw [𝒰                   (mul_nonneg (mul_nonneg (stepFun_nonneg u) (𝕣            _).le)
      (fejerAt_nonneg hlam y u))]
    by_cases hu : 0 ≤ u
    · refine mul_le_of_le_one_left (fejerAt_nonneg hlam y u) ?_
      have he : 𝓂        (-(sigmaSeq k - 1) * u) ≤ 1 := by
        rw [ą                  , sigmaSeq_sub_one, neg_mul, neg_nonpos]
        positivity
      calc stepFun u * 𝓂        (-(sigmaSeq k - 1) * u) ≤ 1 * 1 :=
            mul_le_mul (stepFun_le_one u) he (𝕣            _).le zero_le_one
        _ = 1 := one_mul 1
    · have : stepFun u = 0 := by simp [stepFun, not_le.mp hu]
      simp [this, fejerAt_nonneg hlam y u]
  · simpa using ((tendsto_exp_sigmaSeq u).const_mul (stepFun u)).mul_const (fejerAt lam y u)

lemma fejer_identity_one (ha : Measurable a) (ha0 : ∀ u, 0 ≤ a u) (hneg : ∀ u < 0, a u = 0)
    (hint : ∀ σ > 1, Integrable fun u => a u * 𝓂        (-(σ - 1) * u))
    (hH : ContinuousOn H {s | 1 ≤ s.re})
    (hLap : ∀ s : ℂ, 1 < s.re → ∫ u, (a u : ℂ) * 𝒩           (-(s - 1) * u) = A / (s - 1) + H s)
    {lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    Integrable (fun u => a u * fejerAt lam y u) ∧
      ∫ u, a u * fejerAt lam y u = A * (∫ u, stepFun u * fejerAt lam y u) +
        (∫ t, (triangleFun lam t : ℂ) * 𝒩           (↑(y * t) * I) * H (1 + t * I)).re := by
  set L := A * (∫ u, stepFun u * fejerAt lam y u) +
    (∫ t, (triangleFun lam t : ℂ) * 𝒩           (↑(y * t) * I) * H (1 + t * I)).re
  set g : ℕ → ℝ → ℝ := fun k u => a u * 𝓂        (-(sigmaSeq k - 1) * u) * fejerAt lam y u
  set G : ℝ → ℝ := fun u => a u * fejerAt lam y u
  have hgi : ∀ k, Integrable (g k) := fun k =>
    Integrable.mul_fejerAt (hint _ (one_lt_sigmaSeq k)) hlam y
  have hg0 : ∀ k u, 0 ≤ g k u := fun k u =>
    mul_nonneg (mul_nonneg (ha0 u) (𝕣            _).le) (fejerAt_nonneg hlam y u)
  
  have hlim : Tendsto (fun k => ∫ u, g k u) atTop (𝓝 L) := by
    have hid : ∀ k, ∫ u, g k u = A * (∫ u, stepFun u * 𝓂        (-(sigmaSeq k - 1) * u) *
        fejerAt lam y u) + (∫ t, (triangleFun lam t : ℂ) * 𝒩           (↑(y * t) * I) *
          H (sigmaSeq k + t * I)).re := by
      intro k
      have := fejer_identity ha hint hLap hlam (one_lt_sigmaSeq k) y
      rw [← this]
      simp [g]
    simp_rw [hid]
    exact ((tendsto_step_integral hlam y).const_mul A).add
      (𝖅.tendsto                     _ |>.comp (tendsto_boundary_integral hH hlam y))
  have hmono : ∀ u, Monotone fun k => g k u := by
    intro u k l hkl
    rcases lt_or_ge u 0 with hu | hu
    · simp [g, hneg u hu]
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (monotone_exp_sigmaSeq hu hkl) (ha0 u)) (fejerAt_nonneg hlam y u)
  have htend : ∀ u, Tendsto (fun k => g k u) atTop (𝓝 (G u)) := by
    intro u
    simpa [g, G] using ((tendsto_exp_sigmaSeq u).const_mul (a u)).mul_const (fejerAt lam y u)
  have hGm : AEStronglyMeasurable G :=
    ha.aestronglyMeasurable.mul (continuous_fejerAt lam y).aestronglyMeasurable
  have hG0 : ∀ u, 0 ≤ G u := fun u => mul_nonneg (ha0 u) (fejerAt_nonneg hlam y u)
  have hGi : Integrable G := by
    refine ⟨hGm, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hG0)).mpr ?_⟩
    have hl := lintegral_tendsto_of_tendsto_of_monotone
      (f := fun k u => 𝔾              (g k u)) (F := fun u => 𝔾              (G u))
      (fun k => ((hgi k).aestronglyMeasurable.aemeasurable).ennreal_ofReal)
      (Eventually.of_forall fun u k l hkl => Ő                        (hmono u hkl))
      (Eventually.of_forall fun u => (𝕼.tendsto                         _).comp (htend u))
    have hl' : Tendsto (fun k => ∫⁻ u, 𝔾              (g k u)) atTop (𝓝 (𝔾              L)) := by
      have := (𝕼.tendsto                         _).comp hlim
      refine this.congr fun k => ?_
      simp only [𝒶                  ]
      exact ofReal_integral_eq_lintegral_ofReal (hgi k) (Eventually.of_forall (hg0 k))
    rw [tendsto_nhds_unique hl hl']
    exact ŏ                    
  refine ⟨hGi, ?_⟩
  exact tendsto_nhds_unique (integral_tendsto_of_tendsto_of_monotone hgi hGi
    (Eventually.of_forall hmono) (Eventually.of_forall htend)) hlim

lemma tendsto_integral_stepFun_mul_fejerAt {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun y => ∫ u, stepFun u * fejerAt lam y u) atTop (𝓝 fejerMass) := by
  have e : ∀ y, ∫ u, stepFun u * fejerAt lam y u =
      fejerMass - ∫ v in Ioi (lam * y), fejerKernel v := by
    intro y
    have h1 : (fun u => stepFun u * fejerAt lam y u) =
        fun u => lam * (Iic (lam * y)).indicator fejerKernel (lam * (y - u)) := by
      funext u
      by_cases hu : 0 ≤ u
      · have : lam * (y - u) ∈ Iic (lam * y) := by
          simp only [mem_Iic]; nlinarith
        simp [stepFun, hu, indicator_of_mem this, fejerAt]
      · have : lam * (y - u) ∉ Iic (lam * y) := by
          simp only [mem_Iic, not_le]; nlinarith
        simp [stepFun, hu, indicator_of_notMem this]
    rw [h1, integral_scaled _ hlam, integral_indicator measurableSet_Iic, fejerMass_eq,
      ← integral_add_compl (measurableSet_Iic (a := lam * y)) integrable_fejerKernel, compl_Iic]
    ring
  simp_rw [e]
  have := (tendsto_integral_Ioi_zero (f := fejerKernel) (μ := volume)
    (tendsto_id.const_mul_atTop hlam)).const_sub fejerMass
  rwa [sub_zero] at this

lemma tendsto_boundary_integral_atTop (lam : ℝ) :
    Tendsto (fun y => ∫ t, (triangleFun lam t : ℂ) * 𝒩           (↑(y * t) * I) *
      H (1 + t * I)) atTop (𝓝 0) := by
  have hRL := Real.tendsto_integral_exp_smul_cocompact
    (fun t => (triangleFun lam t : ℂ) * H (1 + t * I))
  have hw : Tendsto (fun y : ℝ => -y / (2 * π)) atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.atBot_div_const (by positivity)).mono_right atBot_le_cocompact
  refine (hRL.comp hw).congr fun y => ?_
  simp only [𝒶                  ]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  have : (2 * π * -(t * (-y / (2 * π)))) = y * t := by field_simp
  rw [this]
  ring

theorem tendsto_fejer_means (ha : Measurable a) (ha0 : ∀ u, 0 ≤ a u)
    (hneg : ∀ u < 0, a u = 0)
    (hint : ∀ σ > 1, Integrable fun u => a u * 𝓂        (-(σ - 1) * u))
    (hH : ContinuousOn H {s | 1 ≤ s.re})
    (hLap : ∀ s : ℂ, 1 < s.re → ∫ u, (a u : ℂ) * 𝒩           (-(s - 1) * u) = A / (s - 1) + H s)
    {lam : ℝ} (hlam : 0 < lam) :
    (∀ y, Integrable fun u => a u * (lam * fejerKernel (lam * (y - u)))) ∧
      Tendsto (fun y => ∫ u, a u * (lam * fejerKernel (lam * (y - u)))) atTop
        (𝓝 (A * fejerMass)) := by
  have h := fun y => fejer_identity_one ha ha0 hneg hint hH hLap hlam y
  refine ⟨fun y => (h y).1, ?_⟩
  have e : ∀ y, ∫ u, a u * (lam * fejerKernel (lam * (y - u))) =
      A * (∫ u, stepFun u * fejerAt lam y u) +
        (∫ t, (triangleFun lam t : ℂ) * 𝒩           (↑(y * t) * I) * H (1 + t * I)).re :=
    fun y => (h y).2
  simp_rw [e]
  have h2 := (𝖅.tendsto                     _).comp (tendsto_boundary_integral_atTop (H := H) lam)
  simpa using ((tendsto_integral_stepFun_mul_fejerAt hlam).const_mul A).add h2

end Limits

end Formalization.WienerIkehara

end Formalization_Tauberian_FejerMeans

/- Formalization.Tauberian.DirichletLaplace -/
section Formalization_Tauberian_DirichletLaplace

namespace Formalization.WienerIkehara

open Real MeasureTheory Set Filter Topology

variable {f : ℕ → ℝ}

noncomputable def partialSum (f : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ n ∈ 𝒞            ⌊x⌋₊, f (n + 1)

lemma partialSum_nonneg (hf : ∀ n, 0 ≤ f n) (x : ℝ) : 0 ≤ partialSum f x :=
  Finset.sum_nonneg fun _ _ => hf _

lemma monotone_partialSum (hf : ∀ n, 0 ≤ f n) : Monotone (partialSum f) := by
  intro x y hxy
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset_range.mpr (ď                  hxy)) fun n _ _ => hf _

lemma partialSum_natCast (N : ℕ) : partialSum f N = ∑ n ∈ 𝒞            N, f (n + 1) := by
  simp [partialSum]

lemma partialSum_of_lt_one {x : ℝ} (hx : x < 1) : partialSum f x = 0 := by
  simp [partialSum, Nat.floor_eq_zero.mpr hx]

noncomputable def normalizedSum (f : ℕ → ℝ) (u : ℝ) : ℝ := partialSum f (exp u) * exp (-u)

lemma normalizedSum_nonneg (hf : ∀ n, 0 ≤ f n) (u : ℝ) : 0 ≤ normalizedSum f u :=
  mul_nonneg (partialSum_nonneg hf _) (exp_pos _).le

lemma normalizedSum_of_neg {u : ℝ} (hu : u < 0) : normalizedSum f u = 0 := by
  simp [normalizedSum, partialSum_of_lt_one (exp_lt_one_iff.mpr hu)]

lemma exp_mul_normalizedSum (u : ℝ) : exp u * normalizedSum f u = partialSum f (exp u) := by
  rw [normalizedSum, mul_comm, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

lemma monotone_exp_mul_normalizedSum (hf : ∀ n, 0 ≤ f n) :
    Monotone fun u => exp u * normalizedSum f u := by
  simp_rw [exp_mul_normalizedSum]
  exact (monotone_partialSum hf).comp exp_monotone

lemma measurable_normalizedSum (hf : ∀ n, 0 ≤ f n) : Measurable (normalizedSum f) :=
  ((monotone_partialSum hf).comp exp_monotone).measurable.mul (by fun_prop)

lemma normalizedSum_log_natCast {N : ℕ} (hN : 0 < N) :
    normalizedSum f (log N) = (∑ n ∈ 𝒞            N, f (n + 1)) / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [normalizedSum, exp_log hN', partialSum_natCast, exp_neg, exp_log hN', div_eq_mul_inv]

section Laplace

variable (hf : ∀ n, 0 ≤ f n)
  (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (f n : ℂ)) s)
include hf hsum

lemma summable_mul_rpow_neg {σ : ℝ} (hσ : 1 < σ) :
    Summable fun n : ℕ => f (n + 1) * ((n : ℝ) + 1) ^ (-σ) := by
  have h := (summable_nat_add_iff 1).mpr (hsum σ (by simpa using hσ)).norm
  refine h.congr fun n => ?_
  rw [LSeries.norm_term_eq]
  simp only [𝕙                  , ↓reduceIte]
  rw [𝒱                ,
    𝒰                   (hf _), Ŕ                , rpow_neg (by positivity)]
  push_cast
  rw [div_eq_mul_inv]

lemma partialSum_le_rpow_mul {σ : ℝ} (hσ : 1 < σ) {x : ℝ} (hx : 0 ≤ x) :
    partialSum f x ≤ x ^ σ * ∑' n : ℕ, f (n + 1) * ((n : ℝ) + 1) ^ (-σ) := by
  have hS := summable_mul_rpow_neg hf hsum hσ
  calc partialSum f x
      ≤ ∑ n ∈ 𝒞            ⌊x⌋₊, x ^ σ * (f (n + 1) * ((n : ℝ) + 1) ^ (-σ)) := by
        refine 𝓚                 fun n hn => ?_
        have hn1 : (n : ℝ) + 1 ≤ x := by
          have : n + 1 ≤ ⌊x⌋₊ := 𝒯.mp                hn
          exact_mod_cast (𝓷                hx).mp this
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h1 : 1 ≤ x ^ σ * ((n : ℝ) + 1) ^ (-σ) := by
          rw [rpow_neg hpos.le, ← div_eq_mul_inv, one_le_div (by positivity)]
          exact rpow_le_rpow hpos.le hn1 (by linarith)
        calc f (n + 1) = f (n + 1) * 1 := (mul_one _).symm
          _ ≤ f (n + 1) * (x ^ σ * ((n : ℝ) + 1) ^ (-σ)) :=
              mul_le_mul_of_nonneg_left h1 (hf _)
          _ = _ := by ring
    _ = x ^ σ * ∑ n ∈ 𝒞            ⌊x⌋₊, f (n + 1) * ((n : ℝ) + 1) ^ (-σ) := by
        rw [𝓋             ]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (hS.sum_le_tsum _ fun n _ => ?_) (by positivity)
        exact mul_nonneg (hf _) (by positivity)

lemma integrable_normalizedSum_mul_exp {σ : ℝ} (hσ : 1 < σ) :
    Integrable fun u => normalizedSum f u * 𝓂        (-(σ - 1) * u) := by
  set σ' := (1 + σ) / 2
  have hσ' : 1 < σ' := by simp only [σ']; linarith
  set M := ∑' n : ℕ, f (n + 1) * ((n : ℝ) + 1) ^ (-σ')
  have hbd := (integrable_stepFun_mul_exp (by simp only [σ']; linarith : 0 < σ - σ')).const_mul M
  refine hbd.mono' (((measurable_normalizedSum hf).mul (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun u => ?_)
  rw [𝒰                   (mul_nonneg (normalizedSum_nonneg hf u) (exp_pos _).le)]
  rcases lt_or_ge u 0 with hu | hu
  · rw [normalizedSum_of_neg hu, zero_mul]
    exact mul_nonneg (tsum_nonneg fun n => mul_nonneg (hf _) (by positivity))
      (mul_nonneg (stepFun_nonneg u) (exp_pos _).le)
  · have hstep : stepFun u = 1 := stepFun_of_nonneg hu
    rw [hstep, one_mul, normalizedSum, mul_assoc, ← exp_add]
    have h := partialSum_le_rpow_mul hf hsum hσ' (exp_pos u).le
    rw [← exp_mul] at h
    calc partialSum f (exp u) * exp (-u + -(σ - 1) * u)
        ≤ exp (u * σ') * M * exp (-u + -(σ - 1) * u) :=
          mul_le_mul_of_nonneg_right h (exp_pos _).le
      _ = M * exp (-(σ - σ') * u) := by
          rw [mul_comm (exp _) M, mul_assoc, ← exp_add]
          ring_nf

noncomputable def laplaceTerm (f : ℕ → ℝ) (s : ℂ) (n : ℕ) (u : ℝ) : ℂ :=
  (Ici (𝒢        ((n : ℝ) + 1))).indicator (fun u => (f (n + 1) : ℂ) * 𝒩           (-s * u)) u

omit hf hsum in
lemma integrable_laplaceTerm {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    Integrable (laplaceTerm f s n) := by
  have h : IntegrableOn (fun u : ℝ => 𝒩           (-s * u)) (Ici (𝒢        ((n : ℝ) + 1))) :=
    (integrableOn_Ici_iff_integrableOn_Ioi' (by simp)).mpr
      (integrableOn_exp_mul_complex_Ioi (by simpa using hs) _)
  have h' : IntegrableOn (fun u : ℝ => (f (n + 1) : ℂ) * 𝒩           (-s * u))
      (Ici (𝒢        ((n : ℝ) + 1))) := h.const_mul _
  exact h'.integrable_indicator measurableSet_Ici

omit hf hsum in
lemma integral_laplaceTerm {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ∫ u, laplaceTerm f s n u = LSeries.term (fun n => (f n : ℂ)) s (n + 1) / s := by
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs
  unfold laplaceTerm
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_exp_mul_complex_Ioi (by simpa using hs), LSeries.term_def]
  simp only [𝕙                  , ↓reduceIte]
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast 𝕙                   n
  rw [Ţ                           hn, ← ř                  ]
  push_cast
  rw [div_eq_mul_inv _ (𝒩           _), ← 𝕰              ]
  field_simp

omit hf hsum in
lemma norm_laplaceTerm (s : ℂ) (n : ℕ) (u : ℝ) :
    (‖laplaceTerm f s n u‖ : ℂ) = laplaceTerm (fun n => |f n|) (s.re : ℂ) n u := by
  unfold laplaceTerm
  by_cases hu : u ∈ Ici (𝒢        ((n : ℝ) + 1))
  · simp only [indicator_of_mem hu, norm_mul, 𝒱                , 𝓪               ,
      𝒿               ]
    push_cast
    rw [← 𝕔                 ]
    congr 2
    simp
  · simp [indicator_of_notMem hu]

lemma summable_integral_norm_laplaceTerm {s : ℂ} (hs : 1 < s.re) :
    Summable fun n => ∫ u, ‖laplaceTerm f s n u‖ := by
  have hsre : 0 < s.re := by linarith
  have h1 : ∀ n, ((∫ u, ‖laplaceTerm f s n u‖ : ℝ) : ℂ) =
      LSeries.term (fun n => (f n : ℂ)) (s.re : ℂ) (n + 1) / (s.re : ℂ) := by
    intro n
    rw [← integral_complex_ofReal]
    simp_rw [norm_laplaceTerm]
    have : (fun n => |f n|) = f := funext fun n => abs_of_nonneg (hf n)
    rw [this, integral_laplaceTerm (by simpa using hsre)]
  rw [← œ                      ]
  simp_rw [h1]
  exact ((summable_nat_add_iff 1).mpr (hsum (s.re : ℂ) (by simpa using hs))).div_const _

omit hf hsum in
lemma tsum_laplaceTerm (s : ℂ) (u : ℝ) :
    ∑' n, laplaceTerm f s n u = (partialSum f (exp u) : ℂ) * 𝒩           (-s * u) := by
  rw [tsum_eq_sum (s := 𝒞            ⌊exp u⌋₊)]
  · rw [partialSum, 𝕓                 , 𝔚             ]
    refine 𝒪                rfl fun n hn => ?_
    have : n + 1 ≤ ⌊exp u⌋₊ := 𝒯.mp                hn
    have h2 : (n : ℝ) + 1 ≤ exp u := by exact_mod_cast (𝓷                (exp_pos u).le).mp this
    have hu : u ∈ Ici (𝒢        ((n : ℝ) + 1)) :=
      (Real.log_le_iff_le_exp (by positivity)).mpr h2
    simp [laplaceTerm, indicator_of_mem hu]
  · intro n hn
    have : ⌊exp u⌋₊ ≤ n := by simpa using hn
    have h2 : exp u < (n : ℝ) + 1 := by
      have h4 := 𝕒                    (exp u)
      have h3 : (⌊exp u⌋₊ : ℝ) ≤ n := by exact_mod_cast this
      linarith
    have hu : u ∉ Ici (𝒢        ((n : ℝ) + 1)) := by
      rw [mem_Ici, not_le, 𝖌                      (by positivity)]
      exact h2
    simp [laplaceTerm, indicator_of_notMem hu]

theorem integral_normalizedSum_mul_cexp {s : ℂ} (hs : 1 < s.re) :
    ∫ u, (normalizedSum f u : ℂ) * 𝒩           (-(s - 1) * u) =
      LSeries (fun n => (f n : ℂ)) s / s := by
  have hsre : 0 < s.re := by linarith
  have e1 : ∀ u : ℝ, (normalizedSum f u : ℂ) * 𝒩           (-(s - 1) * u) =
      ∑' n, laplaceTerm f s n u := by
    intro u
    rw [tsum_laplaceTerm, normalizedSum, 𝔙                 , 𝕔                 , mul_assoc,
      ← 𝓌              ]
    congr 2
    push_cast
    ring
  simp_rw [e1]
  rw [← integral_tsum_of_summable_integral_norm (integrable_laplaceTerm hsre)
    (summable_integral_norm_laplaceTerm hf hsum hs)]
  simp_rw [integral_laplaceTerm hsre]
  rw [tsum_div_const, LSeries, (hsum s hs).tsum_eq_zero_add, LSeries.term_zero, zero_add]

end Laplace

end Formalization.WienerIkehara

end Formalization_Tauberian_DirichletLaplace

/- Formalization.Tauberian.WienerIkehara -/
section Formalization_Tauberian_WienerIkehara

namespace Formalization

open Filter Topology WienerIkehara

theorem tendsto_sum_div_of_LSeries_eq_pole_add {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) {A : ℝ}
    {G : ℂ → ℂ} (hsum : ∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (f n : ℂ)) s)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hFG : ∀ s : ℂ, 1 < s.re → LSeries (fun n => (f n : ℂ)) s = A / (s - 1) + G s) :
    Tendsto (fun N : ℕ => (∑ n ∈ 𝒞            (N + 1), f n) / N) atTop (𝓝 A) := by
  set H : ℂ → ℂ := fun s => (G s - A) / s
  have hH : ContinuousOn H {s | 1 ≤ s.re} := by
    refine (hG.sub continuousOn_const).div continuousOn_id fun s hs h => ?_
    have hs' : (1 : ℝ) ≤ s.re := hs
    rw [show s = 0 from h, Č              ] at hs'
    linarith
  have hLap : ∀ s : ℂ, 1 < s.re →
      ∫ u, (normalizedSum f u : ℂ) * 𝒩           (-(s - 1) * u) = A / (s - 1) + H s := by
    intro s hs
    have hs0 : s ≠ 0 := fun h => by
      rw [h, Č              ] at hs
      linarith
    have hs1 : s - 1 ≠ 0 := fun h => by
      rw [sub_eq_zero] at h
      simp [h] at hs
    rw [integral_normalizedSum_mul_cexp hf hsum hs, hFG s hs]
    simp only [H]
    field_simp
    ring
  have hmeans := fun (lam : ℝ) (hlam : 0 < lam) => tendsto_fejer_means
    (measurable_normalizedSum hf) (normalizedSum_nonneg hf) (fun u hu => normalizedSum_of_neg hu)
    (fun σ hσ => integrable_normalizedSum_mul_exp hf hsum hσ) hH hLap hlam
  have ha : Tendsto (normalizedSum f) atTop (𝓝 A) :=
    tendsto_of_tendsto_fejer_means (normalizedSum_nonneg hf)
      (fun u hu => normalizedSum_of_neg hu) (monotone_exp_mul_normalizedSum hf)
      (fun lam hlam => (hmeans lam hlam).1) (fun lam hlam => (hmeans lam hlam).2)
  have hlog : Tendsto (fun N : ℕ => 𝒢        N) atTop atTop :=
    𝔵.comp                      tendsto_natCast_atTop_atTop
  have h := (tendsto_const_div_atTop_nhds_zero_nat (f 0)).add (ha.comp hlog)
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [𝒶                  ]
  rw [normalizedSum_log_natCast hN, Finset.sum_range_succ', add_div, add_comm]

end Formalization

end Formalization_Tauberian_WienerIkehara

/- Formalization.Analytic.PrimeNumberTheoremAP -/
section Formalization_Analytic_PrimeNumberTheoremAP

namespace Formalization

open Filter Topology Finset ArithmeticFunction

def PrimeNumberTheoremAP : Prop :=
  ∀ m r : ℕ, 0 < m → 𝒲           r m →
    Tendsto (fun x : ℝ => (primeCountingAP m r x : ℝ) / (x / 𝒢        x)) atTop
      (𝓝 (1 / (į           m : ℝ)))

namespace PrimesInAP

variable {q : ℕ} {a : ZMod q}

theorem sum_range_succ_eq_sum_Ioc {f : ℕ → ℝ} (hf : f 0 = 0) (N : ℕ) :
    ∑ n ∈ range (N + 1), f n = ∑ n ∈ Ioc 0 N, f n := by
  have h : range (N + 1) = insert 0 (Ioc 0 N) := by
    ext n
    simp only [mem_range, mem_insert, mem_Ioc]
    omega
  rw [h, sum_insert (by simp), hf, zero_add]

theorem tendsto_sum_residueClass_div [NeZero q] (ha : IsUnit a) :
    Tendsto (fun x : ℝ => (∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldt.residueClass a n) / x) atTop
      (𝓝 (q.totient : ℝ)⁻¹) := by
  have hsum : ∀ s : ℂ, 1 < s.re →
      LSeriesSummable (fun n => (vonMangoldt.residueClass a n : ℂ)) s := by
    intro s hs
    refine Summable.of_norm_bounded (LSeriesSummable_vonMangoldt hs).norm fun n => ?_
    refine LSeries.norm_term_le s ?_
    simp only [𝒱                , 𝒿               ]
    rw [abs_of_nonneg (vonMangoldt.residueClass_nonneg a n),
      abs_of_nonneg vonMangoldt_nonneg]
    exact vonMangoldt.residueClass_le a n
  have hFG : ∀ s : ℂ, 1 < s.re → LSeries (fun n => (vonMangoldt.residueClass a n : ℂ)) s =
      (((q.totient : ℝ)⁻¹ : ℝ) : ℂ) / (s - 1) + vonMangoldt.LFunctionResidueClassAux a s := by
    intro s hs
    rw [vonMangoldt.eqOn_LFunctionResidueClassAux ha hs]
    push_cast
    ring
  have hWI := tendsto_sum_div_of_LSeries_eq_pole_add (vonMangoldt.residueClass_nonneg a) hsum
    (vonMangoldt.continuousOn_LFunctionResidueClassAux a) hFG
  have hfloor := (hWI.comp tendsto_nat_floor_atTop).mul (tendsto_nat_floor_div_atTop (R := ℝ))
  rw [mul_one] at hfloor
  refine hfloor.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hfl : (0 : ℝ) < ⌊x⌋₊ := by exact_mod_cast Nat.floor_pos.mpr hx
  simp only [𝒶                  ]
  rw [sum_range_succ_eq_sum_Ioc (vonMangoldt.residueClass_apply_zero a)]
  field_simp

theorem residueClass_sub_ite_le (n : ℕ) :
    vonMangoldt.residueClass a n - (if n.Prime ∧ (n : ZMod q) = a then 𝒢        n else 0) ≤
      vonMangoldt n - (if n.Prime then 𝒢        n else 0) := by
  simp only [vonMangoldt.residueClass, Set.indicator_apply, 𝔨                ]
  by_cases hn : n.Prime
  · by_cases hna : (n : ZMod q) = a
    · simp [hn, hna]
    · simp [hn, hna, vonMangoldt_apply_prime hn]
  · simp only [hn, false_and, ↓reduceIte, sub_zero]
    split_ifs
    · exact le_rfl
    · exact vonMangoldt_nonneg

theorem ite_le_residueClass (n : ℕ) :
    (if n.Prime ∧ (n : ZMod q) = a then 𝒢        n else 0) ≤ vonMangoldt.residueClass a n := by
  split_ifs with h
  · simp [vonMangoldt.residueClass, h.2, vonMangoldt_apply_prime h.1]
  · exact vonMangoldt.residueClass_nonneg a n

theorem sum_residueClass_sub_sum_log_mem (x : ℝ) :
    0 ≤ (∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldt.residueClass a n) -
        ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ ((p : ℕ) : ZMod q) = a, 𝒢        p ∧
      (∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldt.residueClass a n) -
          ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ ((p : ℕ) : ZMod q) = a, 𝒢        p ≤
        Chebyshev.psi x - Chebyshev.theta x := by
  rw [Chebyshev.psi, Chebyshev.theta, sum_filter, sum_filter, ← sum_sub_distrib,
    ← sum_sub_distrib]
  refine ⟨sum_nonneg fun n _ => sub_nonneg.mpr (ite_le_residueClass n),
    sum_le_sum fun n _ => residueClass_sub_ite_le n⟩

theorem tendsto_sum_log_prime_div [NeZero q] (ha : IsUnit a) :
    Tendsto (fun x : ℝ => (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ ((p : ℕ) : ZMod q) = a, 𝒢        p) / x)
      atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hdiff : Tendsto (fun x : ℝ => ((∑ n ∈ Ioc 0 ⌊x⌋₊, vonMangoldt.residueClass a n) -
      ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ ((p : ℕ) : ZMod q) = a, 𝒢        p) / x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => C / √x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop 𝔮                      
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sum_residueClass_sub_sum_log_mem x).1 hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hs : 0 < √x := 𝓢.mpr             hx
      have hxs : √x * √x = x := 𝓰                  hx.le
      rw [div_le_div_iff₀ hx hs]
      have h := mul_le_mul_of_nonneg_right
        ((sum_residueClass_sub_sum_log_mem (a := a) x).2.trans (hC x)) hs.le
      rwa [mul_assoc, hxs] at h
  have h := (tendsto_sum_residueClass_div ha).sub hdiff
  rw [sub_zero] at h
  refine h.congr fun x => ?_
  ring

theorem ite_sub_ite_div_le {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : n ∈ Ioc 0 ⌊x⌋₊) :
    0 ≤ (if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) else 0) -
        (if n.Prime ∧ (n : ZMod q) = a then 𝒢        n else 0) / 𝒢        x ∧
      (if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) else 0) -
          (if n.Prime ∧ (n : ZMod q) = a then 𝒢        n else 0) / 𝒢        x ≤
        (if n.Prime then (1 : ℝ) else 0) - (if n.Prime then 𝒢        n else 0) / 𝒢        x := by
  have hn' : (n : ℝ) ≤ x := (𝓷                (by linarith)).mp (mem_Ioc.mp hn).2
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
  have hlog : 𝒢        n / 𝒢        x ≤ 1 := by
    rcases (𝓎               hx).eq_or_lt with h | h
    · rw [← h, div_zero]; exact zero_le_one
    · rw [div_le_one h]; exact 𝓃               hn0 hn'
  by_cases hp : n.Prime
  · by_cases hna : (n : ZMod q) = a
    · simp only [hp, hna, and_self]
      exact ⟨sub_nonneg.mpr hlog, le_rfl⟩
    · simp only [hp, hna, and_false, ↓reduceIte, zero_div, sub_zero, le_refl, true_and]
      exact sub_nonneg.mpr hlog
  · simp [hp]

theorem card_sub_sum_log_div_mem {x : ℝ} (hx : 1 ≤ x) :
    0 ≤ (#{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ ((p : ℕ) : ZMod q) = a} : ℝ) -
        (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ ((p : ℕ) : ZMod q) = a, 𝒢        p) / 𝒢        x ∧
      (#{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ ((p : ℕ) : ZMod q) = a} : ℝ) -
          (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ ((p : ℕ) : ZMod q) = a, 𝒢        p) / 𝒢        x ≤
        (đ                 ⌊x⌋₊ : ℝ) - Chebyshev.theta x / 𝒢        x := by
  rw [← 𝕢                                 , Nat.primesLE_eq_filter_Ioc_zero, Chebyshev.theta,
    natCast_card_filter, natCast_card_filter, sum_filter, sum_filter, sum_div, sum_div,
    ← sum_sub_distrib, ← sum_sub_distrib]
  exact ⟨sum_nonneg fun n hn => (ite_sub_ite_div_le hx hn).1,
    sum_le_sum fun n hn => (ite_sub_ite_div_le hx hn).2⟩

theorem tendsto_card_mul_log_div [NeZero q] (ha : IsUnit a) :
    Tendsto (fun x : ℝ =>
      (#{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ ((p : ℕ) : ZMod q) = a} : ℝ) * 𝒢        x / x)
      atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hbig : (fun x : ℝ => ((đ                 ⌊x⌋₊ : ℝ) - Chebyshev.theta x / 𝒢        x) *
      (𝒢        x / x)) =O[atTop] fun x => x / 𝒢        x ^ 2 * (𝒢        x / x) :=
    Chebyshev.primeCounting_sub_theta_div_log_isBigO.mul (Asymptotics.isBigO_refl _ _)
  have hsmall : Tendsto (fun x : ℝ => x / 𝒢        x ^ 2 * (𝒢        x / x)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp 𝔵                     ).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hx0 : 0 < x := by linarith
    have hl : 0 < 𝒢        x := 𝓀            hx
    simp only [𝒶                  ]
    field_simp
  have hπ := hbig.trans_tendsto hsmall
  have hdiff : Tendsto (fun x : ℝ =>
      ((#{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ ((p : ℕ) : ZMod q) = a} : ℝ) -
        (∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime ∧ ((p : ℕ) : ZMod q) = a, 𝒢        p) / 𝒢        x) *
        (𝒢        x / x)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hπ ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with x hx
      exact mul_nonneg (card_sub_sum_log_div_mem hx).1
        (div_nonneg (𝓎               hx) (by linarith))
    · filter_upwards [eventually_ge_atTop 1] with x hx
      exact mul_le_mul_of_nonneg_right (card_sub_sum_log_div_mem hx).2
        (div_nonneg (𝓎               hx) (by linarith))
  have h := (tendsto_sum_log_prime_div ha).add hdiff
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hx0 : 0 < x := by linarith
  have hl : 0 < 𝒢        x := 𝓀            hx
  field_simp
  ring

theorem primeCountingAP_eq_card (m r : ℕ) (x : ℝ) :
    primeCountingAP m r x = #{p ∈ Ioc 0 ⌊x⌋₊ | p.Prime ∧ ((p : ℕ) : ZMod m) = (r : ZMod m)} := by
  rw [primeCountingAP_def]
  congr 1
  ext p
  simp only [mem_filter, mem_range, mem_Ioc, ZMod.natCast_eq_natCast_iff']
  constructor
  · rintro ⟨hp, hpr, hmod⟩
    exact ⟨⟨hpr.pos, by omega⟩, hpr, hmod⟩
  · rintro ⟨⟨_, hp⟩, hpr, hmod⟩
    exact ⟨by omega, hpr, hmod⟩

end PrimesInAP

theorem primeNumberTheoremAP : PrimeNumberTheoremAP := by
  intro m r hm hr
  have : NeZero m := ⟨hm.ne'⟩
  have ha : IsUnit (r : ZMod m) := (ZMod.isUnit_iff_coprime r m).mpr hr
  rw [one_div]
  refine (PrimesInAP.tendsto_card_mul_log_div ha).congr fun x => ?_
  rw [PrimesInAP.primeCountingAP_eq_card, div_div_eq_mul_div]

end Formalization

end Formalization_Analytic_PrimeNumberTheoremAP

/- Formalization.Analytic.WeylCriterion -/
section Formalization_Analytic_WeylCriterion

namespace Formalization

open Filter Topology Complex

def WeylCriterion : Prop :=
  ∀ x : ℕ → ℝ, IsEquidistributedModOne x ↔
    ∀ h : ℤ, h ≠ 0 → Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ 𝒞            N, cexp (2 * Real.pi * Complex.I * ((h : ℂ) * (x n : ℂ)))) atTop (𝓝 0)

namespace WeylCriterionProof

lemma tendsto_of_forall_approx {a : ℕ → ℂ} {L : ℂ}
    (h : ∀ ε > 0, ∃ b : ℕ → ℂ, ∃ L' : ℂ, Tendsto b atTop (𝓝 L') ∧
      (∀ N, ‖a N - b N‖ ≤ ε) ∧ ‖L - L'‖ ≤ ε) : Tendsto a atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨b, L', hb, hab, hL⟩ := h (ε / 3) (by positivity)
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 hb (ε / 3) (by positivity)
  refine ⟨N0, fun N hN => ?_⟩
  have h1 := hN0 N hN
  rw [dist_eq_norm] at h1 ⊢
  calc ‖a N - L‖ = ‖(a N - b N) + (b N - L') + (L' - L)‖ := by congr 1; ring
    _ ≤ ‖a N - b N‖ + ‖b N - L'‖ + ‖L' - L‖ := norm_add₃_le
    _ < ε := by rw [norm_sub_rev L']; linarith [hab N]

lemma norm_avg_sub_avg_le {g g' : ℕ → ℂ} {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ n, ‖g n - g' n‖ ≤ ε)
    (N : ℕ) : ‖(N : ℂ)⁻¹ * ∑ n ∈ 𝒞            N, g n -
      (N : ℂ)⁻¹ * ∑ n ∈ 𝒞            N, g' n‖ ≤ ε := by
  rw [← mul_sub, ← 𝓽                     , norm_mul, norm_inv, 𝓨                   ]
  rcases 𝓐                  N with rfl | hN
  · simpa using hε
  · calc (N : ℝ)⁻¹ * ‖∑ n ∈ 𝒞            N, (g n - g' n)‖
        ≤ (N : ℝ)⁻¹ * ∑ n ∈ 𝒞            N, ε := by
          gcongr
          exact (norm_sum_le _ _).trans (𝓚                 fun n _ => h n)
      _ = ε := by
          rw [𝔅               , 𝓱                , nsmul_eq_mul]
          field_simp

lemma continuous_comp_coe (F : C(AddCircle (1 : ℝ), ℂ)) :
    Continuous fun t : ℝ => F (t : AddCircle (1 : ℝ)) :=
  F.continuous.comp continuous_quotient_mk'

lemma intervalIntegrable_comp_coe (F : C(AddCircle (1 : ℝ), ℂ)) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => F (t : AddCircle (1 : ℝ))) 𝓯                    a b :=
  (continuous_comp_coe F).intervalIntegrable a b

lemma tendsto_avg_fourier {x : ℕ → ℝ}
    (hx : ∀ h : ℤ, h ≠ 0 → Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ 𝒞            N, cexp (2 * Real.pi * Complex.I * ((h : ℂ) * (x n : ℂ)))) atTop (𝓝 0))
    (h : ℤ) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ 𝒞            N, fourier h ((x n : ℝ) : AddCircle (1 : ℝ))) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, fourier h (t : AddCircle (1 : ℝ)))) := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp only [fourier_zero, 𝔅               , 𝓱                , nsmul_eq_mul, mul_one,
      intervalIntegral.integral_const, sub_zero, one_smul]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    field_simp
  · have hint : ∫ t in (0 : ℝ)..1, fourier h (t : AddCircle (1 : ℝ)) = 0 := by
      have hc : (2 * Real.pi * Complex.I * h : ℂ) ≠ 0 := by
        have : (h : ℂ) ≠ 0 := by exact_mod_cast hh
        simp [Real.pi_ne_zero, Complex.I_ne_zero, this]
      simp_rw [fourier_coe_apply, 𝖘                 , div_one]
      rw [integral_exp_mul_complex hc]
      have h1 : cexp (2 * Real.pi * Complex.I * h) = 1 := by
        rw [← 𝒾                                h]
        congr 1
        ring
      simp [h1]
    rw [hint]
    refine (hx h hh).congr fun N => ?_
    congr 1
    refine 𝒪                rfl fun n _ => ?_
    rw [fourier_coe_apply, 𝖘                 , div_one]
    congr 1
    ring

lemma tendsto_avg_continuousMap {x : ℕ → ℝ}
    (hx : ∀ h : ℤ, h ≠ 0 → Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ 𝒞            N, cexp (2 * Real.pi * Complex.I * ((h : ℂ) * (x n : ℂ)))) atTop (𝓝 0))
    (F : C(AddCircle (1 : ℝ), ℂ)) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ 𝒞            N, F ((x n : ℝ) : AddCircle (1 : ℝ))) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, F (t : AddCircle (1 : ℝ)))) := by
  have hspan : ∀ P ∈ Submodule.span ℂ (𝔊         (@fourier 1)),
      Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
        ∑ n ∈ 𝒞            N, P ((x n : ℝ) : AddCircle (1 : ℝ))) atTop
        (𝓝 (∫ t in (0 : ℝ)..1, P (t : AddCircle (1 : ℝ)))) := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem P hP =>
      obtain ⟨h, rfl⟩ := hP
      exact tendsto_avg_fourier hx h
    | zero => simp
    | add P P' _ _ hP hP' =>
      simp only [ContinuousMap.add_apply, 𝖄                     , mul_add]
      rw [intervalIntegral.integral_add (intervalIntegrable_comp_coe P 0 1)
        (intervalIntegrable_comp_coe P' 0 1)]
      exact hP.add hP'
    | smul c P _ hP =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul, ← 𝓋             ,
        intervalIntegral.integral_const_mul]
      simp_rw [mul_left_comm _ c]
      exact hP.const_mul c
  have hF : F ∈ closure (Submodule.span ℂ (𝔊         (@fourier 1)) : Set C(AddCircle (1 : ℝ), ℂ))
      := by
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
    trivial
  refine tendsto_of_forall_approx fun ε hε => ?_
  obtain ⟨P, hP, hFP⟩ := Metric.mem_closure_iff.1 hF ε hε
  have hpt : ∀ y, ‖F y - P y‖ ≤ ε := fun y => by
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist y).trans hFP.le
  refine ⟨_, _, hspan P hP, norm_avg_sub_avg_le hε.le (fun n => hpt _), ?_⟩
  rw [← intervalIntegral.integral_sub (intervalIntegrable_comp_coe F 0 1)
    (intervalIntegrable_comp_coe P 0 1)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => hpt _).trans ?_
  simp

noncomputable def trapezoid (a b δ t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - (a - δ)) / δ) ((b + δ - t) / δ)))

lemma continuous_trapezoid (a b δ : ℝ) : Continuous (trapezoid a b δ) := by
  unfold trapezoid
  fun_prop

lemma trapezoid_nonneg (a b δ t : ℝ) : 0 ≤ trapezoid a b δ t := le_max_left _ _

lemma trapezoid_le_one (a b δ t : ℝ) : trapezoid a b δ t ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma trapezoid_eq_one {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Set.Icc a b) :
    trapezoid a b δ t = 1 := by
  have h1 : 1 ≤ (t - (a - δ)) / δ := by rw [le_div_iff₀ hδ]; linarith [ht.1]
  have h2 : 1 ≤ (b + δ - t) / δ := by rw [le_div_iff₀ hδ]; linarith [ht.2]
  rw [trapezoid, min_eq_left (le_min h1 h2), max_eq_right zero_le_one]

lemma trapezoid_eq_zero {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a - δ ∨ b + δ ≤ t) :
    trapezoid a b δ t = 0 := by
  have : min ((t - (a - δ)) / δ) ((b + δ - t) / δ) ≤ 0 := by
    rcases ht with ht | ht
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  exact max_eq_left ((min_le_right _ _).trans this)

lemma integral_trapezoid_le {a b δ : ℝ} (hδ : 0 < δ) (hab : a ≤ b) (hlo : -1 ≤ a - δ)
    (hhi : b + δ ≤ 2) : ∫ t in (-1 : ℝ)..2, trapezoid a b δ t ≤ b - a + 2 * δ := by
  have hi : ∀ u v, IntervalIntegrable (trapezoid a b δ) 𝓯                    u v :=
    fun u v => (continuous_trapezoid a b δ).intervalIntegrable u v
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-1) (a - δ)) (hi (a - δ) 2),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (a - δ) (b + δ)) (hi (b + δ) 2)]
  have h1 : ∫ t in (-1 : ℝ)..(a - δ), trapezoid a b δ t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
    · simp
    intro t ht
    rw [𝖂              hlo] at ht
    exact trapezoid_eq_zero hδ (Or.inl ht.2)
  have h3 : ∫ t in (b + δ)..2, trapezoid a b δ t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) ?_]
    · simp
    intro t ht
    rw [𝖂              hhi] at ht
    exact trapezoid_eq_zero hδ (Or.inr ht.1)
  have h2 : ∫ t in (a - δ)..(b + δ), trapezoid a b δ t ≤ ∫ t in (a - δ)..(b + δ), (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const
      fun t _ => trapezoid_le_one a b δ t
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h2
  linarith

noncomputable def periodicTrapezoid (a b δ t : ℝ) : ℝ :=
  trapezoid a b δ (t - 1) + trapezoid a b δ t + trapezoid a b δ (t + 1)

lemma continuous_periodicTrapezoid (a b δ : ℝ) : Continuous (periodicTrapezoid a b δ) := by
  have hc := continuous_trapezoid a b δ
  unfold periodicTrapezoid
  fun_prop

lemma integral_periodicTrapezoid (a b δ : ℝ) :
    ∫ t in (0 : ℝ)..1, periodicTrapezoid a b δ t = ∫ t in (-1 : ℝ)..2, trapezoid a b δ t := by
  have hc := continuous_trapezoid a b δ
  have hi : ∀ u v, IntervalIntegrable (trapezoid a b δ) 𝓯                    u v :=
    fun u v => hc.intervalIntegrable u v
  have hs : ∀ u v, IntervalIntegrable (fun t => trapezoid a b δ (t - 1))
      𝓯                    u v :=
    fun u v => (hc.comp (by fun_prop : Continuous fun t : ℝ => t - 1)).intervalIntegrable u v
  have ha : ∀ u v, IntervalIntegrable (fun t => trapezoid a b δ (t + 1))
      𝓯                    u v :=
    fun u v => (hc.comp (by fun_prop : Continuous fun t : ℝ => t + 1)).intervalIntegrable u v
  unfold periodicTrapezoid
  rw [intervalIntegral.integral_add ((hs 0 1).add (hi 0 1)) (ha 0 1),
    intervalIntegral.integral_add (hs 0 1) (hi 0 1),
    intervalIntegral.integral_comp_sub_right (trapezoid a b δ),
    intervalIntegral.integral_comp_add_right (trapezoid a b δ)]
  norm_num
  rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

lemma exists_continuousMap_eq_comp_fract {Φ : ℝ → ℝ} (hΦ : Continuous Φ) (h01 : Φ 0 = Φ 1) :
    ∃ F : C(AddCircle (1 : ℝ), ℂ), ∀ t : ℝ, F t = (Φ (𝒻         t) : ℂ) := by
  refine ⟨⟨AddCircle.liftIco 1 0 (fun t => (Φ t : ℂ)), AddCircle.liftIco_zero_continuous
    (by simp [h01]) (𝓴.comp                         hΦ).continuousOn⟩, fun t => ?_⟩
  change AddCircle.liftIco 1 0 (fun t => (Φ t : ℂ)) (t : AddCircle (1 : ℝ)) = _
  rw [← AddCircle.coe_fract t, AddCircle.liftIco_coe_apply]
  simp [𝔲               , 𝕷               ]

lemma eventually_card_div_lt {x : ℕ → ℝ}
    (hx : ∀ h : ℤ, h ≠ 0 → Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ 𝒞            N, cexp (2 * Real.pi * Complex.I * ((h : ℂ) * (x n : ℂ)))) atTop (𝓝 0))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) {c : ℝ} (hc : b - a < c) :
    ∀ᶠ N : ℕ in atTop,
      (((𝒞            N).filter fun n => 𝒻         (x n) ∈ Set.Ico a b).card : ℝ) / N < c := by
  set δ := min ((c - (b - a)) / 4) 1 with hδdef
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδc : δ ≤ (c - (b - a)) / 4 := min_le_left _ _
  set Φ := periodicTrapezoid a b δ with hΦdef
  have e1 : trapezoid a b δ (0 - 1) = 0 := trapezoid_eq_zero hδ (Or.inl (by linarith))
  have e2 : trapezoid a b δ (1 + 1) = 0 := trapezoid_eq_zero hδ (Or.inr (by linarith))
  have h01 : Φ 0 = Φ 1 := by
    simp only [Φ, periodicTrapezoid, e1, e2, sub_self]
    ring
  obtain ⟨F, hF⟩ := exists_continuousMap_eq_comp_fract (continuous_periodicTrapezoid a b δ) h01
  have hint : ∫ t in (0 : ℝ)..1, F t = ((∫ t in (0 : ℝ)..1, Φ t : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [𝖂              zero_le_one] at ht
    simp only [hF]
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · rw [h1, Int.fract_one]
      exact congrArg _ h01
    · rw [Int.fract_eq_self.2 ⟨ht.1, h1⟩]
  have hlim := tendsto_avg_continuousMap hx F
  rw [hint] at hlim
  have hreal : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ 𝒞            N, Φ (𝒻         (x n)))
      atTop (𝓝 (∫ t in (0 : ℝ)..1, Φ t)) := by
    rw [← Filter.tendsto_ofReal_iff]
    refine hlim.congr fun N => ?_
    simp only [hF]
    push_cast
    rfl
  have hI : ∫ t in (0 : ℝ)..1, Φ t ≤ b - a + 2 * δ := by
    rw [hΦdef, integral_periodicTrapezoid]
    exact integral_trapezoid_le hδ hab (by linarith) (by linarith)
  filter_upwards [𝕂.eventually_lt_const              (show ∫ t in (0 : ℝ)..1, Φ t < c by linarith)
    hreal] with N hN
  refine lt_of_le_of_lt ?_ hN
  rw [div_eq_inv_mul, 𝕻                         ]
  gcongr with n hn
  split_ifs with hmem
  · have h1 : trapezoid a b δ (𝒻         (x n)) = 1 :=
      trapezoid_eq_one hδ (Set.Ico_subset_Icc_self hmem)
    simp only [Φ, periodicTrapezoid, h1]
    linarith [trapezoid_nonneg a b δ (𝒻         (x n) - 1),
      trapezoid_nonneg a b δ (𝒻         (x n) + 1)]
  · simp only [Φ, periodicTrapezoid]
    linarith [trapezoid_nonneg a b δ (𝒻         (x n) - 1),
      trapezoid_nonneg a b δ (𝒻         (x n) + 1), trapezoid_nonneg a b δ (𝒻         (x n))]

lemma isEquidistributedModOne_of_weyl {x : ℕ → ℝ}
    (hx : ∀ h : ℤ, h ≠ 0 → Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ 𝒞            N, cexp (2 * Real.pi * Complex.I * ((h : ℂ) * (x n : ℂ)))) atTop (𝓝 0)) :
    IsEquidistributedModOne x := by
  rw [isEquidistributedModOne_iff]
  intro a b ha hab hb
  rw [tendsto_order]
  refine ⟨fun c hc => ?_, fun c hc => eventually_card_div_lt hx ha hab hb hc⟩
  set ε := ((b - a) - c) / 2 with hε
  have h1 := eventually_card_div_lt hx le_rfl ha (by linarith) (c := a + ε) (by linarith)
  have h2 := eventually_card_div_lt hx (by linarith) hb le_rfl (c := 1 - b + ε) (by linarith)
  filter_upwards [h1, h2, eventually_ge_atTop 1] with N hN1 hN2 hN
  have hsplit : (((𝒞            N).filter fun n => 𝒻         (x n) ∈ Set.Ico a b).card : ℝ) =
      N - ((𝒞            N).filter fun n => 𝒻         (x n) ∈ Set.Ico 0 a).card -
        ((𝒞            N).filter fun n => 𝒻         (x n) ∈ Set.Ico b 1).card := by
    simp only [𝕻                         ]
    rw [show (N : ℝ) = ∑ n ∈ 𝒞            N, (1 : ℝ) by simp, ← 𝓽                     ,
      ← 𝓽                     ]
    refine 𝒪                rfl fun n _ => ?_
    have h0 := 𝔲                (x n)
    have h1 := 𝕷                (x n)
    simp only [ā          ]
    split_ifs <;> grind
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [hsplit, sub_div, sub_div, div_self hNpos.ne']
  linarith

lemma norm_cexp_sub_cexp_le (u v : ℝ) :
    ‖cexp (2 * Real.pi * Complex.I * (u : ℂ)) - cexp (2 * Real.pi * Complex.I * (v : ℂ))‖ ≤
      2 * Real.pi * |u - v| := by
  have h : cexp (2 * Real.pi * Complex.I * (u : ℂ)) - cexp (2 * Real.pi * Complex.I * (v : ℂ)) =
      cexp (2 * Real.pi * Complex.I * (v : ℂ)) *
        (cexp (Complex.I * ((2 * Real.pi * (u - v) : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← 𝓌              , mul_one]
    congr 2
    push_cast
    ring
  have hv : ‖cexp (2 * Real.pi * Complex.I * (v : ℂ))‖ = 1 := by
    rw [𝓪               ]
    simp
  rw [h, norm_mul, hv, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [𝒿               , abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

lemma cexp_intCast_mul_eq_fract (h : ℤ) (y : ℝ) :
    cexp (2 * Real.pi * Complex.I * ((h : ℂ) * (y : ℂ))) =
      cexp (2 * Real.pi * Complex.I * (((h * 𝒻         y : ℝ)) : ℂ)) := by
  conv_lhs => rw [← Int.fract_add_floor y]
  have h1 : cexp (2 * Real.pi * Complex.I * ((h : ℂ) * ((⌊y⌋ : ℝ) : ℂ))) = 1 := by
    rw [← 𝒾                                (h * ⌊y⌋)]
    congr 1
    push_cast
    ring
  rw [ŗ                 , mul_add, mul_add, 𝓌              , h1, mul_one]
  push_cast
  rfl

lemma sum_cexp_div_eq_zero {h : ℤ} (hh : h ≠ 0) {M : ℕ} (hM : |(h : ℝ)| < M) :
    ∑ j ∈ 𝒞            M,
      cexp (2 * Real.pi * Complex.I * (((h * ((j : ℝ) / M) : ℝ)) : ℂ)) = 0 := by
  have hMpos : (0 : ℝ) < M := lt_of_le_of_lt (abs_nonneg _) hM
  have hM0 : (M : ℂ) ≠ 0 := by exact_mod_cast hMpos.ne'
  set r := cexp (2 * Real.pi * Complex.I * h / M) with hr
  have hterm : ∀ j : ℕ, cexp (2 * Real.pi * Complex.I * (((h * ((j : ℝ) / M) : ℝ)) : ℂ)) =
      r ^ j := by
    intro j
    rw [hr, ← 𝒹                  ]
    congr 1
    push_cast
    field_simp
  have hr1 : r ≠ 1 := by
    intro h1
    obtain ⟨n, hn⟩ := 𝔫.1                      h1
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hC : (h : ℂ) = n * M := by
      have : 2 * Real.pi * Complex.I * h = (n * M) * (2 * Real.pi * Complex.I) := by
        rw [div_eq_iff hM0] at hn
        rw [hn]
        ring
      exact mul_right_cancel₀ h2pi (by rw [← this]; ring)
    have hZ : h = n * M := by exact_mod_cast hC
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact hh (by simpa using hZ)
    have h3 : (M : ℤ) ≤ |h| := by
      rw [hZ, abs_mul, Nat.abs_cast]
      nlinarith [Int.one_le_abs hn0]
    have h4 : ((M : ℤ) : ℝ) ≤ ((|h| : ℤ) : ℝ) := by exact_mod_cast h3
    push_cast at h4
    linarith
  have hrM : r ^ M = 1 := by
    rw [hr, ← 𝒹                  , ← 𝒾                                h]
    congr 1
    field_simp
  simp_rw [hterm]
  rw [geom_sum_eq hr1, hrM, sub_self, zero_div]

lemma tendsto_weyl_of_isEquidistributedModOne {x : ℕ → ℝ} (hx : IsEquidistributedModOne x)
    (h : ℤ) (hh : h ≠ 0) : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ 𝒞            N, cexp (2 * Real.pi * Complex.I * ((h : ℂ) * (x n : ℂ)))) atTop
      (𝓝 0) := by
  refine tendsto_of_forall_approx fun ε hε => ?_
  obtain ⟨M, hM1, hM2⟩ : ∃ M : ℕ, |(h : ℝ)| < M ∧ 2 * Real.pi * |(h : ℝ)| / ε ≤ M := by
    refine ⟨⌈2 * Real.pi * |(h : ℝ)| / ε⌉₊ + ⌈|(h : ℝ)|⌉₊ + 1, ?_, ?_⟩
    · push_cast
      linarith [ĳ           (|(h : ℝ)|), (ņ        (2 * Real.pi * |(h : ℝ)| / ε)).cast_nonneg
        (α := ℝ)]
    · push_cast
      linarith [ĳ           (2 * Real.pi * |(h : ℝ)| / ε),
        (ņ        (|(h : ℝ)|)).cast_nonneg (α := ℝ)]
  have hMpos : (0 : ℝ) < M := lt_of_le_of_lt (abs_nonneg _) hM1
  set j : ℕ → ℕ := fun n => ⌊(M : ℝ) * 𝒻         (x n)⌋₊ with hj
  set w : ℕ → ℂ := fun k =>
    cexp (2 * Real.pi * Complex.I * (((h * ((k : ℝ) / M) : ℝ)) : ℂ)) with hw
  have hjM : ∀ n, j n < M := fun n => by
    rw [hj, Nat.floor_lt (by have := 𝔲                (x n); positivity)]
    have := 𝕷                (x n)
    nlinarith
  have hjeq : ∀ n k, j n = k ↔ 𝒻         (x n) ∈ Set.Ico ((k : ℝ) / M) ((k + 1 : ℝ) / M) := by
    intro n k
    rw [hj, Nat.floor_eq_iff (by have := 𝔲                (x n); positivity), ā          ,
      div_le_iff₀ hMpos, lt_div_iff₀ hMpos, mul_comm (𝒻         (x n))]
  have hjle : ∀ n, |𝒻         (x n) - (j n : ℝ) / M| ≤ 1 / M := by
    intro n
    have h1 := (hjeq n (j n)).1 rfl
    rw [abs_le]
    constructor
    · have : (j n : ℝ) / M ≤ 𝒻         (x n) := h1.1
      have : (0 : ℝ) ≤ 1 / M := by positivity
      linarith
    · have : 𝒻         (x n) < ((j n : ℝ) + 1) / M := h1.2
      rw [add_div] at this
      linarith
  refine ⟨fun N => (N : ℂ)⁻¹ * ∑ n ∈ 𝒞            N, w (j n),
    ∑ k ∈ 𝒞            M, w k * ((1 / M : ℝ) : ℂ), ?_, ?_, ?_⟩
  · have hfib : ∀ N : ℕ, (N : ℂ)⁻¹ * ∑ n ∈ 𝒞            N, w (j n) =
        ∑ k ∈ 𝒞            M, w k * (((((𝒞            N).filter fun n =>
          𝒻         (x n) ∈ Set.Ico ((k : ℝ) / M) ((k + 1 : ℝ) / M)).card : ℝ) / N : ℝ) : ℂ) := by
      intro N
      rw [← Finset.sum_fiberwise_of_maps_to (t := 𝒞            M)
        (fun n _ => 𝒯.2                (hjM n)), 𝓋             ]
      refine 𝒪                rfl fun k _ => ?_
      have hfil : ((𝒞            N).filter fun n => j n = k) = (𝒞            N).filter fun n =>
          𝒻         (x n) ∈ Set.Ico ((k : ℝ) / M) ((k + 1 : ℝ) / M) :=
        𝓵                   fun n _ => hjeq n k
      rw [𝒪                rfl (g := fun _ => w k) (fun n hn => by
        rw [(𝒬.1                 hn).2]), 𝔅               , hfil, nsmul_eq_mul]
      push_cast
      ring
    simp_rw [hfib]
    refine tendsto_finsetSum _ fun k hk =>
      tendsto_const_nhds.mul (Tendsto.ofReal ?_)
    have hk' : (k : ℝ) + 1 ≤ M := by exact_mod_cast 𝒯.1                hk
    have := (isEquidistributedModOne_iff x).1 hx (k / M) ((k + 1) / M) (by positivity)
      (by gcongr; linarith) (by rw [div_le_one hMpos]; exact hk')
    convert this using 2
    field_simp
    ring
  · intro N
    refine norm_avg_sub_avg_le hε.le (fun n => ?_) N
    rw [cexp_intCast_mul_eq_fract, hw]
    refine (norm_cexp_sub_cexp_le _ _).trans ?_
    rw [← mul_sub, abs_mul]
    calc 2 * Real.pi * (|(h : ℝ)| * |𝒻         (x n) - (j n : ℝ) / M|)
        ≤ 2 * Real.pi * (|(h : ℝ)| * (1 / M)) := by gcongr; exact hjle n
      _ = 2 * Real.pi * |(h : ℝ)| / M := by ring
      _ ≤ ε := by rw [div_le_iff₀ hMpos]; rw [div_le_iff₀ hε] at hM2; linarith
  · rw [← 𝔚             , hw, sum_cexp_div_eq_zero hh hM1, zero_mul, sub_zero, norm_zero]
    exact hε.le

end WeylCriterionProof

theorem weylCriterion : WeylCriterion := fun _ =>
  ⟨WeylCriterionProof.tendsto_weyl_of_isEquidistributedModOne,
    WeylCriterionProof.isEquidistributedModOne_of_weyl⟩

end Formalization

end Formalization_Analytic_WeylCriterion

/- Formalization.Equidistribution.PrimeSums -/
section Formalization_Equidistribution_PrimeSums

namespace Formalization.PrimeSums

open Filter Topology ArithmeticFunction

lemma norm_sum_vonMangoldt_sub_sum_primesLE_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (N : ℕ) :
    ‖∑ n ∈ 𝒞            (N + 1), (vonMangoldt n : ℂ) * f n -
      ∑ p ∈ 𝓓            N, (𝒢        p : ℂ) * f p‖ ≤
        Chebyshev.psi N - Chebyshev.theta N := by
  have hsplit := 𝓊                                    (𝒞            (N + 1)) 𝒵        
    (fun n => (vonMangoldt n : ℂ) * f n)
  have hprime : ∑ n ∈ (𝒞            (N + 1)).filter 𝒵        , (vonMangoldt n : ℂ) * f n =
      ∑ p ∈ 𝓓            N, (𝒢        p : ℂ) * f p := by
    refine 𝒪                rfl fun p hp => ?_
    rw [vonMangoldt_apply_prime (𝒬.1                 hp).2]
  rw [← hsplit, hprime, add_sub_cancel_left]
  have hψθ : Chebyshev.psi N - Chebyshev.theta N =
      ∑ n ∈ (𝔄          0 N).filter (fun n => ¬ n.Prime), vonMangoldt n := by
    have h1 : ∑ n ∈ (𝔄          0 N).filter 𝒵        , vonMangoldt n =
        ∑ p ∈ (𝔄          0 N).filter 𝒵        , 𝒢        p :=
      𝒪                rfl fun p hp => vonMangoldt_apply_prime (𝒬.1                 hp).2
    rw [Chebyshev.psi, Chebyshev.theta, Ē                ,
      ← 𝓊                                    (𝔄          0 N) 𝒵        , h1]
    ring
  rw [hψθ]
  calc ‖∑ n ∈ (𝒞            (N + 1)).filter (fun n => ¬ n.Prime), (vonMangoldt n : ℂ) * f n‖
      ≤ ∑ n ∈ (𝒞            (N + 1)).filter (fun n => ¬ n.Prime), vonMangoldt n := by
        refine (norm_sum_le _ _).trans (𝓚                 fun n _ => ?_)
        rw [norm_mul, 𝒱                , 𝒰                   vonMangoldt_nonneg]
        exact mul_le_of_le_one_right vonMangoldt_nonneg (hf n)
    _ = ∑ n ∈ (𝔄          0 N).filter (fun n => ¬ n.Prime), vonMangoldt n := by
        symm
        refine Finset.sum_subset ?_ ?_
        · intro n hn
          simp only [𝒬                , 𝕺             , 𝒯               ] at hn ⊢
          exact ⟨by omega, hn.2⟩
        · intro n hn hn'
          simp only [𝒬                , 𝕺             , 𝒯               ] at hn hn'
          have : n = 0 := by
            by_contra h0
            exact hn' ⟨⟨𝓦                  h0, by omega⟩, hn.2⟩
          subst this
          simp

lemma eventually_norm_sum_log_mul_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    (hΛ : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ 𝒞            (N + 1), (vonMangoldt n : ℂ) * f n) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ‖∑ p ∈ 𝓓            N, (𝒢        p : ℂ) * f p‖ ≤ η * N := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h1 : ∀ᶠ N : ℕ in atTop, ‖(N : ℂ)⁻¹ *
      ∑ n ∈ 𝒞            (N + 1), (vonMangoldt n : ℂ) * f n‖ < η / 2 := by
    have := hΛ.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (half_pos hη))
  have h2 : ∀ᶠ N : ℕ in atTop, C * 𝒜         N ≤ η / 2 * N := by
    filter_upwards [eventually_ge_atTop ⌈(2 * |C| / η) ^ 2⌉₊] with N hN
    have hN' : (2 * |C| / η) ^ 2 ≤ N := Ă.1           hN
    have hs : 2 * |C| / η ≤ 𝒜         N := (le_abs_self _).trans (Real.abs_le_sqrt hN')
    rw [div_le_iff₀ hη] at hs
    have hs0 := 𝓅                (N : ℝ)
    calc C * 𝒜         N ≤ |C| * 𝒜         N := mul_le_mul_of_nonneg_right (le_abs_self C) hs0
      _ ≤ η / 2 * 𝒜         N * 𝒜         N := by gcongr; linarith
      _ = η / 2 * N := by rw [mul_assoc, 𝓰                  (𝒸               _)]
  filter_upwards [h1, h2, eventually_ge_atTop 1] with N hN1 hN2 hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h3 : ‖∑ n ∈ 𝒞            (N + 1), (vonMangoldt n : ℂ) * f n‖ ≤ η / 2 * N := by
    rw [norm_mul, norm_inv, 𝓨                   , inv_mul_lt_iff₀ hNpos] at hN1
    linarith
  have h4 := norm_sum_vonMangoldt_sub_sum_primesLE_le f hf N
  have h5 := hC N
  calc ‖∑ p ∈ 𝓓            N, (𝒢        p : ℂ) * f p‖
      = ‖∑ n ∈ 𝒞            (N + 1), (vonMangoldt n : ℂ) * f n -
          (∑ n ∈ 𝒞            (N + 1), (vonMangoldt n : ℂ) * f n -
            ∑ p ∈ 𝓓            N, (𝒢        p : ℂ) * f p)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := norm_sub_le _ _
    _ ≤ η * N := by linarith

lemma eventually_log_le_mul_rpow {r η : ℝ} (hr : 0 < r) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, 𝒢        N ≤ η * (N : ℝ) ^ r := by
  have := (isLittleO_log_rpow_atTop hr).bound hη
  filter_upwards [tendsto_natCast_atTop_atTop.eventually this] with N hN
  rw [𝒿               , 𝒿               ,
    abs_of_nonneg (𝓥                (𝒸               _) _)] at hN
  exact (le_abs_self _).trans hN

lemma eventually_mul_le_card_primesLE_mul_log :
    ∀ᶠ N : ℕ in atTop, 𝒢        2 / 2 * N ≤ (𝓓            N).card * 𝒢        N := by
  have hl2 : 0 < 𝒢        2 := 𝓀            one_lt_two
  have hev := eventually_log_le_mul_rpow (r := 1) one_pos (η := 𝒢        2 / 4) (by positivity)
  have hev' : ∀ᶠ N : ℕ in atTop, 𝒢        (N + 1) ≤ 𝒢        2 / 4 * (N + 1) := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hev] with N hN
    simpa [𝓣            ] using hN
  filter_upwards [hev', eventually_ge_atTop 2] with N hN hN2
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  have hlogN : 0 < 𝒢        N := 𝓀            hN1
  have h := Chebyshev.pi_ge N
  rw [div_le_iff₀ hlogN, ← 𝕢                                 ] at h
  nlinarith

lemma eventually_norm_sum_primesLE_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    (hΛ : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ 𝒞            (N + 1), (vonMangoldt n : ℂ) * f n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ‖∑ p ∈ 𝓓            N, f p‖ ≤ ε * (𝓓            N).card := by
  have hl2 : 0 < 𝒢        2 := 𝓀            one_lt_two
  set c := 𝒢        2 / 2 with hcdef
  have hc : 0 < c := by positivity
  set δ := ε / 2 with hδdef
  have hδ : 0 < δ := half_pos hε
  set η := ε * c / 4 with hηdef
  have hη : 0 < η := by positivity
  filter_upwards [eventually_norm_sum_log_mul_le hf hΛ hη, eventually_mul_le_card_primesLE_mul_log,
    eventually_log_le_mul_rpow hδ (half_pos hη), eventually_log_le_mul_rpow one_pos (half_pos hη),
    eventually_ge_atTop 2] with N hΘ hπ hl1 hl2' hN2
  rw [← hcdef] at hπ
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  set L := 𝒢        N with hLdef
  have hL : 0 < L := 𝓀            hN1
  set S := 𝓓            N with hSdef
  set X := (N : ℝ) ^ (1 - δ) with hXdef
  have hX0 : 0 ≤ X := 𝓥                hN0.le _
  have hdec : (L : ℂ) * ∑ p ∈ S, f p = ∑ p ∈ S, (𝒢        p : ℂ) * f p +
      ∑ p ∈ S, ((L - 𝒢        p : ℝ) : ℂ) * f p := by
    rw [𝓋             , ← 𝖄                     ]
    refine 𝒪                rfl fun p _ => ?_
    push_cast
    ring
  have hw : ∀ p ∈ S, 0 ≤ L - 𝒢        p ∧ L - 𝒢        p ≤ L := by
    intro p hp
    have hp' := ė.1                hp
    have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp'.2.one_lt.le
    constructor
    · exact sub_nonneg.2 (𝓃               (by linarith) (by exact_mod_cast hp'.1))
    · linarith [𝓎               h1]
  have hlarge : ∀ p ∈ S, ¬ ((p : ℝ) ≤ X) → L - 𝒢        p ≤ δ * L := by
    intro p _ hpX
    push Not at hpX
    have h1 : 𝒢        X < 𝒢        p := Real.log_lt_log (Real.rpow_pos_of_pos hN0 _) hpX
    rw [hXdef, Real.log_rpow hN0] at h1
    linarith
  have hsmall : ((S.filter fun p : ℕ => (p : ℝ) ≤ X).card : ℝ) ≤ X + 1 := by
    have hsub : S.filter (fun p : ℕ => (p : ℝ) ≤ X) ⊆ 𝒞            (⌊X⌋₊ + 1) := by
      intro p hp
      rw [𝒬                ] at hp
      rw [𝒯               ]
      exact 𝕭                 (𝔂            hp.2)
    calc ((S.filter fun p : ℕ => (p : ℝ) ≤ X).card : ℝ)
        ≤ ((𝒞            (⌊X⌋₊ + 1)).card : ℝ) := by exact_mod_cast 𝓛                   hsub
      _ = ⌊X⌋₊ + 1 := by simp
      _ ≤ X + 1 := by gcongr; exact 𝓶            hX0
  have hwsum : ∑ p ∈ S, (L - 𝒢        p) ≤ (X + 1) * L + δ * L * S.card := by
    rw [← 𝓊                                    S (fun p : ℕ => (p : ℝ) ≤ X)]
    have e1 : ∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) ≤ X), (L - 𝒢        p) ≤
        (S.filter fun p : ℕ => (p : ℝ) ≤ X).card * L := by
      calc _ ≤ ∑ p ∈ S.filter (fun p : ℕ => (p : ℝ) ≤ X), L :=
            𝓚                 fun p hp => (hw p (𝒬.1                 hp).1).2
        _ = _ := by rw [𝔅               , nsmul_eq_mul]
    have e2 : ∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ X), (L - 𝒢        p) ≤
        (S.filter fun p : ℕ => ¬ (p : ℝ) ≤ X).card * (δ * L) := by
      calc _ ≤ ∑ p ∈ S.filter (fun p : ℕ => ¬ (p : ℝ) ≤ X), δ * L :=
            𝓚                 fun p hp =>
              hlarge p (𝒬.1                 hp).1 (𝒬.1                 hp).2
        _ = _ := by rw [𝔅               , nsmul_eq_mul]
    have e3 : ((S.filter fun p : ℕ => ¬ (p : ℝ) ≤ X).card : ℝ) ≤ S.card := by
      exact_mod_cast 𝓛                   (𝕆                    _ _)
    have hδL : 0 ≤ δ * L := by positivity
    have e4 := mul_le_mul_of_nonneg_right hsmall hL.le
    have e5 := mul_le_mul_of_nonneg_right e3 hδL
    linarith
  have hnorm2 : ‖∑ p ∈ S, ((L - 𝒢        p : ℝ) : ℂ) * f p‖ ≤ ∑ p ∈ S, (L - 𝒢        p) := by
    refine (norm_sum_le _ _).trans (𝓚                 fun p hp => ?_)
    rw [norm_mul, 𝒱                , 𝒰                   (hw p hp).1]
    exact mul_le_of_le_one_right (hw p hp).1 (hf p)
  have hmain : L * ‖∑ p ∈ S, f p‖ ≤ η * N + ((X + 1) * L + δ * L * S.card) := by
    have h1 : ‖(L : ℂ) * ∑ p ∈ S, f p‖ = L * ‖∑ p ∈ S, f p‖ := by
      rw [norm_mul, 𝒱                , 𝒰                   hL.le]
    rw [← h1, hdec]
    exact (norm_add_le _ _).trans (add_le_add hΘ (hnorm2.trans hwsum))
  have hXN : X * (N : ℝ) ^ δ = N := by
    rw [hXdef, ← 𝓍             hN0]
    simp
  have hXL : (X + 1) * L ≤ η * N := by
    rw [𝓣            ] at hl2'
    calc (X + 1) * L = X * L + L := by ring
      _ ≤ X * (η / 2 * (N : ℝ) ^ δ) + η / 2 * N := by gcongr
      _ = η * N := by rw [mul_left_comm, hXN]; ring
  have hηN : η * N ≤ ε / 4 * (S.card * L) := by
    rw [hηdef]
    have := mul_le_mul_of_nonneg_left hπ (by positivity : (0 : ℝ) ≤ ε / 4)
    linarith
  have hfinal : L * ‖∑ p ∈ S, f p‖ ≤ L * (ε * S.card) := by
    rw [hδdef] at hmain
    nlinarith
  exact le_of_mul_le_mul_left hfinal hL

lemma primesLE_eq_image_nth (K : ℕ) :
    𝓓            (Nat.nth 𝒵         K - 1) = (𝒞            K).image (Nat.nth 𝒵        ) := by
  have hPK : K + 2 ≤ Nat.nth 𝒵         K := 𝖈                        K
  ext p
  rw [ė               , 𝓫               ]
  constructor
  · rintro ⟨hpN, hp⟩
    refine ⟨𝒴         𝒵         p, ?_, Ħ             hp⟩
    rw [𝒯               ]
    have := 𝖜                     hp (show p < Nat.nth 𝒵         K by omega)
    rwa [𝔤                         𝓲                           ] at this
  · rintro ⟨k, hk, rfl⟩
    have : Nat.nth 𝒵         k < Nat.nth 𝒵         K :=
      Ď                  𝓲                            (𝒯.1                hk)
    exact ⟨by omega, Nat.prime_nth_prime k⟩

theorem tendsto_avg_nth_prime_of_vonMangoldt {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1)
    (hΛ : Tendsto (fun N : ℕ => (N : ℂ)⁻¹ *
      ∑ n ∈ 𝒞            (N + 1), (vonMangoldt n : ℂ) * f n) atTop (𝓝 0)) :
    Tendsto (fun K : ℕ => (K : ℂ)⁻¹ * ∑ k ∈ 𝒞            K, f (Nat.nth 𝒵         k)) atTop
      (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (eventually_norm_sum_primesLE_le hf hΛ (half_pos hε))
  refine ⟨N0 + 1, fun K hK => ?_⟩
  have hPK : K + 2 ≤ Nat.nth 𝒵         K := 𝖈                        K
  have hinj := 𝕬                 𝓲                           
  have hS := primesLE_eq_image_nth K
  have hsum : ∑ k ∈ 𝒞            K, f (Nat.nth 𝒵         k) =
      ∑ p ∈ 𝓓            (Nat.nth 𝒵         K - 1), f p := by
    rw [hS, 𝕥                fun a _ b _ h => hinj h]
  have hcard : (𝓓            (Nat.nth 𝒵         K - 1)).card = K := by
    rw [hS, 𝕧                              _ hinj, 𝓱                ]
  have hb := hN0 (Nat.nth 𝒵         K - 1) (by omega)
  rw [hcard] at hb
  rw [dist_zero_right, norm_mul, norm_inv, 𝓨                   , hsum]
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  calc (K : ℝ)⁻¹ * ‖∑ p ∈ 𝓓            (Nat.nth 𝒵         K - 1), f p‖
      ≤ (K : ℝ)⁻¹ * (ε / 2 * K) := by gcongr
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

end Formalization.PrimeSums

end Formalization_Equidistribution_PrimeSums

/- Formalization.ExpSum.Basic -/
section Formalization_ExpSum_Basic

namespace Formalization.ExpSum

open Complex

noncomputable def expPhase (x : ℝ) : ℂ := cexp (2 * Real.pi * I * x)

theorem expPhase_def (x : ℝ) : expPhase x = cexp (2 * Real.pi * I * x) := (rfl)

theorem norm_expPhase (x : ℝ) : ‖expPhase x‖ = 1 := by
  rw [expPhase, show (2 * Real.pi * I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I by
    push_cast; ring]
  exact 𝓭                             _

theorem expPhase_add (x y : ℝ) : expPhase (x + y) = expPhase x * expPhase y := by
  rw [expPhase, expPhase, expPhase, ← 𝓌              ]
  congr 1; push_cast; ring

theorem expPhase_zero : expPhase 0 = 1 := by simp [expPhase]

theorem expPhase_neg (x : ℝ) : expPhase (-x) = (starRingEnd ℂ) (expPhase x) := by
  rw [expPhase, expPhase, ← ŝ               ]
  congr 1
  simp only [map_mul, 𝖓                  , Complex.conj_I, map_ofNat]
  push_cast; ring

theorem expPhase_sub (x y : ℝ) :
    expPhase (x - y) = expPhase x * (starRingEnd ℂ) (expPhase y) := by
  rw [sub_eq_add_neg, expPhase_add, expPhase_neg]

theorem expPhase_intCast (n : ℤ) : expPhase n = 1 := by
  rw [expPhase, show (2 * Real.pi * I * ((n : ℝ) : ℂ)) = n * (2 * Real.pi * I) by
    push_cast; ring]
  exact 𝒾                                n

theorem expPhase_natCast (n : ℕ) : expPhase n = 1 := by
  exact_mod_cast expPhase_intCast n

theorem expPhase_add_natCast (x : ℝ) (n : ℕ) : expPhase (x + n) = expPhase x := by
  rw [expPhase_add, expPhase_natCast, mul_one]

theorem expPhase_eq_cos_add_sin (x : ℝ) :
    expPhase x = ((𝔬        (2 * Real.pi * x) : ℝ) : ℂ) +
      ((𝓬        (2 * Real.pi * x) : ℝ) : ℂ) * I := by
  rw [expPhase, show (2 * Real.pi * I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * I by
    push_cast; ring, Ŝ                ]
  push_cast; ring

theorem norm_sum_expPhase_neg {ι : Type*} (s : Finset ι) (φ : ι → ℝ) :
    ‖∑ n ∈ s, expPhase (-φ n)‖ = ‖∑ n ∈ s, expPhase (φ n)‖ := by
  simp_rw [expPhase_neg, ← map_sum, 𝔞                ]

theorem norm_sum_expPhase_le_card {ι : Type*} (s : Finset ι) (φ : ι → ℝ) :
    ‖∑ n ∈ s, expPhase (φ n)‖ ≤ s.card := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_expPhase]

end Formalization.ExpSum

end Formalization_ExpSum_Basic

/- Formalization.ExpSum.KusminLandau -/
section Formalization_ExpSum_KusminLandau

namespace Formalization.ExpSum

open Complex Finset

noncomputable def klImag (Δ : ℝ) : ℝ :=
  -(1 / 2) * (𝔬        (Real.pi * Δ) / 𝓬        (Real.pi * Δ))

theorem expPhase_sub_one_mul_klCoeff (Δ : ℝ) (h : 𝓬        (Real.pi * Δ) ≠ 0) :
    (expPhase Δ - 1) * ((-1 / 2 : ℂ) + (klImag Δ : ℂ) * I) = 1 := by
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * Δ)
  have ht : 𝔬        (Real.pi * Δ) / 𝓬        (Real.pi * Δ) * 𝓬        (Real.pi * Δ) =
      𝔬        (Real.pi * Δ) := div_mul_cancel₀ _ h
  rw [expPhase_eq_cos_add_sin, show 2 * Real.pi * Δ = 2 * (Real.pi * Δ) by ring,
    Real.cos_two_mul, Real.sin_two_mul, klImag]
  set s := 𝓬        (Real.pi * Δ)
  set c := 𝔬        (Real.pi * Δ)
  set t := c / s
  have hsc' : (s : ℂ) ^ 2 + (c : ℂ) ^ 2 = 1 := by exact_mod_cast hsc
  have ht' : (t : ℂ) * s = c := by exact_mod_cast ht
  push_cast
  linear_combination ((c : ℂ) + I * s) * ht' - I * (t : ℂ) * hsc' - (s : ℂ) * c * t * I_sq

theorem sin_pi_mul_pos {δ Δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ Δ) (h2 : Δ ≤ 1 - δ) :
    0 < 𝓬        (Real.pi * Δ) := by
  apply 𝔔                           
  · exact mul_pos 𝓔           (by linarith)
  · nlinarith [𝓔          ]

theorem two_mul_le_sin_pi_mul {δ Δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ Δ) (h2 : Δ ≤ 1 - δ) :
    2 * δ ≤ 𝓬        (Real.pi * Δ) := by
  rcases le_total Δ (1 / 2) with h | h
  · have := Ė               (x := Real.pi * Δ) (by nlinarith [𝓔          ])
      (by nlinarith [𝓔          ])
    rw [show 2 / Real.pi * (Real.pi * Δ) = 2 * Δ by field_simp] at this
    linarith
  · have := Ė               (x := Real.pi * (1 - Δ)) (by nlinarith [𝓔          ])
      (by nlinarith [𝓔          ])
    rw [show 2 / Real.pi * (Real.pi * (1 - Δ)) = 2 * (1 - Δ) by field_simp,
      show Real.pi * (1 - Δ) = Real.pi - Real.pi * Δ by ring, Real.sin_pi_sub] at this
    linarith

theorem abs_klImag_le {δ Δ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ Δ) (h2 : Δ ≤ 1 - δ) :
    |klImag Δ| ≤ 1 / (4 * δ) := by
  have hs := sin_pi_mul_pos hδ h1 h2
  have hs2 := two_mul_le_sin_pi_mul hδ h1 h2
  have hc := Real.abs_cos_le_one (Real.pi * Δ)
  rw [klImag, abs_mul, abs_div, abs_of_pos hs, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  calc 1 / 2 * (|𝔬        (Real.pi * Δ)| / 𝓬        (Real.pi * Δ))
      ≤ 1 / 2 * (1 / 𝓬        (Real.pi * Δ)) := by gcongr
    _ ≤ 1 / 2 * (1 / (2 * δ)) := by gcongr
    _ = 1 / (4 * δ) := by field_simp; ring

theorem klImag_mono {Δ₁ Δ₂ : ℝ} (h0 : 0 < Δ₁) (h12 : Δ₁ ≤ Δ₂) (h2 : Δ₂ < 1) :
    klImag Δ₁ ≤ klImag Δ₂ := by
  have hs1 : 0 < 𝓬        (Real.pi * Δ₁) :=
    𝔔                            (by positivity) (by nlinarith [𝓔          ])
  have hs2 : 0 < 𝓬        (Real.pi * Δ₂) :=
    𝔔                            (by nlinarith [𝓔          ]) (by nlinarith [𝓔          ])
  have hsub : 0 ≤ 𝓬        (Real.pi * Δ₂ - Real.pi * Δ₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [𝓔          ])
      (by nlinarith [𝓔          ])
  rw [Real.sin_sub] at hsub
  unfold klImag
  have : 𝔬        (Real.pi * Δ₂) / 𝓬        (Real.pi * Δ₂) ≤
      𝔬        (Real.pi * Δ₁) / 𝓬        (Real.pi * Δ₁) := by
    rw [div_le_div_iff₀ hs2 hs1]
    nlinarith
  linarith

theorem norm_sum_expPhase_le_of_monotone_increments (φ : ℕ → ℝ) (p q : ℕ) {δ : ℝ}
    (hδ : 0 < δ)
    (hΔ : ∀ n, p ≤ n → n < q → δ ≤ φ (n + 1) - φ n ∧ φ (n + 1) - φ n ≤ 1 - δ)
    (hmono : ∀ n, p ≤ n → n + 1 < q → φ (n + 1) - φ n ≤ φ (n + 2) - φ (n + 1)) :
    ‖∑ n ∈ Icc p q, expPhase (φ n)‖ ≤ 2 + 1 / δ := by
  have hδ' : 0 ≤ 1 / δ := by positivity
  rcases le_or_gt q p with hqp | hpq
  · refine (norm_sum_expPhase_le_card _ _).trans ?_
    have : (Icc p q).card ≤ 1 := by
      rw [Nat.card_Icc]; omega
    have : ((Icc p q).card : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  set Δ : ℕ → ℝ := fun n => φ (n + 1) - φ n with hΔdef
  set E : ℕ → ℂ := fun n => expPhase (φ n) with hE
  set cc : ℕ → ℂ := fun n => (-1 / 2 : ℂ) + (klImag (Δ n) : ℂ) * I with hcc
  have hkey : ∀ n, p ≤ n → n < q → cc n * (E (n + 1) - E n) = E n := by
    intro n h1 h2
    obtain ⟨hl, hu⟩ := hΔ n h1 h2
    have hs := (sin_pi_mul_pos hδ hl hu).ne'
    have hE1 : E (n + 1) = E n * expPhase (Δ n) := by
      simp only [hE, hΔdef, ← expPhase_add]; congr 1; ring
    have h1 : (expPhase (Δ n) - 1) * cc n = 1 := expPhase_sub_one_mul_klCoeff (Δ n) hs
    rw [hE1]
    linear_combination (E n) * h1
  have hccnorm : ∀ n, p ≤ n → n < q → ‖cc n‖ ≤ 1 / 2 + 1 / (4 * δ) := by
    intro n h1 h2
    obtain ⟨hl, hu⟩ := hΔ n h1 h2
    refine (norm_add_le _ _).trans ?_
    have := abs_klImag_le hδ hl hu
    have h12 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by
      rw [norm_div, norm_neg, norm_one, Ř                 ]
    simp only [norm_mul, 𝒱                , 𝒿               , Đ             , mul_one, h12]
    linarith [le_abs_self (klImag (Δ n))]
  
  have hind : ∀ m, p ≤ m → m + 1 ≤ q →
      ‖∑ n ∈ Ico p (m + 1), E n - cc m * E (m + 1) + cc p * E p‖ ≤
        klImag (Δ m) - klImag (Δ p) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro hq
      have := hkey p le_rfl (by omega)
      rw [Nat.Ico_succ_singleton, sum_singleton]
      have : E p - cc p * E (p + 1) + cc p * E p = 0 := by
        linear_combination (-1 : ℂ) * this
      rw [this]; simp
    | succ m hm ih =>
      intro hq
      have ih := ih (by omega)
      have hk := hkey (m + 1) (by omega) (by omega)
      rw [sum_Ico_succ_top (by omega)]
      have : ∑ n ∈ Ico p (m + 1), E n + E (m + 1) - cc (m + 1) * E (m + 1 + 1) + cc p * E p =
          (∑ n ∈ Ico p (m + 1), E n - cc m * E (m + 1) + cc p * E p) +
            (cc m - cc (m + 1)) * E (m + 1) := by
        linear_combination (-1 : ℂ) * hk
      rw [this]
      refine (norm_add_le _ _).trans ?_
      have hdiff : ‖(cc m - cc (m + 1)) * E (m + 1)‖ = klImag (Δ (m + 1)) - klImag (Δ m) := by
        rw [norm_mul, hE]
        simp only [norm_expPhase, mul_one, hcc]
        rw [show (-1 / 2 : ℂ) + (klImag (Δ m) : ℂ) * I -
            ((-1 / 2 : ℂ) + (klImag (Δ (m + 1)) : ℂ) * I) =
              ((klImag (Δ m) - klImag (Δ (m + 1)) : ℝ) : ℂ) * I by push_cast; ring]
        rw [norm_mul, 𝒱                , Đ             , mul_one, 𝒿               ,
          abs_of_nonpos]
        · ring
        · have h1 := hΔ m hm (by omega)
          have h2 := hΔ (m + 1) (by omega) (by omega)
          have h3 := hmono m hm (by omega)
          have := klImag_mono (Δ₁ := Δ m) (Δ₂ := Δ (m + 1)) (by linarith) h3 (by linarith)
          linarith
      rw [hdiff]
      linarith
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  have hI := hind m (by omega) le_rfl
  rw [← Finset.Ico_insert_right (by omega), sum_insert (by simp), add_comm]
  have hb1 := hΔ m (by omega) (by omega)
  have hb2 := hΔ p le_rfl (by omega)
  have ht1 := abs_klImag_le hδ hb1.1 hb1.2
  have ht2 := abs_klImag_le hδ hb2.1 hb2.2
  have hc1 := hccnorm m (by omega) (by omega)
  have hc2 := hccnorm p le_rfl (by omega)
  have hEn : ∀ n, ‖E n‖ = 1 := fun n => norm_expPhase _
  calc ‖∑ n ∈ Ico p (m + 1), E n + E (m + 1)‖
      ≤ ‖∑ n ∈ Ico p (m + 1), E n - cc m * E (m + 1) + cc p * E p‖ + ‖cc m * E (m + 1)‖ +
          ‖cc p * E p‖ + ‖E (m + 1)‖ := by
        have : ∑ n ∈ Ico p (m + 1), E n + E (m + 1) =
            (∑ n ∈ Ico p (m + 1), E n - cc m * E (m + 1) + cc p * E p) + cc m * E (m + 1) -
              cc p * E p + E (m + 1) := by ring
        rw [this]
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ (klImag (Δ m) - klImag (Δ p)) + (1 / 2 + 1 / (4 * δ)) + (1 / 2 + 1 / (4 * δ)) + 1 := by
        simp only [norm_mul, hEn, mul_one]
        gcongr
    _ ≤ 2 + 1 / δ := by
        have : 1 / (4 * δ) = (1 / δ) / 4 := by field_simp
        rw [abs_le] at ht1 ht2
        linarith

theorem norm_sum_expPhase_le_of_deriv (f f' : ℝ → ℝ) (p q : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ x ∈ Set.Icc (p : ℝ) q, HasDerivAt f (f' x) x)
    (hb : ∀ x ∈ Set.Icc (p : ℝ) q, δ ≤ f' x ∧ f' x ≤ 1 - δ)
    (hmono : MonotoneOn f' (Set.Icc (p : ℝ) q) ∨ AntitoneOn f' (Set.Icc (p : ℝ) q)) :
    ‖∑ n ∈ Icc p q, expPhase (f n)‖ ≤ 2 + 1 / δ := by
  have hξ : ∀ n : ℕ, p ≤ n → n < q → ∃ ξ ∈ Set.Ioo (n : ℝ) (n + 1),
      f ((n + 1 : ℕ) : ℝ) - f n = f' ξ := by
    intro n h1 h2
    have hsub : Set.Icc (n : ℝ) (n + 1) ⊆ Set.Icc (p : ℝ) q := by
      intro x hx
      have : (p : ℝ) ≤ n := by exact_mod_cast h1
      have : (n : ℝ) + 1 ≤ q := by exact_mod_cast h2
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope f f' (lt_add_one (n : ℝ))
      (fun x hx => (hf x (hsub hx)).continuousAt.continuousWithinAt)
      (fun x hx => hf x (hsub (Set.Ioo_subset_Icc_self hx)))
    refine ⟨ξ, hξ, ?_⟩
    rw [heq]; push_cast; ring
  have hmem : ∀ n : ℕ, p ≤ n → n < q → ∀ ξ ∈ Set.Ioo (n : ℝ) (n + 1),
      ξ ∈ Set.Icc (p : ℝ) q := by
    intro n h1 h2 ξ hξ
    have : (p : ℝ) ≤ n := by exact_mod_cast h1
    have : (n : ℝ) + 1 ≤ q := by exact_mod_cast h2
    exact ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  rcases hmono with hmono | hmono
  · apply norm_sum_expPhase_le_of_monotone_increments (fun n => f n) p q hδ
    · intro n h1 h2
      obtain ⟨ξ, hξ1, heq⟩ := hξ n h1 h2
      rw [heq]
      exact hb ξ (hmem n h1 h2 ξ hξ1)
    · intro n h1 h2
      obtain ⟨ξ, hξ1, heq⟩ := hξ n h1 (by omega)
      obtain ⟨η, hη1, heq'⟩ := hξ (n + 1) (by omega) h2
      rw [heq, heq']
      apply hmono (hmem n h1 (by omega) ξ hξ1) (hmem (n + 1) (by omega) h2 η hη1)
      have := hξ1.2; have := hη1.1; push_cast at *; linarith
  · rw [← norm_sum_expPhase_neg]
    have : ∀ n ∈ Icc p q, expPhase (-f n) = expPhase ((n : ℝ) - f n) := by
      intro n _
      rw [sub_eq_neg_add, expPhase_add_natCast]
    rw [sum_congr rfl this]
    apply norm_sum_expPhase_le_of_monotone_increments (fun n => (n : ℝ) - f n) p q hδ
    · intro n h1 h2
      obtain ⟨ξ, hξ1, heq⟩ := hξ n h1 h2
      have := hb ξ (hmem n h1 h2 ξ hξ1)
      constructor <;> push_cast at heq ⊢ <;> linarith
    · intro n h1 h2
      obtain ⟨ξ, hξ1, heq⟩ := hξ n h1 (by omega)
      obtain ⟨η, hη1, heq'⟩ := hξ (n + 1) (by omega) h2
      have := hmono (hmem n h1 (by omega) ξ hξ1) (hmem (n + 1) (by omega) h2 η hη1)
        (by have := hξ1.2; have := hη1.1; push_cast at *; linarith)
      rw [show n + 1 + 1 = n + 2 from rfl] at heq'
      push_cast at heq heq' ⊢
      linarith

end Formalization.ExpSum

end Formalization_ExpSum_KusminLandau

/- Formalization.ExpSum.WeylDifferencing -/
section Formalization_ExpSum_WeylDifferencing

namespace Formalization.ExpSum

open Complex Finset

noncomputable def autocorr (z : ℕ → ℂ) (a b j : ℕ) : ℂ :=
  ∑ m ∈ Ioc a b, z (m + j) * (starRingEnd ℂ) (z m)

theorem autocorr_def (z : ℕ → ℂ) (a b j : ℕ) :
    autocorr z a b j = ∑ m ∈ Ioc a b, z (m + j) * (starRingEnd ℂ) (z m) := (rfl)

theorem sq_mul_norm_sq_sum_le (z : ℕ → ℂ) (a b H : ℕ) (hHa : H ≤ a + 1)
    (hz : ∀ n, n ∉ Ioc a b → z n = 0) :
    (H : ℝ) ^ 2 * ‖∑ n ∈ Ioc a b, z n‖ ^ 2 ≤
      (Ioc (a + 1 - H) b).card * (2 * H * ∑ j ∈ range H, ‖autocorr z a b j‖) := by
  set T := Ioc (a + 1 - H) b with hT
  set S := ∑ n ∈ Ioc a b, z n with hS
  
  have hshift : ∀ h < H, ∑ n ∈ T, z (n + h) = S := by
    intro h hh
    refine sum_bij_ne_zero (fun n _ _ => n + h) ?_ ?_ ?_ ?_
    · intro n _ hn
      by_contra hc
      exact hn (hz _ hc)
    · intro n₁ _ _ n₂ _ _ heq; omega
    · intro m hm hzm
      rw [mem_Ioc] at hm
      refine ⟨m - h, ?_, ?_, ?_⟩
      · rw [hT, mem_Ioc]; omega
      · rw [show m - h + h = m by omega]; exact hzm
      · omega
    · intro n _ _; rfl
  have hcorr : ∀ h₁ < H, ∀ h₂ ≤ h₁,
      ∑ n ∈ T, z (n + h₁) * (starRingEnd ℂ) (z (n + h₂)) = autocorr z a b (h₁ - h₂) := by
    intro h₁ hh₁ h₂ hh₂
    rw [autocorr]
    refine sum_bij_ne_zero (fun n _ _ => n + h₂) ?_ ?_ ?_ ?_
    · intro n _ hn
      by_contra hc
      exact hn (by rw [hz _ hc, map_zero, mul_zero])
    · intro n₁ _ _ n₂ _ _ heq; omega
    · intro m hm hzm
      rw [mem_Ioc] at hm
      refine ⟨m - h₂, ?_, ?_, ?_⟩
      · rw [hT, mem_Ioc]; omega
      · rw [show m - h₂ + h₁ = m + (h₁ - h₂) by omega, show m - h₂ + h₂ = m by omega]
        exact hzm
      · omega
    · intro n _ _
      rw [show n + h₁ = n + h₂ + (h₁ - h₂) by omega]
  
  set B : ℕ → ℂ := fun n => ∑ h ∈ range H, z (n + h) with hB
  have hHS : (H : ℂ) * S = ∑ n ∈ T, B n := by
    rw [hB, sum_comm, sum_congr rfl (fun h hh => hshift h (mem_range.1 hh))]
    simp
  
  have hBsq : ((∑ n ∈ T, ‖B n‖ ^ 2 : ℝ) : ℂ) =
      ∑ h₁ ∈ range H, ∑ h₂ ∈ range H,
        ∑ n ∈ T, z (n + h₁) * (starRingEnd ℂ) (z (n + h₂)) := by
    rw [𝕓                 ]
    have : ∀ n, ((‖B n‖ ^ 2 : ℝ) : ℂ) = B n * (starRingEnd ℂ) (B n) := by
      intro n
      rw [ĉ               , 𝕽                        ]
    rw [sum_congr rfl (fun n _ => this n)]
    simp only [hB, map_sum, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun h₁ _ => ?_
    rw [sum_comm]
  have hBle : (∑ n ∈ T, ‖B n‖ ^ 2 : ℝ) ≤
      ∑ h₁ ∈ range H, ∑ h₂ ∈ range H,
        ‖∑ n ∈ T, z (n + h₁) * (starRingEnd ℂ) (z (n + h₂))‖ := by
    have h0 : (0 : ℝ) ≤ ∑ n ∈ T, ‖B n‖ ^ 2 := by positivity
    calc (∑ n ∈ T, ‖B n‖ ^ 2 : ℝ) = ‖((∑ n ∈ T,‖ B n‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [𝒱                , 𝒰                   h0]
      _ ≤ _ := by
          rw [hBsq]
          refine (norm_sum_le _ _).trans (sum_le_sum fun h₁ _ => norm_sum_le _ _)
  
  set g : ℕ → ℝ := fun j => ‖autocorr z a b j‖ with hg
  have hA : ∀ h₁ ∈ range H, ∀ h₂ ∈ range H,
      ‖∑ n ∈ T, z (n + h₁) * (starRingEnd ℂ) (z (n + h₂))‖ ≤
        (if h₂ ≤ h₁ then g (h₁ - h₂) else 0) + (if h₁ ≤ h₂ then g (h₂ - h₁) else 0) := by
    intro h₁ hh₁ h₂ hh₂
    rw [mem_range] at hh₁ hh₂
    have hg0 : ∀ j, 0 ≤ g j := fun j => norm_nonneg _
    rcases le_total h₂ h₁ with h | h
    · rw [hcorr h₁ hh₁ h₂ h, ite_cond_eq_true _ _ (eq_true h)]
      split_ifs <;> simp only [hg, add_zero] <;> linarith [hg0 (h₂ - h₁)]
    · have : ∑ n ∈ T, z (n + h₁) * (starRingEnd ℂ) (z (n + h₂)) =
          (starRingEnd ℂ) (∑ n ∈ T, z (n + h₂) * (starRingEnd ℂ) (z (n + h₁))) := by
        rw [map_sum]; simp [mul_comm]
      rw [this, 𝔞                , hcorr h₂ hh₂ h₁ h, ite_cond_eq_true _ _ (eq_true h)]
      split_ifs <;> simp only [hg, zero_add] <;> linarith [hg0 (h₁ - h₂)]
  have hhalf : ∀ h₁ ∈ range H,
      ∑ h₂ ∈ range H, (if h₂ ≤ h₁ then g (h₁ - h₂) else 0) ≤ ∑ j ∈ range H, g j := by
    intro h₁ hh₁
    rw [mem_range] at hh₁
    rw [← sum_filter]
    have hf : (range H).filter (fun h₂ => h₂ ≤ h₁) = range (h₁ + 1) := by
      ext x; simp only [mem_filter, mem_range]; omega
    rw [hf]
    have := sum_range_reflect g (h₁ + 1)
    simp only [add_tsub_cancel_right] at this
    rw [this]
    exact sum_le_sum_of_subset_of_nonneg (by intro x; simp only [mem_range]; omega)
      (fun _ _ _ => norm_nonneg _)
  have hAll : ∑ h₁ ∈ range H, ∑ h₂ ∈ range H,
      ‖∑ n ∈ T, z (n + h₁) * (starRingEnd ℂ) (z (n + h₂))‖ ≤
        2 * H * ∑ j ∈ range H, g j := by
    calc _ ≤ ∑ h₁ ∈ range H, ∑ h₂ ∈ range H,
          ((if h₂ ≤ h₁ then g (h₁ - h₂) else 0) + (if h₁ ≤ h₂ then g (h₂ - h₁) else 0)) :=
          sum_le_sum fun h₁ hh₁ => sum_le_sum fun h₂ hh₂ => hA h₁ hh₁ h₂ hh₂
      _ = ∑ h₁ ∈ range H, ∑ h₂ ∈ range H, (if h₂ ≤ h₁ then g (h₁ - h₂) else 0) +
          ∑ h₁ ∈ range H, ∑ h₂ ∈ range H, (if h₂ ≤ h₁ then g (h₁ - h₂) else 0) := by
          simp_rw [sum_add_distrib]
          congr 1
          exact sum_comm
      _ ≤ ∑ h₁ ∈ range H, ∑ j ∈ range H, g j + ∑ h₁ ∈ range H, ∑ j ∈ range H, g j := by
          exact add_le_add (sum_le_sum hhalf) (sum_le_sum hhalf)
      _ = 2 * H * ∑ j ∈ range H, g j := by
          rw [sum_const, card_range, nsmul_eq_mul]; ring
  
  have hCS : ‖∑ n ∈ T, B n‖ ^ 2 ≤ T.card * ∑ n ∈ T, ‖B n‖ ^ 2 := by
    calc ‖∑ n ∈ T, B n‖ ^ 2 ≤ (∑ n ∈ T, ‖B n‖) ^ 2 := by
          gcongr; exact norm_sum_le _ _
      _ ≤ T.card * ∑ n ∈ T, ‖B n‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  calc (H : ℝ) ^ 2 * ‖S‖ ^ 2 = ‖(H : ℂ) * S‖ ^ 2 := by
        rw [norm_mul, 𝓨                   ]; ring
    _ = ‖∑ n ∈ T, B n‖ ^ 2 := by rw [hHS]
    _ ≤ T.card * ∑ n ∈ T, ‖B n‖ ^ 2 := hCS
    _ ≤ T.card * (2 * H * ∑ j ∈ range H, g j) := by
        gcongr
        exact hBle.trans hAll

end Formalization.ExpSum

end Formalization_ExpSum_WeylDifferencing

/- Formalization.ExpSum.VanDerCorput -/
section Formalization_ExpSum_VanDerCorput

namespace Formalization.ExpSum

open Complex Finset

theorem norm_sum_Ioc_le_of_dyadic (g : ℕ → ℂ)
    (a b : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hblk : ∀ a' b', a ≤ a' → b' ≤ b → b' ≤ 2 * a' + 1 → ‖∑ n ∈ Ioc a' b', g n‖ ≤ B) :
    ‖∑ n ∈ Ioc a b, g n‖ ≤ ((Nat.log 2 b : ℝ) + 1) * B := by
  induction b using 𝔳                       with
  | _ b ih =>
    by_cases hb : b ≤ 2 * a + 1
    · have := hblk a b le_rfl le_rfl hb
      have : (0 : ℝ) ≤ Nat.log 2 b * B := by positivity
      nlinarith
    · rw [not_le] at hb
      have hm : a ≤ b / 2 := by omega
      have hmb : b / 2 ≤ b := 𝕀               _ _
      rw [← sum_Ioc_consecutive g hm hmb]
      have h1 := ih (b / 2) (by omega)
        (fun a' b' h1 h2 h3 => hblk a' b' h1 (h2.trans hmb) h3)
      have h2 := hblk (b / 2) b hm le_rfl (by omega)
      have hlog : Nat.log 2 (b / 2) + 1 = Nat.log 2 b := by
        rw [Nat.log_div_base]
        have : 0 < Nat.log 2 b := Nat.log_pos (by norm_num) (by omega)
        omega
      calc ‖∑ n ∈ Ioc a (b / 2), g n + ∑ n ∈ Ioc (b / 2) b, g n‖
          ≤ ‖∑ n ∈ Ioc a (b / 2), g n‖ + ‖∑ n ∈ Ioc (b / 2) b, g n‖ := norm_add_le _ _
        _ ≤ ((Nat.log 2 (b / 2) : ℝ) + 1) * B + B := add_le_add h1 h2
        _ = ((Nat.log 2 b : ℝ) + 1) * B := by
          rw [← hlog]; push_cast; ring

theorem natLog_two_add_one_le (b : ℕ) (X : ℝ) (hb : (b : ℝ) ≤ X) (hX : 1 ≤ X) :
    (Nat.log 2 b : ℝ) + 1 ≤ 2 * (1 + 𝒢        X) := by
  rcases 𝓐                  b with rfl | hb0
  · simp only [Nat.log_zero_right, CharP.cast_eq_zero, zero_add]
    have := 𝓎               hX; linarith
  have hpow : ((2 : ℝ) ^ Nat.log 2 b) ≤ b := by exact_mod_cast Nat.pow_log_le_self 2 hb0.ne'
  have hlog : (Nat.log 2 b : ℝ) * 𝒢        2 ≤ 𝒢        X := by
    rw [← Real.log_pow]
    exact 𝓃               (by positivity) (hpow.trans hb)
  have h2 := Real.log_two_gt_d9
  have : (Nat.log 2 b : ℝ) ≤ 2 * 𝒢        X := by
    have h0 : (0 : ℝ) ≤ Nat.log 2 b := by positivity
    nlinarith
  linarith

theorem hasDerivAt_sqrt_phase_sub (c γ j x : ℝ) (hx : 0 < x) (hj : 0 ≤ j) :
    HasDerivAt (fun y => (c * 𝒜         y + γ * y) - (c * 𝒜         (y + j) + γ * (y + j)))
      (c / 2 * (j / (𝒜         x * 𝒜         (x + j) *
        (𝒜         x + 𝒜         (x + j))))) x := by
  have hxj : 0 < x + j := by linarith
  have h1 := (𝖚                    hx.ne').const_mul c
  have h2 := ((𝖚                    hxj.ne').comp x ((hasDerivAt_id x).add_const j)).const_mul c
  have h3 := (hasDerivAt_id x).const_mul γ
  have h4 := ((hasDerivAt_id x).add_const j).const_mul γ
  convert (h1.add h3).sub (h2.add h4) using 1 <;> try rfl
  have hs1 : 0 < 𝒜         x := 𝓢.2             hx
  have hs2 : 0 < 𝒜         (x + j) := 𝓢.2             hxj
  have e1 := 𝓠            hx.le
  have e2 := 𝓠            hxj.le
  have key : (𝒜         (x + j) - 𝒜         x) * (𝒜         x + 𝒜         (x + j)) = j := by
    linear_combination e2 - e1
  have hjd : (j : ℝ) / (𝒜         x * 𝒜         (x + j) * (𝒜         x + 𝒜         (x + j))) =
      (𝒜         (x + j) - 𝒜         x) / (𝒜         x * 𝒜         (x + j)) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(𝒜         x * 𝒜         (x + j))) * key
  rw [hjd]
  field_simp
  ring

noncomputable def sqrtPhaseCutoff (c γ : ℝ) (a b : ℕ) (n : ℕ) : ℂ :=
  if n ∈ Ioc a b then expPhase (c * 𝒜         n + γ * n) else 0

theorem norm_sqrtPhaseCutoff_le (c γ : ℝ) (a b n : ℕ) : ‖sqrtPhaseCutoff c γ a b n‖ ≤ 1 := by
  unfold sqrtPhaseCutoff
  split_ifs <;> simp [norm_expPhase]

theorem card_Ioc_le_two_mul {M : ℝ} (hM : 1 ≤ M) {a b : ℕ} (hb : (b : ℝ) ≤ 2 * M) :
    ((Ioc a b).card : ℝ) ≤ 2 * M := by
  rw [𝔜           ]
  rcases le_total b a with h | h
  · rw [𝖛                     h]; simp; linarith
  · rw [𝔷            h]; linarith [(𝒸               a : (0:ℝ) ≤ a)]

theorem norm_autocorr_sqrtPhaseCutoff_le_card (c γ : ℝ) (a b j : ℕ) :
    ‖autocorr (sqrtPhaseCutoff c γ a b) a b j‖ ≤ (Ioc a b).card := by
  rw [autocorr_def]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ m ∈ Ioc a b, ‖sqrtPhaseCutoff c γ a b (m + j) *
      (starRingEnd ℂ) (sqrtPhaseCutoff c γ a b m)‖ ≤ 1 := by
    intro m _
    rw [norm_mul, 𝔞                ]
    have := norm_sqrtPhaseCutoff_le c γ a b (m + j)
    have := norm_sqrtPhaseCutoff_le c γ a b m
    nlinarith [norm_nonneg (sqrtPhaseCutoff c γ a b (m + j)),
      norm_nonneg (sqrtPhaseCutoff c γ a b m)]
  refine (sum_le_sum this).trans ?_
  simp

theorem norm_autocorr_sqrtPhaseCutoff_le (c γ M : ℝ) (hc : 0 < c) (hM : 1 ≤ M) (a b j : ℕ)
    (ha : M ≤ a + 1) (hb : (b : ℝ) ≤ 2 * M) (hj : 1 ≤ j)
    (hcj : c * j ≤ 2 * M * 𝒜         M) :
    ‖autocorr (sqrtPhaseCutoff c γ a b) a b j‖ ≤ 2 + 12 * M * 𝒜         M / (c * j) := by
  set φ : ℝ → ℝ := fun y => (c * 𝒜         y + γ * y) - (c * 𝒜         (y + j) + γ * (y + j))
    with hφ
  set φ' : ℝ → ℝ := fun x => c / 2 * (j / (𝒜         x * 𝒜         (x + j) *
      (𝒜         x + 𝒜         (x + j)))) with hφ'
  have hrw : autocorr (sqrtPhaseCutoff c γ a b) a b j =
      ∑ m ∈ Icc (a + 1) (b - j), expPhase (-(φ m)) := by
    rw [autocorr_def]
    rw [show Icc (a + 1) (b - j) = (Ioc a b).filter (fun m => m + j ≤ b) by
      ext m; simp only [mem_Icc, mem_filter, mem_Ioc]; omega, sum_filter]
    refine sum_congr rfl fun m hm => ?_
    rw [mem_Ioc] at hm
    unfold sqrtPhaseCutoff
    rw [if_pos (mem_Ioc.2 hm)]
    by_cases h1 : m + j ≤ b
    · rw [if_pos h1, if_pos (show m + j ∈ Ioc a b by rw [mem_Ioc]; omega),
        ← expPhase_sub, hφ]
      congr 1
      push_cast; ring
    · rw [if_neg h1, if_neg (show m + j ∉ Ioc a b by rw [mem_Ioc]; omega),
        zero_mul]
  rw [hrw, norm_sum_expPhase_neg]
  have hs := 𝓅                M
  have hs1 : 1 ≤ 𝒜         M := 𝔭.2                hM
  have hss : 𝒜         M * 𝒜         M = M := 𝓰                  (by linarith)
  have hjr : (1 : ℝ) ≤ j := by exact_mod_cast hj
  set δ := c * j / (12 * M * 𝒜         M) with hδ
  have hδpos : 0 < δ := by positivity
  have hpos : ∀ x ∈ Set.Icc ((a + 1 : ℕ) : ℝ) ((b - j : ℕ) : ℝ), 1 ≤ x := by
    intro x hx
    have := hx.1; push_cast at this
    have : (0 : ℝ) ≤ a := by positivity
    linarith
  have hrange : ∀ x ∈ Set.Icc ((a + 1 : ℕ) : ℝ) ((b - j : ℕ) : ℝ), M ≤ x ∧ x + j ≤ 2 * M := by
    intro x hx
    have h1 := hx.1; push_cast at h1
    have hjb : j ≤ b := by
      by_contra hcon
      have : b - j = 0 := by omega
      have h2 := hx.2
      rw [this] at h2
      have := hpos x hx
      push_cast at h2; linarith
    have h2 := hx.2
    rw [𝔷            hjb] at h2
    constructor <;> linarith
  
  have hden : ∀ x ∈ Set.Icc ((a + 1 : ℕ) : ℝ) ((b - j : ℕ) : ℝ),
      2 * M * 𝒜         M ≤ 𝒜         x * 𝒜         (x + j) * (𝒜         x + 𝒜         (x + j))
      ∧ 𝒜         x * 𝒜         (x + j) * (𝒜         x + 𝒜         (x + j)) ≤
        6 * M * 𝒜         M := by
    intro x hx
    obtain ⟨h1, h2⟩ := hrange x hx
    have hx1 : 𝒜         M ≤ 𝒜         x := 𝒽                 h1
    have hx2 : 𝒜         M ≤ 𝒜         (x + j) := 𝒽                 (by linarith)
    have hx3 : 𝒜         x ≤ 𝒜         (2 * M) := 𝒽                 (by linarith)
    have hx4 : 𝒜         (x + j) ≤ 𝒜         (2 * M) := 𝒽                 h2
    have h2M : 𝒜         (2 * M) = 𝒜         2 * 𝒜         M := 𝔦             (by norm_num) M
    have hsq2 : 𝒜         2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsq2' : 0 ≤ 𝒜         2 := 𝓅                2
    have hsx := 𝓅                x
    have hsxj := 𝓅                (x + j)
    constructor
    · have : 𝒜         M * 𝒜         M ≤ 𝒜         x * 𝒜         (x + j) :=
        mul_le_mul hx1 hx2 hs hsx
      nlinarith
    · rw [h2M] at hx3 hx4
      have : 𝒜         x * 𝒜         (x + j) ≤ (𝒜         2 * 𝒜         M) ^ 2 := by
        rw [sq]; exact mul_le_mul hx3 hx4 hsxj (by positivity)
      have h22 : 𝒜         2 * 𝒜         2 = 2 := 𝓰                  (by norm_num)
      have : (𝒜         2 * 𝒜         M) ^ 2 = 2 * M := by
        rw [mul_pow, sq, sq, h22, hss]
      have hsum : 𝒜         x + 𝒜         (x + j) ≤ 3 * 𝒜         M := by nlinarith
      calc 𝒜         x * 𝒜         (x + j) * (𝒜         x + 𝒜         (x + j))
          ≤ (2 * M) * (3 * 𝒜         M) := by
            apply mul_le_mul (by linarith) hsum (by positivity) (by positivity)
        _ = 6 * M * 𝒜         M := by ring
  have hbound := norm_sum_expPhase_le_of_deriv φ φ' (a + 1) (b - j) hδpos ?_ ?_ ?_
  · calc _ ≤ 2 + 1 / δ := hbound
      _ = 2 + 12 * M * 𝒜         M / (c * j) := by rw [hδ]; field_simp
  · intro x hx
    exact hasDerivAt_sqrt_phase_sub c γ j x (by linarith [hpos x hx]) (by positivity)
  · intro x hx
    obtain ⟨hd1, hd2⟩ := hden x hx
    have hD : 0 < 𝒜         x * 𝒜         (x + j) * (𝒜         x + 𝒜         (x + j)) := by
      linarith [show 0 < 2 * M * 𝒜         M by positivity]
    constructor
    · rw [hδ, hφ']
      simp only
      rw [div_le_iff₀ (by positivity)]
      have : j / (𝒜         x * 𝒜         (x + j) * (𝒜         x + 𝒜         (x + j))) ≥
          j / (6 * M * 𝒜         M) := by
        apply div_le_div_of_nonneg_left (by positivity) hD hd2
      have h' : c / 2 * (j / (6 * M * 𝒜         M)) * (12 * M * 𝒜         M) = c * j := by
        field_simp; ring
      rw [← h']
      gcongr
    · have hup : φ' x ≤ 1 / 2 := by
        rw [hφ']
        simp only
        have : j / (𝒜         x * 𝒜         (x + j) * (𝒜         x + 𝒜         (x + j))) ≤
            j / (2 * M * 𝒜         M) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hd1
        have h' : c / 2 * (j / (2 * M * 𝒜         M)) ≤ 1 / 2 := by
          rw [show c / 2 * (j / (2 * M * 𝒜         M)) = (c * j) / (2 * M * 𝒜         M) / 2 by
            field_simp]
          rw [div_le_iff₀ (by norm_num), div_le_iff₀ (by positivity)]
          linarith
        calc _ ≤ c / 2 * (j / (2 * M * 𝒜         M)) := by gcongr
          _ ≤ 1 / 2 := h'
      have hδle : δ ≤ 1 / 2 := by
        rw [hδ, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
  · right
    intro x hx y hy hxy
    have hx0 := hpos x hx
    have hy0 := hpos y hy
    simp only [hφ']
    have hDx : 0 < 𝒜         x * 𝒜         (x + j) * (𝒜         x + 𝒜         (x + j)) := by
      have : 0 < 𝒜         x := 𝓢.2             (by linarith)
      have : 0 < 𝒜         (x + j) := 𝓢.2             (by linarith)
      positivity
    have h1 : 𝒜         x ≤ 𝒜         y := 𝒽                 hxy
    have h2 : 𝒜         (x + j) ≤ 𝒜         (y + j) := 𝒽                 (by linarith)
    have hDle : 𝒜         x * 𝒜         (x + j) * (𝒜         x + 𝒜         (x + j)) ≤
        𝒜         y * 𝒜         (y + j) * (𝒜         y + 𝒜         (y + j)) := by
      apply mul_le_mul (mul_le_mul h1 h2 (𝓅                _) (𝓅                _))
        (by linarith) (by positivity) (by positivity)
    gcongr

theorem norm_sq_sum_expPhase_sqrt_le_of_pos (c γ M : ℝ) (hc : 0 < c) (hM : 1 ≤ M) (a b : ℕ)
    (ha : M ≤ a + 1) (hb : (b : ℝ) ≤ 2 * M) :
    ‖∑ n ∈ Ioc a b, expPhase (c * 𝒜         n + γ * n)‖ ^ 2 ≤
      100 * ((1 + 𝒢        M) * M + (1 + 𝒢        M) * (M * 𝒜         M) / c +
        c * 𝒜         M) := by
  set L := 1 + 𝒢        M with hLdef
  have hL : 1 ≤ L := by have := 𝓎               hM; linarith
  set s := 𝒜         M with hsdef
  have hs1 : 1 ≤ s := 𝔭.2                hM
  have hss : s * s = M := 𝓰                  (by linarith)
  set S := ∑ n ∈ Ioc a b, expPhase (c * 𝒜         n + γ * n) with hSdef
  have hcard := card_Ioc_le_two_mul hM hb (a := a)
  have htriv : ‖S‖ ≤ 2 * M := (norm_sum_expPhase_le_card _ _).trans hcard
  have hR1 : 0 ≤ L * M := by positivity
  have hR2 : 0 ≤ L * (M * s) / c := by positivity
  have hR3 : 0 ≤ c * s := by positivity
  by_cases hbig : 2 * M * s < c
  · have h1 : ‖S‖ ^ 2 ≤ 4 * M ^ 2 := by nlinarith [norm_nonneg S]
    have h2 : 4 * M ^ 2 ≤ 2 * c * s := by nlinarith
    nlinarith
  rw [not_lt] at hbig
  set m := min M (2 * M * s / c) with hmdef
  have hm1 : 1 ≤ m := le_min hM (by rw [le_div_iff₀ hc]; nlinarith)
  set H := ⌊m⌋₊ with hHdef
  have hH1 : 1 ≤ H := 𝔂            (by exact_mod_cast hm1)
  have hHm : (H : ℝ) ≤ m := 𝓶            (by linarith)
  have hmH : m < H + 1 := 𝕒                    m
  have hH1r : (1 : ℝ) ≤ H := by exact_mod_cast hH1
  have hHM : (H : ℝ) ≤ M := hHm.trans (min_le_left _ _)
  have hHc : c * H ≤ 2 * M * s := by
    have := hHm.trans (min_le_right _ _)
    rw [le_div_iff₀ hc] at this; linarith
  have hHa : H ≤ a + 1 := by
    have : (H : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hz : ∀ n, n ∉ Ioc a b → sqrtPhaseCutoff c γ a b n = 0 := fun n hn => by
    unfold sqrtPhaseCutoff; exact if_neg hn
  have hSz : S = ∑ n ∈ Ioc a b, sqrtPhaseCutoff c γ a b n := by
    refine sum_congr rfl fun n hn => ?_
    unfold sqrtPhaseCutoff; exact (if_pos hn).symm
  have hW := sq_mul_norm_sq_sum_le (sqrtPhaseCutoff c γ a b) a b H hHa hz
  rw [← hSz] at hW
  have hT : ((Ioc (a + 1 - H) b).card : ℝ) ≤ 2 * M := by
    rw [𝔜           ]
    rcases le_total b (a + 1 - H) with h | h
    · rw [𝖛                     h]; simp; linarith
    · rw [𝔷            h, 𝔷            hHa]; push_cast; linarith
  have hsumD : ∑ j ∈ range H, ‖autocorr (sqrtPhaseCutoff c γ a b) a b j‖ ≤
      4 * M + 12 * L * (M * s) / c := by
    obtain ⟨H', hH'⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
    rw [hH', sum_range_succ']
    have hD0 : ‖autocorr (sqrtPhaseCutoff c γ a b) a b 0‖ ≤ 2 * M :=
      (norm_autocorr_sqrtPhaseCutoff_le_card c γ a b 0).trans hcard
    have hDj : ∀ i ∈ range H', ‖autocorr (sqrtPhaseCutoff c γ a b) a b (i + 1)‖ ≤
        2 + 12 * M * s / c * (1 / ((i : ℝ) + 1)) := by
      intro i hi
      rw [mem_range] at hi
      have hcj : c * ((i + 1 : ℕ) : ℝ) ≤ 2 * M * s := by
        have : ((i + 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast (by omega : i + 1 ≤ H)
        nlinarith
      have := norm_autocorr_sqrtPhaseCutoff_le c γ M hc hM a b (i + 1) ha hb (by omega) hcj
      rw [← hsdef] at this
      refine this.trans (le_of_eq ?_)
      push_cast; field_simp
    have hharm : ∑ i ∈ range H', (1 / ((i : ℝ) + 1)) ≤ L := by
      have h := harmonic_le_one_add_log H'
      have hcast : ((harmonic H' : ℚ) : ℝ) = ∑ i ∈ range H', (1 / ((i : ℝ) + 1)) := by
        simp [harmonic]
      have hlog : 𝒢        H' ≤ 𝒢        M := by
        rcases 𝓐                  H' with h0 | h0
        · rw [h0]; simp only [CharP.cast_eq_zero, 𝔧            ]; exact 𝓎               hM
        · exact 𝓃               (by exact_mod_cast h0) (by
            have : (H' : ℝ) ≤ H := by rw [hH']; push_cast; linarith
            linarith)
      rw [← hcast]; linarith
    have hH'M : (H' : ℝ) ≤ M := by
      have : (H' : ℝ) + 1 = H := by rw [hH']; push_cast; ring
      linarith
    calc ∑ i ∈ range H', ‖autocorr (sqrtPhaseCutoff c γ a b) a b (i + 1)‖ +
          ‖autocorr (sqrtPhaseCutoff c γ a b) a b 0‖
        ≤ ∑ i ∈ range H', (2 + 12 * M * s / c * (1 / ((i : ℝ) + 1))) + 2 * M :=
          add_le_add (sum_le_sum hDj) hD0
      _ = 2 * H' + 12 * M * s / c * ∑ i ∈ range H', (1 / ((i : ℝ) + 1)) + 2 * M := by
          rw [sum_add_distrib, sum_const, card_range, ← mul_sum]; simp only [nsmul_eq_mul]
          ring
      _ ≤ 2 * M + 12 * M * s / c * L + 2 * M := by gcongr
      _ = 4 * M + 12 * L * (M * s) / c := by ring
  
  set Y := 4 * M + 12 * L * (M * s) / c with hY
  have hY0 : 0 ≤ Y := by positivity
  have hmain : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤ 2 * M * (2 * H * Y) := by
    refine hW.trans ?_
    gcongr
  have hHpos : (0 : ℝ) < H := by linarith
  have hmain' : (H : ℝ) * ‖S‖ ^ 2 ≤ 4 * M * Y := by
    have : (H : ℝ) * ((H : ℝ) * ‖S‖ ^ 2) ≤ (H : ℝ) * (4 * M * Y) := by nlinarith
    exact le_of_mul_le_mul_left this hHpos
  have hmS : m * ‖S‖ ^ 2 ≤ 8 * M * Y := by
    have : m ≤ 2 * H := by linarith
    nlinarith [sq_nonneg ‖S‖]
  have hMpos : 0 < M := by linarith
  have e1 : 12 * L * (M * s) / c = 12 * (L * (M * s) / c) := by ring
  have hLM : M ≤ L * M := by nlinarith
  rcases min_cases M (2 * M * s / c) with ⟨hm, _⟩ | ⟨hm, _⟩
  · have hm' : m = M := hm
    rw [hm'] at hmS
    have hX : ‖S‖ ^ 2 ≤ 8 * Y := by
      have : M * ‖S‖ ^ 2 ≤ M * (8 * Y) := by linarith
      exact le_of_mul_le_mul_left this hMpos
    rw [hY, e1] at hX
    linarith
  · have hm' : m = 2 * M * s / c := hm
    rw [hm'] at hmS
    have h1 : 2 * M * s / c * ‖S‖ ^ 2 * c = 2 * M * (s * ‖S‖ ^ 2) := by
      rw [show 2 * M * s / c * ‖S‖ ^ 2 * c = 2 * M * (s * ‖S‖ ^ 2) * (c / c) by ring,
        div_self hc.ne', mul_one]
    have h2 := mul_le_mul_of_nonneg_right hmS hc.le
    rw [h1] at h2
    have hcY : c * Y = 4 * M * c + 12 * L * (M * s) := by
      rw [hY, mul_add, show c * (12 * L * (M * s) / c) = 12 * L * (M * s) * (c / c) by ring,
        div_self hc.ne', mul_one]; ring
    have h3 : 8 * M * Y * c = 2 * M * (s * (16 * s * c + 48 * L * M)) := by
      calc 8 * M * Y * c = 8 * M * (c * Y) := by ring
        _ = 8 * M * (4 * M * c + 12 * L * (M * s)) := by rw [hcY]
        _ = 2 * M * (s * (16 * s * c + 48 * L * M)) := by
          rw [show 8 * M * (4 * M * c + 12 * L * (M * s)) =
            2 * M * (16 * M * c + 48 * L * M * s) by ring, ← hss]; ring
    rw [h3] at h2
    have h4 : s * ‖S‖ ^ 2 ≤ s * (16 * s * c + 48 * L * M) :=
      le_of_mul_le_mul_left h2 (by linarith)
    have hX' : ‖S‖ ^ 2 ≤ 16 * s * c + 48 * L * M := le_of_mul_le_mul_left h4 (by linarith)
    linarith

theorem norm_sq_sum_expPhase_sqrt_le (c γ M : ℝ) (hc : c ≠ 0) (hM : 1 ≤ M) (a b : ℕ)
    (ha : M ≤ a + 1) (hb : (b : ℝ) ≤ 2 * M) :
    ‖∑ n ∈ Ioc a b, expPhase (c * 𝒜         n + γ * n)‖ ^ 2 ≤
      100 * ((1 + 𝒢        M) * M + (1 + 𝒢        M) * (M * 𝒜         M) / |c| +
        |c| * 𝒜         M) := by
  rcases hc.lt_or_gt with h | h
  · rw [abs_of_neg h]
    have := norm_sq_sum_expPhase_sqrt_le_of_pos (-c) (-γ) M (by linarith) hM a b ha hb
    rw [← norm_sum_expPhase_neg] at this
    convert this using 4
    ring_nf
  · rw [abs_of_pos h]
    exact norm_sq_sum_expPhase_sqrt_le_of_pos c γ M h hM a b ha hb

theorem rpow_sq_eq {x : ℝ} (hx : 0 ≤ x) (p : ℝ) : (x ^ p) ^ 2 = x ^ (2 * p) := by
  rw [← 𝔀                , ← 𝓑             hx]; ring_nf

theorem norm_sum_expPhase_sqrt_le (c γ X : ℝ) (hc : c ≠ 0) (hX : 1 ≤ X) (a b : ℕ)
    (hb : (b : ℝ) ≤ X) :
    ‖∑ n ∈ Ioc a b, expPhase (c * 𝒜         n + γ * n)‖ ≤
      20 * (1 + 𝒢        X) ^ 2 * (X ^ (1 / 2 : ℝ) + X ^ (3 / 4 : ℝ) * |c| ^ (-1 / 2 : ℝ) +
        |c| ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ)) := by
  set L := 1 + 𝒢        X with hLdef
  have hL : 1 ≤ L := by have := 𝓎               hX; linarith
  have hX0 : 0 ≤ X := by linarith
  have hc0 : 0 < |c| := abs_pos.2 hc
  set u := X ^ (1 / 2 : ℝ) with hu
  set v := X ^ (3 / 4 : ℝ) * |c| ^ (-1 / 2 : ℝ) with hv
  set w := |c| ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ) with hw
  have hsX : 𝒜         X = u := by rw [hu, 𝓇                ]
  have hu1 : 1 ≤ u := by rw [← hsX]; exact 𝔭.2                hX
  have hv0 : 0 ≤ v := by positivity
  have hw0 : 0 ≤ w := by positivity
  have hu2 : u ^ 2 = X := by rw [← hsX]; exact 𝓠            hX0
  have hv2 : v ^ 2 = X * 𝒜         X / |c| := by
    rw [hv, mul_pow, rpow_sq_eq hX0, rpow_sq_eq hc0.le, 𝓇                ,
      show (2 : ℝ) * (3 / 4) = 1 + 1 / 2 by norm_num, 𝓍             (by linarith),
      𝓣            , show (2 : ℝ) * (-1 / 2) = -1 by norm_num, č                ]
    ring
  have hw2 : w ^ 2 = |c| * 𝒜         X := by
    rw [hw, mul_pow, rpow_sq_eq hX0, rpow_sq_eq hc0.le, 𝓇                ]
    norm_num
  set B := 10 * L * (u + v + w) with hB
  have hB1 : 1 ≤ B := by
    have : 1 ≤ L * u := by nlinarith
    nlinarith
  clear_value B
  clear_value u v w L
  have hblk : ∀ a' b', a ≤ a' → b' ≤ b → b' ≤ 2 * a' + 1 →
      ‖∑ n ∈ Ioc a' b', expPhase (c * 𝒜         n + γ * n)‖ ≤ B := by
    intro a' b' _ hb' hb2
    by_cases hb1 : b' ≤ 1
    · refine (norm_sum_expPhase_le_card _ _).trans ?_
      have : (Ioc a' b').card ≤ 1 := by rw [𝔜           ]; omega
      have : ((Ioc a' b').card : ℝ) ≤ 1 := by exact_mod_cast this
      linarith
    rw [not_le] at hb1
    set M : ℝ := (b' : ℝ) / 2 with hM
    have hb'r : (2 : ℝ) ≤ b' := by exact_mod_cast hb1
    have hM1 : 1 ≤ M := by rw [hM]; linarith
    have hb2r : (b' : ℝ) ≤ 2 * a' + 1 := by exact_mod_cast hb2
    have ha' : M ≤ a' + 1 := by rw [hM]; linarith
    have hbM : (b' : ℝ) ≤ 2 * M := by rw [hM]; linarith
    have hb'X : (b' : ℝ) ≤ X := le_trans (by exact_mod_cast hb') hb
    have hMX : M ≤ X := by rw [hM]; linarith
    have hE := norm_sq_sum_expPhase_sqrt_le c γ M hc hM1 a' b' ha' hbM
    have hLM : 1 + 𝒢        M ≤ L := by
      have := 𝓃               (by linarith) hMX; linarith
    have hLM0 : 0 ≤ 1 + 𝒢        M := by have := 𝓎               hM1; linarith
    have hsM : 𝒜         M ≤ 𝒜         X := 𝒽                 hMX
    have hsM0 := 𝓅                M
    have hsX0 := 𝓅                X
    have h1 : (1 + 𝒢        M) * M ≤ L * X := mul_le_mul hLM hMX (by linarith) (by linarith)
    have h2 : (1 + 𝒢        M) * (M * 𝒜         M) / |c| ≤ L * (X * 𝒜         X) / |c| := by
      gcongr
    have h3 : |c| * 𝒜         M ≤ L * (|c| * 𝒜         X) := by
      have : |c| * 𝒜         M ≤ |c| * 𝒜         X := by gcongr
      nlinarith [mul_nonneg hc0.le hsX0]
    have hsq : ‖∑ n ∈ Ioc a' b', expPhase (c * 𝒜         n + γ * n)‖ ^ 2 ≤ B ^ 2 := by
      refine hE.trans ?_
      have : 100 * (L * X + L * (X * 𝒜         X) / |c| + L * (|c| * 𝒜         X)) ≤ B ^ 2 := by
        have e : L * X + L * (X * 𝒜         X) / |c| + L * (|c| * 𝒜         X) =
            L * (u ^ 2 + v ^ 2 + w ^ 2) := by rw [hu2, hv2, hw2]; ring
        rw [hB, e]
        have hLL : L ≤ L ^ 2 := by nlinarith
        have hu0 : (0 : ℝ) ≤ u := by linarith
        have hQ : u ^ 2 + v ^ 2 + w ^ 2 ≤ (u + v + w) ^ 2 := by
          have : (u + v + w) ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 + 2 * (u * v + v * w + u * w) := by ring
          rw [this]
          have := mul_nonneg hu0 hv0
          have := mul_nonneg hv0 hw0
          have := mul_nonneg hu0 hw0
          linarith
        calc 100 * (L * (u ^ 2 + v ^ 2 + w ^ 2)) ≤ 100 * (L ^ 2 * (u + v + w) ^ 2) := by
              gcongr 100 * ?_
              exact mul_le_mul hLL hQ (by positivity) (by positivity)
          _ = (10 * L * (u + v + w)) ^ 2 := by ring
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by linarith) two_ne_zero).1 hsq
  have hB0 : 0 ≤ B := by linarith
  have hdy := norm_sum_Ioc_le_of_dyadic (fun n : ℕ => expPhase (c * 𝒜         n + γ * n)) a b B
    hB0 hblk
  have hlog := natLog_two_add_one_le b X hb hX
  rw [← hLdef] at hlog
  calc _ ≤ ((Nat.log 2 b : ℝ) + 1) * B := hdy
    _ ≤ 2 * L * B := by gcongr
    _ = 20 * L ^ 2 * (u + v + w) := by rw [hB]; ring

end Formalization.ExpSum

end Formalization_ExpSum_VanDerCorput

/- Formalization.ExpSum.Vaughan -/
section Formalization_ExpSum_Vaughan

namespace Formalization.ExpSum

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable def truncLE (f : ArithmeticFunction ℝ) (Y : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if (n : ℝ) ≤ Y then f n else 0, by simp⟩

theorem truncLE_apply (f : ArithmeticFunction ℝ) (Y : ℝ) (n : ℕ) :
    truncLE f Y n = if (n : ℝ) ≤ Y then f n else 0 := (rfl)

theorem abs_truncLE_le (f : ArithmeticFunction ℝ) (Y : ℝ) (n : ℕ) :
    |truncLE f Y n| ≤ |f n| := by
  rw [truncLE_apply]; split_ifs <;> simp

theorem truncLE_eq_zero (f : ArithmeticFunction ℝ) {Y : ℝ} {n : ℕ} (h : Y < n) :
    truncLE f Y n = 0 := by
  rw [truncLE_apply, if_neg (not_le.2 h)]

theorem truncLE_eq_self (f : ArithmeticFunction ℝ) {Y : ℝ} {n : ℕ} (h : (n : ℝ) ≤ Y) :
    truncLE f Y n = f n := by
  rw [truncLE_apply, if_pos h]

theorem arithmeticFunction_sub_apply (f g : ArithmeticFunction ℝ) (n : ℕ) :
    (f - g) n = f n - g n := (rfl)

theorem vaughan_identity (U V : ℝ) :
    (Λ : ArithmeticFunction ℝ) = truncLE Λ U + truncLE (μ : ArithmeticFunction ℝ) V * log -
      truncLE Λ U * truncLE (μ : ArithmeticFunction ℝ) V * (ζ : ArithmeticFunction ℝ) +
      (Λ - truncLE Λ U) * (((μ : ArithmeticFunction ℝ) - truncLE (μ : ArithmeticFunction ℝ) V) *
        (ζ : ArithmeticFunction ℝ)) := by
  have h1 : ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) = 1 :=
    coe_moebius_mul_coe_zeta
  have h2 : (Λ * (ζ : ArithmeticFunction ℝ)) = log := vonMangoldt_mul_zeta
  linear_combination (truncLE Λ U - Λ) * h1 + truncLE (μ : ArithmeticFunction ℝ) V * h2

theorem sum_Ioc_mul_weight (f g : ArithmeticFunction ℝ) (F : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, ((f * g) n : ℂ) * F n =
      ∑ d ∈ Ioc 0 N, (f d : ℂ) * ∑ m ∈ Ioc 0 (N / d), (g m : ℂ) * F (d * m) := by
  simp only [mul_apply]
  push_cast
  simp_rw [sum_mul]
  trans ∑ n ∈ Ioc 0 N, ∑ x ∈ (Ioc 0 N ×ˢ Ioc 0 N).filter (fun x => x.1 * x.2 = n),
      (f x.1 : ℂ) * g x.2 * F (x.1 * x.2)
  · refine sum_congr rfl fun n hn => ?_
    simp only [mem_Ioc] at hn
    rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le hn.1.ne' hn.2]
    refine sum_congr rfl fun x hx => ?_
    rw [(mem_filter.1 hx).2]
  · simp_rw [sum_filter]
    rw [sum_comm, sum_product]
    refine sum_congr rfl fun d hd => ?_
    rw [mul_sum]
    simp_rw [sum_ite_eq]
    rw [← sum_filter]
    refine sum_congr ?_ fun m _ => by ring
    ext m
    simp only [mem_filter, mem_Ioc] at hd ⊢
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨h1, (𝓧                     hd.1).2 (by linarith [h4, 𝕩            d m])⟩
    · rintro ⟨h1, h2⟩
      have h4 : d * m ≤ N := by
        have := (𝓧                     hd.1).1 h2; linarith [𝕩            d m]
      refine ⟨⟨h1, le_trans h2 (𝕀               _ _)⟩, İ           hd.1 h1, h4⟩

theorem abs_moebius_real_le_one (n : ℕ) : |(μ : ArithmeticFunction ℝ) n| ≤ 1 := by
  rw [intCoe_apply]
  exact_mod_cast abs_moebius_le_one

theorem abs_truncLE_vonMangoldt_mul_truncLE_moebius_le (U V : ℝ) (r : ℕ) :
    |(truncLE Λ U * truncLE (μ : ArithmeticFunction ℝ) V) r| ≤ 𝒢        r := by
  rw [mul_apply, ← vonMangoldt_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Nat.sum_divisorsAntidiagonal (fun i j => |truncLE Λ U i * truncLE (μ : _) V j|)]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  have h1 := abs_truncLE_le Λ U i
  have h2 := (abs_truncLE_le (μ : ArithmeticFunction ℝ) V (r / i)).trans
    (abs_moebius_real_le_one _)
  rw [abs_of_nonneg vonMangoldt_nonneg] at h1
  calc |truncLE Λ U i| * |truncLE (μ : ArithmeticFunction ℝ) V (r / i)| ≤ Λ i * 1 :=
        mul_le_mul h1 h2 (abs_nonneg _) vonMangoldt_nonneg
    _ = Λ i := mul_one _

theorem truncLE_vonMangoldt_mul_truncLE_moebius_eq_zero {U V : ℝ} (hU : 0 ≤ U)
    {r : ℕ} (hr : U * V < r) :
    (truncLE Λ U * truncLE (μ : ArithmeticFunction ℝ) V) r = 0 := by
  rw [mul_apply]
  refine sum_eq_zero fun x hx => ?_
  rw [Nat.mem_divisorsAntidiagonal] at hx
  by_cases h1 : (x.1 : ℝ) ≤ U
  · by_cases h2 : (x.2 : ℝ) ≤ V
    · exfalso
      have : (r : ℝ) = x.1 * x.2 := by rw [← hx.1]; push_cast; ring
      have : (x.1 : ℝ) * x.2 ≤ U * V := mul_le_mul h1 h2 (by positivity) hU
      linarith
    · rw [truncLE_eq_zero _ (not_le.1 h2), mul_zero]
  · rw [truncLE_eq_zero _ (not_le.1 h1), zero_mul]

theorem moebius_sub_truncLE_mul_zeta_apply (V : ℝ) (m : ℕ) :
    (((μ : ArithmeticFunction ℝ) - truncLE (μ : ArithmeticFunction ℝ) V) *
      (ζ : ArithmeticFunction ℝ)) m =
      ∑ i ∈ m.divisors,
        ((μ : ArithmeticFunction ℝ) i - truncLE (μ : ArithmeticFunction ℝ) V i) := by
  rw [coe_mul_zeta_apply]
  rfl

theorem abs_moebius_sub_truncLE_mul_zeta_le (V : ℝ) (m : ℕ) :
    |(((μ : ArithmeticFunction ℝ) - truncLE (μ : ArithmeticFunction ℝ) V) *
      (ζ : ArithmeticFunction ℝ)) m| ≤ (m.divisors.card : ℝ) := by
  rw [moebius_sub_truncLE_mul_zeta_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ i ∈ m.divisors, |(μ : ArithmeticFunction ℝ) i -
      truncLE (μ : ArithmeticFunction ℝ) V i| ≤ 1 := by
    intro i _
    rw [truncLE_apply]
    split_ifs
    · simp
    · rw [sub_zero]; exact abs_moebius_real_le_one i
  refine (sum_le_sum this).trans ?_
  simp

theorem moebius_sub_truncLE_mul_zeta_eq_zero {V : ℝ} {m : ℕ} (hm : (m : ℝ) ≤ V) :
    (((μ : ArithmeticFunction ℝ) - truncLE (μ : ArithmeticFunction ℝ) V) *
      (ζ : ArithmeticFunction ℝ)) m = 0 := by
  rw [moebius_sub_truncLE_mul_zeta_apply]
  refine sum_eq_zero fun i hi => ?_
  have hi' : i ≤ m := Nat.divisor_le hi
  have : (i : ℝ) ≤ V := le_trans (by exact_mod_cast hi') hm
  rw [truncLE_eq_self _ this, sub_self]

theorem sum_card_divisors_le (R : ℕ) :
    (∑ m ∈ Ioc 0 R, (m.divisors.card : ℝ)) ≤ R * (1 + 𝒢        R) := by
  have h := sum_Ioc_sigma0_eq_sum_div R
  simp only [sigma_zero_apply] at h
  have h' : (∑ m ∈ Ioc 0 R, (m.divisors.card : ℝ)) = ∑ n ∈ Ioc 0 R, ((R / n : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [h']
  calc ∑ n ∈ Ioc 0 R, ((R / n : ℕ) : ℝ) ≤ ∑ n ∈ Ioc 0 R, (R : ℝ) / n :=
        sum_le_sum fun n _ => ğ              
    _ = R * ∑ n ∈ Ioc 0 R, (1 : ℝ) / n := by rw [mul_sum]; simp [div_eq_mul_inv]
    _ ≤ R * (1 + 𝒢        R) := by
        gcongr
        have hh := harmonic_le_one_add_log R
        have : ((harmonic R : ℚ) : ℝ) = ∑ n ∈ Ioc 0 R, (1 : ℝ) / n := by
          rw [harmonic_eq_sum_Icc]
          push_cast
          rw [show Icc 1 R = Ioc 0 R by ext; simp; omega]
          simp
        rw [← this]; exact hh

theorem card_divisors_le_two_mul_sqrt (m : ℕ) :
    (m.divisors.card : ℝ) ≤ 2 * 𝒜         m := by
  classical
  set A := m.divisors.filter (fun d => d * d ≤ m) with hA
  set B := m.divisors.filter (fun d => ¬ d * d ≤ m) with hB
  have hsplit : m.divisors.card = A.card + B.card := (card_filter_add_card_filter_not _).symm
  have hAcard : A.card ≤ 𝓮        m := by
    calc A.card ≤ (Icc 1 (𝓮        m)).card := by
          apply card_le_card
          intro d hd
          rw [hA, mem_filter, 𝔱               ] at hd
          rw [mem_Icc]
          refine ⟨Nat.pos_of_dvd_of_pos hd.1.1 (𝓦                  hd.1.2), ?_⟩
          exact Ĳ.2           hd.2
      _ = 𝓮        m := by simp
  have hBcard : B.card ≤ A.card := by
    apply card_le_card_of_injOn (fun d => m / d)
    · intro d hd
      rw [𝓻             , hB, mem_filter, 𝔱               ] at hd
      rw [𝓻             , hA, mem_filter, 𝔱               ]
      obtain ⟨⟨⟨e, he⟩, hm0⟩, hdd⟩ := hd
      have hd0 : 0 < d := 𝓦                  (by rintro rfl; rw [zero_mul] at he; exact hm0 he)
      have hmd : m / d = e := by rw [he]; exact 𝔴                       e hd0
      change (m / d ∣ m ∧ m ≠ 0) ∧ m / d * (m / d) ≤ m
      rw [hmd]
      refine ⟨⟨⟨d, by rw [he, 𝕩           ]⟩, hm0⟩, ?_⟩
      rw [not_le] at hdd
      have hed : e < d := by
        by_contra hc; rw [not_lt] at hc
        have : d * d ≤ d * e := 𝕘                   d hc
        rw [← he] at this; omega
      have : e * e ≤ d * e := Ć                    e hed.le
      rw [he]; linarith [𝕩            d e]
    · intro d₁ hd₁ d₂ hd₂ heq
      rw [𝓻             , hB, mem_filter, 𝔱               ] at hd₁ hd₂
      have heq' : m / d₁ = m / d₂ := heq
      rw [← Ę                hd₁.1.1 hd₁.1.2, heq', Ę                hd₂.1.1 hd₂.1.2]
  have hsq : (𝓮        m : ℝ) ≤ 𝒜         m := 𝔟                         
  have : (m.divisors.card : ℝ) ≤ 2 * 𝓮        m := by
    have : m.divisors.card ≤ 2 * 𝓮        m := by omega
    exact_mod_cast this
  linarith

end Formalization.ExpSum

end Formalization_ExpSum_Vaughan

/- Formalization.ExpSum.TypeOne -/
section Formalization_ExpSum_TypeOne

namespace Formalization.ExpSum

open Complex Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

noncomputable def sqrtPhase (α β : ℝ) (n : ℕ) : ℂ := expPhase (α * 𝒜         n + β * n)

theorem sqrtPhase_def (α β : ℝ) (n : ℕ) :
    sqrtPhase α β n = expPhase (α * 𝒜         n + β * n) := (rfl)

theorem sqrtPhase_mul (α β : ℝ) (d m : ℕ) :
    sqrtPhase α β (d * m) = expPhase ((α * 𝒜         d) * 𝒜         m + (β * d) * m) := by
  rw [sqrtPhase, Ĭ           , 𝔦             (𝒸               d)]
  congr 1; ring

theorem norm_sqrtPhase (α β : ℝ) (n : ℕ) : ‖sqrtPhase α β n‖ = 1 := norm_expPhase _

noncomputable def phaseConst (α : ℝ) : ℝ := 1 + |α| ^ (1 / 2 : ℝ) + |α| ^ (-1 / 2 : ℝ)

theorem one_le_phaseConst (α : ℝ) : 1 ≤ phaseConst α := by
  unfold phaseConst
  have := 𝓥                (abs_nonneg α) (1 / 2 : ℝ)
  have := 𝓥                (abs_nonneg α) (-1 / 2 : ℝ)
  linarith

theorem rpow_half_le_phaseConst (α : ℝ) : |α| ^ (1 / 2 : ℝ) ≤ phaseConst α := by
  unfold phaseConst
  have := 𝓥                (abs_nonneg α) (-1 / 2 : ℝ)
  linarith

theorem rpow_neg_half_le_phaseConst (α : ℝ) : |α| ^ (-1 / 2 : ℝ) ≤ phaseConst α := by
  unfold phaseConst
  have := 𝓥                (abs_nonneg α) (1 / 2 : ℝ)
  linarith

theorem norm_sum_sqrtPhase_mul_le (α β : ℝ) (hα : α ≠ 0) (N d : ℕ) (hd : 1 ≤ d) (hdN : d ≤ N)
    (a b : ℕ) (hb : b * d ≤ N) :
    ‖∑ m ∈ Ioc a b, sqrtPhase α β (d * m)‖ ≤
      20 * phaseConst α * (1 + 𝒢        N) ^ 2 * ((N : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ) +
        (N : ℝ) ^ (3 / 4 : ℝ) / d + (N : ℝ) ^ (1 / 4 : ℝ)) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdN' : (d : ℝ) ≤ N := by exact_mod_cast hdN
  have hN0 : (0 : ℝ) < N := by linarith
  have hc : α * 𝒜         d ≠ 0 := mul_ne_zero hα (𝓢.2             hd0).ne'
  have hX : (1 : ℝ) ≤ N / d := by rw [le_div_iff₀ hd0]; linarith
  have hbX : (b : ℝ) ≤ N / d := by
    rw [le_div_iff₀ hd0]; exact_mod_cast hb
  have hE := norm_sum_expPhase_sqrt_le (α * 𝒜         d) (β * d) (N / d) hc hX a b hbX
  simp_rw [sqrtPhase_mul]
  refine hE.trans ?_
  have hlog : 1 + 𝒢        (N / d) ≤ 1 + 𝒢        N := by
    have := 𝓃               (by positivity) (show (N : ℝ) / d ≤ N from
      div_le_self hN0.le (by exact_mod_cast hd))
    linarith
  have hlog0 : 0 ≤ 1 + 𝒢        (N / d) := by have := 𝓎               hX; linarith
  have hpc := one_le_phaseConst α
  have hpc1 := rpow_half_le_phaseConst α
  have hpc2 := rpow_neg_half_le_phaseConst α
  have hα0 : 0 < |α| := abs_pos.2 hα
  
  have hsd : 𝒜         d = (d : ℝ) ^ (1 / 2 : ℝ) := 𝓇                 _
  have habs : |α * 𝒜         d| = |α| * (d : ℝ) ^ (1 / 2 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (𝓅                _), hsd]
  have hT1 : ((N : ℝ) / d) ^ (1 / 2 : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ) :=
    𝕗             hN0.le hd0.le _
  have hT2 : ((N : ℝ) / d) ^ (3 / 4 : ℝ) * |α * 𝒜         d| ^ (-1 / 2 : ℝ) =
      |α| ^ (-1 / 2 : ℝ) * ((N : ℝ) ^ (3 / 4 : ℝ) / d) := by
    rw [habs, 𝕗             hN0.le hd0.le, 𝓸             hα0.le (by positivity),
      ← 𝓑             hd0.le]
    have h1 : (d : ℝ) ^ (3 / 4 : ℝ) = d * (d : ℝ) ^ (1 / 2 * (-1 / 2) : ℝ) := by
      rw [show (3 / 4 : ℝ) = 1 + 1 / 2 * (-1 / 2) by norm_num, 𝓍             hd0, 𝓣            ]
    rw [h1]
    have : (0 : ℝ) < (d : ℝ) ^ (1 / 2 * (-1 / 2) : ℝ) := by positivity
    field_simp
  have hT3 : |α * 𝒜         d| ^ (1 / 2 : ℝ) * ((N : ℝ) / d) ^ (1 / 4 : ℝ) =
      |α| ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [habs, 𝕗             hN0.le hd0.le, 𝓸             hα0.le (by positivity),
      ← 𝓑             hd0.le]
    have : (0 : ℝ) < (d : ℝ) ^ (1 / 4 : ℝ) := by positivity
    rw [show (1 / 2 * (1 / 2) : ℝ) = 1 / 4 by norm_num]
    field_simp
  rw [hT1, hT2, hT3]
  have hA : 0 ≤ (N : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hB : 0 ≤ (N : ℝ) ^ (3 / 4 : ℝ) / d := by positivity
  have hC : 0 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hsq : (1 + 𝒢        (N / d)) ^ 2 ≤ (1 + 𝒢        N) ^ 2 := by gcongr
  have hinner : (N : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ) +
      |α| ^ (-1 / 2 : ℝ) * ((N : ℝ) ^ (3 / 4 : ℝ) / d) + |α| ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)
      ≤ phaseConst α * ((N : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ) +
        (N : ℝ) ^ (3 / 4 : ℝ) / d + (N : ℝ) ^ (1 / 4 : ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_right hpc hA, mul_le_mul_of_nonneg_right hpc2 hB,
      mul_le_mul_of_nonneg_right hpc1 hC]
  calc 20 * (1 + 𝒢        (N / d)) ^ 2 * ((N : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ) +
        |α| ^ (-1 / 2 : ℝ) * ((N : ℝ) ^ (3 / 4 : ℝ) / d) +
          |α| ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ))
      ≤ 20 * (1 + 𝒢        N) ^ 2 * (phaseConst α * ((N : ℝ) ^ (1 / 2 : ℝ) /
          (d : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (3 / 4 : ℝ) / d + (N : ℝ) ^ (1 / 4 : ℝ))) := by
        gcongr
    _ = _ := by ring

theorem norm_sum_weight_mul_le (w : ℕ → ℝ) (G : ℕ → ℂ) (X : ℕ) (B : ℝ) (hw0 : 0 ≤ w 0)
    (hw : Monotone w) (hB : ∀ j ≤ X, ‖∑ m ∈ Ioc j X, G m‖ ≤ B) :
    ‖∑ m ∈ Ioc 0 X, (w m : ℂ) * G m‖ ≤ w X * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB X le_rfl)
  have hw' : ∀ m, w m = w 0 + ∑ j ∈ range m, (w (j + 1) - w j) := by
    intro m; rw [sum_range_sub]; ring
  have hid : ∑ m ∈ Ioc 0 X, (w m : ℂ) * G m = (w 0 : ℂ) * ∑ m ∈ Ioc 0 X, G m +
      ∑ j ∈ range X, ((w (j + 1) - w j : ℝ) : ℂ) * ∑ m ∈ Ioc j X, G m := by
    have : ∀ m, (w m : ℂ) * G m = (w 0 : ℂ) * G m +
        ∑ j ∈ range m, ((w (j + 1) - w j : ℝ) : ℂ) * G m := by
      intro m
      rw [hw' m, ← sum_mul, ← add_mul]
      push_cast; ring
    simp_rw [this, sum_add_distrib, ← mul_sum]
    congr 1
    rw [sum_comm' (t' := range X) (s' := fun j => Ioc j X)]
    · simp_rw [mul_sum]
    · intro m j
      simp only [mem_Ioc, mem_range]
      omega
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖(w 0 : ℂ) * ∑ m ∈ Ioc 0 X, G m‖ ≤ w 0 * B := by
    rw [norm_mul, 𝒱                , 𝒰                   hw0]
    exact mul_le_mul_of_nonneg_left (hB 0 (𝕹           _)) hw0
  have h2 : ‖∑ j ∈ range X, ((w (j + 1) - w j : ℝ) : ℂ) * ∑ m ∈ Ioc j X, G m‖ ≤
      ∑ j ∈ range X, (w (j + 1) - w j) * B := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    have hd : 0 ≤ w (j + 1) - w j := sub_nonneg.2 (hw (Nat.le_succ j))
    rw [norm_mul, 𝒱                , 𝒰                   hd]
    exact mul_le_mul_of_nonneg_left (hB j (by rw [mem_range] at hj; omega)) hd
  rw [← sum_mul, sum_range_sub] at h2
  linarith

theorem sum_Ioc_inv_sqrt_le (R : ℕ) :
    ∑ r ∈ Ioc 0 R, 1 / 𝒜         r ≤ 2 * 𝒜         R := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_Ioc_succ_top (𝕹           R)]
    have hs := 𝓅                (R : ℝ)
    have ht : 0 < 𝒜         ((R + 1 : ℕ) : ℝ) := 𝓢.2             (by positivity)
    have hs2 : 𝒜         (R : ℝ) ^ 2 = R := 𝓠            (by positivity)
    have ht2 : 𝒜         ((R + 1 : ℕ) : ℝ) ^ 2 = R + 1 := by
      rw [𝓠            (by positivity)]; push_cast; ring
    have key : 2 * 𝒜         R + 1 / 𝒜         ((R + 1 : ℕ) : ℝ) ≤
        2 * 𝒜         ((R + 1 : ℕ) : ℝ) := by
      rw [← sub_nonneg]
      have : 2 * 𝒜         ((R + 1 : ℕ) : ℝ) - (2 * 𝒜         R +
          1 / 𝒜         ((R + 1 : ℕ) : ℝ)) =
          (𝒜         ((R + 1 : ℕ) : ℝ) - 𝒜         R) ^ 2 / 𝒜         ((R + 1 : ℕ) : ℝ) := by
        field_simp
        linear_combination (-1 : ℝ) * hs2 + ht2
      rw [this]; positivity
    linarith

theorem sum_Ioc_ite_le (N : ℕ) {V C : ℝ} (hV : 0 ≤ V) (hC : 0 ≤ C) :
    ∑ d ∈ Ioc 0 N, (if (d : ℝ) ≤ V then C else 0) ≤ C * V := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  gcongr
  calc (((Ioc 0 N).filter fun d : ℕ => (d : ℝ) ≤ V).card : ℝ) ≤ ((Ioc 0 ⌊V⌋₊).card : ℝ) := by
        exact_mod_cast card_le_card (fun d hd => by
          rw [mem_filter, mem_Ioc] at hd
          rw [mem_Ioc]
          exact ⟨hd.1.1, 𝔂            hd.2⟩)
    _ ≤ V := by simp only [𝔜           , tsub_zero]; exact 𝓶            hV

theorem norm_typeOne_log_le (α β : ℝ) (hα : α ≠ 0) (N : ℕ) (V : ℝ) (hV : 0 ≤ V) :
    ‖∑ d ∈ Ioc 0 N, ((truncLE (μ : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
        ∑ m ∈ Ioc 0 (N / d), ((log m : ℝ) : ℂ) * sqrtPhase α β (d * m)‖ ≤
      60 * phaseConst α * (1 + 𝒢        N) ^ 3 * (N : ℝ) ^ (3 / 4 : ℝ) * V := by
  set L := 1 + 𝒢        N with hL
  have hL1 : 0 ≤ 𝒢        N := 𝓈                       N
  have hpc := one_le_phaseConst α
  set C := 60 * phaseConst α * L ^ 3 * (N : ℝ) ^ (3 / 4 : ℝ) with hC
  have hC0 : 0 ≤ C := by positivity
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ d ∈ Ioc 0 N, ‖((truncLE (μ : ArithmeticFunction ℝ) V d : ℝ) : ℂ) *
      ∑ m ∈ Ioc 0 (N / d), ((log m : ℝ) : ℂ) * sqrtPhase α β (d * m)‖ ≤
        if (d : ℝ) ≤ V then C else 0 := by
    intro d hd
    rw [mem_Ioc] at hd
    rw [norm_mul, 𝒱                , 𝒿               ]
    split_ifs with hdV
    · have hμ := (abs_truncLE_le (μ : ArithmeticFunction ℝ) V d).trans
        (abs_moebius_real_le_one d)
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_trans hd.1 hd.2)
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := by linarith
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd.1
      have htail : ∀ j ≤ N / d, ‖∑ m ∈ Ioc j (N / d), sqrtPhase α β (d * m)‖ ≤
          20 * phaseConst α * L ^ 2 * (3 * (N : ℝ) ^ (3 / 4 : ℝ)) := by
        intro j _
        refine (norm_sum_sqrtPhase_mul_le α β hα N d hd.1 hd.2 j (N / d)
          (𝔛                   N d)).trans ?_
        have h1 : (N : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
          calc (N : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
                div_le_self (by positivity) (𝕳                hd1 (by norm_num))
            _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) := 𝓁                                hN1 (by norm_num)
        have h2 : (N : ℝ) ^ (3 / 4 : ℝ) / d ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
          div_le_self (by positivity) hd1
        have h3 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) :=
          𝓁                                hN1 (by norm_num)
        gcongr
        linarith
      have hw0 : (0 : ℝ) ≤ 𝒢        ((0 : ℕ) : ℝ) := by simp
      have hmono : Monotone (fun m : ℕ => 𝒢        m) := by
        intro m n hmn
        rcases 𝓐                  m with h | h
        · subst h; simp only [CharP.cast_eq_zero, 𝔧            ]
          exact 𝓈                       n
        · exact 𝓃               (by exact_mod_cast h) (by exact_mod_cast hmn)
      have hA := norm_sum_weight_mul_le (fun m : ℕ => 𝒢        m)
        (fun m => sqrtPhase α β (d * m)) (N / d) _ hw0 hmono htail
      simp only [log_apply]
      have hlogd : 𝒢        ((N / d : ℕ) : ℝ) ≤ L := by
        have : 𝒢        ((N / d : ℕ) : ℝ) ≤ 𝒢        N := by
          rcases 𝓐                  (N / d) with h | h
          · rw [h]; simp only [CharP.cast_eq_zero, 𝔧            ]; exact hL1
          · exact 𝓃               (by exact_mod_cast h) (by exact_mod_cast 𝕀               N d)
        linarith
      have hlogd0 : 0 ≤ 𝒢        ((N / d : ℕ) : ℝ) := 𝓈                       _
      calc |truncLE (μ : ArithmeticFunction ℝ) V d| *
            ‖∑ m ∈ Ioc 0 (N / d), ((𝒢        m : ℝ) : ℂ) * sqrtPhase α β (d * m)‖
          ≤ 1 * (𝒢        ((N / d : ℕ) : ℝ) *
              (20 * phaseConst α * L ^ 2 * (3 * (N : ℝ) ^ (3 / 4 : ℝ)))) := by
            gcongr
        _ ≤ 1 * (L * (20 * phaseConst α * L ^ 2 * (3 * (N : ℝ) ^ (3 / 4 : ℝ)))) := by
            gcongr
        _ = C := by rw [hC]; ring
    · rw [truncLE_eq_zero _ (not_le.1 hdV), abs_zero, zero_mul]
  refine (sum_le_sum hterm).trans ?_
  exact sum_Ioc_ite_le N hV hC0

theorem norm_typeOne_le (α β : ℝ) (hα : α ≠ 0) (N : ℕ) (U V : ℝ) (hU : 0 ≤ U) (hV : 0 ≤ V) :
    ‖∑ r ∈ Ioc 0 N, (((truncLE Λ U * truncLE (μ : ArithmeticFunction ℝ) V) r : ℝ) : ℂ) *
        ∑ m ∈ Ioc 0 (N / r), (((ζ : ArithmeticFunction ℝ) m : ℝ) : ℂ) * sqrtPhase α β (r * m)‖ ≤
      20 * phaseConst α * (1 + 𝒢        N) ^ 3 * (2 * (N : ℝ) ^ (1 / 2 : ℝ) * 𝒜         (U * V) +
        (N : ℝ) ^ (3 / 4 : ℝ) * (1 + 𝒢        N) + (N : ℝ) ^ (1 / 4 : ℝ) * (U * V)) := by
  set L := 1 + 𝒢        N with hL
  have hL1 : 0 ≤ 𝒢        N := 𝓈                       N
  have hpc := one_le_phaseConst α
  set D := 20 * phaseConst α * L ^ 2 with hD
  have hD0 : 0 ≤ D := by positivity
  set f : ℕ → ℝ := fun r => L * (D * ((N : ℝ) ^ (1 / 2 : ℝ) * (1 / 𝒜         r) +
    (N : ℝ) ^ (3 / 4 : ℝ) * (1 / (r : ℝ)) + (N : ℝ) ^ (1 / 4 : ℝ))) with hf
  have hf0 : ∀ r, 0 ≤ f r := fun r => by positivity
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ r ∈ Ioc 0 N, ‖(((truncLE Λ U * truncLE (μ : ArithmeticFunction ℝ) V) r : ℝ) :
      ℂ) * ∑ m ∈ Ioc 0 (N / r), (((ζ : ArithmeticFunction ℝ) m : ℝ) : ℂ) *
        sqrtPhase α β (r * m)‖ ≤ if (r : ℝ) ≤ U * V then f r else 0 := by
    intro r hr
    rw [mem_Ioc] at hr
    rw [norm_mul, 𝒱                , 𝒿               ]
    split_ifs with hrUV
    · have hc := abs_truncLE_vonMangoldt_mul_truncLE_moebius_le U V r
      have hlogr : 𝒢        r ≤ L := by
        have := 𝓃               (by exact_mod_cast hr.1) (show (r : ℝ) ≤ N by exact_mod_cast hr.2)
        linarith
      have hζ : ∑ m ∈ Ioc 0 (N / r), (((ζ : ArithmeticFunction ℝ) m : ℝ) : ℂ) *
          sqrtPhase α β (r * m) = ∑ m ∈ Ioc 0 (N / r), sqrtPhase α β (r * m) := by
        refine sum_congr rfl fun m hm => ?_
        rw [mem_Ioc] at hm
        rw [natCoe_apply, zeta_apply, if_neg (by omega)]
        simp
      rw [hζ]
      have hin := norm_sum_sqrtPhase_mul_le α β hα N r hr.1 hr.2 0 (N / r)
        (𝔛                   N r)
      have hr0 : (0 : ℝ) < r := by exact_mod_cast hr.1
      have hsr : (r : ℝ) ^ (1 / 2 : ℝ) = 𝒜         r := (𝓇                 _).symm
      rw [hsr] at hin
      have e : D * ((N : ℝ) ^ (1 / 2 : ℝ) * (1 / 𝒜         r) +
          (N : ℝ) ^ (3 / 4 : ℝ) * (1 / (r : ℝ)) + (N : ℝ) ^ (1 / 4 : ℝ)) =
          20 * phaseConst α * L ^ 2 * ((N : ℝ) ^ (1 / 2 : ℝ) / 𝒜         r +
            (N : ℝ) ^ (3 / 4 : ℝ) / r + (N : ℝ) ^ (1 / 4 : ℝ)) := by
        rw [hD]; ring
      rw [hf]
      simp only
      rw [e]
      exact mul_le_mul (hc.trans hlogr) hin (norm_nonneg _) (by positivity)
    · rw [truncLE_vonMangoldt_mul_truncLE_moebius_eq_zero hU (not_le.1 hrUV), abs_zero,
        zero_mul]
  refine (sum_le_sum hterm).trans ?_
  
  set R := min ⌊U * V⌋₊ N with hR
  have hUV : 0 ≤ U * V := mul_nonneg hU hV
  have hsub : ∑ r ∈ Ioc 0 N, (if (r : ℝ) ≤ U * V then f r else 0) ≤ ∑ r ∈ Ioc 0 R, f r := by
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro r hr
      rw [mem_filter, mem_Ioc] at hr
      rw [mem_Ioc]
      exact ⟨hr.1.1, le_min (𝔂            hr.2) hr.1.2⟩
    · intro r _ _; exact hf0 r
  refine hsub.trans ?_
  have hRle : (R : ℝ) ≤ U * V :=
    le_trans (by exact_mod_cast min_le_left _ _) (𝓶            hUV)
  have hRN : R ≤ N := min_le_right _ _
  have hs1 := sum_Ioc_inv_sqrt_le R
  have hharm : ∑ r ∈ Ioc 0 R, (1 / (r : ℝ)) ≤ L := by
    have hh := harmonic_le_one_add_log R
    have : ((harmonic R : ℚ) : ℝ) = ∑ n ∈ Ioc 0 R, (1 : ℝ) / n := by
      rw [harmonic_eq_sum_Icc]
      push_cast
      rw [show Icc 1 R = Ioc 0 R by ext; simp; omega]
      simp
    rw [← this]
    have : 𝒢        R ≤ 𝒢        N := by
      rcases 𝓐                  R with h | h
      · rw [h]; simp only [CharP.cast_eq_zero, 𝔧            ]; exact hL1
      · exact 𝓃               (by exact_mod_cast h) (by exact_mod_cast hRN)
    linarith
  have hsqrt : 𝒜         R ≤ 𝒜         (U * V) := 𝒽                 hRle
  have hsum : ∑ r ∈ Ioc 0 R, f r = L * (D * ((N : ℝ) ^ (1 / 2 : ℝ) *
      ∑ r ∈ Ioc 0 R, 1 / 𝒜         r + (N : ℝ) ^ (3 / 4 : ℝ) * ∑ r ∈ Ioc 0 R, (1 / (r : ℝ)) +
        (N : ℝ) ^ (1 / 4 : ℝ) * R)) := by
    rw [hf]
    rw [← mul_sum, ← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,
      𝔜           , tsub_zero, nsmul_eq_mul]
    ring
  rw [hsum]
  have hN12 : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hN34 : (0 : ℝ) ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hN14 : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hL0 : 0 ≤ L := by linarith
  calc L * (D * ((N : ℝ) ^ (1 / 2 : ℝ) * ∑ r ∈ Ioc 0 R, 1 / 𝒜         r +
        (N : ℝ) ^ (3 / 4 : ℝ) * ∑ r ∈ Ioc 0 R, (1 / (r : ℝ)) + (N : ℝ) ^ (1 / 4 : ℝ) * R))
      ≤ L * (D * ((N : ℝ) ^ (1 / 2 : ℝ) * (2 * 𝒜         (U * V)) +
        (N : ℝ) ^ (3 / 4 : ℝ) * L + (N : ℝ) ^ (1 / 4 : ℝ) * (U * V))) := by
        gcongr
        linarith
    _ = _ := by rw [hD]; ring

end Formalization.ExpSum

end Formalization_ExpSum_TypeOne

/- Formalization.ExpSum.TypeTwo -/
section Formalization_ExpSum_TypeTwo

namespace Formalization.ExpSum

open Complex Finset ArithmeticFunction

theorem norm_sq_bilinear_le (u v : ℕ → ℝ) (F : ℕ → ℂ) (N a b R : ℕ)
    (hR : ∀ k ∈ Ioc a b, N / k ≤ R) :
    ‖∑ k ∈ Ioc a b, (u k : ℂ) * ∑ m ∈ Ioc 0 (N / k), (v m : ℂ) * F (k * m)‖ ^ 2 ≤
      (∑ k ∈ Ioc a b, u k ^ 2) * ∑ m₁ ∈ Ioc 0 R, ∑ m₂ ∈ Ioc 0 R, |v m₁| * |v m₂| *
        ‖∑ k ∈ (Ioc a b).filter (fun k => k * m₁ ≤ N ∧ k * m₂ ≤ N),
          F (k * m₁) * (starRingEnd ℂ) (F (k * m₂))‖ := by
  set B : ℕ → ℂ := fun k => ∑ m ∈ Ioc 0 (N / k), (v m : ℂ) * F (k * m) with hB
  have hB' : ∀ k ∈ Ioc a b, B k =
      ∑ m ∈ Ioc 0 R, if k * m ≤ N then (v m : ℂ) * F (k * m) else 0 := by
    intro k hk
    have hk' := mem_Ioc.1 hk
    have hk0 : 0 < k := by omega
    rw [← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext m
    simp only [mem_Ioc, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, h2.trans (hR k hk)⟩, by
        rw [mul_comm]; exact (𝓧                     hk0).1 h2⟩
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, (𝓧                     hk0).2 (by rw [mul_comm]; exact h3)⟩
  have hCS : ‖∑ k ∈ Ioc a b, (u k : ℂ) * B k‖ ^ 2 ≤
      (∑ k ∈ Ioc a b, u k ^ 2) * ∑ k ∈ Ioc a b, ‖B k‖ ^ 2 := by
    calc ‖∑ k ∈ Ioc a b, (u k : ℂ) * B k‖ ^ 2 ≤ (∑ k ∈ Ioc a b, |u k| * ‖B k‖) ^ 2 := by
          gcongr
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp
      _ ≤ (∑ k ∈ Ioc a b, |u k| ^ 2) * ∑ k ∈ Ioc a b, ‖B k‖ ^ 2 :=
          sum_mul_sq_le_sq_mul_sq _ _ _
      _ = _ := by simp only [sq_abs]
  have hexp : ((∑ k ∈ Ioc a b, ‖B k‖ ^ 2 : ℝ) : ℂ) =
      ∑ m₁ ∈ Ioc 0 R, ∑ m₂ ∈ Ioc 0 R, (v m₁ : ℂ) * (v m₂ : ℂ) *
        ∑ k ∈ (Ioc a b).filter (fun k => k * m₁ ≤ N ∧ k * m₂ ≤ N),
          F (k * m₁) * (starRingEnd ℂ) (F (k * m₂)) := by
    rw [𝕓                 ]
    have h1 : ∀ k ∈ Ioc a b, ((‖B k‖ ^ 2 : ℝ) : ℂ) =
        ∑ m₁ ∈ Ioc 0 R, ∑ m₂ ∈ Ioc 0 R, (if k * m₁ ≤ N then (v m₁ : ℂ) * F (k * m₁) else 0) *
          (starRingEnd ℂ) (if k * m₂ ≤ N then (v m₂ : ℂ) * F (k * m₂) else 0) := by
      intro k hk
      rw [show ((‖B k‖ ^ 2 : ℝ) : ℂ) = B k * (starRingEnd ℂ) (B k) by
        rw [ĉ               , 𝕽                        ], hB' k hk,
        map_sum, sum_mul_sum]
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun m₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun m₂ _ => ?_
    rw [mul_sum, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    by_cases h1 : k * m₁ ≤ N <;> by_cases h2 : k * m₂ ≤ N <;>
      simp [h1, h2, map_mul, 𝖓                  ]; ring
  have hBsum : ∑ k ∈ Ioc a b, ‖B k‖ ^ 2 ≤ ∑ m₁ ∈ Ioc 0 R, ∑ m₂ ∈ Ioc 0 R, |v m₁| * |v m₂| *
      ‖∑ k ∈ (Ioc a b).filter (fun k => k * m₁ ≤ N ∧ k * m₂ ≤ N),
        F (k * m₁) * (starRingEnd ℂ) (F (k * m₂))‖ := by
    have h0 : (0 : ℝ) ≤ ∑ k ∈ Ioc a b, ‖B k‖ ^ 2 := by positivity
    calc (∑ k ∈ Ioc a b, ‖B k‖ ^ 2 : ℝ) = ‖((∑ k ∈ Ioc a b,‖ B k‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [𝒱                , 𝒰                   h0]
      _ ≤ _ := by
          rw [hexp]
          refine (norm_sum_le _ _).trans (sum_le_sum fun m₁ _ => ?_)
          refine (norm_sum_le _ _).trans (sum_le_sum fun m₂ _ => ?_)
          rw [norm_mul, norm_mul, 𝒱                , 𝒱                , 𝒿               ,
            𝒿               ]
  refine hCS.trans ?_
  gcongr

theorem sqrtPhase_mul_conj (α β : ℝ) (k m₁ m₂ : ℕ) :
    sqrtPhase α β (k * m₁) * (starRingEnd ℂ) (sqrtPhase α β (k * m₂)) =
      expPhase ((α * (𝒜         m₁ - 𝒜         m₂)) * 𝒜         k +
        (β * ((m₁ : ℝ) - m₂)) * k) := by
  rw [sqrtPhase_def, sqrtPhase_def, ← expPhase_sub]
  congr 1
  push_cast
  rw [𝔦             (𝒸               k), 𝔦             (𝒸               k)]
  ring

theorem filter_Ioc_mul_le (a b N m₁ m₂ : ℕ) (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    (Ioc a b).filter (fun k => k * m₁ ≤ N ∧ k * m₂ ≤ N) =
      Ioc a (min b (min (N / m₁) (N / m₂))) := by
  ext k
  simp only [mem_filter, mem_Ioc, le_min_iff]
  rw [𝓧                     h₁, 𝓧                     h₂]
  tauto

theorem rpow_mul_rpow_le_of_mul_le {N X R : ℝ} (hX : 0 < X) (hR0 : 0 ≤ R)
    (hRX : R * X ≤ 2 * N) (p q : ℝ) (hp : 0 ≤ p) (hp3 : p ≤ 3) :
    X ^ q * R ^ p ≤ 8 * N ^ p * X ^ (q - p) := by
  have hN : 0 ≤ N := by nlinarith
  have hR : R ≤ 2 * N / X := by rw [le_div_iff₀ hX]; exact hRX
  have h1 : R ^ p ≤ (2 * N / X) ^ p := 𝕤                 hR0 hR hp
  rw [𝕗             (by linarith) hX.le, 𝓸             (by norm_num) hN] at h1
  have h2 : (2 : ℝ) ^ p ≤ 8 := by
    calc (2 : ℝ) ^ p ≤ 2 ^ (3 : ℝ) := 𝓁                                (by norm_num) hp3
      _ = 8 := by norm_num
  have hXq : 0 ≤ X ^ q := by positivity
  have hXp : 0 < X ^ p := by positivity
  calc X ^ q * R ^ p ≤ X ^ q * (2 ^ p * N ^ p / X ^ p) := by gcongr
    _ ≤ X ^ q * (8 * N ^ p / X ^ p) := by gcongr
    _ = 8 * N ^ p * X ^ (q - p) := by rw [Real.rpow_sub hX]; field_simp

theorem typeTwo_exponent_bound {N X R : ℝ} (hN : 1 ≤ N) (hXlo : N ^ (3 / 5 : ℝ) ≤ X)
    (hXhi : X ≤ 2 * N ^ (9 / 10 : ℝ)) (hR0 : 0 ≤ R) (hRX : R * X ≤ 2 * N) :
    X * (X * (2 * 𝒜         R * R)) + X * R ^ 2 * (X ^ (1 / 2 : ℝ) +
      X ^ (3 / 4 : ℝ) * R ^ (1 / 4 : ℝ) + X ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ)) ≤
        100 * N ^ (39 / 20 : ℝ) := by
  have hN0 : 0 < N := by linarith
  have hX : 0 < X := lt_of_lt_of_le (by positivity) hXlo
  have hpos : ∀ e : ℝ, 0 ≤ e → e ≤ 1 → X ^ e ≤ 2 * N ^ (9 / 10 * e) := by
    intro e he0 he1
    calc X ^ e ≤ (2 * N ^ (9 / 10 : ℝ)) ^ e := 𝕤                 hX.le hXhi he0
      _ = 2 ^ e * N ^ (9 / 10 * e) := by
          rw [𝓸             (by norm_num) (by positivity), ← 𝓑             hN0.le]
      _ ≤ 2 * N ^ (9 / 10 * e) := by
          gcongr
          calc (2 : ℝ) ^ e ≤ 2 ^ (1 : ℝ) := 𝓁                                (by norm_num) he1
            _ = 2 := 𝓣             2
  have hneg : ∀ e : ℝ, e ≤ 0 → X ^ e ≤ N ^ (3 / 5 * e) := by
    intro e he
    calc X ^ e ≤ (N ^ (3 / 5 : ℝ)) ^ e := 𝕿                           (by positivity) hXlo he
      _ = N ^ (3 / 5 * e) := by rw [← 𝓑             hN0.le]
  have hmono : ∀ c : ℝ, c ≤ 39 / 20 → N ^ c ≤ N ^ (39 / 20 : ℝ) := fun c hc =>
    𝓁                                hN hc
  have hT := rpow_mul_rpow_le_of_mul_le hX hR0 hRX
  
  have e1 : X * (X * (2 * 𝒜         R * R)) = 2 * (X ^ (2 : ℝ) * R ^ (3 / 2 : ℝ)) := by
    rw [𝕖            , show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      𝖀              hR0 (by norm_num), 𝓣            , 𝓇                ]; ring
  have e2 : X * R ^ 2 * X ^ (1 / 2 : ℝ) = X ^ (3 / 2 : ℝ) * R ^ (2 : ℝ) := by
    rw [𝕖            , show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, 𝓍             hX,
      𝓣            ]; ring
  have e3 : X * R ^ 2 * (X ^ (3 / 4 : ℝ) * R ^ (1 / 4 : ℝ)) =
      X ^ (7 / 4 : ℝ) * R ^ (9 / 4 : ℝ) := by
    rw [show (7 / 4 : ℝ) = 1 + 3 / 4 by norm_num, 𝓍             hX, 𝓣            ,
      show (9 / 4 : ℝ) = 2 + 1 / 4 by norm_num, 𝖀              hR0 (by norm_num),
      𝕖            ]; ring
  have e4 : X * R ^ 2 * (X ^ (1 / 4 : ℝ) * R ^ (1 / 4 : ℝ)) =
      X ^ (5 / 4 : ℝ) * R ^ (9 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, 𝓍             hX, 𝓣            ,
      show (9 / 4 : ℝ) = 2 + 1 / 4 by norm_num, 𝖀              hR0 (by norm_num),
      𝕖            ]; ring
  have t1 : X ^ (2 : ℝ) * R ^ (3 / 2 : ℝ) ≤ 16 * N ^ (39 / 20 : ℝ) := by
    refine (hT (3 / 2) 2 (by norm_num) (by norm_num)).trans ?_
    rw [show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num]
    have := hpos (1 / 2) (by norm_num) (by norm_num)
    calc 8 * N ^ (3 / 2 : ℝ) * X ^ (1 / 2 : ℝ)
        ≤ 8 * N ^ (3 / 2 : ℝ) * (2 * N ^ (9 / 10 * (1 / 2) : ℝ)) := by
          gcongr
      _ = 16 * N ^ (39 / 20 : ℝ) := by
          rw [show 8 * N ^ (3 / 2 : ℝ) * (2 * N ^ (9 / 10 * (1 / 2) : ℝ)) =
            16 * (N ^ (3 / 2 : ℝ) * N ^ (9 / 10 * (1 / 2) : ℝ)) by ring, ← 𝓍             hN0]
          norm_num
  have tneg : ∀ p q : ℝ, 0 ≤ p → p ≤ 3 → q - p ≤ 0 → p + 3 / 5 * (q - p) ≤ 39 / 20 →
      X ^ q * R ^ p ≤ 8 * N ^ (39 / 20 : ℝ) := by
    intro p q hp hp3 hqp hsum
    refine (hT p q hp hp3).trans ?_
    calc 8 * N ^ p * X ^ (q - p) ≤ 8 * N ^ p * N ^ (3 / 5 * (q - p)) := by
          gcongr; exact hneg _ hqp
      _ = 8 * N ^ (p + 3 / 5 * (q - p)) := by rw [mul_assoc, ← 𝓍             hN0]
      _ ≤ 8 * N ^ (39 / 20 : ℝ) := by have := hmono _ hsum; linarith
  have t2 := tneg 2 (3 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t3 := tneg (9 / 4) (7 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have t4 := tneg (9 / 4) (5 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [e1, mul_add, mul_add, e2, e3, e4]
  have hsum := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left t1 (by norm_num : (0 : ℝ) ≤ 2)) t2) t3) t4
  have hNp : 0 ≤ N ^ (39 / 20 : ℝ) := by positivity
  refine le_trans (le_of_eq ?_) (hsum.trans ?_)
  · ring
  · linarith

theorem sqrt_sub_sqrt_bounds {m₁ m₂ R : ℕ} (h1 : 1 ≤ m₁) (h1R : m₁ ≤ R) (h2R : m₂ ≤ R)
    (hne : m₁ ≠ m₂) :
    1 / (2 * 𝒜         R) ≤ |𝒜         m₁ - 𝒜         m₂| ∧
      |𝒜         m₁ - 𝒜         m₂| ≤ 𝒜         R := by
  have hs1 := 𝓅                (m₁ : ℝ)
  have hs2 := 𝓅                (m₂ : ℝ)
  have hs1R : 𝒜         m₁ ≤ 𝒜         R := 𝒽                 (by exact_mod_cast h1R)
  have hs2R : 𝒜         m₂ ≤ 𝒜         R := 𝒽                 (by exact_mod_cast h2R)
  have hs1p : 0 < 𝒜         m₁ := 𝓢.2             (by exact_mod_cast h1)
  have e1 := 𝓠            (𝒸               m₁ : (0 : ℝ) ≤ m₁)
  have e2 := 𝓠            (𝒸               m₂ : (0 : ℝ) ≤ m₂)
  constructor
  · have hdiff : (1 : ℝ) ≤ |(m₁ : ℝ) - m₂| := by
      rcases lt_or_gt_of_ne hne with h | h
      · have : (m₁ : ℝ) + 1 ≤ m₂ := by exact_mod_cast h
        rw [abs_of_neg (by linarith)]; linarith
      · have : (m₂ : ℝ) + 1 ≤ m₁ := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; linarith
    have hprod : |𝒜         m₁ - 𝒜         m₂| * (𝒜         m₁ + 𝒜         m₂) =
        |(m₁ : ℝ) - m₂| := by
      rw [← abs_of_nonneg (by linarith : 0 ≤ 𝒜         m₁ + 𝒜         m₂), ← abs_mul]
      congr 1
      linear_combination e1 - e2
    have hpos : 0 < 𝒜         m₁ + 𝒜         m₂ := by linarith
    rw [div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg (𝒜         m₁ - 𝒜         m₂)]
  · rw [abs_sub_le_iff]; constructor <;> linarith

theorem norm_typeTwo_inner_le (α β : ℝ) (hα : α ≠ 0) (N a b R m₁ m₂ : ℕ) (hb1 : 1 ≤ b)
    (hbN : b ≤ N) (h1 : 1 ≤ m₁) (h1R : m₁ ≤ R) (h2 : 1 ≤ m₂) (h2R : m₂ ≤ R) (hne : m₁ ≠ m₂) :
    ‖∑ k ∈ (Ioc a b).filter (fun k => k * m₁ ≤ N ∧ k * m₂ ≤ N),
        sqrtPhase α β (k * m₁) * (starRingEnd ℂ) (sqrtPhase α β (k * m₂))‖ ≤
      40 * phaseConst α * (1 + 𝒢        N) ^ 2 * ((b : ℝ) ^ (1 / 2 : ℝ) +
        (b : ℝ) ^ (3 / 4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ) +
          (b : ℝ) ^ (1 / 4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ)) := by
  rw [filter_Ioc_mul_le a b N m₁ m₂ h1 h2]
  simp_rw [sqrtPhase_mul_conj]
  obtain ⟨hlo, hhi⟩ := sqrt_sub_sqrt_bounds h1 h1R h2R hne
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast le_trans h1 h1R
  have hsR : 0 < 𝒜         R := 𝓢.2             (by linarith)
  have hd0 : 0 < |𝒜         m₁ - 𝒜         m₂| := lt_of_lt_of_le (by positivity) hlo
  have hc : α * (𝒜         m₁ - 𝒜         m₂) ≠ 0 :=
    mul_ne_zero hα (fun h => by rw [h, abs_zero] at hd0; exact lt_irrefl _ hd0)
  have hb1r : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hE := norm_sum_expPhase_sqrt_le (α * (𝒜         m₁ - 𝒜         m₂))
    (β * ((m₁ : ℝ) - m₂)) b hc hb1r a (min b (min (N / m₁) (N / m₂)))
    (by exact_mod_cast min_le_left _ _)
  refine hE.trans ?_
  have hα0 : 0 < |α| := abs_pos.2 hα
  have hpc := one_le_phaseConst α
  have hpc1 := rpow_half_le_phaseConst α
  have hpc2 := rpow_neg_half_le_phaseConst α
  have hR4 : (𝒜         R) ^ (1 / 2 : ℝ) = (R : ℝ) ^ (1 / 4 : ℝ) := by
    rw [𝓇                , ← 𝓑             (𝒸               R)]; norm_num
  have hcu : |α * (𝒜         m₁ - 𝒜         m₂)| ^ (1 / 2 : ℝ) ≤
      phaseConst α * (R : ℝ) ^ (1 / 4 : ℝ) := by
    rw [abs_mul, 𝓸             hα0.le (abs_nonneg _), ← hR4]
    exact mul_le_mul hpc1 (𝕤                 (abs_nonneg _) hhi (by norm_num))
      (by positivity) (by positivity)
  have hcl : |α * (𝒜         m₁ - 𝒜         m₂)| ^ (-1 / 2 : ℝ) ≤
      2 * phaseConst α * (R : ℝ) ^ (1 / 4 : ℝ) := by
    rw [abs_mul, 𝓸             hα0.le (abs_nonneg _)]
    have h1' : |𝒜         m₁ - 𝒜         m₂| ^ (-1 / 2 : ℝ) ≤
        (1 / (2 * 𝒜         R)) ^ (-1 / 2 : ℝ) :=
      𝕿                           (by positivity) hlo (by norm_num)
    have h2' : (1 / (2 * 𝒜         R)) ^ (-1 / 2 : ℝ) ≤ 2 * (R : ℝ) ^ (1 / 4 : ℝ) := by
      rw [one_div, Real.inv_rpow (by positivity), show (-1 / 2 : ℝ) = -(1 / 2) by norm_num,
        Real.rpow_neg (by positivity), inv_inv, 𝓸             (by norm_num) hsR.le, hR4]
      gcongr
      calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) :=
            𝓁                                (by norm_num) (by norm_num)
        _ = 2 := 𝓣             2
    calc |α| ^ (-1 / 2 : ℝ) * |𝒜         m₁ - 𝒜         m₂| ^ (-1 / 2 : ℝ)
        ≤ phaseConst α * (2 * (R : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul hpc2 (h1'.trans h2') (by positivity) (by positivity)
      _ = 2 * phaseConst α * (R : ℝ) ^ (1 / 4 : ℝ) := by ring
  have hlog : (1 + 𝒢        b) ^ 2 ≤ (1 + 𝒢        N) ^ 2 := by
    have := 𝓃               (by linarith) (show (b : ℝ) ≤ N by exact_mod_cast hbN)
    have := 𝓎               hb1r
    gcongr
  have hb12 : 0 ≤ (b : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hb34 : 0 ≤ (b : ℝ) ^ (3 / 4 : ℝ) := by positivity
  have hb14 : 0 ≤ (b : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hR14 : 0 ≤ (R : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hinner : (b : ℝ) ^ (1 / 2 : ℝ) + (b : ℝ) ^ (3 / 4 : ℝ) *
      |α * (𝒜         m₁ - 𝒜         m₂)| ^ (-1 / 2 : ℝ) +
      |α * (𝒜         m₁ - 𝒜         m₂)| ^ (1 / 2 : ℝ) * (b : ℝ) ^ (1 / 4 : ℝ) ≤
      2 * phaseConst α * ((b : ℝ) ^ (1 / 2 : ℝ) +
        (b : ℝ) ^ (3 / 4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ) +
          (b : ℝ) ^ (1 / 4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ)) := by
    have t1 := mul_le_mul_of_nonneg_left hcl hb34
    have t2 := mul_le_mul_of_nonneg_right hcu hb14
    have t3 : (b : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * phaseConst α * (b : ℝ) ^ (1 / 2 : ℝ) := by
      nlinarith
    have t4 : phaseConst α * (R : ℝ) ^ (1 / 4 : ℝ) * (b : ℝ) ^ (1 / 4 : ℝ) ≤
        2 * phaseConst α * ((b : ℝ) ^ (1 / 4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ)) := by
      have : 0 ≤ phaseConst α * (R : ℝ) ^ (1 / 4 : ℝ) * (b : ℝ) ^ (1 / 4 : ℝ) := by positivity
      nlinarith
    nlinarith
  calc 20 * (1 + 𝒢        b) ^ 2 * ((b : ℝ) ^ (1 / 2 : ℝ) + (b : ℝ) ^ (3 / 4 : ℝ) *
      |α * (𝒜         m₁ - 𝒜         m₂)| ^ (-1 / 2 : ℝ) +
      |α * (𝒜         m₁ - 𝒜         m₂)| ^ (1 / 2 : ℝ) * (b : ℝ) ^ (1 / 4 : ℝ))
      ≤ 20 * (1 + 𝒢        N) ^ 2 * (2 * phaseConst α * ((b : ℝ) ^ (1 / 2 : ℝ) +
        (b : ℝ) ^ (3 / 4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ) +
          (b : ℝ) ^ (1 / 4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ))) := by
        gcongr
    _ = _ := by ring

theorem norm_sq_typeTwo_block_le (α β : ℝ) (hα : α ≠ 0) (u v : ℕ → ℝ) (N a b : ℕ)
    (hu : ∀ k ∈ Ioc a b, |u k| ≤ 1 + 𝒢        N) (hv : ∀ m, |v m| ≤ (m.divisors.card : ℝ))
    (hN : 1 ≤ N) (hbN : b ≤ N) (hab : b ≤ 2 * a + 1)
    (hXlo : (N : ℝ) ^ (3 / 5 : ℝ) ≤ b) (hXhi : (b : ℝ) ≤ 2 * (N : ℝ) ^ (9 / 10 : ℝ)) :
    ‖∑ k ∈ Ioc a b, (u k : ℂ) * ∑ m ∈ Ioc 0 (N / k), (v m : ℂ) * sqrtPhase α β (k * m)‖ ^ 2 ≤
      4000 * phaseConst α * (1 + 𝒢        N) ^ 6 * (N : ℝ) ^ (39 / 20 : ℝ) := by
  set L := 1 + 𝒢        N with hL
  have hL1 : 1 ≤ L := by have := 𝓈                       N; linarith
  have hpc := one_le_phaseConst α
  set R := N / (a + 1) with hRdef
  have hR : ∀ k ∈ Ioc a b, N / k ≤ R := fun k hk =>
    Nat.div_le_div_left (by rw [mem_Ioc] at hk; omega) (by omega)
  have hbil := norm_sq_bilinear_le u v (sqrtPhase α β) N a b R hR
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hb1r : (1 : ℝ) ≤ b := le_trans (𝕳                hN1 (by norm_num)) hXlo
  have hb1 : 1 ≤ b := by exact_mod_cast hb1r
  have hRN : R ≤ N := 𝕀               _ _
  have hRX : (R : ℝ) * b ≤ 2 * N := by
    have h1 : R * (a + 1) ≤ N := 𝔛                   N (a + 1)
    have h2 : (R : ℝ) * (a + 1) ≤ N := by exact_mod_cast h1
    have h3 : (b : ℝ) ≤ 2 * (a + 1) := by
      have : b ≤ 2 * (a + 1) := by omega
      exact_mod_cast this
    nlinarith [(𝒸               R : (0 : ℝ) ≤ R)]
  
  have hcardab : ((Ioc a b).card : ℝ) ≤ b := by
    exact_mod_cast (show (Ioc a b).card ≤ b by rw [𝔜           ]; omega)
  have hu2 : ∑ k ∈ Ioc a b, u k ^ 2 ≤ b * L ^ 2 := by
    calc ∑ k ∈ Ioc a b, u k ^ 2 ≤ ∑ k ∈ Ioc a b, L ^ 2 := by
          refine sum_le_sum fun k hk => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hu k hk) 2
      _ = (Ioc a b).card * L ^ 2 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ b * L ^ 2 := by gcongr
  
  set S3 := (b : ℝ) ^ (1 / 2 : ℝ) + (b : ℝ) ^ (3 / 4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ) +
    (b : ℝ) ^ (1 / 4 : ℝ) * (R : ℝ) ^ (1 / 4 : ℝ) with hS3
  have hS30 : 0 ≤ S3 := by positivity
  set Wmax := 40 * phaseConst α * L ^ 2 * S3 with hWmax
  have hWmax0 : 0 ≤ Wmax := by positivity
  have hW : ∀ m₁ ∈ Ioc 0 R, ∀ m₂ ∈ Ioc 0 R,
      ‖∑ k ∈ (Ioc a b).filter (fun k => k * m₁ ≤ N ∧ k * m₂ ≤ N),
        sqrtPhase α β (k * m₁) * (starRingEnd ℂ) (sqrtPhase α β (k * m₂))‖ ≤
        (if m₁ = m₂ then (b : ℝ) else 0) + Wmax := by
    intro m₁ hm₁ m₂ hm₂
    rw [mem_Ioc] at hm₁ hm₂
    by_cases h : m₁ = m₂
    · rw [if_pos h]
      refine le_trans ?_ (le_add_of_nonneg_right hWmax0)
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_mul, 𝔞                , norm_sqrtPhase, mul_one, sum_const,
        nsmul_eq_mul]
      exact le_trans (by exact_mod_cast card_le_card (filter_subset _ _)) hcardab
    · rw [if_neg h, zero_add]
      exact norm_typeTwo_inner_le α β hα N a b R m₁ m₂ hb1 hbN hm₁.1 hm₁.2 hm₂.1 hm₂.2 h
  
  have hlogR : 1 + 𝒢        R ≤ L := by
    have : 𝒢        R ≤ 𝒢        N := by
      rcases 𝓐                  R with h | h
      · rw [h]; simp only [CharP.cast_eq_zero, 𝔧            ]; exact 𝓈                       N
      · exact 𝓃               (by exact_mod_cast h) (by exact_mod_cast hRN)
    linarith
  have hτ := sum_card_divisors_le R
  have hR0 : (0 : ℝ) ≤ R := 𝒸               R
  have hv1 : ∑ m ∈ Ioc 0 R, |v m| ≤ R * L := by
    calc ∑ m ∈ Ioc 0 R, |v m| ≤ ∑ m ∈ Ioc 0 R, (m.divisors.card : ℝ) :=
          sum_le_sum fun m _ => hv m
      _ ≤ R * (1 + 𝒢        R) := hτ
      _ ≤ R * L := by gcongr
  have hv2 : ∑ m ∈ Ioc 0 R, |v m| ^ 2 ≤ 2 * 𝒜         R * (R * L) := by
    calc ∑ m ∈ Ioc 0 R, |v m| ^ 2 ≤ ∑ m ∈ Ioc 0 R, 2 * 𝒜         R *
          (m.divisors.card : ℝ) := by
          refine sum_le_sum fun m hm => ?_
          rw [mem_Ioc] at hm
          have h1 := hv m
          have h2 : (m.divisors.card : ℝ) ≤ 2 * 𝒜         R :=
            (card_divisors_le_two_mul_sqrt m).trans
              (by gcongr; exact_mod_cast hm.2)
          rw [sq]
          exact mul_le_mul (h1.trans h2) h1 (abs_nonneg _) (by positivity)
      _ = 2 * 𝒜         R * ∑ m ∈ Ioc 0 R, (m.divisors.card : ℝ) := by rw [mul_sum]
      _ ≤ 2 * 𝒜         R * (R * L) := by
          gcongr
          exact hτ.trans (by gcongr)
  have hdouble : ∑ m₁ ∈ Ioc 0 R, ∑ m₂ ∈ Ioc 0 R, |v m₁| * |v m₂| *
      ‖∑ k ∈ (Ioc a b).filter (fun k => k * m₁ ≤ N ∧ k * m₂ ≤ N),
        sqrtPhase α β (k * m₁) * (starRingEnd ℂ) (sqrtPhase α β (k * m₂))‖ ≤
        (b : ℝ) * ∑ m ∈ Ioc 0 R, |v m| ^ 2 + Wmax * (∑ m ∈ Ioc 0 R, |v m|) ^ 2 := by
    calc _ ≤ ∑ m₁ ∈ Ioc 0 R, ∑ m₂ ∈ Ioc 0 R, |v m₁| * |v m₂| *
          ((if m₁ = m₂ then (b : ℝ) else 0) + Wmax) := by
          refine sum_le_sum fun m₁ hm₁ => sum_le_sum fun m₂ hm₂ => ?_
          exact mul_le_mul_of_nonneg_left (hW m₁ hm₁ m₂ hm₂) (by positivity)
      _ = ∑ m₁ ∈ Ioc 0 R, ((b : ℝ) * |v m₁| ^ 2 + Wmax * (|v m₁| * ∑ m ∈ Ioc 0 R, |v m|)) := by
          refine sum_congr rfl fun m₁ hm₁ => ?_
          simp only [mul_add, sum_add_distrib, mul_ite, mul_zero]
          rw [sum_ite_eq, if_pos hm₁, mul_sum, mul_sum]
          congr 1
          · ring
          · refine sum_congr rfl fun m₂ _ => ?_; ring
      _ = _ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_mul, sq]
  
  have hmain : ‖∑ k ∈ Ioc a b, (u k : ℂ) * ∑ m ∈ Ioc 0 (N / k), (v m : ℂ) *
      sqrtPhase α β (k * m)‖ ^ 2 ≤ (b * L ^ 2) *
        ((b : ℝ) * (2 * 𝒜         R * (R * L)) + Wmax * (R * L) ^ 2) := by
    refine hbil.trans ?_
    have hsum0 : 0 ≤ ∑ m ∈ Ioc 0 R, |v m| := by positivity
    refine mul_le_mul hu2 (hdouble.trans ?_)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) (by positivity)
    exact add_le_add (mul_le_mul_of_nonneg_left hv2 (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsum0 hv1 2) hWmax0)
  refine hmain.trans ?_
  have hexp := typeTwo_exponent_bound hN1 hXlo hXhi hR0 hRX
  have hT1 : 0 ≤ (b : ℝ) * ((b : ℝ) * (2 * 𝒜         R * R)) := by positivity
  have hT2 : 0 ≤ (b : ℝ) * (R : ℝ) ^ 2 * S3 := by positivity
  have hL3 : L ^ 3 ≤ 40 * phaseConst α * L ^ 6 := by
    have : L ^ 3 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
    have : 0 ≤ L ^ 6 := by positivity
    nlinarith
  calc (b * L ^ 2) * ((b : ℝ) * (2 * 𝒜         R * (R * L)) + Wmax * (R * L) ^ 2)
      = L ^ 3 * ((b : ℝ) * ((b : ℝ) * (2 * 𝒜         R * R))) +
          40 * phaseConst α * L ^ 6 * ((b : ℝ) * (R : ℝ) ^ 2 * S3) := by
        rw [hWmax]; ring
    _ ≤ 40 * phaseConst α * L ^ 6 * ((b : ℝ) * ((b : ℝ) * (2 * 𝒜         R * R))) +
          40 * phaseConst α * L ^ 6 * ((b : ℝ) * (R : ℝ) ^ 2 * S3) := by
        gcongr
    _ = 40 * phaseConst α * L ^ 6 * ((b : ℝ) * ((b : ℝ) * (2 * 𝒜         R * R)) +
          (b : ℝ) * (R : ℝ) ^ 2 * S3) := by ring
    _ ≤ 40 * phaseConst α * L ^ 6 * (100 * (N : ℝ) ^ (39 / 20 : ℝ)) := by
        gcongr
    _ = _ := by ring

end Formalization.ExpSum

end Formalization_ExpSum_TypeTwo

/- Formalization.ExpSum.PrimeSum -/
section Formalization_ExpSum_PrimeSum

namespace Formalization.ExpSum

open Complex Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

theorem norm_sum_vonMangoldt_sqrtPhase_le (α β : ℝ) (hα : α ≠ 0) (N : ℕ) (hN : 1 ≤ N) :
    ‖∑ n ∈ Ioc 0 N, (Λ n : ℂ) * sqrtPhase α β n‖ ≤
      300 * phaseConst α * (1 + 𝒢        N) ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) := by
  set L := 1 + 𝒢        N with hL
  have hlogN := 𝓈                       N
  have hL1 : 1 ≤ L := by linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hpc := one_le_phaseConst α
  set U : ℝ := (N : ℝ) ^ (3 / 5 : ℝ) with hU
  set V : ℝ := (N : ℝ) ^ (1 / 10 : ℝ) with hV
  have hU0 : 0 ≤ U := by positivity
  have hV0 : 0 < V := by positivity
  set F := sqrtPhase α β with hF
  have hpow : ∀ a b : ℝ, (N : ℝ) ^ a * (N : ℝ) ^ b = (N : ℝ) ^ (a + b) := fun a b =>
    (𝓍             hN0 a b).symm
  have hle : ∀ c : ℝ, c ≤ 39 / 40 → (N : ℝ) ^ c ≤ (N : ℝ) ^ (39 / 40 : ℝ) := fun c hc =>
    𝓁                                hN1 hc
  have hNp : 0 ≤ (N : ℝ) ^ (39 / 40 : ℝ) := by positivity
  
  set Λ₁ := truncLE Λ U with hΛ₁
  set μ₁ := truncLE (μ : ArithmeticFunction ℝ) V with hμ₁
  set bco := ((μ : ArithmeticFunction ℝ) - μ₁) * (ζ : ArithmeticFunction ℝ) with hbco
  have hpt : ∀ n, (Λ n : ℂ) = (Λ₁ n : ℂ) + ((μ₁ * 𝔒                     ) n : ℂ) -
      (((Λ₁ * μ₁) * (ζ : ArithmeticFunction ℝ)) n : ℂ) + (((Λ - Λ₁) * bco) n : ℂ) := by
    intro n
    have h := DFunLike.congr_fun (vaughan_identity U V) n
    rw [𝔶                           , arithmeticFunction_sub_apply,
      𝔶                           ] at h
    rw [h]; push_cast; ring
  have hdec : ∑ n ∈ Ioc 0 N, (Λ n : ℂ) * F n =
      ∑ n ∈ Ioc 0 N, (Λ₁ n : ℂ) * F n + ∑ n ∈ Ioc 0 N, ((μ₁ * 𝔒                     ) n : ℂ) * F n -
        ∑ n ∈ Ioc 0 N, (((Λ₁ * μ₁) * (ζ : ArithmeticFunction ℝ)) n : ℂ) * F n +
          ∑ n ∈ Ioc 0 N, (((Λ - Λ₁) * bco) n : ℂ) * F n := by
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun n _ => ?_
    rw [hpt n]; ring
  rw [hdec, sum_Ioc_mul_weight μ₁ 𝔒                     ,
    sum_Ioc_mul_weight (Λ₁ * μ₁) (ζ : ArithmeticFunction ℝ), sum_Ioc_mul_weight (Λ - Λ₁) bco]
  
  have hP0 : ‖∑ n ∈ Ioc 0 N, (Λ₁ n : ℂ) * F n‖ ≤ L * U := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ n ∈ Ioc 0 N, ‖(Λ₁ n : ℂ) * F n‖ ≤ if (n : ℝ) ≤ U then L else 0 := by
      intro n hn
      rw [mem_Ioc] at hn
      rw [norm_mul, hF, norm_sqrtPhase, mul_one, 𝒱                , 𝒿               , hΛ₁,
        truncLE_apply]
      split_ifs
      · rw [abs_of_nonneg vonMangoldt_nonneg]
        have := 𝓃               (by exact_mod_cast hn.1) (show (n : ℝ) ≤ N by
          exact_mod_cast hn.2)
        linarith [vonMangoldt_le_log (n := n)]
      · simp
    refine (sum_le_sum this).trans ?_
    exact sum_Ioc_ite_le N hU0 (by linarith)
  
  have hP1 := norm_typeOne_log_le α β hα N V hV0.le
  have hP2 := norm_typeOne_le α β hα N U V hU0 hV0.le
  
  set B := 64 * phaseConst α * L ^ 3 * (N : ℝ) ^ (39 / 40 : ℝ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hblk : ∀ a' b', 0 ≤ a' → b' ≤ N → b' ≤ 2 * a' + 1 →
      ‖∑ k ∈ Ioc a' b', (((Λ - Λ₁) k : ℝ) : ℂ) *
        ∑ m ∈ Ioc 0 (N / k), ((bco m : ℝ) : ℂ) * F (k * m)‖ ≤ B := by
    intro a' b' _ hb'N hab
    by_cases h1 : (b' : ℝ) ≤ U
    · rw [sum_eq_zero]
      · simpa using hB0
      intro k hk
      rw [mem_Ioc] at hk
      have : (k : ℝ) ≤ U := le_trans (by exact_mod_cast hk.2) h1
      rw [arithmeticFunction_sub_apply, hΛ₁, truncLE_eq_self _ this, sub_self]
      simp
    by_cases h2 : (N : ℝ) < V * (a' + 1)
    · rw [sum_eq_zero]
      · simpa using hB0
      intro k hk
      rw [mem_Ioc] at hk
      rw [sum_eq_zero, mul_zero]
      intro m hm
      rw [mem_Ioc] at hm
      have hmk : m * k ≤ N := le_trans (Ć                    k hm.2) (𝔛                   N k)
      have hmk' : (m : ℝ) * (a' + 1) ≤ N := by
        have : m * (a' + 1) ≤ N := le_trans (𝕘                   m (by omega)) hmk
        exact_mod_cast this
      have hmV : (m : ℝ) ≤ V := by
        by_contra hc
        rw [not_le] at hc
        have : V * (a' + 1) ≤ m * (a' + 1) := by
          apply mul_le_mul_of_nonneg_right hc.le; positivity
        linarith
      rw [hbco, moebius_sub_truncLE_mul_zeta_eq_zero hmV]
      simp
    rw [not_le] at h1
    rw [not_lt] at h2
    have hNV : (N : ℝ) / V = (N : ℝ) ^ (9 / 10 : ℝ) := by
      rw [div_eq_iff (by positivity), hV, ← 𝓍             hN0]; norm_num
    have hXhi : (b' : ℝ) ≤ 2 * (N : ℝ) ^ (9 / 10 : ℝ) := by
      rw [← hNV]
      have : (b' : ℝ) ≤ 2 * a' + 1 := by exact_mod_cast hab
      have h3 : (a' : ℝ) + 1 ≤ N / V := by rw [le_div_iff₀ hV0]; linarith
      linarith
    have hu : ∀ k ∈ Ioc a' b', |(Λ - Λ₁) k| ≤ 1 + 𝒢        N := by
      intro k hk
      rw [mem_Ioc] at hk
      rw [arithmeticFunction_sub_apply, hΛ₁, truncLE_apply]
      have hΛk : Λ k ≤ 𝒢        N := vonMangoldt_le_log.trans
        (𝓃               (by exact_mod_cast (show 0 < k by omega))
          (by exact_mod_cast hk.2.trans hb'N))
      split_ifs
      · simp; linarith
      · rw [sub_zero, abs_of_nonneg vonMangoldt_nonneg]; linarith
    have hv : ∀ m, |bco m| ≤ (m.divisors.card : ℝ) := fun m =>
      abs_moebius_sub_truncLE_mul_zeta_le V m
    have hsq := norm_sq_typeTwo_block_le α β hα (fun k => (Λ - Λ₁) k) (fun m => bco m) N a' b'
      hu hv hN hb'N hab h1.le hXhi
    have hB2 : 4000 * phaseConst α * (1 + 𝒢        N) ^ 6 * (N : ℝ) ^ (39 / 20 : ℝ) ≤ B ^ 2 := by
      rw [hB, mul_pow, rpow_sq_eq (𝒸               N), show (2 : ℝ) * (39 / 40) = 39 / 20 by
        norm_num]
      have h0 : 0 ≤ (1 + 𝒢        N) ^ 6 * (N : ℝ) ^ (39 / 20 : ℝ) := by positivity
      have : 4000 * phaseConst α ≤ (64 * phaseConst α) ^ 2 := by nlinarith
      calc 4000 * phaseConst α * (1 + 𝒢        N) ^ 6 * (N : ℝ) ^ (39 / 20 : ℝ)
          = 4000 * phaseConst α * ((1 + 𝒢        N) ^ 6 * (N : ℝ) ^ (39 / 20 : ℝ)) := by ring
        _ ≤ (64 * phaseConst α) ^ 2 * ((1 + 𝒢        N) ^ 6 * (N : ℝ) ^ (39 / 20 : ℝ)) := by
            gcongr
        _ = _ := by rw [hL]; ring
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hB0 two_ne_zero).1 (hsq.trans hB2)
  have hP3 := norm_sum_Ioc_le_of_dyadic (fun k => (((Λ - Λ₁) k : ℝ) : ℂ) *
      ∑ m ∈ Ioc 0 (N / k), ((bco m : ℝ) : ℂ) * F (k * m)) 0 N B hB0 hblk
  have hlog2 := natLog_two_add_one_le N N le_rfl hN1
  rw [← hL] at hlog2
  beta_reduce at hP3
  rw [← hμ₁, ← hF, ← hL] at hP1
  rw [← hμ₁, ← hΛ₁, ← hF, ← hL] at hP2
  have hL3 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
  have hP0' : L * U ≤ phaseConst α * L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) := by
    have h1 : U ≤ (N : ℝ) ^ (39 / 40 : ℝ) := hle _ (by norm_num)
    have h2 : L ≤ L ^ 4 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    calc L * U ≤ L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) := mul_le_mul h2 h1 hU0 (by positivity)
      _ ≤ phaseConst α * (L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ)) :=
          le_mul_of_one_le_left (by positivity) hpc
      _ = _ := by ring
  have hP1' : 60 * phaseConst α * L ^ 3 * (N : ℝ) ^ (3 / 4 : ℝ) * V ≤
      60 * phaseConst α * L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) := by
    have : (N : ℝ) ^ (3 / 4 : ℝ) * V ≤ (N : ℝ) ^ (39 / 40 : ℝ) := by
      rw [hV, hpow]; exact hle _ (by norm_num)
    calc 60 * phaseConst α * L ^ 3 * (N : ℝ) ^ (3 / 4 : ℝ) * V
        = 60 * phaseConst α * L ^ 3 * ((N : ℝ) ^ (3 / 4 : ℝ) * V) := by ring
      _ ≤ 60 * phaseConst α * L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) := by gcongr
  have hUV : U * V = (N : ℝ) ^ (7 / 10 : ℝ) := by rw [hU, hV, hpow]; norm_num
  have hsUV : 𝒜         (U * V) = (N : ℝ) ^ (7 / 20 : ℝ) := by
    rw [hUV, 𝓇                , ← 𝓑             hN0.le]; norm_num
  have hP2' : 20 * phaseConst α * L ^ 3 * (2 * (N : ℝ) ^ (1 / 2 : ℝ) * 𝒜         (U * V) +
      (N : ℝ) ^ (3 / 4 : ℝ) * L + (N : ℝ) ^ (1 / 4 : ℝ) * (U * V)) ≤
      80 * phaseConst α * L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) := by
    rw [hsUV, hUV]
    have h1 : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (7 / 20 : ℝ) ≤ (N : ℝ) ^ (39 / 40 : ℝ) := by
      rw [hpow]; exact hle _ (by norm_num)
    have h2 : (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) ^ (39 / 40 : ℝ) := hle _ (by norm_num)
    have h3 : (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (7 / 10 : ℝ) ≤ (N : ℝ) ^ (39 / 40 : ℝ) := by
      rw [hpow]; exact hle _ (by norm_num)
    have hin : 2 * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (7 / 20 : ℝ) +
        (N : ℝ) ^ (3 / 4 : ℝ) * L + (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (7 / 10 : ℝ) ≤
        4 * L * (N : ℝ) ^ (39 / 40 : ℝ) := by
      have : (N : ℝ) ^ (3 / 4 : ℝ) * L ≤ (N : ℝ) ^ (39 / 40 : ℝ) * L :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
      nlinarith
    calc 20 * phaseConst α * L ^ 3 * (2 * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (7 / 20 : ℝ) +
        (N : ℝ) ^ (3 / 4 : ℝ) * L + (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (7 / 10 : ℝ))
        ≤ 20 * phaseConst α * L ^ 3 * (4 * L * (N : ℝ) ^ (39 / 40 : ℝ)) := by gcongr
      _ = 80 * phaseConst α * L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) := by ring
  have hP3' : ((Nat.log 2 N : ℝ) + 1) * B ≤
      128 * phaseConst α * L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) := by
    calc ((Nat.log 2 N : ℝ) + 1) * B ≤ 2 * L * B := by gcongr
      _ = 128 * phaseConst α * L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) := by rw [hB]; ring
  have key : ∀ a b c d : ℂ, ‖a + b - c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
    intro a b c d
    refine (norm_add_le _ _).trans ?_
    gcongr
    exact (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
  refine (key _ _ _ _).trans ?_
  have hfin : phaseConst α * L ^ 4 * (N : ℝ) ^ (39 / 40 : ℝ) ≥ 0 := by positivity
  linarith

end Formalization.ExpSum

end Formalization_ExpSum_PrimeSum

/- Formalization.ExpSum.VonMangoldtSqrt -/
section Formalization_ExpSum_VonMangoldtSqrt

namespace Formalization

open Filter Topology Complex ArithmeticFunction

theorem tendsto_vonMangoldt_expSum_sqrt (α : ℝ) (hα : α ≠ 0) (β : ℚ) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ 𝒞            (N + 1),
      (Λ n : ℂ) * cexp (2 * Real.pi * Complex.I *
        ((α * 𝒜         n + (β : ℝ) * n : ℝ) : ℂ))) atTop (𝓝 0) := by
  set C := 300 * ExpSum.phaseConst α * 401 ^ 4 with hC
  have hpc := ExpSum.one_le_phaseConst α
  have hS : ∀ N : ℕ, ∑ n ∈ 𝒞            (N + 1), (Λ n : ℂ) * cexp (2 * Real.pi * Complex.I *
      ((α * 𝒜         n + (β : ℝ) * n : ℝ) : ℂ)) =
        ∑ n ∈ 𝔄          0 N, (Λ n : ℂ) * ExpSum.sqrtPhase α β n := by
    intro N
    rw [show 𝒞            (N + 1) = insert 0 (𝔄          0 N) by
      ext n; simp only [𝒯               , Finset.mem_insert, 𝕺             ]; omega,
      Finset.sum_insert (by simp), ĕ                          ]
    simp only [𝔐                  , zero_mul, zero_add]
    refine 𝒪                rfl fun n _ => ?_
    rw [ExpSum.sqrtPhase_def, ExpSum.expPhase_def]
  have hlim : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(3 / 200 : ℝ))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 200)).comp
      tendsto_natCast_atTop_atTop).const_mul C
    simpa using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [hS N, norm_mul, norm_inv, 𝓨                   ]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hmain := ExpSum.norm_sum_vonMangoldt_sqrtPhase_le α β hα N hN
  have hlog : 1 + 𝒢        N ≤ 401 * (N : ℝ) ^ (1 / 400 : ℝ) := by
    have h1 := Real.log_le_rpow_div hN0.le (by norm_num : (0 : ℝ) < 1 / 400)
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 400 : ℝ) := 𝕳                hN1 (by norm_num)
    have : (N : ℝ) ^ (1 / 400 : ℝ) / (1 / 400) = 400 * (N : ℝ) ^ (1 / 400 : ℝ) := by ring
    linarith
  have hlog4 : (1 + 𝒢        N) ^ 4 ≤ 401 ^ 4 * (N : ℝ) ^ (1 / 100 : ℝ) := by
    have h0 : 0 ≤ 1 + 𝒢        N := by linarith [𝓈                       N]
    calc (1 + 𝒢        N) ^ 4 ≤ (401 * (N : ℝ) ^ (1 / 400 : ℝ)) ^ 4 :=
          pow_le_pow_left₀ h0 hlog 4
      _ = 401 ^ 4 * (N : ℝ) ^ (1 / 100 : ℝ) := by
          rw [mul_pow, ← 𝔀                 ((N : ℝ) ^ (1 / 400 : ℝ)) 4, ← 𝓑             hN0.le]
          norm_num
  have hNinv : (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) := (č                 _).symm
  calc (N : ℝ)⁻¹ * ‖∑ n ∈ 𝔄          0 N, (Λ n : ℂ) * ExpSum.sqrtPhase α β n‖
      ≤ (N : ℝ)⁻¹ * (300 * ExpSum.phaseConst α * (1 + 𝒢        N) ^ 4 *
          (N : ℝ) ^ (39 / 40 : ℝ)) := by gcongr
    _ ≤ (N : ℝ)⁻¹ * (300 * ExpSum.phaseConst α * (401 ^ 4 * (N : ℝ) ^ (1 / 100 : ℝ)) *
          (N : ℝ) ^ (39 / 40 : ℝ)) := by gcongr
    _ = C * ((N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (39 / 40 : ℝ)) := by
          rw [hNinv, hC]; ring
    _ = C * (N : ℝ) ^ (-(3 / 200 : ℝ)) := by
          rw [← 𝓍             hN0, ← 𝓍             hN0]; norm_num

end Formalization

end Formalization_ExpSum_VonMangoldtSqrt

/- Formalization.Analytic.SqrtPrimeEquidistribution -/
section Formalization_Analytic_SqrtPrimeEquidistribution

namespace Formalization

def SqrtPrimeEquidistributed : Prop :=
  ∀ α : ℝ, α ≠ 0 → ∀ β : ℚ, IsEquidistributedModOne fun n =>
    α * 𝒜         (Nat.nth 𝒵         n) + (β : ℝ) * (Nat.nth 𝒵         n : ℝ)

open Filter Topology Complex in
theorem sqrtPrimeEquidistributed : SqrtPrimeEquidistributed := by
  intro α hα β
  refine (weylCriterion _).2 fun h hh => ?_
  have hα' : (h : ℝ) * α ≠ 0 := mul_ne_zero (by exact_mod_cast hh) hα
  set f : ℕ → ℂ := fun m => cexp (2 * Real.pi * Complex.I *
    ((((h : ℝ) * α) * 𝒜         m + (((h * β : ℚ) : ℝ)) * m : ℝ) : ℂ)) with hfdef
  have hf : ∀ m, ‖f m‖ ≤ 1 := fun m => by
    rw [hfdef, 𝓪               ]
    simp
  have hΛ := tendsto_vonMangoldt_expSum_sqrt ((h : ℝ) * α) hα' (h * β)
  refine (PrimeSums.tendsto_avg_nth_prime_of_vonMangoldt hf hΛ).congr fun K => ?_
  congr 1
  refine 𝒪                rfl fun k _ => ?_
  rw [hfdef]
  push_cast
  ring

end Formalization

end Formalization_Analytic_SqrtPrimeEquidistribution

/- Formalization.Parity.Admissible -/
section Formalization_Parity_Admissible

namespace Formalization

def admissibleU (a s : ℕ) : Finset ℕ :=
  (𝒞            s).filter fun u => 𝒲           u 6 ∧ a * u ^ 2 < s

theorem mem_admissibleU {a s u : ℕ} (ha : 0 < a) :
    u ∈ admissibleU a s ↔ 𝒲           u 6 ∧ a * u ^ 2 < s := by
  unfold admissibleU
  rw [𝒬                , 𝒯               ]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    have h1 : u ≤ u ^ 2 := Nat.le_self_pow two_ne_zero u
    have h2 : u ^ 2 ≤ a * u ^ 2 := 𝖕                      _ ha
    omega

end Formalization

end Formalization_Parity_Admissible

/- Formalization.Analytic.Equidistribution -/
section Formalization_Analytic_Equidistribution

namespace Formalization

open Filter Topology

def psiParity (t : ℕ) : ℕ := (admissibleU 4 t).card % 2

theorem psiParity_def (t : ℕ) : psiParity t = (admissibleU 4 t).card % 2 := (rfl)

noncomputable def primesIccMod (Y : ℝ) (r : ℕ) : Finset ℕ :=
  (primesIcc Y).filter fun t => t % 24 = r

theorem primesIccMod_def (Y : ℝ) (r : ℕ) :
    primesIccMod Y r = (primesIcc Y).filter fun t => t % 24 = r := (rfl)

lemma count_coprime_six_mod_two (M : ℕ) :
    𝒴         (fun u => 𝒲           u 6) M % 2 = if 2 ≤ M % 6 then 1 else 0 := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [ģ             ]
    have hc : 𝒲           M 6 ↔ 𝒲           (M % 6) 6 := by
      rw [𝒲          , 𝒲          , ī            M, Ĵ           6 M]
    have h6 : (M + 1) % 6 = (M % 6 + 1) % 6 := by omega
    have hj : M % 6 < 6 := 𝖁          _ (by norm_num)
    simp only [hc, h6]
    generalize M % 6 = j at ih hj ⊢
    generalize 𝒴         (fun u => 𝒲           u 6) M = c at ih ⊢
    have hcop : 𝒲           j 6 ↔ j = 1 ∨ j = 5 := by
      interval_cases j <;> decide
    simp only [hcop]
    interval_cases j <;> simp_all <;> omega

lemma natCast_ne_sqrt_div_two {t : ℕ} (ht : t.Prime) (u : ℕ) :
    (u : ℝ) ≠ 𝒜         t / 2 := by
  intro h
  have h2 : 𝒜         t = 2 * u := by linarith
  have h3 : (t : ℝ) = 4 * u ^ 2 := by
    have := 𝓠            (𝒸               t)
    rw [h2] at this
    linarith
  have h4 : t = 4 * u ^ 2 := by exact_mod_cast h3
  have hdvd : 2 ∣ t := ⟨2 * u ^ 2, by omega⟩
  rcases ht.eq_one_or_self_of_dvd 2 hdvd with h5 | h5 <;> omega

lemma psiParity_eq_one_iff_floor {t : ℕ} (ht : t.Prime) :
    psiParity t = 1 ↔ 1 ≤ ⌊𝒜         t / 2⌋₊ % 6 ∧ ⌊𝒜         t / 2⌋₊ % 6 ≤ 4 := by
  set n := ⌊𝒜         t / 2⌋₊ with hn
  have hx : 0 ≤ 𝒜         t / 2 := by positivity
  have key : ∀ u : ℕ, 4 * u ^ 2 < t ↔ u < n + 1 := by
    intro u
    rw [𝔘              , hn, 𝓷                hx]
    have h1 : 4 * u ^ 2 < t ↔ (2 * u : ℝ) < 𝒜         t := by
      rw [Real.lt_sqrt (by positivity)]
      constructor
      · intro h
        have : ((4 * u ^ 2 : ℕ) : ℝ) < t := by exact_mod_cast h
        push_cast at this
        nlinarith
      · intro h
        have : ((4 * u ^ 2 : ℕ) : ℝ) < t := by push_cast; nlinarith
        exact_mod_cast this
    rw [h1]
    constructor
    · intro h; linarith
    · intro h
      have := natCast_ne_sqrt_div_two ht u
      have : (u : ℝ) < 𝒜         t / 2 := lt_of_le_of_ne h this
      linarith
  have hU : admissibleU 4 t = (𝒞            (n + 1)).filter fun u => 𝒲           u 6 := by
    ext u
    rw [mem_admissibleU (by norm_num), 𝒬                , 𝒯               , key]
    exact and_comm
  rw [psiParity, hU, ← 𝓉                             , count_coprime_six_mod_two]
  have : n % 6 < 6 := 𝖁          _ (by norm_num)
  have h6 : (n + 1) % 6 = (n % 6 + 1) % 6 := by omega
  rw [h6]
  generalize n % 6 = j at this ⊢
  interval_cases j <;> simp

lemma psiParity_eq_one_iff_aux {t : ℕ} (ht : t.Prime) :
    (psiParity t = 1 ↔ 𝒻         (𝒜         t / 12) ∈ Set.Ioo (1 / 6 : ℝ) (5 / 6)) ∧
      (psiParity t = 1 ↔ 𝒻         (𝒜         t / 12) ∈ Set.Ico (1 / 6 : ℝ) (5 / 6)) := by
  rw [psiParity_eq_one_iff_floor ht]
  set x := 𝒜         t / 2 with hx
  set n := ⌊x⌋₊ with hn
  have hx0 : 0 ≤ x := by positivity
  have h1 : (n : ℝ) ≤ x := 𝓶            hx0
  have h2 : x < n + 1 := 𝕒                    x
  have h3 : (n : ℝ) ≠ x := natCast_ne_sqrt_div_two ht n
  have h1' : (n : ℝ) < x := lt_of_le_of_ne h1 h3
  have hdiv : n = 6 * (n / 6) + n % 6 := (Nat.div_add_mod n 6).symm
  set k := n / 6
  set j := n % 6 with hj
  have hj6 : j < 6 := 𝖁          _ (by norm_num)
  have hnr : (n : ℝ) = 6 * k + j := by rw [hdiv]; push_cast; ring
  have h12 : 𝒜         t / 12 = x / 6 := by rw [hx]; ring
  have hfr : 𝒻         (𝒜         t / 12) = (x - 6 * k) / 6 := by
    rw [h12, Int.fract_eq_iff]
    refine ⟨?_, ?_, (k : ℤ), ?_⟩
    · have : (j : ℝ) ≥ 0 := 𝒸               j
      linarith
    · have : (j : ℝ) ≤ 5 := by exact_mod_cast (by omega : j ≤ 5)
      linarith
    · push_cast; ring
  rw [hfr]
  clear_value x n k j
  simp only [Set.mem_Ioo, ā          ]
  interval_cases j <;> norm_num at hnr ⊢ <;> refine ⟨?_, ?_⟩ <;> (try constructor) <;>
    (try intro) <;> linarith

lemma card_filter_Ico_add_count (R : ℕ → Prop) [DecidablePred R] {a c : ℕ}
    (hac : a ≤ c) : ((𝖙          a c).filter R).card + 𝒴         R a = 𝒴         R c := by
  rw [𝓉                             , 𝓉                             , 𝖖                  ,
    𝖖                  , ← Finset.Ico_union_Ico_eq_Ico (𝕹           a) hac,
    Finset.filter_union, 𝕱                            
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)), add_comm]

lemma card_filter_Icc_bounds (R : ℕ → Prop) [DecidablePred R] {Y : ℝ} (hY : 0 ≤ Y) :
    (𝒴         R (⌊2 * Y⌋₊ + 1) : ℝ) - 𝒴         R (⌊Y⌋₊ + 1) ≤
        ((𝓩          ⌈Y⌉₊ ⌊2 * Y⌋₊).filter R).card ∧
      (((𝓩          ⌈Y⌉₊ ⌊2 * Y⌋₊).filter R).card : ℝ) ≤
        𝒴         R (⌊2 * Y⌋₊ + 1) - 𝒴         R (⌊Y⌋₊ + 1) + 1 := by
  have hc1 : ⌈Y⌉₊ ≤ ⌊Y⌋₊ + 1 := Nat.ceil_le_floor_add_one Y
  have hc2 : ⌊Y⌋₊ ≤ ⌈Y⌉₊ := Nat.floor_le_ceil Y
  have hf : ⌊Y⌋₊ ≤ ⌊2 * Y⌋₊ := ď                  (by linarith)
  have hIcc : 𝓩          ⌈Y⌉₊ ⌊2 * Y⌋₊ = 𝖙          ⌈Y⌉₊ (⌊2 * Y⌋₊ + 1) := by
    ext u; simp only [𝕁             , ē             ]; omega
  have key := card_filter_Ico_add_count R (a := ⌈Y⌉₊) (c := ⌊2 * Y⌋₊ + 1) (by omega)
  rw [← hIcc] at key
  have m1 : 𝒴         R ⌈Y⌉₊ ≤ 𝒴         R (⌊Y⌋₊ + 1) := 𝕟                  R hc1
  have m2 : 𝒴         R (⌊Y⌋₊ + 1) ≤ 𝒴         R ⌈Y⌉₊ + 1 := by
    rw [ģ             ]
    have := 𝕟                  R hc2
    split_ifs <;> omega
  constructor
  · have : 𝒴         R (⌊2 * Y⌋₊ + 1) ≤
        ((𝓩          ⌈Y⌉₊ ⌊2 * Y⌋₊).filter R).card + 𝒴         R (⌊Y⌋₊ + 1) := by omega
    have := (ă           (α := ℝ)).2 this
    push_cast at this
    linarith
  · have : ((𝓩          ⌈Y⌉₊ ⌊2 * Y⌋₊).filter R).card + 𝒴         R (⌊Y⌋₊ + 1) ≤
        𝒴         R (⌊2 * Y⌋₊ + 1) + 1 := by omega
    have := (ă           (α := ℝ)).2 this
    push_cast at this
    linarith

lemma tendsto_log_div_self : Tendsto (fun Y : ℝ => 𝒢        Y / Y) atTop (𝓝 0) := by
  simpa using 𝕏                                      1 0 1 one_ne_zero

lemma tendsto_log_div_log_two_mul :
    Tendsto (fun Y : ℝ => 𝒢        Y / 𝒢        (2 * Y)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun Y : ℝ => 𝒢        2 / 𝒢        Y + 1) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.div_atTop 𝔵                     ).add_const (1 : ℝ)
  have h2 := h1.inv₀ one_ne_zero
  rw [inv_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with Y hY
  have hl : 0 < 𝒢        Y := 𝓀            hY
  rw [Real.log_mul two_ne_zero (by linarith)]
  have : 0 < 𝒢        2 := 𝓀            one_lt_two
  field_simp

lemma tendsto_card_filter_Icc (R : ℕ → Prop) [DecidablePred R] {c : ℝ}
    (hR : Tendsto (fun X : ℝ => (𝒴         R (⌊X⌋₊ + 1) : ℝ) / (X / 𝒢        X)) atTop
      (𝓝 c)) :
    Tendsto (fun Y : ℝ => (((𝓩          ⌈Y⌉₊ ⌊2 * Y⌋₊).filter R).card : ℝ) / (Y / 𝒢        Y))
      atTop (𝓝 c) := by
  have h2Y : Tendsto (fun Y : ℝ => (𝒴         R (⌊2 * Y⌋₊ + 1) : ℝ) / (Y / 𝒢        Y))
      atTop (𝓝 (2 * c)) := by
    have := ((hR.comp (tendsto_id.const_mul_atTop two_pos)).mul
      (tendsto_log_div_log_two_mul.const_mul 2))
    rw [mul_one, mul_comm] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with Y hY
    have hl : 0 < 𝒢        Y := 𝓀            hY
    have hl2 : 0 < 𝒢        (2 * Y) := 𝓀            (by linarith)
    simp only [ō            , id]
    field_simp
  have hlow := h2Y.sub hR
  have hup := hlow.add tendsto_log_div_self
  rw [two_mul, add_sub_cancel_right] at hlow
  rw [two_mul, add_sub_cancel_right, add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hup ?_ ?_
  · filter_upwards [eventually_gt_atTop 1] with Y hY
    have hd : 0 < Y / 𝒢        Y := div_pos (by linarith) (𝓀            hY)
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (card_filter_Icc_bounds R (by linarith)).1 hd.le
  · filter_upwards [eventually_gt_atTop 1] with Y hY
    have hd : 0 < Y / 𝒢        Y := div_pos (by linarith) (𝓀            hY)
    have : 𝒢        Y / Y = 1 / (Y / 𝒢        Y) := by rw [one_div_div]
    rw [this, ← sub_div, ← add_div]
    exact div_le_div_of_nonneg_right (card_filter_Icc_bounds R (by linarith)).2 hd.le

lemma totient_twentyFour : į           24 = 8 := by
  have : (24 : ℕ) = 2 ^ 3 * 3 := by norm_num
  rw [this, Nat.totient_mul (by norm_num), Nat.totient_prime_pow Nat.prime_two (by norm_num),
    Nat.totient_prime Ğ              ]
  norm_num

lemma primeCountingAP_eq_count {r : ℕ} (hr : r < 24) (X : ℝ) :
    primeCountingAP 24 r X = 𝒴         (fun t => t.Prime ∧ t % 24 = r) (⌊X⌋₊ + 1) := by
  rw [primeCountingAP_def, 𝓉                             , 𝕶                hr]

lemma tendsto_count_mod {r : ℕ} (hr : r < 24)
    (hcop : 𝒲           r 24) :
    Tendsto (fun X : ℝ => (𝒴         (fun t => t.Prime ∧ t % 24 = r) (⌊X⌋₊ + 1) : ℝ) /
      (X / 𝒢        X)) atTop (𝓝 (1 / 8)) := by
  have := primeNumberTheoremAP 24 r (by norm_num) hcop
  rw [totient_twentyFour] at this
  simpa only [primeCountingAP_eq_count hr, Nat.cast_ofNat] using this

lemma primesIccMod_eq (Y : ℝ) (r : ℕ) :
    primesIccMod Y r = (𝓩          ⌈Y⌉₊ ⌊2 * Y⌋₊).filter fun t => t.Prime ∧ t % 24 = r := by
  rw [primesIccMod_def, primesIcc_def, 𝔈                   ]

lemma tendsto_card_primesIccMod_aux {r : ℕ}
    (hr : r < 24) (hcop : 𝒲           r 24) :
    Tendsto (fun Y : ℝ => ((primesIccMod Y r).card : ℝ) / (Y / 𝒢        Y)) atTop
      (𝓝 (1 / 8)) := by
  simp only [primesIccMod_eq]
  exact tendsto_card_filter_Icc _ (tendsto_count_mod hr hcop)

lemma filter_range_eq_image_nth (p : ℕ → Prop) [DecidablePred p]
    (hp : (𝕞          p).Infinite) (n : ℕ) :
    (𝒞            n).filter p = (𝒞            (𝒴         p n)).image (Nat.nth p) := by
  ext t
  simp only [𝒬                , 𝒯               , 𝓫               ]
  constructor
  · rintro ⟨htn, hpt⟩
    exact ⟨𝒴         p t, 𝖜                     hpt htn, Ħ             hpt⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Nat.nth_lt_of_lt_count hk, Nat.nth_mem_of_infinite hp k⟩

lemma sum_filter_range_eq_sum_nth {M : Type*} [AddCommMonoid M] (p : ℕ → Prop)
    [DecidablePred p] (hp : (𝕞          p).Infinite) (n : ℕ) (g : ℕ → M) :
    ∑ t ∈ (𝒞            n).filter p, g t =
      ∑ k ∈ 𝒞            (𝒴         p n), g (Nat.nth p k) := by
  rw [filter_range_eq_image_nth p hp,
    𝕥                fun a _ b _ h => 𝕬                 hp h]

lemma count_and_eq_card (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q]
    (hp : (𝕞          p).Infinite) (n : ℕ) :
    𝒴         (fun t => p t ∧ q t) n =
      ((𝒞            (𝒴         p n)).filter fun k => q (Nat.nth p k)).card := by
  rw [𝓉                             , ← 𝔈                   , filter_range_eq_image_nth p hp,
    Finset.filter_image, 𝕧                              _ (𝕬                 hp)]

lemma tendsto_count_atTop (p : ℕ → Prop) [DecidablePred p]
    (hp : (𝕞          p).Infinite) : Tendsto (𝒴         p) atTop atTop :=
  Filter.tendsto_atTop_atTop_of_monotone (𝕟                  p)
    fun b => ⟨Nat.nth p b, (𝔤                         hp b).ge⟩

lemma infinite_primes_mod {r : ℕ} (hr : r < 24) (hcop : 𝒲           r 24) :
    (𝕞          fun t => t.Prime ∧ t % 24 = r).Infinite := by
  have := Nat.infinite_setOfPred_prime_and_modEq (q := 24) (by norm_num) hcop
  convert this using 3 with t
  simp only [ķ        , 𝕶                hr]

noncomputable def expTwoPiI (x : ℝ) : ℂ := 𝒩           (2 * Real.pi * Complex.I * x)

lemma expTwoPiI_add (x y : ℝ) : expTwoPiI (x + y) = expTwoPiI x * expTwoPiI y := by
  rw [expTwoPiI, expTwoPiI, expTwoPiI, ← 𝓌              ]
  congr 1
  push_cast
  ring

lemma expTwoPiI_intCast (m : ℤ) : expTwoPiI m = 1 := by
  rw [expTwoPiI, ← 𝒾                                m]
  congr 1
  push_cast
  ring

lemma sum_expTwoPiI_mod (t r : ℕ) :
    ∑ b ∈ 𝒞            24, expTwoPiI ((b + 1) * ((t : ℝ) - r) / 24) =
      if t % 24 = r % 24 then 24 else 0 := by
  set ζ := expTwoPiI (((t : ℝ) - r) / 24) with hζ
  have hpow : ∀ b : ℕ, expTwoPiI ((b + 1) * ((t : ℝ) - r) / 24) = ζ ^ (b + 1) := by
    intro b
    rw [hζ, expTwoPiI, expTwoPiI, ← 𝒹                  ]
    congr 1
    push_cast
    ring
  simp only [hpow]
  have hmod : t % 24 = r % 24 ↔ (24 : ℤ) ∣ (t : ℤ) - r := by
    rw [← dvd_sub_comm]
    exact Nat.modEq_iff_dvd
  split_ifs with h
  · obtain ⟨m, hm⟩ := hmod.1 h
    have hm' : ((t : ℝ) - r) / 24 = (m : ℝ) := by
      have : ((t : ℝ) - r) = 24 * m := by exact_mod_cast hm
      rw [this]
      ring
    rw [hζ, hm', expTwoPiI_intCast]
    simp
  · have hζ1 : ζ ≠ 1 := by
      intro h1
      rw [hζ, expTwoPiI, 𝔫                     ] at h1
      obtain ⟨m, hm⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h2 : (((t : ℝ) - r) / 24 : ℝ) = (m : ℝ) := by
        apply Ŗ                       
        apply mul_left_cancel₀ hpi
        rw [hm]
        push_cast
        ring
      have h3 : ((t : ℝ) - r) = 24 * m := by
        linarith [h2]
      have h4 : (t : ℤ) - r = 24 * m := by exact_mod_cast h3
      exact h (hmod.2 ⟨m, h4⟩)
    have hζ24 : ζ ^ 24 = 1 := by
      rw [hζ, expTwoPiI, ← 𝒹                  , ← expTwoPiI_intCast ((t : ℤ) - r), expTwoPiI]
      congr 1
      push_cast
      ring
    have hsum : ∑ b ∈ 𝒞            24, ζ ^ (b + 1) = ζ * ∑ b ∈ 𝒞            24, ζ ^ b := by
      rw [𝓋             ]
      exact 𝒪                rfl fun b _ => pow_succ' ζ b
    rw [hsum, geom_sum_eq hζ1, hζ24]
    simp

lemma sum_filter_mod_eq {r : ℕ} (hr : r < 24) (h : ℤ) (M : ℕ) :
    ∑ t ∈ (𝒞            M).filter (fun t => t.Prime ∧ t % 24 = r),
        expTwoPiI (h * (𝒜         t / 12)) =
      ∑ b ∈ 𝒞            24, (1 / 24 : ℂ) * expTwoPiI (-((b + 1) * r / 24)) *
        ∑ t ∈ (𝒞            M).filter 𝒵        ,
          expTwoPiI (h * (𝒜         t / 12) + (b + 1) / 24 * t) := by
  rw [← 𝔈                   , Finset.sum_filter]
  simp_rw [𝓋             ]
  rw [𝕴              ]
  refine 𝒪                rfl fun t _ => ?_
  have horth := sum_expTwoPiI_mod t r
  rw [𝕶                hr] at horth
  have hterm : ∀ b : ℕ, (1 / 24 : ℂ) * expTwoPiI (-((b + 1) * r / 24)) *
      expTwoPiI (h * (𝒜         t / 12) + (b + 1) / 24 * t) =
      (1 / 24) * expTwoPiI (h * (𝒜         t / 12)) *
        expTwoPiI ((b + 1) * ((t : ℝ) - r) / 24) := by
    intro b
    rw [mul_assoc, mul_assoc, ← expTwoPiI_add, ← expTwoPiI_add]
    congr 2
    ring
  simp_rw [hterm, ← 𝓋             , horth]
  split_ifs <;> ring

lemma tendsto_weyl_sum_primes {h : ℤ} (hh : h ≠ 0) (b : ℕ) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ 𝒞            N,
      expTwoPiI (h * (𝒜         (Nat.nth 𝒵         n) / 12) +
        (b + 1) / 24 * Nat.nth 𝒵         n)) atTop (𝓝 0) := by
  have hEq := sqrtPrimeEquidistributed ((h : ℝ) / 12) (by simp [hh]) (((b : ℚ) + 1) / 24)
  refine ((weylCriterion _).1 hEq 1 one_ne_zero).congr fun N => ?_
  congr 1
  refine 𝒪                rfl fun n _ => ?_
  rw [expTwoPiI]
  congr 1
  push_cast
  ring

lemma tendsto_count_prime_div_count_mod {r : ℕ}
    (hr : r < 24) (hcop : 𝒲           r 24) :
    Tendsto (fun n : ℕ => (𝒴         𝒵         n : ℝ) /
      𝒴         (fun t => t.Prime ∧ t % 24 = r) n) atTop (𝓝 8) := by
  have h1 := primeNumberTheoremAP 1 0 one_pos (Nat.coprime_one_right 0)
  have h24 := tendsto_count_mod hr hcop
  have hcount1 : ∀ X : ℝ, primeCountingAP 1 0 X = 𝒴         𝒵         (⌊X⌋₊ + 1) := by
    intro X
    rw [primeCountingAP_def, 𝓉                             ]
    simp only [Nat.mod_one, and_true]
  simp only [hcount1, Nat.totient_one, 𝔸           ] at h1
  have hdiv := h1.div h24 (by norm_num)
  have hX : Tendsto (fun X : ℝ => (𝒴         𝒵         (⌊X⌋₊ + 1) : ℝ) /
      𝒴         (fun t => t.Prime ∧ t % 24 = r) (⌊X⌋₊ + 1)) atTop (𝓝 8) := by
    rw [show (1 : ℝ) / 1 / (1 / 8) = 8 by norm_num] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with X hX
    simp only [Pi.div_apply]
    have hd : X / 𝒢        X ≠ 0 := (div_pos (by linarith) (𝓀            hX)).ne'
    rw [div_div_div_cancel_right₀ hd]
  have hn := hX.comp tendsto_natCast_atTop_atTop
  simp only [Ō                , Ē                ] at hn
  exact (Filter.tendsto_add_atTop_iff_nat 1).1 hn

lemma tendsto_weyl_sum_mod
    {r : ℕ} (hr : r < 24) (hcop : 𝒲           r 24)
    {h : ℤ} (hh : h ≠ 0) :
    Tendsto (fun K : ℕ => (K : ℂ)⁻¹ * ∑ k ∈ 𝒞            K,
      expTwoPiI (h * (𝒜         (Nat.nth (fun t => t.Prime ∧ t % 24 = r) k) / 12)))
      atTop (𝓝 0) := by
  set P : ℕ → Prop := fun t => t.Prime ∧ t % 24 = r with hPdef
  have hP := infinite_primes_mod hr hcop
  set N : ℕ → ℕ := fun K => 𝒴         𝒵         (Nat.nth P K) with hN
  have hcountP : ∀ K, 𝒴         P (Nat.nth P K) = K := 𝔤                         hP
  have hKN : ∀ K, K ≤ N K := by
    intro K
    have := Nat.count_mono_left (n := Nat.nth P K) (p := P) (q := 𝒵        )
      fun k _ hk => hk.1
    rwa [hcountP] at this
  have hNtop : Tendsto N atTop atTop := tendsto_atTop_mono hKN tendsto_id
  have hratio : Tendsto (fun K : ℕ => (N K : ℝ) / K) atTop (𝓝 8) := by
    have := (tendsto_count_prime_div_count_mod hr hcop).comp
      (Ď                  hP).tendsto_atTop
    refine this.congr fun K => ?_
    simp only [𝒶                  ]
    exact congrArg (fun m : ℕ => (N K : ℝ) / m) (hcountP K)
  have hlim : Tendsto (fun K : ℕ => ∑ b ∈ 𝒞            24,
      (1 / 24 : ℂ) * expTwoPiI (-((b + 1) * r / 24)) * (((N K : ℝ) / K : ℝ) : ℂ) *
        ((N K : ℂ)⁻¹ * ∑ n ∈ 𝒞            (N K),
          expTwoPiI (h * (𝒜         (Nat.nth 𝒵         n) / 12) +
            (b + 1) / 24 * Nat.nth 𝒵         n))) atTop (𝓝 0) := by
    have : (0 : ℂ) = ∑ b ∈ 𝒞            24,
        (1 / 24 : ℂ) * expTwoPiI (-((b + 1) * r / 24)) * ((8 : ℝ) : ℂ) * 0 := by simp
    rw [this]
    refine tendsto_finsetSum _ fun b _ => ?_
    exact (tendsto_const_nhds.mul (𝓴.continuousAt.tendsto.comp                        
      hratio)).mul ((tendsto_weyl_sum_primes hh b).comp hNtop)
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with K hK
  have hNK : (N K : ℂ) ≠ 0 := by
    have := hKN K
    exact_mod_cast (by omega : N K ≠ 0)
  have hK0 : (K : ℂ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  have hsum := sum_filter_range_eq_sum_nth P hP (Nat.nth P K)
    (fun t => expTwoPiI (h * (𝒜         t / 12)))
  rw [hcountP] at hsum
  rw [← hsum, sum_filter_mod_eq hr h (Nat.nth P K), 𝓋             ]
  refine 𝒪                rfl fun b _ => ?_
  rw [sum_filter_range_eq_sum_nth 𝒵         𝓲                           ]
  push_cast
  field_simp
  rfl

lemma isEquidistributedModOne_sqrt_mod
    {r : ℕ} (hr : r < 24)
    (hcop : 𝒲           r 24) :
    IsEquidistributedModOne fun k =>
      𝒜         (Nat.nth (fun t => t.Prime ∧ t % 24 = r) k) / 12 := by
  refine (weylCriterion _).2 fun h hh => ?_
  refine (tendsto_weyl_sum_mod hr hcop hh).congr fun K => ?_
  congr 1
  refine 𝒪                rfl fun k _ => ?_
  rw [expTwoPiI]
  push_cast
  ring_nf

lemma tendsto_count_mod_fract
    {r : ℕ} (hr : r < 24) (hcop : 𝒲           r 24)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto (fun X : ℝ => (𝒴         (fun t => (t.Prime ∧ t % 24 = r) ∧
      𝒻         (𝒜         t / 12) ∈ Set.Ico a b) (⌊X⌋₊ + 1) : ℝ) / (X / 𝒢        X)) atTop
      (𝓝 ((b - a) * (1 / 8))) := by
  have hP := infinite_primes_mod hr hcop
  have hE := (isEquidistributedModOne_iff _).1
    (isEquidistributedModOne_sqrt_mod hr hcop) a b ha hab hb
  have hc : Tendsto (fun X : ℝ => 𝒴         (fun t => t.Prime ∧ t % 24 = r) (⌊X⌋₊ + 1))
      atTop atTop :=
    (tendsto_count_atTop _ hP).comp
      ((tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α := ℝ)))
  refine ((hE.comp hc).mul (tendsto_count_mod hr hcop)).congr' ?_
  filter_upwards [hc.eventually (eventually_ge_atTop 1)] with X hX
  rw [count_and_eq_card _ _ hP]
  simp only [𝒶                  ]
  have : (𝒴         (fun t => t.Prime ∧ t % 24 = r) (⌊X⌋₊ + 1) : ℝ) ≠ 0 := by
    exact_mod_cast (by omega)
  field_simp

lemma card_filter_psiParity_eq_one (Y : ℝ) (r : ℕ) :
    ((primesIccMod Y r).filter fun t => psiParity t = 1).card =
      ((𝓩          ⌈Y⌉₊ ⌊2 * Y⌋₊).filter fun t => (t.Prime ∧ t % 24 = r) ∧
        𝒻         (𝒜         t / 12) ∈ Set.Ico (1 / 6 : ℝ) (5 / 6)).card := by
  rw [primesIccMod_eq, 𝔈                   ]
  congr 1
  refine 𝓵                   fun t _ => ?_
  constructor
  · rintro ⟨hP, h1⟩
    exact ⟨hP, (psiParity_eq_one_iff_aux hP.1).2.1 h1⟩
  · rintro ⟨hP, h1⟩
    exact ⟨hP, (psiParity_eq_one_iff_aux hP.1).2.2 h1⟩

lemma tendsto_card_psiParity_eq_one_div
    {r : ℕ} (hr : r < 24)
    (hcop : 𝒲           r 24) :
    Tendsto (fun Y : ℝ => (((primesIccMod Y r).filter fun t => psiParity t = 1).card : ℝ) /
      (Y / 𝒢        Y)) atTop (𝓝 ((5 / 6 - 1 / 6) * (1 / 8))) := by
  simp only [card_filter_psiParity_eq_one]
  exact tendsto_card_filter_Icc _
    (tendsto_count_mod_fract hr hcop (by norm_num) (by norm_num) (by norm_num))

theorem psiParity_eq_one_iff {t : ℕ} (ht : t.Prime) :
    psiParity t = 1 ↔ 𝒻         (𝒜         t / 12) ∈ Set.Ioo (1 / 6 : ℝ) (5 / 6) :=
  (psiParity_eq_one_iff_aux ht).1

theorem tendsto_card_psiParity_eq_zero
    {r : ℕ} (hr : r < 24) (hcop : 𝒲           r 24) :
    Tendsto (fun Y : ℝ => (((primesIccMod Y r).filter fun t => psiParity t = 0).card : ℝ) /
      (primesIccMod Y r).card) atTop (𝓝 (1 / 3)) := by
  have h1 := tendsto_card_psiParity_eq_one_div hr hcop
  have hT := tendsto_card_primesIccMod_aux hr hcop
  have := (hT.sub h1).div hT (by norm_num)
  rw [show (1 / 8 - (5 / 6 - 1 / 6) * (1 / 8) : ℝ) / (1 / 8) = 1 / 3 by norm_num] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with Y hY
  have hd : Y / 𝒢        Y ≠ 0 := (div_pos (by linarith) (𝓀            hY)).ne'
  have hcard := Finset.card_filter_add_card_filter_not (s := primesIccMod Y r)
    (fun t => psiParity t = 1)
  have h0 : ((primesIccMod Y r).filter fun t => psiParity t = 0) =
      (primesIccMod Y r).filter fun t => ¬psiParity t = 1 := by
    refine 𝓵                   fun t _ => ?_
    rw [psiParity_def]
    omega
  have hc : (((primesIccMod Y r).filter fun t => psiParity t = 0).card : ℝ) =
      (primesIccMod Y r).card - ((primesIccMod Y r).filter fun t => psiParity t = 1).card := by
    rw [h0, ← hcard]
    push_cast
    ring
  simp only [Pi.div_apply]
  rw [hc, ← sub_div, div_div_div_cancel_right₀ hd]

theorem tendsto_card_psiParity_eq_one
    {r : ℕ} (hr : r < 24) (hcop : 𝒲           r 24) :
    Tendsto (fun Y : ℝ => (((primesIccMod Y r).filter fun t => psiParity t = 1).card : ℝ) /
      (primesIccMod Y r).card) atTop (𝓝 (2 / 3)) := by
  have h1 := tendsto_card_psiParity_eq_one_div hr hcop
  have hT := tendsto_card_primesIccMod_aux hr hcop
  have := h1.div hT (by norm_num)
  rw [show ((5 / 6 - 1 / 6) * (1 / 8) : ℝ) / (1 / 8) = 2 / 3 by norm_num] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with Y hY
  have hd : Y / 𝒢        Y ≠ 0 := (div_pos (by linarith) (𝓀            hY)).ne'
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hd]

theorem tendsto_card_primesIccMod {r : ℕ} (hr : r < 24)
    (hcop : 𝒲           r 24) :
    Tendsto (fun Y : ℝ => ((primesIccMod Y r).card : ℝ) / (Y / 𝒢        Y)) atTop
      (𝓝 (1 / 8)) :=
  tendsto_card_primesIccMod_aux hr hcop

end Formalization

end Formalization_Analytic_Equidistribution

/- Formalization.Partition.Basic -/
section Formalization_Partition_Basic

namespace Formalization

def partitionCount (n : ℕ) : ℕ := Fintype.card n.Partition

theorem partitionCount_def (n : ℕ) : partitionCount n = Fintype.card n.Partition := (rfl)

noncomputable def oddPartitionCount (X : ℝ) : ℕ :=
  ((𝒞            (⌊X⌋₊ + 1)).filter fun n => Odd (partitionCount n)).card

noncomputable def evenPartitionCount (X : ℝ) : ℕ :=
  ((𝒞            (⌊X⌋₊ + 1)).filter fun n => Even (partitionCount n)).card

theorem oddPartitionCount_def (X : ℝ) : oddPartitionCount X =
    ((𝒞            (⌊X⌋₊ + 1)).filter fun n => Odd (partitionCount n)).card := (rfl)

theorem evenPartitionCount_def (X : ℝ) : evenPartitionCount X =
    ((𝒞            (⌊X⌋₊ + 1)).filter fun n => Even (partitionCount n)).card := (rfl)

end Formalization

end Formalization_Partition_Basic

/- Formalization.Series.Laurent -/
section Formalization_Series_Laurent

namespace Formalization

open HahnSeries

variable {R S : Type*}

section Basic

variable [Semiring R]

noncomputable def nonnegPart (f : LaurentSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => f.coeff n

@[simp] theorem coeff_nonnegPart (f : LaurentSeries R) (n : ℕ) :
    PowerSeries.coeff n (nonnegPart f) = f.coeff n := by
  simp [nonnegPart]

def IsMonicSimplePole (f : LaurentSeries R) : Prop :=
  f.coeff (-1) = 1 ∧ ∀ n : ℤ, n < -1 → f.coeff n = 0

theorem isMonicSimplePole_iff (f : LaurentSeries R) :
    IsMonicSimplePole f ↔ f.coeff (-1) = 1 ∧ ∀ n : ℤ, n < -1 → f.coeff n = 0 := Iff.rfl

noncomputable def laurentU (d : ℕ) (f : LaurentSeries R) : LaurentSeries R where
  coeff m := if d = 0 then 0 else f.coeff (d * m)
  isPWO_support' := by
    have hb : ∀ n ∈ f.support, f.order ≤ n := fun n hn => HahnSeries.order_le_of_coeff_ne_zero hn
    set b := f.order
    refine (BddBelow.isWF ⟨min b 0, fun m hm => ?_⟩).isPWO
    have hd : d ≠ 0 := by
      intro h; simp [h] at hm
    have h1 : b ≤ (d : ℤ) * m := hb _ (by simpa [hd] using hm)
    have h2 : (1 : ℤ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
    rcases le_or_gt 0 m with h | h
    · exact (min_le_right _ _).trans h
    · exact (min_le_left _ _).trans (h1.trans (by nlinarith))

noncomputable def laurentV (d : ℕ) (f : LaurentSeries R) : LaurentSeries R where
  coeff n := if d ≠ 0 ∧ (d : ℤ) ∣ n then f.coeff (n / d) else 0
  isPWO_support' := by
    have hb : ∀ n ∈ f.support, f.order ≤ n := fun n hn => HahnSeries.order_le_of_coeff_ne_zero hn
    set b := f.order
    refine (BddBelow.isWF ⟨(d : ℤ) * min b 0, fun n hn => ?_⟩).isPWO
    have hn' : (d ≠ 0 ∧ (d : ℤ) ∣ n) ∧ f.coeff (n / d) ≠ 0 := by
      by_cases h : d ≠ 0 ∧ (d : ℤ) ∣ n
      · exact ⟨h, by simpa [h] using hn⟩
      · simp [h] at hn
    obtain ⟨⟨hd, k, rfl⟩, hk⟩ := hn'
    have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd
    rw [𝖉                        _ hd'] at hk
    have h1 : b ≤ k := hb _ hk
    have h2 : (0 : ℤ) ≤ d := by positivity
    exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans h1) h2

theorem coeff_laurentU {d : ℕ} (hd : d ≠ 0) (f : LaurentSeries R) (m : ℤ) :
    (laurentU d f).coeff m = f.coeff (d * m) := by
  simp [laurentU, hd]

@[simp] theorem coeff_laurentU_zero (f : LaurentSeries R) (m : ℤ) :
    (laurentU 0 f).coeff m = 0 := by
  simp [laurentU]

@[simp] theorem coeff_laurentV_zero (f : LaurentSeries R) (n : ℤ) :
    (laurentV 0 f).coeff n = 0 := by
  simp [laurentV]

theorem coeff_laurentV_mul {d : ℕ} (hd : d ≠ 0) (f : LaurentSeries R) (m : ℤ) :
    (laurentV d f).coeff (d * m) = f.coeff m := by
  simp [laurentV, hd]

theorem coeff_laurentV_of_not_dvd {d : ℕ} (f : LaurentSeries R) {n : ℤ} (hn : ¬ (d : ℤ) ∣ n) :
    (laurentV d f).coeff n = 0 := by
  simp [laurentV, hn]

end Basic

section Map

variable [Semiring R] [Semiring S]

noncomputable def laurentMap (φ : R →+* S) : LaurentSeries R →+* LaurentSeries S where
  toFun f := f.map φ
  map_one' := HahnSeries.map_one (φ.toMonoidWithZeroHom)
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := HahnSeries.map_add φ.toAddMonoidHom

@[simp] theorem coeff_laurentMap (φ : R →+* S) (f : LaurentSeries R) (n : ℤ) :
    (laurentMap φ f).coeff n = φ (f.coeff n) :=
  HahnSeries.map_coeff f φ n

theorem laurentMap_laurentU_eq (φ : R →+* S) (d : ℕ) (f : LaurentSeries R) :
    laurentMap φ (laurentU d f) = laurentU d (laurentMap φ f) := by
  ext m
  by_cases hd : d = 0
  · simp [laurentU, hd]
  · rw [coeff_laurentMap, coeff_laurentU hd, coeff_laurentU hd, coeff_laurentMap]

theorem laurentMap_laurentV_eq (φ : R →+* S) (d : ℕ) (f : LaurentSeries R) :
    laurentMap φ (laurentV d f) = laurentV d (laurentMap φ f) := by
  ext n
  by_cases h : d ≠ 0 ∧ (d : ℤ) ∣ n
  · simp [laurentV, h]
  · simp [laurentV, h]

noncomputable abbrev laurentModTwo : LaurentSeries ℤ →+* LaurentSeries (ZMod 2) :=
  laurentMap (𝒥               (ZMod 2))

end Map

end Formalization

end Formalization_Series_Laurent

/- Formalization.Parity.Series -/
section Formalization_Parity_Series

namespace Formalization

open PowerSeries

noncomputable def partitionSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n => (partitionCount n : ℤ)

@[simp] theorem coeff_partitionSeries (n : ℕ) :
    PowerSeries.coeff n partitionSeries = partitionCount n := by
  simp [partitionSeries]

open PowerSeries.WithPiTopology in
theorem genFun_one_mul_pentagonalSeries (R : Type*) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [T2Space R] :
    𝔥                    (fun _ _ => (1 : R)) * pentagonalSeries R = 1 := by
  have h2 := (ĭ                            (fun _ _ => (1 : R))).mul (hasProd_one_sub_X_pow R)
  have h4 : HasProd (fun _ : ℕ => (1 : R⟦X⟧))
      (𝔥                    (fun _ _ => (1 : R)) * pentagonalSeries R) := by
    convert h2 using 1 <;> try rfl
    funext i
    have hc : constantCoeff ((X : R⟦X⟧) ^ (i + 1)) = 0 := by simp
    have hs := summable_pow_of_constantCoeff_eq_zero hc
    have h5 : (1 + ∑' j : ℕ, (X : R⟦X⟧) ^ ((i + 1) * (j + 1))) =
        ∑' j : ℕ, ((X : R⟦X⟧) ^ (i + 1)) ^ j := by
      rw [hs.tsum_eq_zero_add]
      simp [← pow_mul]
    simp only [one_smul]
    rw [h5, tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hc]
  exact h4.unique hasProd_one

theorem partitionSeries_mul_pentagonalSeries :
    partitionSeries * pentagonalSeries ℤ = 1 := by
  have hgen : partitionSeries = 𝔥                    (fun _ _ => (1 : ℤ)) := by
    ext n
    simp [Į                         , partitionCount_def]
  rw [hgen]
  exact genFun_one_mul_pentagonalSeries ℤ

noncomputable def cSeries : PowerSeries ℤ :=
  PowerSeries.X * PowerSeries.expand 24 (by norm_num) (pentagonalSeries ℤ)

theorem cSeries_def : cSeries =
    PowerSeries.X * PowerSeries.expand 24 (by norm_num) (pentagonalSeries ℤ) := (rfl)

theorem sq_six_mul_sub_one_eq_pentagonal (n : ℤ) :
    (6 * n - 1) ^ 2 = 24 * (pentagonal n : ℤ) + 1 := by
  rw [natCast_pentagonal]
  obtain ⟨t, ht⟩ : 2 ∣ n * (3 * n - 1) := by
    obtain ⟨r, hr⟩ := Int.even_mul_pred_self n
    exact ⟨r + n ^ 2, by linear_combination hr⟩
  rw [ht, 𝖉                        _ (by norm_num)]
  linear_combination 12 * ht

theorem toNat_sq_six_mul_sub_one (n : ℤ) :
    ((6 * n - 1) ^ 2).toNat = 24 * pentagonal n + 1 := by
  rw [sq_six_mul_sub_one_eq_pentagonal]
  omega

theorem constantCoeff_pentagonalSeries_eq_one (R : Type*) [CommRing R] :
    constantCoeff (pentagonalSeries R) = 1 := by
  have h0 : pentagonal 0 = 0 := by simp [pentagonal_def]
  rw [← coeff_zero_eq_constantCoeff_apply, ← h0, coeff_pentagonalSeries_pentagonal]
  simp

theorem constantCoeff_partitionSeries : constantCoeff partitionSeries = 1 := by
  have := congrArg constantCoeff partitionSeries_mul_pentagonalSeries
  rwa [map_mul, constantCoeff_pentagonalSeries_eq_one, mul_one, map_one] at this

theorem coprime_six_iff_mod_six (u : ℕ) : 𝒲           u 6 ↔ u % 6 = 1 ∨ u % 6 = 5 := by
  rw [𝒲          , ī           , Ĵ          ]
  have : u % 6 < 6 := 𝖁          _ (by norm_num)
  generalize u % 6 = r at *
  interval_cases r <;> simp

theorem map_iterateFrobenius_zmodTwo (k : ℕ) (g : PowerSeries (ZMod 2)) :
    PowerSeries.map (iterateFrobenius (ZMod 2) 2 k) g = g := by
  ext m
  simp [iterateFrobenius_def, ZMod.pow_card_pow]

theorem pow_two_pow_eq_expand_zmodTwo (k : ℕ) (g : PowerSeries (ZMod 2)) :
    g ^ (2 ^ k) = PowerSeries.expand (2 ^ k) (pow_ne_zero k two_ne_zero) g := by
  rw [← MvPowerSeries.map_iterateFrobenius_expand 2 two_ne_zero g k]
  exact map_iterateFrobenius_zmodTwo k (PowerSeries.expand (2 ^ k) (pow_ne_zero k two_ne_zero) g)

theorem expand_congr_of_eq {R : Type*} [CommRing R] {a b : ℕ} (h : a = b)
    (ha : a ≠ 0) (hb : b ≠ 0) (g : PowerSeries R) :
    PowerSeries.expand a ha g = PowerSeries.expand b hb g := by
  subst h
  rfl

theorem expand_expand_of_mul_eq {R : Type*} [CommRing R] {a b c : ℕ} (h : a * b = c) (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (g : PowerSeries R) :
    PowerSeries.expand a ha (PowerSeries.expand b hb g) = PowerSeries.expand c hc g := by
  subst h
  exact (expand_mul a ha b hb g).symm

theorem coeff_cSeries_sq (n : ℤ) :
    PowerSeries.coeff ((6 * n - 1) ^ 2).toNat cSeries = (ħ             n : ℤ) := by
  rw [toNat_sq_six_mul_sub_one, cSeries_def, coeff_succ_X_mul, coeff_expand_mul,
    coeff_pentagonalSeries_pentagonal, Int.cast_id]

theorem coeff_cSeries_eq_zero {m : ℕ} (hm : ∀ n : ℤ, (6 * n - 1) ^ 2 ≠ m) :
    PowerSeries.coeff m cSeries = 0 := by
  rw [cSeries_def]
  rcases m with _ | m
  · simp
  rw [coeff_succ_X_mul, coeff_expand]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [𝔴                       _ (by norm_num)]
    apply coeff_pentagonalSeries_eq_zero
    rintro ⟨n, hn⟩
    apply hm n
    rw [sq_six_mul_sub_one_eq_pentagonal, hn]
    push_cast
    ring
  · rfl

open scoped Classical in
theorem map_cSeries_modTwo :
    PowerSeries.map (𝒥               (ZMod 2)) cSeries =
      PowerSeries.mk fun m => if ∃ u : ℕ, 𝒲           u 6 ∧ u ^ 2 = m then 1 else 0 := by
  ext m
  rw [coeff_map, coeff_mk]
  split_ifs with h
  · obtain ⟨u, hu, rfl⟩ := h
    obtain ⟨n, hn⟩ : ∃ n : ℤ, (6 * n - 1) ^ 2 = (u : ℤ) ^ 2 := by
      rcases (coprime_six_iff_mod_six u).1 hu with h | h
      · refine ⟨-((u : ℤ) - 1) / 6, ?_⟩
        have : 6 * (-((u : ℤ) - 1) / 6) = -((u : ℤ) - 1) := by omega
        rw [this]
        ring
      · refine ⟨((u : ℤ) + 1) / 6, ?_⟩
        have : 6 * (((u : ℤ) + 1) / 6) = (u : ℤ) + 1 := by omega
        rw [this]
        ring
    have : u ^ 2 = ((6 * n - 1) ^ 2).toNat := by
      rw [hn]
      norm_cast
    rw [this, coeff_cSeries_sq]
    rcases Ċ                   (ħ             n) with h | h <;> simp [h]
  · rw [coeff_cSeries_eq_zero, map_zero]
    intro n hn
    apply h
    refine ⟨(6 * n - 1).natAbs, ?_, ?_⟩
    · rw [coprime_six_iff_mod_six]
      omega
    · have := Ĩ             (6 * n - 1)
      exact_mod_cast this.trans hn

open scoped Classical in
theorem map_cSeries_pow_two_pow_modTwo (k : ℕ) :
    PowerSeries.map (𝒥               (ZMod 2)) (cSeries ^ (2 ^ k)) =
      PowerSeries.mk fun m =>
        if ∃ u : ℕ, 𝒲           u 6 ∧ 2 ^ k * u ^ 2 = m then 1 else 0 := by
  rw [map_pow, map_cSeries_modTwo, pow_two_pow_eq_expand_zmodTwo]
  ext m
  simp only [coeff_expand, coeff_mk]
  by_cases hd : 2 ^ k ∣ m
  · obtain ⟨t, rfl⟩ := hd
    rw [if_pos (dvd_mul_right _ _), 𝔴                       _ (by positivity)]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨u, hu, h⟩
      exact ⟨u, hu, by rw [h]⟩
    · rintro ⟨u, hu, h⟩
      exact ⟨u, hu, 𝔣                         (by positivity) h⟩
  · rw [if_neg hd, if_neg]
    rintro ⟨u, -, h⟩
    exact hd ⟨u ^ 2, h.symm⟩

noncomputable def cPowCoeff (j n : ℕ) : ℤ := PowerSeries.coeff n (cSeries ^ j)

theorem cPowCoeff_def (j n : ℕ) : cPowCoeff j n = PowerSeries.coeff n (cSeries ^ j) := (rfl)

theorem cSeries_pow (j : ℕ) : cSeries ^ j =
    PowerSeries.X ^ j * PowerSeries.expand 24 (by norm_num) (pentagonalSeries ℤ ^ j) := by
  rw [cSeries_def, mul_pow, map_pow]

theorem cPowCoeff_eq_ite (j n : ℕ) : cPowCoeff j n = if j ≤ n then
    PowerSeries.coeff (n - j) (PowerSeries.expand 24 (by norm_num) (pentagonalSeries ℤ ^ j))
    else 0 := by
  rw [cPowCoeff_def, cSeries_pow, coeff_X_pow_mul']

theorem cPowCoeff_eq_zero_of_not_modEq {j n : ℕ} (h : ¬ n ≡ j [MOD 24]) : cPowCoeff j n = 0 := by
  rw [cPowCoeff_eq_ite]
  split_ifs with hjn
  · rw [coeff_expand_of_not_dvd]
    intro hd
    exact h ((Nat.modEq_iff_dvd' hjn).2 hd).symm
  · rfl

theorem cPowCoeff_of_lt {j n : ℕ} (h : n < j) : cPowCoeff j n = 0 := by
  rw [cPowCoeff_eq_ite, if_neg (by omega)]

@[simp] theorem cPowCoeff_self (j : ℕ) : cPowCoeff j j = 1 := by
  rw [cPowCoeff_eq_ite, if_pos le_rfl, 𝕨           , coeff_zero_eq_constantCoeff_apply,
    constantCoeff_expand, map_pow, constantCoeff_pentagonalSeries_eq_one, one_pow]

noncomputable def etaCubeEightSeries : PowerSeries ℤ :=
  PowerSeries.X * PowerSeries.expand 3 (by norm_num) (pentagonalSeries ℤ ^ 8)

theorem etaCubeEightSeries_def : etaCubeEightSeries =
    PowerSeries.X * PowerSeries.expand 3 (by norm_num) (pentagonalSeries ℤ ^ 8) := (rfl)

theorem map_pentagonalSeries_pow_eight_modTwo :
    PowerSeries.map (𝒥               (ZMod 2)) (pentagonalSeries ℤ) ^ 8 =
      PowerSeries.expand 8 (by norm_num)
        (PowerSeries.map (𝒥               (ZMod 2)) (pentagonalSeries ℤ)) := by
  rw [expand_congr_of_eq (show 8 = 2 ^ 3 from rfl) _ (pow_ne_zero 3 two_ne_zero),
    ← pow_two_pow_eq_expand_zmodTwo]
  norm_num

theorem map_etaCubeEightSeries_modTwo :
    PowerSeries.map (𝒥               (ZMod 2)) etaCubeEightSeries =
      PowerSeries.map (𝒥               (ZMod 2)) cSeries := by
  rw [etaCubeEightSeries_def, cSeries_def, map_mul, map_mul, map_X, map_expand, map_expand,
    map_pow, map_pentagonalSeries_pow_eight_modTwo,
    expand_expand_of_mul_eq (by norm_num : 3 * 8 = 24)]

noncomputable def mSeries : LaurentSeries ℤ :=
  HahnSeries.single (-1 : ℤ) (1 : ℤ) *
    HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.expand 24 (by norm_num) partitionSeries)

theorem mSeries_def : mSeries = HahnSeries.single (-1 : ℤ) (1 : ℤ) *
    HahnSeries.ofPowerSeries ℤ ℤ (PowerSeries.expand 24 (by norm_num) partitionSeries) := (rfl)

theorem coeff_single_neg_one_mul_ofPowerSeries {R : Type*} [Semiring R] (f : PowerSeries R)
    (k : ℤ) : (HahnSeries.single (-1 : ℤ) (1 : R) * HahnSeries.ofPowerSeries ℤ R f).coeff k =
      if k + 1 < 0 then 0 else PowerSeries.coeff (k + 1).natAbs f := by
  have hk : k = (k + 1) + (-1) := by ring
  conv_lhs => rw [hk]
  rw [HahnSeries.coeff_single_mul_add, one_mul, PowerSeries.coeff_coe]

theorem isMonicSimplePole_single_neg_one_mul_ofPowerSeries {R : Type*} [Semiring R]
    {f : PowerSeries R} (hf : constantCoeff f = 1) :
    IsMonicSimplePole (HahnSeries.single (-1 : ℤ) (1 : R) * HahnSeries.ofPowerSeries ℤ R f) := by
  rw [isMonicSimplePole_iff]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [coeff_single_neg_one_mul_ofPowerSeries, if_neg (by norm_num)]
    have : ((-1 : ℤ) + 1).natAbs = 0 := by norm_num
    rw [this, coeff_zero_eq_constantCoeff_apply, hf]
  · rw [coeff_single_neg_one_mul_ofPowerSeries, if_pos (by omega)]

theorem mSeries_mul_cSeries : mSeries * HahnSeries.ofPowerSeries ℤ ℤ cSeries = 1 := by
  have h : PowerSeries.expand 24 (by norm_num) partitionSeries *
      (PowerSeries.X * PowerSeries.expand 24 (by norm_num) (pentagonalSeries ℤ)) =
      PowerSeries.X := by
    rw [mul_left_comm, ← map_mul, partitionSeries_mul_pentagonalSeries, map_one, mul_one]
  rw [mSeries_def, cSeries_def, mul_assoc, ← map_mul, h, HahnSeries.ofPowerSeries_X,
    HahnSeries.single_mul_single]
  simp

theorem coeff_mSeries (n : ℕ) : mSeries.coeff (24 * (n : ℤ) - 1) = partitionCount n := by
  rw [mSeries_def, coeff_single_neg_one_mul_ofPowerSeries, if_neg (by omega)]
  have : (24 * (n : ℤ) - 1 + 1).natAbs = 24 * n := by omega
  rw [this, coeff_expand_mul, coeff_partitionSeries]

theorem coeff_mSeries_eq_zero_of_not_modEq {k : ℤ} (hk : ¬ k ≡ -1 [ZMOD 24]) :
    mSeries.coeff k = 0 := by
  rw [mSeries_def, coeff_single_neg_one_mul_ofPowerSeries]
  split_ifs with h
  · rfl
  · rw [coeff_expand_of_not_dvd]
    intro hd
    apply hk
    unfold 𝔰        
    omega

theorem coeff_mSeries_of_lt {k : ℤ} (hk : k < -1) : mSeries.coeff k = 0 := by
  rw [mSeries_def, coeff_single_neg_one_mul_ofPowerSeries, if_pos (by omega)]

theorem isMonicSimplePole_mSeries : IsMonicSimplePole mSeries := by
  rw [mSeries_def]
  apply isMonicSimplePole_single_neg_one_mul_ofPowerSeries
  rw [constantCoeff_expand, constantCoeff_partitionSeries]

end Formalization

end Formalization_Parity_Series

/- Formalization.Modular.HSeries -/
section Formalization_Modular_HSeries

namespace Formalization

open PowerSeries ArithmeticFunction
open scoped ArithmeticFunction.sigma

noncomputable def e4Series : PowerSeries ℤ :=
  PowerSeries.mk fun n => if n = 0 then 1 else 240 * (σ 3 n : ℤ)

@[simp] theorem coeff_e4Series (n : ℕ) :
    PowerSeries.coeff n e4Series = if n = 0 then 1 else 240 * (σ 3 n : ℤ) := by
  simp [e4Series]

noncomputable def etaEightInvSeries : PowerSeries ℤ :=
  PowerSeries.invOfUnit (pentagonalSeries ℤ ^ 8) 1

theorem etaEightInvSeries_mul : etaEightInvSeries * pentagonalSeries ℤ ^ 8 = 1 := by
  unfold etaEightInvSeries
  rw [mul_comm]
  exact mul_invOfUnit _ 1
    (by rw [map_pow, constantCoeff_pentagonalSeries_eq_one, one_pow, Units.val_one])

theorem constantCoeff_etaEightInvSeries : constantCoeff etaEightInvSeries = 1 := by
  have := congrArg constantCoeff etaEightInvSeries_mul
  rwa [map_mul, map_pow, constantCoeff_pentagonalSeries_eq_one, one_pow, mul_one, map_one] at this

theorem constantCoeff_e4Series : constantCoeff e4Series = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_e4Series, if_pos rfl]

noncomputable def hSeries : LaurentSeries ℤ :=
  HahnSeries.single (-1 : ℤ) (1 : ℤ) *
    HahnSeries.ofPowerSeries ℤ ℤ
      (PowerSeries.expand 3 (by norm_num) (e4Series * etaEightInvSeries))

theorem hSeries_def : hSeries = HahnSeries.single (-1 : ℤ) (1 : ℤ) *
    HahnSeries.ofPowerSeries ℤ ℤ
      (PowerSeries.expand 3 (by norm_num) (e4Series * etaEightInvSeries)) := (rfl)

theorem isMonicSimplePole_hSeries : IsMonicSimplePole hSeries := by
  rw [hSeries_def]
  apply isMonicSimplePole_single_neg_one_mul_ofPowerSeries
  rw [constantCoeff_expand, map_mul, constantCoeff_e4Series, constantCoeff_etaEightInvSeries,
    mul_one]

theorem coeff_hSeries_eq_zero_of_not_modEq {k : ℤ} (hk : ¬ k ≡ -1 [ZMOD 3]) :
    hSeries.coeff k = 0 := by
  rw [hSeries_def, coeff_single_neg_one_mul_ofPowerSeries]
  split_ifs with h
  · rfl
  · rw [coeff_expand_of_not_dvd]
    intro hd
    apply hk
    unfold 𝔰        
    omega

theorem laurentModTwo_single_neg_one_mul (f : PowerSeries ℤ) :
    laurentModTwo (HahnSeries.single (-1 : ℤ) (1 : ℤ) * HahnSeries.ofPowerSeries ℤ ℤ f) =
      HahnSeries.single (-1 : ℤ) (1 : ZMod 2) *
        HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.map (𝒥               (ZMod 2)) f) := by
  ext k
  rw [coeff_laurentMap, coeff_single_neg_one_mul_ofPowerSeries,
    coeff_single_neg_one_mul_ofPowerSeries]
  split_ifs
  · simp
  · rw [coeff_map]

theorem map_e4Series_modTwo : PowerSeries.map (𝒥               (ZMod 2)) e4Series = 1 := by
  ext n
  rw [coeff_map, coeff_e4Series, coeff_one]
  split_ifs
  · simp
  · have h : (240 : ZMod 2) = 0 := by decide
    simp [h]

theorem map_etaEightInvSeries_modTwo :
    PowerSeries.map (𝒥               (ZMod 2)) etaEightInvSeries =
      PowerSeries.expand 8 (by norm_num)
        (PowerSeries.map (𝒥               (ZMod 2)) partitionSeries) := by
  refine left_inv_eq_right_inv (a := PowerSeries.expand 8 (by norm_num)
    (PowerSeries.map (𝒥               (ZMod 2)) (pentagonalSeries ℤ))) ?_ ?_
  · rw [← map_pentagonalSeries_pow_eight_modTwo, ← map_pow, ← map_mul, etaEightInvSeries_mul,
      map_one]
  · rw [← map_mul, ← map_mul, mul_comm, partitionSeries_mul_pentagonalSeries, map_one, map_one]

theorem laurentModTwo_hSeries : laurentModTwo hSeries = laurentModTwo mSeries := by
  have key : PowerSeries.map (𝒥               (ZMod 2))
      (PowerSeries.expand 3 (by norm_num) (e4Series * etaEightInvSeries)) =
      PowerSeries.map (𝒥               (ZMod 2))
        (PowerSeries.expand 24 (by norm_num) partitionSeries) := by
    rw [map_expand, map_expand, map_mul, map_e4Series_modTwo, one_mul,
      map_etaEightInvSeries_modTwo, expand_expand_of_mul_eq (by norm_num : 3 * 8 = 24)]
  rw [hSeries_def, mSeries_def, laurentModTwo_single_neg_one_mul,
    laurentModTwo_single_neg_one_mul, key]

end Formalization

end Formalization_Modular_HSeries

/- Formalization.Modular.QSeries -/
section Formalization_Modular_QSeries

namespace Formalization

open Complex

def IsQConvergent (f : LaurentSeries ℂ) : Prop :=
  ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → Summable fun n : ℤ => ‖f.coeff n * q ^ n‖

theorem isQConvergent_iff (f : LaurentSeries ℂ) : IsQConvergent f ↔
    ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → Summable fun n : ℤ => ‖f.coeff n * q ^ n‖ := Iff.rfl

noncomputable def qEval (f : LaurentSeries ℂ) (q : ℂ) : ℂ := ∑' n : ℤ, f.coeff n * q ^ n

theorem qEval_def (f : LaurentSeries ℂ) (q : ℂ) :
    qEval f q = ∑' n : ℤ, f.coeff n * q ^ n := (rfl)

theorem isQConvergent_single (n : ℤ) (c : ℂ) : IsQConvergent (HahnSeries.single n c) := by
  intro q _ _
  refine summable_of_ne_finset_zero (s := {n}) fun m hm => ?_
  rw [𝕄                   ] at hm
  simp [hm]

theorem isQConvergent_one : IsQConvergent 1 := by
  rw [← HahnSeries.single_zero_one]
  exact isQConvergent_single 0 1

theorem isQConvergent_zero : IsQConvergent 0 := by
  intro q _ _
  simp

theorem IsQConvergent.add {f g : LaurentSeries ℂ} (hf : IsQConvergent f)
    (hg : IsQConvergent g) : IsQConvergent (f + g) := by
  intro q hq0 hq1
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((hf q hq0 hq1).add (hg q hq0 hq1))
  rw [HahnSeries.coeff_add, add_mul]
  exact norm_add_le _ _

theorem IsQConvergent.neg {f : LaurentSeries ℂ} (hf : IsQConvergent f) :
    IsQConvergent (-f) := by
  intro q hq0 hq1
  simpa [HahnSeries.coeff_neg] using hf q hq0 hq1

theorem coeff_mul_eq_tsum (f g : LaurentSeries ℂ) (n : ℤ) :
    (f * g).coeff n = ∑' i : ℤ, f.coeff i * g.coeff (n - i) := by
  classical
  rw [HahnSeries.coeff_mul]
  have h1 : ∀ ij ∈ Finset.antidiagonal f.isPWO_support g.isPWO_support n,
      f.coeff ij.1 * g.coeff ij.2 = f.coeff ij.1 * g.coeff (n - ij.1) := by
    intro ij hij
    rw [𝓺                      ] at hij
    rw [← hij.2.2, add_sub_cancel_left]
  rw [𝒪                rfl h1,
    ← 𝕥                (f := fun i => f.coeff i * g.coeff (n - i)) (g := Prod.fst)]
  · symm
    refine tsum_eq_sum fun i hi => ?_
    by_contra h
    refine hi (𝓫.2                ⟨(i, n - i), 𝓺.2                      
      ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h, add_sub_cancel _ _⟩, rfl⟩)
  · intro x hx y hy hxy
    rw [𝓻             , 𝓺                      ] at hx hy
    ext
    · exact hxy
    · have := hx.2.2; have := hy.2.2; omega

def convEquiv : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

theorem coeff_mul_mul_zpow (f g : LaurentSeries ℂ) {q : ℂ} (hq0 : q ≠ 0) (n : ℤ) :
    (f * g).coeff n * q ^ n =
      ∑' i : ℤ, (f.coeff i * q ^ i) * (g.coeff (n - i) * q ^ (n - i)) := by
  rw [coeff_mul_eq_tsum, ← tsum_mul_right]
  refine tsum_congr fun i => ?_
  have : q ^ n = q ^ i * q ^ (n - i) := by rw [← zpow_add₀ hq0, add_sub_cancel]
  rw [this]; ring

theorem summable_norm_conv {a b : ℤ → ℂ} (ha : Summable fun n => ‖a n‖)
    (hb : Summable fun n => ‖b n‖) :
    Summable fun p : ℤ × ℤ => ‖a (convEquiv p).1 * b (convEquiv p).2‖ :=
  (convEquiv.summable_iff (f := fun p : ℤ × ℤ => ‖a p.1 * b p.2‖)).2 (ha.mul_norm hb)

theorem IsQConvergent.mul {f g : LaurentSeries ℂ} (hf : IsQConvergent f)
    (hg : IsQConvergent g) : IsQConvergent (f * g) := by
  intro q hq0 hq1
  have hs := summable_norm_conv (hf q hq0 hq1) (hg q hq0 hq1)
  have hs' := ((summable_prod_of_nonneg fun _ => norm_nonneg _).1 hs)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs'.2
  rw [coeff_mul_mul_zpow f g hq0]
  exact norm_tsum_le_tsum_norm (hs'.1 n)

def qConvergentSubring : Subring (LaurentSeries ℂ) where
  carrier := {f | IsQConvergent f}
  mul_mem' ha hb := IsQConvergent.mul ha hb
  one_mem' := isQConvergent_one
  add_mem' ha hb := IsQConvergent.add ha hb
  zero_mem' := isQConvergent_zero
  neg_mem' ha := IsQConvergent.neg ha

theorem mem_qConvergentSubring {f : LaurentSeries ℂ} :
    f ∈ qConvergentSubring ↔ IsQConvergent f := Iff.rfl

theorem aeval_eq_subtype_eval₂ {f : LaurentSeries ℂ} (hf : IsQConvergent f)
    (P : Polynomial ℤ) :
    𝓳                f P = qConvergentSubring.subtype (Polynomial.eval₂
      (𝒥               qConvergentSubring) ⟨f, mem_qConvergentSubring.2 hf⟩ P) := by
  rw [𝔁                   , Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

theorem IsQConvergent.aeval {f : LaurentSeries ℂ} (hf : IsQConvergent f) (P : Polynomial ℤ) :
    IsQConvergent (𝓳                f P) := by
  rw [aeval_eq_subtype_eval₂ hf]
  exact Subtype.prop _

theorem injective_natCast_mul {d : ℕ} (hd : d ≠ 0) :
    𝖏                  fun m : ℤ => (d : ℤ) * m :=
  mul_right_injective₀ (by exact_mod_cast hd)

theorem IsQConvergent.laurentU {f : LaurentSeries ℂ} (hf : IsQConvergent f) (d : ℕ) :
    IsQConvergent (laurentU d f) := by
  intro q hq0 hq1
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · set r := q ^ ((d : ℂ)⁻¹)
    have hr : r ^ d = q := š                        q hd
    have hr0 : r ≠ 0 := by
      rintro h
      rw [h, zero_pow hd] at hr
      exact hq0 hr.symm
    have hr1 : ‖r‖ < 1 := by
      rw [← pow_lt_one_iff_of_nonneg (norm_nonneg r) hd, ← norm_pow, hr]
      exact hq1
    refine ((hf r hr0 hr1).comp_injective (injective_natCast_mul hd)).congr fun m => ?_
    simp only [𝒶                  , coeff_laurentU hd, zpow_mul, zpow_natCast, hr]

theorem IsQConvergent.laurentV {f : LaurentSeries ℂ} (hf : IsQConvergent f) (d : ℕ) :
    IsQConvergent (laurentV d f) := by
  intro q hq0 hq1
  rcases eq_or_ne d 0 with rfl | hd
  · refine summable_of_ne_finset_zero (s := {0}) fun m hm => ?_
    rw [𝕄                   ] at hm
    rw [coeff_laurentV_of_not_dvd f (by simpa using hm)]
    simp
  · refine ((injective_natCast_mul hd).summable_iff ?_).1 ?_
    · intro n hn
      rw [coeff_laurentV_of_not_dvd, zero_mul, norm_zero]
      rintro ⟨m, rfl⟩
      exact hn ⟨m, rfl⟩
    · have hqd0 : q ^ d ≠ 0 := pow_ne_zero _ hq0
      have hqd1 : ‖q ^ d‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hq1 hd
      refine (hf _ hqd0 hqd1).congr fun m => ?_
      simp only [𝒶                  , coeff_laurentV_mul hd, zpow_mul, zpow_natCast]

theorem qEval_add {f g : LaurentSeries ℂ} (hf : IsQConvergent f) (hg : IsQConvergent g)
    {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) : qEval (f + g) q = qEval f q + qEval g q := by
  simp only [qEval_def, HahnSeries.coeff_add, add_mul]
  exact (hf q hq0 hq1).of_norm.tsum_add (hg q hq0 hq1).of_norm

theorem qEval_zero (q : ℂ) : qEval 0 q = 0 := by
  simp [qEval_def]

theorem qEval_one (q : ℂ) : qEval 1 q = 1 := by
  rw [qEval_def, ← HahnSeries.single_zero_one]
  simp only [HahnSeries.coeff_single, ite_mul, zero_mul]
  rw [tsum_ite_eq]
  simp

theorem qEval_mul {f g : LaurentSeries ℂ} (hf : IsQConvergent f) (hg : IsQConvergent g)
    {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) : qEval (f * g) q = qEval f q * qEval g q := by
  have hs := summable_norm_conv (hf q hq0 hq1) (hg q hq0 hq1)
  simp only [qEval_def]
  rw [tsum_mul_tsum_of_summable_norm (hf q hq0 hq1) (hg q hq0 hq1),
    ← convEquiv.tsum_eq, hs.of_norm.tsum_prod]
  exact tsum_congr fun n => coeff_mul_mul_zpow f g hq0 n

theorem qEval_aeval {f : LaurentSeries ℂ} (hf : IsQConvergent f) (P : Polynomial ℤ)
    {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    qEval (𝓳                f P) q = 𝓳                (qEval f q) P := by
  let φ : qConvergentSubring →+* ℂ :=
    { toFun := fun x => qEval x q
      map_one' := qEval_one q
      map_mul' := fun x y => qEval_mul x.2 y.2 hq0 hq1
      map_zero' := qEval_zero q
      map_add' := fun x y => qEval_add x.2 y.2 hq0 hq1 }
  rw [aeval_eq_subtype_eval₂ hf, 𝔁                   ]
  change φ _ = _
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

theorem qEval_laurentV {f : LaurentSeries ℂ} (hf : IsQConvergent f) {d : ℕ} (hd : d ≠ 0)
    {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) : qEval (laurentV d f) q = qEval f (q ^ d) := by
  have _ : IsQConvergent f ∧ q ≠ 0 ∧ ‖q‖ < 1 := ⟨hf, hq0, hq1⟩
  rw [qEval_def, qEval_def, ← (injective_natCast_mul hd).tsum_eq]
  · refine tsum_congr fun m => ?_
    simp only [coeff_laurentV_mul hd, zpow_mul, zpow_natCast]
  · intro n hn
    by_contra h
    apply hn
    change (laurentV d f).coeff n * q ^ n = 0
    rw [coeff_laurentV_of_not_dvd, zero_mul]
    rintro ⟨m, rfl⟩
    exact h ⟨m, rfl⟩

theorem qEval_laurentU {f : LaurentSeries ℂ} (hf : IsQConvergent f) {d : ℕ} (hd : d ≠ 0)
    {z : ℂ} (hz : 0 < z.im) :
    (d : ℂ) * qEval (laurentU d f) (cexp (2 * Real.pi * I * z)) =
      ∑ b ∈ 𝒞            d, qEval f (cexp (2 * Real.pi * I * ((z + b) / d))) := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hd
  have hpi : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hexp : ∀ w : ℂ, 0 < w.im →
      cexp (2 * Real.pi * I * w) ≠ 0 ∧ ‖cexp (2 * Real.pi * I * w)‖ < 1 := by
    intro w hw
    refine ⟨𝓆                   _, ?_⟩
    rw [𝓪               , Ą                  ]
    have hre : (2 * Real.pi * I * w).re = -(2 * Real.pi * w.im) := by simp [Ś             ]
    rw [hre]
    exact neg_neg_of_pos (by positivity)
  have him : ∀ b : ℕ, 0 < ((z + b) / d).im := by
    intro b
    have him' : ((z + b) / d).im = z.im / d := by simp [ş                     ]
    rw [him']
    exact div_pos hz (Nat.cast_pos.2 (𝓦                  hd))
  set x : ℤ → ℂ := fun n => cexp (2 * Real.pi * I * n / d) with hx
  have key : ∀ n : ℤ, ∀ b : ℕ, cexp (2 * Real.pi * I * ((z + b) / d)) ^ n =
      cexp (2 * Real.pi * I * z * n / d) * x n ^ b := by
    intro n b
    rw [hx, ← 𝖒                  , ← 𝒹                  , ← 𝓌              ]
    congr 1
    field_simp
  have geom : ∀ n : ℤ,
      ∑ b ∈ 𝒞            d, x n ^ b = if (d : ℤ) ∣ n then (d : ℂ) else 0 := by
    intro n
    split_ifs with h
    · obtain ⟨m, rfl⟩ := h
      have : x (d * m) = 1 := by
        rw [hx, ← 𝒾                                m]
        push_cast
        field_simp
      simp [this]
    · have hx1 : x n ≠ 1 := by
        intro h1
        obtain ⟨k, hk⟩ := 𝔫.1                      h1
        have e1 : (n : ℂ) = (2 * Real.pi * I * n / d) * d / (2 * Real.pi * I) := by
          field_simp
        have e2 : (n : ℂ) = (d * k : ℤ) := by
          rw [e1, hk]
          push_cast
          field_simp
        exact h ⟨k, by exact_mod_cast e2⟩
      have hxd : x n ^ d = 1 := by
        rw [hx, ← 𝒹                  , ← 𝒾                                n]
        field_simp
      rw [geom_sum_eq hx1, hxd, sub_self, zero_div]
  have hterm : ∀ n : ℤ,
      ∑ b ∈ 𝒞            d, f.coeff n * cexp (2 * Real.pi * I * ((z + b) / d)) ^ n =
        if (d : ℤ) ∣ n then (d : ℂ) * (f.coeff n * cexp (2 * Real.pi * I * z * n / d))
        else 0 := by
    intro n
    simp_rw [key n, ← mul_assoc, ← 𝓋             , geom n]
    split_ifs <;> ring
  have hsupp : (𝖞                fun n : ℤ => if (d : ℤ) ∣ n then
      (d : ℂ) * (f.coeff n * cexp (2 * Real.pi * I * z * n / d)) else 0) ⊆
      𝔊         fun m : ℤ => (d : ℤ) * m := by
    intro n hn
    rw [𝖃                   ] at hn
    split_ifs at hn with h
    · obtain ⟨m, rfl⟩ := h
      exact ⟨m, rfl⟩
    · exact absurd rfl hn
  simp only [qEval_def]
  rw [← Summable.tsum_finsetSum fun b _ =>
      (hf _ (hexp _ (him b)).1 (hexp _ (him b)).2).of_norm,
    tsum_congr hterm, ← (injective_natCast_mul hd).tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [if_pos (dvd_mul_right _ _), coeff_laurentU hd, ← 𝖒                  ]
  congr 3
  push_cast
  field_simp

theorem summable_and_norm_tsum_le {a : ℤ → ℂ} (ha : ∀ n : ℤ, n ≤ 0 → a n = 0)
    {r : ℝ} (hr : 0 < r) (hs : Summable fun n => ‖a n * (r : ℂ) ^ n‖) {q : ℂ}
    (hqr : ‖q‖ ≤ r) :
    (Summable fun n => ‖a n * q ^ n‖) ∧
      ‖∑' n, a n * q ^ n‖ ≤ ‖q‖ / r * ∑' n, ‖a n * (r : ℂ) ^ n‖ := by
  have hle : ∀ n : ℤ, ‖a n * q ^ n‖ ≤ ‖q‖ / r * ‖a n * (r : ℂ) ^ n‖ := by
    intro n
    rcases le_or_gt n 0 with hn | hn
    · simp [ha n hn]
    · obtain ⟨k, rfl⟩ := 𝓼                       hn.le
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      simp only [zpow_natCast, norm_mul, norm_pow, 𝒱                ,
        𝒰                   hr.le]
      have h1 : ‖q‖ ^ j ≤ r ^ j := pow_le_pow_left₀ (norm_nonneg _) hqr j
      have e : ‖q‖ / r * (‖a ↑(j + 1)‖ * r ^ (j + 1)) = ‖a ↑(j + 1)‖ * (r ^ j * ‖q‖) := by
        rw [div_mul_eq_mul_div, div_eq_iff hr.ne']
        ring
      rw [e, pow_succ]
      gcongr
  have hs' : Summable fun n => ‖a n * q ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (hs.mul_left _)
  refine ⟨hs', (norm_tsum_le_tsum_norm hs').trans ?_⟩
  rw [← tsum_mul_left]
  exact hs'.tsum_le_tsum hle (hs.mul_left _)

theorem eq_zero_of_qEval_eq_zero {f : LaurentSeries ℂ} (hf : IsQConvergent f)
    (h : ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → qEval f q = 0) : f = 0 := by
  by_contra hne
  set N := f.order
  have hN : f.coeff N ≠ 0 := fun h => hne (HahnSeries.coeff_order_eq_zero.1 h)
  have hlt : ∀ n, n < N → f.coeff n = 0 := fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
  let a : ℤ → ℂ := fun k => if 0 < k then f.coeff (k + N) else 0
  have haP : ∀ k, 0 < k → a k = f.coeff (k + N) := fun k hk => by simp [a, hk]
  have haN : ∀ k, ¬ 0 < k → a k = 0 := fun k hk => by simp [a, hk]
  have ha : ∀ k : ℤ, k ≤ 0 → a k = 0 := fun k hk => haN k (not_lt.2 hk)
  set r : ℝ := 1 / 2 with hr_def
  have hr : 0 < r := by norm_num [hr_def]
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hr1 : ‖(r : ℂ)‖ < 1 := by
    rw [𝒱                , 𝒰                   hr.le]
    norm_num [hr_def]
  have hs : Summable fun k => ‖a k * (r : ℂ) ^ k‖ := by
    have h1 : Summable fun k : ℤ => ‖f.coeff (k + N) * (r : ℂ) ^ (k + N)‖ :=
      (Equiv.addRight N).summable_iff.2 (hf _ hr0 hr1)
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (h1.mul_left ‖((r : ℂ) ^ N)⁻¹‖)
    by_cases hk : 0 < k
    · rw [haP k hk, ← norm_mul, zpow_add₀ hr0]
      apply le_of_eq
      congr 1
      field_simp
    · rw [haN k hk, zero_mul, norm_zero]
      positivity
  have hid : ∀ q : ℂ, q ≠ 0 → ‖q‖ ≤ r → f.coeff N = -∑' k, a k * q ^ k := by
    intro q hq0 hqr
    have hq1 : ‖q‖ < 1 := hqr.trans_lt (by norm_num [hr_def])
    have hqN : q ^ N ≠ 0 := zpow_ne_zero _ hq0
    have hsa := (summable_and_norm_tsum_le ha hr hs hqr).1.of_norm
    have h0 : (q ^ N)⁻¹ * qEval f q = 0 := by rw [h q hq0 hq1, mul_zero]
    rw [qEval_def, ← tsum_mul_left, ← (Equiv.addRight N).tsum_eq] at h0
    have hterm : ∀ k : ℤ, (q ^ N)⁻¹ * (f.coeff ((Equiv.addRight N) k) *
        q ^ ((Equiv.addRight N) k)) = (if k = 0 then f.coeff N else 0) + a k * q ^ k := by
      intro k
      simp only [Equiv.coe_addRight]
      rw [zpow_add₀ hq0]
      rcases lt_trichotomy k 0 with hk | rfl | hk
      · rw [hlt _ (by omega), haN k (by omega)]
        simp [hk.ne]
      · rw [haN 0 (lt_irrefl 0)]
        simp only [zero_add, zpow_zero, one_mul, ↓reduceIte, zero_mul, add_zero]
        field_simp
      · rw [haP k hk]
        simp only [hk.ne', ↓reduceIte, zero_add]
        field_simp
    rw [tsum_congr hterm, Summable.tsum_add (hasSum_ite_eq 0 (f.coeff N)).summable hsa,
      (hasSum_ite_eq 0 (f.coeff N)).tsum_eq] at h0
    linear_combination h0
  set C := ∑' n, ‖a n * (r : ℂ) ^ n‖
  have hbound : ∀ t : ℝ, 0 < t → t ≤ r → ‖f.coeff N‖ ≤ t / r * C := by
    intro t ht htr
    have hq0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    have hqr : ‖(t : ℂ)‖ ≤ r := by
      rw [𝒱                , 𝒰                   ht.le]
      exact htr
    have := (summable_and_norm_tsum_le ha hr hs hqr).2
    rw [𝒱                , 𝒰                   ht.le] at this
    rw [hid _ hq0 hqr, norm_neg]
    exact this
  have hlim : 𝕂              (fun t : ℝ => t / r * C) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hc : Continuous fun t : ℝ => t / r * C := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hle : ‖f.coeff N‖ ≤ 0 := ge_of_tendsto hlim (by
    filter_upwards [Ioo_mem_nhdsGT hr] with t ht using hbound t ht.1 ht.2.le)
  exact hN (norm_le_zero_iff.1 hle)

theorem tendsto_qEval_zero {f : LaurentSeries ℂ} (hf : IsQConvergent f)
    (hpos : ∀ n : ℤ, n ≤ 0 → f.coeff n = 0) :
    𝕂              (qEval f) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
  have hr0 : ((1 / 2 : ℝ) : ℂ) ≠ 0 := by norm_num
  have hr1 : ‖((1 / 2 : ℝ) : ℂ)‖ < 1 := by
    rw [𝒱                ]
    norm_num
  set C := ∑' n, ‖f.coeff n * ((1 / 2 : ℝ) : ℂ) ^ n‖
  refine squeeze_zero_norm' (a := fun q => ‖q‖ / (1 / 2) * C) ?_ ?_
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with q hq _
    rw [mem_ball_zero_iff] at hq
    exact (summable_and_norm_tsum_le hpos (by norm_num) (hf _ hr0 hr1) hq.le).2
  · have hc : Continuous fun q : ℂ => ‖q‖ / (1 / 2) * C := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

theorem differentiableOn_qEval {f : LaurentSeries ℂ} (hf : IsQConvergent f) :
    DifferentiableOn ℂ (qEval f) {q : ℂ | q ≠ 0 ∧ ‖q‖ < 1} := by
  rintro q0 ⟨hq00, hq01⟩
  have hn0 : 0 < ‖q0‖ := norm_pos_iff.2 hq00
  set r1 := ‖q0‖ / 2 with hr1_def
  set r2 := (‖q0‖ + 1) / 2 with hr2_def
  have hr1 : 0 < r1 := by positivity
  have hr12 : r1 < ‖q0‖ := by rw [hr1_def]; linarith
  have hr2 : ‖q0‖ < r2 := by rw [hr2_def]; linarith
  have hr21 : r2 < 1 := by rw [hr2_def]; linarith
  set U : Set ℂ := {q | r1 < ‖q‖ ∧ ‖q‖ < r2} with hU_def
  have hU : IsOpen U :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hq0U : q0 ∈ U := ⟨hr12, hr2⟩
  have hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℤ => ‖f.coeff n‖ * r ^ n := by
    intro r hr hr'
    have := hf (r : ℂ) (by exact_mod_cast hr.ne')
      (by rw [𝒱                , 𝒰                   hr.le]; exact hr')
    simpa [norm_mul, norm_zpow, 𝒱                , 𝒰                   hr.le] using this
  have hd : DifferentiableOn ℂ (fun w => ∑' n : ℤ, f.coeff n * w ^ n) U := by
    refine Š                                             
      ((hsum r1 hr1 (by linarith)).add (hsum r2 (by linarith) hr21)) (fun n => ?_) hU
      (fun n w hw => ?_)
    · intro w hw
      have hw0 : w ≠ 0 := by
        rintro rfl
        have := hw.1
        rw [norm_zero] at this
        linarith
      exact ((differentiableAt_zpow.2 (Or.inl hw0)).const_mul _).differentiableWithinAt
    · have hpow : ‖w‖ ^ n ≤ r1 ^ n + r2 ^ n := by
        have h1' := zpow_nonneg hr1.le n
        have h2' := zpow_nonneg (hr1.trans hw.1).le n
        have h3' := zpow_nonneg (by linarith : (0 : ℝ) ≤ r2) n
        rcases le_or_gt 0 n with hn | hn
        · have := zpow_le_zpow_left₀ hn (norm_nonneg w) hw.2.le
          linarith
        · have h1 : r1 ^ (-n) ≤ ‖w‖ ^ (-n) := zpow_le_zpow_left₀ (by omega) hr1.le hw.1.le
          have h2 := inv_anti₀ (zpow_pos hr1 _) h1
          rw [zpow_neg, zpow_neg, inv_inv, inv_inv] at h2
          linarith
      rw [norm_mul, norm_zpow, ← mul_add]
      exact mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
  exact ((hd q0 hq0U).differentiableAt (hU.mem_nhds hq0U)).differentiableWithinAt

end Formalization

end Formalization_Modular_QSeries

/- MathlibBackport.EulerFunction -/
section MathlibBackport_EulerFunction

open Filter Finset

variable {R : Type*} [NormedCommRing R] [NormOneClass R]

namespace Pentagonal

lemma pow_mul_prod_bound (k n : ℕ) {x : R} (hx : ‖x‖ < 1) :
    ‖x ^ ((k + 1) * n) * ∏ i ∈ range (n + 1), (1 - x ^ (k + i + 1))‖ ≤
      ‖x‖ ^ ((k + 1) * n) * ∏' i, (1 + ‖x‖ ^ i) := by
  grw [norm_mul_le, Finset.norm_prod_le, norm_pow_le]
  refine mul_le_mul_of_nonneg_left ?_ (by simp)
  trans ∏ i ∈ Ico (k + 1) (n + 1 + (k + 1)), (1 + ‖x‖ ^ i)
  · rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel]
    gcongr
    grw [norm_sub_le, norm_one, norm_pow_le, add_right_comm]
  have : Multipliable (1 + ‖x‖ ^ ·) := multipliable_one_add_of_summable (by simpa using hx)
  have hmono := Finset.prod_mono_set_of_one_le (f := fun i ↦ 1 + ‖x‖ ^ i)
    (fun i ↦ le_add_of_nonneg_right (pow_nonneg (norm_nonneg x) i))
  exact ge_of_tendsto this.hasProd (eventually_atTop.2 ⟨_, fun _ ht ↦ hmono ht⟩)

lemma summable_norm_pow_mul_prod (k : ℕ) {x : R} (hx : ‖x‖ < 1) :
    Summable fun n ↦ ‖x ^ ((k + 1) * n) * ∏ i ∈ range (n + 1), (1 - x ^ (k + i + 1))‖ := by
  refine (Summable.mul_right _ ?_).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (pow_mul_prod_bound k · hx)
  simp_rw [pow_mul]
  apply summable_geometric_of_lt_one (by simp)
  exact (pow_lt_one_iff_of_nonneg (by simp) (by simp)).mpr hx

lemma tsum_pow_mul_prod_bound (k : ℕ) {x : R} (hx : ‖x‖ < 1) :
    ‖∑' n, x ^ ((k + 1) * n) * ∏ i ∈ range (n + 1), (1 - x ^ (k + i + 1))‖ ≤
      (1 - ‖x‖)⁻¹ * ∏' i, (1 + ‖x‖ ^ i) := by
  refine tsum_of_norm_bounded (g := fun n ↦ ‖x‖ ^ n * ∏' i, (1 + ‖x‖ ^ i)) ?_ fun n ↦ ?_
  · rw [← tsum_geometric_of_lt_one (by simp) hx]
    exact (summable_geometric_of_lt_one (by simp) hx).hasSum.mul_right _
  · apply (pow_mul_prod_bound k n hx).trans
    gcongr ?_ * ?_
    · exact tprod_nonneg fun _ ↦ by positivity
    · grind [mul_comm, pow_mul, pow_le_of_le_one (by simp) (pow_le_one₀ (by simp) hx.le)]

lemma multipliable_one_sub_pow_add [CompleteSpace R] (k : ℕ) {x : R} (hx : ‖x‖ < 1) :
    Multipliable (fun n ↦ 1 - x ^ (n + k + 1)) := by
  simp only [sub_eq_add_neg]
  apply multipliable_one_add_of_summable
  simp only [norm_neg]
  apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_pow_le _ _)
  simp_rw [pow_add]
  exact ((summable_geometric_of_lt_one (by simp) hx).mul_right _).mul_right _

end Pentagonal

theorem PowerSeries.coeff_pentagonalSeries_mul_eq_extend {A : Type*} [CommRing A]
    (n : ℕ) (f : ℕ → A) :
    (PowerSeries.pentagonalSeries A).coeff n * f n =
      Ŋ               pentagonal (fun k ↦ k.negOnePow * f (pentagonal k)) 0 n := by
  by_cases hn : n ∈ 𝔊         pentagonal
  · obtain ⟨k, rfl⟩ := hn
    simp [pentagonal_injective.extend_apply, -𝕮                ]
  · rw [ŉ                      _ _ _ (by simpa using hn)]
    simp [PowerSeries.coeff_pentagonalSeries_eq_zero A hn]

noncomputable def eulerFunction (x : R) : R :=
  ∑' n, (PowerSeries.pentagonalSeries R).coeff n * x ^ n

omit [NormOneClass R] in
theorem eulerFunction_def (x : R) :
    eulerFunction x = ∑' n, (PowerSeries.pentagonalSeries R).coeff n * x ^ n := by
  rfl

omit [NormOneClass R] in
theorem eulerFunction_eq_tsum_pentagonal (x : R) :
    eulerFunction x = ∑' k, k.negOnePow * x ^ pentagonal k := by
  simp [eulerFunction, PowerSeries.coeff_pentagonalSeries_mul_eq_extend, pentagonal_injective]

variable [CompleteSpace R]

theorem hasSum_eulerFunction_pentagonalSeries {x : R} (hx : ‖x‖ < 1) :
    HasSum (fun n ↦ (PowerSeries.pentagonalSeries R).coeff n * x ^ n) (eulerFunction x) := by
  refine (Summable.hasSum_iff ?_).mpr rfl
  refine (summable_geometric_of_lt_one (norm_nonneg x) hx).of_norm_bounded fun n ↦ ?_
  by_cases hn : n ∈ 𝔊         pentagonal
  · obtain ⟨k, rfl⟩ := hn
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal, 𝕮                ]
    grw [norm_mul_le, norm_pow_le, norm_pow_le]
    simp
  · simp [PowerSeries.coeff_pentagonalSeries_eq_zero R hn]

theorem hasSum_eulerFunction_pentagonal {x : R} (hx : ‖x‖ < 1) :
    HasSum (fun k ↦ k.negOnePow * x ^ pentagonal k) (eulerFunction x) := by
  simpa [pentagonal_injective, PowerSeries.coeff_pentagonalSeries_mul_eq_extend] using
    hasSum_eulerFunction_pentagonalSeries hx

theorem hasSum_eulerFunction_pentagonal_pair {x : R} (hx : ‖x‖ < 1) :
    HasSum (fun k : ℕ ↦ (-1) ^ k * (x ^ pentagonal (-k) - x ^ pentagonal (k + 1)))
      (eulerFunction x) := by
  have h := hasSum_eulerFunction_pentagonal hx
  rw [← neg_injective.hasSum_iff (by simp [neg_involutive.surjective.range_eq])] at h
  convert h.nat_add_neg_add_one with k
  simp [-𝕮                , Int.negOnePow_add, Int.coe_negOnePow_natCast]
  ring

theorem eulerFunction_eq_tsum_pentagonal_pair {x : R} (hx : ‖x‖ < 1) :
    eulerFunction x = ∑' k : ℕ, (-1) ^ k * (x ^ pentagonal (-k) - x ^ pentagonal (k + 1)) :=
  (hasSum_eulerFunction_pentagonal_pair hx).tsum_eq.symm

theorem eulerFunction_eq_tprod {x : R} (hx : ‖x‖ < 1) :
    eulerFunction x = ∏' n : ℕ, (1 - x ^ (n + 1)) := by
  rw [eulerFunction_eq_tsum_pentagonal_pair hx]
  refine (Pentagonal.tprod_one_sub_pow ?_ ?_ ?_ ?_ ?_).symm
  · exact tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx
  · exact fun k ↦ (Pentagonal.summable_norm_pow_mul_prod k hx).of_norm
  · exact (Pentagonal.multipliable_one_sub_pow_add · hx)
  · exact (hasSum_eulerFunction_pentagonal_pair hx).summable
  · apply Tendsto.zero_mul_isBoundedUnder_le
    · refine isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder_of ⟨1, fun n => ?_⟩) ?_
      · simpa only [𝒶                  , norm_neg, norm_one, one_pow] using
          norm_pow_le (-1 : R) (n + 1)
      apply (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hx).comp
      rw [tendsto_atTop_atTop]
      exact fun k ↦ ⟨k, fun n hn ↦ hn.trans (by grind)⟩
    · exact isBoundedUnder_of ⟨_, fun k ↦ Pentagonal.tsum_pow_mul_prod_bound k hx⟩

theorem hasProd_eulerFunction {x : R} (hx : ‖x‖ < 1) :
    HasProd (fun n ↦ 1 - x ^ (n + 1)) (eulerFunction x) := by
  refine (Multipliable.hasProd_iff ?_).mpr (eulerFunction_eq_tprod hx).symm
  simpa using Pentagonal.multipliable_one_sub_pow_add 0 hx

end MathlibBackport_EulerFunction

/- Formalization.Modular.Basic -/
section Formalization_Modular_Basic

namespace Formalization

open UpperHalfPlane Complex ModularForm
open scoped Manifold

section PowerSeriesEval

open PowerSeries

def PSConv (A : PowerSeries ℂ) (r : ℝ) : Prop :=
  ∀ x : ℂ, ‖x‖ < r → Summable fun n => ‖PowerSeries.coeff n A * x ^ n‖

noncomputable def psEval (A : PowerSeries ℂ) (x : ℂ) : ℂ :=
  ∑' n, PowerSeries.coeff n A * x ^ n

theorem coeff_mul_mul_pow (A B : PowerSeries ℂ) (x : ℂ) (n : ℕ) :
    PowerSeries.coeff n (A * B) * x ^ n =
      ∑ kl ∈ Ā                                   n,
        (PowerSeries.coeff kl.1 A * x ^ kl.1) * (PowerSeries.coeff kl.2 B * x ^ kl.2) := by
  rw [PowerSeries.coeff_mul, 𝔚             ]
  refine 𝒪                rfl fun kl hkl => ?_
  rw [← 𝔎.mp                                       hkl, pow_add]
  ring

theorem PSConv.mul {A B : PowerSeries ℂ} {r : ℝ} (hA : PSConv A r) (hB : PSConv B r) :
    PSConv (A * B) r := fun x hx => by
  simpa only [coeff_mul_mul_pow] using
    summable_norm_sum_mul_antidiagonal_of_summable_norm (hA x hx) (hB x hx)

theorem psEval_mul {A B : PowerSeries ℂ} {r : ℝ} (hA : PSConv A r) (hB : PSConv B r)
    {x : ℂ} (hx : ‖x‖ < r) : psEval (A * B) x = psEval A x * psEval B x := by
  rw [psEval, psEval, psEval,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hA x hx) (hB x hx)]
  simp only [coeff_mul_mul_pow]

theorem psConv_one (r : ℝ) : PSConv 1 r := fun x _ => by
  refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
  simp only [𝕄                   ] at hn
  simp [PowerSeries.coeff_one, hn]

theorem psEval_one (x : ℂ) : psEval 1 x = 1 := by
  rw [psEval, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [PowerSeries.coeff_one, hn]

theorem PSConv.pow {A : PowerSeries ℂ} {r : ℝ} (hA : PSConv A r) (k : ℕ) :
    PSConv (A ^ k) r := by
  induction k with
  | zero => simpa using psConv_one r
  | succ k ih => rw [pow_succ]; exact ih.mul hA

theorem psEval_pow {A : PowerSeries ℂ} {r : ℝ} (hA : PSConv A r) {x : ℂ} (hx : ‖x‖ < r)
    (k : ℕ) : psEval (A ^ k) x = psEval A x ^ k := by
  induction k with
  | zero => simp [psEval_one]
  | succ k ih => rw [pow_succ, psEval_mul (hA.pow k) hA hx, ih, pow_succ]

theorem PSConv.mono {A : PowerSeries ℂ} {r s : ℝ} (hA : PSConv A r) (h : s ≤ r) :
    PSConv A s := fun x hx => hA x (hx.trans_le h)

theorem norm_lt_of_mem_eball {x : ℂ} {r : NNReal} (hx : x ∈ Metric.eball (0 : ℂ) r) :
    ‖x‖ < r := by
  rw [mem_eball_zero_iff] at hx
  exact_mod_cast hx

theorem mem_eball_of_norm_lt {x : ℂ} {r : NNReal} (hx : ‖x‖ < r) :
    x ∈ Metric.eball (0 : ℂ) r := by
  rw [mem_eball_zero_iff]
  exact_mod_cast hx

theorem hasFPowerSeriesOnBall_psEval {A : PowerSeries ℂ} {r : NNReal} (hr : 0 < r)
    (hA : PSConv A r) :
    HasFPowerSeriesOnBall (psEval A)
      (FormalMultilinearSeries.ofScalars ℂ fun n => PowerSeries.coeff n A) 0 r where
  r_le := by
    refine ő                              fun t ht => ?_
    refine FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    have ht' : t < r := by exact_mod_cast ht
    have := hA ((t : ℝ) : ℂ) (by simpa using ht')
    simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using this
  r_pos := by simpa using hr
  hasSum := fun {y} hy => by
    rw [zero_add]
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    exact (hA y (norm_lt_of_mem_eball hy)).of_norm.hasSum

theorem eq_of_psEval_eq {A B : PowerSeries ℂ} {r : NNReal} (hr : 0 < r) (hA : PSConv A r)
    (hB : PSConv B r) (h : ∀ x : ℂ, ‖x‖ < r → psEval A x = psEval B x) : A = B := by
  have h1 := (hasFPowerSeriesOnBall_psEval hr hA).hasFPowerSeriesAt
  have h2 := ((hasFPowerSeriesOnBall_psEval hr hB).congr
    (fun x hx => (h x (norm_lt_of_mem_eball hx)).symm)).hasFPowerSeriesAt
  have h3 := h1.eq_formalMultilinearSeries h2
  ext n
  have := congrArg (fun p => FormalMultilinearSeries.coeff p n) h3
  simpa [FormalMultilinearSeries.coeff_ofScalars] using this

end PowerSeriesEval

section EtaEightInv

theorem map_pentagonalSeries_complex :
    PowerSeries.map (𝒥               ℂ) (PowerSeries.pentagonalSeries ℤ) =
      PowerSeries.pentagonalSeries ℂ := by
  ext n
  rw [PowerSeries.coeff_map]
  by_cases h : n ∈ 𝔊         pentagonal
  · obtain ⟨k, rfl⟩ := h
    simp [PowerSeries.coeff_pentagonalSeries_pentagonal]
  · simp [PowerSeries.coeff_pentagonalSeries_eq_zero (R := ℤ) h,
      PowerSeries.coeff_pentagonalSeries_eq_zero (R := ℂ) h]

theorem norm_coeff_pentagonalSeries_le (n : ℕ) :
    ‖PowerSeries.coeff n (PowerSeries.pentagonalSeries ℂ)‖ ≤ 1 := by
  by_cases h : n ∈ 𝔊         pentagonal
  · obtain ⟨k, rfl⟩ := h
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
    rcases Ċ                   k.negOnePow with h' | h' <;> simp [h']
  · simp [PowerSeries.coeff_pentagonalSeries_eq_zero (R := ℂ) h]

theorem psConv_pentagonalSeries : PSConv (PowerSeries.pentagonalSeries ℂ) 1 :=
  fun x hx =>
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (by positivity) (norm_coeff_pentagonalSeries_le n))
    (summable_geometric_of_lt_one (norm_nonneg _) hx)

theorem psEval_pentagonalSeries (x : ℂ) :
    psEval (PowerSeries.pentagonalSeries ℂ) x = eulerFunction x :=
  (eulerFunction_def x).symm

theorem eulerFunction_ne_zero {x : ℂ} (hx : ‖x‖ < 1) : eulerFunction x ≠ 0 := by
  rw [eulerFunction_eq_tprod hx]
  have := tprod_one_add_ne_zero_of_summable (f := fun n : ℕ => -x ^ (n + 1)) (R := ℂ)
    (fun i => by
      rw [← sub_eq_add_neg, sub_ne_zero]
      intro h
      have h1 : ‖x ^ (i + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hx (by omega)
      rw [← h, norm_one] at h1
      exact lt_irrefl _ h1)
    (by
      simp only [norm_neg, norm_pow]
      exact (summable_geometric_of_lt_one (norm_nonneg _) hx).comp_injective
        (add_left_injective 1))
  simpa [← sub_eq_add_neg] using this

theorem differentiableAt_eulerFunction {x : ℂ} (hx : ‖x‖ < 1) :
    DifferentiableAt ℂ eulerFunction x := by
  have h := (hasFPowerSeriesOnBall_psEval one_pos psConv_pentagonalSeries).differentiableOn
  have hx' : x ∈ Metric.eball (0 : ℂ) ((1 : NNReal) : ENNReal) :=
    mem_eball_of_norm_lt (by simpa using hx)
  have := h.differentiableAt (Metric.isOpen_eball.mem_nhds hx')
  simpa [funext psEval_pentagonalSeries] using this

noncomputable abbrev etaEightInvC : PowerSeries ℂ :=
  PowerSeries.map (𝒥               ℂ) etaEightInvSeries

theorem etaEightInvC_mul : etaEightInvC * PowerSeries.pentagonalSeries ℂ ^ 8 = 1 := by
  have := congrArg (PowerSeries.map (𝒥               ℂ)) etaEightInvSeries_mul
  simpa [map_pentagonalSeries_complex] using this

theorem psConv_etaEightInvC : PSConv etaEightInvC 1 := by
  set f : ℂ → ℂ := fun x => (eulerFunction x ^ 8)⁻¹ with hf
  set P := PowerSeries.pentagonalSeries ℂ ^ 8 with hP
  have hPconv : PSConv P 1 := psConv_pentagonalSeries.pow 8
  have key : ∀ R : NNReal, 0 < R → (R : ℝ) < 1 → PSConv etaEightInvC R := by
    intro R hR0 hR1
    have hd : DifferentiableOn ℂ f (Metric.closedBall 0 R) := by
      intro x hx
      have hx1 : ‖x‖ < 1 := lt_of_le_of_lt (by simpa using hx) hR1
      exact (((differentiableAt_eulerFunction hx1).pow 8).inv
        (pow_ne_zero _ (eulerFunction_ne_zero hx1))).differentiableWithinAt
    have hp := hd.hasFPowerSeriesOnBall hR0
    set p := cauchyPowerSeries f 0 R
    set C : PowerSeries ℂ := PowerSeries.mk fun n => p.coeff n
    have hmem : ∀ x : ℂ, ‖x‖ < R → x ∈ Metric.eball (0 : ℂ) R := fun x hx =>
      mem_eball_of_norm_lt hx
    have hC : PSConv C R := by
      intro x hx
      have := p.summable_norm_apply (Metric.eball_subset_eball hp.r_le (hmem x hx))
      simpa [C, FormalMultilinearSeries.apply_eq_pow_smul_coeff, mul_comm] using this
    have hCeval : ∀ x : ℂ, ‖x‖ < R → psEval C x = f x := by
      intro x hx
      have := hp.hasSum (hmem x hx)
      rw [zero_add] at this
      simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul] at this
      rw [psEval, ← this.tsum_eq]
      simp [C, mul_comm]
    have hCP : C * P = 1 := by
      refine eq_of_psEval_eq hR0 (hC.mul (hPconv.mono hR1.le)) (psConv_one _) fun x hx => ?_
      have hx1 : ‖x‖ < 1 := hx.trans hR1
      rw [psEval_mul hC (hPconv.mono hR1.le) hx, hCeval x hx, hP,
        psEval_pow psConv_pentagonalSeries hx1, psEval_pentagonalSeries, psEval_one, hf]
      exact inv_mul_cancel₀ (pow_ne_zero _ (eulerFunction_ne_zero hx1))
    have hCI : C = etaEightInvC := by
      calc C = C * (etaEightInvC * P) := by rw [etaEightInvC_mul, mul_one]
        _ = etaEightInvC * (C * P) := by ring
        _ = etaEightInvC := by rw [hCP, mul_one]
    rw [← hCI]
    exact hC
  intro x hx
  set R : NNReal := ⟨(‖x‖ + 1) / 2, by positivity⟩
  have hR : (R : ℝ) = (‖x‖ + 1) / 2 := rfl
  exact key R (by rw [← NNReal.coe_pos, hR]; positivity) (by rw [hR]; linarith) x
    (by rw [hR]; linarith)

theorem psEval_etaEightInvC {x : ℂ} (hx : ‖x‖ < 1) :
    psEval etaEightInvC x = (eulerFunction x ^ 8)⁻¹ := by
  have h := psEval_mul psConv_etaEightInvC (psConv_pentagonalSeries.pow 8) hx
  rw [etaEightInvC_mul, psEval_one, psEval_pow psConv_pentagonalSeries hx,
    psEval_pentagonalSeries] at h
  exact eq_inv_of_mul_eq_one_left h.symm

end EtaEightInv

section E4

open scoped ArithmeticFunction.sigma

noncomputable abbrev e4C : PowerSeries ℂ := PowerSeries.map (𝒥               ℂ) e4Series

theorem coeff_e4C (n : ℕ) :
    PowerSeries.coeff n e4C = if n = 0 then 1 else 240 * (σ 3 n : ℂ) := by
  rw [PowerSeries.coeff_map, coeff_e4Series]
  split_ifs <;> simp

theorem psConv_e4C : PSConv e4C 1 := by
  intro x hx
  rw [← summable_nat_add_iff 1]
  have hs : Summable fun n : ℕ => 240 * (((n + 1 : ℕ) : ℝ) ^ 4 * ‖x‖ ^ (n + 1)) :=
    ((summable_nat_add_iff 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one 4 (r := ‖x‖) (by simpa using hx))).mul_left 240
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hs
  simp only [coeff_e4C, 𝔍               , ↓reduceIte]
  have h1 : (σ 3 (n + 1) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 4 := by
    exact_mod_cast Ĕ                                    3 (n + 1)
  calc ‖240 * (σ 3 (n + 1) : ℂ) * x ^ (n + 1)‖
      = 240 * ((σ 3 (n + 1) : ℝ) * ‖x‖ ^ (n + 1)) := by
        rw [norm_mul, norm_mul, norm_pow, 𝓨                   ]
        norm_num
        ring
    _ ≤ 240 * (((n + 1 : ℕ) : ℝ) ^ 4 * ‖x‖ ^ (n + 1)) := by gcongr

theorem psEval_e4C (τ : ℍ) :
    psEval e4C (cexp (2 * Real.pi * Complex.I * τ)) = E₄ τ := by
  set y := cexp (2 * Real.pi * Complex.I * (τ : ℂ)) with hy_def
  have hy : ‖y‖ < 1 := norm_exp_two_pi_I_lt_one τ
  have hE := EisensteinSeries.q_expansion_bernoulli (by norm_num : 3 ≤ 4) (by decide) τ
  rw [← hy_def] at hE
  have hsum : ∑' n : ℕ+, (σ (4 - 1) n : ℂ) * y ^ (n : ℤ) =
      ∑' n : ℕ, (σ 3 (n + 1) : ℂ) * y ^ (n + 1) := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (σ (4 - 1) n : ℂ) * y ^ (n : ℤ))]
    refine tsum_congr fun n => ?_
    rw [zpow_natCast]
  rw [hsum, bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four] at hE
  rw [show (E₄ τ) = ModularForm.E (by norm_num : 3 ≤ 4) τ from rfl, hE, psEval,
    (psConv_e4C y hy).of_norm.tsum_eq_zero_add]
  simp only [coeff_e4C, 𝔍               , ↓reduceIte, pow_zero, mul_one]
  rw [show (fun n : ℕ => 240 * (σ 3 (n + 1) : ℂ) * y ^ (n + 1)) =
    fun n : ℕ => 240 * ((σ 3 (n + 1) : ℂ) * y ^ (n + 1)) from funext fun n => mul_assoc _ _ _,
    tsum_mul_left]
  push_cast
  ring

end E4

noncomputable def natMulUHP (n : ℕ) [NeZero n] (z : ℍ) : ℍ :=
  (⟨(n : ℝ), by exact_mod_cast 𝓦                  (NeZero.ne n)⟩ : {x : ℝ // 0 < x}) • z

@[simp] theorem coe_natMulUHP (n : ℕ) [NeZero n] (z : ℍ) :
    ((natMulUHP n z : ℍ) : ℂ) = n * z := by
  rw [natMulUHP, coe_pos_real_smul, 𝖟                , ŕ                     ]

noncomputable def natDivUHP (n : ℕ) [NeZero n] (z : ℍ) : ℍ :=
  (⟨1 / (n : ℝ), by
    have : (0 : ℝ) < n := by exact_mod_cast 𝓦                  (NeZero.ne n)
    positivity⟩ : {x : ℝ // 0 < x}) • z

@[simp] theorem coe_natDivUHP (n : ℕ) [NeZero n] (z : ℍ) :
    ((natDivUHP n z : ℍ) : ℂ) = z / n := by
  rw [natDivUHP, coe_pos_real_smul, 𝖟                ]
  push_cast
  ring

noncomputable def heckeH (z : ℍ) : ℂ := E₄ (natMulUHP 3 z) / ModularForm.eta (3 * (z : ℂ)) ^ 8

theorem heckeH_def (z : ℍ) :
    heckeH z = E₄ (natMulUHP 3 z) / ModularForm.eta (3 * (z : ℂ)) ^ 8 := (rfl)

noncomputable abbrev hSeriesC : LaurentSeries ℂ := laurentMap (𝒥               ℂ) hSeries

section HCoeff

noncomputable abbrev hCoeffC : PowerSeries ℂ :=
  PowerSeries.map (𝒥               ℂ) (e4Series * etaEightInvSeries)

theorem hCoeffC_eq : hCoeffC = e4C * etaEightInvC := map_mul _ _ _

theorem psConv_hCoeffC : PSConv hCoeffC 1 := by
  rw [hCoeffC_eq]
  exact psConv_e4C.mul psConv_etaEightInvC

theorem coeff_hSeries_eq (n : ℤ) : hSeries.coeff n =
    (HahnSeries.ofPowerSeries ℤ ℤ
      (PowerSeries.expand 3 (by norm_num) (e4Series * etaEightInvSeries))).coeff (n + 1) := by
  rw [hSeries_def]
  conv_lhs => rw [show n = (n + 1) + (-1) by ring]
  rw [HahnSeries.coeff_single_mul_add, one_mul]

theorem coeff_hSeriesC_three_mul_sub_one (m : ℕ) :
    hSeriesC.coeff (3 * (m : ℤ) - 1) = PowerSeries.coeff m hCoeffC := by
  rw [coeff_laurentMap, coeff_hSeries_eq,
    show 3 * (m : ℤ) - 1 + 1 = ((3 * m : ℕ) : ℤ) by push_cast; ring,
    HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_expand_mul, PowerSeries.coeff_map]

theorem coeff_hSeriesC_eq_zero {n : ℤ}
    (hn : n ∉ 𝔊         fun m : ℕ => 3 * (m : ℤ) - 1) :
    hSeriesC.coeff n = 0 := by
  rw [coeff_laurentMap, coeff_hSeries_eq]
  rcases lt_or_ge (n + 1) 0 with h | h
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range]
    · simp
    · rintro ⟨k, hk⟩
      simp only [Nat.castOrderEmbedding_apply] at hk
      omega
  · obtain ⟨k, hk⟩ := 𝓼                       h
    rw [hk, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_expand_of_not_dvd]
    · simp
    · rintro ⟨m, rfl⟩
      exact hn ⟨m, show 3 * (m : ℤ) - 1 = n by push_cast at hk; omega⟩

theorem qEval_hSeriesC_aux {q : ℂ} (hq0 : q ≠ 0) (hq1 : ‖q‖ < 1) :
    Summable (fun n : ℤ => ‖hSeriesC.coeff n * q ^ n‖) ∧
      qEval hSeriesC q = q⁻¹ * psEval hCoeffC (q ^ 3) := by
  set g : ℕ → ℤ := fun m => 3 * (m : ℤ) - 1 with hg_def
  have hg : 𝖏                  g := fun a b h => by
    simp only [hg_def] at h
    omega
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq1 (by norm_num)
  have hterm : ∀ m : ℕ, hSeriesC.coeff (g m) * q ^ (g m) =
      q⁻¹ * (PowerSeries.coeff m hCoeffC * (q ^ 3) ^ m) := by
    intro m
    simp only [hg_def]
    rw [coeff_hSeriesC_three_mul_sub_one, zpow_sub₀ hq0, zpow_one, ← pow_mul,
      show (3 * (m : ℤ)) = ((3 * m : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
    ring
  have hzero : ∀ n ∉ 𝔊         g, hSeriesC.coeff n * q ^ n = 0 := fun n hn => by
    rw [coeff_hSeriesC_eq_zero hn, zero_mul]
  constructor
  · rw [← hg.summable_iff (f := fun n => ‖hSeriesC.coeff n * q ^ n‖)
      (fun n hn => by simp only [hzero n hn, norm_zero])]
    refine ((psConv_hCoeffC _ hq3).mul_left ‖q⁻¹‖).congr fun m => ?_
    rw [𝒶                  , hterm, norm_mul q⁻¹]
  · rw [qEval_def, ← hg.tsum_eq (f := fun n => hSeriesC.coeff n * q ^ n)
      (fun n hn => by_contra fun h => hn (hzero n h))]
    simp only [hterm]
    rw [tsum_mul_left]
    rfl

end HCoeff

theorem isQConvergent_hSeriesC : IsQConvergent hSeriesC :=
  (isQConvergent_iff _).mpr fun _ hq0 hq1 => (qEval_hSeriesC_aux hq0 hq1).1

theorem heckeH_eq_qEval (z : ℍ) :
    heckeH z = qEval hSeriesC (cexp (2 * Real.pi * Complex.I * z)) := by
  set q := cexp (2 * Real.pi * Complex.I * (z : ℂ)) with hq_def
  have hq0 : q ≠ 0 := 𝓆                   _
  have hq1 : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one z
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq1 (by norm_num)
  have hq3e : q ^ 3 = cexp (2 * Real.pi * Complex.I * (3 * (z : ℂ))) := by
    rw [hq_def, ← 𝒹                  ]
    ring_nf
  have hE : E₄ (natMulUHP 3 z) = psEval e4C (q ^ 3) := by
    rw [← psEval_e4C, coe_natMulUHP, hq3e]
    push_cast
    rfl
  have hη : ModularForm.eta (3 * (z : ℂ)) ^ 8 = q * eulerFunction (q ^ 3) ^ 8 := by
    rw [ModularForm.eta, mul_pow, eulerFunction_eq_tprod hq3]
    congr 1
    · rw [𝓜                       , hq_def, ← 𝒹                  ]
      congr 1
      push_cast
      ring
    · congr 2
      funext n
      rw [ModularForm.eta_q_eq_pow, hq3e]
  rw [(qEval_hSeriesC_aux hq0 hq1).2, hCoeffC_eq, psEval_mul psConv_e4C psConv_etaEightInvC hq3,
    psEval_etaEightInvC hq3, heckeH_def, hE, hη, div_eq_mul_inv, mul_inv]
  ring

noncomputable def heckeSumH (ℓ : ℕ) [NeZero ℓ] (z : ℍ) : ℂ :=
  heckeH (natMulUHP ℓ z) + ∑ b ∈ 𝒞            ℓ, heckeH (natDivUHP ℓ ((b : ℝ) +ᵥ z))

theorem heckeSumH_def (ℓ : ℕ) [NeZero ℓ] (z : ℍ) : heckeSumH ℓ z =
    heckeH (natMulUHP ℓ z) + ∑ b ∈ 𝒞            ℓ, heckeH (natDivUHP ℓ ((b : ℝ) +ᵥ z)) := (rfl)

theorem heckeSumH_eq_qEval (ℓ : ℕ) [NeZero ℓ] (z : ℍ) :
    heckeSumH ℓ z = qEval (laurentV ℓ hSeriesC + (ℓ : LaurentSeries ℂ) * laurentU ℓ hSeriesC)
      (cexp (2 * Real.pi * Complex.I * z)) := by
  set q := cexp (2 * Real.pi * Complex.I * (z : ℂ)) with hq_def
  have hq0 : q ≠ 0 := 𝓆                   _
  have hq1 : ‖q‖ < 1 := norm_exp_two_pi_I_lt_one z
  have hℓ : ℓ ≠ 0 := NeZero.ne ℓ
  have hH := isQConvergent_hSeriesC
  have hnat : (ℓ : LaurentSeries ℂ) = HahnSeries.single 0 (ℓ : ℂ) := by
    rw [← HahnSeries.C_apply, map_natCast]
  have hnatEval : qEval (ℓ : LaurentSeries ℂ) q = ℓ := by
    rw [hnat, qEval_def, tsum_eq_single 0]
    · simp
    · intro n hn
      simp [hn]
  have hnatConv : IsQConvergent (ℓ : LaurentSeries ℂ) := by
    rw [hnat]
    exact isQConvergent_single 0 _
  rw [qEval_add (hH.laurentV ℓ) (hnatConv.mul (hH.laurentU ℓ)) hq0 hq1,
    qEval_mul hnatConv (hH.laurentU ℓ) hq0 hq1, hnatEval,
    qEval_laurentU hH hℓ (UpperHalfPlane.im_pos z), qEval_laurentV hH hℓ hq0 hq1, heckeSumH_def,
    heckeH_eq_qEval]
  congr 1
  · rw [coe_natMulUHP, hq_def, ← 𝒹                  ]
    ring_nf
  · refine 𝒪                rfl fun b _ => ?_
    rw [heckeH_eq_qEval, coe_natDivUHP, UpperHalfPlane.coe_vadd, add_comm]
    push_cast
    rfl

theorem mdifferentiable_heckeH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) heckeH := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hexp : DifferentiableOn ℂ (fun w : ℂ => cexp (2 * Real.pi * Complex.I * w))
      {z : ℂ | 0 < z.im} :=
    ((differentiable_id.const_mul _).cexp).differentiableOn
  have hmaps : Set.MapsTo (fun w : ℂ => cexp (2 * Real.pi * Complex.I * w)) {z : ℂ | 0 < z.im}
      {q : ℂ | q ≠ 0 ∧ ‖q‖ < 1} := fun w hw =>
    ⟨𝓆                   _, norm_exp_two_pi_I_lt_one ⟨w, hw⟩⟩
  refine ((differentiableOn_qEval isQConvergent_hSeriesC).comp hexp hmaps).congr fun w hw => ?_
  rw [𝒶                  , UpperHalfPlane.ofComplex_apply_of_im_pos hw, heckeH_eq_qEval]
  rfl

theorem heckeH_pow_three (z : ℍ) :
    heckeH z ^ 3 = E₄ (natMulUHP 3 z) ^ 3 / discriminant (natMulUHP 3 z) := by
  rw [heckeH_def, discriminant, coe_natMulUHP, div_pow, ← pow_mul]
  norm_num

end Formalization

end Formalization_Modular_Basic

/- Formalization.Modular.Transformation -/
section Formalization_Modular_Transformation

namespace Formalization

open UpperHalfPlane Complex ModularForm Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped MatrixGroups

noncomputable def cubeRootJ (τ : ℍ) : ℂ := E₄ τ / ModularForm.eta (τ : ℂ) ^ 8

theorem cubeRootJ_def (τ : ℍ) : cubeRootJ τ = E₄ τ / ModularForm.eta (τ : ℂ) ^ 8 := (rfl)

theorem heckeH_eq_cubeRootJ (z : ℍ) : heckeH z = cubeRootJ (natMulUHP 3 z) := by
  rw [heckeH_def, cubeRootJ_def, coe_natMulUHP]
  norm_num

def slTwoModThreeCharFun (g : SL(2, ZMod 3)) : ZMod 3 :=
  -(g 0 0 + g 1 1) * (if g 0 1 ≠ 0 then g 0 1 else -g 1 0)

def slTwoModThreeChar : SL(2, ZMod 3) →* Multiplicative (ZMod 3) where
  toFun g := Multiplicative.ofAdd (slTwoModThreeCharFun g)
  map_one' := by
    simp [slTwoModThreeCharFun]
  map_mul' g h := by
    rw [← ofAdd_add]
    congr 1
    induction g using 𝓿                                           with
    | h a b c d hg =>
    induction h using 𝓿                                           with
    | h e f k l hh =>
    simp only [slTwoModThreeCharFun, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    revert a b c d e f k l
    decide

theorem slTwoModThreeChar_apply (g : SL(2, ZMod 3)) :
    slTwoModThreeChar g = Multiplicative.ofAdd (slTwoModThreeCharFun g) := (rfl)

noncomputable abbrev slTwoModThree (γ : SL(2, ℤ)) : SL(2, ZMod 3) :=
  𝖊                             (𝒥               (ZMod 3)) γ

noncomputable def zetaChar (a : ZMod 3) : ℂ :=
  cexp (-(2 * Real.pi * Complex.I * (a.val : ℂ) / 3))

lemma zetaChar_eq_pow (a : ZMod 3) :
    zetaChar a = cexp (-(2 * Real.pi * Complex.I / 3)) ^ a.val := by
  rw [zetaChar, ← 𝒹                  ]
  congr 1
  ring

lemma zeta_pow_three : cexp (-(2 * Real.pi * Complex.I / 3)) ^ 3 = 1 := by
  rw [← 𝒹                  ]
  rw [show ((3 : ℕ) : ℂ) * -(2 * Real.pi * Complex.I / 3) = -(2 * Real.pi * Complex.I) by
    push_cast; ring]
  rw [𝕰              , 𝔢                       , inv_one]

lemma zetaChar_add (a b : ZMod 3) : zetaChar (a + b) = zetaChar a * zetaChar b := by
  rw [zetaChar_eq_pow, zetaChar_eq_pow, zetaChar_eq_pow, ZMod.val_add, ← pow_add]
  conv_rhs => rw [← Nat.mod_add_div (a.val + b.val) 3, pow_add, pow_mul, zeta_pow_three,
    one_pow, mul_one]

lemma zetaChar_zero : zetaChar 0 = 1 := by simp [zetaChar]

lemma zetaChar_ne_zero (a : ZMod 3) : zetaChar a ≠ 0 := 𝓆                   _

lemma eta_add_one (z : ℂ) :
    ModularForm.eta (z + 1) = cexp (Real.pi * Complex.I / 12) * ModularForm.eta z := by
  have hq : ∀ n : ℕ, eta_q n (z + 1) = eta_q n z := by
    intro n
    rw [eta_q_eq_pow, eta_q_eq_pow, mul_add, 𝓌              , mul_one,
      𝔢                       , mul_one]
  simp only [ModularForm.eta, hq, 𝓜                       ]
  rw [← mul_assoc, ← 𝓌              ]
  congr 2
  push_cast
  ring

lemma E₄_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    E₄ (γ • τ) = ((γ 1 0 : ℂ) * τ + γ 1 1) ^ 4 * E₄ τ := by
  have := (ModularForm.slash_action_eq'_iff 4 E₄ γ τ).mp (by
    rw [ModularForm.SL_slash]
    exact congrFun (SlashInvariantForm.slash_action_eqn E₄ (γ : GL (Fin 2) ℝ)
      (MonoidHom.mem_range.mpr ⟨γ, rfl⟩)) τ)
  exact_mod_cast this

lemma cubeRootJ_T (τ : ℍ) :
    cubeRootJ (ModularGroup.T • τ) = cexp (-(2 * Real.pi * Complex.I / 3)) * cubeRootJ τ := by
  have hE : E₄ (ModularGroup.T • τ) = E₄ τ := by
    rw [E₄_smul]
    simp [ModularGroup.T]
  have hc : ((ModularGroup.T • τ : ℍ) : ℂ) = τ + 1 := by
    rw [modular_T_smul, coe_vadd]; push_cast; ring
  have hpow : cexp (Real.pi * Complex.I / 12) ^ 8 = cexp (2 * Real.pi * Complex.I / 3) := by
    rw [← 𝒹                  ]
    congr 1
    push_cast; ring
  rw [cubeRootJ_def, cubeRootJ_def, hE, hc, eta_add_one, mul_pow, hpow, 𝕰              ]
  ring

lemma cubeRootJ_S (τ : ℍ) : cubeRootJ (ModularGroup.S • τ) = cubeRootJ τ := by
  have hE : E₄ (ModularGroup.S • τ) = (τ : ℂ) ^ 4 * E₄ τ := by
    rw [E₄_smul]
    simp [ModularGroup.S]
  have hc : ((ModularGroup.S • τ : ℍ) : ℂ) = -1 / τ := by
    rw [modular_S_smul, UpperHalfPlane.coe_mk, inv_neg, neg_div, one_div]
  have hη : ModularForm.eta (-1 / (τ : ℂ)) ^ 8 = (τ : ℂ) ^ 4 * ModularForm.eta τ ^ 8 := by
    have := ModularForm.eta_comp_eq_csqrt_I_inv 
      (show (τ : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet from τ.im_pos)
    simp only [𝒶                  , Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at this
    rw [this, mul_pow, mul_pow, show (8 : ℕ) = 2 * 4 from rfl, pow_mul, pow_mul, pow_mul,
      inv_pow, Complex.sqrt, Complex.sqrt, 𝕸                         ,
      𝕸                         ]
    have hI : (-Complex.I) ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul]; simp
    simp [hI]
  have hτ : (τ : ℂ) ^ 4 ≠ 0 := pow_ne_zero _ τ.ne_zero
  rw [cubeRootJ_def, cubeRootJ_def, hE, hc, hη, mul_div_mul_left _ _ hτ]

noncomputable def slChar (γ : SL(2, ℤ)) : ZMod 3 :=
  Multiplicative.toAdd (slTwoModThreeChar (slTwoModThree γ))

lemma slChar_mul (γ δ : SL(2, ℤ)) : slChar (γ * δ) = slChar γ + slChar δ := by
  simp [slChar, map_mul, toAdd_mul]

lemma slChar_one : slChar 1 = 0 := by simp [slChar]

lemma slTwoModThree_apply (γ : SL(2, ℤ)) (i j : Fin 2) :
    slTwoModThree γ i j = ((γ i j : ℤ) : ZMod 3) := rfl

lemma slChar_eq (γ : SL(2, ℤ)) : slChar γ =
    -(((γ 0 0 : ℤ) : ZMod 3) + ((γ 1 1 : ℤ) : ZMod 3)) *
      (if ((γ 0 1 : ℤ) : ZMod 3) ≠ 0 then ((γ 0 1 : ℤ) : ZMod 3)
        else -((γ 1 0 : ℤ) : ZMod 3)) := by
  rfl

lemma slChar_S : slChar ModularGroup.S = 0 := by
  rw [slChar_eq]; simp [ModularGroup.S]

lemma slChar_T : slChar ModularGroup.T = 1 := by
  rw [slChar_eq]
  change (-(((1 : ℤ) : ZMod 3) + ((1 : ℤ) : ZMod 3))) *
    (if ((1 : ℤ) : ZMod 3) ≠ 0 then ((1 : ℤ) : ZMod 3) else -((0 : ℤ) : ZMod 3)) = 1
  decide

theorem cubeRootJ_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    cubeRootJ (γ • τ) =
      cexp (-(2 * Real.pi * Complex.I *
        ((Multiplicative.toAdd (slTwoModThreeChar (slTwoModThree γ))).val : ℂ) / 3)) *
        cubeRootJ τ := by
  have key : ∀ γ : SL(2, ℤ), ∀ τ : ℍ, cubeRootJ (γ • τ) = zetaChar (slChar γ) * cubeRootJ τ := by
    intro γ
    have hγ : γ ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top γ
    induction hγ using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · intro τ
        rw [cubeRootJ_S, slChar_S, zetaChar_zero, one_mul]
      · intro τ
        rw [cubeRootJ_T, slChar_T]
        simp only [zetaChar, Ĥ           , 𝔸           , mul_one]
    | one => intro τ; simp [slChar_one, zetaChar_zero]
    | mul x y _ _ hx hy =>
      intro τ
      rw [mul_smul, hx, hy, slChar_mul, zetaChar_add, mul_assoc]
    | inv x _ hx =>
      intro τ
      have h1 := hx (x⁻¹ • τ)
      rw [smul_inv_smul] at h1
      have h2 : zetaChar (slChar x⁻¹) * zetaChar (slChar x) = 1 := by
        rw [← zetaChar_add, ← slChar_mul, inv_mul_cancel, slChar_one, zetaChar_zero]
      calc cubeRootJ (x⁻¹ • τ)
          = (zetaChar (slChar x⁻¹) * zetaChar (slChar x)) * cubeRootJ (x⁻¹ • τ) := by
            rw [h2, one_mul]
        _ = zetaChar (slChar x⁻¹) * cubeRootJ τ := by rw [mul_assoc, ← h1]
  exact key γ τ

lemma coe_smul_SL2Z (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1) := by
  rw [coe_specialLinearGroup_apply]; simp

lemma denom_SL2Z_ne_zero (g : SL(2, ℤ)) (z : ℍ) : (g 1 0 : ℂ) * z + g 1 1 ≠ 0 := by
  intro h
  have := (g • z).im_pos
  rw [← UpperHalfPlane.coe_im, coe_smul_SL2Z, h, div_zero] at this
  simp at this

lemma heckeH_eq_of_smul {w u : ℍ} (γ : SL(2, ℤ)) (h : (3 : ℂ) * w = ((γ • u : ℍ) : ℂ)) :
    heckeH w = zetaChar (slChar γ) * cubeRootJ u := by
  have hw : natMulUHP 3 w = γ • u := UpperHalfPlane.ext (by rw [coe_natMulUHP]; exact_mod_cast h)
  rw [heckeH_eq_cubeRootJ, hw, cubeRootJ_smul]
  rfl

lemma heckeH_eq_of_smul' {w u : ℍ} (γ : SL(2, ℤ)) (hγ : slChar γ = 0)
    (h : (3 : ℂ) * w = ((γ • u : ℍ) : ℂ)) : heckeH w = cubeRootJ u := by
  rw [heckeH_eq_of_smul γ h, hγ, zetaChar_zero, one_mul]

lemma three_eq_zero_zmod : (3 : ZMod 3) = 0 := rfl

theorem heckeH_smul_of_mem_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 9) (z : ℍ) :
    heckeH (γ • z) = heckeH z := by
  rw [CongruenceSubgroup.Gamma0_mem] at hγ
  obtain ⟨k, hk⟩ := (𝓾                                 _ 9).mp hγ
  push_cast at hk
  have hdet := 𝔖                                 γ
  rw [𝖝                 , hk] at hdet
  let γ' : SL(2, ℤ) := ⟨!![γ 0 0, 3 * γ 0 1; 3 * k, γ 1 1], by
    rw [𝔃                    ]; linear_combination hdet⟩
  have hD := denom_SL2Z_ne_zero γ z
  rw [hk] at hD
  push_cast at hD
  rw [heckeH_eq_of_smul' (u := natMulUHP 3 z) γ' ?_ ?_, ← heckeH_eq_cubeRootJ]
  · rw [slChar_eq]; simp [γ', three_eq_zero_zmod]
  · rw [coe_smul_SL2Z, coe_smul_SL2Z, coe_natMulUHP, hk]
    simp [γ']
    field_simp
    ring

lemma qEval_single_neg_one (c q : ℂ) :
    qEval (HahnSeries.single (-1 : ℤ) c) q = c * q⁻¹ := by
  rw [qEval_def, tsum_eq_single (-1)]
  · simp
  · intro n hn
    simp [hn]

lemma coeff_hSeries_of_lt {n : ℤ} (hn : n < -1) : hSeries.coeff n = 0 := by
  rw [hSeries_def, show n = (n + 1) + (-1) by ring, HahnSeries.coeff_single_mul_add,
    PowerSeries.coeff_coe]
  simp only [show n + 1 < 0 by omega, ↓reduceIte, mul_zero]

lemma heckeH_bound : ∃ C A : ℝ, 0 ≤ C ∧
    ∀ u : ℍ, A ≤ u.im → ‖heckeH u‖ ≤ C * 𝓂        (2 * Real.pi * u.im) := by
  set a : ℂ := hSeriesC.coeff (-1) with ha
  set R : LaurentSeries ℂ := hSeriesC - HahnSeries.single (-1) a with hRdef
  have hR : IsQConvergent R := by
    rw [hRdef, sub_eq_add_neg]
    exact isQConvergent_hSeriesC.add (isQConvergent_single _ _).neg
  have hRpos : ∀ n : ℤ, n ≤ 0 → R.coeff n = 0 := by
    intro n hn
    rw [hRdef, HahnSeries.coeff_sub, HahnSeries.coeff_single]
    rcases lt_trichotomy n (-1) with h | h | h
    · rw [coeff_laurentMap, coeff_hSeries_of_lt h]; simp [h.ne]
    · subst h; simp [ha]
    · have h0 : n = 0 := by omega
      subst h0
      rw [coeff_laurentMap, coeff_hSeries_eq_zero_of_not_modEq (by decide)]
      simp
  have ht := tendsto_qEval_zero hR hRpos
  have hq : 𝕂              (fun u : ℍ => cexp (2 * Real.pi * Complex.I * u)) atImInfty
      (nhdsWithin 0 {0}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, 𝕍                           fun u => 𝓆                   _⟩
    have := UpperHalfPlane.qParam_tendsto_atImInfty (h := 1) one_pos
    simpa [𝓜                       ] using this
  have hev := (ht.comp hq).eventually (Metric.closedBall_mem_nhds (0 : ℂ) one_pos)
  rw [𝔡                , UpperHalfPlane.atImInfty_mem] at hev
  obtain ⟨A, hA⟩ := hev
  refine ⟨‖a‖ + 1, max A 0, by positivity, fun u hu => ?_⟩
  have h1 : ‖qEval R (cexp (2 * Real.pi * Complex.I * u))‖ ≤ 1 := by
    simpa using hA u (le_trans (le_max_left _ _) hu)
  have hu0 : 0 ≤ u.im := le_trans (le_max_right _ _) hu
  set q := cexp (2 * Real.pi * Complex.I * u) with hqdef
  have hq0 : q ≠ 0 := 𝓆                   _
  have hqn : ‖q‖ = 𝓂        (-(2 * Real.pi * u.im)) := by
    rw [hqdef, 𝓪               ]
    congr 1
    simp
  have hq1 : ‖q‖ < 1 := by
    rw [hqn, ← Ģ            , Real.exp_lt_exp]
    have := u.im_pos
    have := 𝓔          
    nlinarith
  have hsplit : heckeH u = qEval R q + a * q⁻¹ := by
    rw [heckeH_eq_qEval, ← qEval_single_neg_one,
      ← qEval_add hR (isQConvergent_single _ _) hq0 hq1, hRdef, sub_add_cancel]
  have h2 : 1 ≤ 𝓂        (2 * Real.pi * u.im) := Real.one_le_exp (by positivity)
  rw [hsplit]
  calc ‖qEval R q + a * q⁻¹‖ ≤ ‖qEval R q‖ + ‖a‖ * ‖q⁻¹‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 1 + ‖a‖ * 𝓂        (2 * Real.pi * u.im) := by
        rw [norm_inv, hqn, ← Real.exp_neg, neg_neg]
        linarith
    _ ≤ (‖a‖ + 1) * 𝓂        (2 * Real.pi * u.im) := by linarith

lemma discriminant_bound : ∃ C A : ℝ, 0 ≤ C ∧
    ∀ z : ℍ, A ≤ z.im → ‖discriminant z‖ ≤ C * 𝓂        (-2 * Real.pi * z.im) := by
  have h := CuspFormClass.exp_decay_atImInfty (f := CuspForm.discriminant) (h := 1) one_pos
    one_mem_strictPeriods_SL
  obtain ⟨c, hc, hO⟩ := h.exists_pos
  rw [Asymptotics.isBigOWith_iff, 𝔡                , UpperHalfPlane.atImInfty_mem] at hO
  obtain ⟨A, hA⟩ := hO
  refine ⟨c, A, hc.le, fun z hz => ?_⟩
  have := hA z hz
  simpa [CuspForm.coe_discriminant, 𝒿               , Real.abs_exp] using this

lemma norm_zetaChar (a : ZMod 3) : ‖zetaChar a‖ = 1 := by
  rw [zetaChar, show -(2 * (Real.pi : ℂ) * Complex.I * (a.val : ℂ) / 3) =
    ((-(2 * Real.pi * a.val / 3) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    𝓭                            ]

lemma bounded_of_eq_mul (γ : SL(2, ℤ)) (v : ℍ → ℍ) (r : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hv : ∀ z, (v z).im = r * z.im) (c : ℂ) (hc : ‖c‖ = 1)
    (h : ∀ z, heckeH (γ • z) = c * heckeH (v z)) :
    IsBoundedAtImInfty fun z : ℍ => heckeH (γ • z) * discriminant z := by
  obtain ⟨K, A, hK, hA⟩ := heckeH_bound
  obtain ⟨C, B, hC, hB⟩ := discriminant_bound
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  refine ⟨K * C, max (A / r) (max B 0), fun z hz => ?_⟩
  have hzB : B ≤ z.im := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz
  have hz0 : 0 ≤ z.im := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz
  have hzA : A ≤ (v z).im := by
    rw [hv]
    have := le_trans (le_max_left _ _) hz
    rwa [div_le_iff₀ hr0, mul_comm] at this
  rw [norm_mul, h, norm_mul, hc, one_mul]
  have hexp : 𝓂        (2 * Real.pi * (r * z.im) + -2 * Real.pi * z.im) ≤ 1 := by
    rw [ą                  ]
    have := 𝓔          
    have : r * z.im ≤ z.im := by nlinarith
    nlinarith
  calc ‖heckeH (v z)‖ * ‖discriminant z‖
      ≤ (K * 𝓂        (2 * Real.pi * (v z).im)) * (C * 𝓂        (-2 * Real.pi * z.im)) :=
        mul_le_mul (hA _ hzA) (hB _ hzB) (norm_nonneg _) (by positivity)
    _ = K * C * 𝓂        (2 * Real.pi * (r * z.im) + -2 * Real.pi * z.im) := by
        rw [hv, Real.exp_add]; ring
    _ ≤ K * C * 1 := by gcongr
    _ = K * C := mul_one _

theorem isBoundedAtImInfty_heckeH_smul_mul_discriminant (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty fun z : ℍ => heckeH (γ • z) * discriminant z := by
  have hdet := 𝔖                                 γ
  rw [𝖝                 ] at hdet
  have hD := denom_SL2Z_ne_zero γ
  by_cases h3 : (3 : ℤ) ∣ γ 1 0
  · obtain ⟨k, hk⟩ := h3
    rw [hk] at hdet
    let γ' : SL(2, ℤ) := ⟨!![γ 0 0, 3 * γ 0 1; k, γ 1 1], by
      rw [𝔃                    ]; linear_combination hdet⟩
    refine bounded_of_eq_mul γ id 1 one_pos le_rfl (fun z => by simp) _
      (norm_zetaChar (slChar γ')) fun z => ?_
    rw [heckeH_eq_of_smul (u := natMulUHP 3 z) γ', ← heckeH_eq_cubeRootJ, id]
    have hγu : ((γ' • natMulUHP 3 z : ℍ) : ℂ) =
        ((γ 0 0 : ℂ) * (3 * z) + 3 * γ 0 1) / ((k : ℂ) * (3 * z) + γ 1 1) := by
      rw [coe_smul_SL2Z, coe_natMulUHP]; simp [γ']
    have hDz := hD z
    rw [hk] at hDz
    push_cast at hDz
    rw [hγu, coe_smul_SL2Z, hk]
    push_cast
    field_simp
  · have hc3 : ((γ 1 0 : ℤ) : ZMod 3) ≠ 0 := fun h =>
      h3 ((𝓾                                 _ 3).mp h)
    have hsq : ∀ x : ZMod 3, x ≠ 0 → x ^ 2 = 1 := by decide
    have ht3 : (((1 - γ 1 0 ^ 2 : ℤ)) : ZMod 3) = 0 := by
      push_cast; rw [hsq _ hc3]; ring
    obtain ⟨t, ht⟩ := (𝓾                                 _ 3).mp ht3
    push_cast at ht
    let γ' : SL(2, ℤ) := ⟨!![3 * γ 0 0, γ 0 1 - γ 0 0 * γ 1 0 * γ 1 1; γ 1 0, γ 1 1 * t], by
      rw [𝔃                    ]; linear_combination hdet + (-(γ 0 0 * γ 1 1)) * ht⟩
    have htC : (1 - (γ 1 0 : ℂ) ^ 2) = 3 * t := by exact_mod_cast ht
    let v : ℍ → ℍ := fun z => natDivUHP 9 ((((γ 1 0 * γ 1 1 : ℤ) : ℝ)) +ᵥ z)
    have hv : ∀ z, (v z).im = 1 / 9 * z.im := by
      intro z
      rw [← UpperHalfPlane.coe_im, coe_natDivUHP]
      simp
      ring
    refine bounded_of_eq_mul γ v (1 / 9) (by norm_num) (by norm_num) hv _
      (norm_zetaChar (slChar γ')) fun z => ?_
    rw [heckeH_eq_of_smul (u := natMulUHP 3 (v z)) γ', ← heckeH_eq_cubeRootJ]
    have hu : ((natMulUHP 3 (v z) : ℍ) : ℂ) = 3 * (((γ 1 0 : ℂ) * γ 1 1 + z) / 9) := by
      simp [v, coe_natMulUHP, coe_natDivUHP, coe_vadd]
    have hγu : ((γ' • natMulUHP 3 (v z) : ℍ) : ℂ) =
        (3 * (γ 0 0 : ℂ) * (natMulUHP 3 (v z) : ℂ) + ((γ 0 1 : ℂ) - γ 0 0 * γ 1 0 * γ 1 1)) /
          ((γ 1 0 : ℂ) * (natMulUHP 3 (v z) : ℂ) + (γ 1 1 : ℂ) * t) := by
      rw [coe_smul_SL2Z]; simp [γ']
    have hDz := hD z
    rw [hγu, hu, coe_smul_SL2Z,
      show (γ 1 0 : ℂ) * (3 * (((γ 1 0 : ℂ) * γ 1 1 + z) / 9)) + (γ 1 1 : ℂ) * t =
        ((γ 1 0 : ℂ) * z + γ 1 1) / 3 by linear_combination (-(γ 1 1 : ℂ) / 3) * htC]
    field_simp
    ring

noncomputable def frickeNine (z : ℍ) : ℍ := ModularGroup.S • natMulUHP 9 z

theorem coe_frickeNine (z : ℍ) : ((frickeNine z : ℍ) : ℂ) = -1 / (9 * (z : ℂ)) := by
  rw [frickeNine, modular_S_smul, UpperHalfPlane.coe_mk, coe_natMulUHP, inv_neg, neg_div, one_div]
  norm_num

theorem heckeH_frickeNine (z : ℍ) : heckeH (frickeNine z) = heckeH z := by
  rw [heckeH_eq_of_smul' (u := natMulUHP 3 z) ModularGroup.S slChar_S, ← heckeH_eq_cubeRootJ]
  have hz := z.ne_zero
  rw [coe_frickeNine, modular_S_smul]
  simp only [coe_natMulUHP]
  field_simp
  norm_num

theorem heckeH_vadd_third (z : ℍ) :
    heckeH (((1 : ℝ) / 3) +ᵥ z) = cexp (-(2 * Real.pi * Complex.I / 3)) * heckeH z := by
  rw [heckeH_eq_of_smul (u := natMulUHP 3 z) ModularGroup.T, slChar_T, ← heckeH_eq_cubeRootJ]
  · simp only [zetaChar, Ĥ           , 𝔸           , mul_one]
  · rw [modular_T_smul, coe_vadd, coe_vadd, coe_natMulUHP]
    push_cast
    ring

theorem heckeSumH_frickeNine {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (h3 : 3 < ℓ) (z : ℍ) :
    heckeSumH ℓ (frickeNine z) = heckeSumH ℓ z := by
  have := Fact.mk hℓ
  have hz := z.ne_zero
  have hℓ0 : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hV : heckeH (natMulUHP ℓ (frickeNine z)) =
      heckeH (natDivUHP ℓ (((0 : ℕ) : ℝ) +ᵥ z)) := by
    rw [heckeH_eq_of_smul' (u := natMulUHP 3 (natDivUHP ℓ (((0 : ℕ) : ℝ) +ᵥ z)))
      ModularGroup.S slChar_S, ← heckeH_eq_cubeRootJ]
    rw [modular_S_smul]
    simp only [coe_natMulUHP, coe_natDivUHP, coe_vadd, coe_frickeNine]
    push_cast
    rw [zero_add]
    field_simp
    ring
  have hU0 : heckeH (natDivUHP ℓ (((0 : ℕ) : ℝ) +ᵥ frickeNine z)) =
      heckeH (natMulUHP ℓ z) := by
    rw [heckeH_eq_of_smul' (u := natMulUHP 3 (natMulUHP ℓ z))
      ModularGroup.S slChar_S, ← heckeH_eq_cubeRootJ]
    rw [modular_S_smul]
    simp only [coe_natMulUHP, coe_natDivUHP, coe_vadd, coe_frickeNine]
    push_cast
    rw [zero_add]
    field_simp
    ring
  have h9 : (9 : ZMod ℓ) ≠ 0 := by
    intro h
    have h9' : ℓ ∣ 3 ^ 2 := (𝓹                        9 ℓ).mp (by exact_mod_cast h)
    have := 𝖆             (by norm_num) (hℓ.dvd_of_dvd_pow h9')
    omega
  have hb0 : ∀ b ∈ (𝒞            ℓ).erase 0, (b : ZMod ℓ) ≠ 0 := by
    intro b hb h
    rw [𝕦               , 𝒯               ] at hb
    have := 𝖆             (𝓦                  hb.1) ((𝓹                        b ℓ).mp h)
    omega
  set σ : ℕ → ℕ := fun b => ((-(9 * (b : ZMod ℓ)))⁻¹).val with hσ
  have hσcast : ∀ b, (σ b : ZMod ℓ) = (-(9 * (b : ZMod ℓ)))⁻¹ := fun b =>
    ZMod.natCast_zmod_val _
  have hσmem : ∀ b ∈ (𝒞            ℓ).erase 0, σ b ∈ (𝒞            ℓ).erase 0 := by
    intro b hb
    rw [𝕦               , 𝒯               ]
    refine ⟨?_, Ī           _⟩
    intro h0
    have : (σ b : ZMod ℓ) = 0 := by rw [h0, 𝔩            ]
    rw [hσcast] at this
    have hb' := hb0 b hb
    simp_all
  have hσσ : ∀ b ∈ (𝒞            ℓ).erase 0, σ (σ b) = b := by
    intro b hb
    have hb' := hb0 b hb
    rw [𝕦               , 𝒯               ] at hb
    have : (σ (σ b) : ZMod ℓ) = b := by
      rw [hσcast, hσcast]
      field_simp
    calc σ (σ b) = ((σ (σ b) : ℕ) : ZMod ℓ).val := (𝖋                      (Ī           _)).symm
      _ = (b : ZMod ℓ).val := by rw [this]
      _ = b := 𝖋                      hb.2
  have hterm : ∀ b ∈ (𝒞            ℓ).erase 0, heckeH (natDivUHP ℓ ((b : ℝ) +ᵥ frickeNine z)) =
      heckeH (natDivUHP ℓ (((σ b : ℕ) : ℝ) +ᵥ z)) := by
    intro b hb
    have hb' := hb0 b hb
    have hm0 : ((9 * b * σ b + 1 : ℕ) : ZMod ℓ) = 0 := by
      push_cast
      rw [hσcast]
      field_simp
      ring
    obtain ⟨m, hm⟩ := (𝓹                        _ ℓ).mp hm0
    have hmZ : (9 * (b : ℤ) * (σ b : ℤ) + 1) = (ℓ : ℤ) * m := by exact_mod_cast hm
    let γ : SL(2, ℤ) := ⟨!![3 * (b : ℤ), -(m : ℤ); (ℓ : ℤ), -(3 * (σ b : ℤ))], by
      rw [𝔃                    ]; linear_combination -hmZ⟩
    have hmC : (9 * (b : ℂ) * (σ b : ℂ) + 1) = (ℓ : ℂ) * m := by exact_mod_cast hm
    rw [heckeH_eq_of_smul' (u := natMulUHP 3 (natDivUHP ℓ (((σ b : ℕ) : ℝ) +ᵥ z))) γ ?_ ?_,
      ← heckeH_eq_cubeRootJ]
    · rw [slChar_eq]; simp [γ, three_eq_zero_zmod]
    · set u := natMulUHP 3 (natDivUHP ℓ (((σ b : ℕ) : ℝ) +ᵥ z))
      have hu : (u : ℂ) = 3 * (((σ b : ℂ) + (z : ℂ)) / ℓ) := by
        simp [u, coe_natMulUHP, coe_natDivUHP, coe_vadd]
      have hγu : ((γ • u : ℍ) : ℂ) =
          (3 * (b : ℂ) * u + -(m : ℂ)) / ((ℓ : ℂ) * u + -(3 * (σ b : ℂ))) := by
        rw [coe_smul_SL2Z]; simp [γ]
      have hm' : (m : ℂ) = (9 * (b : ℂ) * (σ b : ℂ) + 1) / ℓ := by
        rw [hmC]; field_simp
      rw [hγu, hu, show (ℓ : ℂ) * (3 * (((σ b : ℂ) + (z : ℂ)) / ℓ)) + -(3 * (σ b : ℂ)) = 3 * z by
        field_simp; ring, hm']
      simp only [coe_natDivUHP, coe_vadd, coe_frickeNine]
      push_cast
      field_simp
      ring
  have h0 : (0 : ℕ) ∈ 𝒞            ℓ := 𝒯.mpr                (NeZero.pos ℓ)
  rw [heckeSumH_def, heckeSumH_def, ← 𝖑                    _ _ h0, ← 𝖑                    _ _ h0,
    hV, hU0, Finset.sum_nbij' (g := fun b : ℕ => heckeH (natDivUHP ℓ ((b : ℝ) +ᵥ z)))
      σ σ hσmem hσmem hσσ hσσ hterm]
  ring

end Formalization

end Formalization_Modular_Transformation

/- Formalization.Series.Faber -/
section Formalization_Series_Faber

namespace Formalization

open PowerSeries Polynomial

variable {R : Type*} [CommRing R]

noncomputable def faberGenSeries (f : LaurentSeries R) : PowerSeries R[X] :=
  (1 - PowerSeries.X ^ 2 *
      PowerSeries.map 𝒳            (PowerSeries.derivative (R := R) (nonnegPart f))) *
    invOfUnit (1 - PowerSeries.X * PowerSeries.C (𝒷            : R[X]) +
      PowerSeries.X * PowerSeries.map 𝒳            (nonnegPart f)) 1

noncomputable def faberPoly (f : LaurentSeries R) (d : ℕ) : R[X] :=
  PowerSeries.coeff d (faberGenSeries f)

theorem faberPoly_def (f : LaurentSeries R) (d : ℕ) :
    faberPoly f d = PowerSeries.coeff d (faberGenSeries f) := (rfl)

noncomputable def faberDen (f : LaurentSeries R) : PowerSeries R[X] :=
  1 - PowerSeries.X * PowerSeries.C (𝒷            : R[X]) +
    PowerSeries.X * PowerSeries.map 𝒳            (nonnegPart f)

noncomputable def faberNum (f : LaurentSeries R) : PowerSeries R[X] :=
  1 - PowerSeries.X ^ 2 *
    PowerSeries.map 𝒳            (PowerSeries.derivative (R := R) (nonnegPart f))

theorem faberGenSeries_eq (f : LaurentSeries R) :
    faberGenSeries f = faberNum f * invOfUnit (faberDen f) 1 := (rfl)

theorem coeff_zero_faberDen (f : LaurentSeries R) :
    PowerSeries.coeff 0 (faberDen f) = 1 := by
  simp [faberDen]

theorem coeff_succ_faberDen (f : LaurentSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (faberDen f) =
      𝒳            (f.coeff n) - if n = 0 then 𝒷            else 0 := by
  rw [faberDen, map_add, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  simp [PowerSeries.coeff_C]
  ring

theorem coeff_zero_faberNum (f : LaurentSeries R) :
    PowerSeries.coeff 0 (faberNum f) = 1 := by
  simp [faberNum]

theorem coeff_succ_faberNum (f : LaurentSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (faberNum f) = -𝒳            ((n : R) * f.coeff n) := by
  rcases n with _ | n
  · simp [faberNum, PowerSeries.coeff_X_pow_mul']
  · simp [faberNum, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_derivative]
    ring

theorem isUnit_faberDen (f : LaurentSeries R) : IsUnit (faberDen f) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_zero_faberDen]
  exact isUnit_one

theorem faberGenSeries_mul_faberDen (f : LaurentSeries R) :
    faberGenSeries f * faberDen f = faberNum f := by
  rw [faberGenSeries_eq, mul_assoc, mul_comm (invOfUnit _ _),
    PowerSeries.mul_invOfUnit _ _ (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_faberDen]; simp),
    mul_one]

theorem faberGenSeries_mul (f : LaurentSeries R) :
    faberGenSeries f * (1 - PowerSeries.X * PowerSeries.C (𝒷            : R[X]) +
      PowerSeries.X * PowerSeries.map 𝒳            (nonnegPart f)) =
    1 - PowerSeries.X ^ 2 *
      PowerSeries.map 𝒳            (PowerSeries.derivative (R := R) (nonnegPart f)) :=
  faberGenSeries_mul_faberDen f

@[simp] theorem faberPoly_zero (f : LaurentSeries R) : faberPoly f 0 = 1 := by
  have h := congrArg (PowerSeries.coeff 0) (faberGenSeries_mul_faberDen f)
  rw [PowerSeries.coeff_mul, 𝕝                           , 𝖐                   ,
    coeff_zero_faberDen, coeff_zero_faberNum, mul_one] at h
  exact h

theorem faberPoly_succ (f : LaurentSeries R) (n : ℕ) :
    faberPoly f (n + 1) = 𝒷            * faberPoly f n -
      ∑ k ∈ 𝒞            (n + 1), 𝒳            (f.coeff ((n - k : ℕ) : ℤ)) * faberPoly f k -
      𝒳            ((n : R) * f.coeff n) := by
  have h := congrArg (PowerSeries.coeff (n + 1)) (faberGenSeries_mul_faberDen f)
  rw [PowerSeries.coeff_mul, 𝕎                                , coeff_zero_faberDen,
    coeff_succ_faberNum, mul_one] at h
  simp only [coeff_succ_faberDen, mul_sub, 𝓽                     , ← faberPoly_def] at h
  rw [𝔗                                               ,
    𝔗                                               ] at h
  have key : ∑ k ∈ 𝒞            n.succ,
      faberPoly f (k, n - k).1 * (if (k, n - k).2 = 0 then 𝒷            else 0) =
      faberPoly f n * 𝒷            := by
    rw [𝔇                    n]
    · simp
    · intro b hb hbn
      have : n - b ≠ 0 := by simp at hb; omega
      simp [this]
    · simp
  have comm : ∑ k ∈ 𝒞            n.succ,
      faberPoly f (k, n - k).1 * 𝒳            (f.coeff ((k, n - k).2 : ℤ)) =
      ∑ k ∈ 𝒞            (n + 1), 𝒳            (f.coeff ((n - k : ℕ) : ℤ)) * faberPoly f k :=
    𝒪                rfl fun _ _ => mul_comm _ _
  linear_combination h + key - comm

theorem faberPoly_monic_and_natDegree [Nontrivial R] (f : LaurentSeries R) (d : ℕ) :
    (faberPoly f d).Monic ∧ (faberPoly f d).natDegree = d := by
  induction d using 𝔳                       with
  | _ d ih =>
  rcases d with _ | n
  · simp
  · obtain ⟨hm, hd⟩ := ih n (Nat.lt_succ_self n)
    have hXm : (𝒷            * faberPoly f n).Monic := Ŀ.mul                  hm
    have hXd : (𝒷            * faberPoly f n).natDegree = n + 1 := by
      rw [ĺ                         (by simp [hm.leadingCoeff]), ļ                     , hd,
        add_comm]
    obtain ⟨Q, hQ, heq⟩ : ∃ Q : R[X], Q.natDegree ≤ n ∧
        faberPoly f (n + 1) = 𝒷            * faberPoly f n - Q := by
      refine ⟨_, ?_, by rw [faberPoly_succ, sub_sub]⟩
      refine Ļ                                        ?_
        (by rw [ľ                     ]; exact 𝕹           _)
      refine ĸ                                        _ _ fun k hk => ?_
      refine (Ľ                             _ _).trans ?_
      rw [(ih k (by simp at hk; omega)).2]
      simp at hk; omega
    have hlt : Q.natDegree < (𝒷            * faberPoly f n).natDegree := by omega
    rw [heq]
    exact ⟨hXm.sub_of_left (Ł                           hlt),
      by rw [Ĺ                                                hlt, hXd]⟩

theorem faberPoly_monic [Nontrivial R] (f : LaurentSeries R) (d : ℕ) :
    (faberPoly f d).Monic :=
  (faberPoly_monic_and_natDegree f d).1

theorem natDegree_faberPoly [Nontrivial R] (f : LaurentSeries R) (d : ℕ) :
    (faberPoly f d).natDegree = d :=
  (faberPoly_monic_and_natDegree f d).2

theorem algebraMap_laurent_eq {T : Type*} [CommRing T] (r : T) :
    algebraMap T (LaurentSeries T) r = HahnSeries.ofPowerSeries ℤ T (PowerSeries.C r) := by
  rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, PowerSeries.algebraMap_eq]

theorem coeff_algebraMap_laurent {T : Type*} [CommRing T] (r : T) (n : ℤ) :
    (algebraMap T (LaurentSeries T) r).coeff n = if n = 0 then r else 0 := by
  rw [algebraMap_laurent_eq, HahnSeries.ofPowerSeries_C, HahnSeries.C_apply,
    HahnSeries.coeff_single]
  congr 1

noncomputable def faberTail (f : LaurentSeries R) (k : ℕ) : PowerSeries R :=
  PowerSeries.mk fun m => f.coeff ((m + k : ℕ) : ℤ)

theorem faberTail_zero (f : LaurentSeries R) : faberTail f 0 = nonnegPart f := by
  ext m; simp [faberTail]

theorem faberTail_eq (f : LaurentSeries R) (k : ℕ) :
    faberTail f k = PowerSeries.C (f.coeff k) + PowerSeries.X * faberTail f (k + 1) := by
  ext m
  rcases m with _ | m
  · simp [faberTail]
  · simp only [faberTail, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C,
      PowerSeries.coeff_mk, 𝔍               , ite_false, zero_add]
    rw [show m + 1 + k = m + (k + 1) by omega]

noncomputable def denQ (f : LaurentSeries R) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun k => if k = 0 then 1 else
    PowerSeries.X ^ k * PowerSeries.C (f.coeff ((k - 1 : ℕ) : ℤ)) -
      if k = 1 then 1 + PowerSeries.X * nonnegPart f else 0

noncomputable def numQ (f : LaurentSeries R) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun k => if k = 0 then 1 else
    -(PowerSeries.X ^ k * PowerSeries.C (((k - 1 : ℕ) : R) * f.coeff ((k - 1 : ℕ) : ℤ)))

noncomputable def denT (f : LaurentSeries R) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun k => if k = 0 then 1 else -(PowerSeries.X ^ (k + 1) * faberTail f k)

noncomputable def numT (f : LaurentSeries R) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun k => PowerSeries.C (k : R) * PowerSeries.X ^ (k + 1) * faberTail f k

theorem coeff_succ_mul_one_sub_X {T : Type*} [CommRing T] (G : PowerSeries T) (n : ℕ) :
    PowerSeries.coeff (n + 1) (G * (1 - PowerSeries.X)) =
      PowerSeries.coeff (n + 1) G - PowerSeries.coeff n G := by
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_succ_mul_X]

theorem coeff_zero_mul_one_sub_X {T : Type*} [CommRing T] (G : PowerSeries T) :
    PowerSeries.coeff 0 (G * (1 - PowerSeries.X)) = PowerSeries.coeff 0 G := by
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_zero_mul_X, sub_zero]

theorem coeff_denT_zero (f : LaurentSeries R) : PowerSeries.coeff 0 (denT f) = 1 := by
  simp [denT]

theorem coeff_denT_succ (f : LaurentSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (denT f) = -(PowerSeries.X ^ (n + 2) * faberTail f (n + 1)) := by
  simp [denT]

theorem coeff_denQ_one (f : LaurentSeries R) :
    PowerSeries.coeff (0 + 1) (denQ f) = PowerSeries.X * PowerSeries.C (f.coeff ((0 : ℕ) : ℤ)) -
      (1 + PowerSeries.X * nonnegPart f) := by
  simp [denQ]

theorem coeff_denQ_succ_succ (f : LaurentSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1 + 1) (denQ f) =
      PowerSeries.X ^ (n + 2) * PowerSeries.C (f.coeff ((n + 1 : ℕ) : ℤ)) := by
  simp [denQ]

theorem coeff_numQ_zero (f : LaurentSeries R) : PowerSeries.coeff 0 (numQ f) = 1 := by
  simp [numQ]

theorem coeff_numQ_succ (f : LaurentSeries R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (numQ f) =
      -(PowerSeries.X ^ (n + 1) * PowerSeries.C ((n : R) * f.coeff (n : ℤ))) := by
  simp [numQ]

theorem coeff_numT (f : LaurentSeries R) (n : ℕ) :
    PowerSeries.coeff n (numT f) =
      PowerSeries.C (n : R) * PowerSeries.X ^ (n + 1) * faberTail f n := by
  simp [numT]

theorem denT_mul (f : LaurentSeries R) :
    denT f * (1 - PowerSeries.X) = denQ f := by
  ext1 k
  rcases k with _ | n
  · rw [coeff_zero_mul_one_sub_X, coeff_denT_zero]; simp [denQ]
  · rw [coeff_succ_mul_one_sub_X]
    rcases n with _ | n
    · rw [coeff_denT_succ, coeff_denT_zero, coeff_denQ_one, ← faberTail_zero, faberTail_eq f 0]
      ring
    · rw [coeff_denT_succ, coeff_denT_succ, coeff_denQ_succ_succ, faberTail_eq f (n + 1)]
      ring

theorem numT_mul (f : LaurentSeries R) :
    numT f * (1 - PowerSeries.X) = numQ f - denT f := by
  ext1 k
  rcases k with _ | n
  · rw [coeff_zero_mul_one_sub_X, map_sub, coeff_numT, coeff_numQ_zero, coeff_denT_zero]
    simp
  · rw [coeff_succ_mul_one_sub_X, map_sub, coeff_numT, coeff_numT, coeff_numQ_succ,
      coeff_denT_succ, faberTail_eq f n]
    simp only [map_add, map_mul, map_one, map_natCast, 𝕫           , 𝔸           ]
    ring

noncomputable def solQ (f : LaurentSeries R) : PowerSeries (PowerSeries R) :=
  numQ f * PowerSeries.invOfUnit (denQ f) 1

theorem coeff_zero_denQ (f : LaurentSeries R) : PowerSeries.coeff 0 (denQ f) = 1 := by
  simp [denQ]

theorem solQ_mul (f : LaurentSeries R) : solQ f * denQ f = numQ f := by
  rw [solQ, mul_assoc, mul_comm (PowerSeries.invOfUnit _ _),
    PowerSeries.mul_invOfUnit _ _ (by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_denQ]; simp),
    mul_one]

noncomputable def errQ (f : LaurentSeries R) : PowerSeries (PowerSeries R) :=
  solQ f - PowerSeries.mk 1

theorem errQ_mul (f : LaurentSeries R) : errQ f * denT f = numT f := by
  have hu : IsUnit (1 - PowerSeries.X : PowerSeries (PowerSeries R)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]; simp
  apply hu.mul_left_inj.mp
  calc errQ f * denT f * (1 - PowerSeries.X)
      = solQ f * (denT f * (1 - PowerSeries.X)) -
          (PowerSeries.mk 1 * (1 - PowerSeries.X)) * denT f := by rw [errQ]; ring
    _ = numQ f - denT f := by
      rw [denT_mul, solQ_mul, PowerSeries.mk_one_mul_one_sub_eq_one, one_mul]
    _ = numT f * (1 - PowerSeries.X) := (numT_mul f).symm

theorem dvd_coeff_errQ (f : LaurentSeries R) (k : ℕ) :
    (PowerSeries.X : PowerSeries R) ^ (k + 1) ∣ PowerSeries.coeff k (errQ f) := by
  induction k using 𝔳                       with
  | _ k ih =>
  have h := congrArg (PowerSeries.coeff k) (errQ_mul f)
  rw [PowerSeries.coeff_mul] at h
  rcases k with _ | n
  · rw [𝕝                           , 𝖐                   , coeff_denT_zero, mul_one,
      coeff_numT] at h
    rw [h]
    simp
  · rw [𝕎                                ] at h
    rw [coeff_denT_zero, mul_one] at h
    rw [eq_sub_of_add_eq h]
    refine dvd_sub ?_ (Finset.dvd_sum fun p hp => ?_)
    · rw [coeff_numT]
      exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    · rw [𝔎                                      ] at hp
      dsimp only
      have h1 := ih p.1 (by omega)
      have h2 : (PowerSeries.X : PowerSeries R) ^ (p.2 + 2) ∣
          PowerSeries.coeff (p.2 + 1) (denT f) := by
        rw [coeff_denT_succ]
        exact dvd_neg.mpr (dvd_mul_right _ _)
      calc (PowerSeries.X : PowerSeries R) ^ (n + 1 + 1)
          ∣ PowerSeries.X ^ (p.1 + 1) * PowerSeries.X ^ (p.2 + 2) := by
            rw [← pow_add]; exact pow_dvd_pow _ (by omega)
        _ ∣ _ := mul_dvd_mul h1 h2

theorem ofPowerSeries_X_mul (f : LaurentSeries R) (hf : IsMonicSimplePole f) :
    HahnSeries.ofPowerSeries ℤ R PowerSeries.X * f =
      HahnSeries.ofPowerSeries ℤ R (1 + PowerSeries.X * nonnegPart f) := by
  ext n
  rw [HahnSeries.ofPowerSeries_X]
  have hc : (HahnSeries.single (1 : ℤ) (1 : R) * f).coeff n = f.coeff (n - 1) := by
    have := HahnSeries.coeff_single_mul_add (r := (1 : R)) (x := f) (a := n - 1) (b := 1)
    rwa [sub_add_cancel, one_mul] at this
  obtain ⟨hf1, hf2⟩ := (isMonicSimplePole_iff f).1 hf
  rw [hc, PowerSeries.coeff_coe]
  rcases lt_trichotomy n 0 with h | rfl | h
  · rw [if_pos h]; exact hf2 _ (by omega)
  · simp [hf1]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [if_neg (by omega)]
    have : ((m : ℤ) + 1).natAbs = m + 1 := by omega
    rw [this, map_add, PowerSeries.coeff_succ_X_mul, coeff_nonnegPart]
    simp

noncomputable def evalRescale (f : LaurentSeries R) :
    PowerSeries R[X] →+* PowerSeries (LaurentSeries R) :=
  (PowerSeries.rescale (HahnSeries.ofPowerSeries ℤ R PowerSeries.X)).comp
    (PowerSeries.map (aeval f).toRingHom)

theorem coeff_evalRescale (f : LaurentSeries R) (G : PowerSeries R[X]) (n : ℕ) :
    PowerSeries.coeff n (evalRescale f G) =
      HahnSeries.ofPowerSeries ℤ R PowerSeries.X ^ n * aeval f (PowerSeries.coeff n G) := by
  simp [evalRescale, PowerSeries.coeff_rescale, PowerSeries.coeff_map]

theorem evalRescale_faberDen (f : LaurentSeries R) (hf : IsMonicSimplePole f) :
    evalRescale f (faberDen f) = PowerSeries.map (HahnSeries.ofPowerSeries ℤ R) (denQ f) := by
  ext1 n
  rw [coeff_evalRescale, PowerSeries.coeff_map]
  rcases n with _ | n
  · simp [coeff_zero_faberDen, denQ]
  · rw [coeff_succ_faberDen]
    rcases n with _ | n
    · rw [coeff_denQ_one, if_pos rfl, map_sub, 𝔏                 , 𝕃                 ,
        algebraMap_laurent_eq, map_sub, map_mul (HahnSeries.ofPowerSeries ℤ R),
        ← ofPowerSeries_X_mul f hf]
      ring
    · rw [coeff_denQ_succ_succ, if_neg (𝔍                n), sub_zero, 𝔏                 ,
        algebraMap_laurent_eq, map_mul (HahnSeries.ofPowerSeries ℤ R), map_pow]

theorem evalRescale_faberNum (f : LaurentSeries R) :
    evalRescale f (faberNum f) = PowerSeries.map (HahnSeries.ofPowerSeries ℤ R) (numQ f) := by
  ext1 n
  rw [coeff_evalRescale, PowerSeries.coeff_map]
  rcases n with _ | n
  · simp [coeff_zero_faberNum, numQ]
  · rw [coeff_succ_faberNum, coeff_numQ_succ, map_neg, 𝔏                 , algebraMap_laurent_eq,
      map_neg, map_mul (HahnSeries.ofPowerSeries ℤ R), map_pow]
    ring

theorem evalRescale_faberGenSeries (f : LaurentSeries R) (hf : IsMonicSimplePole f) :
    evalRescale f (faberGenSeries f) =
      PowerSeries.map (HahnSeries.ofPowerSeries ℤ R) (solQ f) := by
  have hu : IsUnit (PowerSeries.map (HahnSeries.ofPowerSeries ℤ R) (denQ f)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, coeff_zero_denQ, map_one]
    exact isUnit_one
  apply hu.mul_left_inj.mp
  calc evalRescale f (faberGenSeries f) * PowerSeries.map (HahnSeries.ofPowerSeries ℤ R) (denQ f)
      = evalRescale f (faberGenSeries f * faberDen f) := by
        rw [map_mul, evalRescale_faberDen f hf]
    _ = PowerSeries.map (HahnSeries.ofPowerSeries ℤ R) (solQ f * denQ f) := by
        rw [faberGenSeries_mul_faberDen, evalRescale_faberNum, solQ_mul]
    _ = _ := map_mul _ _ _

theorem coeff_aeval_faberPoly_of_nonpos {f : LaurentSeries R} (hf : IsMonicSimplePole f)
    (d : ℕ) {n : ℤ} (hn : n ≤ 0) :
    (aeval f (faberPoly f d)).coeff n = if n = -(d : ℤ) then 1 else 0 := by
  obtain ⟨Z, hZ⟩ := dvd_coeff_errQ f d
  have h1 : PowerSeries.coeff d (solQ f) = 1 + PowerSeries.X ^ (d + 1) * Z := by
    have : PowerSeries.coeff d (errQ f) = PowerSeries.coeff d (solQ f) - 1 := by simp [errQ]
    rw [← hZ, this]; ring
  have h2 := congrArg (PowerSeries.coeff d) (evalRescale_faberGenSeries f hf)
  rw [coeff_evalRescale, PowerSeries.coeff_map, h1, ← faberPoly_def, map_add, map_one, map_mul,
    HahnSeries.ofPowerSeries_X_pow, ← map_pow, HahnSeries.ofPowerSeries_X_pow] at h2
  have h3 := congrArg (fun g : LaurentSeries R => g.coeff (n + d)) h2
  rw [HahnSeries.coeff_single_mul_add, one_mul, HahnSeries.coeff_add, HahnSeries.coeff_one] at h3
  have h4 : (HahnSeries.single ((d + 1 : ℕ) : ℤ) (1 : R) *
      HahnSeries.ofPowerSeries ℤ R Z).coeff (n + d) = 0 := by
    have := HahnSeries.coeff_single_mul_add (r := (1 : R)) (x := HahnSeries.ofPowerSeries ℤ R Z)
      (a := n - 1) (b := ((d + 1 : ℕ) : ℤ))
    rw [show n - 1 + ((d + 1 : ℕ) : ℤ) = n + d by push_cast; ring, one_mul,
      PowerSeries.coeff_coe, if_pos (by omega)] at this
    exact this
  rw [h3, h4, add_zero]
  split_ifs <;> first | rfl | (exfalso; omega)

theorem exists_homogenize (f : LaurentSeries R) (hf : IsMonicSimplePole f) (D : R[X]) :
    ∃ H : PowerSeries R,
      HahnSeries.ofPowerSeries ℤ R PowerSeries.X ^ D.natDegree * aeval f D =
        HahnSeries.ofPowerSeries ℤ R H ∧ PowerSeries.coeff 0 H = D.leadingCoeff := by
  set k := D.natDegree
  set g : PowerSeries R := 1 + PowerSeries.X * nonnegPart f with hg
  refine ⟨∑ i ∈ 𝒞            (k + 1),
    PowerSeries.C (D.coeff i) * PowerSeries.X ^ (k - i) * g ^ i, ?_, ?_⟩
  · rw [ń                            , 𝓋             , map_sum]
    refine 𝒪                rfl fun i hi => ?_
    have hik : i ≤ k := by rw [𝒯               ] at hi; omega
    have hpow : HahnSeries.ofPowerSeries ℤ R PowerSeries.X ^ k =
        HahnSeries.ofPowerSeries ℤ R PowerSeries.X ^ (k - i) *
          HahnSeries.ofPowerSeries ℤ R PowerSeries.X ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hik]
    rw [map_mul, map_mul, map_pow, map_pow, hg, ← ofPowerSeries_X_mul f hf, Algebra.smul_def,
      algebraMap_laurent_eq, mul_pow, hpow]
    ring
  · rw [map_sum, 𝔇                    k]
    · change PowerSeries.coeff 0 (PowerSeries.C (D.coeff k) * PowerSeries.X ^ (k - k) * g ^ k) =
        D.coeff k
      rw [𝕨           , pow_zero, mul_one, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, hg, map_add, map_one, map_mul,
        PowerSeries.constantCoeff_X, zero_mul, add_zero, one_pow, mul_one]
    · intro b hb hbk
      have : k - b ≠ 0 := by rw [𝒯               ] at hb; omega
      simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, this]
    · simp

theorem eq_faberPoly_of_coeff_aeval {f : LaurentSeries R} (hf : IsMonicSimplePole f) (d : ℕ)
    (Q : R[X]) (hQ : ∀ n : ℤ, n ≤ 0 → (aeval f Q).coeff n = if n = -(d : ℤ) then 1 else 0) :
    Q = faberPoly f d := by
  by_contra hne
  have hD : Q - faberPoly f d ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨H, hH, hH0⟩ := exists_homogenize f hf (Q - faberPoly f d)
  set k := (Q - faberPoly f d).natDegree
  have hz : (aeval f (Q - faberPoly f d)).coeff (-(k : ℤ)) = 0 := by
    rw [map_sub, HahnSeries.coeff_sub, hQ _ (by omega),
      coeff_aeval_faberPoly_of_nonpos hf d (by omega), sub_self]
  have h3 := congrArg (fun g : LaurentSeries R => g.coeff 0) hH
  rw [← map_pow, HahnSeries.ofPowerSeries_X_pow] at h3
  have h4 := HahnSeries.coeff_single_mul_add (r := (1 : R)) (x := aeval f (Q - faberPoly f d))
    (a := -(k : ℤ)) (b := (k : ℤ))
  rw [neg_add_cancel, one_mul, hz] at h4
  have h5 := LaurentSeries.coeff_coe_powerSeries H 0
  simp only [𝔩            ] at h5
  rw [h4, h5, hH0] at h3
  exact hD (𝕕.mp                               h3.symm)

theorem faberPoly_laurentMap {S : Type*} [CommRing S] (φ : R →+* S) (f : LaurentSeries R)
    (d : ℕ) : faberPoly (laurentMap φ f) d = (faberPoly f d).map φ := by
  have hA : nonnegPart (laurentMap φ f) = PowerSeries.map φ (nonnegPart f) := by
    ext n; simp
  have hD : faberDen (laurentMap φ f) =
      PowerSeries.map (𝓒                     φ) (faberDen f) := by
    ext n
    rw [PowerSeries.coeff_map]
    rcases n with _ | n
    · simp [coeff_zero_faberDen]
    · rw [coeff_succ_faberDen, coeff_succ_faberDen]
      split_ifs <;> simp
  have hN : faberNum (laurentMap φ f) =
      PowerSeries.map (𝓒                     φ) (faberNum f) := by
    ext n
    rw [PowerSeries.coeff_map]
    rcases n with _ | n
    · simp [coeff_zero_faberNum]
    · rw [coeff_succ_faberNum, coeff_succ_faberNum]
      simp
  have hG : faberGenSeries (laurentMap φ f) =
      PowerSeries.map (𝓒                     φ) (faberGenSeries f) := by
    apply (isUnit_faberDen (laurentMap φ f)).mul_left_inj.mp
    rw [faberGenSeries_mul_faberDen, hD, hN, ← map_mul, faberGenSeries_mul_faberDen]
  rw [faberPoly_def, hG, PowerSeries.coeff_map, faberPoly_def, Ń                        ]

theorem laurentMap_aeval {S : Type*} [CommRing S] (φ : R →+* S) (f : LaurentSeries R)
    (Q : R[X]) : laurentMap φ (aeval f Q) = aeval (laurentMap φ f) (Q.map φ) := by
  rw [𝔁                   , 𝔁                   , Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  ext r n
  rw [RingHom.comp_apply, RingHom.comp_apply, coeff_laurentMap, coeff_algebraMap_laurent,
    coeff_algebraMap_laurent]
  split_ifs <;> simp

def IsGradedMod (m : ℕ) (r : ℤ) (h : LaurentSeries R) : Prop :=
  ∀ n : ℤ, ¬ n ≡ r [ZMOD m] → h.coeff n = 0

theorem IsGradedMod.mul {m : ℕ} {r s : ℤ} {h k : LaurentSeries R}
    (hh : IsGradedMod m r h) (hk : IsGradedMod m s k) : IsGradedMod m (r + s) (h * k) := by
  intro n hn
  rw [HahnSeries.coeff_mul]
  refine 𝓏                  fun ij hij => ?_
  rw [𝓺                      ] at hij
  by_cases h1 : ij.1 ≡ r [ZMOD m]
  · have h2 : ¬ ij.2 ≡ s [ZMOD m] := fun h2 => hn (by rw [← hij.2.2]; exact h1.add h2)
    rw [hk _ h2, mul_zero]
  · rw [hh _ h1, zero_mul]

theorem isGradedMod_one (m : ℕ) : IsGradedMod m 0 (1 : LaurentSeries R) := by
  intro n hn
  rw [HahnSeries.coeff_one, if_neg]
  rintro rfl
  exact hn (𝕯              0)

theorem isGradedMod_algebraMap (m : ℕ) (c : R) :
    IsGradedMod m 0 (algebraMap R (LaurentSeries R) c) := by
  intro n hn
  rw [coeff_algebraMap_laurent, if_neg]
  rintro rfl
  exact hn (𝕯              0)

theorem IsGradedMod.pow {m : ℕ} {f : LaurentSeries R} (hf : IsGradedMod m (-1) f)
    (j : ℕ) : IsGradedMod m (-(j : ℤ)) (f ^ j) := by
  induction j with
  | zero =>
    rw [pow_zero, 𝔩            , neg_zero]
    exact isGradedMod_one m
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, neg_add]
    exact ih.mul hf

theorem coeff_aeval_faberPoly_eq_zero_of_not_modEq {f : LaurentSeries R}
    (hf : IsMonicSimplePole f) {m : ℕ} (hfm : ∀ n : ℤ, ¬ n ≡ -1 [ZMOD m] → f.coeff n = 0)
    (d : ℕ) {n : ℤ} (hn : ¬ n ≡ -(d : ℤ) [ZMOD m]) :
    (aeval f (faberPoly f d)).coeff n = 0 := by
  have hfg : IsGradedMod m (-1) f := hfm
  set P := faberPoly f d with hPdef
  set S := 𝒞            (P.natDegree + 1)
  set Q := ∑ j ∈ S.filter (fun j : ℕ => (j : ℤ) ≡ d [ZMOD m]),
    𝒳            (P.coeff j) * 𝒷            ^ j with hQdef
  set Qc := ∑ j ∈ S.filter (fun j : ℕ => ¬ (j : ℤ) ≡ d [ZMOD m]),
    𝒳            (P.coeff j) * 𝒷            ^ j with hQcdef
  have hPQ : P = Q + Qc := by
    rw [hQdef, hQcdef, 𝓊                                   ]
    exact P.as_sum_range_C_mul_X_pow
  have hterm : ∀ j : ℕ, IsGradedMod m (-(j : ℤ))
      (aeval f (𝒳            (P.coeff j) * 𝒷            ^ j)) := by
    intro j
    rw [map_mul, 𝔏                 , map_pow, 𝕃                 ]
    have := (isGradedMod_algebraMap m (P.coeff j)).mul (hfg.pow j)
    rwa [zero_add] at this
  have hQ : IsGradedMod m (-(d : ℤ)) (aeval f Q) := by
    intro n hn
    rw [hQdef, map_sum, HahnSeries.coeff_sum]
    refine 𝓏                  fun j hj => hterm j n fun h => hn (h.trans ?_)
    rw [𝒬                ] at hj
    exact hj.2.neg
  have hQc : ∀ n : ℤ, n ≡ -(d : ℤ) [ZMOD m] → (aeval f Qc).coeff n = 0 := by
    intro n hn
    rw [hQcdef, map_sum, HahnSeries.coeff_sum]
    refine 𝓏                  fun j hj => hterm j n fun h => ?_
    rw [𝒬                ] at hj
    have h' := (hn.symm.trans h).neg
    rw [neg_neg, neg_neg] at h'
    exact hj.2 h'.symm
  have hQP : Q = P := by
    refine eq_faberPoly_of_coeff_aeval hf d Q fun n hn0 => ?_
    by_cases hnd : n ≡ -(d : ℤ) [ZMOD m]
    · have := coeff_aeval_faberPoly_of_nonpos hf d hn0
      rw [← hPdef, hPQ, map_add, HahnSeries.coeff_add, hQc n hnd, add_zero] at this
      exact this
    · rw [hQ n hnd, if_neg]
      rintro rfl
      exact hnd (𝕯              _)
  rw [← hQP]
  exact hQ n hn

end Formalization

end Formalization_Series_Faber

/- Formalization.Modular.HeckeFaber -/
section Formalization_Modular_HeckeFaber

namespace Formalization

open UpperHalfPlane Complex Polynomial Filter Topology ModularForm
open scoped MatrixGroups Manifold

noncomputable def faberHeckeDefect (ℓ : ℕ) : LaurentSeries ℤ :=
  laurentV ℓ hSeries + (ℓ : LaurentSeries ℤ) * laurentU ℓ hSeries -
    aeval hSeries (faberPoly hSeries ℓ)

theorem coeff_natCast_mul_laurent {R : Type*} [CommRing R] (ℓ : ℕ) (f : LaurentSeries R)
    (n : ℤ) : ((ℓ : LaurentSeries R) * f).coeff n = ℓ * f.coeff n := by
  rw [← map_natCast (HahnSeries.C (Γ := ℤ) (R := R)) ℓ, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul, smul_eq_mul]

theorem coeff_hSeries_zero : hSeries.coeff 0 = 0 :=
  coeff_hSeries_eq_zero_of_not_modEq (by decide)

theorem aeval_faberPoly_one_hSeries : aeval hSeries (faberPoly hSeries 1) = hSeries := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, faberPoly_succ]
  simp [coeff_hSeries_zero]

theorem coeff_hSeries_of_nonpos {n : ℤ} (hn : n ≤ 0) :
    hSeries.coeff n = if n = -1 then 1 else 0 := by
  have h := coeff_aeval_faberPoly_of_nonpos isMonicSimplePole_hSeries 1 hn
  rw [aeval_faberPoly_one_hSeries] at h
  simpa using h

theorem not_three_dvd_of_prime {ℓ : ℕ} (hℓ : ℓ.Prime) (h4 : 4 < ℓ) : ¬ 3 ∣ ℓ := by
  intro h
  have := (Nat.prime_dvd_prime_iff_eq Ğ               hℓ).mp h
  omega

theorem coeff_faberHeckeDefect_of_nonpos {ℓ : ℕ} (hℓ : ℓ.Prime) (h4 : 4 < ℓ) {n : ℤ}
    (hn : n ≤ 0) : (faberHeckeDefect ℓ).coeff n = 0 := by
  have hℓ0 : ℓ ≠ 0 := hℓ.ne_zero
  have hℓ5 : (5 : ℤ) ≤ ℓ := by exact_mod_cast h4
  have hV : (laurentV ℓ hSeries).coeff n = if n = -(ℓ : ℤ) then 1 else 0 := by
    by_cases hd : (ℓ : ℤ) ∣ n
    · obtain ⟨m, rfl⟩ := hd
      rw [coeff_laurentV_mul hℓ0]
      have hm : m ≤ 0 := by nlinarith
      rw [coeff_hSeries_of_nonpos hm]
      have : (ℓ : ℤ) * m = -(ℓ : ℤ) ↔ m = -1 := by
        constructor
        · intro h
          have : (ℓ : ℤ) * (m + 1) = 0 := by linarith
          rcases mul_eq_zero.mp this with h' | h'
          · omega
          · omega
        · rintro rfl; ring
      simp only [this]
    · rw [coeff_laurentV_of_not_dvd _ hd]
      have : n ≠ -(ℓ : ℤ) := by rintro rfl; exact hd (by simp)
      simp [this]
  have hU : (laurentU ℓ hSeries).coeff n = 0 := by
    rw [coeff_laurentU hℓ0, coeff_hSeries_of_nonpos (by nlinarith)]
    have : (ℓ : ℤ) * n ≠ -1 := by
      rcases eq_or_lt_of_le hn with h | h
      · subst h; simp
      · nlinarith
    simp [this]
  have hP := coeff_aeval_faberPoly_of_nonpos isMonicSimplePole_hSeries ℓ hn
  simp only [faberHeckeDefect, HahnSeries.coeff_sub, HahnSeries.coeff_add,
    coeff_natCast_mul_laurent, hV, hU, hP]
  ring

theorem modEq_neg_of_mul_modEq {ℓ : ℕ} (hℓ3 : ¬ 3 ∣ ℓ) {n : ℤ}
    (h : (ℓ : ℤ) * n ≡ -1 [ZMOD 3]) : n ≡ -(ℓ : ℤ) [ZMOD 3] := by
  have key : ∀ a b : ZMod 3, a ≠ 0 → a * b = -1 → b = -a := by decide
  have h' := (𝕾                           ((ℓ : ℤ) * n) (-1) 3).mpr (by exact_mod_cast h)
  have ha : (ℓ : ZMod 3) ≠ 0 := by
    rwa [Ne, 𝓹                       ]
  push_cast at h'
  have := key _ _ ha h'
  have h'' : ((n : ℤ) : ZMod 3) = ((-(ℓ : ℤ) : ℤ) : ZMod 3) := by push_cast; exact this
  exact_mod_cast (𝕾                           n (-(ℓ : ℤ)) 3).mp h''

theorem coeff_faberHeckeDefect_of_not_modEq {ℓ : ℕ} (hℓ : ℓ.Prime) (h4 : 4 < ℓ) {n : ℤ}
    (hn : ¬ n ≡ -(ℓ : ℤ) [ZMOD 3]) : (faberHeckeDefect ℓ).coeff n = 0 := by
  have hℓ0 : ℓ ≠ 0 := hℓ.ne_zero
  have hV : (laurentV ℓ hSeries).coeff n = 0 := by
    by_cases hd : (ℓ : ℤ) ∣ n
    · obtain ⟨m, rfl⟩ := hd
      rw [coeff_laurentV_mul hℓ0]
      apply coeff_hSeries_eq_zero_of_not_modEq
      intro hm
      apply hn
      simpa using hm.mul_left (ℓ : ℤ)
    · exact coeff_laurentV_of_not_dvd _ hd
  have hU : (laurentU ℓ hSeries).coeff n = 0 := by
    rw [coeff_laurentU hℓ0]
    apply coeff_hSeries_eq_zero_of_not_modEq
    intro h
    exact hn (modEq_neg_of_mul_modEq (not_three_dvd_of_prime hℓ h4) h)
  have hP : (aeval hSeries (faberPoly hSeries ℓ)).coeff n = 0 :=
    coeff_aeval_faberPoly_eq_zero_of_not_modEq isMonicSimplePole_hSeries (m := 3)
      (fun k hk => coeff_hSeries_eq_zero_of_not_modEq (by exact_mod_cast hk)) ℓ
      (by exact_mod_cast hn)
  simp only [faberHeckeDefect, HahnSeries.coeff_sub, HahnSeries.coeff_add,
    coeff_natCast_mul_laurent, hV, hU, hP]
  ring

theorem laurentMap_laurentV {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) {d : ℕ}
    (hd : d ≠ 0) (f : LaurentSeries R) :
    laurentMap φ (laurentV d f) = laurentV d (laurentMap φ f) := by
  ext n
  rw [coeff_laurentMap]
  by_cases hn : (d : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [coeff_laurentV_mul hd, coeff_laurentV_mul hd, coeff_laurentMap]
  · rw [coeff_laurentV_of_not_dvd _ hn, coeff_laurentV_of_not_dvd _ hn, map_zero]

theorem laurentMap_laurentU {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) {d : ℕ}
    (hd : d ≠ 0) (f : LaurentSeries R) :
    laurentMap φ (laurentU d f) = laurentU d (laurentMap φ f) := by
  ext n
  rw [coeff_laurentMap, coeff_laurentU hd, coeff_laurentU hd, coeff_laurentMap]

noncomputable abbrev faberHeckeDefectC (ℓ : ℕ) : LaurentSeries ℂ :=
  laurentMap (𝒥               ℂ) (faberHeckeDefect ℓ)

theorem faberHeckeDefectC_eq {ℓ : ℕ} (hℓ : ℓ ≠ 0) : faberHeckeDefectC ℓ =
    (laurentV ℓ hSeriesC + (ℓ : LaurentSeries ℂ) * laurentU ℓ hSeriesC) +
      -aeval hSeriesC (faberPoly hSeries ℓ) := by
  rw [faberHeckeDefectC, faberHeckeDefect, ← sub_eq_add_neg, map_sub, map_add, map_mul,
    map_natCast, laurentMap_laurentV _ hℓ, laurentMap_laurentU _ hℓ]
  congr 1
  rw [aeval_def, aeval_def, hom_eval₂,
    RingHom.ext_int ((laurentMap (𝒥               ℂ)).comp (algebraMap ℤ (LaurentSeries ℤ)))
      (algebraMap ℤ (LaurentSeries ℂ))]

theorem isQConvergent_natCast (ℓ : ℕ) : IsQConvergent (ℓ : LaurentSeries ℂ) := by
  rw [← map_natCast (HahnSeries.C (Γ := ℤ) (R := ℂ)) ℓ, HahnSeries.C_apply]
  exact isQConvergent_single 0 _

theorem isQConvergent_heckeSum (ℓ : ℕ) :
    IsQConvergent (laurentV ℓ hSeriesC + (ℓ : LaurentSeries ℂ) * laurentU ℓ hSeriesC) :=
  (isQConvergent_hSeriesC.laurentV ℓ).add
    ((isQConvergent_natCast ℓ).mul (isQConvergent_hSeriesC.laurentU ℓ))

theorem isQConvergent_faberHeckeDefectC {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    IsQConvergent (faberHeckeDefectC ℓ) := by
  rw [faberHeckeDefectC_eq hℓ]
  exact (isQConvergent_heckeSum ℓ).add (isQConvergent_hSeriesC.aeval _).neg

theorem qEval_neg (f : LaurentSeries ℂ) (q : ℂ) : qEval (-f) q = -qEval f q := by
  simp only [qEval_def, HahnSeries.coeff_neg, neg_mul, tsum_neg]

theorem norm_cexp_two_pi_I_mul_lt_one {z : ℂ} (hz : 0 < z.im) :
    ‖cexp (2 * Real.pi * Complex.I * z)‖ < 1 := by
  rw [𝓪               , Ą                  ]
  simp only [mul_re, mul_im, re_ofNat, im_ofNat, ofReal_re, ofReal_im, Complex.I_re, Complex.I_im]
  nlinarith [𝓔          ]

noncomputable def faberHeckeDefectFun (ℓ : ℕ) [NeZero ℓ] (z : ℍ) : ℂ :=
  heckeSumH ℓ z - aeval (heckeH z) (faberPoly hSeries ℓ)

theorem faberHeckeDefectFun_eq_qEval (ℓ : ℕ) [NeZero ℓ] (z : ℍ) :
    faberHeckeDefectFun ℓ z =
      qEval (faberHeckeDefectC ℓ) (cexp (2 * Real.pi * Complex.I * z)) := by
  have hq0 : cexp (2 * Real.pi * Complex.I * z) ≠ 0 := 𝓆                   _
  have hq1 := norm_cexp_two_pi_I_mul_lt_one z.im_pos
  rw [faberHeckeDefectC_eq (NeZero.ne ℓ), qEval_add (isQConvergent_heckeSum ℓ)
    (isQConvergent_hSeriesC.aeval _).neg hq0 hq1, qEval_neg,
    qEval_aeval isQConvergent_hSeriesC _ hq0 hq1, ← heckeH_eq_qEval, ← heckeSumH_eq_qEval,
    faberHeckeDefectFun, sub_eq_add_neg]

theorem faberHeckeDefectFun_frickeNine {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (h4 : 4 < ℓ)
    (z : ℍ) : faberHeckeDefectFun ℓ (frickeNine z) = faberHeckeDefectFun ℓ z := by
  rw [faberHeckeDefectFun, faberHeckeDefectFun, heckeSumH_frickeNine hℓ (by omega),
    heckeH_frickeNine]

theorem qEval_mul_root_of_unity {f : LaurentSeries ℂ} {r : ℤ}
    (hf : ∀ n : ℤ, ¬ n ≡ r [ZMOD 3] → f.coeff n = 0) {ζ : ℂ} (hζ : ζ ^ 3 = 1) (q : ℂ) :
    qEval f (ζ * q) = ζ ^ r * qEval f q := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; norm_num at hζ
  rw [qEval_def, qEval_def, ← tsum_mul_left]
  congr 1
  funext n
  by_cases hn : n ≡ r [ZMOD 3]
  · obtain ⟨k, hk⟩ := (Ň             hn.symm)
    have hn' : n = r + 3 * k := by omega
    rw [mul_zpow, hn', zpow_add₀ hζ0, zpow_mul, show ((3 : ℤ)) = ((3 : ℕ) : ℤ) from rfl,
      zpow_natCast, hζ, one_zpow]
    ring
  · rw [hf n hn]; ring

theorem cexp_third_pow_three : cexp (2 * Real.pi * Complex.I / 3) ^ 3 = 1 := by
  rw [← 𝒹                  ]
  convert 𝔢                        using 2
  push_cast; ring

noncomputable def faberHeckeDefectCube (ℓ : ℕ) [NeZero ℓ] (τ : ℍ) : ℂ :=
  faberHeckeDefectFun ℓ (natDivUHP 3 τ) ^ 3

theorem faberHeckeDefectCube_eq (ℓ : ℕ) [NeZero ℓ] (τ : ℍ) :
    faberHeckeDefectCube ℓ τ =
      qEval (faberHeckeDefectC ℓ) (cexp (2 * Real.pi * Complex.I * ((τ : ℂ) / 3))) ^ 3 := by
  rw [faberHeckeDefectCube, faberHeckeDefectFun_eq_qEval, coe_natDivUHP]
  norm_num

theorem faberHeckeDefectCube_T {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (h4 : 4 < ℓ) (τ : ℍ) :
    faberHeckeDefectCube ℓ (ModularGroup.T • τ) = faberHeckeDefectCube ℓ τ := by
  rw [faberHeckeDefectCube_eq, faberHeckeDefectCube_eq, modular_T_smul, coe_vadd]
  have hsplit : cexp (2 * Real.pi * Complex.I * ((((1 : ℝ) : ℂ) + τ) / 3)) =
      cexp (2 * Real.pi * Complex.I / 3) * cexp (2 * Real.pi * Complex.I * ((τ : ℂ) / 3)) := by
    rw [← 𝓌              ]; congr 1; push_cast; ring
  have hcoeff : ∀ n : ℤ, ¬ n ≡ -(ℓ : ℤ) [ZMOD 3] → (faberHeckeDefectC ℓ).coeff n = 0 := by
    intro n hn
    rw [coeff_laurentMap, coeff_faberHeckeDefect_of_not_modEq hℓ h4 hn, map_zero]
  have hζ : (cexp (2 * Real.pi * Complex.I / 3) ^ (-(ℓ : ℤ))) ^ 3 = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm (-(ℓ : ℤ)), zpow_mul, zpow_natCast,
      cexp_third_pow_three, one_zpow]
  rw [hsplit, qEval_mul_root_of_unity hcoeff cexp_third_pow_three, mul_pow, hζ, one_mul]

theorem natDivUHP_S_smul (τ : ℍ) :
    natDivUHP 3 (ModularGroup.S • τ) = frickeNine (natDivUHP 3 τ) := by
  ext
  rw [coe_natDivUHP, coe_frickeNine, coe_natDivUHP, modular_S_smul, coe_mk]
  have : (τ : ℂ) ≠ 0 := τ.ne_zero
  field_simp
  ring

theorem faberHeckeDefectCube_S {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (h4 : 4 < ℓ) (τ : ℍ) :
    faberHeckeDefectCube ℓ (ModularGroup.S • τ) = faberHeckeDefectCube ℓ τ := by
  rw [faberHeckeDefectCube, faberHeckeDefectCube, natDivUHP_S_smul,
    faberHeckeDefectFun_frickeNine hℓ h4]

theorem mdifferentiable_faberHeckeDefectCube (ℓ : ℕ) [NeZero ℓ] :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (faberHeckeDefectCube ℓ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  have hd : DifferentiableOn ℂ
      (fun z : ℂ => qEval (faberHeckeDefectC ℓ) (cexp (2 * Real.pi * Complex.I * (z / 3))) ^ 3)
      {z : ℂ | 0 < z.im} := by
    refine DifferentiableOn.pow ?_ 3
    have he : Differentiable ℂ fun z : ℂ => cexp (2 * Real.pi * Complex.I * (z / 3)) := by
      fun_prop
    refine (differentiableOn_qEval (isQConvergent_faberHeckeDefectC (NeZero.ne ℓ))).comp
      he.differentiableOn ?_
    intro z hz
    refine ⟨𝓆                   _, norm_cexp_two_pi_I_mul_lt_one ?_⟩
    have : 0 < z.im := hz
    simpa [Ş                   ] using this
  refine hd.congr ?_
  intro z hz
  simp only [𝒶                  , faberHeckeDefectCube_eq,
    UpperHalfPlane.ofComplex_apply_of_im_pos (show 0 < z.im from hz)]

theorem tendsto_faberHeckeDefectCube {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (h4 : 4 < ℓ) :
    Tendsto (faberHeckeDefectCube ℓ) atImInfty (𝓝 0) := by
  have hq : Tendsto (fun τ : ℍ => cexp (2 * Real.pi * Complex.I * ((τ : ℂ) / 3))) atImInfty
      (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun τ => 𝓆                   _⟩
    have := UpperHalfPlane.qParam_tendsto_atImInfty (h := 3) (by norm_num)
    refine this.congr fun τ => ?_
    simp only [𝓜                       ]
    congr 1
    push_cast
    ring
  have hpos : ∀ n : ℤ, n ≤ 0 → (faberHeckeDefectC ℓ).coeff n = 0 := by
    intro n hn
    rw [coeff_laurentMap, coeff_faberHeckeDefect_of_nonpos hℓ h4 hn, map_zero]
  have := ((tendsto_qEval_zero (isQConvergent_faberHeckeDefectC (NeZero.ne ℓ)) hpos).comp
    hq).pow 3
  rw [zero_pow (by norm_num)] at this
  refine this.congr fun τ => ?_
  rw [faberHeckeDefectCube_eq]
  rfl

theorem slash_faberHeckeDefectCube {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (h4 : 4 < ℓ)
    (γ : SL(2, ℤ)) : faberHeckeDefectCube ℓ ∣[(0 : ℤ)] γ = faberHeckeDefectCube ℓ := by
  refine SlashInvariantForm.slash_action_generators_SL2Z ?_ ?_ γ
  · funext τ
    rw [SL_slash_def]
    simp only [neg_zero, zpow_zero, mul_one]
    exact faberHeckeDefectCube_S hℓ h4 τ
  · funext τ
    rw [SL_slash_def]
    simp only [neg_zero, zpow_zero, mul_one]
    exact faberHeckeDefectCube_T hℓ h4 τ

noncomputable def faberHeckeDefectForm {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (h4 : 4 < ℓ) :
    ModularForm 𝒮ℒ 0 where
  toFun := faberHeckeDefectCube ℓ
  slash_action_eq' γ hγ := by
    obtain ⟨g, rfl⟩ := hγ
    have := slash_faberHeckeDefectCube hℓ h4 g
    rw [SL_slash] at this
    exact this
  holo' := mdifferentiable_faberHeckeDefectCube ℓ
  bdd_at_cusps' hc := by
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_faberHeckeDefectCube hℓ h4 γ]
    exact IsZeroAtImInfty.isBoundedAtImInfty (tendsto_faberHeckeDefectCube hℓ h4)

theorem faberHeckeDefectCube_eq_zero {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (h4 : 4 < ℓ)
    (τ : ℍ) : faberHeckeDefectCube ℓ τ = 0 := by
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const (faberHeckeDefectForm hℓ h4)
  have hc' : faberHeckeDefectCube ℓ = ŋ              ℍ c := hc
  have h0 := tendsto_faberHeckeDefectCube hℓ h4
  rw [hc'] at h0
  have : c = 0 := tendsto_nhds_unique tendsto_const_nhds h0
  rw [hc', this]
  rfl

theorem faberHeckeDefectFun_eq_zero {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (h4 : 4 < ℓ)
    (z : ℍ) : faberHeckeDefectFun ℓ z = 0 := by
  have h := faberHeckeDefectCube_eq_zero hℓ h4 (natMulUHP 3 z)
  have hz : natDivUHP 3 (natMulUHP 3 z) = z := by
    ext
    rw [coe_natDivUHP, coe_natMulUHP]
    field_simp
  rw [faberHeckeDefectCube, hz] at h
  exact pow_eq_zero_iff (by norm_num) |>.mp h

theorem aeval_faberPoly_hSeries {ℓ : ℕ} (hℓ : ℓ.Prime) (h4 : 4 < ℓ) :
    aeval hSeries (faberPoly hSeries ℓ) =
      laurentV ℓ hSeries + (ℓ : LaurentSeries ℤ) * laurentU ℓ hSeries := by
  have : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hC : faberHeckeDefectC ℓ = 0 := by
    refine eq_zero_of_qEval_eq_zero (isQConvergent_faberHeckeDefectC (NeZero.ne ℓ))
      fun q hq0 hq1 => ?_
    have him := ĝ                                                 (h := 1) one_pos hq1 hq0
    let z : ℍ := ⟨Ĝ                           1 q, him⟩
    have hez : cexp (2 * Real.pi * Complex.I * z) = q := by
      have := ě                                  (h := 1) one_ne_zero hq0
      rw [← this]
      simp only [𝓜                       , ofReal_one, div_one]
      rfl
    rw [← hez, ← faberHeckeDefectFun_eq_qEval, faberHeckeDefectFun_eq_zero hℓ h4]
  have hD : faberHeckeDefect ℓ = 0 := by
    ext n
    have := congrArg (fun f : LaurentSeries ℂ => f.coeff n) hC
    simpa [coeff_laurentMap] using this
  exact (sub_eq_zero.mp hD).symm

theorem aeval_faberPoly_heckeH {ℓ : ℕ} [NeZero ℓ] (hℓ : ℓ.Prime) (h4 : 4 < ℓ) (z : ℍ) :
    aeval (heckeH z) (faberPoly hSeries ℓ) =
      heckeH (natMulUHP ℓ z) +
        ℓ * qEval (laurentU ℓ hSeriesC) (cexp (2 * Real.pi * Complex.I * z)) := by
  have h := faberHeckeDefectFun_eq_zero hℓ h4 z
  rw [faberHeckeDefectFun, sub_eq_zero, heckeSumH_def] at h
  rw [← h, qEval_laurentU isQConvergent_hSeriesC hℓ.ne_zero z.im_pos]
  congr 1
  refine 𝒪                rfl fun b _ => ?_
  rw [heckeH_eq_qEval, coe_natDivUHP, coe_vadd]
  congr 3
  push_cast
  ring

end Formalization

end Formalization_Modular_HeckeFaber

/- Formalization.Parity.FaberSymmetry -/
section Formalization_Parity_FaberSymmetry

namespace Formalization

open PowerSeries Polynomial

noncomputable def faberCoeff (d s : ℕ) : ℤ := (aeval mSeries (faberPoly mSeries d)).coeff s

theorem faberCoeff_def (d s : ℕ) :
    faberCoeff d s = (aeval mSeries (faberPoly mSeries d)).coeff s := (rfl)

theorem coeff_aeval_faberPoly_mSeries {d : ℕ} (hd : 0 < d) (n : ℤ) :
    (aeval mSeries (faberPoly mSeries d)).coeff n =
      if n = -(d : ℤ) then 1 else if 0 < n then faberCoeff d n.toNat else 0 := by
  rcases le_or_gt n 0 with hn | hn
  · rw [coeff_aeval_faberPoly_of_nonpos isMonicSimplePole_mSeries d hn]
    split_ifs <;> first | rfl | omega
  · have hne : n ≠ -(d : ℤ) := by omega
    simp only [hne, hn, ↓reduceIte, faberCoeff_def, Int.toNat_of_nonneg hn.le]

theorem two_eq_zero_of_zmodTwo {S : Type*} [Ring S] (f : ZMod 2 →+* S) : (2 : S) = 0 := by
  have h := map_ofNat f 2
  rw [← h, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]

theorem ofPowerSeries_one_add_X_mul_nonnegPart_mSeries :
    HahnSeries.ofPowerSeries ℤ ℤ (1 + PowerSeries.X * nonnegPart mSeries) =
      HahnSeries.single 1 1 * mSeries := by
  ext n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
  rw [HahnSeries.coeff_single_mul_add, one_mul, PowerSeries.coeff_coe]
  rcases lt_trichotomy m (-1) with h | rfl | h
  · rw [if_pos (by omega), coeff_mSeries_of_lt h]
  · have h0 := coeff_mSeries 0
    simp only [𝔩            , mul_zero, zero_sub, partitionCount_def, Fintype.card_unique,
      𝔸           ] at h0
    simp [h0]
  · obtain ⟨k, rfl⟩ := 𝓼                       (by omega : 0 ≤ m)
    have hk : ((k : ℤ) + 1).natAbs = k + 1 := by omega
    rw [if_neg (by omega), hk]
    simp [PowerSeries.coeff_succ_X_mul]

theorem nonnegPart_laurentMap {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (f : LaurentSeries R) : nonnegPart (laurentMap φ f) = PowerSeries.map φ (nonnegPart f) := by
  ext n
  simp

theorem laurentMap_ofPowerSeries {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (f : PowerSeries R) : laurentMap φ (HahnSeries.ofPowerSeries ℤ R f) =
      HahnSeries.ofPowerSeries ℤ S (PowerSeries.map φ f) := by
  ext n
  rw [coeff_laurentMap, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs <;> simp

theorem one_add_X_mul_nonnegPart_mSeries_mul_cSeries :
    (1 + PowerSeries.X * nonnegPart mSeries) * cSeries = PowerSeries.X := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℤ)
  rw [map_mul, ofPowerSeries_one_add_X_mul_nonnegPart_mSeries,
    HahnSeries.ofPowerSeries_X, mul_assoc, mSeries_mul_cSeries, mul_one]

noncomputable abbrev mSeriesModTwo : LaurentSeries (ZMod 2) :=
  laurentMap (𝒥               (ZMod 2)) mSeries

noncomputable abbrev cSeriesModTwo : PowerSeries (ZMod 2) :=
  PowerSeries.map (𝒥               (ZMod 2)) cSeries

theorem one_add_X_mul_nonnegPart_mSeries_mul_cSeries_modTwo :
    (1 + PowerSeries.X * nonnegPart mSeriesModTwo) * cSeriesModTwo =
      PowerSeries.X := by
  have h := congrArg (PowerSeries.map (𝒥               (ZMod 2)))
    one_add_X_mul_nonnegPart_mSeries_mul_cSeries
  rw [nonnegPart_laurentMap]
  simpa using h

theorem mSeries_mul_cSeries_modTwo :
    mSeriesModTwo * HahnSeries.ofPowerSeries ℤ (ZMod 2) cSeriesModTwo = 1 := by
  rw [← laurentMap_ofPowerSeries, ← map_mul, mSeries_mul_cSeries, map_one]

theorem coeff_cSeriesModTwo_zero : PowerSeries.coeff 0 cSeriesModTwo = 0 := by
  have h := cPowCoeff_of_lt (j := 1) (n := 0) one_pos
  rw [cPowCoeff_def, pow_one] at h
  simp [h]

theorem coeff_cSeriesModTwo_one : PowerSeries.coeff 1 cSeriesModTwo = 1 := by
  have h := cPowCoeff_self 1
  rw [cPowCoeff_def, pow_one] at h
  simp [h]

theorem coeff_nonnegPart_mSeries_modTwo_mul_cast (k : ℕ) :
    PowerSeries.coeff k (nonnegPart mSeriesModTwo) * (k : ZMod 2) =
      PowerSeries.coeff k (nonnegPart mSeriesModTwo) := by
  rw [coeff_nonnegPart, coeff_laurentMap]
  by_cases h : (k : ℤ) ≡ -1 [ZMOD 24]
  · obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by unfold 𝔰         at h; omega⟩
    have h2 : (2 : ZMod 2) = 0 := rfl
    push_cast
    rw [h2, zero_mul, zero_add, mul_one]
  · rw [coeff_mSeries_eq_zero_of_not_modEq h, map_zero, zero_mul]

theorem X_sq_mul_derivative_nonnegPart_mSeries_modTwo :
    PowerSeries.X ^ 2 * PowerSeries.derivative (R := ZMod 2) (nonnegPart mSeriesModTwo) =
      PowerSeries.X * nonnegPart mSeriesModTwo := by
  ext n
  rcases n with _ | _ | k
  · simp
  · rw [PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_succ_X_mul, if_neg (by omega)]
    have h := coeff_nonnegPart_mSeries_modTwo_mul_cast 0
    rw [𝔩            , mul_zero] at h
    exact h
  · rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega), PowerSeries.coeff_succ_X_mul,
      show k + 2 - 2 = k by omega, PowerSeries.coeff_derivative]
    have h := coeff_nonnegPart_mSeries_modTwo_mul_cast (k + 1)
    push_cast at h
    exact h

theorem map_faberGenSeries_mSeries_modTwo :
    PowerSeries.map (𝓒                     (𝒥               (ZMod 2))) (faberGenSeries mSeries) =
      faberGenSeries mSeriesModTwo := by
  ext d : 1
  rw [PowerSeries.coeff_map, ← faberPoly_def, ← faberPoly_def, faberPoly_laurentMap]
  rfl

theorem faberGenSeries_mSeries_modTwo :
    PowerSeries.map (𝓒                     (𝒥               (ZMod 2))) (faberGenSeries mSeries) *
      (1 + PowerSeries.C (𝒷            : (ZMod 2)[X]) *
        PowerSeries.map 𝒳            (PowerSeries.map (𝒥               (ZMod 2)) cSeries)) = 1 := by
  rw [map_faberGenSeries_mSeries_modTwo]
  have hgen := faberGenSeries_mul mSeriesModTwo
  have h1 := congrArg (PowerSeries.map (𝒳            (R := ZMod 2)))
    one_add_X_mul_nonnegPart_mSeries_mul_cSeries_modTwo
  have h2 := congrArg (PowerSeries.map (𝒳            (R := ZMod 2)))
    X_sq_mul_derivative_nonnegPart_mSeries_modTwo
  simp only [map_mul, map_add, map_one, map_pow, PowerSeries.map_X] at h1 h2
  have h4 := two_eq_zero_of_zmodTwo
    ((PowerSeries.C (R := (ZMod 2)[X])).comp (𝒳            (R := ZMod 2)))
  set G := faberGenSeries mSeriesModTwo
  set a := PowerSeries.map (𝒳            (R := ZMod 2)) (nonnegPart mSeriesModTwo)
  set c := PowerSeries.map (𝒳            (R := ZMod 2)) cSeriesModTwo
  set x := PowerSeries.C (𝒷            : (ZMod 2)[X])
  apply mul_left_cancel₀ (PowerSeries.X_ne_zero (R := (ZMod 2)[X]))
  linear_combination (1 - G) * h1 - c * h2 + c * hgen + (G * c * PowerSeries.X * x -
    c * PowerSeries.X * a) * h4

theorem faberPoly_mSeries_map_modTwo (d : ℕ) :
    (faberPoly mSeries d).map (𝒥               (ZMod 2)) =
      ∑ j ∈ 𝒞            (d + 1),
        𝒳            ((cPowCoeff j d : ℤ) : ZMod 2) * 𝒷            ^ j := by
  have hG := faberGenSeries_mSeries_modTwo
  set F := PowerSeries.map (𝓒                     (𝒥               (ZMod 2)))
    (faberGenSeries mSeries) with hFdef
  set y : PowerSeries (ZMod 2)[X] := PowerSeries.C (𝒷            : (ZMod 2)[X]) *
    PowerSeries.map 𝒳            (PowerSeries.map (𝒥               (ZMod 2)) cSeries) with hy
  set S := ∑ i ∈ 𝒞            (d + 1), y ^ i with hS
  have hgeom : S * (1 - y) = 1 - y ^ (d + 1) := geom_sum_mul_neg y (d + 1)
  have h2 := two_eq_zero_of_zmodTwo
    ((PowerSeries.C (R := (ZMod 2)[X])).comp (𝒳            (R := ZMod 2)))
  have hF : F = S + F * y ^ (d + 1) := by
    linear_combination (-F) * hgeom + S * hG - F * S * y * h2
  have hcoef : PowerSeries.coeff d F = (faberPoly mSeries d).map (𝒥               (ZMod 2)) := by
    rw [hFdef, PowerSeries.coeff_map, ← faberPoly_def]
    rfl
  have hyX : y = PowerSeries.X * (PowerSeries.C 𝒷            * PowerSeries.map 𝒳           
      (PowerSeries.map (𝒥               (ZMod 2))
        (PowerSeries.expand 24 (by norm_num) (pentagonalSeries ℤ)))) := by
    rw [hy, cSeries_def]
    simp only [map_mul, PowerSeries.map_X]
    ring
  have htail : PowerSeries.coeff d (F * y ^ (d + 1)) = 0 := by
    rw [hyX, mul_pow, mul_left_comm, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  rw [← hcoef, hF, map_add, htail, add_zero, hS, map_sum]
  refine 𝒪                rfl fun j _ => ?_
  rw [hy, mul_pow, ← map_pow, ← map_pow, ← map_pow, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_map, PowerSeries.coeff_map, cPowCoeff_def, mul_comm]
  simp

noncomputable def faberCoeffSeriesModTwo : PowerSeries (PowerSeries (ZMod 2)) :=
  PowerSeries.mk fun d => PowerSeries.mk fun s =>
    if 0 < d ∧ 0 < s then (faberCoeff d s : ZMod 2) else 0

theorem faberCoeffSeriesModTwo_def : faberCoeffSeriesModTwo =
    PowerSeries.mk fun d => PowerSeries.mk fun s =>
      if 0 < d ∧ 0 < s then (faberCoeff d s : ZMod 2) else 0 := (rfl)

noncomputable def negPowSeriesModTwo : PowerSeries (LaurentSeries (ZMod 2)) :=
  PowerSeries.mk fun d => HahnSeries.single (-(d : ℤ)) 1

theorem negPowSeriesModTwo_mul :
    negPowSeriesModTwo * (PowerSeries.C (HahnSeries.single 1 1) - PowerSeries.X) =
      PowerSeries.C (HahnSeries.single 1 1) := by
  ext n
  rcases n with _ | n
  · simp [negPowSeriesModTwo, mul_sub]
  · simp only [negPowSeriesModTwo, mul_sub, map_sub, PowerSeries.coeff_mul_C,
      PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk, PowerSeries.coeff_C,
      HahnSeries.single_mul_single, one_mul, 𝔍               , ↓reduceIte]
    rw [show -(((n + 1 : ℕ) : ℤ)) + 1 = -(n : ℤ) by push_cast; ring, sub_self]

theorem aeval_faberPoly_mSeries_modTwo (d : ℕ) :
    aeval mSeriesModTwo ((faberPoly mSeries d).map (𝒥               (ZMod 2))) =
      HahnSeries.single (-(d : ℤ)) 1 +
        HahnSeries.ofPowerSeries ℤ (ZMod 2) (PowerSeries.coeff d faberCoeffSeriesModTwo) := by
  rw [mSeriesModTwo, ← laurentMap_aeval]
  rcases 𝓐                  d with rfl | hd
  · have h0 : (PowerSeries.mk fun _ : ℕ => (0 : ZMod 2)) = 0 := by ext; simp
    simp [faberCoeffSeriesModTwo_def, h0]
  · ext n
    rw [coeff_laurentMap, coeff_aeval_faberPoly_mSeries hd, HahnSeries.coeff_add,
      HahnSeries.coeff_single, PowerSeries.coeff_coe, faberCoeffSeriesModTwo_def,
      PowerSeries.coeff_mk]
    by_cases h1 : n = -(d : ℤ)
    · simp [h1, hd]
    · by_cases h2 : 0 < n
      · have h3 : n.natAbs = n.toNat := by omega
        simp [h1, h2, h3, hd, show ¬ n < 0 by omega, show 0 < n.toNat by omega]
      · rcases (by omega : n < 0 ∨ n = 0) with h4 | rfl
        · simp [h1, h2, h4]
        · simp

theorem map_aeval_faberGenSeries_mSeries_modTwo :
    PowerSeries.map (𝓳                mSeriesModTwo).toRingHom
      (PowerSeries.map (𝓒                     (𝒥               (ZMod 2)))
        (faberGenSeries mSeries)) =
      negPowSeriesModTwo +
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ (ZMod 2)) faberCoeffSeriesModTwo := by
  ext d : 1
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, ← faberPoly_def, map_add,
    PowerSeries.coeff_map, negPowSeriesModTwo, PowerSeries.coeff_mk]
  exact aeval_faberPoly_mSeries_modTwo d

theorem faberCoeffSeriesModTwo_identity :
    let cq : PowerSeries (PowerSeries (ZMod 2)) :=
      PowerSeries.C (PowerSeries.map (𝒥               (ZMod 2)) cSeries)
    let ct : PowerSeries (PowerSeries (ZMod 2)) :=
      PowerSeries.map PowerSeries.C (PowerSeries.map (𝒥               (ZMod 2)) cSeries)
    let q : PowerSeries (PowerSeries (ZMod 2)) := PowerSeries.C PowerSeries.X
    (q + PowerSeries.X) * (cq + ct) * faberCoeffSeriesModTwo = PowerSeries.X * cq + q * ct := by
  dsimp only
  set ψ : (ZMod 2)[X] →+* LaurentSeries (ZMod 2) :=
    (𝓳                mSeriesModTwo).toRingHom with hψ
  set ι := HahnSeries.ofPowerSeries ℤ (ZMod 2) with hι
  set cBar := PowerSeries.map (𝒥               (ZMod 2)) cSeries with hcBar
  have hct : PowerSeries.map ψ (PowerSeries.map 𝒳            cBar) =
      PowerSeries.map ι (PowerSeries.map PowerSeries.C cBar) := by
    ext n : 1
    simp only [PowerSeries.coeff_map]
    exact congrArg (fun f : ZMod 2 →+* LaurentSeries (ZMod 2) => f (PowerSeries.coeff n cBar))
      (RingHom.ext_zmod (ψ.comp 𝒳           ) (ι.comp PowerSeries.C))
  have hψX : ψ 𝒷            = mSeriesModTwo := 𝕃                  _
  have ha := congrArg (PowerSeries.map ψ) faberGenSeries_mSeries_modTwo
  rw [map_mul, map_aeval_faberGenSeries_mSeries_modTwo, map_add, map_one, map_mul,
    PowerSeries.map_C, hct, hψX] at ha
  have hb : PowerSeries.C mSeriesModTwo * PowerSeries.C (ι cBar) = 1 := by
    rw [← map_mul]
    exact (congrArg PowerSeries.C mSeries_mul_cSeries_modTwo).trans (map_one _)
  have hc := negPowSeriesModTwo_mul
  have h2 := two_eq_zero_of_zmodTwo
    ((PowerSeries.C (R := LaurentSeries (ZMod 2))).comp (HahnSeries.C (R := ZMod 2)))
  apply PowerSeries.map_injective ι HahnSeries.ofPowerSeries_injective
  simp only [map_mul, map_add, PowerSeries.map_X, PowerSeries.map_C]
  rw [hι, HahnSeries.ofPowerSeries_X, ← hι]
  set ct' := PowerSeries.map ι (PowerSeries.map PowerSeries.C cBar)
  set cq' := PowerSeries.C (ι cBar)
  set A := PowerSeries.map ι faberCoeffSeriesModTwo
  set Q : PowerSeries (LaurentSeries (ZMod 2)) := PowerSeries.C (HahnSeries.single 1 1)
  set D := negPowSeriesModTwo
  linear_combination (Q + PowerSeries.X) * (cq' * ha - (D + A) * ct' * hb) - (cq' + ct') * hc -
    (Q * ct' + PowerSeries.X * D * (cq' + ct')) * h2

noncomputable def swapVarsSeries (R : Type*) [CommSemiring R] :
    PowerSeries (PowerSeries R) →+* PowerSeries (PowerSeries R) where
  toFun f := PowerSeries.mk fun i => PowerSeries.mk fun j =>
    PowerSeries.coeff i (PowerSeries.coeff j f)
  map_one' := by
    ext i j
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [hi, hj, PowerSeries.coeff_one]
  map_mul' f g := by
    ext i j
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum]
    exact 𝕴              
  map_zero' := by
    ext i j
    simp
  map_add' f g := by
    ext i j
    simp

theorem coeff_coeff_swapVarsSeries {R : Type*} [CommSemiring R]
    (f : PowerSeries (PowerSeries R)) (i j : ℕ) :
    PowerSeries.coeff j (PowerSeries.coeff i (swapVarsSeries R f)) =
      PowerSeries.coeff i (PowerSeries.coeff j f) := by
  simp [swapVarsSeries]

theorem swapVarsSeries_X {R : Type*} [CommSemiring R] :
    swapVarsSeries R PowerSeries.X = PowerSeries.C PowerSeries.X := by
  ext i j
  rw [coeff_coeff_swapVarsSeries]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hi1 : i = 1 <;> by_cases hj1 : j = 1 <;>
    simp [hi, hj, hi1, hj1, PowerSeries.coeff_X, PowerSeries.coeff_C]

theorem swapVarsSeries_C_X {R : Type*} [CommSemiring R] :
    swapVarsSeries R (PowerSeries.C PowerSeries.X) = PowerSeries.X := by
  ext i j
  rw [coeff_coeff_swapVarsSeries]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hi1 : i = 1 <;> by_cases hj1 : j = 1 <;>
    simp [hi, hj, hi1, hj1, PowerSeries.coeff_X, PowerSeries.coeff_C]

theorem swapVarsSeries_C {R : Type*} [CommSemiring R] (c : PowerSeries R) :
    swapVarsSeries R (PowerSeries.C c) = PowerSeries.map PowerSeries.C c := by
  ext i j
  rw [coeff_coeff_swapVarsSeries, PowerSeries.coeff_C, PowerSeries.coeff_map, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem swapVarsSeries_map_C {R : Type*} [CommSemiring R] (c : PowerSeries R) :
    swapVarsSeries R (PowerSeries.map PowerSeries.C c) = PowerSeries.C c := by
  ext i j
  rw [coeff_coeff_swapVarsSeries, PowerSeries.coeff_C, PowerSeries.coeff_map, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem swapVarsSeries_faberCoeffSeriesModTwo :
    swapVarsSeries (ZMod 2) faberCoeffSeriesModTwo = faberCoeffSeriesModTwo := by
  have h := faberCoeffSeriesModTwo_identity
  dsimp only at h
  set c := PowerSeries.map (𝒥               (ZMod 2)) cSeries with hc
  have hs := congrArg (swapVarsSeries (ZMod 2)) h
  simp only [map_mul, map_add] at hs
  rw [swapVarsSeries_C_X, swapVarsSeries_X, swapVarsSeries_C, swapVarsSeries_map_C] at hs
  have hq : (PowerSeries.C (PowerSeries.X : PowerSeries (ZMod 2)) + PowerSeries.X) ≠ 0 := by
    intro h0
    have h1 := congrArg (PowerSeries.coeff 1) h0
    simp at h1
  have hc0 : PowerSeries.coeff 0 c = 0 := coeff_cSeriesModTwo_zero
  have hc1 : PowerSeries.coeff 1 c = 1 := coeff_cSeriesModTwo_one
  have hcc : (PowerSeries.C c + PowerSeries.map PowerSeries.C c) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f => PowerSeries.coeff 1 (PowerSeries.coeff 0 f)) h0
    have hcm : PowerSeries.constantCoeff (PowerSeries.map PowerSeries.C c) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map, hc0, map_zero]
    simp [hcm, hc1] at h1
  refine mul_left_cancel₀ (mul_ne_zero hq hcc) ?_
  rw [h]
  linear_combination hs

theorem faberCoeff_modTwo_symm {d s : ℕ} (hd : 0 < d) (hs : 0 < s) :
    (faberCoeff d s : ZMod 2) = (faberCoeff s d : ZMod 2) := by
  have h := congrArg (fun f => PowerSeries.coeff s (PowerSeries.coeff d f))
    swapVarsSeries_faberCoeffSeriesModTwo
  simp only [coeff_coeff_swapVarsSeries, faberCoeffSeriesModTwo_def, PowerSeries.coeff_mk,
    hd, hs, and_self, ↓reduceIte] at h
  exact h.symm

end Formalization

end Formalization_Parity_FaberSymmetry

/- Formalization.Parity.Trace -/
section Formalization_Parity_Trace

namespace Formalization

open Polynomial

theorem mapU_aux {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) {d : ℕ}
    (hd : d ≠ 0) (f : LaurentSeries R) :
    laurentMap φ (laurentU d f) = laurentU d (laurentMap φ f) := by
  ext m
  simp [coeff_laurentU hd, coeff_laurentMap]

theorem mapV_aux {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) {d : ℕ}
    (hd : d ≠ 0) (f : LaurentSeries R) :
    laurentMap φ (laurentV d f) = laurentV d (laurentMap φ f) := by
  ext n
  by_cases hn : (d : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hn
    simp [coeff_laurentV_mul hd, coeff_laurentMap]
  · simp [coeff_laurentV_of_not_dvd _ hn, coeff_laurentMap]

theorem laurentModTwo_aeval_faberPoly_aux (f : LaurentSeries ℤ) (d : ℕ) :
    laurentModTwo (aeval f (faberPoly f d)) =
      aeval (laurentModTwo f) (faberPoly (laurentModTwo f) d) := by
  rw [laurentMap_aeval, faberPoly_laurentMap]

theorem laurentModTwo_aeval_faberPoly_mSeries {ℓ : ℕ} (hℓ : ℓ.Prime) (h3 : 3 < ℓ) :
    laurentModTwo (aeval mSeries (faberPoly mSeries ℓ)) =
      laurentModTwo (laurentU ℓ mSeries + laurentV ℓ mSeries) := by
  have h4 : 4 < ℓ := by
    rcases Nat.lt_or_ge 4 ℓ with h | h
    · exact h
    · have h2 := hℓ.eq_one_or_self_of_dvd 2 ⟨2, by omega⟩
      omega
  have hℓ0 : ℓ ≠ 0 := hℓ.ne_zero
  have hodd : ((ℓ : ℕ) : ZMod 2) = 1 :=
    ZMod.natCast_eq_one_iff_odd.mpr (hℓ.odd_of_ne_two (by omega))
  have key := congrArg laurentModTwo (aeval_faberPoly_hSeries hℓ h4)
  rw [laurentModTwo_aeval_faberPoly_aux, laurentModTwo_hSeries,
    ← laurentModTwo_aeval_faberPoly_aux]
    at key
  rw [key, map_add, map_add, map_mul, map_natCast, mapU_aux _ hℓ0,
    mapV_aux _ hℓ0, mapU_aux _ hℓ0, mapV_aux _ hℓ0,
    laurentModTwo_hSeries]
  have : ((ℓ : ℕ) : LaurentSeries (ZMod 2)) = 1 := by
    rw [← map_natCast (HahnSeries.C (Γ := ℤ) (R := ZMod 2)), hodd, map_one]
  rw [this, one_mul, add_comm]

theorem faberCoeff_modTwo_eq_partitionCount {ℓ s : ℕ} (hℓ : ℓ.Prime) (h3 : 3 < ℓ) (hs : 0 < s)
    (h23 : ℓ * s % 24 = 23) (hdvd : ¬ ℓ ∣ s) :
    (faberCoeff ℓ s : ZMod 2) = (partitionCount ((ℓ * s + 1) / 24) : ZMod 2) := by
  
  have _hs : 0 < (s : ℤ) := by exact_mod_cast hs
  have hℓ0 : ℓ ≠ 0 := hℓ.ne_zero
  have key := congrArg (fun f => HahnSeries.coeff f (s : ℤ))
    (laurentModTwo_aeval_faberPoly_mSeries hℓ h3)
  simp only [coeff_laurentMap, HahnSeries.coeff_add, coeff_laurentU hℓ0] at key
  rw [faberCoeff_def]
  have hV : (laurentV ℓ mSeries).coeff (s : ℤ) = 0 :=
    coeff_laurentV_of_not_dvd _ (by exact_mod_cast hdvd)
  have hU : (ℓ : ℤ) * (s : ℤ) = 24 * (((ℓ * s + 1) / 24 : ℕ) : ℤ) - 1 := by
    push_cast
    omega
  rw [hV, hU, coeff_mSeries] at key
  simpa using key

end Formalization

end Formalization_Parity_Trace

/- Formalization.Parity.Congruences -/
section Formalization_Parity_Congruences

namespace Formalization

open scoped Classical in
noncomputable def squareIndicator (a d s : ℕ) : ZMod 2 :=
  if ∃ u : ℕ, 𝒲           u 6 ∧ d + s = a * u ^ 2 then 1 else 0

open scoped Classical in
theorem squareIndicator_def (a d s : ℕ) : squareIndicator a d s =
    if ∃ u : ℕ, 𝒲           u 6 ∧ d + s = a * u ^ 2 then 1 else 0 := (rfl)

def partitionTermSum (a d s : ℕ) : ℕ :=
  ∑ u ∈ admissibleU a s, partitionCount ((d * (s - a * u ^ 2) + 1) / 24)

theorem partitionTermSum_def (a d s : ℕ) : partitionTermSum a d s =
    ∑ u ∈ admissibleU a s, partitionCount ((d * (s - a * u ^ 2) + 1) / 24) := (rfl)

open Polynomial

open HahnSeries (ofPowerSeries)

open scoped Classical in
noncomputable def sqIndSeries (a : ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun m => if ∃ u : ℕ, 𝒲           u 6 ∧ a * u ^ 2 = m then 1 else 0

theorem sqIndSeries_eq (k : ℕ) :
    PowerSeries.map (𝒥               (ZMod 2)) (cSeries ^ (2 ^ k)) = sqIndSeries (2 ^ k) :=
  map_cSeries_pow_two_pow_modTwo k

theorem coeff_sqIndSeries_eq_sum {a s k : ℕ} (ha : 0 < a) (hk : k < s) :
    PowerSeries.coeff k (sqIndSeries a) =
      ∑ u ∈ admissibleU a s, if a * u ^ 2 = k then (1 : ZMod 2) else 0 := by
  rw [sqIndSeries, PowerSeries.coeff_mk]
  split_ifs with h
  · obtain ⟨u, hu, rfl⟩ := h
    rw [𝔇                    u]
    · simp
    · intro v _ hvu
      rw [if_neg]
      intro hv
      exact hvu (Nat.pow_left_injective two_ne_zero (𝔣                         ha hv))
    · intro hu'
      exact absurd ((mem_admissibleU ha).2 ⟨hu, hk⟩) hu'
  · symm
    apply 𝓏                 
    intro u hu
    rw [if_neg]
    intro he
    exact h ⟨u, ((mem_admissibleU ha).1 hu).1, he⟩

theorem coeff_sqIndSeries_mul {a : ℕ} (ha : 0 < a) {g : PowerSeries (ZMod 2)}
    (hg : PowerSeries.coeff 0 g = 0) (s : ℕ) :
    PowerSeries.coeff s (sqIndSeries a * g) =
      ∑ u ∈ admissibleU a s, PowerSeries.coeff (s - a * u ^ 2) g := by
  rw [PowerSeries.coeff_mul, Ņ                                            
    (fun i j => PowerSeries.coeff i (sqIndSeries a) * PowerSeries.coeff j g),
    Finset.sum_range_succ, 𝕨           , hg, mul_zero, add_zero]
  rw [𝒪                rfl fun k hk => by
    rw [coeff_sqIndSeries_eq_sum ha (𝒯.1                hk)]]
  simp_rw [𝔚             , ite_mul, one_mul, zero_mul]
  rw [𝕴              ]
  refine 𝒪                rfl fun u hu => ?_
  rw [ć                , if_pos (𝒯.2                ((mem_admissibleU ha).1 hu).2)]

theorem coeff_sqIndSeries_add (a d s : ℕ) :
    PowerSeries.coeff (s + d) (sqIndSeries a) = squareIndicator a d s := by
  rw [sqIndSeries, PowerSeries.coeff_mk, squareIndicator]
  by_cases h : ∃ u : ℕ, 𝒲           u 6 ∧ d + s = a * u ^ 2
  · rw [if_pos h, if_pos]
    obtain ⟨u, hu, he⟩ := h
    exact ⟨u, hu, by omega⟩
  · rw [if_neg h, if_neg]
    rintro ⟨u, hu, he⟩
    exact h ⟨u, hu, by omega⟩

theorem laurentModTwo_ofPowerSeries (f : PowerSeries ℤ) :
    laurentModTwo (HahnSeries.ofPowerSeries ℤ ℤ f) =
      (ofPowerSeries ℤ (ZMod 2)) (PowerSeries.map (𝒥               (ZMod 2)) f) := by
  ext n
  rw [coeff_laurentMap, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs <;> simp

theorem mBar_mul_cBar : (laurentModTwo mSeries)
    * (ofPowerSeries ℤ (ZMod 2)) (cSeries.map (𝒥               (ZMod 2))) = 1 := by
  have h := congrArg laurentModTwo mSeries_mul_cSeries
  rwa [map_mul, map_one, laurentModTwo_ofPowerSeries] at h

theorem cBar_pow_mul_mBar_pow_of_le {a j : ℕ} (hj : j ≤ a) :
    ((ofPowerSeries ℤ (ZMod 2)) (cSeries.map (𝒥               (ZMod 2)))) ^ a
        * (laurentModTwo mSeries) ^ j
            = ((ofPowerSeries ℤ (ZMod 2)) (cSeries.map (𝒥               (ZMod 2)))) ^ (a - j) := by
  obtain ⟨t, rfl⟩ := 𝖍                       hj
  rw [𝖎                      , pow_add,
      mul_comm (((ofPowerSeries ℤ (ZMod 2)) (cSeries.map (𝒥               (ZMod 2)))) ^ j),
          mul_assoc, ← mul_pow,
    mul_comm ((ofPowerSeries ℤ (ZMod 2)) (cSeries.map (𝒥               (ZMod 2)))), mBar_mul_cBar,
        one_pow, mul_one]

theorem cBar_pow_mul_mBar_pow_of_ge {a j : ℕ} (hj : a ≤ j) :
    ((ofPowerSeries ℤ (ZMod 2)) (cSeries.map (𝒥               (ZMod 2)))) ^ a
        * (laurentModTwo mSeries) ^ j = (laurentModTwo mSeries) ^ (j - a) := by
  obtain ⟨t, rfl⟩ := 𝖍                       hj
  rw [𝖎                      , pow_add, ← mul_assoc, ← mul_pow,
      mul_comm ((ofPowerSeries ℤ (ZMod 2)) (cSeries.map (𝒥               (ZMod 2)))), mBar_mul_cBar,
    one_pow, one_mul]

theorem coeff_algebraMap_mul (c : ZMod 2) (f : LaurentSeries (ZMod 2)) (n : ℤ) :
    (algebraMap (ZMod 2) (LaurentSeries (ZMod 2)) c * f).coeff n = c * f.coeff n := by
  rcases (show c = 0 ∨ c = 1 by revert c; decide) with rfl | rfl
  · rw [map_zero, zero_mul, zero_mul, HahnSeries.coeff_zero]
  · rw [map_one, one_mul, one_mul]

theorem coeff_zero_cBar : PowerSeries.coeff 0 (cSeries.map (𝒥               (ZMod 2))) = 0 := by
  have h := cPowCoeff_of_lt (j := 1) (n := 0) one_pos
  rw [cPowCoeff_def, pow_one] at h
  rw [PowerSeries.coeff_map, h, map_zero]

theorem coeff_zero_cBar_pow {m : ℕ} (hm : m ≠ 0) :
    PowerSeries.coeff 0 ((cSeries.map (𝒥               (ZMod 2))) ^ m) = 0 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_cBar, zero_pow hm]

theorem coeff_ofPowerSeries_zero (x : PowerSeries (ZMod 2)) :
    ((ofPowerSeries ℤ (ZMod 2)) x).coeff 0 = PowerSeries.coeff 0 x := by
  simpa using LaurentSeries.coeff_coe_powerSeries x 0

theorem eq_zero_of_coeff_aeval_mBar {Q : (ZMod 2)[X]} (h0 : Q.coeff 0 = 0)
    (hneg : ∀ n : ℤ, n < 0 → (aeval (laurentModTwo mSeries) Q).coeff n = 0) : Q = 0 := by
  by_contra hQ
  have hk : Q.natDegree ≠ 0 := by
    intro hk
    apply hQ
    rw [ŀ                                    hk, h0, map_zero]
  have hf : aeval (laurentModTwo mSeries) Q
      = (ofPowerSeries ℤ (ZMod 2)) (nonnegPart (aeval (laurentModTwo mSeries) Q)) := by
    ext n
    rw [PowerSeries.coeff_coe]
    split_ifs with hn
    · exact hneg n hn
    · rw [coeff_nonnegPart]
      congr 1
      omega
  have hsum : ((ofPowerSeries ℤ (ZMod 2)) (cSeries.map (𝒥               (ZMod 2)))) ^ Q.natDegree
      * aeval (laurentModTwo mSeries) Q =
      ∑ j ∈ 𝒞            (Q.natDegree + 1),
        algebraMap (ZMod 2) (LaurentSeries (ZMod 2)) (Q.coeff j)
            * ((ofPowerSeries ℤ (ZMod 2)) (cSeries.map (𝒥               (ZMod 2)))) ^ (Q.natDegree
                - j) := by
    conv_lhs => arg 2; rw [Q.as_sum_range_C_mul_X_pow]
    rw [map_sum, 𝓋             ]
    refine 𝒪                rfl fun j hj => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, mul_left_comm,
      cBar_pow_mul_mBar_pow_of_le (𝔘.1               (𝒯.1                hj))]
  have h0' := congrArg (fun g => HahnSeries.coeff g (0 : ℤ)) hsum
  rw [hf, ← map_pow, ← map_mul, coeff_ofPowerSeries_zero, HahnSeries.coeff_sum,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_cBar_pow hk, zero_mul,
    𝔇                    Q.natDegree] at h0'
  · rw [coeff_algebraMap_mul, ← map_pow, coeff_ofPowerSeries_zero, 𝕨           , pow_zero,
      PowerSeries.coeff_one, if_pos rfl, mul_one] at h0'
    exact hQ (𝕕.1                               h0'.symm)
  · intro j hj hjk
    have hj' := 𝔘.1               (𝒯.1                hj)
    rw [coeff_algebraMap_mul, ← map_pow, coeff_ofPowerSeries_zero,
      coeff_zero_cBar_pow (by omega), mul_zero]
  · intro h
    exact absurd (Finset.self_mem_range_succ _) h

noncomputable def faberModTwo (k : ℕ) : LaurentSeries (ZMod 2) :=
  laurentModTwo (aeval mSeries (faberPoly mSeries k))

theorem faberModTwo_eq_aeval (k : ℕ) :
    faberModTwo k
        = aeval (laurentModTwo mSeries) ((faberPoly mSeries k).map (𝒥               (ZMod 2))) :=
  laurentMap_aeval _ _ _

theorem faberModTwo_eq_sum (k : ℕ) :
    faberModTwo k = ∑ j ∈ 𝒞            (k + 1),
      algebraMap (ZMod 2) (LaurentSeries (ZMod 2)) ((cPowCoeff j k : ℤ) : ZMod 2)
          * (laurentModTwo mSeries) ^ j := by
  rw [faberModTwo_eq_aeval, faberPoly_mSeries_map_modTwo, map_sum]
  refine 𝒪                rfl fun j _ => ?_
  rw [map_mul, aeval_C, map_pow, aeval_X]

theorem coeff_faberModTwo_natCast (k s : ℕ) :
    (faberModTwo k).coeff (s : ℤ) = (faberCoeff k s : ZMod 2) := by
  rw [faberModTwo, coeff_laurentMap, faberCoeff_def]
  rfl

theorem coeff_faberModTwo_of_neg {k : ℕ} (hk : 0 < k) {n : ℤ} (hn : n < 0) :
    (faberModTwo k).coeff n = if n = -(k : ℤ) then 1 else 0 := by
  rw [faberModTwo, coeff_laurentMap, coeff_aeval_faberPoly_mSeries hk,
    if_neg (c := 0 < n) (by omega)]
  by_cases h : n = -(k : ℤ)
  · rw [if_pos h, if_pos h, map_one]
  · rw [if_neg h, if_neg h, map_zero]

noncomputable def bSeries (k : ℕ) : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun s => if 0 < s then (faberCoeff k s : ZMod 2) else 0

theorem faberCoeff_zero {k : ℕ} (hk : 0 < k) : faberCoeff k 0 = 0 := by
  rw [faberCoeff_def, coeff_aeval_faberPoly_mSeries hk, if_neg (by omega),
    if_neg (by simp)]

theorem faberModTwo_decomp {k : ℕ} (hk : 0 < k) :
    faberModTwo k = HahnSeries.single (-(k : ℤ)) 1 + (ofPowerSeries ℤ (ZMod 2)) (bSeries k) := by
  ext n
  rw [HahnSeries.coeff_add, HahnSeries.coeff_single, PowerSeries.coeff_coe]
  rcases lt_or_ge n 0 with hn | hn
  · rw [coeff_faberModTwo_of_neg hk hn, if_pos hn, add_zero]
    split_ifs <;> rfl
  · obtain ⟨m, rfl⟩ := 𝓼                       hn
    rw [coeff_faberModTwo_natCast, if_neg (by omega), if_neg (by omega), zero_add,
      Int.natAbs_natCast, bSeries, PowerSeries.coeff_mk]
    rcases 𝓐                  m with rfl | hm
    · rw [faberCoeff_zero hk, if_neg (lt_irrefl 0), 𝖇            ]
    · rw [if_pos hm]

theorem coeff_zero_faberPoly_map {k : ℕ} (hk : 0 < k) :
    ((faberPoly mSeries k).map (𝒥               (ZMod 2))).coeff 0 = 0 := by
  rw [faberPoly_mSeries_map_modTwo, 𝔑                         ]
  simp only [𝕛                           ]
  rw [ć                , if_pos (by simp), cPowCoeff_def, pow_zero, PowerSeries.coeff_one,
    if_neg hk.ne', 𝖇            ]

theorem sqIndSeries_mul_faberModTwo {a d : ℕ} (ha : 0 < a) (had : a < d)
    (hGa : PowerSeries.map (𝒥               (ZMod 2)) (cSeries ^ a) = sqIndSeries a) :
    (ofPowerSeries ℤ (ZMod 2)) (sqIndSeries a) * faberModTwo d =
      ∑ j ∈ 𝒞            (a + 1), algebraMap (ZMod 2) (LaurentSeries (ZMod 2))
          ((cPowCoeff j d : ℤ) : ZMod 2)
              * ((ofPowerSeries ℤ (ZMod 2)) (cSeries.map (𝒥               (ZMod 2)))) ^ (a - j) +
        ∑ u ∈ admissibleU a d, faberModTwo (d - a * u ^ 2) := by
  have hGa' : (ofPowerSeries ℤ (ZMod 2)) (sqIndSeries a)
      = ((ofPowerSeries ℤ (ZMod 2)) (cSeries.map (𝒥               (ZMod 2)))) ^ a := by rw [← hGa,
          map_pow, map_pow]
  set S1 := ∑ j ∈ 𝒞            (a + 1), algebraMap (ZMod 2) (LaurentSeries (ZMod 2))
          ((cPowCoeff j d : ℤ) : ZMod 2)
              * ((ofPowerSeries ℤ (ZMod 2)) (cSeries.map (𝒥               (ZMod 2)))) ^ (a
                  - j) with hS1
  set Q : (ZMod 2)[X] := ∑ j ∈ (𝒞            (d + 1)).filter (fun j => ¬ j ≤ a),
      𝒳            ((cPowCoeff j d : ℤ) : ZMod 2) * 𝒷            ^ (j - a) -
    ∑ u ∈ admissibleU a d, (faberPoly mSeries (d - a * u ^ 2)).map (𝒥               (ZMod 2))
    with hQdef
  have hsplit : (ofPowerSeries ℤ (ZMod 2)) (sqIndSeries a) * faberModTwo d = S1 +
      aeval (laurentModTwo mSeries) (∑ j ∈ (𝒞            (d + 1)).filter (fun j => ¬ j ≤ a),
        𝒳            ((cPowCoeff j d : ℤ) : ZMod 2) * 𝒷            ^ (j - a)) := by
    rw [hGa', faberModTwo_eq_sum, 𝓋             ,
      ← 𝓊                                    (𝒞            (d + 1)) (fun j => j ≤ a)]
    congr 1
    · have hr : (𝒞            (d + 1)).filter (fun j => j ≤ a) = 𝒞            (a + 1) := by
        ext j
        simp only [𝒬                , 𝒯               ]
        omega
      rw [hr]
      refine 𝒪                rfl fun j hj => ?_
      rw [mul_left_comm, cBar_pow_mul_mBar_pow_of_le
        (𝔘.1               (𝒯.1                hj))]
    · rw [map_sum]
      refine 𝒪                rfl fun j hj => ?_
      have hj' := (𝒬.1                 hj).2
      rw [map_mul, aeval_C, map_pow, aeval_X, mul_left_comm,
        cBar_pow_mul_mBar_pow_of_ge (by omega)]
  have hQ : aeval (laurentModTwo mSeries) Q = (ofPowerSeries ℤ (ZMod 2)) (sqIndSeries a)
      * faberModTwo d - S1 -
      ∑ u ∈ admissibleU a d, faberModTwo (d - a * u ^ 2) := by
    rw [hsplit, hQdef, map_sub, map_sum (aeval (laurentModTwo mSeries)) _ (admissibleU a d)]
    simp only [← faberModTwo_eq_aeval]
    ring
  have hQ0 : Q.coeff 0 = 0 := by
    rw [hQdef, ł                   , 𝔑                         , 𝔑                         ,
      𝓏                 , 𝓏                 , sub_zero]
    · intro u hu
      have := ((mem_admissibleU ha).1 hu).2
      exact coeff_zero_faberPoly_map (by omega)
    · intro j hj
      have hj' := (𝒬.1                 hj).2
      rw [𝕛                           , if_neg (by omega)]
  have hneg : ∀ n : ℤ, n < 0 → (aeval (laurentModTwo mSeries) Q).coeff n = 0 := by
    intro n hn
    rw [hQ, HahnSeries.coeff_sub, HahnSeries.coeff_sub, hS1, HahnSeries.coeff_sum,
      HahnSeries.coeff_sum, 𝓏                  (s := 𝒞            (a + 1)), sub_zero,
      faberModTwo_decomp (by omega), mul_add, HahnSeries.coeff_add, HahnSeries.coeff_mul_single,
      ← map_mul, PowerSeries.coeff_coe _ n, if_pos hn, add_zero, mul_one, sub_neg_eq_add,
      PowerSeries.coeff_coe, sub_eq_zero]
    · split_ifs with hnd
      · symm
        refine 𝓏                  fun u hu => ?_
        have := ((mem_admissibleU ha).1 hu).2
        rw [coeff_faberModTwo_of_neg (by omega) hn, if_neg (by omega)]
      · have hm : ((n + d).natAbs : ℤ) = n + d := Int.natAbs_of_nonneg (by omega)
        rw [coeff_sqIndSeries_eq_sum ha (by omega : (n + d).natAbs < d)]
        refine 𝒪                rfl fun u hu => ?_
        have := ((mem_admissibleU ha).1 hu).2
        rw [coeff_faberModTwo_of_neg (by omega) hn]
        by_cases h : a * u ^ 2 = (n + d).natAbs
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
    · intro j _
      rw [coeff_algebraMap_mul, ← map_pow, PowerSeries.coeff_coe, if_pos hn, mul_zero]
  have hQz := eq_zero_of_coeff_aeval_mBar hQ0 hneg
  rw [hQz, map_zero] at hQ
  linear_combination -hQ

theorem coeff_identity {a d s : ℕ} (ha : 0 < a) (had : a < d)
    (hGa : PowerSeries.map (𝒥               (ZMod 2)) (cSeries ^ a) = sqIndSeries a) :
    squareIndicator a d s + ∑ u ∈ admissibleU a s, (faberCoeff d (s - a * u ^ 2) : ZMod 2) =
      ∑ j ∈ 𝒞            (a + 1),
          ((cPowCoeff j d : ℤ) : ZMod 2) * ((cPowCoeff (a - j) s : ℤ) : ZMod 2) +
        ∑ u ∈ admissibleU a d, (faberCoeff (d - a * u ^ 2) s : ZMod 2) := by
  have h := congrArg (fun g => HahnSeries.coeff g (s : ℤ))
    (sqIndSeries_mul_faberModTwo ha had hGa)
  rw [faberModTwo_decomp (by omega), mul_add, HahnSeries.coeff_add, HahnSeries.coeff_mul_single,
    ← map_mul, mul_one, sub_neg_eq_add, show (s : ℤ) + d = ((s + d : ℕ) : ℤ) by push_cast; rfl,
    LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
    coeff_sqIndSeries_add, coeff_sqIndSeries_mul ha (by simp [bSeries]), HahnSeries.coeff_add,
    HahnSeries.coeff_sum, HahnSeries.coeff_sum] at h
  have e1 : ∑ u ∈ admissibleU a s, PowerSeries.coeff (s - a * u ^ 2) (bSeries d) =
      ∑ u ∈ admissibleU a s, (faberCoeff d (s - a * u ^ 2) : ZMod 2) := by
    refine 𝒪                rfl fun u hu => ?_
    have := ((mem_admissibleU ha).1 hu).2
    rw [bSeries, PowerSeries.coeff_mk, if_pos (by omega)]
  have e2 : ∑ j ∈ 𝒞            (a + 1), (algebraMap (ZMod 2) (LaurentSeries (ZMod 2))
      ((cPowCoeff j d : ℤ) : ZMod 2)
          * ((ofPowerSeries ℤ (ZMod 2)) (cSeries.map (𝒥               (ZMod 2)))) ^ (a
              - j)).coeff (s : ℤ) =
      ∑ j ∈ 𝒞            (a + 1),
        ((cPowCoeff j d : ℤ) : ZMod 2) * ((cPowCoeff (a - j) s : ℤ) : ZMod 2) := by
    refine 𝒪                rfl fun j _ => ?_
    rw [coeff_algebraMap_mul, ← map_pow, LaurentSeries.coeff_coe_powerSeries, ← map_pow,
      PowerSeries.coeff_map, ← cPowCoeff_def]
    rfl
  have e3 : ∑ u ∈ admissibleU a d, (faberModTwo (d - a * u ^ 2)).coeff (s : ℤ) =
      ∑ u ∈ admissibleU a d, (faberCoeff (d - a * u ^ 2) s : ZMod 2) :=
    𝒪                rfl fun u _ => coeff_faberModTwo_natCast _ _
  rw [e1, e2, e3] at h
  exact h

theorem sq_mod_twentyFour {u : ℕ} (hu : 𝒲           u 6) : u ^ 2 % 24 = 1 := by
  have hg : Nat.gcd u 6 = 1 := hu
  have h2 : ¬ 2 ∣ u := fun h => by
    have := ĵ           h (by norm_num : 2 ∣ 6)
    rw [hg] at this
    omega
  have h3 : ¬ 3 ∣ u := fun h => by
    have := ĵ           h (by norm_num : 3 ∣ 6)
    rw [hg] at this
    omega
  obtain ⟨r, hr, hr2, hr3, hru⟩ : ∃ r, r < 24 ∧ r % 2 = 1 ∧ r % 3 ≠ 0 ∧ u % 24 = r :=
    ⟨u % 24, by omega, by omega, by omega, rfl⟩
  rw [Nat.pow_mod, hru]
  interval_cases r <;> omega

theorem not_dvd_of_lt_two_mul {p x : ℕ} (hx0 : 0 < x) (hx : x < 2 * p)
    (hne : x % 24 ≠ p % 24) : ¬ p ∣ x := by
  rintro ⟨k, rfl⟩
  have hk : k < 2 := by nlinarith
  interval_cases k <;> omega

theorem partitionTermSum_modTwo_aux {a d s : ℕ} (ha : 0 < a)
    (hGa : PowerSeries.map (𝒥               (ZMod 2)) (cSeries ^ a) = sqIndSeries a)
    (hd : d.Prime) (hs : s.Prime) (hd3 : 3 < d) (hs3 : 3 < s) (had : a < d)
    (h1 : ∀ u ∈ admissibleU a s, d * (s - a * u ^ 2) % 24 = 23 ∧ ¬ d ∣ s - a * u ^ 2)
    (h2 : ∀ u ∈ admissibleU a d, s * (d - a * u ^ 2) % 24 = 23 ∧ ¬ s ∣ d - a * u ^ 2) :
    ((partitionTermSum a d s + partitionTermSum a s d : ℕ) : ZMod 2) =
      ∑ j ∈ 𝒞            (a + 1),
          ((cPowCoeff j d : ℤ) : ZMod 2) * ((cPowCoeff (a - j) s : ℤ) : ZMod 2) +
        squareIndicator a d s := by
  have hid := coeff_identity (s := s) ha had hGa
  have e1 : ((partitionTermSum a d s : ℕ) : ZMod 2) =
      ∑ u ∈ admissibleU a s, (faberCoeff d (s - a * u ^ 2) : ZMod 2) := by
    rw [partitionTermSum_def, 𝕪           ]
    refine 𝒪                rfl fun u hu => ?_
    have := ((mem_admissibleU ha).1 hu).2
    rw [faberCoeff_modTwo_eq_partitionCount hd hd3 (by omega) (h1 u hu).1 (h1 u hu).2]
  have e2 : ((partitionTermSum a s d : ℕ) : ZMod 2) =
      ∑ u ∈ admissibleU a d, (faberCoeff (d - a * u ^ 2) s : ZMod 2) := by
    rw [partitionTermSum_def, 𝕪           ]
    refine 𝒪                rfl fun u hu => ?_
    have := ((mem_admissibleU ha).1 hu).2
    rw [faberCoeff_modTwo_symm (by omega) hs.pos,
      faberCoeff_modTwo_eq_partitionCount hs hs3 (by omega) (h2 u hu).1 (h2 u hu).2]
  rw [𝕫           , e1, e2]
  have key : ∀ x y e g : ZMod 2, g + x = e + y → x + y = e + g := by decide
  exact key _ _ _ _ hid

theorem real_bounds {Y : ℝ} (hY : 5 < Y) {d s : ℕ} (hdY : Y ≤ d ∧ (d : ℝ) ≤ 2 * Y)
    (hsY : Y ≤ s ∧ (s : ℝ) ≤ 2 * Y) : 5 < d ∧ 5 < s ∧ s ≤ 2 * d ∧ d ≤ 2 * s := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast hY.trans_le hdY.1
  · exact_mod_cast hY.trans_le hsY.1
  · have : (s : ℝ) ≤ 2 * d := by linarith
    exact_mod_cast this
  · have : (d : ℝ) ≤ 2 * s := by linarith
    exact_mod_cast this

theorem admissibleU_eq_of {a s : ℕ} (ha : 0 < a) (b : ℕ) (hb : s ≤ a * b ^ 2) {T : Finset ℕ}
    (h : ∀ u, u < b → ((𝒲           u 6 ∧ a * u ^ 2 < s) ↔ u ∈ T))
    (hT : ∀ u ∈ T, u < b) : admissibleU a s = T := by
  ext u
  rw [mem_admissibleU ha]
  by_cases hu : u < b
  · exact h u hu
  · constructor
    · rintro ⟨-, h2⟩
      exfalso
      have : b ^ 2 ≤ u ^ 2 := Nat.pow_le_pow_left (not_lt.1 hu) 2
      have : a * b ^ 2 ≤ a * u ^ 2 := 𝕘                   a this
      omega
    · intro h'
      exact absurd (hT u h') hu

theorem sqIndSeries_four :
    PowerSeries.map (𝒥               (ZMod 2)) (cSeries ^ 4) = sqIndSeries 4 := sqIndSeries_eq 2

theorem sqIndSeries_sixteen :
    PowerSeries.map (𝒥               (ZMod 2)) (cSeries ^ 16) = sqIndSeries 16 :=
  sqIndSeries_eq 4

theorem partitionTermSum_four_modTwo {Y : ℝ} (hY : 5 < Y) {d s : ℕ} (hd : d.Prime)
    (hs : s.Prime) (hdY : Y ≤ d ∧ (d : ℝ) ≤ 2 * Y) (hsY : Y ≤ s ∧ (s : ℝ) ≤ 2 * Y)
    (hd5 : d % 24 = 5) (hs23 : s % 24 = 23) :
    ((partitionTermSum 4 d s + partitionTermSum 4 s d : ℕ) : ZMod 2) = squareIndicator 4 d s := by
  obtain ⟨hd6, hs6, hsd, hds⟩ := real_bounds hY hdY hsY
  rw [partitionTermSum_modTwo_aux (by norm_num) sqIndSeries_four hd hs (by omega) (by omega)
    (by omega), 𝓏                 , zero_add]
  · intro j hj
    have hj' := 𝒯.1                hj
    rw [cPowCoeff_eq_zero_of_not_modEq (by unfold ķ        ; omega), 𝖇            , zero_mul]
  · intro u hu
    obtain ⟨hu6, hus⟩ := (mem_admissibleU (by norm_num)).1 hu
    have ht := sq_mod_twentyFour hu6
    have hx : (s - 4 * u ^ 2) % 24 = 19 := by omega
    refine ⟨?_, not_dvd_of_lt_two_mul (by omega) (by omega) (by omega)⟩
    rw [ı          , hd5, hx]
  · intro u hu
    obtain ⟨hu6, hud⟩ := (mem_admissibleU (by norm_num)).1 hu
    have ht := sq_mod_twentyFour hu6
    have hx : (d - 4 * u ^ 2) % 24 = 1 := by omega
    refine ⟨?_, not_dvd_of_lt_two_mul (by omega) (by omega) (by omega)⟩
    rw [ı          , hs23, hx]

end Formalization

end Formalization_Parity_Congruences

/- Formalization.Analytic.PrimePairs -/
section Formalization_Analytic_PrimePairs

namespace Formalization

open Filter Topology

def HasPartitionTermOfParity (r a d s : ℕ) : Prop :=
  (∃ u ∈ admissibleU a s, partitionCount ((d * (s - a * u ^ 2) + 1) / 24) % 2 = r) ∨
    (∃ u ∈ admissibleU a d, partitionCount ((s * (d - a * u ^ 2) + 1) / 24) % 2 = r)

theorem hasPartitionTermOfParity_iff (r a d s : ℕ) : HasPartitionTermOfParity r a d s ↔
    ((∃ u ∈ admissibleU a s, partitionCount ((d * (s - a * u ^ 2) + 1) / 24) % 2 = r) ∨
      (∃ u ∈ admissibleU a d, partitionCount ((s * (d - a * u ^ 2) + 1) / 24) % 2 = r)) :=
  Iff.rfl

open scoped Classical in
noncomputable def evenPrimePairs (Y : ℝ) : Finset (ℕ × ℕ) :=
  (primesIcc Y ×ˢ primesIcc Y).filter fun ds =>
    ds.1 % 24 = 5 ∧ ds.2 % 24 = 23 ∧ HasPartitionTermOfParity 0 4 ds.1 ds.2

open scoped Classical in
theorem evenPrimePairs_def (Y : ℝ) : evenPrimePairs Y =
    (primesIcc Y ×ˢ primesIcc Y).filter fun ds =>
      ds.1 % 24 = 5 ∧ ds.2 % 24 = 23 ∧ HasPartitionTermOfParity 0 4 ds.1 ds.2 := (rfl)

theorem natCast_sum_modTwo_of_odd {A : Finset ℕ} {f : ℕ → ℕ} (h : ∀ u ∈ A, f u % 2 = 1) :
    ((∑ u ∈ A, f u : ℕ) : ZMod 2) = A.card := by
  rw [Finset.card_eq_sum_ones, 𝕪           , 𝕪           ]
  refine 𝒪                rfl fun u hu => ?_
  rw [← 𝕲               , h u hu]

theorem div_mul_div_of_eq_zero {a b z : ℝ} (h : b = 0 → a = 0) :
    a / b * (b / z) = a / z := by
  by_cases hb : b = 0
  · simp [hb, h hb]
  · rw [div_mul_div_comm, mul_comm a b, mul_div_mul_left _ _ hb]

theorem le_floor_two_mul_of_mem_primesIcc {Y : ℝ} (hY : 0 ≤ Y) {t : ℕ}
    (ht : t ∈ primesIcc Y) : ⌈Y⌉₊ ≤ t ∧ t ≤ ⌊2 * Y⌋₊ := by
  obtain ⟨-, h1, h2⟩ := (mem_primesIcc hY).1 ht
  exact ⟨Ă.2           h1, 𝔂            h2⟩

open scoped Classical in
noncomputable def sumSqPairs (a : ℕ) (Y : ℝ) : Finset (ℕ × ℕ) :=
  (primesIcc Y ×ˢ primesIcc Y).filter fun ds =>
    ∃ u : ℕ, 𝒲           u 6 ∧ ds.1 + ds.2 = a * u ^ 2

open scoped Classical in
theorem sumSqPairs_def (a : ℕ) (Y : ℝ) : sumSqPairs a Y =
    (primesIcc Y ×ˢ primesIcc Y).filter fun ds =>
      ∃ u : ℕ, 𝒲           u 6 ∧ ds.1 + ds.2 = a * u ^ 2 := (rfl)

theorem card_sumSqPairs_le {a : ℕ} (ha : 1 ≤ a) {Y : ℝ} (hY : 1 ≤ Y) :
    ((sumSqPairs a Y).card : ℝ) ≤ 9 * (Y * 𝒜         Y) := by
  classical
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  set N := ⌊2 * Y⌋₊ with hN
  have hsub : sumSqPairs a Y ⊆
      (𝒞            (N + 1) ×ˢ 𝒞            (𝓮        (2 * N) + 1)).image
        fun du : ℕ × ℕ => (du.1, a * du.2 ^ 2 - du.1) := by
    intro ds hds
    rw [sumSqPairs_def, 𝒬                , 𝓗                 ] at hds
    obtain ⟨⟨hd, hs⟩, u, -, hu⟩ := hds
    have hd' := (le_floor_two_mul_of_mem_primesIcc hY0 hd).2
    have hs' := (le_floor_two_mul_of_mem_primesIcc hY0 hs).2
    have hua : u ^ 2 ≤ a * u ^ 2 := 𝖕                      _ ha
    refine 𝓫.2                ⟨(ds.1, u), 𝓗.2                  ⟨𝒯.2                (by omega),
      𝒯.2                (𝕭                 (Nat.le_sqrt'.2 (show u ^ 2 ≤ 2 * N by omega)))⟩, ?_⟩
    ext
    · rfl
    · simp only
      omega
  have h1 := (𝓛                   hsub).trans
    (𝕊.trans                    (𝔓                   _ _).le)
  rw [𝓱                , 𝓱                ] at h1
  have h2 : ((sumSqPairs a Y).card : ℝ) ≤ ((N : ℝ) + 1) * ((𝓮        (2 * N) : ℝ) + 1) := by
    exact_mod_cast h1
  have hN' : (N : ℝ) ≤ 2 * Y := 𝓶            (by linarith)
  have hsq : (𝓮        (2 * N) : ℝ) ≤ 2 * 𝒜         Y := by
    calc (𝓮        (2 * N) : ℝ) ≤ 𝒜         ((2 * N : ℕ) : ℝ) := 𝔟                         
      _ ≤ 𝒜         (2 ^ 2 * Y) := 𝒽                 (by push_cast; linarith)
      _ = 2 * 𝒜         Y := by rw [𝔦             (by norm_num), ĥ            (by norm_num)]
  have hsY : 1 ≤ 𝒜         Y := by
    rw [show (1 : ℝ) = 𝒜         1 by simp]
    exact 𝒽                 hY
  calc _ ≤ _ := h2
    _ ≤ (3 * Y) * (3 * 𝒜         Y) :=
        mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
    _ = _ := by ring

theorem tendsto_card_sumSqPairs {a : ℕ} (ha : 1 ≤ a) :
    Tendsto (fun Y : ℝ => ((sumSqPairs a Y).card : ℝ) / (Y / 𝒢        Y) ^ 2) atTop
      (𝓝 0) := by
  have hg : Tendsto (fun Y : ℝ =>
      36 * (𝒢        (𝒜         Y) ^ 2 / (1 * 𝒜         Y + 0))) atTop (𝓝 0) := by
    have := ((𝕏                                      1 0 2 one_ne_zero).comp
      𝔮                      ).const_mul 36
    rw [mul_zero] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
    (Eventually.of_forall fun Y => by positivity) ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with Y hY
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  have hl : 0 < 𝒢        Y := 𝓀            hY
  have hs : 0 < 𝒜         Y := 𝓢.2             (by linarith)
  rw [div_le_iff₀ (by positivity)]
  refine (card_sumSqPairs_le ha hY.le).trans (le_of_eq ?_)
  rw [ġ             hY0]
  have hYs : Y = 𝒜         Y * 𝒜         Y := (𝓰                  hY0).symm
  field_simp
  linear_combination (-36 : ℝ) * hYs

noncomputable def psiClass (r i : ℕ) (Y : ℝ) : Finset ℕ :=
  (primesIccMod Y r).filter fun t => psiParity t = i

theorem mem_psiClass {r i : ℕ} {Y : ℝ} {t : ℕ} :
    t ∈ psiClass r i Y ↔ t ∈ primesIcc Y ∧ t % 24 = r ∧ psiParity t = i := by
  rw [psiClass, 𝒬                , primesIccMod_def, 𝒬                , and_assoc]

theorem hasPartitionTermOfParity_zero_four {Y : ℝ} (hY : 5 < Y) {d s : ℕ}
    (hd : d ∈ primesIcc Y) (hs : s ∈ primesIcc Y) (hd5 : d % 24 = 5) (hs23 : s % 24 = 23)
    (hψ : psiParity d + psiParity s = 1)
    (hno : ¬ ∃ u : ℕ, 𝒲           u 6 ∧ d + s = 4 * u ^ 2) :
    HasPartitionTermOfParity 0 4 d s := by
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  obtain ⟨hdp, hd1, hd2⟩ := (mem_primesIcc hY0).1 hd
  obtain ⟨hsp, hs1, hs2⟩ := (mem_primesIcc hY0).1 hs
  by_contra h
  rw [hasPartitionTermOfParity_iff, not_or] at h
  push Not at h
  have key := partitionTermSum_four_modTwo hY hdp hsp ⟨hd1, hd2⟩ ⟨hs1, hs2⟩ hd5 hs23
  rw [show squareIndicator 4 d s = 0 by simp [squareIndicator_def, hno], 𝕫           ,
    partitionTermSum_def, partitionTermSum_def,
    natCast_sum_modTwo_of_odd (fun u hu => by have := h.1 u hu; omega),
    natCast_sum_modTwo_of_odd (fun u hu => by have := h.2 u hu; omega),
    ← 𝕲                (admissibleU 4 s).card, ← 𝕲                (admissibleU 4 d).card,
    ← psiParity_def, ← psiParity_def, ← 𝕫           , add_comm, hψ] at key
  exact absurd key (by decide)

theorem card_evenPrimePairs :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop,
      c * (Y ^ 2 / 𝒢        Y ^ 2) ≤ (evenPrimePairs Y).card := by
  classical
  have hlim : ∀ r i : ℕ, ∀ l : ℝ, r < 24 → 𝒲           r 24 →
      Tendsto (fun Y : ℝ => (((primesIccMod Y r).filter fun t => psiParity t = i).card : ℝ) /
        (primesIccMod Y r).card) atTop (𝓝 l) →
      Tendsto (fun Y : ℝ => ((psiClass r i Y).card : ℝ) / (Y / 𝒢        Y)) atTop
        (𝓝 (l * (1 / 8))) := by
    intro r i l hr hcop h
    refine (h.mul (tendsto_card_primesIccMod hr hcop)).congr'
      (Eventually.of_forall fun Y => ?_)
    refine div_mul_div_of_eq_zero fun h0 => ?_
    have : ((psiClass r i Y).card : ℝ) ≤ (primesIccMod Y r).card := by
      exact_mod_cast 𝓛                   (𝕆                    _ _)
    exact le_antisymm (h0 ▸ this) (𝒸               _)
  have h50 := hlim 5 0 _ (by norm_num) (by norm_num)
    (tendsto_card_psiParity_eq_zero (by norm_num) (by norm_num))
  have h51 := hlim 5 1 _ (by norm_num) (by norm_num)
    (tendsto_card_psiParity_eq_one (by norm_num) (by norm_num))
  have h230 := hlim 23 0 _ (by norm_num) (by norm_num)
    (tendsto_card_psiParity_eq_zero (by norm_num) (by norm_num))
  have h231 := hlim 23 1 _ (by norm_num) (by norm_num)
    (tendsto_card_psiParity_eq_one (by norm_num) (by norm_num))
  have hmain := ((h50.mul h231).add (h51.mul h230)).sub
    (tendsto_card_sumSqPairs (a := 4) (by norm_num))
  refine ⟨1 / 288, by norm_num, ?_⟩
  filter_upwards [hmain.eventually (eventually_gt_nhds (by norm_num :
      (1 : ℝ) / 288 <
        1 / 3 * (1 / 8) * (2 / 3 * (1 / 8)) + 2 / 3 * (1 / 8) * (1 / 3 * (1 / 8)) - 0)),
    eventually_gt_atTop (5 : ℝ)] with Y hlt hY
  have hsub : psiClass 5 0 Y ×ˢ psiClass 23 1 Y ∪ psiClass 5 1 Y ×ˢ psiClass 23 0 Y ⊆
      evenPrimePairs Y ∪ sumSqPairs 4 Y := by
    have aux : ∀ i j : ℕ, i + j = 1 → ∀ ds ∈ psiClass 5 i Y ×ˢ psiClass 23 j Y,
        ds ∈ evenPrimePairs Y ∪ sumSqPairs 4 Y := by
      intro i j hij ds h
      rw [𝓗                 , mem_psiClass, mem_psiClass] at h
      obtain ⟨⟨hd, hd5, hdi⟩, ⟨hs, hs23, hsj⟩⟩ := h
      by_cases hno : ∃ u : ℕ, 𝒲           u 6 ∧ ds.1 + ds.2 = 4 * u ^ 2
      · exact Finset.mem_union_right _
          (by rw [sumSqPairs_def, 𝒬                , 𝓗                 ]; exact ⟨⟨hd, hs⟩, hno⟩)
      · refine Finset.mem_union_left _ ?_
        rw [evenPrimePairs_def, 𝒬                , 𝓗                 ]
        exact ⟨⟨hd, hs⟩, hd5, hs23,
          hasPartitionTermOfParity_zero_four hY hd hs hd5 hs23 (by rw [hdi, hsj, hij]) hno⟩
    intro ds hds
    rcases Finset.mem_union.1 hds with h | h
    · exact aux 0 1 rfl ds h
    · exact aux 1 0 rfl ds h
  have hdisj : Disjoint (psiClass 5 0 Y ×ˢ psiClass 23 1 Y)
      (psiClass 5 1 Y ×ˢ psiClass 23 0 Y) := by
    rw [Finset.disjoint_left]
    intro ds h1 h2
    rw [𝓗                 , mem_psiClass] at h1 h2
    omega
  have hcard := (𝓛                   hsub).trans (Finset.card_union_le _ _)
  rw [𝕱                             hdisj, 𝔓                  , 𝔓                  ] at hcard
  have hcardR : ((psiClass 5 0 Y).card : ℝ) * (psiClass 23 1 Y).card +
      (psiClass 5 1 Y).card * (psiClass 23 0 Y).card ≤
      (evenPrimePairs Y).card + (sumSqPairs 4 Y).card := by
    exact_mod_cast hcard
  have hL : 0 < Y / 𝒢        Y := div_pos (by linarith) (𝓀            (by linarith))
  have heq : ((psiClass 5 0 Y).card : ℝ) / (Y / 𝒢        Y) *
      (((psiClass 23 1 Y).card : ℝ) / (Y / 𝒢        Y)) +
      ((psiClass 5 1 Y).card : ℝ) / (Y / 𝒢        Y) *
      (((psiClass 23 0 Y).card : ℝ) / (Y / 𝒢        Y)) -
      ((sumSqPairs 4 Y).card : ℝ) / (Y / 𝒢        Y) ^ 2 =
      (((psiClass 5 0 Y).card : ℝ) * (psiClass 23 1 Y).card +
        (psiClass 5 1 Y).card * (psiClass 23 0 Y).card - (sumSqPairs 4 Y).card) /
        (Y / 𝒢        Y) ^ 2 := by
    field_simp
  rw [heq, lt_div_iff₀ (by positivity)] at hlt
  rw [← div_pow]
  linarith

end Formalization

end Formalization_Analytic_PrimePairs

/- Formalization.Main -/
section Formalization_Main

namespace Formalization

open Filter Topology

noncomputable def wSet (r : ℕ) (X : ℝ) : Finset ℕ :=
  (𝒞            (⌊X⌋₊ + 1)).filter fun n => partitionCount n % 2 = r

noncomputable def aSet (r : ℕ) (Y : ℝ) (ℓ : ℕ) : Finset ℕ :=
  (𝓩          1 ⌊2 * Y⌋₊).filter fun b => (ℓ * b + 1) / 24 ∈ wSet r (Y ^ 2)

open scoped Classical in
noncomputable def cSet (r : ℕ) (Y : ℝ) (ℓ : ℕ) : Finset ℕ :=
  (𝒞            (⌊2 * Y⌋₊ + 1)).filter fun p => p.Prime ∧ p * 1 ≤ ⌊2 * Y⌋₊ ∧
    ∃ a ∈ aSet r Y ℓ, ∃ m : ℤ, ((p * 1 : ℕ) : ℤ) = a + m ^ 2

theorem aSet_subset (r : ℕ) (Y : ℝ) (ℓ : ℕ) :
    aSet r Y ℓ ⊆ 𝓩          1 ⌊2 * Y⌋₊ :=
  𝕆                    _ _

theorem mainBound_mem_cSet {r a k : ℕ} (hak : a = k ^ 2) (ha : 0 < a) {Y : ℝ}
    (hY : 1 ≤ Y) {ℓ ℓ' : ℕ} (hℓ : ℓ ∈ primesIcc Y) (hℓ' : ℓ' ∈ primesIcc Y) {u : ℕ}
    (hu : u ∈ admissibleU a ℓ') (hpar : partitionCount ((ℓ * (ℓ' - a * u ^ 2) + 1) / 24) % 2 = r) :
    ℓ' ∈ cSet r Y ℓ := by
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  obtain ⟨-, -, hℓ2⟩ := (mem_primesIcc hY0).1 hℓ
  obtain ⟨hℓ'p, -, hℓ'2⟩ := (mem_primesIcc hY0).1 hℓ'
  obtain ⟨-, hlt⟩ := (mem_admissibleU ha).1 hu
  have hℓ'f : ℓ' ≤ ⌊2 * Y⌋₊ := 𝔂            hℓ'2
  have hb2 : ((ℓ' - a * u ^ 2 : ℕ) : ℝ) ≤ 2 * Y :=
    le_trans (by exact_mod_cast Nat.sub_le ℓ' (a * u ^ 2)) hℓ'2
  have hn : (ℓ * (ℓ' - a * u ^ 2) + 1) / 24 ≤ ⌊Y ^ 2⌋₊ := by
    apply 𝔂           
    refine (ğ              ).trans ?_
    push_cast
    have h0 : (0 : ℝ) ≤ ((ℓ' - a * u ^ 2 : ℕ) : ℝ) := 𝒸               _
    have h1 : (ℓ : ℝ) * ((ℓ' - a * u ^ 2 : ℕ) : ℝ) ≤ 2 * Y * (2 * Y) :=
      mul_le_mul hℓ2 hb2 h0 (by linarith)
    rw [div_le_iff₀ (by norm_num)]
    nlinarith
  unfold cSet
  simp only [𝒬                , 𝒯               , mul_one]
  refine ⟨by omega, hℓ'p, hℓ'f, ℓ' - a * u ^ 2, ?_, (k * u : ℕ), ?_⟩
  · unfold aSet wSet
    simp only [𝒬                , 𝕁             , 𝒯               ]
    exact ⟨⟨by omega, by omega⟩, by omega, hpar⟩
  · subst hak
    have : k ^ 2 * u ^ 2 ≤ ℓ' := hlt.le
    push_cast [𝔷            this]
    ring

theorem mainBound_card_le_sum_card_cSet {r a k ρ : ℕ} (hak : a = k ^ 2) (ha : 0 < a)
    (hρ : ρ ≠ 5) {Y : ℝ} (hY : 1 ≤ Y) (G : Finset (ℕ × ℕ))
    (hG : ∀ x ∈ G, x.1 ∈ primesIcc Y ∧ x.2 ∈ primesIcc Y ∧ x.1 % 24 = 5 ∧ x.2 % 24 = ρ ∧
      HasPartitionTermOfParity r a x.1 x.2) :
    G.card ≤ ∑ ℓ ∈ primesIcc Y, (cSet r Y ℓ).card := by
  classical
  let f : ℕ × ℕ → ℕ × ℕ := fun x =>
    if ∃ u ∈ admissibleU a x.2, partitionCount ((x.1 * (x.2 - a * u ^ 2) + 1) / 24) % 2 = r
    then x else x.swap
  calc G.card ≤ ((primesIcc Y).biUnion fun ℓ =>
        (cSet r Y ℓ).image fun t => (ℓ, t)).card := by
        refine 𝕵                            f ?_ ?_
        · intro x hx
          obtain ⟨h1, h2, -, -, hpt⟩ := hG x hx
          simp only [Finset.coe_biUnion, Finset.coe_image, Set.mem_iUnion, Set.mem_image,
            𝓻             ]
          by_cases hc : ∃ u ∈ admissibleU a x.2,
              partitionCount ((x.1 * (x.2 - a * u ^ 2) + 1) / 24) % 2 = r
          · obtain ⟨u, hu, hp⟩ := hc
            refine ⟨x.1, h1, x.2,
              mainBound_mem_cSet hak ha hY h1 h2 hu hp, ?_⟩
            show (x.1, x.2) = f x
            dsimp only [f]
            split_ifs with hh
            · rfl
            · exact absurd ⟨u, hu, hp⟩ hh
          · have hc' := hpt
            rw [hasPartitionTermOfParity_iff] at hc'
            obtain ⟨u, hu, hp⟩ := hc'.resolve_left hc
            refine ⟨x.2, h2, x.1,
              mainBound_mem_cSet hak ha hY h2 h1 hu hp, ?_⟩
            show (x.2, x.1) = f x
            simp only [f, hc, ite_false]
            rfl
        · intro x hx y hy hxy
          obtain ⟨-, -, hx5, hxρ, -⟩ := hG x hx
          obtain ⟨-, -, hy5, hyρ, -⟩ := hG y hy
          simp only [f] at hxy
          split_ifs at hxy with h1 h2 h2
          · exact hxy
          · exact absurd (congrArg Prod.fst hxy) (by simp; omega)
          · exact absurd (congrArg Prod.fst hxy) (by simp; omega)
          · exact Prod.swap_injective hxy
    _ ≤ ∑ ℓ ∈ primesIcc Y, ((cSet r Y ℓ).image fun t => (ℓ, t)).card :=
        Finset.card_biUnion_le
    _ ≤ _ := 𝓚                 fun ℓ _ => 𝕊                   

theorem mainBound_card_le_two_of_prime_dvd {S : Finset ℕ} {N : ℕ} {Y : ℝ} (hY : 0 ≤ Y)
    (hS : ∀ p ∈ S, p.Prime ∧ Y ≤ p ∧ p ∣ N) (hN : 0 < N) (hNY : (N : ℝ) < Y ^ 3) :
    S.card ≤ 2 := by
  by_contra h
  obtain ⟨p, hp, q, hq, t, ht, hpq, hpt, hqt⟩ := (Finset.two_lt_card (s := S)).1 (by omega)
  obtain ⟨pp, pY, pN⟩ := hS p hp
  obtain ⟨qp, qY, qN⟩ := hS q hq
  obtain ⟨tp, tY, tN⟩ := hS t ht
  have hdvd : p * q * t ∣ N :=
    𝕌                                
      (Ķ                    ((𝕠                  pp tp).2 hpt) ((𝕠                  qp tp).2 hqt))
      (𝕌                                 ((𝕠                  pp qp).2 hpq) pN qN) tN
  have h1 : ((p * q * t : ℕ) : ℝ) ≤ N := by exact_mod_cast 𝖆             hN hdvd
  have h2 : Y ^ 3 ≤ ((p * q * t : ℕ) : ℝ) := by
    push_cast
    calc Y ^ 3 = Y * Y * Y := by ring
      _ ≤ _ := by gcongr
  linarith

theorem mainBound_sum_card_aSet_le (r : ℕ) {Y : ℝ} (hY : 4 < Y) :
    ∑ ℓ ∈ primesIcc Y, (aSet r Y ℓ).card ≤ 48 * (wSet r (Y ^ 2)).card := by
  classical
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  have hY0' : (0 : ℝ) < Y := by linarith
  rw [← Finset.card_sigma]
  set Q := (primesIcc Y).sigma (aSet r Y)
  set T := Q.image fun x => x.1 * x.2
  have hQ : ∀ x ∈ Q, x.1.Prime ∧ Y ≤ x.1 ∧ (x.1 : ℝ) ≤ 2 * Y ∧ 1 ≤ x.2 ∧
      (x.2 : ℝ) ≤ 2 * Y ∧ (x.1 * x.2 + 1) / 24 ∈ wSet r (Y ^ 2) := by
    intro x hx
    rw [ċ               ] at hx
    obtain ⟨h1, h2⟩ := hx
    obtain ⟨hp, hl, hu⟩ := (mem_primesIcc hY0).1 h1
    unfold aSet at h2
    simp only [𝒬                , 𝕁             ] at h2
    refine ⟨hp, hl, hu, h2.1.1, ?_, h2.2⟩
    exact (ă.2           h2.1.2).trans (𝓶            (by linarith))
  have h1 : Q.card ≤ 2 * T.card := by
    refine Finset.card_le_mul_card_image Q 2 fun N hN => ?_
    obtain ⟨x, hx, rfl⟩ := 𝓫.1                hN
    obtain ⟨hp, hl, hu, hb1, hb2, -⟩ := hQ x hx
    have hpos : 0 < x.1 * x.2 := İ           hp.pos hb1
    have hlt : ((x.1 * x.2 : ℕ) : ℝ) < Y ^ 3 := by
      push_cast
      calc (x.1 : ℝ) * x.2 ≤ 2 * Y * (2 * Y) := mul_le_mul hu hb2 (by positivity) (by linarith)
        _ < Y ^ 3 := by nlinarith [mul_pos (mul_pos hY0' hY0') (sub_pos.2 hY)]
    calc (Q.filter fun y => y.1 * y.2 = x.1 * x.2).card
        ≤ ((primesIcc Y).filter fun p => p ∣ x.1 * x.2).card := by
          refine 𝕵                            (fun y => y.1) ?_ ?_
          · intro y hy
            simp only [Ĉ                , 𝔨                ] at hy ⊢
            refine ⟨(ċ.1                hy.1).1, ?_⟩
            rw [← hy.2]
            exact dvd_mul_right _ _
          · intro y hy z hz hyz
            simp only [Ĉ                , 𝔨                ] at hy hz hyz
            obtain ⟨y1, y2⟩ := y
            obtain ⟨z1, z2⟩ := z
            simp only at hyz
            subst hyz
            have hy1 : 0 < y1 := (hQ _ hy.1).1.pos
            have : y2 = z2 := 𝔣                         hy1 (hy.2.trans hz.2.symm)
            subst this
            rfl
      _ ≤ 2 := by
          refine mainBound_card_le_two_of_prime_dvd hY0 (fun p hp => ?_) hpos hlt
          rw [𝒬                ] at hp
          obtain ⟨hp1, -, -⟩ := (mem_primesIcc hY0).1 hp.1
          exact ⟨hp1, ((mem_primesIcc hY0).1 hp.1).2.1, hp.2⟩
  have h2 : T.card ≤ 24 * (wSet r (Y ^ 2)).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun N => (N + 1) / 24) ?_ 24 ?_
    · intro N hN
      obtain ⟨x, hx, rfl⟩ := 𝓫.1                hN
      exact (hQ x hx).2.2.2.2.2
    · intro n _
      calc (T.filter fun N => (N + 1) / 24 = n).card
          ≤ (𝖙          (24 * n - 1) (24 * n + 23)).card :=
            𝓛                   fun N hN => by
              rw [𝒬                ] at hN
              rw [ē             ]
              omega
        _ ≤ 24 := by rw [Nat.card_Ico]; omega
  omega

theorem mainBound_card_cSet_le (r : ℕ) (Y : ℝ) (ℓ : ℕ) :
    (cSet r Y ℓ).card ≤ (aSet r Y ℓ).card * (𝓮        ⌊2 * Y⌋₊ + 1) := by
  classical
  calc (cSet r Y ℓ).card
      ≤ ((aSet r Y ℓ ×ˢ 𝒞            (𝓮        ⌊2 * Y⌋₊ + 1)).image
          fun x => x.1 + x.2 ^ 2).card := by
        refine 𝓛                   fun t ht => ?_
        unfold cSet at ht
        simp only [𝒬                , 𝒯               , mul_one] at ht
        obtain ⟨-, -, htf, b, hb, m, hm⟩ := ht
        have hm' : (t : ℤ) = b + (m.natAbs : ℤ) ^ 2 := by rw [Ĩ            ]; exact hm
        have ht' : t = b + m.natAbs ^ 2 := by exact_mod_cast hm'
        refine 𝓫.2                ⟨(b, m.natAbs), ?_, ht'.symm⟩
        rw [𝓗                 , 𝒯               ]
        refine ⟨hb, 𝕭                 (Ĳ.2           ?_)⟩
        nlinarith
    _ ≤ _ := 𝕊.trans                    (by rw [𝔓                  , 𝓱                ])

def mainBound_PairData (r a ρ : ℕ) (G : ℝ → Finset (ℕ × ℕ)) : Prop :=
  ∀ Y, ∀ x ∈ G Y, x.1 ∈ primesIcc Y ∧ x.2 ∈ primesIcc Y ∧ x.1 % 24 = 5 ∧ x.2 % 24 = ρ ∧
    HasPartitionTermOfParity r a x.1 x.2

theorem mainBound_rpow_quarter_sq {Y : ℝ} (hY : 0 ≤ Y) :
    ((2 * Y) ^ (1 / 4 : ℝ)) ^ 2 = 𝒜         (2 * Y) ∧ 𝒜         (2 * Y) ≤ 2 * 𝒜         Y := by
  constructor
  · rw [𝓇                , ← 𝔀                , ← 𝓑             (by positivity)]
    norm_num
  · calc 𝒜         (2 * Y) ≤ 𝒜         ((2 * 𝒜         Y) ^ 2) := by
          apply 𝒽                
          rw [mul_pow, 𝓠            hY]
          linarith
      _ = 2 * 𝒜         Y := ĥ            (by positivity)

theorem mainBound_weak_Y {r a k ρ : ℕ} (hak : a = k ^ 2) (ha : 0 < a) (hρ : ρ ≠ 5)
    {G : ℝ → Finset (ℕ × ℕ)} (hG : mainBound_PairData r a ρ G)
    (hcard : ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop, c * (Y ^ 2 / 𝒢        Y ^ 2) ≤ (G Y).card) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop, c * 𝒜         Y ^ 3 ≤
      ((wSet r (Y ^ 2)).card : ℝ) * 𝒢        Y ^ 2 := by
  classical
  obtain ⟨c₁, hc₁, hev⟩ := hcard
  refine ⟨c₁ / 144, by positivity, ?_⟩
  filter_upwards [hev, eventually_ge_atTop 5] with Y hY hY5
  have hY0 : (0 : ℝ) ≤ Y := by linarith
  set s := 𝒜         Y with hsdef
  have hss : s ^ 2 = Y := 𝓠            hY0
  have hs1 : 1 ≤ s := by
    rw [hsdef]; exact 𝔭.2                (by linarith)
  set w := ((wSet r (Y ^ 2)).card : ℝ) with hwdef
  set L := 𝒢        Y with hLdef
  have hL : 0 < L := 𝓀            (by linarith)
  have hG3 : ((G Y).card : ℝ) ≤ ∑ ℓ ∈ primesIcc Y, ((cSet r Y ℓ).card : ℝ) := by
    exact_mod_cast mainBound_card_le_sum_card_cSet hak ha hρ (by linarith) (G Y) (hG Y)
  have hsq : ((𝓮        ⌊2 * Y⌋₊ + 1 : ℕ) : ℝ) ≤ 3 * s := by
    push_cast
    have h1 : (𝓮        ⌊2 * Y⌋₊ : ℝ) ≤ 𝒜         (2 * Y) :=
      𝔟.trans                          (𝒽                 (𝓶            (by linarith)))
    have h2 := (mainBound_rpow_quarter_sq hY0).2
    linarith
  have hC : ∑ ℓ ∈ primesIcc Y, ((cSet r Y ℓ).card : ℝ) ≤
      ∑ ℓ ∈ primesIcc Y, ((aSet r Y ℓ).card : ℝ) * (3 * s) := by
    refine 𝓚                 fun ℓ _ => ?_
    calc ((cSet r Y ℓ).card : ℝ)
        ≤ (((aSet r Y ℓ).card * (𝓮        ⌊2 * Y⌋₊ + 1) : ℕ) : ℝ) := by
          exact_mod_cast mainBound_card_cSet_le r Y ℓ
      _ ≤ _ := by rw [Ĭ           ]; gcongr
  have h3 : ∑ ℓ ∈ primesIcc Y, ((aSet r Y ℓ).card : ℝ) ≤ 48 * w := by
    rw [hwdef]
    exact_mod_cast mainBound_sum_card_aSet_le r (by linarith : (4 : ℝ) < Y)
  have hg : ((G Y).card : ℝ) ≤ 144 * s * w := by
    rw [← 𝔚             ] at hC
    nlinarith
  have h1 : c₁ * s ^ 4 ≤ ((G Y).card : ℝ) * L ^ 2 := by
    have hL2 : 0 < L ^ 2 := by positivity
    have := hY
    rw [mul_div_assoc', div_le_iff₀ hL2] at this
    calc c₁ * s ^ 4 = c₁ * Y ^ 2 := by rw [← hss]; ring
      _ ≤ _ := this
  have key : c₁ / 144 * s ^ 3 * s ≤ w * L ^ 2 * s := by
    have : ((G Y).card : ℝ) * L ^ 2 ≤ 144 * s * w * L ^ 2 := by gcongr
    nlinarith
  exact le_of_mul_le_mul_right key (by linarith)

theorem mainBound_sqrt_sqrt_pow_three {X : ℝ} (hX : 0 ≤ X) :
    𝒜         (𝒜         X) ^ 3 = X ^ (3 / 4 : ℝ) := by
  rw [𝓇                , 𝓇                , ← 𝓑             hX, ← 𝔀                ,
    ← 𝓑             hX]
  norm_num

theorem mainBound_one_lt_log {X : ℝ} (hX : 16 ≤ X) : 1 < 𝒢        X := by
  rw [𝖌                      (by linarith)]
  have := Real.exp_one_lt_three
  linarith

theorem mainBound_weak_X {r : ℕ} (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ Y : ℝ in atTop,
      c * 𝒜         Y ^ 3 ≤ ((wSet r (Y ^ 2)).card : ℝ) * 𝒢        Y ^ 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      c * (X ^ (3 / 4 : ℝ) / 𝒢        X ^ 2) ≤ ((wSet r X).card : ℝ) := by
  obtain ⟨c, hc, hev⟩ := h
  refine ⟨4 * c, by positivity, ?_⟩
  filter_upwards [𝔮.eventually                       hev, eventually_ge_atTop 16] with X hX hX16
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hlog := mainBound_one_lt_log hX16
  rw [𝓠            hX0, mainBound_sqrt_sqrt_pow_three hX0, ġ             hX0] at hX
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

open scoped Classical in
theorem mainBound_evenPairData : mainBound_PairData 0 4 23 evenPrimePairs := by
  intro Y x hx
  rw [evenPrimePairs_def, 𝒬                , 𝓗                 ] at hx
  exact ⟨hx.1.1, hx.1.2, hx.2⟩

theorem wSet_zero (X : ℝ) :
    (wSet 0 X).card = evenPartitionCount X := by
  rw [evenPartitionCount_def, wSet]
  congr 1
  exact 𝓵                   fun n _ => Nat.even_iff.symm

end Formalization

end Formalization_Main

/- Count and asymptotic conversions for the even partition bound. -/

namespace PartitionParityR3Helpers

open Filter Asymptotics

theorem evenCount_eq_finset {X : ℝ} (hX : 0 ≤ X) :
    {n : ℕ | (n : ℝ) ≤ X ∧ Even (Nat.partitionNumber n)}.ncard =
      ((𝒞            (⌊X⌋₊ + 1)).filter (fun n => Even (Nat.partitionNumber n))).card := by
  let s := (𝒞            (⌊X⌋₊ + 1)).filter (fun n => Even (Nat.partitionNumber n))
  have hs : {n : ℕ | (n : ℝ) ≤ X ∧ Even (Nat.partitionNumber n)} = (s : Set ℕ) := by
    ext n
    simp only [s, 𝔨                , 𝓻             , 𝒬                , 𝒯               ,
      𝔘              , 𝓷                hX]
  rw [hs, Set.ncard_coe_finset]

theorem rpow_five_eighths_isBigO_wangWeak :
    (fun X : ℝ => X ^ (5 / 8 : ℝ)) =O[atTop]
      (fun X : ℝ => X ^ (3 / 4 : ℝ) / 𝒢        X ^ 2) := by
  have hlog := (isLittleO_log_rpow_atTop (r := 1 / 16) (by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  refine IsBigO.of_bound 1 ?_
  filter_upwards [hlog, eventually_gt_atTop (1 : ℝ)] with X hlogX hX
  have hXp : 0 < X := zero_lt_one.trans hX
  have hLp := 𝓀            hX
  have hlogle : 𝒢        X ≤ X ^ (1 / 16 : ℝ) := by
    simpa only [𝒰                   hLp.le,
      𝒰                   (𝓥                hXp.le _), one_mul] using hlogX
  have hlogsq : 𝒢        X ^ 2 ≤ X ^ (1 / 8 : ℝ) := calc
    𝒢        X ^ 2 ≤ (X ^ (1 / 16 : ℝ)) ^ 2 := by gcongr
    _ = X ^ (1 / 8 : ℝ) := by
      rw [← 𝔀                , ← 𝓑             hXp.le]
      norm_num
  have h₁ : 0 ≤ X ^ (5 / 8 : ℝ) := 𝓥                hXp.le _
  have h₂ : 0 ≤ X ^ (3 / 4 : ℝ) / 𝒢        X ^ 2 := by positivity
  change ‖X ^ (5 / 8 : ℝ)‖ ≤ 1 * ‖X ^ (3 / 4 : ℝ) / 𝒢        X ^ 2‖
  rw [𝒰                   h₁, 𝒰                   h₂, one_mul, le_div_iff₀ (by positivity)]
  calc
    X ^ (5 / 8 : ℝ) * 𝒢        X ^ 2 ≤ X ^ (5 / 8 : ℝ) * X ^ (1 / 8 : ℝ) :=
      mul_le_mul_of_nonneg_left hlogsq h₁
    _ = X ^ (3 / 4 : ℝ) := by rw [← 𝓍             hXp]; norm_num

theorem target_of_eventual_lower_bound {F : ℝ → ℝ}
    (hF : ∀ᶠ X : ℝ in atTop, 0 ≤ F X)
    (h : ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      c * F X ≤ (((𝒞            (⌊X⌋₊ + 1)).filter
        (fun n => Even (Nat.partitionNumber n))).card : ℝ)) :
    F =O[atTop] (fun X : ℝ =>
      ({n : ℕ | (n : ℝ) ≤ X ∧ Even (Nat.partitionNumber n)}.ncard : ℝ)) := by
  obtain ⟨c, hc, h⟩ := h
  refine IsBigO.of_bound c⁻¹ ?_
  filter_upwards [hF, h, eventually_ge_atTop (0 : ℝ)] with X hFX hX hX₀
  rw [𝒰                   hFX, 𝒰                   (𝒸               _), evenCount_eq_finset hX₀,
    inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
  exact hX

end PartitionParityR3Helpers

open Filter Asymptotics in
theorem OMA.solution : OMA.R_PartitionParity_bellaiche_nicolas_even_R3.H1 := by
  have h := Formalization.mainBound_weak_X
    (Formalization.mainBound_weak_Y (k := 2) (by decide) (by decide) (by decide)
      Formalization.mainBound_evenPairData Formalization.card_evenPrimePairs)
  refine PartitionParityR3Helpers.rpow_five_eighths_isBigO_wangWeak.trans
    (PartitionParityR3Helpers.target_of_eventual_lower_bound ?_ ?_)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with X hX
    positivity
  · obtain ⟨c, hc, h⟩ := h
    refine ⟨c, hc, ?_⟩
    filter_upwards [h] with X hX
    have he : Formalization.evenPartitionCount X =
        ((𝒞            (⌊X⌋₊ + 1)).filter (fun n => Even (Nat.partitionNumber n))).card := by
      unfold Formalization.evenPartitionCount
      exact congrArg Finset.card (𝓵                   fun _ _ => Iff.rfl)
    rw [← he, ← Formalization.wSet_zero]
    exact hX
