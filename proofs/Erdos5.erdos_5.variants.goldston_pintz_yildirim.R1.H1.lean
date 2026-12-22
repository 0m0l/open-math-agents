import OMAReductions.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R1
import Mathlib
open ArithmeticFunction renaming vonMangoldt → 𝓫,moebius_eq_zero_of_not_squarefree → 𝔔,moebius → 𝔛,zeta_apply → Đ,vonMangoldt_le_log → đ,vonMangoldt_apply_prime → Ē,moebius_apply_prime → ē,isMultiplicative_moebius → Ĕ,abs_moebius_le_one → ĕ,LSeries_zeta_eq_riemannZeta → Ė
open Complex renaming exp → 𝒦,norm_real → 𝒰,norm_cpow_eq_rpow_re_of_pos → 𝒲,cpow_def_of_ne_zero → 𝓇,ofReal_natCast → 𝓍,exp_add → 𝓘,ofReal_re → 𝓦,re_le_norm → 𝓪,continuous_ofReal → 𝓰,norm_natCast → 𝓲,natCast_log → 𝓸,norm_exp → 𝓺,ofReal_im → 𝓾,neg_re → 𝔃,ofReal_div → 𝔍,mul_re → 𝔖,abs_im_le_norm → 𝔗,re → 𝔥,ofReal_one → 𝔧,cpow_add → 𝔲,log → 𝕆,re_sum → 𝕊,normSq_apply → 𝕍,ofReal_sub → 𝕗,cpow_one → 𝕡,sq_norm → 𝕧,exp_sum → 𝕨,neg_im → 𝕮,ofReal_sum → 𝖎,ofReal_mul → 𝖏,real_smul → 𝖖,ofRealCLM → 𝖗,cpow_neg → 𝖞,one_re → Ĳ,one_cpow → ĳ,ofReal_zero → Ĵ,ofReal_pow → ĵ,ofReal_neg → Ķ,ofReal_inv → ķ,ofReal_cpow → ĸ,ofRealHom → Ĺ,norm_ofNat → ĺ,norm_mul → Ļ,exp_zero → ļ,exp_neg → Ľ,exp_log → ľ,add_re → Ŀ
open Filter.Tendsto renaming comp → 𝕱
open Finset renaming mem_filter → 𝒢,univ → 𝒬,Icc → 𝒱,sum_le_sum → 𝒴,mem_range → 𝒵,range → 𝒶,Ioc → 𝒻,sum_congr → 𝒾,mem_image → 𝒿,mem_insert_of_mem → 𝓀,mul_sum → 𝓁,mem_Icc → 𝓃,prod_insert → 𝓅,prod_le_prod → 𝓈,mem_univ → 𝓉,sum_const → 𝓊,card_image_of_injective → 𝓋,mem_insert_self → 𝓎,card_univ → 𝓏,mem_powersetCard → 𝓒,mem_coe → 𝓓,sum_nonneg → 𝓗,induction_on → 𝓜,card_le_card_of_injOn → 𝓨,sum_sub_distrib → 𝓩,abs_sum_le_sum_abs → 𝓱,prod_const → 𝓳,dvd_prod_of_mem → 𝓻,sum_filter → 𝓿,prod_congr → 𝔀,card_range → 𝔁,card_le_card → 𝔈,mem_product → 𝔏,prod_mul_distrib → 𝔑,mem_Ico → 𝔚,prod_dvd_prod_of_subset → 𝔢,prod_nonneg → 𝔨,mem_subtype → 𝔩,card_image_of_injOn → 𝔪,sum_insert → 𝔰,mem_erase → 𝔶,squarefree_prod_of_pairwise_isCoprime → 𝔷,prod_pos → 𝕀,card_bij → 𝕁,prod_coe_sort → 𝕐,prod_filter_mul_prod_filter_not → 𝕒,sum_le_sum_of_subset_of_nonneg → 𝕓,card_product → 𝕕,le_sup → 𝕖,subset_univ → 𝕙,sum_le_univ_sum_of_nonneg → 𝕞,sum_comm → 𝕩,nonempty_iff_ne_empty → 𝕫,Ico → 𝕳,sum_div → 𝕴,mem_image_of_mem → 𝕹,sum_neg_distrib → 𝕽,sum_add_distrib → 𝕾,sum_singleton → 𝖅,card_image_le → 𝖆,mem_powerset → 𝖍,sum_product → 𝖒,prod_filter → 𝖓,mem_biUnion → 𝖔,image_image → 𝖕,mem_insert → 𝖜,inter_self → 𝖝,sum_image → ā,sum_boole → Ă,mem_Ioc → Ď,tprod_subtype' → ŀ,surjOn_of_injOn_of_card_le → Ł,sum_subtype_of_mem → ł,sum_range_sub' → Ń,sum_powerset_neg_one_pow_card_of_nonempty → ń,sum_pos → Ņ,sum_pair → ņ,sum_mul_sum → Ň,sum_mul → ň,sum_le_card_nsmul → ŉ,sum_ite_mem → Ŋ,sum_filter_add_sum_filter_not → ŋ,sum_fiberwise_of_maps_to → Ō,sum_fiberwise → ō,sum_erase_add → Ŏ,sum_eq_zero → ŏ,sum_coe_sort → Ő,sum_bij → ő,sum_Ico_eq_sub → Œ,single_le_sum → œ,prod_singleton → Ŕ,prod_product → ŕ,prod_ne_zero_iff → Ŗ,prod_le_one → ŗ,prod_ite_mem → Ř,prod_image → ř,prod_eq_zero → Ś,prod_eq_one → ś,prod_div_distrib → Ŝ,prod_const_one → ŝ,prod_comm → Ş,powerset_insert → ş
open Fintype renaming card_fin → 𝓖,prod_sum → 𝕠,card → 𝕷,card_coe → 𝖛,sum_prod_type → ĩ,sum_mul_sum → Ī,piFinset → ī,mem_piFinset → Ĭ,card_subtype_compl → ĭ,card_piFinset → Į,card_perm → į,card_fun → İ,bijective_iff_injective_and_card → ı
open Function renaming Injective → 𝒷,comp_apply → 𝕏,comp_def → 𝕘,uncurry → 𝕝,Bijective → Ĩ
open Int renaming fract → 𝓂,fract_nonneg → 𝓮,fract_lt_one → 𝓯,emod_eq_emod_iff_emod_sub_eq_zero → 𝕚,natAbs → 𝕟,dvd_of_emod_eq_zero → 𝖄,natAbs_dvd_natAbs → 𝖑,natAbs_natCast → ĉ
open Matrix renaming cons_val_zero → 𝕎,cons_val_one → 𝕔
open Nat renaming Primes → 𝒩,cast_nonneg → 𝒸,prod_primeFactors_of_squarefree → 𝓌,mod_eq_of_lt → 𝓐,primesLE → 𝓚,cast_ne_zero → 𝓥,mem_primeFactors → 𝓧,mem_primesLE → 𝓬,le_floor_iff → 𝓭,mod_lt → 𝓹,pos_of_ne_zero → 𝓼,cast_one → 𝔉,cast_prod → 𝔐,squarefree_iff_prime_squarefree → 𝔒,div_add_mod → 𝔓,Prime → 𝔘,Coprime → 𝔙,lt_floor_add_one → 𝔣,add_right_cancel → 𝔤,floor_le → 𝔫,cast_mul → 𝔬,factorial_succ → 𝔮,coprime_primes → 𝔯,prime_dvd_prime_iff_eq → 𝔱,eq_of_mul_eq_mul_left → 𝔳,cast → 𝔾,dvd_iff_mod_eq_zero → 𝕂,choose → 𝕃,cast_sub → 𝕄,le_mul_of_pos_left → 𝕌,mul_le_mul_left → 𝕜,mul_comm → 𝕥,mod_self → 𝕦,succ_ne_zero → 𝕬,dvd_lcm_left → 𝕭,add_mod → 𝕲,prime_of_mem_primeFactors → 𝕵,lcm_dvd_mul → 𝕶,coprime_iff_isRelPrime → 𝕸,factorial → 𝕿,eq_zero_of_dvd_of_lt → 𝖀,sub_zero → 𝖇,cast_pos → 𝖈,cast_add → 𝖉,card_Icc → 𝖊,dvd_of_mod_eq_zero → 𝖌,factorial_ne_zero → 𝖐,pow_le_pow_right → 𝖙,div_le_div_right → 𝖚,div_mul_le_self → Ā,modEq_iff_dvd' → ą,factorial_zero → Ć,cast_injective → ć,add_sub_cancel → Ĉ,succ_le_of_lt → Č,dvd_lcm_right → č,totient_pos → ę,gcd_mul_lcm → Ě,mul_succ → ġ,zero_le → Ģ,le_succ → ģ,lcm_dvd → Ĥ
open Nat.Coprime renaming prod_right → 𝕰
open Nat.Squarefree renaming ext_iff → 𝕤
open Real renaming log → 𝒜,exp → 𝒞,norm_eq_abs → 𝒪,rpow_le_rpow_of_exponent_le → 𝒯,log_nonneg → 𝒳,rpow_le_one_of_one_le_of_nonpos → 𝒹,log_le_log → 𝒽,rpow_pos_of_pos → 𝓆,rpow_neg_one → 𝓑,rpow_add → 𝓔,exp_pos → 𝓙,tendsto_log_atTop → 𝓡,log_le_sub_one_of_pos → 𝓢,sqrt → 𝓣,exp_le_exp → 𝓴,exp_add → 𝓵,rpow_def_of_pos → 𝓶,one_le_exp → 𝓽,rpow_le_rpow_of_nonpos → 𝔄,log_pos → 𝔇,add_one_le_exp → 𝔊,rpow_mul → 𝔎,log_pow → 𝔜,sqrt_eq_rpow → 𝔞,rpow_natCast → 𝔟,rpow_le_rpow → 𝔡,norm_of_nonneg → 𝔦,log_two_gt_d9 → 𝔭,rpow_one → 𝔴,rpow_neg → 𝔵,rpow_nonneg → 𝔸,exp_nat_mul → 𝔹,log_rpow → 𝕛,exp_sum → 𝕣,summable_one_div_nat_rpow → 𝕪,pow_div_factorial_le_exp → 𝕯,rpow_two → 𝕺,rpow_sub → 𝕻,mul_rpow → 𝕼,sq_sqrt → 𝖁,log_exp → 𝖂,log_div → 𝖃,continuousOn_log → 𝖋,exp_le_one_iff → 𝖘,sqrt_lt_sqrt → ă,sqrt_le_sqrt → Ą,sqrt_nonneg → ċ,sqrt_one → ě,log_prod → Ĝ,sqrt_sq → ĝ,log_mul → Ğ,log_inv → ğ,exp_log → Ġ
open Set renaming indicator → 𝓠,indicator_nonneg → 𝓷,indicator_of_mem → 𝔅,indicator_apply → 𝖟,InjOn → ĥ
open ZMod renaming chineseRemainder → 𝔂,val_natCast → Ċ


/-!
# Proof of `Erdos5.erdos_5.variants.goldston_pintz_yildirim.R1.H1`

Unweighted Selberg/GPY divisor-sieve second moment asymptotic averaged over `k`-tuples in `{1, ..., h}`.
Reduction step `H1` of `reductions/Erdos5.erdos_5.variants.goldston_pintz_yildirim.R1.lean` (credit: `@dk8827`).

The `OAI.LargePrimeGaps` singular-series, box-mean, and local/global Euler-product infrastructure below is
adapted from OpenAI, `openai/math` commit `3344da59991ed94f9ba711217b29c1d760badfa6` (Apache-2.0).
-/

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def qax (H : Finset ℤ) (p : ℕ) : ℕ :=
  (H.image fun a => a % (p:ℤ)).card
noncomputable def qR (H : Finset ℤ) (p : ℕ) : ℝ :=
  (1 - (qax H p : ℝ)/(p:ℝ)) / (1 - 1/(p:ℝ))^H.card
noncomputable def qay (H : Finset ℤ) : ℝ :=
  ∏' p : 𝒩         , qR H p
noncomputable def qdz (H : Finset ℤ) (y : ℕ) : ℝ :=
  ∏ p ∈ 𝓚            y, qR H p
theorem qgV (H : Finset ℤ) (p : ℕ) : qax H p ≤ H.card :=
  𝖆                   
theorem qkD (s : ℕ) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (1-u)^s - (1-(s:ℝ)*u) ∧
    (1-u)^s - (1-(s:ℝ)*u) ≤ (s:ℝ)^2*u^2 := by
  induction s with
  | zero => simp
  | succ s ih =>
    have hid : (1-u)^(s+1) - (1-((s+1:ℕ):ℝ)*u) =
        (1-u)*((1-u)^s-(1-(s:ℝ)*u))+(s:ℝ)*u^2 := by
      rw [pow_succ, 𝖉           , 𝔉           ]
      ring
    rw [hid]
    constructor
    · exact add_nonneg (mul_nonneg (by linarith) ih.1) (by positivity)
    · have hh := mul_le_mul_of_nonneg_left ih.2 (by linarith : 0≤1-u)
      have hpos : 0 ≤ (s:ℝ)^2*u^2 := by positivity
      have hsm : (1-u)*((s:ℝ)^2*u^2) ≤ (s:ℝ)^2*u^2 := by nlinarith
      push_cast
      nlinarith [sq_nonneg u, 𝒸               (α:=ℝ) s]
theorem qhI (s : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    |(1-(s:ℝ)/(p:ℝ))/(1-1/(p:ℝ))^s - 1| ≤
      ((s:ℝ)^2 * (2:ℝ)^s) / (p:ℝ)^2 := by
  have hpR : (2:ℝ)≤p := by exact_mod_cast hp
  have hp0 : (0:ℝ)<p := by linarith
  have hu0 : 0 ≤ (1:ℝ)/p := by positivity
  have hu1 : (1:ℝ)/p ≤ 1/2 := (one_div_le_one_div_of_le (by norm_num) hpR)
  have hs := qkD s hu0 (by linarith)
  have hm : (s:ℝ)*(1/(p:ℝ))=(s:ℝ)/(p:ℝ) := by ring
  rw [hm] at hs
  have hd0 : 0 < (1-(1:ℝ)/p)^s := pow_pos (by linarith) _
  have hdp : (1/2:ℝ)^s ≤ (1-1/(p:ℝ))^s :=
    pow_le_pow_left₀ (by norm_num) (by linarith) s
  have hnum : (1-(s:ℝ)/(p:ℝ))/(1-1/(p:ℝ))^s ≤ 1 := by
    apply (div_le_one hd0).mpr
    nlinarith [hs.1]
  rw [abs_of_nonpos (by linarith : (1-(s:ℝ)/(p:ℝ))/(1-1/(p:ℝ))^s-1≤0)]
  calc
    _ = ((1-1/(p:ℝ))^s - (1-(s:ℝ)/(p:ℝ))) / (1-1/(p:ℝ))^s := by simp only [sub_div, div_self hd0.ne']; ring
    _ ≤ ((s:ℝ)^2 * (1/(p:ℝ))^2) / (1-1/(p:ℝ))^s := by
      apply div_le_div_of_nonneg_right _ hd0.le
      exact hs.2
    _ ≤ ((s:ℝ)^2 * (1/(p:ℝ))^2) / (1/2:ℝ)^s :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hdp
    _ = _ := by simp only [div_pow, one_pow]; field_simp
theorem qht (H : Finset ℤ) {p : ℕ}
    (hp : 2 * H.sup 𝕟          < p) : qax H p = H.card := by
  apply 𝔪                         
  intro a ha b hb hab
  have hd : (p:ℤ) ∣ a-b := 𝖄                      
    (𝕚.mp                                     hab)
  have hdN : p ∣ (a-b).natAbs := by
    simpa only [ĉ                 ] using 𝖑.mpr                     hd
  have hlt : (a-b).natAbs < p := by
    have h1 := 𝕖             (f:=𝕟         ) ha
    have h2 := 𝕖             (f:=𝕟         ) hb
    have h3 := Int.natAbs_sub_le a b
    omega
  exact sub_eq_zero.mp (Int.natAbs_eq_zero.mp (𝖀                        hdN hlt))
theorem qih (H : Finset ℤ) {p : ℕ} (hp : 2 ≤ p)
    (hlarge : 2 * H.sup 𝕟          < p) :
    |qR H p - 1| ≤ ((H.card:ℝ)^2 * (2:ℝ)^H.card) / (p:ℝ)^2 := by
  simpa only [qR, qht H hlarge] using
    qhI H.card hp
theorem qhQ (H : Finset ℤ) :
    Summable (fun p : ℕ => if p.Prime then qR H p - 1 else 0) := by
  have hh : Summable (fun p : ℕ => ((H.card:ℝ)^2 * (2:ℝ)^H.card) / (p:ℝ)^2) := by
    simpa only [mul_one_div] using
      ((Real.summable_one_div_nat_pow.mpr (by norm_num : 1<2)).mul_left
        ((H.card:ℝ)^2 * (2:ℝ)^H.card))
  apply hh.of_norm_bounded_eventually_nat
  filter_upwards [eventually_ge_atTop (max 2 (2*H.sup 𝕟         +1))] with p hp
  split_ifs with hprime
  · rw [𝒪               ]
    exact qih H (by omega) (by omega)
  · simp only [norm_zero]
    positivity
theorem qii (H : Finset ℤ) :
    Multipliable (fun p : 𝒩          => qR H p) := by
  apply (𝒩.multipliable_iff_multipliable_ite          (qR H)).mpr
  have hh := Real.multipliable_one_add_of_summable (qhQ H)
  apply hh.congr
  intro p
  split_ifs <;> ring
def qaz (H : Finset ℤ) : ℕ :=
  ∏ a ∈ H, ∏ b ∈ H.erase a, (a-b).natAbs
theorem qgu (H : Finset ℤ) : 0 < qaz H := by
  classical
  apply 𝕀              
  intro a _
  apply 𝕀              
  intro b hb
  have hba : b ≠ a := (𝔶.mp                hb).1
  exact Int.natAbs_pos.mpr (sub_ne_zero.mpr hba.symm)
theorem qeh {H : Finset ℤ} {p : ℕ}
    {a b : ℤ} (ha : a ∈ H) (hb : b ∈ H) (hab : a ≠ b)
    (hmod : a % (p:ℤ) = b % (p:ℤ)) : p ∣ qaz H := by
  have hd : (p:ℤ) ∣ a-b := 𝖄                      
    (𝕚.mp                                     hmod)
  have hdN : p ∣ (a-b).natAbs := by
    simpa only [ĉ                 ] using 𝖑.mpr                     hd
  exact hdN.trans ((𝓻                      (fun b => (a-b).natAbs)
    (𝔶.mpr                ⟨hab.symm, hb⟩)).trans
    (𝓻                      (fun a => ∏ b ∈ H.erase a, (a-b).natAbs) ha))
theorem qgG (H : Finset ℤ) {p : ℕ}
    (hp : ¬p ∣ qaz H) : qax H p = H.card := by
  apply 𝔪                         
  intro a ha b hb hab
  by_contra hne
  exact hp (qeh ha hb hne hab)
theorem qlr (H : Finset ℤ) {M : ℕ}
    (hM : ∀ a ∈ H, ∀ b ∈ H, (a-b).natAbs ≤ M) :
    qaz H ≤ M^(H.card*(H.card-1)) := by
  classical
  calc
    _ ≤ ∏ a ∈ H, M^(H.card-1) := by
      apply 𝓈                   (fun _ _ => Ģ           _)
      intro a ha
      calc
        _ ≤ ∏ _b ∈ H.erase a, M := 𝓈                   (fun _ _ => Ģ           _) fun b hb =>
          hM a ha b (𝔶.mp                hb).2
        _ = _ := by simp [Finset.card_erase_of_mem ha]
    _ = _ := by simp [← pow_mul, 𝕥           ]
theorem qek {x : ℝ} (hx : 1/2 ≤ x) :
    |𝒜        x| ≤ 2*|x-1| := by
  have hx0 : 0<x := by linarith
  by_cases hx1 : 1 ≤ x
  · rw [abs_of_nonneg (𝒳               hx1), abs_of_nonneg (by linarith)]
    linarith [𝓢                          hx0]
  · have hx1' : x ≤ 1 := le_of_not_ge hx1
    rw [abs_of_nonpos (Real.log_nonpos hx0.le hx1'), abs_of_nonpos (by linarith)]
    have hh := 𝓢                          (inv_pos.mpr hx0)
    rw [ğ           ] at hh
    have hi : x⁻¹-1 ≤ 2*(1-x) := by
      have hh : (1:ℝ) / x ≤ 2*(1-x)+1 := (div_le_iff₀ hx0).mpr (by nlinarith)
      simpa only [one_div] using (sub_le_iff_le_add).mpr hh
    linarith
theorem qij {u : ℝ} (hu0 : 0≤u) (hu1 : u≤1/2) :
    |𝒜        (1-u)| ≤ 2*u := by
  have hh := qek (x:=1-u) (by linarith)
  simpa only [sub_sub_cancel_left, abs_neg, abs_of_nonneg hu0] using hh
theorem qgv (H : Finset ℤ) {p : ℕ} (hp : 2 ≤ p)
    (hps : 2 * H.card ≤ p) : 1/2 ≤ qR H p := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hs : (2:ℝ)*H.card ≤ p := by exact_mod_cast hps
  have hn : (qax H p:ℝ) ≤ H.card := by exact_mod_cast qgV H p
  have hpR : (2:ℝ)≤p := by exact_mod_cast hp
  have hd0 : 0 ≤ 1-(1:ℝ)/p := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hpR
    linarith
  have hd1 : 1-(1:ℝ)/p ≤ 1 := sub_le_self _ (by positivity)
  have hpow : (1-(1:ℝ)/p)^H.card ≤ 1 := pow_le_one₀ hd0 hd1
  have hn0 : 1/2 ≤ 1-(qax H p:ℝ)/p := by
    have hh : (qax H p:ℝ)/p ≤ 1/2 := (div_le_iff₀ hp0).mpr (by linarith)
    linarith
  unfold qR
  have hdpos : 0 < 1-(1:ℝ)/p := by
    have hh := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hpR
    linarith
  exact hn0.trans (le_div_self (by linarith) (pow_pos hdpos _) hpow)
theorem qjd (H : Finset ℤ) {p : ℕ} (hp : 2 ≤ p)
    (hps : 2*H.card ≤ p) (hdiv : ¬p ∣ qaz H) :
    |𝒜        (qR H p)| ≤
      2*((H.card:ℝ)^2*(2:ℝ)^H.card)/(p:ℝ)^2 := by
  have h1 := qek (qgv H hp hps)
  have h2 : |qR H p-1| ≤ ((H.card:ℝ)^2*(2:ℝ)^H.card)/(p:ℝ)^2 := by
    simpa only [qR, qgG H hdiv] using
      qhI H.card hp
  calc
    _ ≤ 2*|qR H p-1| := h1
    _ ≤ 2*(((H.card:ℝ)^2*(2:ℝ)^H.card)/(p:ℝ)^2) := by gcongr
    _ = _ := by ring
theorem qj8 (H : Finset ℤ) {p : ℕ} (hp : 2 ≤ p)
    (hps : 2*H.card ≤ p) :
    |𝒜        (qR H p)| ≤ 4*(H.card:ℝ)/(p:ℝ) := by
  have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
  have hpR : (2:ℝ)≤p := by exact_mod_cast hp
  have hs : (2:ℝ)*H.card ≤ p := by exact_mod_cast hps
  have hn : (qax H p:ℝ) ≤ H.card := by exact_mod_cast qgV H p
  have hn0 : 0 ≤ (qax H p:ℝ)/p := by positivity
  have hn1 : (qax H p:ℝ)/p ≤ 1/2 := (div_le_iff₀ hp0).mpr (by linarith)
  have hq1 : (1:ℝ)/p ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hpR
  have hlog1 := qij hn0 hn1
  have hlog2 := qij (by positivity : 0≤(1:ℝ)/p) hq1
  rw [qR, 𝖃            (by linarith : (1-(qax H p:ℝ)/p) ≠ 0)
    (pow_ne_zero _ (by linarith : (1-(1:ℝ)/p) ≠ 0)), 𝔜           ]
  calc
    _ ≤ |𝒜        (1-(qax H p:ℝ)/p)| +
          |(H.card:ℝ)*𝒜        (1-(1:ℝ)/p)| := abs_sub _ _
    _ = |𝒜        (1-(qax H p:ℝ)/p)| +
          (H.card:ℝ)*|𝒜        (1-(1:ℝ)/p)| := by rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ H.card from 𝒸               _)]
    _ ≤ 2*((qax H p:ℝ)/p) + (H.card:ℝ)*(2*((1:ℝ)/p)) := by gcongr
    _ ≤ _ := by
      have hh := div_le_div_of_nonneg_right hn hp0.le
      calc
        _ ≤ 2*((H.card:ℝ)/p) + (H.card:ℝ)*(2*((1:ℝ)/p)) := by gcongr
        _ = _ := by ring
theorem qgW {S : Finset ℕ} {y : ℕ} (hy : 0 < y)
    (hS : ∀ n ∈ S, y < n) : (∑ n ∈ S, (1:ℝ)/(n:ℝ)^2) ≤ 1/(y:ℝ) := by
  classical
  by_cases hempty : S = ∅
  · subst S
    simp
  let N := S.sup id
  have hsub : S ⊆ 𝕳          y (N+1) := by
    intro n hn
    exact 𝔚.mpr              ⟨(hS n hn).le, Nat.lt_succ_iff.mpr (𝕖             (f:=id) hn)⟩
  have hN : y ≤ N+1 := by
    obtain ⟨n, hn⟩ := 𝕫.mpr                            hempty
    exact (𝔚.mp              (hsub hn)).1.trans (𝔚.mp              (hsub hn)).2.le
  have htel : (∑ n ∈ 𝕳          y (N+1), ((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1))) =
      1/(y:ℝ)-1/(N+1:ℕ) := by
    rw [Œ                     _ hN]
    have hh (k : ℕ) : (∑ n ∈ 𝒶            k, ((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1))) =
        (1:ℝ)/(0:ℕ)-1/(k:ℝ) := by
      simpa only [𝖉           , 𝔉           ] using
        Ń                     (fun n : ℕ => (1:ℝ)/(n:ℝ)) k
    rw [hh, hh]
    ring
  have hstep (n : ℕ) (hn : y < n) :
      (1:ℝ)/(n:ℝ)^2 ≤ (1:ℝ)/((n:ℝ)-1)-1/(n:ℝ) := by
    have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hid : (1:ℝ)/((n:ℝ)-1)-1/(n:ℝ) = 1/((n:ℝ)*((n:ℝ)-1)) := by
      field_simp [show (n:ℝ) ≠ 0 by linarith, show (n:ℝ)-1 ≠ 0 by linarith]
      ring
    rw [hid]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith

  let T := S.image (fun n => n-1)
  have hi : ĥ         (fun n : ℕ => n-1) ↑S := by
    intro n hn m hm he
    have := hS n hn
    have := hS m hm
    change n-1=m-1 at he
    omega
  have he : (∑ n ∈ S, ((1:ℝ)/((n:ℝ)-1)-1/(n:ℝ))) =
      ∑ n ∈ T, ((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1)) := by
    rw [ā                hi]
    apply 𝒾                rfl
    intro n hn
    rw [𝕄            (by have := hS n hn; omega), 𝔉           ]
    congr 2
    ring
  calc
    _ ≤ ∑ n ∈ S, ((1:ℝ)/((n:ℝ)-1)-1/(n:ℝ)) :=
      𝒴                 fun n hn => hstep n (hS n hn)
    _ = _ := he
    _ ≤ ∑ n ∈ 𝕳          y (N+1), ((1:ℝ)/(n:ℝ)-1/((n:ℝ)+1)) := by
      apply 𝕓                                    
      · intro m hm
        obtain ⟨n, hn, rfl⟩ := 𝒿.mp                hm
        have := hS n hn
        have hsup : n ≤ N := 𝕖             (f:=id) hn
        simp only [𝔚             ]
        change y ≤ n-1 ∧ n-1<N+1
        omega
      · intro n hn _
        have hn0 : (0:ℝ)<n := by exact_mod_cast (hy.trans_le (𝔚.mp              hn).1)
        exact sub_nonneg.mpr (one_div_le_one_div_of_le hn0 (by linarith))
    _ = 1/(y:ℝ)-1/(N+1:ℕ) := htel
    _ ≤ _ := sub_le_self _ (by positivity)
theorem qgH {D y : ℕ} (hD : 0 < D) (hy : 1 < y)
    (S : Finset ℕ) (hS : ∀ p ∈ S, 𝔘         p ∧ y < p ∧ p ∣ D) :
    (∑ p ∈ S, (1:ℝ)/(p:ℝ)) ≤ 𝒜        D / ((y:ℝ)*𝒜        y) := by
  have hy0 : (0:ℝ)<y := by exact_mod_cast (show 0<y by omega)
  have hy1 : (1:ℝ)<y := by exact_mod_cast hy
  have hlogy : 0 < 𝒜        (y:ℝ) := 𝔇            hy1
  have hsub : S ⊆ D.primeFactors := fun p hp =>
    𝓧.mpr                    ⟨(hS p hp).1, (hS p hp).2.2, hD.ne'⟩
  have hprod : (∏ p ∈ S, p) ≤ D := Nat.le_of_dvd hD
    ((𝔢                              S D.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd D))
  have hprodpos : (0:ℝ) < ∏ p ∈ S, (p:ℝ) := 𝕀               fun p hp => by
    exact_mod_cast (hS p hp).1.pos
  have hlogs : (∑ p ∈ S, 𝒜        (p:ℝ)) ≤ 𝒜        D := by
    rw [← Ĝ             (s:=S) (f:=fun p : ℕ => (p:ℝ))
      (fun p hp => (ne_of_gt (by exact_mod_cast (hS p hp).1.pos : (0:ℝ)<p)))]
    exact 𝒽               hprodpos (by
      simpa only [𝔐            ] using (show ((∏ p ∈ S, p : ℕ):ℝ) ≤ (D:ℝ) by exact_mod_cast hprod))
  calc
    _ ≤ ∑ p ∈ S, 𝒜        (p:ℝ) / ((y:ℝ)*𝒜        y) := by
      apply 𝒴                
      intro p hp
      have hpy : (y:ℝ)≤p := by exact_mod_cast (hS p hp).2.1.le
      have hlogp := 𝒽               hy0 hpy
      calc
        _ ≤ 1/(y:ℝ) := one_div_le_one_div_of_le hy0 hpy
        _ = 𝒜        (y:ℝ)/((y:ℝ)*𝒜        y) := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_right hlogp (by positivity)
    _ = (∑ p ∈ S, 𝒜        (p:ℝ))/((y:ℝ)*𝒜        y) := (𝕴              _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right hlogs (by positivity)
noncomputable def qbe (H : Finset ℤ) (y : ℕ) : ℝ :=
  2*((H.card:ℝ)^2*(2:ℝ)^H.card)/(y:ℝ) +
    4*(H.card:ℝ)*𝒜        (qaz H)/((y:ℝ)*𝒜        y)
theorem qik (H : Finset ℤ) {y : ℕ} (hy : 1<y)
    (hys : 2*H.card ≤ y) (S : Finset ℕ)
    (hS : ∀ p ∈ S, 𝔘         p ∧ y < p) :
    (∑ p ∈ S, |𝒜        (qR H p)|) ≤ qbe H y := by
  classical
  let K : ℝ := 2*((H.card:ℝ)^2*(2:ℝ)^H.card)
  have hK : 0≤K := by dsimp [K]; positivity
  have hsum : (∑ p ∈ S, |𝒜        (qR H p)|) ≤
      (∑ p ∈ S, K*(1/(p:ℝ)^2)) +
      ∑ p ∈ S.filter (fun p => p ∣ qaz H), 4*(H.card:ℝ)*(1/(p:ℝ)) := by
    rw [𝓿                , ← 𝕾                     ]
    apply 𝒴                
    intro p hp
    by_cases hd : p ∣ qaz H
    · simp only [hd, ite_true]
      have hh := qj8 H (hS p hp).1.two_le (hys.trans (hS p hp).2.le)
      calc
        _ ≤ 4*(H.card:ℝ)/(p:ℝ) := hh
        _ ≤ K*(1/(p:ℝ)^2) + 4*(H.card:ℝ)*(1/(p:ℝ)) := by
          have h0 : 0≤K*(1/(p:ℝ)^2) := by positivity
          simpa only [mul_one_div] using
            (le_add_of_nonneg_left h0 : 4*(H.card:ℝ)*(1/(p:ℝ)) ≤
              K*(1/(p:ℝ)^2) + 4*(H.card:ℝ)*(1/(p:ℝ)))
    · simp only [hd, ite_false, add_zero]
      simpa only [K, mul_one_div] using
        qjd H (hS p hp).1.two_le (hys.trans (hS p hp).2.le) hd
  have hinv := qgW (show 0<y by omega) (fun p hp => (hS p hp).2)
  have hdiv := qgH (qgu H) hy
    (S.filter (fun p => p ∣ qaz H)) (by
      intro p hp
      obtain ⟨hpS, hd⟩ := 𝒢.mp                 hp
      exact ⟨(hS p hpS).1, (hS p hpS).2, hd⟩)
  calc
    _ ≤ _ := hsum
    _ = K*(∑ p ∈ S, 1/(p:ℝ)^2) +
        4*(H.card:ℝ)*(∑ p ∈ S.filter (fun p => p ∣ qaz H), 1/(p:ℝ)) := by
      rw [𝓁             , 𝓁             ]
    _ ≤ K*(1/(y:ℝ)) + 4*(H.card:ℝ)*(𝒜        (qaz H)/((y:ℝ)*𝒜        y)) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hinv hK)
        (mul_le_mul_of_nonneg_left hdiv (by positivity))
    _ = _ := by unfold qbe K; ring
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def qaf (H : Finset ℤ) (y p : ℕ) : ℝ :=
  if p.Prime ∧ y<p then qR H p else 1
noncomputable def qcC (H : Finset ℤ) (y : ℕ) : ℝ :=
  ∏' p : ℕ, qaf H y p
theorem qfU (H : Finset ℤ) {y : ℕ} (hys : 2*H.card ≤ y) (p : ℕ) :
    0 < qaf H y p := by
  unfold qaf
  split_ifs with h
  · have hh := qgv H h.1.two_le (hys.trans h.2.le)
    linarith
  · norm_num
theorem qdm (H : Finset ℤ) {y : ℕ} (hy : 1<y)
    (hys : 2*H.card ≤ y) :
    Summable (fun p : ℕ => 𝒜        (qaf H y p)) ∧
    |∑' p : ℕ, 𝒜        (qaf H y p)| ≤ qbe H y := by
  have hfin (S : Finset ℕ) :
      (∑ p ∈ S, |𝒜        (qaf H y p)|) ≤ qbe H y := by
    have hh := qik H hy hys (S.filter (fun p => p.Prime ∧ y<p))
      (fun p hp => (𝒢.mp                 hp).2)
    simpa only [𝓿                , qaf, apply_ite 𝒜       ,
      Real.log_one, apply_ite abs, abs_zero] using hh
  have hs := summable_of_sum_le (fun p => abs_nonneg (𝒜        (qaf H y p))) hfin
  refine ⟨summable_abs_iff.mp hs, ?_⟩
  calc
    _ ≤ ∑' p : ℕ, |𝒜        (qaf H y p)| := by
      simpa only [𝒪               ] using norm_tsum_le_tsum_norm (f:=fun p : ℕ => 𝒜        (qaf H y p)) (by
        simpa only [𝒪               ] using hs)
    _ ≤ _ := hs.tsum_le_of_sum_le hfin
theorem qgX (H : Finset ℤ) {y : ℕ} (hy : 1<y)
    (hys : 2*H.card ≤ y) :
    0 < qcC H y ∧ |𝒜        (qcC H y)| ≤ qbe H y := by
  have hs := qdm H hy hys
  have he : qcC H y = 𝒞        (∑' p : ℕ, 𝒜        (qaf H y p)) :=
    (Real.rexp_tsum_eq_tprod (qfU H hys) hs.1).symm
  rw [he, 𝖂           ]
  exact ⟨𝓙            _, hs.2⟩
theorem ql9 (H : Finset ℤ) {y : ℕ} (hy : 1<y)
    (hys : 2*H.card ≤ y) (hsmall : qbe H y ≤ 1) :
    |qcC H y - 1| ≤ 2*qbe H y := by
  obtain ⟨hpos, hlog⟩ := qgX H hy hys
  have he := Real.abs_exp_sub_one_le (hlog.trans hsmall)
  rw [Ġ            hpos] at he
  exact he.trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
theorem qeO (H : Finset ℤ) {y : ℕ} (hy : 1<y)
    (hys : 2*H.card ≤ y) :
    qay H = qdz H y * qcC H y := by
  classical
  let head : ℕ → ℝ := fun p => if p ∈ 𝓚            y then qR H p else 1
  have hh : HasProd head (qdz H y) := by
    have hh : HasProd head (∏ p ∈ 𝓚            y, head p) :=
      hasProd_prod_of_ne_finset_one (s:=𝓚            y) (f:=head)
      (fun p hp => if_neg hp)
    simpa only [head, qdz, Ř                  , 𝖝                ] using hh
  have ht := Real.hasProd_of_hasSum_log (qfU H hys)
    (qdm H hy hys).1.hasSum
  have hp : (fun p => head p * qaf H y p) =
      (fun p : ℕ => if p.Prime then qR H p else 1) := by
    funext p
    simp only [head, qaf, 𝓬               ]
    split_ifs <;> first | omega | simp_all
  have htt : HasProd (qaf H y) (qcC H y) := by
    simpa only [qcC, ← ht.tprod_eq] using ht
  have hfull := hh.mul htt
  rw [hp] at hfull
  simpa only [qay, 𝒩.tprod_eq_tprod_ite         ] using hfull.tprod_eq
noncomputable def qbm {s q : ℕ} [NeZero q] (a : Fin s → ZMod q) : ℝ :=
  ∑ x : ZMod q, ∏ i : Fin s, if IsUnit (x-a i) then (1:ℝ) else 0
noncomputable def qO {s q : ℕ} [NeZero q] (a : Fin s → ZMod q) : ℝ :=
  ((q:ℝ)/q.totient)^s * qbm a / q
theorem qma (q : ℕ) [NeZero q] :
    (∑ x : ZMod q, if IsUnit x then (1:ℝ) else 0) = (q.totient:ℝ) := by
  classical
  have he : (𝒬.filter           fun x : ZMod q => IsUnit x) =
      𝒬.image           (fun x : (ZMod q)ˣ => (x:ZMod q)) := by
    ext x
    simp only [𝒢                , 𝓉              , true_and, 𝒿               ]
    change IsUnit x ↔ ∃ u : (ZMod q)ˣ, (u:ZMod q) = x
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u, hu⟩
    · rintro ⟨u, rfl⟩
      exact u.isUnit
  simp only [← 𝓿                , 𝓊               , nsmul_eq_mul, mul_one, he]
  rw [𝓋                              _ Units.val_injective, 𝓏               ,
    ZMod.card_units_eq_totient]
theorem qiJ {q : ℕ} [NeZero q] (x : ZMod q) :
    (∑ a : ZMod q, if IsUnit (x-a) then (1:ℝ) else 0) = (q.totient:ℝ) := by
  classical
  have hh := (Equiv.subLeft x).sum_comp (fun a : ZMod q => if IsUnit a then (1:ℝ) else 0)
  exact hh.trans (qma q)
theorem qmJ (s q : ℕ) [NeZero q] :
    (∑ a : Fin s → ZMod q, qbm a) = (q:ℝ)*(q.totient:ℝ)^s := by
  classical
  unfold qbm
  rw [𝕩              ]
  have hf (x : ZMod q) :
      (∑ a : Fin s → ZMod q, ∏ i : Fin s, if IsUnit (x-a i) then (1:ℝ) else 0) =
      (q.totient:ℝ)^s := by
    calc
      _ = ∏ _i : Fin s, ∑ b : ZMod q, if IsUnit (x-b) then (1:ℝ) else 0 :=
        (𝕠                (fun (_i : Fin s) (b : ZMod q) =>
          if IsUnit (x-b) then (1:ℝ) else 0)).symm
      _ = _ := by simp only [qiJ, 𝓳                , 𝓏               , 𝓖               ]
  simp_rw [hf]
  simp
theorem qje (s q : ℕ) [NeZero q] :
    (∑ a : Fin s → ZMod q, qO a) = (q:ℝ)^s := by
  classical
  have hq : (q:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have ht : (q.totient:ℝ) ≠ 0 := by
    exact_mod_cast (ę.mpr               (NeZero.pos q)).ne'
  unfold qO
  rw [← 𝕴             , ← 𝓁             , qmJ]
  rw [div_pow]
  field_simp
theorem qmK {s m n : ℕ} [NeZero m] [NeZero n]
    (hcop : m.Coprime n) (a : Fin s → ZMod (m*n)) :
    qbm a =
      qbm (fun i => (𝔂                     hcop (a i)).1) *
      qbm (fun i => (𝔂                     hcop (a i)).2) := by
  classical
  let e := 𝔂                     hcop
  have hu (y : ZMod (m*n)) : IsUnit y ↔ IsUnit (e y) := by
    constructor
    · intro hy
      exact hy.map e.toMonoidHom
    · intro hy
      have hh := hy.map e.symm.toMonoidHom
      change IsUnit (e.symm (e y)) at hh
      simpa only [e.symm_apply_apply] using hh
  have hi (x : ZMod (m*n)) (i : Fin s) :
      (if IsUnit (x-a i) then (1:ℝ) else 0) =
      (if IsUnit ((e x).1-(e (a i)).1) then (1:ℝ) else 0) *
      (if IsUnit ((e x).2-(e (a i)).2) then (1:ℝ) else 0) := by
    simp only [hu, e.map_sub, Prod.isUnit_iff, Prod.fst_sub, Prod.snd_sub]
    split_ifs <;> first | omega | simp_all
  unfold qbm
  simp_rw [hi, 𝔑                      ]
  have he := e.toEquiv.sum_comp (fun x : ZMod m × ZMod n =>
      (∏ i : Fin s, if IsUnit (x.1-(e (a i)).1) then (1:ℝ) else 0) *
      (∏ i : Fin s, if IsUnit (x.2-(e (a i)).2) then (1:ℝ) else 0))
  change _ = _ at he
  calc
    _ = ∑ x : ZMod m × ZMod n,
      (∏ i : Fin s, if IsUnit (x.1-(e (a i)).1) then (1:ℝ) else 0) *
      (∏ i : Fin s, if IsUnit (x.2-(e (a i)).2) then (1:ℝ) else 0) := he
    _ = _ := by
      rw [ĩ                    ]
      exact (Ī                  
        (fun x : ZMod m => ∏ i : Fin s, if IsUnit (x-(e (a i)).1) then (1:ℝ) else 0)
        (fun x : ZMod n => ∏ i : Fin s, if IsUnit (x-(e (a i)).2) then (1:ℝ) else 0)).symm
theorem qjf {s m n : ℕ} [NeZero m] [NeZero n]
    (hcop : m.Coprime n) (a : Fin s → ZMod (m*n)) :
    qO a =
      qO (fun i => (𝔂                     hcop (a i)).1) *
      qO (fun i => (𝔂                     hcop (a i)).2) := by
  rw [qO, qmK hcop, Nat.totient_mul hcop]
  simp only [qO, 𝔬           , mul_div_mul_comm, mul_pow]
  ring
theorem qmo (s : ℕ) (P : Fin s → Prop) [DecidablePred P] :
    (∏ i : Fin s, if P i then (1:ℝ) else 0) = if ∀ i, P i then 1 else 0 := by
  classical
  by_cases h : ∀ i, P i
  · simp [h]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Ś                   (𝓉               i) (if_neg hi)
theorem qmp {s p : ℕ} [NeZero p] (hp : 𝔘         p) (a : Fin s → ZMod p) :
    qbm a = (p:ℝ) - (𝒬.image           a).card := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  have he : (𝒬.filter           fun x : ZMod p => ∀ i, x ≠ a i) =
      𝒬           \ 𝒬.image           a := by
    ext x
    simp [eq_comm]
  unfold qbm
  simp_rw [isUnit_iff_ne_zero, sub_ne_zero, qmo]
  simp only [← 𝓿                , 𝓊               , nsmul_eq_mul, mul_one, he]
  rw [Finset.card_sdiff_of_subset (𝕙                  _), 𝕄           ]
  · simp [ZMod.card]
  · exact 𝔈                   (𝕙                  _)
theorem qil {s p : ℕ} [NeZero p] (hp : 𝔘         p) (a : Fin s → ZMod p) :
    qO a =
      (1 - ((𝒬.image           a).card:ℝ)/(p:ℝ)) / (1-1/(p:ℝ))^s := by
  classical
  have hp0 : (p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (p:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
  rw [qO, qmp hp, Nat.totient_prime hp]
  rw [𝕄            hp.one_le, 𝔉           ]
  have hd : (1:ℝ)-1/p = ((p:ℝ)-1)/p := by field_simp
  rw [hd]
  simp only [div_pow]
  field_simp
noncomputable def qao {s : ℕ} (a : Fin s → ℤ) (q : ℕ) : ℝ :=
  if h : q=0 then 0 else
    let _ : NeZero q := ⟨h⟩
    qO (fun i => (a i : ZMod q))
theorem qcq {s q : ℕ} [NeZero q] (a : Fin s → ℤ) :
    qao a q = qO (fun i => (a i : ZMod q)) := by
  simp only [qao, dif_neg (NeZero.ne q)]
theorem qmL {s m n : ℕ} [NeZero m] [NeZero n]
    (hcop : m.Coprime n) (a : Fin s → ℤ) :
    qao a (m*n) = qao a m * qao a n := by
  simp only [qcq]
  rw [qjf hcop]
  simp only [map_intCast, Prod.fst_intCast, Prod.snd_intCast]
theorem qmM {s : ℕ} (a : Fin s → ℤ) : qao a 1 = 1 := by
  classical
  have hu (x : ZMod 1) : IsUnit x := by
    convert isUnit_one (M:=ZMod 1) using 1
    exact Subsingleton.elim _ _
  simp only [qcq, qO, qbm, hu, ite_true]
  simp
theorem qlU {s : ℕ} (a : Fin s → ℤ) (P : Finset ℕ)
    (hP : ∀ p ∈ P, 𝔘         p) :
    qao a (∏ p ∈ P, p) = ∏ p ∈ P, qao a p := by
  classical
  induction P using 𝓜                   with
  | empty => simp [qmM]
  | @insert p P hp ih =>
    have hpP := hP p (𝓎                      p P)
    have hP' (q) (hq : q ∈ P) := hP q (𝓀                        hq)
    let hp0 : NeZero p := ⟨hpP.ne_zero⟩
    let hprod0 : NeZero (∏ q ∈ P, q) := ⟨Ŗ.mpr                      
      (fun q hq => (hP' q hq).ne_zero)⟩
    have hc : p.Coprime (∏ q ∈ P, q) := 𝕰                      fun q hq => by
      apply hpP.coprime_iff_not_dvd.mpr
      intro hd
      have he := ((hP' q hq).dvd_iff_eq hpP.ne_one).mp hd
      exact hp (he.symm ▸ hq)
    simp only [𝓅                  hp]
    rw [qmL hc, ih hP']
theorem qim {s q : ℕ} [NeZero q] (a : Fin s → ZMod q) :
    0 ≤ qbm a := by
  unfold qbm
  positivity
theorem qmQ {s q : ℕ} [NeZero q] (a : Fin s → ZMod q) :
    qbm a ≤ (q:ℝ) := by
  classical
  calc
    _ ≤ ∑ _x : ZMod q, (1:ℝ) := by
      unfold qbm
      apply 𝒴                
      intro x _
      exact ŗ                  (fun _ _ => by positivity) (fun _ _ => by split_ifs <;> norm_num)
    _ = _ := by simp
theorem qcr {s q : ℕ} [NeZero q] (a : Fin s → ZMod q) :
    0 ≤ qO a :=
  div_nonneg (mul_nonneg (by positivity) (qim a)) (𝒸               _)
theorem qjD {s q : ℕ} [NeZero q] (a : Fin s → ZMod q) :
    qO a ≤ (q:ℝ)^s := by
  have hq : (0:ℝ)<q := by exact_mod_cast NeZero.pos q
  have ht : (1:ℝ) ≤ q.totient := by exact_mod_cast ę.mpr               (NeZero.pos q)
  have hdiv : (q:ℝ)/q.totient ≤ q := (div_le_self hq.le ht)
  unfold qO
  calc
    _ ≤ (q:ℝ)^s * q / q := div_le_div_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (by positivity) hdiv s) (qmQ a)
        (qim a) (by positivity)) hq.le
    _ = _ := mul_div_cancel_right₀ _ hq.ne'
theorem qjg (H : Finset ℤ) {q : ℕ} [NeZero q] :
    qax H q = (H.image fun a : ℤ => (a : ZMod q)).card := by
  classical
  have he : (H.image fun a => a % (q:ℤ)).image (fun a : ℤ => (a : ZMod q)) =
      H.image (fun a : ℤ => (a : ZMod q)) := by
    rw [𝖕                 ]
    congr 1
    funext a
    exact ZMod.intCast_mod a q
  rw [← he]
  symm
  apply 𝔪                         
  intro a ha b hb heq
  obtain ⟨a', _, rfl⟩ := 𝒿.mp                ha
  obtain ⟨b', _, rfl⟩ := 𝒿.mp                hb
  have hh := (ZMod.intCast_eq_intCast_iff _ _ q).mp heq
  change (a' % (q:ℤ)) % (q:ℤ) = (b' % (q:ℤ)) % (q:ℤ) at hh
  simpa only [Int.emod_emod] using hh
theorem qls {s p : ℕ} (hp : 𝔘         p) (a : Fin s → ℤ)
    (ha : 𝒷                  a) :
    qao a p = qR (𝒬.image           a) p := by
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [qcq, qil hp, qR,
    qjg, 𝖕                 ,
    𝓋                              _ ha, 𝓏               , 𝓖               ]
  rfl
theorem qjE {s y : ℕ} (a : Fin s → ℤ) (ha : 𝒷                  a) :
    qao a (∏ p ∈ 𝓚            y, p) = qdz (𝒬.image           a) y := by
  rw [qlU a _ (fun p hp => (𝓬.mp                hp).2)]
  exact 𝔀                 rfl fun p hp => qls (𝓬.mp                hp).2 a ha
def qe0 (h q c : ℕ) : Finset ℕ := (𝒶            h).filter fun n => n%q=c
theorem qjF (h : ℕ) {q c : ℕ} (hq : 0<q) (hc : c<q) :
    h/q ≤ (qe0 h q c).card ∧ (qe0 h q c).card ≤ h/q+1 := by
  have hlo : (𝒶            (h/q)).card ≤ (qe0 h q c).card := by
    apply 𝓨                            (fun k => q*k+c)
    · intro k hk
      have hh := 𝕜                   q (Č                 (𝒵.mp                hk))
      have hh' : q*k+q ≤ q*(h/q) := by simpa only [ġ           ] using hh
      refine 𝒢.mpr                 ⟨𝒵.mpr                (by
        change q*k+c<h
        have hd : q*(h/q) ≤ h := by simpa only [𝕥           ] using Ā                   h q
        omega), ?_⟩
      simp only [𝕲          , Nat.mul_mod_right, zero_add, 𝓐                hc]
    · intro k _ l _ heq
      exact 𝔳                         hq (𝔤                    heq)
  have hup : (qe0 h q c).card ≤ (𝒶            (h/q+1)).card := by
    apply 𝓨                            (fun n => n/q)
    · intro n hn
      have hh : n/q ≤ h/q := 𝖚                    (𝒵.mp                (𝒢.mp                 hn).1).le
      exact 𝒵.mpr                (by dsimp only; omega)
    · intro n hn m hm heq
      have hnmod := (𝒢.mp                 hn).2
      have hmmod := (𝒢.mp                 hm).2
      have hnform := 𝔓               n q
      have hmform := 𝔓               m q
      change n/q=m/q at heq
      rw [heq, hnmod] at hnform
      rw [hmmod] at hmform
      omega
  simpa only [𝔁                ] using And.intro hlo hup
noncomputable def qew (a : ℤ) (h q : ℕ) [NeZero q] (r : ZMod q) : Finset (Fin h) :=
  𝒬.filter           fun n => (a:ZMod q)+(n:ℕ)=r
theorem qfr (a : ℤ) (h q : ℕ) [NeZero q] (r : ZMod q) :
    h/q ≤ (qew a h q r).card ∧ (qew a h q r).card ≤ h/q+1 := by
  classical
  have hpred (n : ℕ) : (a:ZMod q)+(n:ZMod q)=r ↔ n%q=(r-(a:ZMod q)).val := by
    rw [← eq_sub_iff_add_eq']
    constructor
    · intro he
      simpa only [Ċ               ] using congrArg ZMod.val he
    · intro he
      apply ZMod.val_injective q
      simpa only [Ċ               ] using he
  have hc : (qew a h q r).card = (qe0 h q (r-(a:ZMod q)).val).card := by
    apply 𝕁               (fun (n : Fin h) _ => (n:ℕ))
    · intro n hn
      refine 𝒢.mpr                 ⟨𝒵.mpr                n.isLt, ?_⟩
      exact (hpred n).mp (𝒢.mp                 hn).2
    · intro n _ m _ he
      exact Fin.ext he
    · intro n hn
      obtain ⟨hn, hmod⟩ := 𝒢.mp                 hn
      refine ⟨⟨n, 𝒵.mp                hn⟩, ?_, rfl⟩
      exact 𝒢.mpr                 ⟨𝓉               _, (hpred n).mpr hmod⟩
  rw [hc]
  exact qjF h (NeZero.pos q) (ZMod.val_lt _)
noncomputable def qa5 {s h q : ℕ} (a : Fin s → ℤ) (n : Fin s → Fin h) : Fin s → ZMod q :=
  fun i => (a i:ZMod q)+(n i:ℕ)
theorem qj9 {s h q : ℕ} [NeZero q] (a : Fin s → ℤ) (r : Fin s → ZMod q) :
    (𝒬.filter           fun n : Fin s → Fin h => qa5 a n = r).card =
      ∏ i : Fin s, (qew (a i) h q (r i)).card := by
  classical
  have he : (𝒬.filter           fun n : Fin s → Fin h => qa5 a n = r) =
      ī                (fun i => qew (a i) h q (r i)) := by
    ext n
    simp only [𝒢                , 𝓉              , true_and, Ĭ                   ,
      qew, funext_iff, qa5]
  rw [he, Į                    ]
theorem qka {s h q : ℕ} [NeZero q] (a : Fin s → ℤ)
    (f : (Fin s → ZMod q) → ℝ) (hf : ∀ r, 0≤f r) :
    ((h/q:ℕ):ℝ)^s * (∑ r, f r) ≤ (∑ n : Fin s → Fin h, f (qa5 a n)) ∧
    (∑ n : Fin s → Fin h, f (qa5 a n)) ≤ ((h/q+1:ℕ):ℝ)^s * (∑ r, f r) := by
  classical
  have he : (∑ n : Fin s → Fin h, f (qa5 a n)) =
      ∑ r : Fin s → ZMod q,
        ((𝒬.filter           fun n : Fin s → Fin h => qa5 a n = r).card:ℝ) * f r := by
    rw [← ō                    𝒬           (qa5 (q:=q) a) (fun n => f (qa5 a n))]
    apply 𝒾                rfl
    intro r _
    calc
      _ = ∑ _n ∈ 𝒬.filter           (fun n : Fin s → Fin h => qa5 a n = r), f r := by
        apply 𝒾                rfl
        intro n hn
        rw [(𝒢.mp                 hn).2]
      _ = _ := by simp
  rw [he]
  have hcard (r : Fin s → ZMod q) : ((h/q:ℕ):ℝ)^s ≤
      ((𝒬.filter           fun n : Fin s → Fin h => qa5 a n = r).card:ℝ) ∧
      ((𝒬.filter           fun n : Fin s → Fin h => qa5 a n = r).card:ℝ) ≤
        ((h/q+1:ℕ):ℝ)^s := by
    rw [qj9, 𝔐            ]
    constructor
    · calc
        _ = ∏ _i : Fin s, ((h/q:ℕ):ℝ) := by simp
        _ ≤ _ := 𝓈                   (fun _ _ => by positivity) fun i _ => by
          exact_mod_cast (qfr (a i) h q (r i)).1
    · calc
        _ ≤ ∏ _i : Fin s, ((h/q+1:ℕ):ℝ) :=
          𝓈                   (fun _ _ => by positivity) fun i _ => by
            exact_mod_cast (qfr (a i) h q (r i)).2
        _ = _ := by simp
  simp only [𝓁             ]
  exact ⟨𝒴                 fun r _ => mul_le_mul_of_nonneg_right (hcard r).1 (hf r),
    𝒴                 fun r _ => mul_le_mul_of_nonneg_right (hcard r).2 (hf r)⟩
def qt {s h : ℕ} (a : Fin s → ℤ) (n : Fin s → Fin h) : Fin s → ℤ :=
  fun i => a i + (n i:ℕ)
theorem qjG {s h : ℕ} (a : Fin s → ℤ) {i j : Fin s} (hij : i≠j) :
    (𝒬.filter           fun n : Fin s → Fin h => qt a n i = qt a n j).card ≤
      h^(s-1) := by
  classical
  have hc : 𝕷            {k : Fin s // k ≠ j} = s-1 := by
    rw [ĭ                         ]
    simp
  calc
    _ ≤ (𝒬           : Finset ({k : Fin s // k ≠ j} → Fin h)).card := by
      apply 𝓨                            (fun n k => n k.val)
      · intro n _
        exact 𝓉               _
      · intro n hn m hm he
        have hi := congrFun he ⟨i, hij⟩
        have hn' := (𝒢.mp                 hn).2
        have hm' := (𝒢.mp                 hm).2
        funext k
        by_cases hk : k=j
        · subst k
          unfold qt at hn' hm'
          have hci : (n i:ℕ)=(m i:ℕ) := congrArg Fin.val hi
          apply Fin.ext
          omega
        · exact congrFun he ⟨k, hk⟩
    _ = _ := by simp only [𝓏               , İ               , 𝓖               , hc]
theorem qiK {s h : ℕ} (a : Fin s → ℤ) :
    (𝒬.filter           fun n : Fin s → Fin h => ¬ 𝒷                  (qt a n)).card ≤
      s^2 * h^(s-1) := by
  classical
  let pairs : Finset (Fin s × Fin s) := 𝒬.filter           fun ij => ij.1 ≠ ij.2
  let bad (ij : Fin s × Fin s) := 𝒬.filter           fun n : Fin s → Fin h =>
    qt a n ij.1 = qt a n ij.2
  have hsub : (𝒬.filter           fun n : Fin s → Fin h => ¬ 𝒷                  (qt a n)) ⊆
      pairs.biUnion bad := by
    intro n hn
    have hni := (𝒢.mp                 hn).2
    simp only [𝒷                 , not_forall] at hni
    obtain ⟨i, j, he, hne⟩ := hni
    exact 𝖔.mpr                  ⟨(i,j), 𝒢.mpr                 ⟨𝓉               _, hne⟩,
      𝒢.mpr                 ⟨𝓉               _, he⟩⟩
  calc
    _ ≤ (pairs.biUnion bad).card := 𝔈                   hsub
    _ ≤ pairs.card * h^(s-1) := Finset.card_biUnion_le_card_mul pairs bad _ fun ij hij =>
      qjG a (𝒢.mp                 hij).2
    _ ≤ s^2 * h^(s-1) := Nat.mul_le_mul_right _ (by
      calc
        pairs.card ≤ (𝒬           : Finset (Fin s × Fin s)).card := Finset.card_filter_le _ _
        _ = _ := by simp [pow_two])
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
noncomputable def qh {s h : ℕ} (a : Fin s → ℤ) : Finset (Fin s → Fin h) :=
  𝒬.filter           fun n => 𝒷                  (qt a n)
noncomputable def qb3 {s h : ℕ} (a : Fin s → ℤ) (q : ℕ) : ℝ :=
  (∑ n : Fin s → Fin h, qao (qt a n) q)/(h:ℝ)^s
noncomputable def q9 {s h : ℕ} (a : Fin s → ℤ) (q : ℕ) : ℝ :=
  (∑ n ∈ qh (h:=h) a, qao (qt a n) q)/(h:ℝ)^s
noncomputable def qaH {s h : ℕ} (a : Fin s → ℤ) : ℝ :=
  (∑ n ∈ qh (h:=h) a, qay (𝒬.image           (qt a n)))/(h:ℝ)^s
theorem qlt {s h q : ℕ} [NeZero q] (a : Fin s → ℤ) (n : Fin s → Fin h) :
    qao (qt a n) q = qO (qa5 (q:=q) a n) := by
  rw [qcq]
  congr 1
  funext i
  simp only [qt, qa5, Int.cast_add, Int.cast_natCast]
theorem qfs {s h q : ℕ} [NeZero q] (hh : 0<h) (hq : q≤h)
    (a : Fin s → ℤ) :
    (1-(q:ℝ)/h)^s ≤ qb3 (h:=h) a q ∧
    qb3 (h:=h) a q ≤ (1+(q:ℝ)/h)^s := by
  have hhR : (0:ℝ)<h := by exact_mod_cast hh
  have hqR : (q:ℝ)≤h := by exact_mod_cast hq
  have hdiv : ((h/q:ℕ):ℝ)*(q:ℝ) ≤ h := by exact_mod_cast Ā                   h q
  have hfloor : (h:ℝ)-(q:ℝ) ≤ ((h/q:ℕ):ℝ)*(q:ℝ) := by
    have he := 𝔓               h q
    have hm := 𝓹          h (NeZero.pos q)
    have heR : ((h/q:ℕ):ℝ)*(q:ℝ)+(h%q:ℕ)=h := by
      exact_mod_cast (by simpa only [𝕥           ] using he : h/q*q+h%q=h)
    have hmR : ((h%q:ℕ):ℝ)<q := by exact_mod_cast hm
    linarith
  have hb := qka (h:=h) a (@qO s q _) qcr
  rw [qje] at hb
  simp_rw [← qlt] at hb
  unfold qb3
  constructor
  · calc
      _ = ((h:ℝ)-(q:ℝ))^s/(h:ℝ)^s := by rw [← div_pow]; congr 1; field_simp
      _ ≤ (((h/q:ℕ):ℝ)*(q:ℝ))^s/(h:ℝ)^s := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hqR) hfloor s) (by positivity)
      _ ≤ _ := by rw [mul_pow]; exact div_le_div_of_nonneg_right hb.1 (by positivity)
  · calc
      _ ≤ (((h/q+1:ℕ):ℝ)*(q:ℝ))^s/(h:ℝ)^s := by
        rw [mul_pow]; exact div_le_div_of_nonneg_right hb.2 (by positivity)
      _ ≤ ((h:ℝ)+(q:ℝ))^s/(h:ℝ)^s := div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by push_cast; nlinarith) s) (by positivity)
      _ = _ := by rw [← div_pow]; congr 1; field_simp
theorem qd9 {s h q : ℕ} [NeZero q] (a : Fin s → ℤ) :
    q9 (h:=h) a q ≤ qb3 (h:=h) a q := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply 𝕓                                     (Finset.filter_subset _ _)
  intro n _ _
  rw [qcq]
  exact qcr _
theorem qgf {s h q : ℕ} [NeZero q] (hh : 0<h)
    (a : Fin s → ℤ) :
    qb3 (h:=h) a q - q9 (h:=h) a q ≤
      (s:ℝ)^2*(q:ℝ)^s/(h:ℝ) := by
  classical
  by_cases hs : s=0
  · subst s
    have hall : qh (h:=h) a = 𝒬           := by
      ext n
      simp [qh, 𝒷                 ]
    simp [qb3, q9, hall]
  have hhR : (0:ℝ)<h := by exact_mod_cast hh
  have hsum := ŋ                                    (𝒬           : Finset (Fin s → Fin h))
    (fun n => 𝒷                  (qt a n)) (fun n => qao (qt a n) q)
  have hb : (∑ n ∈ 𝒬.filter           (fun n : Fin s → Fin h => ¬𝒷                  (qt a n)),
      qao (qt a n) q) ≤ (s:ℝ)^2*(h:ℝ)^(s-1)*(q:ℝ)^s := by
    calc
      _ ≤ ((𝒬.filter           fun n : Fin s → Fin h => ¬𝒷                  (qt a n)).card:ℝ) *
          (q:ℝ)^s := by
        simpa only [nsmul_eq_mul] using ŉ                        _ _ ((q:ℝ)^s) (fun n _ => by
          rw [qcq]
          exact qjD _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast qiK (h:=h) a)
        (by positivity)
  unfold qb3 q9 qh
  rw [← sub_div]
  calc
    _ ≤ ((s:ℝ)^2*(h:ℝ)^(s-1)*(q:ℝ)^s)/(h:ℝ)^s := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [hsum]
    _ = _ := by
      have hp : (h:ℝ)^s=(h:ℝ)^(s-1)*(h:ℝ) := by
        rw [← pow_succ]; congr 1; omega
      rw [hp]
      field_simp
noncomputable def qbo (s h q : ℕ) : ℝ :=
  |(1-(q:ℝ)/h)^s-1| + |(1+(q:ℝ)/h)^s-1| + (s:ℝ)^2*(q:ℝ)^s/h
theorem qgY {s h q : ℕ} [NeZero q] (hh : 0<h) (hq : q≤h)
    (a : Fin s → ℤ) :
    |q9 (h:=h) a q-1| ≤ qbo s h q := by
  have hb := qfs hh hq a
  have hd := qgf (q:=q) hh a
  have hle := qd9 (q:=q) (h:=h) a
  unfold qbo
  apply abs_le.mpr
  constructor
  · have hl := neg_abs_le ((1-(q:ℝ)/h)^s-1)
    have hpos := abs_nonneg ((1+(q:ℝ)/h)^s-1)
    linarith
  · have hu := le_abs_self ((1+(q:ℝ)/h)^s-1)
    have hpos := abs_nonneg ((1-(q:ℝ)/h)^s-1)
    have hnn : 0≤(s:ℝ)^2*(q:ℝ)^s/h := by positivity
    linarith
noncomputable def qG (s M y : ℕ) : ℝ :=
  2*((s:ℝ)^2*(2:ℝ)^s)/(y:ℝ) +
    4*(s:ℝ)*((s*(s-1):ℕ):ℝ)*𝒜        M/((y:ℝ)*𝒜        y)
theorem qhR {s M y : ℕ} (a : Fin s → ℤ)
    (ha : 𝒷                  a) (hy : 1<y)
    (hd : ∀ i j, (a i-a j).natAbs ≤ M) :
    qbe (𝒬.image           a) y ≤ qG s M y := by
  have hc : (𝒬.image           a).card=s := by
    rw [𝓋                              _ ha, 𝓏               , 𝓖               ]
  have hb := qlr (𝒬.image           a) (M:=M) (by
    intro x hx z hz
    obtain ⟨i, _, rfl⟩ := 𝒿.mp                hx
    obtain ⟨j, _, rfl⟩ := 𝒿.mp                hz
    exact hd i j)
  rw [hc] at hb
  have hl : 𝒜        (qaz (𝒬.image           a)) ≤
      ((s*(s-1):ℕ):ℝ)*𝒜        M := by
    rw [← 𝔜           ]
    apply 𝒽              
    · exact_mod_cast qgu (𝒬.image           a)
    · exact_mod_cast hb
  unfold qbe qG
  rw [hc]
  apply add_le_add le_rfl
  calc
    _ ≤ 4*(s:ℝ)*(((s*(s-1):ℕ):ℝ)*𝒜        M)/((y:ℝ)*𝒜        y) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl (by positivity))
        (mul_nonneg (by positivity) (𝒳               (by exact_mod_cast (show 1≤y by omega))))
    _ = _ := by ring
def qcs {s h : ℕ} (a : Fin s → ℤ) (M : ℕ) : Prop :=
  ∀ (n : Fin s → Fin h) i j, (qt a n i-qt a n j).natAbs ≤ M
theorem qgI (s : ℕ) {M y : ℕ} (hM : 0<M) (hy : 1<y) :
    0 ≤ qG s M y := by
  have hlogM : 0≤𝒜        (M:ℝ) := 𝒳               (by exact_mod_cast hM)
  have hlogy : 0≤𝒜        (y:ℝ) := 𝒳               (by exact_mod_cast (show 1≤y by omega))
  unfold qG
  positivity
theorem qgZ {s h M y : ℕ} (a : Fin s → ℤ)
    (hy : 1<y) (hys : 2*s≤y) (hd : qcs (h:=h) a M)
    (hB : qG s M y≤1) :
    |qaH (h:=h) a-q9 (h:=h) a (primorial y)| ≤
      2*qG s M y*q9 (h:=h) a (primorial y) := by
  classical
  let : NeZero (primorial y) := ⟨(primorial_pos y).ne'⟩
  have hpoint (n : Fin s → Fin h) (hn : n∈qh a) :
      |qay (𝒬.image           (qt a n))-qao (qt a n) (primorial y)| ≤
      2*qG s M y*qao (qt a n) (primorial y) := by
    have hi := (𝒢.mp                 hn).2
    have hc : (𝒬.image           (qt a n)).card=s := by
      rw [𝓋                              _ hi, 𝓏               , 𝓖               ]
    have hut := qhR (qt a n) hi hy (hd n)
    have ht := ql9 (𝒬.image           (qt a n)) hy (by simpa only [hc] using hys)
      (hut.trans hB)
    have hp : 0 ≤ qao (qt a n) (primorial y) := by
      rw [qcq]
      exact qcr _
    rw [qeO _ hy (by simpa only [hc] using hys),
      ← qjE _ hi, ← primorial_eq_prod_primesLE]
    calc
      _ = qao (qt a n) (primorial y)*|qcC (𝒬.image           (qt a n)) y-1| := by
        rw [← mul_sub_one, abs_mul, abs_of_nonneg hp]
      _ ≤ qao (qt a n) (primorial y)*(2*qG s M y) :=
        mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left hut (by norm_num))) hp
      _ = _ := by ring
  unfold qaH q9
  rw [← sub_div, abs_div, abs_of_nonneg (by positivity : 0≤(h:ℝ)^s), ← 𝓩                     ]
  calc
    _ ≤ (∑ n ∈ qh a, |qay (𝒬.image           (qt a n))-
        qao (qt a n) (primorial y)|)/(h:ℝ)^s :=
      div_le_div_of_nonneg_right (𝓱                         _ _) (by positivity)
    _ ≤ (∑ n ∈ qh a, 2*qG s M y*
        qao (qt a n) (primorial y))/(h:ℝ)^s :=
      div_le_div_of_nonneg_right (𝒴                 hpoint) (by positivity)
    _ = _ := by rw [← 𝓁             ]; ring
theorem qk3 {s h M y : ℕ} (a : Fin s → ℤ) (hh : 0<h)
    (hM : 0<M) (hy : 1<y) (hys : 2*s≤y) (hd : qcs (h:=h) a M)
    (hB : qG s M y≤1) (hq : primorial y≤h) :
    |qaH (h:=h) a-1| ≤ qbo s h (primorial y) +
      2*qG s M y*(1+(primorial y:ℝ)/h)^s := by
  let : NeZero (primorial y) := ⟨(primorial_pos y).ne'⟩
  have hb := qgI s hM hy
  calc
    _ ≤ |qaH (h:=h) a-q9 (h:=h) a (primorial y)| +
        |q9 (h:=h) a (primorial y)-1| := abs_sub_le _ _ _
    _ ≤ 2*qG s M y*q9 (h:=h) a (primorial y) +
        qbo s h (primorial y) := add_le_add
      (qgZ a hy hys hd hB) (qgY hh hq a)
    _ ≤ 2*qG s M y*(1+(primorial y:ℝ)/h)^s +
        qbo s h (primorial y) := add_le_add_left
      (mul_le_mul_of_nonneg_left ((qd9 (q:=primorial y) a).trans (qfs hh hq a).2)
        (show 0 ≤ 2*qG s M y from mul_nonneg (by norm_num) hb)) _
    _ = _ := by ring
noncomputable def qaX (s : ℕ) : ℝ := 2*((s:ℝ)+1)*𝒜        4
noncomputable def q2 (s h : ℕ) : ℕ := ⌊𝒜        h/qaX s⌋₊
theorem qbQ (s : ℕ) : 0<qaX s := by
  unfold qaX
  positivity
theorem qcz (s : ℕ) : Tendsto (q2 s) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Tendsto.atTop_div_const (qbQ s)
    (𝓡.comp                      tendsto_natCast_atTop_atTop))
theorem qhS (s : ℕ) :
    Tendsto (fun h : ℕ => (q2 s h:ℝ)/𝒜        h) atTop (𝓝 (1/qaX s)) := by
  have hh := (tendsto_nat_floor_mul_div_atTop (a:=1/qaX s)
    (one_div_nonneg.mpr (qbQ s).le)).comp
    (𝓡.comp                      (tendsto_natCast_atTop_atTop (R:=ℝ)))
  simpa only [q2, one_div_mul_eq_div, 𝕘                ] using hh
theorem qg0 (s : ℕ) :
    Tendsto (fun h : ℕ => 𝒜        h/(q2 s h:ℝ)) atTop (𝓝 (qaX s)) := by
  simpa only [inv_div, one_div, inv_inv] using (qhS s).inv₀
    (one_div_ne_zero (qbQ s).ne')
theorem qe1 (s : ℕ) {h : ℕ} (hh : 0<h) :
    (primorial (q2 s h):ℝ)^(s+1) ≤ (h:ℝ)^(1/2:ℝ) := by
  have hhR : (0:ℝ)<h := by exact_mod_cast hh
  have hlog : 0≤𝒜        (h:ℝ) := 𝒳               (by exact_mod_cast hh)
  have hfloor := 𝔫            (div_nonneg hlog (qbQ s).le)
  change (q2 s h:ℝ) ≤ 𝒜        h/qaX s at hfloor
  have hb := (le_div_iff₀ (qbQ s)).mp hfloor
  have hexp : ((q2 s h:ℝ)*((s:ℝ)+1))*𝒜        4 ≤ 𝒜        h*(1/2) := by
    unfold qaX at hb
    nlinarith
  calc
    _ ≤ ((4:ℝ)^(q2 s h))^(s+1) := pow_le_pow_left₀ (by positivity)
      (by exact_mod_cast primorial_le_four_pow (q2 s h)) _
    _ = 𝒞        (((q2 s h:ℝ)*((s:ℝ)+1))*𝒜        4) := by
      rw [← pow_mul, ← Ġ            (by norm_num : (0:ℝ)<4), ← 𝔹               ]
      rw [𝖂           ]
      push_cast
      congr 1
    _ ≤ _ := by rw [𝓶                    hhR]; exact 𝓴.mpr               hexp
theorem qco (s r : ℕ) (hr : r ≤ s+1) :
    Tendsto (fun h : ℕ => (primorial (q2 s h):ℝ)^r/(h:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun h : ℕ => (h:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Filter.Eventually.of_forall fun h => by positivity
  · filter_upwards [eventually_ge_atTop 1] with h hh
    have hhR : (0:ℝ)<h := by exact_mod_cast hh
    calc
      _ ≤ (primorial (q2 s h):ℝ)^(s+1)/(h:ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast (𝖙                   
          (primorial_pos (q2 s h)) hr)) hhR.le
      _ ≤ (h:ℝ)^(1/2:ℝ)/(h:ℝ) := div_le_div_of_nonneg_right
        (qe1 s (by omega)) hhR.le
      _ = _ := by
        have he := 𝕻             hhR (1/2:ℝ) 1
        norm_num only [𝔴            , show (1/2:ℝ)-1=-(1/2) by norm_num] at he
        exact he.symm
theorem qbH (s : ℕ) :
    Tendsto (fun h : ℕ => (primorial (q2 s h):ℝ)/(h:ℝ)) atTop (𝓝 0) := by
  simpa only [pow_one] using qco s 1 (by omega)
theorem qfG (s : ℕ) {K : ℕ} (hK : 0<K) :
    Tendsto (fun h : ℕ => 𝒜        (K*h:ℕ)/(q2 s h:ℝ)) atTop (𝓝 (qaX s)) := by
  have hy := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (qcz s)
  have hz : Tendsto (fun h : ℕ => 𝒜        (K:ℝ)/(q2 s h:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, div_eq_mul_inv, Pi.inv_apply, 𝕏                  ] using hy.inv_tendsto_atTop.const_mul (𝒜        (K:ℝ))
  have ht := hz.add (qg0 s)
  rw [zero_add] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 1] with h hh
  rw [𝔬           , Ğ            (by exact_mod_cast hK.ne') (by exact_mod_cast (show h≠0 by omega)), add_div]
theorem qc9 (s : ℕ) {K : ℕ} (hK : 0<K) :
    Tendsto (fun h : ℕ => qG s (K*h) (q2 s h)) atTop (𝓝 0) := by
  have hy := tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp (qcz s)
  have hl := 𝓡.comp                      hy
  have ht := (hy.inv_tendsto_atTop.const_mul (2*((s:ℝ)^2*(2:ℝ)^s))).add
    (((qfG s hK).mul hl.inv_tendsto_atTop).const_mul
      (4*(s:ℝ)*((s*(s-1):ℕ):ℝ)))
  simp only [mul_zero, add_zero] at ht
  convert ht using 1
  ext h
  unfold qG
  simp only [div_eq_mul_inv, mul_inv_rev, Pi.inv_apply, 𝕏                  ]
  ring
theorem qiL (s : ℕ) :
    Tendsto (fun h : ℕ => qbo s h (primorial (q2 s h))) atTop (𝓝 0) := by
  have hq := qbH s
  have hl := ((tendsto_const_nhds (x:=(1:ℝ)).sub hq).pow s).sub (tendsto_const_nhds (x:=(1:ℝ)))
  have hu := ((tendsto_const_nhds (x:=(1:ℝ)).add hq).pow s).sub (tendsto_const_nhds (x:=(1:ℝ)))
  have hd := (qco s s (by omega)).const_mul ((s:ℝ)^2)
  have ht := (hl.abs.add hu.abs).add hd
  simp only [sub_zero, one_pow, sub_self, add_zero, abs_zero, mul_zero] at ht
  convert ht using 1
  ext h
  unfold qbo
  ring
noncomputable def qjH (s K h : ℕ) : ℝ :=
  qbo s h (primorial (q2 s h)) +
    2*qG s (K*h) (q2 s h)*
      (1+(primorial (q2 s h):ℝ)/h)^s
theorem qjI (s : ℕ) {K : ℕ} (hK : 0<K) :
    Tendsto (qjH s K) atTop (𝓝 0) := by
  have ht := (qiL s).add
    (((qc9 s hK).const_mul 2).mul
      ((tendsto_const_nhds (x:=(1:ℝ))).add (qbH s) |>.pow s))
  simp only [mul_zero, zero_mul, add_zero] at ht
  exact ht
theorem qgg (s : ℕ) {K : ℕ} (hK : 0<K) :
    ∀ᶠ h : ℕ in atTop, ∀ a : Fin s → ℤ, qcs (h:=h) a (K*h) →
      |qaH (h:=h) a-1| ≤ qjH s K h := by
  have hB := (qc9 s hK).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  have hq := (qbH s).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [eventually_ge_atTop 1, (qcz s).eventually_ge_atTop 2,
      (qcz s).eventually_ge_atTop (2*s), hB, hq] with h hh hy hys hB hq
  intro a hd
  have hqh : primorial (q2 s h) ≤ h := by
    have hhR : (0:ℝ)<h := by exact_mod_cast hh
    have ht := (div_lt_one hhR).mp hq
    exact_mod_cast ht.le
  exact qk3 a (by omega) (Nat.mul_pos hK (by omega)) (by omega) hys hd hB.le hqh
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
theorem qca (s : ℝ) (n : ℕ) :
    0 ≤ 𝓫                              n / ((n:ℝ)^s*𝒜        n) := by
  positivity
theorem qg1 (s : ℝ) (n : ℕ) :
    𝓫                              n / ((n:ℝ)^s*𝒜        n) ≤ 1/(n:ℝ)^s := by
  by_cases hn : n≤1
  · interval_cases n <;> simp
    positivity
  have hnR : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hlog : 0<𝒜        (n:ℝ) := 𝔇            hnR
  have hpow : 0<(n:ℝ)^s := 𝓆                    (by linarith) _
  calc
    _ ≤ 𝒜        (n:ℝ)/((n:ℝ)^s*𝒜        n) :=
      div_le_div_of_nonneg_right đ                                     (mul_pos hpow hlog).le
    _ = _ := by field_simp
theorem qin (X : ℕ) {s : ℝ} (hs : 1<s) :
    (∑ p ∈ 𝓚            X, 1/(p:ℝ)^s) ≤ 𝒜        (riemannZeta (s:ℂ)).re := by
  have hsum : Summable (fun n : ℕ => 𝓫                              n / ((n:ℝ)^s*𝒜        n)) :=
    (𝕪.mpr                              hs).of_nonneg_of_le
      (qca s) (qg1 s)
  rw [log_riemannZeta_eq hs]
  calc
    _ = ∑ p ∈ 𝓚            X, 𝓫                              p / ((p:ℝ)^s*𝒜        p) := by
      apply 𝒾                rfl
      intro p hp
      have hpP := (𝓬.mp                hp).2
      have hl : 𝒜        (p:ℝ)≠0 := (𝔇            (by exact_mod_cast hpP.one_lt)).ne'
      rw [Ē                                          hpP]
      field_simp
    _ ≤ _ := Summable.sum_le_tsum _ (fun n _ => qca s n) hsum
theorem qkc (X : ℕ) (hX : 2≤X) :
    (∑ p ∈ 𝓚            X, (1:ℝ)/p) ≤
      𝒞        1*𝒜        (riemannZeta ((1+1/𝒜        X:ℝ):ℂ)).re := by
  have hlog : 0<𝒜        (X:ℝ) := 𝔇            (by exact_mod_cast hX)
  have hs : 1<(1:ℝ)+1/𝒜        X := lt_add_of_pos_right 1 (one_div_pos.mpr hlog)
  calc
    _ ≤ ∑ p ∈ 𝓚            X, 𝒞        1*(1/(p:ℝ)^(1+1/𝒜        X)) := by
      apply 𝒴                
      intro p hp
      have hpP := (𝓬.mp                hp).2
      have hpX := (𝓬.mp                hp).1
      have hp0 : (0:ℝ)<p := by exact_mod_cast hpP.pos
      have hpY : 𝒜        (p:ℝ)≤𝒜        (X:ℝ) := 𝒽               hp0 (by exact_mod_cast hpX)
      have he : (p:ℝ)^(1/𝒜        X:ℝ) ≤ 𝒞        1 := by
        rw [𝓶                    hp0]
        apply 𝓴.mpr              
        simpa only [mul_one_div] using (div_le_one hlog).mpr hpY
      calc
        _ = (p:ℝ)^(1/𝒜        X:ℝ)/(p:ℝ)^(1+1/𝒜        X:ℝ) := by
          rw [𝓔             hp0, 𝔴            ]
          field_simp
        _ ≤ 𝒞        1/(p:ℝ)^(1+1/𝒜        X:ℝ) := div_le_div_of_nonneg_right he (by positivity)
        _ = _ := by ring
    _ = 𝒞        1*(∑ p ∈ 𝓚            X, 1/(p:ℝ)^(1+1/𝒜        X:ℝ)) := by rw [𝓁             ]
    _ ≤ _ := mul_le_mul_of_nonneg_left (qin X hs) (𝓙            _).le
theorem qc5 :
    ∀ᶠ X : ℕ in atTop, (∑ p ∈ 𝓚            X, (1:ℝ)/p) ≤
      𝒞        1*(1+𝒜        (𝒜        X)) := by
  have hlog := 𝓡.comp                      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx : Tendsto (fun X : ℕ => (1:ℝ)+1/𝒜        X) atTop (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [one_div, add_zero, Pi.inv_apply, 𝕘                ] using tendsto_const_nhds.add hlog.inv_tendsto_atTop
    · filter_upwards [eventually_ge_atTop 2] with X hX
      exact lt_add_of_pos_right 1 (one_div_pos.mpr (𝔇            (by exact_mod_cast hX)))
  have hζ : Tendsto (fun s : ℝ => 𝒜        (riemannZeta (s:ℂ)).re + 𝒜        (s-1))
      (𝓝[>] 1) (𝓝 0) :=
    log_riemannZeta_add_log_sub_isLittleO_ofReal.tendsto_zero_of_tendsto tendsto_const_nhds
  have hb := (hζ.comp hx).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))
  filter_upwards [hb, eventually_ge_atTop 2] with X hζX hX
  have he : 𝒜        (riemannZeta ((1+1/𝒜        X:ℝ):ℂ)).re ≤ 1+𝒜        (𝒜        X) := by
    dsimp only [𝕏                  ] at hζX
    rw [add_sub_cancel_left, one_div, ğ           ] at hζX
    simp only [one_div] at *
    linarith
  exact (qkc X hX).trans (mul_le_mul_of_nonneg_left he (𝓙            _).le)
open Asymptotics
theorem qkE :
    ∃ c>0, ∃ ε>0, ∀ z : ℂ, z≠0 → ‖z‖<ε →
      ‖z*riemannZeta (1+z)-1‖ ≤ c*‖z‖ := by
  obtain ⟨c,hc,hbound⟩ := (differentiable_riemannZeta₁ 1).isBigO_sub.exists_pos
  have hb := hbound.bound
  rw [Metric.eventually_nhds_iff] at hb
  obtain ⟨ε,hε,hεb⟩ := hb
  refine ⟨c,hc,ε,hε,fun z hz hze => ?_⟩
  have hs : (1:ℂ)+z≠1 := by simpa using hz
  have ht := @hεb (1+z) (by simpa only [dist_eq_norm, add_sub_cancel_left] using hze)
  have he : z*riemannZeta (1+z) = riemannZeta₁ (1+z) := by
    rw [riemannZeta_eq_inv_sub_mul hs, add_sub_cancel_left, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
  simpa only [riemannZeta₁_one, add_sub_cancel_left, he] using ht
theorem qhJ :
    ∃ c>0, ∃ ε>0, ∀ z : ℂ, z≠0 → ‖z‖<ε →
      ‖z*riemannZeta (1+z)-1‖ ≤ c*‖z‖ ∧
      1/2 ≤ ‖z*riemannZeta (1+z)‖ ∧ ‖z*riemannZeta (1+z)‖ ≤ 3/2 := by
  obtain ⟨c,hc,ε,hε,hb⟩ := qkE
  refine ⟨c,hc,min ε (1/(2*c)), lt_min hε (by positivity), fun z hz hze => ?_⟩
  have he := hb z hz (hze.trans_le (min_le_left _ _))
  have hzbound : c*‖z‖<1/2 := by
    have hh := hze.trans_le (min_le_right _ _)
    have hm := (lt_div_iff₀ (show 0<2*c by positivity)).mp hh
    nlinarith
  refine ⟨he,?_,?_⟩
  · have ht := norm_sub_norm_le (1:ℂ) (z*riemannZeta (1+z))
    rw [norm_one, norm_sub_rev] at ht
    linarith
  · have ht := norm_sub_norm_le (z*riemannZeta (1+z)) (1:ℂ)
    rw [norm_one] at ht
    linarith
theorem qdS {ι : Type*} (s : Finset ι) (f g : ι → ℂ)
    (B e : ι → ℝ) (hB : ∀ i∈s, 1≤B i)
    (hf : ∀ i∈s, ‖f i‖≤B i) (hg : ∀ i∈s, ‖g i‖≤B i)
    (he : ∀ i∈s, ‖f i-g i‖≤e i) :
    ‖(∏ i∈s, f i)-(∏ i∈s, g i)‖ ≤ (∏ i∈s, B i)*(∑ i∈s, e i) := by
  classical
  induction s using 𝓜                   with
  | empty => simp
  | @insert a s ha ih =>
    have hBas : ∀ i∈s, 1≤B i := fun i hi => hB i (𝓀                        hi)
    have hfs : ∀ i∈s, ‖f i‖≤B i := fun i hi => hf i (𝓀                        hi)
    have hgs : ∀ i∈s, ‖g i‖≤B i := fun i hi => hg i (𝓀                        hi)
    have hes : ∀ i∈s, ‖f i-g i‖≤e i := fun i hi => he i (𝓀                        hi)
    have hBa := hB a (𝓎                      _ _)
    have hga := hg a (𝓎                      _ _)
    have hea := he a (𝓎                      _ _)
    have hea0 : 0≤e a := (norm_nonneg _).trans hea
    have hprod0 : 0≤∏ i∈s, B i := 𝔨                  (fun i hi => (hBas i hi).trans' zero_le_one)
    have hsum0 : 0≤∑ i∈s, e i := 𝓗                 fun i hi => (norm_nonneg _).trans (hes i hi)
    have hprod : ‖∏ i∈s, f i‖≤∏ i∈s, B i := by
      rw [norm_prod]
      exact 𝓈                   (fun i _ => norm_nonneg _) hfs
    have hi := ih hBas hfs hgs hes
    simp only [𝓅                  ha, 𝔰                 ha]
    calc
      _ = ‖(f a-g a)*(∏ i∈s, f i)+g a*((∏ i∈s, f i)-(∏ i∈s, g i))‖ := by congr 1; ring
      _ ≤ ‖f a-g a‖*‖∏ i∈s, f i‖+‖g a‖*‖(∏ i∈s, f i)-(∏ i∈s, g i)‖ := by
        simpa only [norm_mul] using norm_add_le ((f a-g a)*(∏ i∈s, f i)) (g a*((∏ i∈s, f i)-(∏ i∈s, g i)))
      _ ≤ e a*(∏ i∈s, B i)+B a*((∏ i∈s, B i)*(∑ i∈s, e i)) := by
        gcongr
      _ ≤ (B a*(∏ i∈s, B i))*(e a+∑ i∈s, e i) := by
        nlinarith [mul_nonneg hea0 hprod0, mul_nonneg (sub_nonneg.mpr hBa) (mul_nonneg hea0 hprod0)]
theorem qlu {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    {B e : ℝ} (hB : 1≤B) (hf : ∀ i∈s, ‖f i‖≤B) (he : ∀ i∈s, ‖f i-1‖≤e) :
    ‖(∏ i∈s, f i)-1‖ ≤ B^s.card*(s.card*e) := by
  simpa only [𝓳                , 𝓊               , nsmul_eq_mul, ŝ                    , one_pow]
    using qdS s f (fun _ => 1) (fun _ => B) (fun _ => e)
      (fun _ _ => hB) hf (by simpa using fun _ _ => hB) he
noncomputable def qaI {ι : Type*} (s : Finset ι) : Finset (Finset ι) := by
  classical
  exact s.powerset.erase ∅
theorem qey {ι : Type*} {s S : Finset ι} :
    S∈qaI s ↔ S.Nonempty ∧ S⊆s := by
  classical
  simp [qaI, 𝕫                           ]
theorem qjJ {ι : Type*} {s : Finset ι} (hs : s.Nonempty) :
    (∑ S∈qaI s, (-1:ℤ)^S.card) = -1 := by
  classical
  have h := Ŏ                    s.powerset (fun S => (-1:ℤ)^S.card) (Finset.empty_mem_powerset s)
  rw [ń                                                hs] at h
  simpa only [Finset.card_empty, pow_zero, add_eq_zero_iff_eq_neg, qaI] using h
theorem qkw {ι : Type*} (s : Finset ι) (f : ι → ℤ) {c : ℂ} (hc : c≠0) :
    (∏ i∈s, c^(f i)) = c^(∑ i∈s, f i) := by
  classical
  induction s using 𝓜                   with
  | empty => simp
  | @insert a s ha ih => simp only [𝓅                  ha, 𝔰                 ha, zpow_add₀ hc, ih]
theorem qlV {a : ℂ} (ha : 1/2≤‖a‖) : ‖a⁻¹-1‖≤2*‖a-1‖ := by
  have ha0 : a≠0 := norm_pos_iff.mp (by linarith)
  have he : a⁻¹-1 = -(a-1)/a := by field_simp; ring
  rw [he, norm_div, norm_neg]
  apply (div_le_iff₀ (by linarith : 0<‖a‖)).mpr
  nlinarith [norm_nonneg (a-1)]
noncomputable def qz (u : ℝ) : ℂ := 1+Complex.I*(u:ℂ)
@[simp] theorem qlO (u : ℝ) : (qz u).re=1 := by simp [qz]
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
theorem qiM {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    {e : ℝ} (he : 0≤e) (hf : ∀ i∈s, ‖f i‖≤2) (hd : ∀ i∈s, ‖f i-1‖≤e) :
    ‖(∏ i∈s, f i)-1-(∑ i∈s, (f i-1))‖ ≤ (s.card:ℝ)^2*2^s.card*e^2 := by
  classical
  induction s using 𝓜                   with
  | empty => simp
  | @insert a s ha ih =>
    have hfs : ∀ i∈s, ‖f i‖≤2 := fun i hi => hf i (𝓀                        hi)
    have hds : ∀ i∈s, ‖f i-1‖≤e := fun i hi => hd i (𝓀                        hi)
    have hfa := hf a (𝓎                      _ _)
    have hda := hd a (𝓎                      _ _)
    have hi := ih hfs hds
    have hsum : ‖∑ i∈s, (f i-1)‖≤ s.card*e := by
      exact (norm_sum_le _ _).trans (by simpa using 𝒴                 hds)
    have hcard : 0≤(s.card:ℝ) := 𝒸               _
    have hpow : (1:ℝ)≤2^s.card := one_le_pow₀ (by norm_num)
    simp only [𝓅                  ha, 𝔰                 ha, Finset.card_insert_of_notMem ha,
      𝖉           , 𝔉           , pow_succ]
    calc
      _ = ‖f a*((∏ i∈s, f i)-1-(∑ i∈s, (f i-1)))+(f a-1)*(∑ i∈s, (f i-1))‖ := by congr 1; ring
      _ ≤ ‖f a‖*‖(∏ i∈s, f i)-1-(∑ i∈s, (f i-1))‖+‖f a-1‖*‖∑ i∈s, (f i-1)‖ := by
        simpa only [norm_mul] using norm_add_le (f a*((∏ i∈s, f i)-1-(∑ i∈s, (f i-1)))) ((f a-1)*(∑ i∈s, (f i-1)))
      _ ≤ 2*((s.card:ℝ)^2*2^s.card*e^2)+e*(s.card*e) := by gcongr
      _ ≤ ((s.card:ℝ)+1)^2*(2^s.card*2)*e^2 := by
        have hcoeff : (s.card:ℝ)≤(4*(s.card:ℝ)+2)*2^s.card := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg e)]
theorem qdA {a : ℂ} {r : ℝ} (ha : ‖a‖≤r) :
    1-r≤‖1-a‖ := by
  have hh := norm_sub_norm_le (1:ℂ) a
  rw [norm_one] at hh
  linarith
theorem qb8 {a : ℂ} {r : ℝ} (hr : r≤1/2) (ha : ‖a‖≤r)
    {σ : ℤ} (hσ : σ=1 ∨ σ= -1) :
    ‖(1-a)^σ-1‖≤2*r := by
  have hr0 : 0≤r := (norm_nonneg _).trans ha
  have hl := qdA ha
  have hn : 1-a≠0 := norm_pos_iff.mp (by linarith)
  obtain rfl | rfl := hσ
  · simpa only [zpow_one, sub_sub_cancel_left, norm_neg] using ha.trans (by linarith : r≤2*r)
  · rw [zpow_neg_one]
    have hid : (1-a)⁻¹-1=a/(1-a) := by field_simp; ring
    rw [hid, norm_div]
    apply (div_le_iff₀ (by linarith : 0<‖1-a‖)).mpr
    nlinarith
theorem qjK {a : ℂ} {r : ℝ} (hr : r≤1/2) (ha : ‖a‖≤r)
    {σ : ℤ} (hσ : σ=1 ∨ σ= -1) :
    ‖(1-a)^σ-1+(σ:ℂ)*a‖≤2*r^2 := by
  have hr0 : 0≤r := (norm_nonneg _).trans ha
  have hl := qdA ha
  have hn : 1-a≠0 := norm_pos_iff.mp (by linarith)
  obtain rfl | rfl := hσ
  · simp; positivity
  · simp only [zpow_neg_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    have hid : (1-a)⁻¹-1+-a=a^2/(1-a) := by field_simp; ring
    rw [hid, norm_div, norm_pow]
    apply (div_le_iff₀ (by linarith : 0<‖1-a‖)).mpr
    nlinarith [sq_nonneg r, norm_nonneg a, sq_nonneg (r-‖a‖)]
noncomputable def qcb {ι : Type*} (s : Finset ι) (σ : ι → ℤ)
    (a : ι → ℂ) (ρ : ℝ) : ℂ :=
  (1+(ρ:ℂ)*(∑ i∈s, (σ i:ℂ)*a i))*(∏ i∈s, (1-a i)^(σ i))
theorem qiN {ι : Type*} (s : Finset ι) (σ : ι → ℤ)
    (a : ι → ℂ) {ρ r : ℝ} (hr0 : 0≤r) (hr : r≤1/2)
    (hρ0 : 0≤ρ) (hρ : ρ≤2) (hρ1 : |ρ-1|≤2*r)
    (hσ : ∀ i∈s, σ i=1 ∨ σ i= -1) (ha : ∀ i∈s, ‖a i‖≤r) :
    ‖qcb s σ a ρ-1‖ ≤
      ((1+s.card)*(4*(s.card:ℝ)^2*2^s.card+2*s.card)+2*s.card+2*(s.card:ℝ)^2)*r^2 := by
  classical
  let A : ℂ := ∑ i∈s, (σ i:ℂ)*a i
  let T : ℂ := ∏ i∈s, (1-a i)^(σ i)
  have hsig (i : ι) (hi : i∈s) : ‖(σ i:ℂ)‖=1 := by
    rcases hσ i hi with hh | hh <;> simp [hh]
  have hA : ‖A‖≤ s.card*r := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _i∈s, r := 𝒴                 fun i hi => by rw [norm_mul, hsig i hi, one_mul]; exact ha i hi
      _ = _ := by simp
  have he : ‖T-1+A‖≤(4*(s.card:ℝ)^2*2^s.card+2*s.card)*r^2 := by
    have hf : ∀ i∈s, ‖(1-a i)^(σ i)‖≤2 := by
      intro i hi
      have hh := qb8 hr (ha i hi) (hσ i hi)
      have hn := norm_sub_norm_le ((1-a i)^(σ i)) (1:ℂ)
      rw [norm_one] at hn
      linarith
    have hprod := qiM s (fun i => (1-a i)^(σ i)) (by positivity : 0≤2*r)
      hf (fun i hi => qb8 hr (ha i hi) (hσ i hi))
    have herr : ‖∑ i∈s, ((1-a i)^(σ i)-1+(σ i:ℂ)*a i)‖≤ s.card*(2*r^2) := by
      exact (norm_sum_le _ _).trans (by simpa using 𝒴                 (fun i hi => qjK hr (ha i hi) (hσ i hi)))
    have hid : T-1+A = (T-1-(∑ i∈s, ((1-a i)^(σ i)-1)))+
        (∑ i∈s, ((1-a i)^(σ i)-1+(σ i:ℂ)*a i)) := by
      rw [𝕾                     ]; dsimp [A]; ring
    rw [hid]
    exact (norm_add_le _ _).trans ((add_le_add hprod herr).trans (by ring_nf; rfl))
  have hP : ‖1+(ρ:ℂ)*A‖≤1+s.card := by
    calc
      _ ≤ 1+ρ*‖A‖ := by simpa only [norm_one, norm_mul, 𝒰                , 𝒪               , abs_of_nonneg hρ0] using norm_add_le (1:ℂ) ((ρ:ℂ)*A)
      _ ≤ 1+2*(s.card*r) := by gcongr
      _ ≤ 1+s.card := by nlinarith [𝒸               (α:=ℝ) s.card]
  have hid : qcb s σ a ρ-1 =
      (1+(ρ:ℂ)*A)*(T-1+A)+((ρ:ℂ)-1)*A-(ρ:ℂ)*A^2 := by dsimp [qcb, A, T]; ring
  rw [hid]
  calc
    _ ≤ ‖1+(ρ:ℂ)*A‖*‖T-1+A‖+‖(ρ:ℂ)-1‖*‖A‖+‖(ρ:ℂ)‖*‖A‖^2 := by
      have h1 := norm_sub_le ((1+(ρ:ℂ)*A)*(T-1+A)+((ρ:ℂ)-1)*A) ((ρ:ℂ)*A^2)
      have h2 := norm_add_le ((1+(ρ:ℂ)*A)*(T-1+A)) (((ρ:ℂ)-1)*A)
      simp only [norm_mul, norm_pow] at h1 h2
      linarith

    _ ≤ (1+s.card)*((4*(s.card:ℝ)^2*2^s.card+2*s.card)*r^2)+(2*r)*(s.card*r)+2*(s.card*r)^2 := by
      have hρn : ‖(ρ:ℂ)‖≤2 := by simpa only [𝒰                , 𝒪               , abs_of_nonneg hρ0] using hρ
      have hρd : ‖(ρ:ℂ)-1‖≤2*r := by exact_mod_cast hρ1
      gcongr
    _ = _ := by ring
theorem qgh {z : ℂ} (hz : z.re≤0) :
    ‖𝒦           z-1‖ ≤ ‖z‖ := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ => 𝒦           ((t:ℂ)*z))
      (𝒦           ((t:ℂ)*z)*z) t := by
    simpa using ((𝖗.hasDerivAt                 (x := t)).mul_const z).cexp
  have hb (t : ℝ) (ht : t∈Set.Ico (0:ℝ) 1) :
      ‖𝒦           ((t:ℂ)*z)*z‖ ≤ ‖z‖ := by
    rw [norm_mul, 𝓺               ]
    have he : 𝒞        ((t:ℂ)*z).re ≤ 1 := by
      rw [𝖘                  ]
      simpa only [𝔖             , 𝓦                , 𝓾                , zero_mul, sub_zero]
        using mul_nonpos_of_nonneg_of_nonpos ht.1 hz
    exact mul_le_of_le_one_left (norm_nonneg z) he
  simpa only [𝔧                 , one_mul, Ĵ                  , zero_mul,
    ļ               ] using norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t _ => (hd t).hasDerivWithinAt) hb
noncomputable def qr {ι : Type*} (p : ℕ) (z : ι → ℂ) (S : Finset ι) : ℂ :=
  𝒦           (-(𝒜        p : ℂ)*(∑ i∈S, z i))
theorem qgw {ι : Type*} {p : ℕ} (hp : 1≤p)
    (z : ι → ℂ) (S : Finset ι) (hz : ∀ i∈S, 0≤(z i).re) :
    ‖qr p z S‖ ≤ 1 := by
  rw [qr, 𝓺               , 𝖘                  ]
  have hlog : 0≤𝒜        (p:ℝ) := 𝒳               (by exact_mod_cast hp)
  have hs : 0≤∑ i∈S, (z i).re := 𝓗                 hz
  simpa only [𝔖             , 𝔃             , 𝓦                , 𝕮             ,
    𝓾                , neg_zero, zero_mul, sub_zero, 𝕊             ]
    using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlog) hs
theorem qgx {ι : Type*} {p : ℕ} (hp : 1≤p)
    (z : ι → ℂ) (S : Finset ι) (hz : ∀ i∈S, 0≤(z i).re) :
    ‖qr p z S-1‖ ≤ 𝒜        p*(∑ i∈S, ‖z i‖) := by
  have hlog : 0≤𝒜        (p:ℝ) := 𝒳               (by exact_mod_cast hp)
  have hexp : (-(𝒜        p : ℂ)*(∑ i∈S, z i)).re≤0 := by
    have hs : 0≤∑ i∈S, (z i).re := 𝓗                 hz
    simpa only [𝔖             , 𝔃             , 𝓦                , 𝕮             ,
      𝓾                , neg_zero, zero_mul, sub_zero, 𝕊             ]
      using mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlog) hs
  calc
    _ ≤ ‖-(𝒜        p : ℂ)*(∑ i∈S, z i)‖ := qgh hexp
    _ = 𝒜        p*‖∑ i∈S, z i‖ := by rw [norm_mul, norm_neg, 𝒰                , 𝒪               , abs_of_nonneg hlog]
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hlog
@[simp] theorem qcD {ι : Type*} (p : ℕ) (S : Finset ι) :
    qr p (fun _ => (0:ℂ)) S = 1 := by simp [qr]
theorem qdB (n : ℕ) : (-1:ℤ)^n=1 ∨ (-1:ℤ)^n= -1 := by
  rcases Nat.even_or_odd n with h | h
  · exact Or.inl h.neg_one_pow
  · exact Or.inr h.neg_one_pow
theorem qby {ι : Type*} {p : ℕ} (hp : 1≤p)
    (z : ι → ℂ) (S : Finset ι) (hz : ∀ i∈S, 0≤(z i).re) :
    ‖(p:ℂ)⁻¹*qr p z S‖ ≤ (p:ℝ)⁻¹ := by
  rw [norm_mul, norm_inv, 𝓲                   ]
  exact mul_le_of_le_one_right (by positivity) (qgw hp z S hz)
theorem qk4 {a b : ℂ} (ha : ‖a‖≤1/2) (hb : ‖b‖≤1/2)
    {σ : ℤ} (hσ : σ=1 ∨ σ= -1) :
    ‖(1-a)^σ-(1-b)^σ‖≤4*‖a-b‖ := by
  have hla := qdA ha
  have hlb := qdA hb
  have hna : 1-a≠0 := norm_pos_iff.mp (by linarith)
  have hnb : 1-b≠0 := norm_pos_iff.mp (by linarith)
  obtain rfl | rfl := hσ
  · simp only [zpow_one]
    have hid : (1-a)-(1-b)= -(a-b) := by ring
    rw [hid, norm_neg]
    nlinarith [norm_nonneg (a-b)]
  · simp only [zpow_neg_one]
    have hid : (1-a)⁻¹-(1-b)⁻¹=(a-b)/((1-a)*(1-b)) := by field_simp; ring
    rw [hid, norm_div, norm_mul]
    have hp : 1/4≤‖1-a‖*‖1-b‖ := by nlinarith
    apply (div_le_iff₀ (by positivity : 0<‖1-a‖*‖1-b‖)).mpr
    nlinarith [norm_nonneg (a-b)]
theorem qcU {p : ℕ} (hp : 2≤p) : (p:ℝ)⁻¹≤1/2 := by
  rw [inv_eq_one_div]
  apply (div_le_div_iff₀ (by exact_mod_cast (by omega : 0<p)) (by norm_num)).mpr
  have hh : (2:ℝ)≤p := by exact_mod_cast hp
  linarith
theorem qk6 {ι : Type*} {p : ℕ} (hp : 2≤p)
    (B : Finset (Finset ι)) (z : ι → ℂ) (hz : ∀ S∈B, ∀ i∈S, 0≤(z i).re) :
    ‖∏ S∈B, (1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card)‖ ≤
      𝒞        (2*B.card*(p:ℝ)⁻¹) := by
  have hb (S : Finset ι) (hS : S∈B) :
      ‖(1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card)‖≤𝒞        (2*(p:ℝ)⁻¹) := by
    have hh := qb8 (qcU hp)
      (qby (by omega) z S (hz S hS)) (qdB S.card)
    have hn := norm_sub_norm_le ((1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card)) (1:ℂ)
    rw [norm_one] at hn
    exact (show _ ≤ 2*(p:ℝ)⁻¹+1 by linarith).trans (𝔊                   _)
  calc
    _ ≤ ∏ _S∈B, 𝒞        (2*(p:ℝ)⁻¹) := by
      rw [norm_prod]
      exact 𝓈                   (fun _ _ => norm_nonneg _) hb
    _ = 𝒞        (2*B.card*(p:ℝ)⁻¹) := by
      rw [← 𝕣           ]
      congr 1
      simp only [𝓊               , nsmul_eq_mul]
      ring
theorem qke {ι : Type*} [Fintype ι] {p : ℕ}
    (hp : 2≤p) (B : Finset (Finset ι)) (z : ι → ℂ) (hz : ∀ i, 0≤(z i).re) :
    ‖(∏ S∈B, (1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card)) -
      (∏ S∈B, (1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card))‖ ≤
      𝒞        (2*B.card*(p:ℝ)⁻¹)*(4*B.card*(p:ℝ)⁻¹*𝒜        p*(∑ i, ‖z i‖)) := by
  classical
  have hlog : 0≤𝒜        (p:ℝ) := 𝒳               (by exact_mod_cast (by omega : 1≤p))
  have hs (S : Finset ι) : ∑ i∈S, ‖z i‖≤∑ i, ‖z i‖ :=
    𝕞                                (fun _ => norm_nonneg _)
  have he (S : Finset ι) : ‖qr p z S-1‖≤𝒜        p*(∑ i, ‖z i‖) :=
    (qgx (by omega) z S (fun i _ => hz i)).trans (mul_le_mul_of_nonneg_left (hs S) hlog)
  have hbn (w : ι → ℂ) (hw : ∀ i, 0≤(w i).re) (S : Finset ι) :
      ‖(1-(p:ℂ)⁻¹*qr p w S)^((-1:ℤ)^S.card)‖≤𝒞        (2*(p:ℝ)⁻¹) := by
    have hh := qb8 (qcU hp)
      (qby (by omega) w S (fun i _ => hw i)) (qdB S.card)
    have hn := norm_sub_norm_le ((1-(p:ℂ)⁻¹*qr p w S)^((-1:ℤ)^S.card)) (1:ℂ)
    rw [norm_one] at hn
    exact (show _ ≤ 2*(p:ℝ)⁻¹+1 by linarith).trans (𝔊                   _)
  have hg (S : Finset ι) : ‖(1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card)‖≤𝒞        (2*(p:ℝ)⁻¹) := by
    simpa only [qcD, mul_one] using hbn (fun _ => 0) (by simp) S
  have hd (S : Finset ι) :
      ‖(1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card)-(1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card)‖≤
        4*(p:ℝ)⁻¹*𝒜        p*(∑ i, ‖z i‖) := by
    have ha := (qby (by omega : 1≤p) z S (fun i _ => hz i)).trans (qcU hp)
    have hb : ‖(p:ℂ)⁻¹‖≤1/2 := by simpa only [norm_inv, 𝓲                   ] using qcU hp
    calc
      _ ≤ 4*‖(p:ℂ)⁻¹*qr p z S-(p:ℂ)⁻¹‖ := qk4 ha hb (qdB S.card)
      _ = 4*(p:ℝ)⁻¹*‖qr p z S-1‖ := by
        rw [← mul_sub_one, norm_mul, norm_inv, 𝓲                   , mul_assoc]
      _ ≤ 4*(p:ℝ)⁻¹*(𝒜        p*(∑ i, ‖z i‖)) := mul_le_mul_of_nonneg_left (he S) (by positivity)
      _ = _ := by ring
  have hh := qdS B
    (fun S => (1-(p:ℂ)⁻¹*qr p z S)^((-1:ℤ)^S.card))
    (fun S => (1-(p:ℂ)⁻¹)^((-1:ℤ)^S.card))
    (fun _ => 𝒞        (2*(p:ℝ)⁻¹)) (fun _ => 4*(p:ℝ)⁻¹*𝒜        p*(∑ i, ‖z i‖))
    (fun _ _ => 𝓽               (by positivity)) (fun S _ => hbn z hz S)
    (fun S _ => hg S) (fun S _ => hd S)
  have ht : ∏ _S∈B, 𝒞        (2*(p:ℝ)⁻¹)=𝒞        (2*B.card*(p:ℝ)⁻¹) := by
    rw [← 𝕣           ]
    congr 1
    simp only [𝓊               , nsmul_eq_mul]
    ring
  rw [ht] at hh
  convert hh using 1
  simp only [𝓊               , nsmul_eq_mul]
  ring
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
theorem qcX {p : ℕ} (hp : 2≤p) : 1-(p:ℂ)⁻¹≠0 := by
  have hpR : (2:ℝ)≤p := by exact_mod_cast hp
  have hr : 1-(p:ℝ)⁻¹≠0 := by
    have := (inv_lt_one₀ (by linarith : 0<(p:ℝ))).mpr (by linarith : 1<(p:ℝ))
    linarith
  have hc : ((1-(p:ℝ)⁻¹:ℝ):ℂ)≠0 := by exact_mod_cast hr
  simpa using hc
theorem qa2 {ι : Type*} {f : ι → ℂ}
    (hf : Summable (fun i => ‖f i-1‖)) : Multipliable f := by
  simpa only [add_sub_cancel] using multipliable_one_add_of_summable hf
theorem qeF {ι : Type*} {f : ι → ℂ}
    (hf : Summable (fun i => ‖f i-1‖)) :
    ‖(∏' i, f i)-1‖≤𝒞        (∑' i, ‖f i-1‖)-1 := by
  have hm := qa2 hf
  apply le_of_tendsto ((hm.hasProd.sub_const 1).norm)
  filter_upwards [] with S
  calc
    _ ≤ 𝒞        (∑ i∈S, ‖f i-1‖)-1 := by
      simpa only [add_sub_cancel] using Finset.norm_prod_one_add_sub_one_le S (fun i => f i-1)
    _ ≤ _ := sub_le_sub_right (𝓴.mpr               (hf.sum_le_tsum S (fun _ _ => norm_nonneg _))) 1
theorem qfV {ι : Type*} (S : Finset ι) {f : ι → ℂ}
    (hf : Summable (fun i => ‖f i-1‖)) :
    (∏' i, f i) = (∏ i∈S, f i)*(∏' i : {i // i∉S}, f i) := by
  classical
  have hs := qa2 (hf.subtype (fun i => i∈S))
  have ht := qa2 (hf.subtype (fun i => i∉S))
  have hh := hs.tprod_mul_tprod_compl ht
  rw [ŀ                    ] at hh
  exact hh.symm
theorem qfW {ι : Type*} (S : Finset ι) {f : ι → ℂ}
    (hf : Summable (fun i => ‖f i-1‖)) :
    ‖(∏' i, f i)-(∏ i∈S, f i)‖ ≤
      ‖∏ i∈S, f i‖*(𝒞        (∑' i : {i // i∉S}, ‖f i-1‖)-1) := by
  rw [qfV S hf, ← mul_sub_one, norm_mul]
  exact mul_le_mul_of_nonneg_left
    (qeF (hf.subtype (fun i => i∉S))) (norm_nonneg _)
theorem qkg {ι : Type*} (S : Finset ι) {f g : ι → ℂ}
    (hf : Summable (fun i => ‖f i-1‖)) (hg : Summable (fun i => ‖g i-1‖))
    (B e : ι → ℝ) (hB : ∀ i∈S, 1≤B i)
    (hfn : ∀ i∈S, ‖f i‖≤B i) (hgn : ∀ i∈S, ‖g i‖≤B i)
    (he : ∀ i∈S, ‖f i-g i‖≤e i) :
    ‖(∏' i, f i)-(∏' i, g i)‖ ≤ (∏ i∈S, B i)*
      ((∑ i∈S, e i)+(𝒞        (∑' i : {i // i∉S}, ‖f i-1‖)-1)+
        (𝒞        (∑' i : {i // i∉S}, ‖g i-1‖)-1)) := by
  have hpf : ‖∏ i∈S, f i‖≤∏ i∈S, B i := by
    rw [norm_prod]
    exact 𝓈                   (fun _ _ => norm_nonneg _) hfn
  have hpg : ‖∏ i∈S, g i‖≤∏ i∈S, B i := by
    rw [norm_prod]
    exact 𝓈                   (fun _ _ => norm_nonneg _) hgn
  have hdf := qfW S hf
  have hdg := qfW S hg
  have hp := qdS S f g B e hB hfn hgn he
  have hfp : 0≤𝒞        (∑' i : {i // i∉S}, ‖f i-1‖)-1 :=
    sub_nonneg.mpr (𝓽               (tsum_nonneg fun _ => norm_nonneg _))
  have hgp : 0≤𝒞        (∑' i : {i // i∉S}, ‖g i-1‖)-1 :=
    sub_nonneg.mpr (𝓽               (tsum_nonneg fun _ => norm_nonneg _))
  have htri := norm_sub_le_norm_sub_add_norm_sub (∏' i, f i) (∏ i∈S, f i) (∏' i, g i)
  have htri' := norm_sub_le_norm_sub_add_norm_sub (∏ i∈S, f i) (∏ i∈S, g i) (∏' i, g i)
  rw [norm_sub_rev (∏ i∈S, g i)] at htri'
  calc
    _ ≤ ‖(∏' i, f i)-(∏ i∈S, f i)‖+‖(∏ i∈S, f i)-(∏ i∈S, g i)‖+
        ‖(∏' i, g i)-(∏ i∈S, g i)‖ := by linarith
    _ ≤ (∏ i∈S, B i)*(𝒞        (∑' i : {i // i∉S}, ‖f i-1‖)-1)+
        (∏ i∈S, B i)*(∑ i∈S, e i)+
        (∏ i∈S, B i)*(𝒞        (∑' i : {i // i∉S}, ‖g i-1‖)-1) := by
      exact add_le_add (add_le_add (hdf.trans (mul_le_mul_of_nonneg_right hpf hfp)) hp)
        (hdg.trans (mul_le_mul_of_nonneg_right hpg hgp))
    _ = _ := by ring
theorem qg3 {ι : Type*} (S : Finset ι) (n : ι → ℕ)
    (hn : 𝒷                  n) {y : ℕ} (hy : 0<y) (hl : ∀ i∈S, y<n i) :
    (∑ i∈S, (1:ℝ)/(n i:ℝ)^2) ≤ 1/(y:ℝ) := by
  classical
  rw [← ā                (f := fun k : ℕ => (1:ℝ)/(k:ℝ)^2) (fun _ _ _ _ h => hn h)]
  apply qgW hy
  intro k hk
  rcases 𝒿.mp                hk with ⟨i,hi,rfl⟩
  exact hl i hi
theorem qc7 {ι : Type*} (n : ι → ℕ)
    (hn : 𝒷                  n) {y : ℕ} (hy : 0<y) (hl : ∀ i, y<n i)
    (f : ι → ℝ) {K : ℝ} (hK : 0≤K) (hf : ∀ i, 0≤f i)
    (hbound : ∀ i, f i≤K/(n i:ℝ)^2) :
    Summable f ∧ (∑' i, f i)≤K/(y:ℝ) := by
  have hh (S : Finset ι) : (∑ i∈S, f i)≤K/(y:ℝ) := by
    calc
      _ ≤ ∑ i∈S, K/(n i:ℝ)^2 := 𝒴                 fun i _ => hbound i
      _ = K*(∑ i∈S, (1:ℝ)/(n i:ℝ)^2) := by rw [𝓁             ]; simp [div_eq_mul_inv]
      _ ≤ K*(1/(y:ℝ)) := mul_le_mul_of_nonneg_left
        (qg3 S n hn hy (fun i _ => hl i)) hK
      _ = _ := by ring
  exact ⟨summable_of_sum_le hf hh, Real.tsum_le_of_sum_le hf hh⟩
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter Set MeasureTheory Asymptotics
open scoped Topology ContDiff Classical
def qaK (y : ℕ) : Finset 𝒩          := (𝓚            y).subtype 𝔘        
@[simp] theorem qdD (y : ℕ) (p : 𝒩         ) :
    p∈qaK y ↔ (p:ℕ)≤y := by
  exact (𝔩                  (p := 𝔘        ) (s := 𝓚            y) (a := p)).trans
    (by rw [𝓬               ]; exact and_iff_left p.property)
noncomputable def qM (m : ℕ) : ℝ :=
  (1+m)*(4*(m:ℝ)^2*2^m+2*m)+2*m+2*(m:ℝ)^2
theorem qbp (m : ℕ) : 0≤qM m := by
  unfold qM
  positivity
noncomputable def qC (y : ℕ) : ℝ :=
  ∑ p∈qaK y, (p:ℝ)⁻¹
theorem qea (H : Finset ℤ) :
    HasProd (fun p : 𝒩          => (qR H p : ℂ)) (qay H : ℂ) := by
  exact (qii H).hasProd.map Ĺ.toMonoidHom                
    𝓰                        
theorem qmc {ι : Type*} {p : ℕ} (hp : 0<p)
    (z : ι → ℂ) (S : Finset ι) :
    (p:ℂ)^(-(1+∑ i∈S, z i)) = (p:ℂ)⁻¹*qr p z S := by
  have hp0 : (p:ℂ)≠0 := by exact_mod_cast hp.ne'
  rw [𝓇                           hp0, ← 𝓸                  ]
  rw [show (𝒜        p : ℂ)*(-(1+∑ i∈S, z i)) =
    -(𝒜        p : ℂ)+(-(𝒜        p : ℂ)*(∑ i∈S, z i)) by ring,
    𝓘              , Ľ              , 𝓸                  , ľ               hp0]
  simp only [qr, 𝓸                  ]
noncomputable def qb4 {ι : Type*} (B : Finset (Finset ι)) (z : ι → ℂ) : ℂ :=
  ∏ S∈B, riemannZeta (1+∑ i∈S, z i)^((-1:ℤ)^S.card)
theorem qjM {ι : Type*} (B : Finset (Finset ι)) (z : ι → ℂ)
    (hB : ∀ S∈B, S.Nonempty) (hz : ∀ i, 0<(z i).re) :
    HasProd (fun p : 𝒩          =>
      ∏ S∈B, (1-(p:ℂ)⁻¹*qr p z S)^(-((-1:ℤ)^S.card)))
      (qb4 B z) := by
  apply hasProd_prod
  intro S hS
  have hs : 1<(1+∑ i∈S, z i).re := by
    simp only [Ŀ             , Ĳ             , 𝕊             ]
    exact lt_add_of_pos_right _ (Ņ              (fun i _ => hz i) (hB S hS))
  have he := riemannZeta_eulerProduct_hasProd hs
  have hc (p : 𝒩         ) : (p:ℂ)^(-(1+∑ i∈S, z i)) =
      (p:ℂ)⁻¹*qr p z S := qmc p.property.pos z S
  rcases qdB S.card with hp | hn
  · simpa only [hp, zpow_neg_one, zpow_one, hc] using he
  · have he' := he.inv₀ (riemannZeta_ne_zero_of_one_lt_re hs)
    simpa only [hn, neg_neg, zpow_one, zpow_neg_one, inv_inv, hc] using he'
theorem qji {ι : Type*} {p : ℕ} (hp : 2≤p)
    (z : ι → ℂ) (S : Finset ι) (hz : ∀ i∈S, 0≤(z i).re) :
    1-(p:ℂ)⁻¹*qr p z S ≠ 0 := by
  have hpR : (1:ℝ)<p := by exact_mod_cast (by omega : 1<p)
  have hb := (qby (by omega) z S hz).trans_lt
    ((inv_lt_one₀ (by positivity : (0:ℝ)<p)).mpr hpR)
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at hb
  exact hb.false
abbrev q4 {κ : Type*} (A : κ → Type*) :=
  Σ P : Finset κ, (p : P) → A p
noncomputable def qaS {κ : Type*} {A : κ → Type*}
    (w : (p : κ) → A p → ℂ) (c : q4 A) : ℂ :=
  ∏ p : c.1, w p (c.2 p)
noncomputable def qaT {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (p : κ) : ℝ := ∑ a, ‖w p a‖
theorem qbw {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (p : κ) : 0≤qaT w p :=
  𝓗                 fun _ _ => norm_nonneg _
theorem qg6 {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (P : Finset κ) :
    (∑ c : (p : P) → A p, ‖qaS w ⟨P,c⟩‖) = ∏ p∈P, qaT w p := by
  classical
  simp only [qaS, norm_prod, qaT]
  rw [← 𝕠                (fun (p : P) (a : A p) => ‖w p a‖)]
  exact 𝕐                    P (fun p => ∑ a, ‖w p a‖)
theorem qmO {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (P : Finset κ) :
    (∑ c : (p : P) → A p, qaS w ⟨P,c⟩) = ∏ p∈P, ∑ a, w p a := by
  classical
  simp only [qaS]
  rw [← 𝕠                (fun (p : P) (a : A p) => w p a)]
  exact 𝕐                    P (fun p => ∑ a, w p a)
theorem qcZ {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (hw : Summable (qaT w)) :
    Summable (fun c : q4 A => ‖qaS w c‖) := by
  classical
  apply (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mpr
  refine ⟨fun _ => (hasSum_fintype _).summable, ?_⟩
  simp_rw [tsum_fintype, qg6]
  exact summable_finsetProd_of_summable_nonneg (qbw w) hw
theorem qlx {κ : Type*} [DecidableEq κ] {A : κ → Type*} [∀ p, Fintype (A p)]
    (w : (p : κ) → A p → ℂ) (hw : Summable (qaT w)) :
    HasProd (fun p => 1+∑ a, w p a) (∑' c : q4 A, qaS w c) := by
  classical
  have hs := (qcZ w hw).of_norm
  apply hasProd_one_add_of_hasSum_prod
  exact hs.hasSum.sigma fun P => by
    simpa only [qmO] using
      hasSum_fintype (fun c : (p : P) → A p => qaS w ⟨P,c⟩)
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
theorem qiO {ι : Type*} {p : ℕ} (hp : 1≤p)
    (z : ι → ℂ) (S : Finset ι) (hS : S.Nonempty) {ε : ℝ} (hε : 0≤ε)
    (hz : ∀ i∈S, ε≤(z i).re) :
    ‖qr p z S‖ ≤ (p:ℝ)^(-ε) := by
  have hpR : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have hl : 0≤𝒜        (p:ℝ) := 𝒳               (by exact_mod_cast hp)
  obtain ⟨i,hi⟩ := hS
  have hs : ε≤∑ j∈S, (z j).re := (hz i hi).trans
    (œ                    (fun j hj => hε.trans (hz j hj)) hi)
  rw [qr, 𝓺               , 𝓶                    hpR]
  apply 𝓴.mpr              
  simp only [𝔖             , 𝔃             , 𝓦                , 𝕮             ,
    𝓾                , neg_zero, zero_mul, sub_zero, 𝕊             ]
  nlinarith
noncomputable def qai {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒩          => {S // S∈A p})) (p : 𝒩         ) : Finset ι := by
  classical
  exact if hp : p∈c.1 then (c.2 ⟨p,hp⟩).val else ∅
@[simp] theorem qbc {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒩          => {S // S∈A p})) {p : 𝒩         } (hp : p∈c.1) :
    qai c p = (c.2 ⟨p,hp⟩).val := by simp [qai, hp]
@[simp] theorem qdu {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒩          => {S // S∈A p})) {p : 𝒩         } (hp : p∉c.1) :
    qai c p = ∅ := by simp [qai, hp]
noncomputable def qag {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒩          => {S // S∈A p})) (i : ι) : ℕ := by
  classical
  exact ∏ p∈c.1.filter (fun p => i∈qai c p), (p:ℕ)
theorem qc0 {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒩          => {S // S∈A p})) (i : ι) :
    Squarefree (qag c i) := by
  classical
  apply 𝔷                                           
  · intro p _ q _ hpq
    exact 𝕸.mp                          ((𝔯                  p.property q.property).mpr
      (fun he => hpq (Subtype.ext he)))
  · intro p _
    exact p.property.prime.squarefree
theorem qe4 {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒩          => {S // S∈A p})) (p : 𝒩         ) (i : ι) :
    (p:ℕ) ∣ qag c i ↔ i∈qai c p := by
  classical
  rw [qag, p.property.prime.dvd_finsetProd_iff]
  constructor
  · rintro ⟨q,hq,hpq⟩
    have he : p=q := Subtype.ext ((𝔱                          p.property q.property).mp hpq)
    simpa [he] using (𝒢.mp                 hq).2
  · intro hi
    have hp : p∈c.1 := by
      by_contra hn
      simp [qdu c hn] at hi
    exact ⟨p,𝒢.mpr                 ⟨hp,hi⟩,dvd_refl _⟩
noncomputable def qaZ {ι : Type*} [Fintype ι] (d : ι → ℕ) : Finset 𝒩          := by
  classical
  exact (𝒬.biUnion           fun i => (d i).primeFactors).subtype 𝔘        
theorem qgz {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : ∀ i, d i≠0) (p : 𝒩         ) : p∈qaZ d ↔ ∃ i, (p:ℕ)∣d i := by
  classical
  refine (𝔩                  (a := (⟨p.val,p.property⟩ : {n : ℕ // 𝔘         n}))).trans ?_
  simp only [𝖔                 , 𝓉              , true_and, 𝓧                   ,
    p.property, true_and]
  constructor
  · rintro ⟨i,hi,_⟩
    exact ⟨i,hi⟩
  · rintro ⟨i,hi⟩
    exact ⟨i,hi,hd i⟩
noncomputable def qK {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (p : 𝒩         ) : Finset ι := by
  classical
  exact 𝒬.filter           fun i => (p:ℕ)∣d i
@[simp] theorem qly {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (p : 𝒩         ) (i : ι) : i∈qK d p ↔ (p:ℕ)∣d i := by
  classical
  simp [qK]
theorem qcj {ι : Type*} [Fintype ι] (d : ι → ℕ)
    (hd : ∀ i, d i≠0) (p : 𝒩         ) :
    (qK d p).Nonempty ↔ p∈qaZ d := by
  rw [qgz hd]
  simp [Finset.Nonempty]
theorem qhV {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒩          => {S // S∈A p})) (p : 𝒩         )
    (h : (qai c p).Nonempty) : qai c p∈A p := by
  classical
  by_cases hp : p∈c.1
  · rw [qbc c hp]
    exact (c.2 ⟨p,hp⟩).property
  · simp [qdu c hp] at h
theorem qe5 {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒩          => {S // S∈A p})) (p : 𝒩         ) :
    qK (qag c) p = qai c p := by
  ext i
  simp [qe4]
theorem qmz {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (hA : ∀ p : 𝒩         , ∀ S∈A p, S.Nonempty)
    {c e : q4 (fun p : 𝒩          => {S // S∈A p})}
    (h : ∀ p, qai c p = qai e p) : c=e := by
  classical
  have hc (p : 𝒩         ) : p∈c.1 ↔ (qai c p).Nonempty := by
    by_cases hp : p∈c.1
    · simp only [hp, true_iff, qbc c hp]
      exact hA p _ (c.2 ⟨p,hp⟩).property
    · simp [hp]
  have he (p : 𝒩         ) : p∈e.1 ↔ (qai e p).Nonempty := by
    by_cases hp : p∈e.1
    · simp only [hp, true_iff, qbc e hp]
      exact hA p _ (e.2 ⟨p,hp⟩).property
    · simp [hp]
  have hce : c.1=e.1 := Finset.ext fun p => by rw [hc,he,h]
  rcases c with ⟨P,c⟩
  rcases e with ⟨Q,e⟩
  dsimp only at hce
  subst Q
  congr 1
  funext p
  apply Subtype.ext
  simpa only [qbc ⟨P,c⟩ p.property,
    qbc ⟨P,e⟩ p.property] using h p
def qB {ι : Type*} [Fintype ι] (A : ℕ → Finset (Finset ι)) :=
  {d : ι → ℕ // (∀ i, Squarefree (d i)) ∧
    ∀ p : 𝒩         , (qK d p).Nonempty → qK d p∈A p}
noncomputable def qdU {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (d : qB A) : q4 (fun p : 𝒩          => {S // S∈A p}) :=
  ⟨qaZ d.val, fun p => ⟨qK d.val p,
    d.property.2 p ((qcj d.val
      (fun i => (d.property.1 i).ne_zero) p).mpr p.property)⟩⟩
theorem qhK {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (d : qB A) (p : 𝒩         ) :
    qai (qdU d) p = qK d.val p := by
  classical
  by_cases hp : p∈qaZ d.val
  · exact qbc (qdU d) hp
  · rw [qdu (qdU d) hp]
    apply Eq.symm
    exact Finset.not_nonempty_iff_eq_empty.mp (fun h => hp
      ((qcj d.val (fun i => (d.property.1 i).ne_zero) p).mp h))
theorem qio {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (d : qB A) : qag (qdU d) = d.val := by
  funext i
  apply (𝕤                      (qc0 _ i) (d.property.1 i)).mpr
  intro p hp
  let p' : 𝒩          := ⟨p,hp⟩
  exact (qe4 (qdU d) p' i).trans
    ((Iff.of_eq (congrArg (fun S : Finset ι => i∈S) (qhK d p'))).trans
      (qly d.val p' i))
noncomputable def qm3 {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒩          => {S // S∈A p})) : qB A :=
  ⟨qag c, qc0 c, fun p h => by
    rw [qe5] at h ⊢
    exact qhV c p h⟩
noncomputable def qdI {ι : Type*} [Fintype ι]
    (A : ℕ → Finset (Finset ι)) (hA : ∀ p : 𝒩         , ∀ S∈A p, S.Nonempty) :
    q4 (fun p : 𝒩          => {S // S∈A p}) ≃ qB A where
  toFun := qm3
  invFun := qdU
  left_inv c := by
    apply qmz hA
    intro p
    rw [qhK]
    exact qe5 c p
  right_inv d := Subtype.ext (qio d)
theorem qip {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    {M : Type*} [CommMonoid M]
    (c : q4 (fun p : 𝒩          => {S // S∈A p})) (f : 𝒩          → ι → M) :
    (∏ i, ∏ p∈c.1.filter (fun p => i∈qai c p), f p i) =
      ∏ p∈c.1, ∏ i∈qai c p, f p i := by
  classical
  simp_rw [𝖓                 ]
  rw [Ş               ]
  apply 𝔀                 rfl
  intro p _
  rw [← 𝖓                 ]
  congr 1
  ext i
  simp
theorem qkH {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒩          => {S // S∈A p})) (i : ι) :
    𝔛                          (qag c i) =
      ∏ _p∈c.1.filter (fun p => i∈qai c p), (-1:ℤ) := by
  classical
  unfold qag
  rw [ArithmeticFunction.IsMultiplicative.map_prod (fun p : 𝒩          => (p:ℕ))
    Ĕ                                           _ (fun p _ q _ hpq =>
      (𝔯                  p.property q.property).mpr (fun h => hpq (Subtype.ext h)))]
  apply 𝔀                 rfl
  intro p _
  exact ē                                      p.property
theorem qiq {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒩          => {S // S∈A p})) :
    (∏ i, 𝔛                          (qag c i)) =
      ∏ p∈c.1, (-1:ℤ)^(qai c p).card := by
  classical
  simp_rw [qkH]
  rw [qip c (fun _ _ => (-1:ℤ))]
  simp only [𝓳                ]
theorem qmd {ι : Type*} {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒩          => {S // S∈A p})) (i : ι) :
    𝒜        (qag c i) =
      ∑ p∈c.1.filter (fun p => i∈qai c p), 𝒜        (p:ℕ) := by
  classical
  rw [qag, 𝔐            ]
  exact Ĝ             (fun p _ => by exact_mod_cast p.property.ne_zero)
theorem qjN {ι : Type*} (p : ℕ) (z : ι → ℂ) (S : Finset ι) :
    qr p z S = ∏ i∈S, 𝒦           (-(𝒜        p : ℂ)*z i) := by
  rw [qr, 𝓁             , 𝕨              ]
theorem qlX {ι : Type*} [Fintype ι] {A : ℕ → Finset (Finset ι)}
    (c : q4 (fun p : 𝒩          => {S // S∈A p})) (z : ι → ℂ) :
    (∏ p∈c.1, qr p z (qai c p)) =
      𝒦           (-∑ i, (𝒜        (qag c i) : ℂ)*z i) := by
  classical
  simp_rw [qjN]
  rw [← qip c (fun p i => 𝒦           (-(𝒜        (p:ℕ) : ℂ)*z i)),
    ← 𝕽                     , 𝕨              ]
  apply 𝔀                 rfl
  intro i _
  rw [← 𝕨              , qmd, 𝖎                 ]
  congr 1
  simp only [ň             , ← 𝕽                     , neg_mul]
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter Set MeasureTheory Asymptotics
open scoped Topology ContDiff Classical
theorem qlB {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i≠j) :
    qaI {i,j} = {{i},{j},{i,j}} := by
  classical
  ext S
  simp only [qaI, 𝔶               , 𝖍                  ,
    𝖜                ,Finset.mem_singleton]
  constructor
  · rintro ⟨hne,he⟩
    have h : S=∅ ∨ S={i} ∨ S={j} ∨ S={i,j} := by
      have hp := 𝖍.mpr                   he
      simp [ş                     ] at hp
      aesop
    exact h.resolve_left (hne)
  · rintro (rfl|rfl|rfl) <;> simp
@[simp] theorem qe6 (y : ℕ) :
    qC y = ∑ p∈𝓚            y, (1:ℝ)/p := by
  simp only [qC,qaK,one_div]
  exact ł                         (fun p : ℕ => (p:ℝ)⁻¹) (fun p hp => (𝓬.mp                hp).2)
theorem qct (y : ℕ) : 0≤qC y := by
  unfold qC
  exact 𝓗                 (fun _ _ => by positivity)
theorem qkL {x : ℝ} (hx : 0≤x) (hx1 : x≤1) :
    𝒞        x-1≤2*x := by
  have h := Real.norm_exp_sub_one_sub_id_le (x:=x) (by simpa only [𝒪               ,abs_of_nonneg hx] using hx1)
  rw [𝒪               ,𝒪               ,abs_of_nonneg hx] at h
  have hh := (abs_le.mp h).2
  nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1)]
theorem qck (a : ℝ) {s : ℝ} (hs : 0<s) :
    Tendsto (fun y : ℕ => (𝒜        (y:ℝ))^a/(y:ℝ)^s) atTop (𝓝 0) :=
  (isLittleO_log_rpow_rpow_atTop a hs).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
end LargePrimeGaps
end OAI

namespace GPYH1

open Filter Finset Real
open scoped Topology BigOperators

noncomputable def singNat (S : Finset ℕ) : ℝ :=
  OAI.LargePrimeGaps.qay (S.image 𝔾       )

lemma qR_nonneg (H : Finset ℤ) {p : ℕ} (hp : p.Prime) :
    0 ≤ OAI.LargePrimeGaps.qR H p := by
  unfold OAI.LargePrimeGaps.qR
  apply div_nonneg
  · have hpZ : (0 : ℤ) < p := by exact_mod_cast hp.pos
    have hsub : H.image (fun a => a % (p : ℤ)) ⊆ 𝕳          (0 : ℤ) (p : ℤ) := by
      intro r hr
      obtain ⟨a, _, rfl⟩ := 𝒿.mp                hr
      exact 𝔚.mpr              ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ hpZ⟩
    have hc : OAI.LargePrimeGaps.qax H p ≤ p := by
      have h1 := 𝔈                   hsub
      simpa only [OAI.LargePrimeGaps.qax, Int.card_Ico, sub_zero, Int.toNat_natCast] using h1
    have hcR : (OAI.LargePrimeGaps.qax H p : ℝ) ≤ p := by exact_mod_cast hc
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    exact sub_nonneg.mpr ((div_le_one hp0).mpr hcR)
  · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_le
    exact pow_nonneg (by linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hp1]) _

lemma singNat_nonneg (S : Finset ℕ) : 0 ≤ singNat S :=
  tprod_nonneg fun p => qR_nonneg _ p.property

lemma powersetCard_singular_sum_eq (k h : ℕ) :
    (∑ n ∈ OAI.LargePrimeGaps.qh (h := h) (fun _ : Fin k => (1 : ℤ)),
      OAI.LargePrimeGaps.qay (𝒬.image           (OAI.LargePrimeGaps.qt (fun _ : Fin k => (1 : ℤ)) n))) =
    (k.factorial : ℝ) * ∑ S ∈ (𝒱          1 h).powersetCard k, singNat S := by
  classical
  let a0 : Fin k → ℤ := fun _ => 1
  let B := OAI.LargePrimeGaps.qh (h := h) a0
  let Φ : (Fin k → Fin h) → Finset ℕ := fun n => 𝒬.image           (fun i => (n i : ℕ) + 1)
  have hmaps : ∀ n ∈ B, Φ n ∈ (𝒱          1 h).powersetCard k := by
    intro n hn
    have hinjZ : 𝒷                  (OAI.LargePrimeGaps.qt a0 n) := (𝒢.mp                 hn).2
    have hinjN : 𝒷                  (fun i : Fin k => (n i : ℕ) + 1) := by
      intro i j hij
      have hval : (n i : ℕ) = (n j : ℕ) := 𝔤                    hij
      exact hinjZ (by simp [OAI.LargePrimeGaps.qt, a0, hval])
    refine 𝓒.mpr                       ⟨?_, ?_⟩
    · intro x hx
      obtain ⟨i, _, rfl⟩ := 𝒿.mp                hx
      exact 𝓃.mpr              ⟨by omega, by have := (n i).isLt; omega⟩
    · rw [𝓋                              _ hinjN, 𝓏               , 𝓖               ]
  have himg_eq : ∀ n : Fin k → Fin h,
      𝒬.image           (OAI.LargePrimeGaps.qt a0 n) = (Φ n).image 𝔾        := by
    intro n
    ext z
    simp only [Φ, 𝒿               , 𝓉              , true_and, exists_exists_eq_and,
      OAI.LargePrimeGaps.qt, a0]
    constructor <;> (rintro ⟨i, rfl⟩; refine ⟨i, ?_⟩; push_cast; ring)
  have hfib_card : ∀ S ∈ (𝒱          1 h).powersetCard k,
      (B.filter (fun n => Φ n = S)).card = k.factorial := by
    intro S hS
    obtain ⟨hS_sub, hS_card⟩ := 𝓒.mp                       hS
    let iso : Fin k ≃o S := S.orderIsoOfFin hS_card
    have hh_pos_of_mem : ∀ x ∈ S, 1 ≤ x ∧ x ≤ h := fun x hx => 𝓃.mp              (hS_sub hx)
    let ψ : Equiv.Perm (Fin k) → (Fin k → Fin h) := fun σ i =>
      ⟨(iso (σ i)).1 - 1, by
        have := hh_pos_of_mem (iso (σ i)).1 (iso (σ i)).2
        omega⟩
    have hcard_perm : (𝒬           : Finset (Equiv.Perm (Fin k))).card = k.factorial := by
      rw [𝓏               , į                , 𝓖               ]
    rw [← hcard_perm]
    symm
    refine 𝕁               (fun σ _ => ψ σ) ?_ ?_ ?_
    · intro σ _
      refine 𝒢.mpr                 ⟨𝒢.mpr                 ⟨𝓉               _, ?_⟩, ?_⟩
      · intro i j hij
        dsimp [OAI.LargePrimeGaps.qt, a0, ψ] at hij
        have h1 := hh_pos_of_mem (iso (σ i)).1 (iso (σ i)).2
        have h2 := hh_pos_of_mem (iso (σ j)).1 (iso (σ j)).2
        have heq_val : (iso (σ i)).1 = (iso (σ j)).1 := by omega
        exact σ.injective (iso.injective (Subtype.ext heq_val))
      · ext x
        simp only [Φ, ψ, 𝒿               , 𝓉              , true_and]
        constructor
        · rintro ⟨i, rfl⟩
          have h1 := hh_pos_of_mem (iso (σ i)).1 (iso (σ i)).2
          have heq : (iso (σ i)).1 - 1 + 1 = (iso (σ i)).1 := by omega
          rw [heq]
          exact (iso (σ i)).2
        · intro hxS
          let j : Fin k := σ.symm (iso.symm ⟨x, hxS⟩)
          refine ⟨j, ?_⟩
          have hj_eq : iso (σ j) = ⟨x, hxS⟩ := by simp [j]
          have h1 := hh_pos_of_mem x hxS
          rw [hj_eq]
          dsimp
          omega
    · intro σ₁ _ σ₂ _ hψ
      apply Equiv.ext
      intro i
      have hi := congrFun hψ i
      have hi' : ((ψ σ₁ i : Fin h) : ℕ) = (ψ σ₂ i : ℕ) := congrArg Fin.val hi
      dsimp [ψ] at hi'
      have h1 := hh_pos_of_mem (iso (σ₁ i)).1 (iso (σ₁ i)).2
      have h2 := hh_pos_of_mem (iso (σ₂ i)).1 (iso (σ₂ i)).2
      have heq_val : (iso (σ₁ i)).1 = (iso (σ₂ i)).1 := by omega
      exact iso.injective (Subtype.ext heq_val)
    · intro n hn
      obtain ⟨hnB, hnΦ⟩ := 𝒢.mp                 hn
      have hinjZ : 𝒷                  (OAI.LargePrimeGaps.qt a0 n) := (𝒢.mp                 hnB).2
      have hinjN : 𝒷                  (fun i : Fin k => (n i : ℕ) + 1) := by
        intro i j hij
        have hval : (n i : ℕ) = (n j : ℕ) := 𝔤                    hij
        exact hinjZ (by simp [OAI.LargePrimeGaps.qt, a0, hval])
      let g : Fin k → S := fun i => ⟨(n i : ℕ) + 1, by
        rw [← hnΦ]
        exact 𝕹                       _ (𝓉               i)⟩
      have hginj : 𝒷                  g := fun i j hij => hinjN (congrArg Subtype.val hij)
      have hcard_eq : 𝕷            (Fin k) = 𝕷            S := by
        rw [𝓖               , 𝖛               , hS_card]
      have hg_bij : Ĩ                  g :=
        (ı                                        g).mpr ⟨hginj, hcard_eq⟩
      let σ : Equiv.Perm (Fin k) := (Equiv.ofBijective g hg_bij).trans iso.toEquiv.symm
      refine ⟨σ, 𝓉               σ, ?_⟩
      funext i
      apply Fin.ext
      dsimp [ψ, σ]
      have hiso : iso (iso.symm (g i)) = g i := iso.apply_symm_apply (g i)
      change (iso (iso.symm (g i))).1 - 1 = (n i : ℕ)
      rw [hiso]
      dsimp [g]
  rw [← Ō                               hmaps]
  rw [𝓁             ]
  refine 𝒾                rfl fun S hS => ?_
  have hcongr : ∑ x ∈ B.filter (fun n => Φ n = S),
      OAI.LargePrimeGaps.qay (𝒬.image           (OAI.LargePrimeGaps.qt a0 x)) =
      ∑ _x ∈ B.filter (fun n => Φ n = S), singNat S := by
    refine 𝒾                rfl fun x hx => ?_
    rw [himg_eq x, (𝒢.mp                 hx).2]
    rfl
  rw [hcongr, 𝓊               , nsmul_eq_mul, hfib_card S hS]

theorem tendsto_powersetCard_singular_mean {k : ℕ} (_hk : 0 < k) :
    Tendsto (fun h : ℕ => ((k.factorial : ℝ) / (h : ℝ) ^ k) *
      ∑ S ∈ (𝒱          1 h).powersetCard k, singNat S) atTop (𝓝 1) := by
  have herr := OAI.LargePrimeGaps.qjI k (K := 1) zero_lt_one
  have hbd := OAI.LargePrimeGaps.qgg k (K := 1) zero_lt_one
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hbd, herr.eventually (Iio_mem_nhds hε), eventually_ge_atTop 1] with h hbd_h herr_h _hh1
  have hd : OAI.LargePrimeGaps.qcs (h := h) (fun _ : Fin k => (1 : ℤ)) (1 * h) := by
    intro n i j
    dsimp [OAI.LargePrimeGaps.qt]
    have hi := (n i).isLt
    have hj := (n j).isLt
    omega
  have h1 := hbd_h (fun _ => 1) hd
  rw [Real.dist_eq]
  have heq : ((k.factorial : ℝ) / (h : ℝ) ^ k) *
      (∑ S ∈ (𝒱          1 h).powersetCard k, singNat S) =
      OAI.LargePrimeGaps.qaH (h := h) (fun _ : Fin k => (1 : ℤ)) := by
    unfold OAI.LargePrimeGaps.qaH
    rw [powersetCard_singular_sum_eq k h]
    ring
  rw [heq]
  exact lt_of_le_of_lt h1 herr_h

end GPYH1

namespace GPYH1

open Filter Finset Real
open scoped Topology BigOperators ArithmeticFunction.Moebius

def nuNat (S : Finset ℕ) (p : ℕ) : ℕ :=
  (S.image (fun a => a % p)).card

def nuProd (S : Finset ℕ) (D : ℕ) : ℕ :=
  ∏ p ∈ D.primeFactors, nuNat S p

lemma nuNat_le_card (S : Finset ℕ) (p : ℕ) : nuNat S p ≤ S.card :=
  𝖆                   

lemma mod_prime_solutions_card (S : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    ((𝒶            p).filter (fun r => p ∣ ∏ a ∈ S, (r + a))).card = nuNat S p := by
  classical
  have hiff : ∀ r < p, (p ∣ ∏ a ∈ S, (r + a)) ↔ ∃ b ∈ S.image (fun a => a % p), r = (p - b) % p := by
    intro r hr
    rw [hp.prime.dvd_finsetProd_iff]
    constructor
    · rintro ⟨a, haS, hdvd⟩
      refine ⟨a % p, 𝕹                       _ haS, ?_⟩
      set b := a % p
      have h1 : (r + b) % p = 0 := by
        have h0 := 𝕂.mp                       hdvd
        rw [𝕲          , 𝓐                hr] at h0
        exact h0
      have hb_lt : b < p := 𝓹          a hp.pos
      by_cases hb0 : b = 0
      · rw [hb0, 𝖇           , 𝕦           ]
        rw [hb0, add_zero, 𝓐                hr] at h1
        exact h1
      · have hpb : p - b < p := by omega
        rw [𝓐                hpb]
        obtain ⟨q, hq⟩ := 𝖌                      h1
        have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; omega
        have hq2 : q < 2 := by
          by_contra hge
          have hmul : p * 2 ≤ p * q := 𝕜                   p (by omega)
          omega
        have hq1 : q = 1 := by omega
        rw [hq1, mul_one] at hq
        omega
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, haS, rfl⟩ := 𝒿.mp                hb
      refine ⟨a, haS, 𝖌                      ?_⟩
      set u := a % p
      have hu_lt : u < p := 𝓹          a hp.pos
      rw [𝕲          , Nat.mod_mod]
      by_cases hu0 : u = 0
      · simp [u, hu0]
      · have hpu : p - u < p := by omega
        rw [𝓐                hpu]
        have : p - u + u = p := by omega
        rw [this, 𝕦           ]
  symm
  refine 𝕁               (fun b _ => (p - b) % p) ?_ ?_ ?_
  · intro b hb
    have hlt : (p - b) % p < p := 𝓹          _ hp.pos
    exact 𝒢.mpr                 ⟨𝒵.mpr                hlt, (hiff _ hlt).mpr ⟨b, hb, rfl⟩⟩
  · intro b₁ hb₁ b₂ hb₂ heq
    obtain ⟨a₁, _, rfl⟩ := 𝒿.mp                hb₁
    obtain ⟨a₂, _, rfl⟩ := 𝒿.mp                hb₂
    set u₁ := a₁ % p
    set u₂ := a₂ % p
    have h1 : u₁ < p := 𝓹          a₁ hp.pos
    have h2 : u₂ < p := 𝓹          a₂ hp.pos
    by_cases z1 : u₁ = 0 <;> by_cases z2 : u₂ = 0
    · omega
    · have hp2 : p - u₂ < p := by omega
      rw [z1, 𝖇           , 𝕦           , 𝓐                hp2] at heq; omega
    · have hp1 : p - u₁ < p := by omega
      rw [z2, 𝖇           , 𝕦           , 𝓐                hp1] at heq; omega
    · have hp1 : p - u₁ < p := by omega
      have hp2 : p - u₂ < p := by omega
      rw [𝓐                hp1, 𝓐                hp2] at heq; omega
  · intro r hr
    obtain ⟨hr_lt, hdvd⟩ := 𝒢.mp                 hr
    obtain ⟨b, hb, rfl⟩ := (hiff r (𝒵.mp                hr_lt)).mp hdvd
    exact ⟨b, hb, rfl⟩

lemma prod_add_mod_eq (S : Finset ℕ) (m : ℕ) (x : ℕ) :
    (∏ a ∈ S, (x + a)) % m = (∏ a ∈ S, (x % m + a)) % m := by
  classical
  have h : x ≡ x % m [MOD m] := (Nat.mod_modEq x m).symm
  have hprod : (∏ a ∈ S, (x + a)) ≡ (∏ a ∈ S, (x % m + a)) [MOD m] := by
    induction S using 𝓜                   with
    | empty => rfl
    | insert a s ha ih =>
      rw [𝓅                  ha, 𝓅                  ha]
      exact (h.add_right a).mul ih
  exact hprod

lemma dvd_prod_add_mod_iff (S : Finset ℕ) (m x : ℕ) :
    m ∣ ∏ a ∈ S, (x + a) ↔ m ∣ ∏ a ∈ S, (x % m + a) := by
  rw [𝕂                      , 𝕂                      , prod_add_mod_eq]

lemma crt_solutions_mul (S : Finset ℕ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hcop : 𝔙           m n) :
    ((𝒶            (m * n)).filter (fun c => m * n ∣ ∏ a ∈ S, (c + a))).card =
    ((𝒶            m).filter (fun c => m ∣ ∏ a ∈ S, (c + a))).card *
    ((𝒶            n).filter (fun c => n ∣ ∏ a ∈ S, (c + a))).card := by
  classical
  rw [← 𝕕                  ]
  have hinj : ĥ         (fun c : ℕ => (c % m, c % n)) ↑(𝒶            (m * n)) := by
    intro x hx y hy heq
    have hx_lt : x < m * n := 𝒵.mp                (𝓓.mp              hx)
    have hy_lt : y < m * n := 𝒵.mp                (𝓓.mp              hy)
    have hxm : x ≡ y [MOD m] := Prod.mk.inj heq |>.1
    have hxn : x ≡ y [MOD n] := Prod.mk.inj heq |>.2
    wlog hle : x ≤ y generalizing x y
    · exact (this hy hx heq.symm hy_lt hx_lt hxm.symm hxn.symm (by omega)).symm
    have hdm : m ∣ y - x := (ą                  hle).mp hxm
    have hdn : n ∣ y - x := (ą                  hle).mp hxn
    have hdmn : m * n ∣ y - x := hcop.mul_dvd_of_dvd_of_dvd hdm hdn
    have hzero : y - x = 0 := 𝖀                        hdmn (by omega)
    omega
  have hmaps_all : Set.MapsTo (fun c : ℕ => (c % m, c % n)) ↑(𝒶            (m * n))
      ↑(𝒶            m ×ˢ 𝒶            n) := by
    intro c _
    exact 𝓓.mpr              (𝔏.mpr                  ⟨𝒵.mpr                (𝓹          c hm),
      𝒵.mpr                (𝓹          c hn)⟩)
  have hsurj : Set.SurjOn (fun c : ℕ => (c % m, c % n)) ↑(𝒶            (m * n))
      ↑(𝒶            m ×ˢ 𝒶            n) := by
    apply Ł                                 _ hmaps_all hinj
    simp [𝕕                  ]
  refine 𝕁               (fun c _ => (c % m, c % n)) ?_ ?_ ?_
  · intro c hc
    obtain ⟨hc_lt, hdvd⟩ := 𝒢.mp                 hc
    have hdm : m ∣ ∏ a ∈ S, (c % m + a) :=
      (dvd_prod_add_mod_iff S m c).mp (dvd_trans ⟨n, rfl⟩ hdvd)
    have hdn : n ∣ ∏ a ∈ S, (c % n + a) :=
      (dvd_prod_add_mod_iff S n c).mp (dvd_trans ⟨m, mul_comm m n⟩ hdvd)
    exact 𝔏.mpr                  ⟨𝒢.mpr                 ⟨𝒵.mpr                (𝓹          c hm), hdm⟩,
      𝒢.mpr                 ⟨𝒵.mpr                (𝓹          c hn), hdn⟩⟩
  · intro x hx y hy heq
    exact hinj (𝓓.mpr              (𝒢.mp                 hx).1)
      (𝓓.mpr              (𝒢.mp                 hy).1) heq
  · intro pr hpr
    obtain ⟨hpr1, hpr2⟩ := 𝔏.mp                  hpr
    obtain ⟨h1_lt, hd1⟩ := 𝒢.mp                 hpr1
    obtain ⟨h2_lt, hd2⟩ := 𝒢.mp                 hpr2
    obtain ⟨c, hc_mem, hceq⟩ := hsurj (𝓓.mpr              (𝔏.mpr                  ⟨h1_lt, h2_lt⟩))
    have hc1 : c % m = pr.1 := Prod.mk.inj hceq |>.1
    have hc2 : c % n = pr.2 := Prod.mk.inj hceq |>.2
    refine ⟨c, 𝒢.mpr                 ⟨𝓓.mp              hc_mem, ?_⟩, hceq⟩
    apply hcop.mul_dvd_of_dvd_of_dvd
    · rw [dvd_prod_add_mod_iff, hc1]; exact hd1
    · rw [dvd_prod_add_mod_iff, hc2]; exact hd2

lemma squarefree_solutions_card (S : Finset ℕ) {D : ℕ} (hD : Squarefree D) :
    ((𝒶            D).filter (fun c => D ∣ ∏ a ∈ S, (c + a))).card = nuProd S D := by
  classical
  have hprod : ∏ p ∈ D.primeFactors, p = D := 𝓌                                   hD
  unfold nuProd
  conv_lhs => rw [← hprod]
  suffices ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      ((𝒶            (∏ p ∈ P, p)).filter (fun c => (∏ p ∈ P, p) ∣ ∏ a ∈ S, (c + a))).card =
      ∏ p ∈ P, nuNat S p by
    exact this D.primeFactors (fun p hp => 𝕵                             hp)
  intro P
  induction P using 𝓜                   with
  | empty => simp
  | insert p s hp ih =>
    intro hPs
    have hpP := hPs p (𝓎                      p s)
    have hsP : ∀ q ∈ s, q.Prime := fun q hq => hPs q (𝓀                        hq)
    have hcop : 𝔙           p (∏ q ∈ s, q) :=
      𝕰                      fun q hq => (𝔯                  hpP (hsP q hq)).mpr (fun e => hp (e ▸ hq))
    have hs_pos : 0 < ∏ q ∈ s, q := 𝕀               fun q hq => (hsP q hq).pos
    rw [𝓅                  hp, 𝓅                  hp,
      crt_solutions_mul S hpP.pos hs_pos hcop, mod_prime_solutions_card S hpP, ih hsP]

lemma range_residue_count_approx (M : ℕ) {D c : ℕ} (hD : 0 < D) (hc : c < D) :
    |(((𝒶            M).filter (fun m => m % D = c)).card : ℝ) - (M : ℝ) / D| ≤ 1 := by
  classical
  have hlo : M / D ≤ ((𝒶            M).filter (fun m => m % D = c)).card := by
    rw [← 𝔁                 (M / D)]
    refine 𝓨                            (fun q => D * q + c) ?_ ?_
    · intro q hq
      have hq' : q < M / D := 𝒵.mp                (𝓓.mp              hq)
      have hd : D * (M / D) ≤ M := Nat.mul_div_le M D
      have hstep : D * q + D ≤ D * (M / D) := by
        simpa [ġ           ] using 𝕜                   D (Č                 hq')
      refine 𝓓.mpr              (𝒢.mpr                 ⟨𝒵.mpr                ?_, ?_⟩)
      · dsimp; omega
      · simp [𝕲          , 𝓐                hc]
    · intro q₁ _ q₂ _ heq
      exact 𝔳                         hD (𝔤                    heq)
  have hhi : ((𝒶            M).filter (fun m => m % D = c)).card ≤ M / D + 1 := by
    rw [← 𝔁                 (M / D + 1)]
    refine 𝓨                            (fun m => m / D) ?_ ?_
    · intro m hm
      have hm' : m < M := 𝒵.mp                (𝒢.mp                 (𝓓.mp              hm)).1
      have : m / D ≤ M / D := 𝖚                    hm'.le
      refine 𝓓.mpr              (𝒵.mpr                ?_)
      dsimp; omega
    · intro m₁ hm₁ m₂ hm₂ heq
      have h1 := 𝔓               m₁ D
      have h2 := 𝔓               m₂ D
      have r1 := (𝒢.mp                 (𝓓.mp              hm₁)).2
      have r2 := (𝒢.mp                 (𝓓.mp              hm₂)).2
      dsimp at heq
      rw [heq, r1] at h1
      rw [r2] at h2
      omega
  have hdiv_eq : ((M / D : ℕ) : ℝ) * D + (M % D : ℕ) = M := by
    exact_mod_cast (by simpa [𝕥           ] using 𝔓               M D)
  have hrem_lt : ((M % D : ℕ) : ℝ) < D := by exact_mod_cast 𝓹          M hD
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hloR : (M : ℝ) / D - 1 ≤ ((M / D : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hDR]; linarith
  have hhiR : ((M / D + 1 : ℕ) : ℝ) ≤ (M : ℝ) / D + 1 := by
    push_cast
    have : ((M / D : ℕ) : ℝ) ≤ (M : ℝ) / D := by
      rw [le_div_iff₀ hDR]
      have : (0 : ℝ) ≤ (M % D : ℕ) := 𝒸               _
      linarith
    linarith
  have hc_lo : ((M / D : ℕ) : ℝ) ≤ (((𝒶            M).filter (fun m => m % D = c)).card : ℝ) := by
    exact_mod_cast hlo
  have hc_hi : (((𝒶            M).filter (fun m => m % D = c)).card : ℝ) ≤ ((M / D + 1 : ℕ) : ℝ) := by
    exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith

lemma interval_residue_count_approx (N : ℕ) {D c : ℕ} (hD : 0 < D) (hc : c < D) :
    |(((𝒻          N (2 * N)).filter (fun n => n % D = c)).card : ℝ) - (N : ℝ) / D| ≤ 2 := by
  classical
  let A := (𝒶            (2 * N + 1)).filter (fun n => n % D = c)
  let B := (𝒶            (N + 1)).filter (fun n => n % D = c)
  have hsub : B ⊆ A := by
    intro n hn
    obtain ⟨hn_lt, hmod⟩ := 𝒢.mp                 hn
    exact 𝒢.mpr                 ⟨𝒵.mpr                (by have := 𝒵.mp                hn_lt; omega), hmod⟩
  have hdiff : (𝒻          N (2 * N)).filter (fun n => n % D = c) = A \ B := by
    ext n
    simp only [A, B, 𝒢                , Ď             , Finset.mem_sdiff, 𝒵               ]
    constructor
    · rintro ⟨⟨h1, h2⟩, hmod⟩; exact ⟨⟨by omega, hmod⟩, fun h => by omega⟩
    · rintro ⟨⟨h2, hmod⟩, hnot⟩
      have h1 : N < n := by by_contra hle; exact hnot ⟨by omega, hmod⟩
      exact ⟨⟨h1, by omega⟩, hmod⟩
  have hcard : (((𝒻          N (2 * N)).filter (fun n => n % D = c)).card : ℝ) = (A.card : ℝ) - (B.card : ℝ) := by
    rw [hdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, 𝕄            (𝔈                   hsub)]
  rw [hcard]
  have hA := range_residue_count_approx (2 * N + 1) hD hc
  have hB := range_residue_count_approx (N + 1) hD hc
  have heq : ((A.card : ℝ) - (B.card : ℝ)) - (N : ℝ) / D =
      ((A.card : ℝ) - ((2 * N + 1 : ℕ) : ℝ) / D) - ((B.card : ℝ) - ((N + 1 : ℕ) : ℝ) / D) := by
    push_cast; ring
  rw [heq]
  exact (abs_sub _ _).trans (by linarith)

lemma sifted_interval_approx (S : Finset ℕ) (N : ℕ) {D : ℕ} (hD : Squarefree D) :
    |(((𝒻          N (2 * N)).filter (fun n => D ∣ ∏ a ∈ S, (n + a))).card : ℝ) -
      (N : ℝ) * (nuProd S D : ℝ) / D| ≤ 2 * (nuProd S D : ℝ) := by
  classical
  have hDpos : 0 < D := 𝓼                  hD.ne_zero
  let Ω := (𝒶            D).filter (fun c => D ∣ ∏ a ∈ S, (c + a))
  have hΩ_card : Ω.card = nuProd S D := squarefree_solutions_card S hD
  have hpart : ((𝒻          N (2 * N)).filter (fun n => D ∣ ∏ a ∈ S, (n + a))).card =
      ∑ c ∈ Ω, ((𝒻          N (2 * N)).filter (fun n => n % D = c)).card := by
    have hmaps : ∀ n ∈ (𝒻          N (2 * N)).filter (fun n => D ∣ ∏ a ∈ S, (n + a)),
        n % D ∈ Ω := by
      intro n hn
      obtain ⟨_, hdvd⟩ := 𝒢.mp                 hn
      exact 𝒢.mpr                 ⟨𝒵.mpr                (𝓹          n hDpos),
        (dvd_prod_add_mod_iff S D n).mp hdvd⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine 𝒾                rfl fun c hc => ?_
    congr 1
    ext n
    simp only [𝒢                ]
    constructor
    · rintro ⟨⟨hnI, _⟩, rfl⟩; exact ⟨hnI, rfl⟩
    · rintro ⟨hnI, rfl⟩
      exact ⟨⟨hnI, (dvd_prod_add_mod_iff S D n).mpr (𝒢.mp                 hc).2⟩, rfl⟩
  rw [hpart, Nat.cast_sum, ← hΩ_card]
  have hmain : (N : ℝ) * (Ω.card : ℝ) / D = ∑ _c ∈ Ω, (N : ℝ) / D := by
    rw [𝓊               , nsmul_eq_mul]; ring
  rw [hmain, ← 𝓩                     ]
  calc |∑ c ∈ Ω, ((((𝒻          N (2 * N)).filter (fun n => n % D = c)).card : ℝ) - (N : ℝ) / D)|
      ≤ ∑ c ∈ Ω, |(((𝒻          N (2 * N)).filter (fun n => n % D = c)).card : ℝ) - (N : ℝ) / D| :=
        𝓱                         _ _
    _ ≤ ∑ _c ∈ Ω, (2 : ℝ) := 𝒴                 fun c hc =>
        interval_residue_count_approx N hDpos (𝒵.mp                (𝒢.mp                 hc).1)
    _ = 2 * (Ω.card : ℝ) := by simp [mul_comm]

lemma finset_prod_rpow_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using 𝓜                   with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    rw [𝓅                  ha, 𝓅                  ha,
      𝕼             (hf a (𝓎                      a s))
        (𝔨                  fun i hi => hf i (𝓀                        hi)),
      ih (fun i hi => hf i (𝓀                        hi))]

lemma one_le_finset_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using 𝓜                   with
  | empty => simp
  | insert a s ha ih =>
    rw [𝓅                  ha]
    exact one_le_mul_of_one_le_of_one_le (hf a (𝓎                      a s))
      (ih fun i hi => hf i (𝓀                        hi))

lemma nuProd_bound {k : ℕ} (hk : 0 < k) {S : Finset ℕ} (hS : S.card = k) {D : ℕ} (hD : Squarefree D) :
    (nuProd S D : ℝ) ≤ (k ^ (k ^ 4) : ℝ) * (D : ℝ) ^ (1 / 4 : ℝ) := by
  classical
  unfold nuProd
  rw [𝔐            ]
  let P_small := D.primeFactors.filter (fun p => p < k ^ 4)
  let P_large := D.primeFactors.filter (fun p => ¬ p < k ^ 4)
  rw [← 𝕒                                      D.primeFactors (fun p => p < k ^ 4)]
  have h1 : (∏ p ∈ P_small, (nuNat S p : ℝ)) ≤ (k : ℝ) ^ (k ^ 4) := by
    have hsub : P_small ⊆ 𝒶            (k ^ 4) := fun p hp =>
      𝒵.mpr                (𝒢.mp                 hp).2
    have hcard : P_small.card ≤ k ^ 4 := (𝔈                   hsub).trans_eq (𝔁                 _)
    calc (∏ p ∈ P_small, (nuNat S p : ℝ))
        ≤ ∏ _p ∈ P_small, (k : ℝ) := 𝓈                   (fun _ _ => 𝒸               _)
            (fun p _ => by exact_mod_cast (hS ▸ nuNat_le_card S p))
      _ = (k : ℝ) ^ P_small.card := by simp
      _ ≤ (k : ℝ) ^ (k ^ 4) := by exact_mod_cast 𝖙                    hk hcard
  have h2 : (∏ p ∈ P_large, (nuNat S p : ℝ)) ≤ (D : ℝ) ^ (1 / 4 : ℝ) := by
    calc (∏ p ∈ P_large, (nuNat S p : ℝ))
        ≤ ∏ p ∈ P_large, (p : ℝ) ^ (1 / 4 : ℝ) := by
          refine 𝓈                   (fun _ _ => 𝒸               _) fun p hp => ?_
          have hp_ge : k ^ 4 ≤ p := not_lt.mp (𝒢.mp                 hp).2
          have hnu : (nuNat S p : ℝ) ≤ k := by exact_mod_cast (hS ▸ nuNat_le_card S p)
          have hk_rpow : (k : ℝ) = ((k : ℝ) ^ 4) ^ (1 / 4 : ℝ) := by
            rw [← 𝔟                , ← 𝔎             (𝒸               k)]
            norm_num
          have hle : ((k : ℝ) ^ 4) ^ (1 / 4 : ℝ) ≤ (p : ℝ) ^ (1 / 4 : ℝ) := by
            apply 𝔡                 (by positivity) _ (by norm_num)
            exact_mod_cast hp_ge
          linarith
      _ ≤ ∏ p ∈ D.primeFactors, (p : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← 𝕒                                      D.primeFactors (fun p => ¬ p < k ^ 4)]
          have hone : 1 ≤ ∏ p ∈ D.primeFactors.filter (fun p => ¬¬p < k ^ 4), (p : ℝ) ^ (1 / 4 : ℝ) := by
            refine one_le_finset_prod_real _ _ fun p hp => ?_
            have hpP := 𝕵                             (𝒢.mp                 hp).1
            exact Real.one_le_rpow (by exact_mod_cast hpP.one_le) (by norm_num)
          exact le_mul_of_one_le_right (𝔨                  fun _ _ => by positivity) hone
      _ = (∏ p ∈ D.primeFactors, (p : ℝ)) ^ (1 / 4 : ℝ) :=
          (finset_prod_rpow_nonneg _ _ (fun _ _ => 𝒸               _) (1 / 4 : ℝ)).symm
      _ = (D : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← 𝔐            , 𝓌                                   hD]
  exact mul_le_mul h1 h2 (𝔨                  fun _ _ => 𝒸               _) (by positivity)

end GPYH1

namespace GPYH1

open Filter MeasureTheory Set
open scoped Topology FourierTransform

lemma integrableOn_pow_div_fac_exp_real {σ : ℝ} (hσ : 0 < σ) (k : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ k / (k.factorial : ℝ) * 𝒞        (-σ * x)) (Ioi 0) := by
  set c : ℝ := σ / 2
  have hc : 0 < c := half_pos hσ
  have hdom : IntegrableOn (fun x : ℝ => c ^ (-(k : ℤ)) * 𝒞        (-c * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).const_mul _
  refine Integrable.mono' hdom (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  have hx0 : 0 ≤ x := le_of_lt hx
  have hcx : 0 ≤ c * x := mul_nonneg hc.le hx0
  have hpow_le : (c * x) ^ k / (k.factorial : ℝ) ≤ 𝒞        (c * x) :=
    𝕯                             (x := c * x) hcx k
  rw [𝒪               , abs_of_nonneg (mul_nonneg (div_nonneg (pow_nonneg hx0 k) (𝒸               _)) (𝓙            _).le)]
  have hc_pow : x ^ k / (k.factorial : ℝ) = c ^ (-(k : ℤ)) * ((c * x) ^ k / (k.factorial : ℝ)) := by
    rw [zpow_neg, zpow_natCast, mul_pow]
    have hcne : c ^ k ≠ 0 := pow_ne_zero k hc.ne'
    field_simp
  rw [hc_pow]
  calc c ^ (-(k : ℤ)) * ((c * x) ^ k / (k.factorial : ℝ)) * 𝒞        (-σ * x)
      ≤ c ^ (-(k : ℤ)) * 𝒞        (c * x) * 𝒞        (-σ * x) := by gcongr
    _ = c ^ (-(k : ℤ)) * (𝒞        (c * x) * 𝒞        (-σ * x)) := by ring
    _ = c ^ (-(k : ℤ)) * 𝒞        (-c * x) := by
        rw [← 𝓵           ]; congr 2; dsimp [c]; ring

lemma integrableOn_pow_div_fac_exp {z : ℂ} (hz : 0 < z.re) (k : ℕ) :
    IntegrableOn (fun x : ℝ => (((x ^ k / k.factorial : ℝ) : ℂ) * 𝒦           (-z * x))) (Ioi 0) := by
  refine Integrable.mono' (integrableOn_pow_div_fac_exp_real hz k)
    (Continuous.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  rw [norm_mul, 𝒰                , 𝒪               , 𝓺               ,
    abs_of_nonneg (div_nonneg (pow_nonneg (le_of_lt hx) k) (𝒸               _))]
  simp only [neg_mul, 𝔃             , 𝔖             , 𝓦                , 𝓾                ,
    mul_zero, sub_zero, le_refl]

/-- Laplace transform of `x^m / m! * exp(-z * x)` on `(0, ∞)` for `0 < z.re`. -/
lemma laplace_pow_div_factorial {z : ℂ} (hz : 0 < z.re) :
    ∀ m : ℕ, ∫ x in Ioi (0 : ℝ), (((x ^ m / m.factorial : ℝ) : ℂ) * 𝒦           (-z * x)) =
      1 / z ^ (m + 1) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  intro m
  induction m with
  | zero =>
    simp only [pow_zero, Ć                 , 𝔉           , div_self one_ne_zero,
      𝔧                 , one_mul, zero_add]
    simpa [one_div, neg_div] using integral_exp_mul_complex_Ioi (a := -z) (by simp [hz]) 0
  | succ m ih =>
    let F : ℝ → ℂ := fun t => -(((t ^ (m + 1) / (m + 1).factorial : ℝ) : ℂ) * 𝒦           (-z * t)) / z
    have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt F
        ((((x ^ (m + 1) / (m + 1).factorial : ℝ) : ℂ) * 𝒦           (-z * x)) -
          (((x ^ m / m.factorial : ℝ) : ℂ) * 𝒦           (-z * x)) / z) x := by
      intro x _
      have hp_real : HasDerivAt (fun t : ℝ => t ^ (m + 1) / ((m + 1).factorial : ℝ))
          (x ^ m / (m.factorial : ℝ)) x := by
        have h1 := (hasDerivAt_pow (m + 1) x).div_const ((m + 1).factorial : ℝ)
        exact h1.congr_deriv (by
          simp only [Ĉ                 ]
          rw [𝔮                 , 𝔬           ]
          have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp)
      have hp : HasDerivAt (fun t : ℝ => ((t ^ (m + 1) / (m + 1).factorial : ℝ) : ℂ))
          ((x ^ m / m.factorial : ℝ) : ℂ) x :=
        hp_real.ofReal_comp
      have he : HasDerivAt (fun t : ℝ => 𝒦           (-z * t)) (-z * 𝒦           (-z * x)) x := by
        have h1 := ((𝖗.hasDerivAt                 (x := x)).const_mul (-z)).cexp
        exact h1.congr_deriv (by simp [mul_comm])
      have hprod := ((hp.mul he).neg).div_const z
      exact hprod.congr_deriv (by field_simp; ring)
    have hint_m : ∀ k : ℕ, IntegrableOn (fun x : ℝ => (((x ^ k / k.factorial : ℝ) : ℂ) * 𝒦           (-z * x))) (Ioi 0) :=
      integrableOn_pow_div_fac_exp hz
    have htend : Tendsto F atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hreal : Tendsto (fun t : ℝ => (z.re * t) ^ (m + 1) * 𝒞        (-(z.re * t))) atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m + 1)).comp (tendsto_id.const_mul_atTop hz)
      have hscaled : Tendsto (fun t : ℝ => (z.re ^ (m + 1))⁻¹ / ((m + 1).factorial : ℝ) / ‖z‖ *
          ((z.re * t) ^ (m + 1) * 𝒞        (-(z.re * t)))) atTop (𝓝 0) := by
        simpa using hreal.const_mul ((z.re ^ (m + 1))⁻¹ / ((m + 1).factorial : ℝ) / ‖z‖)
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hscaled
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      dsimp [F]
      rw [norm_div, norm_neg, norm_mul, 𝒰                , 𝒪               ,
        abs_of_nonneg (div_nonneg (pow_nonneg ht _) (𝒸               _)), 𝓺               ]
      simp only [neg_mul, 𝔃             , 𝔖             , 𝓦                , 𝓾                ,
        mul_zero, sub_zero, mul_pow]
      have hzre_ne : z.re ^ (m + 1) ≠ 0 := pow_ne_zero _ hz.ne'
      exact le_of_eq (by field_simp)
    have htotal := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      ((hint_m (m + 1)).sub ((hint_m m).div_const z)) htend
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, zero_sub, neg_zero, integral_sub (hint_m (m + 1)) ((hint_m m).div_const z),
      integral_div, ih, sub_eq_zero] at htotal
    rw [htotal]
    field_simp
    ring

/-- Perron integral on `Re(s) = σ > 0` for `m ≥ 1` via 1D Fourier inversion. -/
theorem perron_integral_eq {σ : ℝ} (hσ : 0 < σ) {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 0 < y) :
    ((2 * Real.pi)⁻¹ : ℂ) * (∫ t : ℝ, 𝒦           (((σ : ℂ) + Complex.I * t) * 𝒜        y) /
        ((σ : ℂ) + Complex.I * t) ^ (m + 1)) =
      if 1 ≤ y then ((𝒜        y ^ m / m.factorial : ℝ) : ℂ) else 0 := by
  let f : ℝ → ℂ := fun x => if 0 ≤ x then (((x ^ m / m.factorial : ℝ) : ℂ) * 𝒦           (-(σ : ℂ) * x)) else 0
  have hf_cont : Continuous f := by
    have hfeq_max : f = fun x : ℝ => (((max x 0 ^ m / m.factorial : ℝ) : ℂ) * 𝒦           (-(σ : ℂ) * x)) := by
      ext x; dsimp [f]
      by_cases hx : 0 ≤ x
      · rw [if_pos hx, max_eq_left hx]
      · rw [if_neg hx, max_eq_right (le_of_not_ge hx), zero_pow (by omega : m ≠ 0)]; simp
    rw [hfeq_max]
    fun_prop
  have hf_int : Integrable f volume := by
    have h1 : IntegrableOn (fun x : ℝ => (((x ^ m / m.factorial : ℝ) : ℂ) * 𝒦           (-(σ : ℂ) * x))) (Ici 0) := by
      rw [integrableOn_Ici_iff_integrableOn_Ioi]
      exact integrableOn_pow_div_fac_exp (by simp [hσ]) m
    have hfeq : f = (Ici (0 : ℝ)).indicator
        (fun x : ℝ => (((x ^ m / m.factorial : ℝ) : ℂ) * 𝒦           (-(σ : ℂ) * x))) := by
      ext x; simp [f, 𝖟                  ]
    rwa [hfeq, integrable_indicator_iff measurableSet_Ici]
  have hfour_eq : ∀ ξ : ℝ, (𝓕 f) ξ = 1 / ((σ : ℂ) + 2 * Real.pi * Complex.I * ξ) ^ (m + 1) := by
    intro ξ
    rw [Real.fourier_eq']
    have hfeq : (fun v : ℝ => 𝒦           (↑(-2 * Real.pi * inner ℝ v ξ) * Complex.I) • f v) =
        (Ici (0 : ℝ)).indicator (fun v : ℝ => (((v ^ m / m.factorial : ℝ) : ℂ) *
          𝒦           (-((σ : ℂ) + 2 * Real.pi * Complex.I * ξ) * v))) := by
      ext v
      by_cases hv : 0 ≤ v
      · simp only [f, hv, ↓reduceIte, mem_Ici, 𝔅                   , smul_eq_mul, Real.inner_apply]
        rw [← mul_left_comm, ← 𝓘              ]
        congr 2
        simp; ring
      · simp [f, hv]
    rw [hfeq, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
    refine laplace_pow_div_factorial ?_ m
    simp [hσ]
  have hfour_int : Integrable (𝓕 f) volume := by
    rw [funext hfour_eq]
    have hdom2 : Integrable (fun ξ : ℝ => σ ^ (-(m : ℤ) + 1) * (1 / (σ ^ 2 + (2 * Real.pi * ξ) ^ 2))) volume := by
      have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      have h2 := (h1.comp_mul_left' (show 2 * Real.pi / σ ≠ 0 by positivity)).const_mul (σ ^ (-(m : ℤ) - 1))
      refine h2.congr (Eventually.of_forall fun ξ => ?_)
      dsimp
      have hσ0 : σ ≠ 0 := hσ.ne'
      have hsq : 1 + (2 * Real.pi / σ * ξ) ^ 2 = (σ ^ 2 + (2 * Real.pi * ξ) ^ 2) / σ ^ 2 := by
        field_simp
      rw [hsq, inv_div, show (-(m : ℤ) - 1 : ℤ) = (-(m : ℤ) + 1) - 2 by omega, zpow_sub₀ hσ0, zpow_two]
      field_simp
    refine Integrable.mono' hdom2 (Continuous.aestronglyMeasurable (by
      refine Continuous.div continuous_const (by fun_prop) fun ξ => ?_
      refine pow_ne_zero (m + 1) fun h0 => ?_
      have := congrArg 𝔥          h0
      simp at this; linarith)) (Eventually.of_forall fun ξ => ?_)
    rw [norm_div, norm_one, norm_pow]
    set z : ℂ := (σ : ℂ) + 2 * Real.pi * Complex.I * ξ
    have hz_norm_ge : σ ≤ ‖z‖ := by
      have := 𝓪                  z
      simpa [z] using this
    have hz_sq : ‖z‖ ^ 2 = σ ^ 2 + (2 * Real.pi * ξ) ^ 2 := by
      rw [𝕧              , 𝕍                   ]
      have hre : z.re = σ := by simp [z]
      have him : z.im = 2 * Real.pi * ξ := by simp [z]
      rw [hre, him]; ring
    have hm_sub : m + 1 = 2 + (m - 1) := by omega
    rw [hm_sub, pow_add, hz_sq]
    have hpow_ge : σ ^ (m - 1) ≤ ‖z‖ ^ (m - 1) := pow_le_pow_left₀ hσ.le hz_norm_ge (m - 1)
    have hpow_z : σ ^ (-(m : ℤ) + 1) = (σ ^ (m - 1))⁻¹ := by
      have : (-(m : ℤ) + 1 : ℤ) = -((m - 1 : ℕ) : ℤ) := by omega
      rw [this, zpow_neg, zpow_natCast]
    rw [hpow_z]
    have hpos1 : 0 < σ ^ 2 + (2 * Real.pi * ξ) ^ 2 := by positivity
    have hpos2 : 0 < σ ^ (m - 1) := pow_pos hσ _
    calc 1 / ((σ ^ 2 + (2 * Real.pi * ξ) ^ 2) * ‖z‖ ^ (m - 1))
        ≤ 1 / ((σ ^ 2 + (2 * Real.pi * ξ) ^ 2) * σ ^ (m - 1)) :=
          one_div_le_one_div_of_le (mul_pos hpos1 hpos2) (mul_le_mul_of_nonneg_left hpow_ge hpos1.le)
      _ = (σ ^ (m - 1))⁻¹ * (1 / (σ ^ 2 + (2 * Real.pi * ξ) ^ 2)) := by
          rw [one_div, mul_inv, one_div, mul_comm]
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hfour_int) (𝒜        y)
  rw [Real.fourierInv_eq'] at hinv
  have hinv' : (∫ ξ : ℝ, 𝒦           (2 * ↑Real.pi * ↑(ξ * 𝒜        y) * Complex.I) • (𝓕 f) ξ) =
      f (𝒜        y) := by
    rw [← hinv]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp
    congr 2
    simp; ring
  have hsub_var : (∫ t : ℝ, 𝒦           (((σ : ℂ) + Complex.I * t) * 𝒜        y) /
      ((σ : ℂ) + Complex.I * t) ^ (m + 1)) =
      (2 * Real.pi : ℂ) * 𝒦           ((σ : ℂ) * 𝒜        y) *
        ∫ ξ : ℝ, 𝒦           (2 * ↑Real.pi * ↑(ξ * 𝒜        y) * Complex.I) • (𝓕 f) ξ := by
    have hA : (0 : ℝ) < 2 * Real.pi := by positivity
    have hcomp := Measure.integral_comp_mul_left
      (fun t : ℝ => 𝒦           (((σ : ℂ) + Complex.I * t) * 𝒜        y) / ((σ : ℂ) + Complex.I * t) ^ (m + 1))
      (2 * Real.pi)
    rw [abs_of_pos (inv_pos.mpr hA), 𝖖                , ķ                 ] at hcomp
    have hpull : (∫ x : ℝ, 𝒦           (((σ : ℂ) + Complex.I * ↑(2 * Real.pi * x)) * ↑(𝒜        y)) /
        ((σ : ℂ) + Complex.I * ↑(2 * Real.pi * x)) ^ (m + 1)) =
        𝒦           ((σ : ℂ) * 𝒜        y) *
          ∫ ξ : ℝ, 𝒦           (2 * ↑Real.pi * ↑(ξ * 𝒜        y) * Complex.I) • (𝓕 f) ξ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      dsimp
      rw [hfour_eq ξ]
      have hexp : 𝒦           (((σ : ℂ) + Complex.I * ↑(2 * Real.pi * ξ)) * ↑(𝒜        y)) =
          𝒦           ((σ : ℂ) * 𝒜        y) * 𝒦           (2 * ↑Real.pi * ↑(ξ * 𝒜        y) * Complex.I) := by
        rw [← 𝓘              ]; congr 1; push_cast; ring
      rw [hexp]
      have hden : (σ : ℂ) + Complex.I * ↑(2 * Real.pi * ξ) = (σ : ℂ) + 2 * Real.pi * Complex.I * ξ := by
        push_cast; ring
      rw [hden]
      ring
    have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    have hcomp' : (2 * Real.pi : ℂ) * (∫ x : ℝ, 𝒦           (((σ : ℂ) + Complex.I * ↑(2 * Real.pi * x)) * ↑(𝒜        y)) /
        ((σ : ℂ) + Complex.I * ↑(2 * Real.pi * x)) ^ (m + 1)) =
        ∫ t : ℝ, 𝒦           (((σ : ℂ) + Complex.I * t) * 𝒜        y) / ((σ : ℂ) + Complex.I * t) ^ (m + 1) := by
      have hmul := congrArg (fun z : ℂ => ((2 * Real.pi : ℝ) : ℂ) * z) hcomp
      rw [← mul_assoc, mul_inv_cancel₀ h2pi_ne, one_mul] at hmul
      simpa [𝖏                 ] using hmul
    rw [← hcomp', hpull]
    ring
  rw [hsub_var, hinv']
  have h2pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (show (2 * Real.pi : ℝ) ≠ 0 by positivity)
  have hcancel : ((2 * Real.pi)⁻¹ : ℂ) * ((2 * Real.pi : ℂ) * 𝒦           ((σ : ℂ) * 𝒜        y) * f (𝒜        y)) =
      𝒦           ((σ : ℂ) * 𝒜        y) * f (𝒜        y) := by
    field_simp
  rw [hcancel]
  dsimp [f]
  by_cases hy1 : 1 ≤ y
  · have hlog_nn : 0 ≤ 𝒜        y := 𝒳               hy1
    rw [if_pos hlog_nn, if_pos hy1]
    calc 𝒦           ((σ : ℂ) * 𝒜        y) * (((𝒜        y ^ m / m.factorial : ℝ) : ℂ) *
          𝒦           (-(σ : ℂ) * 𝒜        y))
        = ((𝒜        y ^ m / m.factorial : ℝ) : ℂ) *
            (𝒦           ((σ : ℂ) * 𝒜        y) * 𝒦           (-(σ : ℂ) * 𝒜        y)) := by ring
      _ = ((𝒜        y ^ m / m.factorial : ℝ) : ℂ) := by
          rw [← 𝓘              ]; simp
  · have hlog_neg : ¬ 0 ≤ 𝒜        y := by
      push Not at hy1 ⊢
      exact Real.log_neg hy hy1
    rw [if_neg hlog_neg, if_neg hy1, mul_zero]

/-- Elementary Beta integral `∫_0^1 v^a * (1 - v)^b dv = a! * b! / (a + b + 1)!`. -/
lemma beta_integral_nat (a b : ℕ) :
    ∫ v in (0 : ℝ)..1, v ^ a * (1 - v) ^ b =
      (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Ć                 , 𝔉           , add_zero]
    rw [integral_pow]
    simp only [one_pow, zero_pow (𝕬                a), sub_zero]
    rw [𝔮                 ]
    push_cast
    have : (a : ℝ) + 1 ≠ 0 := by positivity
    have : (a.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  | succ b ih =>
    let F : ℝ → ℝ := fun v => v ^ (a + 1) * (1 - v) ^ (b + 1) / (a + 1 : ℝ)
    have hderiv : ∀ v ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F
        (v ^ a * (1 - v) ^ (b + 1) - ((b + 1 : ℝ) / (a + 1 : ℝ)) * (v ^ (a + 1) * (1 - v) ^ b)) v := by
      intro v _
      have h1 : HasDerivAt (fun t : ℝ => t ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * v ^ a) v := hasDerivAt_pow (a + 1) v
      have h2 : HasDerivAt (fun t : ℝ => (1 - t) ^ (b + 1)) (-(((b + 1 : ℕ) : ℝ) * (1 - v) ^ b)) v :=
        ((hasDerivAt_pow (b + 1) (1 - v)).comp v ((hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v))).congr_deriv (by
          simp only [Ĉ                 ]; ring)
      exact ((h1.mul h2).div_const (a + 1 : ℝ)).congr_deriv (by
        push_cast
        have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring)
    have hint1 : IntervalIntegrable (fun v : ℝ => v ^ a * (1 - v) ^ (b + 1)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hint2 : IntervalIntegrable (fun v : ℝ => ((b + 1 : ℝ) / (a + 1 : ℝ)) * (v ^ (a + 1) * (1 - v) ^ b)) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have htot := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
    have hF0 : F 0 = 0 := by simp [F, zero_pow (𝕬                a)]
    have hF1 : F 1 = 0 := by simp [F, zero_pow (𝕬                b)]
    rw [hF1, hF0, sub_zero, intervalIntegral.integral_sub hint1 hint2,
      intervalIntegral.integral_const_mul, sub_eq_zero] at htot
    rw [htot, ih (a + 1)]
    have h1 : a + 1 + b + 1 = a + (b + 1) + 1 := by omega
    rw [h1, 𝔮                  a, 𝔮                  b]
    push_cast
    have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
    have hfac : ((a + (b + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp

/-- The 2D limiting Perron-Beta constant equals `choose (2*l) l / (k + 2*l)!`. -/
theorem double_perron_beta_const {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (((2 * Real.pi) ^ 2)⁻¹ : ℂ) *
      (∫ u₁ : ℝ, ∫ u₂ : ℝ,
        𝒦           ((1 + Complex.I * u₁) + (1 + Complex.I * u₂)) /
          (((1 + Complex.I * u₁) + (1 + Complex.I * u₂)) ^ k *
            ((1 + Complex.I * u₁) * (1 + Complex.I * u₂)) ^ (l + 1))) =
      ((𝕃          (2 * l) l : ℝ) / ((k + 2 * l).factorial : ℝ) : ℂ) := by
  let z : ℝ → ℂ := fun u => 1 + Complex.I * u
  have hk_sub : k - 1 + 1 = k := by omega
  have hschw : ∀ u₁ u₂ : ℝ, 1 / (z u₁ + z u₂) ^ k =
      ∫ v in Ioi (0 : ℝ), (((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) *
        𝒦           (-(z u₁ + z u₂) * v)) := by
    intro u₁ u₂
    have hre : 0 < (z u₁ + z u₂).re := by simp [z]
    conv_lhs => rw [← hk_sub]
    exact (laplace_pow_div_factorial hre (k - 1)).symm
  let K : ℝ → ℝ → ℂ := fun v u => 𝒦           (z u * (1 - v)) / (z u) ^ (l + 1)
  have hrew : ∀ u₁ u₂ : ℝ,
      𝒦           (z u₁ + z u₂) / ((z u₁ + z u₂) ^ k * (z u₁ * z u₂) ^ (l + 1)) =
      ∫ v in Ioi (0 : ℝ), (((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) * K v u₁ * K v u₂) := by
    intro u₁ u₂
    have heq : 𝒦           (z u₁ + z u₂) / ((z u₁ + z u₂) ^ k * (z u₁ * z u₂) ^ (l + 1)) =
        (𝒦           (z u₁ + z u₂) / (z u₁ * z u₂) ^ (l + 1)) * (1 / (z u₁ + z u₂) ^ k) := by
      ring
    rw [heq, hschw u₁ u₂, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ => ?_
    dsimp [K]
    have hexp : 𝒦           (z u₁ * (1 - v)) * 𝒦           (z u₂ * (1 - v)) =
        𝒦           (z u₁ + z u₂) * 𝒦           (-(z u₁ + z u₂) * v) := by
      rw [← 𝓘              , ← 𝓘              ]
      congr 1; ring
    have hmul : (((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) *
        (𝒦           (z u₁ * (1 - v)) / z u₁ ^ (l + 1)) *
        (𝒦           (z u₂ * (1 - v)) / z u₂ ^ (l + 1))) =
        (((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) *
          (𝒦           (z u₁ * (1 - v)) * 𝒦           (z u₂ * (1 - v)))) /
          ((z u₁ * z u₂) ^ (l + 1)) := by
      rw [mul_pow]; ring
    rw [hmul, hexp]; ring
  have hK_norm : ∀ v u : ℝ, ‖K v u‖ ≤ 𝒞        (1 - v) * (1 + u ^ 2)⁻¹ := by
    intro v u
    dsimp [K]
    rw [norm_div, 𝓺               , norm_pow]
    have hre : (z u * (1 - (v : ℂ))).re = 1 - v := by simp [z]
    rw [hre]
    have hznorm : ‖z u‖ ^ 2 = 1 + u ^ 2 := by
      rw [𝕧              , 𝕍                   ]
      have hr : (z u).re = 1 := by simp [z]
      have hi : (z u).im = u := by simp [z]
      rw [hr, hi]; ring
    have hge1 : 1 ≤ ‖z u‖ := by
      have := 𝓪                  (z u)
      simpa [z] using this
    have hl_sub : l + 1 = 2 + (l - 1) := by omega
    rw [hl_sub, pow_add, hznorm]
    have hp : 1 ≤ ‖z u‖ ^ (l - 1) := one_le_pow₀ hge1
    calc 𝒞        (1 - v) / ((1 + u ^ 2) * ‖z u‖ ^ (l - 1))
        ≤ 𝒞        (1 - v) / ((1 + u ^ 2) * 1) :=
          div_le_div_of_nonneg_left (𝓙            _).le (by positivity) (by nlinarith)
      _ = 𝒞        (1 - v) * (1 + u ^ 2)⁻¹ := by ring
  have hu_int : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have hv_int : IntegrableOn (fun v : ℝ => v ^ (k - 1) / ((k - 1).factorial : ℝ) * 𝒞        (2 - 2 * v)) (Ioi 0) := by
    have h1 : IntegrableOn (fun v : ℝ => 𝒞        2 * (v ^ (k - 1) / ((k - 1).factorial : ℝ) * 𝒞        (-2 * v))) (Ioi 0) :=
      (integrableOn_pow_div_fac_exp_real (by norm_num : (0 : ℝ) < 2) (k - 1)).const_mul (𝒞        2)
    refine h1.congr_fun (fun v _ => ?_) measurableSet_Ioi
    dsimp
    rw [show 2 - 2 * v = 2 + (-2 * v) by ring, 𝓵           ]
    ring
  let G : (ℝ × ℝ) → ℝ → ℂ := fun p v =>
    (((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) * K v p.1 * K v p.2)
  have hG_int_prod : Integrable (𝕝                G) (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
    have hdom_u : Integrable (fun p : ℝ × ℝ => (1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) volume :=
      hu_int.mul_prod hu_int
    have hdom_all : Integrable (fun x : (ℝ × ℝ) × ℝ =>
        ((1 + x.1.1 ^ 2)⁻¹ * (1 + x.1.2 ^ 2)⁻¹) *
          (x.2 ^ (k - 1) / ((k - 1).factorial : ℝ) * 𝒞        (2 - 2 * x.2)))
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) :=
      hdom_u.mul_prod hv_int
    refine Integrable.mono' hdom_all (Continuous.aestronglyMeasurable ?_) ?_
    · unfold 𝕝                G K z
      refine Continuous.mul (Continuous.mul (by fun_prop) ?_) ?_
      · refine Continuous.div (by fun_prop) (by fun_prop) fun x => pow_ne_zero (l + 1) fun h0 => ?_
        have := congrArg 𝔥          h0; simp at this
      · refine Continuous.div (by fun_prop) (by fun_prop) fun x => pow_ne_zero (l + 1) fun h0 => ?_
        have := congrArg 𝔥          h0; simp at this
    · have hmeas_eq : (volume : Measure (ℝ × ℝ)).prod (volume.restrict (Ioi (0 : ℝ))) =
          ((volume : Measure (ℝ × ℝ)).prod volume).restrict (univ ×ˢ Ioi (0 : ℝ)) := by
        rw [← Measure.restrict_univ (μ := (volume : Measure (ℝ × ℝ))), Measure.prod_restrict,
          Measure.restrict_univ]
      rw [hmeas_eq]
      refine (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioi)).mpr (Eventually.of_forall fun x hx => ?_)
      have hv : 0 < x.2 := hx.2
      dsimp [𝕝               , G]
      rw [norm_mul, norm_mul, 𝒰                , 𝒪               ,
        abs_of_nonneg (div_nonneg (pow_nonneg (le_of_lt hv) _) (𝒸               _))]
      calc (x.2 ^ (k - 1) / (k - 1).factorial) * ‖K x.2 x.1.1‖ * ‖K x.2 x.1.2‖
          ≤ (x.2 ^ (k - 1) / (k - 1).factorial) * (𝒞        (1 - x.2) * (1 + x.1.1 ^ 2)⁻¹) *
              (𝒞        (1 - x.2) * (1 + x.1.2 ^ 2)⁻¹) := by gcongr <;> exact hK_norm x.2 _
        _ = ((1 + x.1.1 ^ 2)⁻¹ * (1 + x.1.2 ^ 2)⁻¹) *
              (x.2 ^ (k - 1) / (k - 1).factorial * (𝒞        (1 - x.2) * 𝒞        (1 - x.2))) := by ring
        _ = ((1 + x.1.1 ^ 2)⁻¹ * (1 + x.1.2 ^ 2)⁻¹) *
              (x.2 ^ (k - 1) / (k - 1).factorial * 𝒞        (2 - 2 * x.2)) := by
              rw [← 𝓵           ]; congr 3; ring
  have h1 : (∫ u₁ : ℝ, ∫ u₂ : ℝ, ∫ v in Ioi (0 : ℝ), G (u₁, u₂) v) =
      ∫ p : ℝ × ℝ, ∫ v in Ioi (0 : ℝ), G p v :=
    (integral_prod (fun p => ∫ v in Ioi (0 : ℝ), G p v) hG_int_prod.integral_prod_left).symm
  change (((2 * Real.pi) ^ 2)⁻¹ : ℂ) *
      (∫ u₁ : ℝ, ∫ u₂ : ℝ, 𝒦           (z u₁ + z u₂) / ((z u₁ + z u₂) ^ k * (z u₁ * z u₂) ^ (l + 1))) = _
  simp_rw [hrew]
  change (((2 * Real.pi) ^ 2)⁻¹ : ℂ) * (∫ u₁ : ℝ, ∫ u₂ : ℝ, ∫ v in Ioi (0 : ℝ), G (u₁, u₂) v) = _
  rw [h1, integral_integral_swap hG_int_prod]
  have hinner : ∀ v : ℝ, (∫ p : ℝ × ℝ, G p v) =
      (((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) * (∫ u : ℝ, K v u) * (∫ u : ℝ, K v u)) := by
    intro v
    have hp_eq : (fun p : ℝ × ℝ => G p v) =
        fun p : ℝ × ℝ => (((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) * K v p.1) * K v p.2 := by
      ext p; simp [G, mul_assoc]
    rw [Measure.volume_eq_prod, hp_eq, integral_prod_mul (fun u₁ : ℝ => (((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) * K v u₁))
      (fun u₂ : ℝ => K v u₂), integral_const_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun v _ => hinner v), ← integral_const_mul]
  have hperron_v : ∀ v : ℝ, ((2 * Real.pi)⁻¹ : ℂ) * (∫ u : ℝ, K v u) =
      if v ≤ 1 then (((1 - v) ^ l / l.factorial : ℝ) : ℂ) else 0 := by
    intro v
    have hp := perron_integral_eq zero_lt_one hl (𝓙            (1 - v))
    rw [𝖂           ] at hp
    have hexp_le : (1 : ℝ) ≤ 𝒞        (1 - v) ↔ v ≤ 1 := by
      rw [Real.one_le_exp_iff]; constructor <;> intro h <;> linarith
    simp only [hexp_le] at hp
    simpa [K, z] using hp
  have hrew_v : ∀ v ∈ Ioi (0 : ℝ),
      (((2 * Real.pi) ^ 2)⁻¹ : ℂ) * ((((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) *
        (∫ u : ℝ, K v u) * (∫ u : ℝ, K v u))) =
      if v ≤ 1 then (((v ^ (k - 1) / (k - 1).factorial * ((1 - v) ^ l / l.factorial) ^ 2 : ℝ) : ℂ)) else 0 := by
    intro v _
    have hsplit : (((2 * Real.pi) ^ 2)⁻¹ : ℂ) * ((((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) *
        (∫ u : ℝ, K v u) * (∫ u : ℝ, K v u))) =
        (((v ^ (k - 1) / (k - 1).factorial : ℝ) : ℂ) *
          (((2 * Real.pi)⁻¹ : ℂ) * (∫ u : ℝ, K v u)) *
          (((2 * Real.pi)⁻¹ : ℂ) * (∫ u : ℝ, K v u))) := by
      push_cast; ring
    rw [hsplit, hperron_v v]
    split_ifs with hv1
    · push_cast; ring
    · simp
  rw [setIntegral_congr_fun measurableSet_Ioi hrew_v]
  have hind_eq : Set.EqOn (fun v : ℝ => if v ≤ 1 then (((v ^ (k - 1) / (k - 1).factorial *
      ((1 - v) ^ l / l.factorial) ^ 2 : ℝ) : ℂ)) else 0)
      ((Iic (1 : ℝ)).indicator (fun v : ℝ => (((v ^ (k - 1) / (k - 1).factorial *
      ((1 - v) ^ l / l.factorial) ^ 2 : ℝ) : ℂ)))) (Ioi 0) := by
    intro v _; simp [𝖟                  ]
  rw [setIntegral_congr_fun measurableSet_Ioi hind_eq, setIntegral_indicator measurableSet_Iic]
  have hinter : Ioi (0 : ℝ) ∩ Iic 1 = Ioc 0 1 := rfl
  rw [hinter, ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_ofReal]
  congr 1
  have hpull_const : (∫ x in (0 : ℝ)..1, x ^ (k - 1) / ((k - 1).factorial : ℝ) *
      ((1 - x) ^ l / (l.factorial : ℝ)) ^ 2) =
      (1 / (((k - 1).factorial : ℝ) * (l.factorial : ℝ) ^ 2)) *
        ∫ x in (0 : ℝ)..1, x ^ (k - 1) * (1 - x) ^ (2 * l) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [div_pow, ← pow_mul, show l * 2 = 2 * l by ring]
    ring
  rw [hpull_const, beta_integral_nat (k - 1) (2 * l)]
  have hks : k - 1 + 2 * l + 1 = k + 2 * l := by omega
  rw [hks, Nat.choose_eq_factorial_div_factorial (𝕌                      l zero_lt_two),
    show 2 * l - l = l by omega]
  have hdvd : l.factorial * l.factorial ∣ (2 * l).factorial := by
    simpa [show 2 * l - l = l by omega] using Nat.factorial_mul_factorial_dvd_factorial (𝕌                      l zero_lt_two)
  rw [Nat.cast_div hdvd (by positivity), 𝔬           ]
  push_cast
  have h1 : ((k - 1).factorial : ℝ) ≠ 0 := by positivity
  have h2 : (l.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((k + 2 * l).factorial : ℝ) ≠ 0 := by positivity
  field_simp
  refine (div_eq_div_iff ?_ ?_).mpr ?_
  · simp [𝖐                    ]
  · simp [𝖐                    ]
  · ring

end GPYH1

namespace GPYH1

open Filter MeasureTheory Set Finset Asymptotics
open scoped Topology BigOperators

/-- Harmonic sum bound `∑_{n=1}^K 1/n ≤ 1 + log K` for `K ≥ 1`. -/
lemma sum_Icc_inv_le_one_add_log {K : ℕ} (hK : 1 ≤ K) :
    (∑ n ∈ 𝒱          1 K, (1 : ℝ) / n) ≤ 1 + 𝒜        K := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hK
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hprev := ih hm1
    have hsplit : 𝒱          1 (m + 1 + 1) = insert (m + 1 + 1) (𝒱          1 (m + 1)) := by
      ext x; simp only [𝓃             , 𝖜                ]; omega
    have hnot : m + 1 + 1 ∉ 𝒱          1 (m + 1) := by simp
    rw [hsplit, 𝔰                 hnot]
    have hpos1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have hpos2 : (0 : ℝ) < (m + 1 + 1 : ℕ) := by positivity
    have hstep : (1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) ≤
        𝒜        ((m + 1 + 1 : ℕ) : ℝ) - 𝒜        ((m + 1 : ℕ) : ℝ) := by
      have hlog := 𝓢                          (div_pos hpos1 hpos2)
      rw [𝖃            hpos1.ne' hpos2.ne'] at hlog
      have hdiff : ((m + 1 : ℕ) : ℝ) / ((m + 1 + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((m + 1 + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

/-- Euler-Maclaurin tail representation of `riemannZeta w` for `1 < w.re` and `1 ≤ K`. -/
lemma zeta_tail_formula {w : ℂ} (hw : 1 < w.re) {K : ℕ} (hK : 1 ≤ K) :
    riemannZeta w = (∑ n ∈ 𝒱          1 K, 1 / (n : ℂ) ^ w) +
      w * ((K + 1 : ℕ) : ℂ) ^ (1 - w) / (w - 1) -
      (K : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w) -
      w * ∫ t in Ioi ((K + 1 : ℕ) : ℝ), ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)) := by
  have hw0 : w ≠ 0 := by intro h; rw [h] at hw; simp at hw; linarith
  have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr (by intro h; rw [h] at hw; simp at hw)
  let fK : ℕ → ℝ := fun n => if K < n then 1 else 0
  let gK : ℕ → ℂ := fun n => if n ≤ K then 1 else 0
  have hfK_nn : ∀ n, 0 ≤ fK n := fun n => by dsimp [fK]; split_ifs <;> norm_num
  have hfK_sum_le : ∀ n : ℕ, ‖∑ k ∈ 𝒱          1 n, fK k‖ ≤ 1 * ‖(n : ℝ) ^ (1 : ℝ)‖ := by
    intro n
    have hnn : 0 ≤ ∑ k ∈ 𝒱          1 n, fK k := 𝓗                 fun k _ => hfK_nn k
    have hle : ∑ k ∈ 𝒱          1 n, fK k ≤ n := by
      calc ∑ k ∈ 𝒱          1 n, fK k
          ≤ ∑ _k ∈ 𝒱          1 n, (1 : ℝ) := 𝒴                 fun k _ => by dsimp [fK]; split_ifs <;> norm_num
        _ = n := by simp
    rw [𝔦                   hnn, 𝔴            , 𝔦                   (𝒸               n), one_mul]
    exact hle
  have hO : (fun n : ℕ => ∑ k ∈ 𝒱          1 n, fK k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) :=
    IsBigO.of_bound 1 (Eventually.of_forall hfK_sum_le)
  have hL_int := LSeries_eq_mul_integral_of_nonneg fK zero_le_one hw hO hfK_nn
  have hzeta_L : riemannZeta w = LSeries (fun _ : ℕ => (1 : ℂ)) w := by
    rw [← Ė                                              hw]
    exact LSeries_congr (fun {n} hn => by simp [Đ                            , hn]) w
  have hgK_sum : LSeriesSummable gK w := by
    refine summable_of_ne_finset_zero (s := 𝒱          1 K) fun n hn => ?_
    by_cases hn0 : n = 0
    · simp [LSeries.term, hn0]
    · have hgt : K < n := by
        by_contra hle; exact hn (𝓃.mpr              ⟨by omega, not_lt.mp hle⟩)
      simp [LSeries.term, hn0, gK, not_le.mpr hgt]
  have hfK_sum : LSeriesSummable (fun n => (fK n : ℂ)) w := by
    refine LSeriesSummable_of_bounded_of_one_lt_re (m := 1) (fun n _ => ?_) hw
    dsimp [fK]; split_ifs <;> simp
  have hsplit_zeta : riemannZeta w = (∑ n ∈ 𝒱          1 K, 1 / (n : ℂ) ^ w) +
      LSeries (fun n => (fK n : ℂ)) w := by
    rw [hzeta_L]
    have hfun_eq : (fun _ : ℕ => (1 : ℂ)) = gK + (fun n => (fK n : ℂ)) := by
      ext n; dsimp [gK, fK]; by_cases h : n ≤ K
      · rw [if_pos h, if_neg (not_lt.mpr h)]; simp
      · rw [if_neg h, if_pos (not_le.mp h)]; simp
    rw [hfun_eq, LSeries_add hgK_sum hfK_sum]
    congr 1
    unfold LSeries
    rw [tsum_eq_sum (s := 𝒱          1 K)]
    · refine 𝒾                rfl fun n hn => ?_
      obtain ⟨hn1, hnK⟩ := 𝓃.mp              hn
      have hn0 : n ≠ 0 := by omega
      rw [LSeries.term_of_ne_zero hn0]
      simp [gK, hnK, one_div]
    · intro n hn
      by_cases hn0 : n = 0
      · simp [LSeries.term, hn0]
      · have hgt : K < n := by
          by_contra hle; exact hn (𝓃.mpr              ⟨by omega, not_lt.mp hle⟩)
        simp [LSeries.term, hn0, gK, not_le.mpr hgt]
  let cK : ℝ := ((K + 1 : ℕ) : ℝ)
  have hcK_pos : 0 < cK := by dsimp [cK]; positivity
  have hcK_ge1 : (1 : ℝ) ≤ cK := by dsimp [cK]; exact_mod_cast (show 1 ≤ K + 1 by omega)
  let h_integrand : ℝ → ℂ := fun t => (∑ k ∈ 𝒱          1 ⌊t⌋₊, (fK k : ℂ)) * (t : ℂ) ^ (-(w + 1))
  have hint_t1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-w)) (Ioi cK) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) hcK_pos
  have hint_t2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(w + 1))) (Ioi cK) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) hcK_pos
  have hint_fract : IntegrableOn (fun t : ℝ => ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) (Ioi cK) := by
    refine Integrable.mono' (integrableOn_Ioi_norm_cpow_of_lt (a := -(w + 1)) (by simp; linarith) hcK_pos) ?_ ?_
    · refine AEStronglyMeasurable.mul ?_ hint_t2.aestronglyMeasurable
      exact (𝓰.measurable.comp                         measurable_fract).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t _ => ?_)
      rw [norm_mul, 𝒰                , 𝒪               , abs_of_nonneg (𝓮                t)]
      exact mul_le_of_le_one_left (norm_nonneg _) (𝓯                t).le
  have h_eqOn_Ioi : EqOn h_integrand
      (fun t : ℝ => (t : ℂ) ^ (-w) - (K : ℂ) * (t : ℂ) ^ (-(w + 1)) -
        ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) (Ioi cK) := by
    intro t ht
    have ht_gt : ((K + 1 : ℕ) : ℝ) < t := ht
    have ht0 : 0 < t := hcK_pos.trans ht_gt
    have hfl_ge : K + 1 ≤ ⌊t⌋₊ := Nat.le_floor ht_gt.le
    have hsum_eq : ∑ k ∈ 𝒱          1 ⌊t⌋₊, (fK k : ℂ) = ((⌊t⌋₊ - K : ℕ) : ℂ) := by
      rw [← 𝖎                 ]
      have hfilt : (𝒱          1 ⌊t⌋₊).filter (fun k => K < k) = 𝒻          K ⌊t⌋₊ := by
        ext k; simp only [𝒢                , 𝓃             , Ď             ]; omega
      have hreal_sum : ∑ k ∈ 𝒱          1 ⌊t⌋₊, fK k = ((⌊t⌋₊ - K : ℕ) : ℝ) := by
        simp only [fK, Ă               , hfilt, Nat.card_Ioc]
      exact_mod_cast hreal_sum
    have hfloor_real : ((⌊t⌋₊ - K : ℕ) : ℂ) = (t : ℂ) - (K : ℂ) - ((𝓂         t : ℝ) : ℂ) := by
      have h1 : ((⌊t⌋₊ - K : ℕ) : ℝ) = (⌊t⌋₊ : ℝ) - (K : ℝ) := 𝕄            (by omega)
      have h2 : (⌊t⌋₊ : ℝ) = t - 𝓂         t := by
        have hf_int : ⌊t⌋ = (⌊t⌋₊ : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by exact_mod_cast 𝔫            ht0.le, by exact_mod_cast 𝔣                    t⟩
        have hf : (⌊t⌋ : ℝ) = (⌊t⌋₊ : ℝ) := by exact_mod_cast hf_int
        linarith [Int.fract_add_floor t]
      have h3 : ((⌊t⌋₊ - K : ℕ) : ℝ) = t - K - 𝓂         t := by linarith
      exact_mod_cast h3
    have hcpow_mul : (t : ℂ) * (t : ℂ) ^ (-(w + 1)) = (t : ℂ) ^ (-w) := by
      have h1 : (t : ℂ) * (t : ℂ) ^ (-(w + 1)) = (t : ℂ) ^ (1 : ℂ) * (t : ℂ) ^ (-(w + 1)) := by
        rw [𝕡               ]
      rw [h1, ← 𝔲                _ _ (Complex.ofReal_ne_zero.mpr ht0.ne')]
      congr 1; ring
    dsimp [h_integrand]
    rw [hsum_eq, hfloor_real, sub_mul, sub_mul, hcpow_mul]
  have hint_cK : IntegrableOn h_integrand (Ioi cK) :=
    ((hint_t1.sub (hint_t2.const_mul (K : ℂ))).sub hint_fract).congr_fun h_eqOn_Ioi.symm measurableSet_Ioi
  have hzero_Ioo : EqOn h_integrand 0 (Ioo (1 : ℝ) cK) := by
    intro t ⟨ht1, htcK⟩
    have hfl_lt : ⌊t⌋₊ < K + 1 := (Nat.floor_lt (by linarith)).mpr htcK
    have hsum0 : ∑ k ∈ 𝒱          1 ⌊t⌋₊, (fK k : ℂ) = 0 := by
      refine ŏ                  fun k hk => ?_
      have hk_le : k ≤ K := by have := (𝓃.mp              hk).2; omega
      simp [fK, not_lt.mpr hk_le]
    simp [h_integrand, hsum0]
  have hint_Ioc : IntegrableOn h_integrand (Ioc (1 : ℝ) cK) :=
    (integrableOn_zero.congr_fun hzero_Ioo.symm measurableSet_Ioo).congr_set_ae Ioo_ae_eq_Ioc.symm
  have hsplit_Ioi : Ioi (1 : ℝ) = Ioc (1 : ℝ) cK ∪ Ioi cK := (Ioc_union_Ioi_eq_Ioi hcK_ge1).symm
  have hdisj : Disjoint (Ioc (1 : ℝ) cK) (Ioi cK) := Ioc_disjoint_Ioi_same
  have hint_split : ∫ t in Ioi (1 : ℝ), h_integrand t = ∫ t in Ioi cK, h_integrand t := by
    rw [hsplit_Ioi, setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_cK]
    have h0_Ioc : ∫ t in Ioc (1 : ℝ) cK, h_integrand t = 0 := by
      rw [← setIntegral_congr_set Ioo_ae_eq_Ioc, setIntegral_congr_fun measurableSet_Ioo hzero_Ioo]
      simp
    rw [h0_Ioc, zero_add]
  change LSeries (fun n => (fK n : ℂ)) w = w * ∫ t in Ioi (1 : ℝ), h_integrand t at hL_int
  have hint_sub1 : ∫ t in Ioi cK, ((t : ℂ) ^ (-w) - (K : ℂ) * (t : ℂ) ^ (-(w + 1)) -
      ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) =
      (∫ t in Ioi cK, ((t : ℂ) ^ (-w) - (K : ℂ) * (t : ℂ) ^ (-(w + 1)))) -
      ∫ t in Ioi cK, ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)) :=
    integral_sub (hint_t1.sub (hint_t2.const_mul (K : ℂ))) hint_fract
  have hint_sub2 : ∫ t in Ioi cK, ((t : ℂ) ^ (-w) - (K : ℂ) * (t : ℂ) ^ (-(w + 1))) =
      (∫ t in Ioi cK, (t : ℂ) ^ (-w)) - ∫ t in Ioi cK, (K : ℂ) * (t : ℂ) ^ (-(w + 1)) :=
    integral_sub hint_t1 (hint_t2.const_mul (K : ℂ))
  rw [hsplit_zeta, hL_int, hint_split, setIntegral_congr_fun measurableSet_Ioi h_eqOn_Ioi,
    hint_sub1, hint_sub2, integral_const_mul]
  rw [integral_Ioi_cpow_of_lt (by simp; linarith) hcK_pos,
    integral_Ioi_cpow_of_lt (by simp; linarith) hcK_pos]
  have he1 : -w + 1 = 1 - w := by ring
  have he2 : -(w + 1) + 1 = -w := by ring
  rw [he1, he2]
  have hden1 : (1 - w) = -(w - 1) := by ring
  rw [hden1]
  dsimp only [cK]
  push_cast
  field_simp
  ring

/-- Norm difference of `x^(-w₁) - x^(-w₂)` for `x ≥ 1` and `w₁ = σ + I*τ`, `w₂ = σ₀ + I*τ` with `0 < σ ≤ σ₀`. -/
lemma norm_cpow_neg_sub_le {x σ σ₀ τ : ℝ} (hx : 1 ≤ x) (_hσ : 0 < σ) (hle : σ ≤ σ₀) :
    ‖(x : ℂ) ^ (-((σ : ℂ) + Complex.I * τ)) - (x : ℂ) ^ (-((σ₀ : ℂ) + Complex.I * τ))‖ ≤
      x ^ (-σ) * (σ₀ - σ) * 𝒜        x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hδ : 0 ≤ σ₀ - σ := sub_nonneg.mpr hle
  let w₁ : ℂ := (σ : ℂ) + Complex.I * τ
  let w₂ : ℂ := (σ₀ : ℂ) + Complex.I * τ
  have hfac : (x : ℂ) ^ (-w₂) = (x : ℂ) ^ (-w₁) * (x : ℂ) ^ (-((σ₀ - σ : ℝ) : ℂ)) := by
    rw [← 𝔲                _ _ (Complex.ofReal_ne_zero.mpr hx0.ne')]
    congr 1; dsimp [w₁, w₂]; push_cast; ring
  rw [hfac, show (x : ℂ) ^ (-w₁) - (x : ℂ) ^ (-w₁) * (x : ℂ) ^ (-((σ₀ - σ : ℝ) : ℂ)) =
    (x : ℂ) ^ (-w₁) * (1 - (x : ℂ) ^ (-((σ₀ - σ : ℝ) : ℂ))) by ring, norm_mul]
  rw [𝒲                                   hx0]
  have hre1 : (-w₁).re = -σ := by simp [w₁]
  rw [hre1]
  have hreal_cpow : (1 : ℂ) - (x : ℂ) ^ (-((σ₀ - σ : ℝ) : ℂ)) = ((1 - x ^ (-(σ₀ - σ)) : ℝ) : ℂ) := by
    rw [← Ķ                 , ← ĸ                   hx0.le, 𝕗                 , 𝔧                 ]
  rw [hreal_cpow, 𝒰                , 𝒪               ]
  have hle1 : x ^ (-(σ₀ - σ)) ≤ 1 := 𝒹                                    hx (neg_nonpos.mpr hδ)
  rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
  have hexp : 1 - x ^ (-(σ₀ - σ)) ≤ (σ₀ - σ) * 𝒜        x := by
    rw [𝓶                    hx0]
    have h1 := 𝔊                   (𝒜        x * -(σ₀ - σ))
    linarith
  calc x ^ (-σ) * (1 - x ^ (-(σ₀ - σ)))
      ≤ x ^ (-σ) * ((σ₀ - σ) * 𝒜        x) := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = x ^ (-σ) * (σ₀ - σ) * 𝒜        x := by ring

/-- Integral `∫_{c}^∞ log t / t^2 dt = (1 + log c) / c` for `c ≥ 1`. -/
lemma integral_Ioi_log_div_sq {c : ℝ} (hc : 1 ≤ c) :
    ∫ t in Ioi c, 𝒜        t / t ^ 2 = (1 + 𝒜        c) / c := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  let F : ℝ → ℝ := fun t => -(1 + 𝒜        t) / t
  have hderiv : ∀ t ∈ Ici c, HasDerivAt F (𝒜        t / t ^ 2) t := by
    intro t ht
    have ht0 : 0 < t := hc0.trans_le ht
    have h1 : HasDerivAt (fun x : ℝ => -(1 + 𝒜        x)) (-(0 + t⁻¹)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (Real.hasDerivAt_log ht0.ne')).neg
    have h2 := h1.div (hasDerivAt_id t) ht0.ne'
    exact h2.congr_deriv (by dsimp; field_simp; ring)
  have htend : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (-1 : ℝ) / t) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun t : ℝ => 𝒜        t / t) atTop (𝓝 0) := by
      simpa using (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
    have h3 : Tendsto (fun t : ℝ => (-1 : ℝ) / t - 𝒜        t / t) atTop (𝓝 0) := by
      simpa using h1.sub h2
    refine h3.congr fun t => ?_
    dsimp [F]; ring
  have hint : IntegrableOn (fun t : ℝ => 𝒜        t / t ^ 2) (Ioi c) := by
    have hdom : IntegrableOn (fun t : ℝ => 2 * t ^ (-(3 / 2 : ℝ))) (Ioi c) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3 / 2 : ℝ) < -1) hc0).const_mul 2
    refine Integrable.mono' hdom (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ?_
    · refine ContinuousOn.div (𝖋.mono                     fun t ht => (hc0.trans ht).ne') (by fun_prop) fun t ht => ?_
      exact pow_ne_zero 2 (hc0.trans ht).ne'
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht1 : 1 ≤ t := hc.trans (le_of_lt ht)
      have ht0 : 0 < t := hc0.trans ht
      have hlog_nn : 0 ≤ 𝒜        t := 𝒳               ht1
      rw [𝒪               , abs_of_nonneg (div_nonneg hlog_nn (sq_nonneg t))]
      have hlog_half : 𝒜        t ≤ 2 * t ^ (1 / 2 : ℝ) := by
        have hpos : 0 < t ^ (1 / 2 : ℝ) := 𝓆                    ht0 _
        have hl := 𝓢                          hpos
        rw [𝕛             ht0] at hl
        linarith
      calc 𝒜        t / t ^ 2
          ≤ (2 * t ^ (1 / 2 : ℝ)) / t ^ (2 : ℝ) := by rw [𝕺            ]; gcongr
        _ = 2 * t ^ ((1 / 2 : ℝ) - 2) := by rw [mul_div_assoc, 𝕻             ht0]
        _ = 2 * t ^ (-(3 / 2 : ℝ)) := by norm_num
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  rw [hres]
  dsimp [F]; ring

/-- Upper bound `‖riemannZeta (σ + I*τ)‖ ≤ 10 * log(|τ| + 4)` for `1 < σ ≤ 3` and `2 ≤ |τ|`. -/
lemma zeta_upper_large_im {σ τ : ℝ} (hσ1 : 1 < σ) (hσ3 : σ ≤ 3) (hτ : 2 ≤ |τ|) :
    ‖riemannZeta ((σ : ℂ) + Complex.I * τ)‖ ≤ 10 * 𝒜        (|τ| + 4) := by
  let w : ℂ := (σ : ℂ) + Complex.I * τ
  have hw : 1 < w.re := by simp [w, hσ1]
  let K : ℕ := ⌊|τ|⌋₊
  have hK2 : 2 ≤ K := (𝓭                (by positivity)).mpr hτ
  have hK1 : 1 ≤ K := by omega
  have hK_le : (K : ℝ) ≤ |τ| := 𝔫            (by positivity)
  have hτ_lt_K1 : |τ| < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast 𝔣                    |τ|
  rw [zeta_tail_formula hw hK1]
  have hw_norm : ‖w‖ ≤ 3 * |τ| := by
    calc ‖w‖ ≤ ‖(σ : ℂ)‖ + ‖Complex.I * (τ : ℂ)‖ := norm_add_le _ _
      _ = |σ| + |τ| := by simp
      _ = σ + |τ| := by rw [abs_of_pos (zero_lt_one.trans hσ1)]
      _ ≤ 3 * |τ| := by linarith
  have hw1_ge : |τ| ≤ ‖w - 1‖ := by
    have him : (w - 1).im = τ := by simp [w]
    simpa [him] using 𝔗                      (w - 1)
  have hb1 : ‖∑ n ∈ 𝒱          1 K, 1 / (n : ℂ) ^ w‖ ≤ 1 + 𝒜        (|τ| + 4) := by
    calc ‖∑ n ∈ 𝒱          1 K, 1 / (n : ℂ) ^ w‖
        ≤ ∑ n ∈ 𝒱          1 K, ‖1 / (n : ℂ) ^ w‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ 𝒱          1 K, (1 : ℝ) / n := by
          refine 𝒴                 fun n hn => ?_
          have hn1 : 1 ≤ n := (𝓃.mp              hn).1
          have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
          rw [norm_div, norm_one, ← 𝓍                     , 𝒲                                   hn0]
          have hre : w.re = σ := by simp [w]
          rw [hre]
          have hge : (n : ℝ) ≤ (n : ℝ) ^ σ := by
            simpa using 𝒯                                (by exact_mod_cast hn1 : (1 : ℝ) ≤ n) hσ1.le
          exact one_div_le_one_div_of_le hn0 hge
      _ ≤ 1 + 𝒜        K := sum_Icc_inv_le_one_add_log hK1
      _ ≤ 1 + 𝒜        (|τ| + 4) := by
          have hK_pos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
          linarith [𝒽               hK_pos (by linarith : (K : ℝ) ≤ |τ| + 4)]
  have hcK_pos : (0 : ℝ) < (K + 1 : ℕ) := by positivity
  have hcK_ge1 : (1 : ℝ) ≤ (K + 1 : ℕ) := by exact_mod_cast (show 1 ≤ K + 1 by omega)
  have hb2 : ‖w * ((K + 1 : ℕ) : ℂ) ^ (1 - w) / (w - 1)‖ ≤ 3 := by
    rw [norm_div, norm_mul, ← 𝓍                     , 𝒲                                   hcK_pos]
    have hre : (1 - w).re = 1 - σ := by simp [w]
    rw [hre]
    have hrpow_le : ((K + 1 : ℕ) : ℝ) ^ (1 - σ) ≤ 1 :=
      𝒹                                    hcK_ge1 (by linarith)
    have hden_pos : 0 < ‖w - 1‖ := lt_of_lt_of_le (by linarith) hw1_ge
    rw [div_le_iff₀ hden_pos]
    calc ‖w‖ * ((K + 1 : ℕ) : ℝ) ^ (1 - σ) ≤ (3 * |τ|) * 1 :=
          mul_le_mul hw_norm hrpow_le (by positivity) (by positivity)
      _ ≤ 3 * ‖w - 1‖ := by linarith
  have hb3 : ‖(K : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w)‖ ≤ 1 := by
    rw [norm_mul, 𝓲                   , ← 𝓍                     , 𝒲                                   hcK_pos]
    have hre : (-w).re = -σ := by simp [w]
    rw [hre]
    have hrpow_le : ((K + 1 : ℕ) : ℝ) ^ (-σ) ≤ ((K + 1 : ℕ) : ℝ) ^ (-1 : ℝ) :=
      𝒯                                hcK_ge1 (by linarith)
    calc (K : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-σ)
        ≤ ((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by
          refine mul_le_mul (by exact_mod_cast ģ           K) hrpow_le (by positivity) (by positivity)
      _ = 1 := by rw [𝓑                , mul_inv_cancel₀ hcK_pos.ne']
  have hb4 : ‖w * ∫ t in Ioi ((K + 1 : ℕ) : ℝ), ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖ ≤ 3 := by
    rw [norm_mul]
    have hint_dom : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi ((K + 1 : ℕ) : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hcK_pos
    have hint_norm : IntegrableOn (fun t : ℝ => ‖((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖) (Ioi ((K + 1 : ℕ) : ℝ)) := by
      refine Integrable.mono' hint_dom ?_ ?_
      · refine Continuous.comp_aestronglyMeasurable continuous_norm ?_
        refine AEStronglyMeasurable.mul
          (𝓰.measurable.comp                         measurable_fract).aestronglyMeasurable ?_
        exact (integrableOn_Ioi_cpow_of_lt (a := -(w + 1)) (by simp [w]; linarith) hcK_pos).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
        have ht1 : 1 ≤ t := hcK_ge1.trans (le_of_lt ht)
        have ht0 : 0 < t := zero_lt_one.trans_le ht1
        rw [𝔦                   (norm_nonneg _), norm_mul, 𝒰                , 𝒪               ,
          abs_of_nonneg (𝓮                t), 𝒲                                   ht0]
        have hre : (-(w + 1)).re = -(σ + 1) := by simp [w]
        rw [hre]
        calc 𝓂         t * t ^ (-(σ + 1)) ≤ 1 * t ^ (-2 : ℝ) :=
              mul_le_mul (𝓯                t).le (𝒯                                ht1 (by linarith)) (by positivity) zero_le_one
          _ = t ^ (-2 : ℝ) := one_mul _
    have hint_le : ‖∫ t in Ioi ((K + 1 : ℕ) : ℝ), ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖ ≤
        1 / ((K + 1 : ℕ) : ℝ) := by
      calc ‖∫ t in Ioi ((K + 1 : ℕ) : ℝ), ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖
          ≤ ∫ t in Ioi ((K + 1 : ℕ) : ℝ), ‖((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi ((K + 1 : ℕ) : ℝ), t ^ (-2 : ℝ) := by
            refine setIntegral_mono_on hint_norm hint_dom measurableSet_Ioi fun t ht => ?_
            have ht1 : 1 ≤ t := hcK_ge1.trans (le_of_lt ht)
            have ht0 : 0 < t := zero_lt_one.trans_le ht1
            rw [norm_mul, 𝒰                , 𝒪               , abs_of_nonneg (𝓮                t),
              𝒲                                   ht0]
            have hre : (-(w + 1)).re = -(σ + 1) := by simp [w]
            rw [hre]
            exact (mul_le_mul (𝓯                t).le
              (𝒯                                ht1 (by linarith)) (by positivity) zero_le_one).trans_eq (one_mul _)
        _ = 1 / ((K + 1 : ℕ) : ℝ) := by
            rw [integral_Ioi_rpow_of_lt (by norm_num) hcK_pos]
            have : (-2 : ℝ) + 1 = -1 := by norm_num
            rw [this, 𝓑                ]; ring
    calc ‖w‖ * ‖∫ t in Ioi ((K + 1 : ℕ) : ℝ), ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖
        ≤ (3 * |τ|) * (1 / ((K + 1 : ℕ) : ℝ)) :=
          mul_le_mul hw_norm hint_le (norm_nonneg _) (by positivity)
      _ ≤ (3 * ((K + 1 : ℕ) : ℝ)) * (1 / ((K + 1 : ℕ) : ℝ)) := by gcongr
      _ = 3 := by field_simp
  have hlog4 : 1 ≤ 𝒜        (|τ| + 4) := by
    have h4 : (4 : ℝ) ≤ |τ| + 4 := by linarith [abs_nonneg τ]
    have hl4 : (1 : ℝ) < 𝒜        4 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, 𝔜           ]; push_cast; linarith [𝔭                 ]
    exact hl4.le.trans (𝒽               (by norm_num) h4)
  have htri1 := norm_sub_le ((∑ n ∈ 𝒱          1 K, 1 / (n : ℂ) ^ w) +
    w * ((K + 1 : ℕ) : ℂ) ^ (1 - w) / (w - 1) - (K : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w))
    (w * ∫ t in Ioi ((K + 1 : ℕ) : ℝ), ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)))
  have htri2 := norm_sub_le ((∑ n ∈ 𝒱          1 K, 1 / (n : ℂ) ^ w) +
    w * ((K + 1 : ℕ) : ℂ) ^ (1 - w) / (w - 1)) ((K : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w))
  have htri3 := norm_add_le (∑ n ∈ 𝒱          1 K, 1 / (n : ℂ) ^ w)
    (w * ((K + 1 : ℕ) : ℂ) ^ (1 - w) / (w - 1))
  linarith

/-- Horizontal Lipschitz bound on `riemannZeta` for `1 < σ ≤ σ₀ ≤ 2` and `2 ≤ |τ|`. -/
lemma zeta_horizontal_lipschitz {σ σ₀ τ : ℝ} (hσ1 : 1 < σ) (hle : σ ≤ σ₀) (hσ₀2 : σ₀ ≤ 2) (hτ : 2 ≤ |τ|) :
    ‖riemannZeta ((σ : ℂ) + Complex.I * τ) - riemannZeta ((σ₀ : ℂ) + Complex.I * τ)‖ ≤
      20 * (σ₀ - σ) * (𝒜        (|τ| + 4)) ^ 2 := by
  let w₁ : ℂ := (σ : ℂ) + Complex.I * τ
  let w₂ : ℂ := (σ₀ : ℂ) + Complex.I * τ
  let δ : ℝ := σ₀ - σ
  have hδ : 0 ≤ δ := sub_nonneg.mpr hle
  have hw₁ : 1 < w₁.re := by simp [w₁, hσ1]
  have hw₂ : 1 < w₂.re := by simp [w₂]; linarith
  let K : ℕ := ⌊|τ|⌋₊
  have hK2 : 2 ≤ K := (𝓭                (by positivity)).mpr hτ
  have hK1 : 1 ≤ K := by omega
  have hK_le : (K : ℝ) ≤ |τ| := 𝔫            (by positivity)
  have hτ_lt_K1 : |τ| < ((K + 1 : ℕ) : ℝ) := by exact_mod_cast 𝔣                    |τ|
  have hK1_le : ((K + 1 : ℕ) : ℝ) ≤ |τ| + 4 := by push_cast; linarith
  have hcK_pos : (0 : ℝ) < (K + 1 : ℕ) := by positivity
  have hcK_ge1 : (1 : ℝ) ≤ (K + 1 : ℕ) := by exact_mod_cast (show 1 ≤ K + 1 by omega)
  let Lτ : ℝ := 𝒜        (|τ| + 4)
  have hLτ_ge1 : 1 ≤ Lτ := by
    have h4 : (4 : ℝ) ≤ |τ| + 4 := by linarith [abs_nonneg τ]
    have hl4 : (1 : ℝ) < 𝒜        4 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, 𝔜           ]; push_cast; linarith [𝔭                 ]
    exact hl4.le.trans (𝒽               (by norm_num) h4)
  rw [zeta_tail_formula hw₁ hK1, zeta_tail_formula hw₂ hK1]
  let S₁ := ∑ n ∈ 𝒱          1 K, 1 / (n : ℂ) ^ w₁
  let S₂ := ∑ n ∈ 𝒱          1 K, 1 / (n : ℂ) ^ w₂
  let B₁ := w₁ * ((K + 1 : ℕ) : ℂ) ^ (1 - w₁) / (w₁ - 1)
  let B₂ := w₂ * ((K + 1 : ℕ) : ℂ) ^ (1 - w₂) / (w₂ - 1)
  let C₁ := (K : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w₁)
  let C₂ := (K : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w₂)
  let I₁ := ∫ t in Ioi ((K + 1 : ℕ) : ℝ), ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w₁ + 1))
  let I₂ := ∫ t in Ioi ((K + 1 : ℕ) : ℝ), ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w₂ + 1))
  have hrew : (S₁ + B₁ - C₁ - w₁ * I₁) - (S₂ + B₂ - C₂ - w₂ * I₂) =
      (S₁ - S₂) + (B₁ - B₂) - (C₁ - C₂) - ((w₁ - w₂) * I₁ + w₂ * (I₁ - I₂)) := by ring
  rw [hrew]
  have hdS : ‖S₁ - S₂‖ ≤ 2 * δ * Lτ ^ 2 := by
    dsimp [S₁, S₂]
    rw [← 𝓩                     ]
    calc ‖∑ n ∈ 𝒱          1 K, (1 / (n : ℂ) ^ w₁ - 1 / (n : ℂ) ^ w₂)‖
        ≤ ∑ n ∈ 𝒱          1 K, ‖1 / (n : ℂ) ^ w₁ - 1 / (n : ℂ) ^ w₂‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ 𝒱          1 K, δ * Lτ * ((1 : ℝ) / n) := by
          refine 𝒴                 fun n hn => ?_
          obtain ⟨hn1, hnK⟩ := 𝓃.mp              hn
          have hnR1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
          have hnR0 : (0 : ℝ) < n := zero_lt_one.trans_le hnR1
          have hinv1 : (1 : ℂ) / (n : ℂ) ^ w₁ = ((n : ℝ) : ℂ) ^ (-w₁) := by
            rw [one_div, 𝖞               , 𝓍                     ]
          have hinv2 : (1 : ℂ) / (n : ℂ) ^ w₂ = ((n : ℝ) : ℂ) ^ (-w₂) := by
            rw [one_div, 𝖞               , 𝓍                     ]
          rw [hinv1, hinv2]
          have h1 := norm_cpow_neg_sub_le hnR1 (zero_lt_one.trans hσ1) hle (τ := τ)
          have hrpow_le : (n : ℝ) ^ (-σ) ≤ (1 : ℝ) / n := by
            rw [one_div, ← 𝓑                ]
            exact 𝒯                                hnR1 (by linarith)
          have hn_le_K : (n : ℝ) ≤ K := by exact_mod_cast hnK
          have hlog_le : 𝒜        (n : ℝ) ≤ Lτ := 𝒽               hnR0 (by linarith)
          calc ‖((n : ℝ) : ℂ) ^ (-w₁) - ((n : ℝ) : ℂ) ^ (-w₂)‖
              ≤ (n : ℝ) ^ (-σ) * δ * 𝒜        n := h1
            _ ≤ ((1 : ℝ) / n) * δ * Lτ := by
                have hlog0 : 0 ≤ 𝒜        (n : ℝ) := 𝒳               hnR1
                exact mul_le_mul (mul_le_mul_of_nonneg_right hrpow_le hδ) hlog_le hlog0 (by positivity)
            _ = δ * Lτ * ((1 : ℝ) / n) := by ring
      _ = δ * Lτ * ∑ n ∈ 𝒱          1 K, (1 : ℝ) / n := by rw [← 𝓁             ]
      _ ≤ δ * Lτ * (1 + 𝒜        K) :=
          mul_le_mul_of_nonneg_left (sum_Icc_inv_le_one_add_log hK1) (by positivity)
      _ ≤ δ * Lτ * (2 * Lτ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have : 𝒜        (K : ℝ) ≤ Lτ := 𝒽               (by positivity) (by linarith)
          linarith
      _ = 2 * δ * Lτ ^ 2 := by ring
  have hw₂_norm : ‖w₂‖ ≤ 2 * |τ| := by
    calc ‖w₂‖ ≤ ‖(σ₀ : ℂ)‖ + ‖Complex.I * (τ : ℂ)‖ := norm_add_le _ _
      _ = σ₀ + |τ| := by simp [abs_of_pos (by linarith : 0 < σ₀)]
      _ ≤ 2 * |τ| := by linarith
  have hw₁_sub1 : |τ| ≤ ‖w₁ - 1‖ := by
    have him : (w₁ - 1).im = τ := by simp [w₁]
    simpa [him] using 𝔗                      (w₁ - 1)
  have hw₂_sub1 : |τ| ≤ ‖w₂ - 1‖ := by
    have him : (w₂ - 1).im = τ := by simp [w₂]
    simpa [him] using 𝔗                      (w₂ - 1)
  have hw_diff : ‖w₁ - w₂‖ = δ := by
    have heq : w₁ - w₂ = -((δ : ℝ) : ℂ) := by dsimp [w₁, w₂, δ]; push_cast; ring
    rw [heq, norm_neg, 𝒰                , 𝒪               , abs_of_nonneg hδ]
  have hdB : ‖B₁ - B₂‖ ≤ 3 * δ * Lτ := by
    have hsplitB : B₁ - B₂ = (w₁ / (w₁ - 1) - w₂ / (w₂ - 1)) * ((K + 1 : ℕ) : ℂ) ^ (1 - w₁) +
        (w₂ / (w₂ - 1)) * (((K + 1 : ℕ) : ℂ) ^ (1 - w₁) - ((K + 1 : ℕ) : ℂ) ^ (1 - w₂)) := by
      dsimp [B₁, B₂]; ring
    rw [hsplitB]
    have h1 : ‖(w₁ / (w₁ - 1) - w₂ / (w₂ - 1)) * ((K + 1 : ℕ) : ℂ) ^ (1 - w₁)‖ ≤ δ := by
      have hw1_ne : w₁ - 1 ≠ 0 := norm_pos_iff.mp (by linarith)
      have hw2_ne : w₂ - 1 ≠ 0 := norm_pos_iff.mp (by linarith)
      have hrat : w₁ / (w₁ - 1) - w₂ / (w₂ - 1) = -(w₁ - w₂) / ((w₁ - 1) * (w₂ - 1)) := by
        field_simp; ring
      rw [norm_mul, hrat, norm_div, norm_neg, hw_diff, norm_mul,
        ← 𝓍                     , 𝒲                                   hcK_pos]
      have hre : (1 - w₁).re = 1 - σ := by simp [w₁]
      rw [hre]
      have hrp : ((K + 1 : ℕ) : ℝ) ^ (1 - σ) ≤ 1 :=
        𝒹                                    hcK_ge1 (by linarith)
      have hden : 1 ≤ ‖w₁ - 1‖ * ‖w₂ - 1‖ := by nlinarith
      calc δ / (‖w₁ - 1‖ * ‖w₂ - 1‖) * ((K + 1 : ℕ) : ℝ) ^ (1 - σ)
          ≤ (δ / 1) * 1 := mul_le_mul (div_le_div_of_nonneg_left hδ zero_lt_one hden) hrp (by positivity) (by positivity)
        _ = δ := by ring
    have h2 : ‖(w₂ / (w₂ - 1)) * (((K + 1 : ℕ) : ℂ) ^ (1 - w₁) - ((K + 1 : ℕ) : ℂ) ^ (1 - w₂))‖ ≤ 2 * δ * Lτ := by
      rw [norm_mul, norm_div]
      have hrat2 : ‖w₂‖ / ‖w₂ - 1‖ ≤ 2 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hcK_ne0 : ((K + 1 : ℕ) : ℂ) ≠ 0 := 𝓥.mpr                (by omega)
      have hcpow_diff : ((K + 1 : ℕ) : ℂ) ^ (1 - w₁) - ((K + 1 : ℕ) : ℂ) ^ (1 - w₂) =
          ((K + 1 : ℕ) : ℂ) * ((((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₁) - (((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₂)) := by
        have hp1 : ((K + 1 : ℕ) : ℂ) ^ (1 - w₁) = ((K + 1 : ℕ) : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w₁) := by
          have ha : ((K + 1 : ℕ) : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w₁) = ((K + 1 : ℕ) : ℂ) ^ (1 : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w₁) := by
            rw [𝕡               ]
          rw [ha, ← 𝔲                _ _ hcK_ne0]; congr 1
        have hp2 : ((K + 1 : ℕ) : ℂ) ^ (1 - w₂) = ((K + 1 : ℕ) : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w₂) := by
          have ha : ((K + 1 : ℕ) : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w₂) = ((K + 1 : ℕ) : ℂ) ^ (1 : ℂ) * ((K + 1 : ℕ) : ℂ) ^ (-w₂) := by
            rw [𝕡               ]
          rw [ha, ← 𝔲                _ _ hcK_ne0]; congr 1
        rw [hp1, hp2, 𝓍                     , mul_sub]
      rw [hcpow_diff, norm_mul, 𝓲                   ]
      have hd_cp := norm_cpow_neg_sub_le hcK_ge1 (zero_lt_one.trans hσ1) hle (τ := τ)
      have hrp : ((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 := by
        calc ((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-σ)
            ≤ ((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-1 : ℝ) :=
              mul_le_mul_of_nonneg_left (𝒯                                hcK_ge1 (by linarith)) hcK_pos.le
          _ = 1 := by rw [𝓑                , mul_inv_cancel₀ hcK_pos.ne']
      have hlog_cK : 𝒜        ((K + 1 : ℕ) : ℝ) ≤ Lτ := 𝒽               hcK_pos hK1_le
      have hprod_le : ((K + 1 : ℕ) : ℝ) * ‖(((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₁) - (((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₂)‖ ≤ δ * Lτ := by
        calc ((K + 1 : ℕ) : ℝ) * ‖(((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₁) - (((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₂)‖
            ≤ ((K + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) ^ (-σ) * δ * 𝒜        ((K + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left hd_cp hcK_pos.le
          _ = (((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-σ)) * δ * 𝒜        ((K + 1 : ℕ) : ℝ) := by ring
          _ ≤ 1 * δ * Lτ := mul_le_mul (mul_le_mul_of_nonneg_right hrp hδ) hlog_cK
              (𝒳               hcK_ge1) (by positivity)
          _ = δ * Lτ := by ring
      calc (‖w₂‖ / ‖w₂ - 1‖) * (((K + 1 : ℕ) : ℝ) * ‖(((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₁) - (((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₂)‖)
          ≤ 2 * (δ * Lτ) := mul_le_mul hrat2 hprod_le (by positivity) (by norm_num)
        _ = 2 * δ * Lτ := by ring
    exact (norm_add_le _ _).trans (by nlinarith)
  have hdC : ‖C₁ - C₂‖ ≤ δ * Lτ := by
    dsimp [C₁, C₂]
    rw [← mul_sub, norm_mul, 𝓲                   , ← 𝓍                     ]
    have hd_cp := norm_cpow_neg_sub_le hcK_ge1 (zero_lt_one.trans hσ1) hle (τ := τ)
    have hrp : (K : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-σ) ≤ 1 := by
      calc (K : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-σ)
          ≤ ((K + 1 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-1 : ℝ) :=
            mul_le_mul (by exact_mod_cast ģ           K)
              (𝒯                                hcK_ge1 (by linarith)) (by positivity) hcK_pos.le
        _ = 1 := by rw [𝓑                , mul_inv_cancel₀ hcK_pos.ne']
    have hlog_cK : 𝒜        ((K + 1 : ℕ) : ℝ) ≤ Lτ := 𝒽               hcK_pos hK1_le
    calc (K : ℝ) * ‖(((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₁) - (((K + 1 : ℕ) : ℝ) : ℂ) ^ (-w₂)‖
        ≤ (K : ℝ) * (((K + 1 : ℕ) : ℝ) ^ (-σ) * δ * 𝒜        ((K + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hd_cp (𝒸               K)
      _ = ((K : ℝ) * ((K + 1 : ℕ) : ℝ) ^ (-σ)) * δ * 𝒜        ((K + 1 : ℕ) : ℝ) := by ring
      _ ≤ 1 * δ * Lτ := mul_le_mul (mul_le_mul_of_nonneg_right hrp hδ) hlog_cK
          (𝒳               hcK_ge1) (by positivity)
      _ = δ * Lτ := by ring
  have hint_fract_w : ∀ w : ℂ, 1 < w.re →
      IntegrableOn (fun t : ℝ => ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) (Ioi ((K + 1 : ℕ) : ℝ)) := by
    intro w hw
    refine Integrable.mono' (integrableOn_Ioi_norm_cpow_of_lt (a := -(w + 1)) (by simp; linarith) hcK_pos) ?_ ?_
    · refine AEStronglyMeasurable.mul
        (𝓰.measurable.comp                         measurable_fract).aestronglyMeasurable
        (integrableOn_Ioi_cpow_of_lt (a := -(w + 1)) (by simp; linarith) hcK_pos).aestronglyMeasurable
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t _ => ?_)
      rw [norm_mul, 𝒰                , 𝒪               , abs_of_nonneg (𝓮                t)]
      exact mul_le_of_le_one_left (norm_nonneg _) (𝓯                t).le
  have hI₁_norm : ‖I₁‖ ≤ 1 := by
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi ((K + 1 : ℕ) : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) hcK_pos
    calc ‖I₁‖ ≤ ∫ t in Ioi ((K + 1 : ℕ) : ℝ), ‖((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w₁ + 1))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi ((K + 1 : ℕ) : ℝ), t ^ (-2 : ℝ) := by
          refine setIntegral_mono_on (hint_fract_w w₁ hw₁).norm hdom measurableSet_Ioi fun t ht => ?_
          have ht1 : 1 ≤ t := hcK_ge1.trans (le_of_lt ht)
          have ht0 : 0 < t := zero_lt_one.trans_le ht1
          rw [norm_mul, 𝒰                , 𝒪               , abs_of_nonneg (𝓮                t),
            𝒲                                   ht0]
          have hre : (-(w₁ + 1)).re = -(σ + 1) := by simp [w₁]
          rw [hre]
          exact (mul_le_mul (𝓯                t).le
            (𝒯                                ht1 (by linarith)) (by positivity) zero_le_one).trans_eq (one_mul _)
      _ = 1 / ((K + 1 : ℕ) : ℝ) := by
          rw [integral_Ioi_rpow_of_lt (by norm_num) hcK_pos]
          have : (-2 : ℝ) + 1 = -1 := by norm_num
          rw [this, 𝓑                ]; ring
      _ ≤ 1 := div_le_one_of_le₀ hcK_ge1 hcK_pos.le
  have hI_diff : ‖I₁ - I₂‖ ≤ δ * ((1 + 𝒜        ((K + 1 : ℕ) : ℝ)) / ((K + 1 : ℕ) : ℝ)) := by
    dsimp [I₁, I₂]
    rw [← integral_sub (hint_fract_w w₁ hw₁) (hint_fract_w w₂ hw₂)]
    have hdom_log : IntegrableOn (fun t : ℝ => δ * (𝒜        t / t ^ 2)) (Ioi ((K + 1 : ℕ) : ℝ)) := by
      have hd : IntegrableOn (fun t : ℝ => 2 * t ^ (-(3 / 2 : ℝ))) (Ioi ((K + 1 : ℕ) : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num) hcK_pos).const_mul 2
      refine (Integrable.mono' hd (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi) ?_).const_mul δ
      · refine ContinuousOn.div (𝖋.mono                     fun t ht => (hcK_pos.trans ht).ne') (by fun_prop) fun t ht => ?_
        exact pow_ne_zero 2 (hcK_pos.trans ht).ne'
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
        have ht1 : 1 ≤ t := hcK_ge1.trans (le_of_lt ht)
        have ht0 : 0 < t := hcK_pos.trans ht
        rw [𝒪               , abs_of_nonneg (div_nonneg (𝒳               ht1) (sq_nonneg t))]
        have hlog_half : 𝒜        t ≤ 2 * t ^ (1 / 2 : ℝ) := by
          have hl := 𝓢                          (𝓆                    ht0 (1 / 2 : ℝ))
          rw [𝕛             ht0] at hl; linarith
        calc 𝒜        t / t ^ 2
            ≤ (2 * t ^ (1 / 2 : ℝ)) / t ^ (2 : ℝ) := by rw [𝕺            ]; gcongr
          _ = 2 * t ^ ((1 / 2 : ℝ) - 2) := by rw [mul_div_assoc, 𝕻             ht0]
          _ = 2 * t ^ (-(3 / 2 : ℝ)) := by norm_num
    calc ‖∫ t in Ioi ((K + 1 : ℕ) : ℝ), (((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w₁ + 1)) -
            ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w₂ + 1)))‖
        ≤ ∫ t in Ioi ((K + 1 : ℕ) : ℝ), ‖((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w₁ + 1)) -
            ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w₂ + 1))‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi ((K + 1 : ℕ) : ℝ), δ * (𝒜        t / t ^ 2) := by
          refine setIntegral_mono_on ((hint_fract_w w₁ hw₁).sub (hint_fract_w w₂ hw₂)).norm
            hdom_log measurableSet_Ioi fun t ht => ?_
          have ht1 : 1 ≤ t := hcK_ge1.trans (le_of_lt ht)
          rw [← mul_sub, norm_mul, 𝒰                , 𝒪               , abs_of_nonneg (𝓮                t)]
          have hw1_shift : w₁ + 1 = ((σ + 1 : ℝ) : ℂ) + Complex.I * τ := by dsimp [w₁]; push_cast; ring
          have hw2_shift : w₂ + 1 = ((σ₀ + 1 : ℝ) : ℂ) + Complex.I * τ := by dsimp [w₂]; push_cast; ring
          rw [hw1_shift, hw2_shift]
          have hcp := norm_cpow_neg_sub_le ht1 (by linarith) (by linarith : σ + 1 ≤ σ₀ + 1) (τ := τ)
          have hsub_eq : (σ₀ + 1) - (σ + 1) = δ := by dsimp [δ]; ring
          rw [hsub_eq] at hcp
          have hrp : t ^ (-(σ + 1)) ≤ 1 / t ^ 2 := by
            rw [one_div, ← 𝕺            , ← 𝔵             (by linarith)]
            exact 𝒯                                ht1 (by linarith)
          calc 𝓂         t * ‖(t : ℂ) ^ (-(((σ + 1 : ℝ) : ℂ) + Complex.I * τ)) -
                (t : ℂ) ^ (-(((σ₀ + 1 : ℝ) : ℂ) + Complex.I * τ))‖
              ≤ 1 * (t ^ (-(σ + 1)) * δ * 𝒜        t) :=
                mul_le_mul (𝓯                t).le hcp (norm_nonneg _) zero_le_one
            _ ≤ (1 / t ^ 2) * δ * 𝒜        t := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrp hδ) (𝒳               ht1)
            _ = δ * (𝒜        t / t ^ 2) := by ring
      _ = δ * ((1 + 𝒜        ((K + 1 : ℕ) : ℝ)) / ((K + 1 : ℕ) : ℝ)) := by
          rw [integral_const_mul, integral_Ioi_log_div_sq hcK_ge1]
  have hdI : ‖(w₁ - w₂) * I₁ + w₂ * (I₁ - I₂)‖ ≤ 5 * δ * Lτ := by
    have h1 : ‖(w₁ - w₂) * I₁‖ ≤ δ := by
      rw [norm_mul, hw_diff]; exact mul_le_of_le_one_right hδ hI₁_norm
    have h2 : ‖w₂ * (I₁ - I₂)‖ ≤ 4 * δ * Lτ := by
      rw [norm_mul]
      have hlog_cK : 𝒜        ((K + 1 : ℕ) : ℝ) ≤ Lτ := 𝒽               hcK_pos hK1_le
      calc ‖w₂‖ * ‖I₁ - I₂‖
          ≤ (2 * ((K + 1 : ℕ) : ℝ)) * (δ * ((1 + 𝒜        ((K + 1 : ℕ) : ℝ)) / ((K + 1 : ℕ) : ℝ))) :=
            mul_le_mul (hw₂_norm.trans (by linarith)) hI_diff (norm_nonneg _) (by positivity)
        _ = 2 * δ * (1 + 𝒜        ((K + 1 : ℕ) : ℝ)) := by field_simp
        _ ≤ 4 * δ * Lτ := by nlinarith
    exact (norm_add_le _ _).trans (by nlinarith)
  have htri1 := norm_sub_le ((S₁ - S₂) + (B₁ - B₂) - (C₁ - C₂)) ((w₁ - w₂) * I₁ + w₂ * (I₁ - I₂))
  have htri2 := norm_sub_le ((S₁ - S₂) + (B₁ - B₂)) (C₁ - C₂)
  have htri3 := norm_add_le (S₁ - S₂) (B₁ - B₂)
  have hLτ_sq : δ * Lτ ≤ δ * Lτ ^ 2 := by
    rw [sq, ← mul_assoc]
    exact le_mul_of_one_le_right (mul_nonneg hδ (zero_le_one.trans hLτ_ge1)) hLτ_ge1
  have hnn_sq : 0 ≤ δ * Lτ ^ 2 := mul_nonneg hδ (sq_nonneg Lτ)
  change _ ≤ 20 * δ * Lτ ^ 2
  linarith

/-- Real-axis bound `‖riemannZeta (1 + x)‖ ≤ 5 / x` for `0 < x ≤ 1`. -/
lemma zeta_real_upper {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ‖riemannZeta (1 + (x : ℂ))‖ ≤ 5 / x := by
  let w : ℂ := 1 + (x : ℂ)
  have hw : 1 < w.re := by simp [w, hx0]
  rw [zeta_tail_formula hw (le_refl 1)]
  simp only [Finset.Icc_self, 𝖅                   , 𝔉           , ĳ               , div_one]
  have hw_sub : w - 1 = (x : ℂ) := by simp [w]
  have h1w : 1 - w = -(x : ℂ) := by simp [w]
  have h2R : ((1 + 1 : ℕ) : ℝ) = 2 := by norm_num
  have h2C : ((1 + 1 : ℕ) : ℂ) = 2 := by norm_num
  rw [hw_sub, h1w, h2R, h2C]
  have hw_norm : ‖w‖ ≤ 2 := by
    calc ‖w‖ ≤ ‖(1 : ℂ)‖ + ‖(x : ℂ)‖ := norm_add_le _ _
      _ = 1 + x := by simp [abs_of_pos hx0]
      _ ≤ 2 := by linarith
  have hb2 : ‖w * (2 : ℂ) ^ (-(x : ℂ)) / (x : ℂ)‖ ≤ 2 / x := by
    rw [norm_div, norm_mul, 𝒰                , 𝒪               , abs_of_pos hx0,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, 𝒲                                   (by norm_num)]
    simp only [𝔃             , 𝓦                ]
    have hrp : (2 : ℝ) ^ (-x) ≤ 1 := 𝒹                                    (by norm_num) (by linarith)
    exact div_le_div_of_nonneg_right ((mul_le_mul hw_norm hrp (by positivity) (by norm_num)).trans_eq (mul_one 2)) hx0.le
  have hb3 : ‖(1 : ℂ) * (2 : ℂ) ^ (-w)‖ ≤ 1 := by
    rw [one_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, 𝒲                                   (by norm_num)]
    have hre : (-w).re = -(1 + x) := by simp [w]
    rw [hre]
    exact 𝒹                                    (by norm_num) (by linarith)
  have hb4 : ‖w * ∫ t in Ioi (2 : ℝ), ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖ ≤ 1 := by
    rw [norm_mul]
    have hdom : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi (2 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (by positivity)
    have hint : IntegrableOn (fun t : ℝ => ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))) (Ioi (2 : ℝ)) := by
      refine Integrable.mono' (integrableOn_Ioi_norm_cpow_of_lt (a := -(w + 1)) (by simp [w]; linarith) (by positivity)) ?_ ?_
      · refine AEStronglyMeasurable.mul
          (𝓰.measurable.comp                         measurable_fract).aestronglyMeasurable
          (integrableOn_Ioi_cpow_of_lt (a := -(w + 1)) (by simp [w]; linarith) (by positivity)).aestronglyMeasurable
      · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t _ => ?_)
        rw [norm_mul, 𝒰                , 𝒪               , abs_of_nonneg (𝓮                t)]
        exact mul_le_of_le_one_left (norm_nonneg _) (𝓯                t).le
    have hint_le : ‖∫ t in Ioi (2 : ℝ), ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖ ≤ 1 / 2 := by
      calc ‖∫ t in Ioi (2 : ℝ), ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖
          ≤ ∫ t in Ioi (2 : ℝ), ‖((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ t in Ioi (2 : ℝ), t ^ (-2 : ℝ) := by
            refine setIntegral_mono_on hint.norm hdom measurableSet_Ioi fun t ht => ?_
            have ht2 : (2 : ℝ) < t := ht
            have ht1 : 1 ≤ t := by linarith
            have ht0 : 0 < t := by linarith
            rw [norm_mul, 𝒰                , 𝒪               , abs_of_nonneg (𝓮                t),
              𝒲                                   ht0]
            have hre : (-(w + 1)).re = -(2 + x) := by simp [w]; ring
            rw [hre]
            exact (mul_le_mul (𝓯                t).le
              (𝒯                                ht1 (by linarith)) (by positivity) zero_le_one).trans_eq (one_mul _)
        _ = 1 / 2 := by
            rw [integral_Ioi_rpow_of_lt (by norm_num) (by positivity)]
            have : (-2 : ℝ) + 1 = -1 := by norm_num
            rw [this]; norm_num
    calc ‖w‖ * ‖∫ t in Ioi (2 : ℝ), ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1))‖
        ≤ 2 * (1 / 2) := mul_le_mul hw_norm hint_le (norm_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have hone_le_inv : 1 ≤ 1 / x := (one_le_div hx0).mpr hx1
  have htri1 := norm_sub_le (1 + w * (2 : ℂ) ^ (-(x : ℂ)) / (x : ℂ) - (1 : ℂ) * (2 : ℂ) ^ (-w))
    (w * ∫ t in Ioi (2 : ℝ), ((𝓂         t : ℝ) : ℂ) * (t : ℂ) ^ (-(w + 1)))
  have htri2 := norm_sub_le (1 + w * (2 : ℂ) ^ (-(x : ℂ)) / (x : ℂ)) ((1 : ℂ) * (2 : ℂ) ^ (-w))
  have htri3 := norm_add_le (1 : ℂ) (w * (2 : ℂ) ^ (-(x : ℂ)) / (x : ℂ))
  rw [norm_one] at htri3
  have h2x : (2 : ℝ) / x = 2 * (1 / x) := by ring
  have h5x : (5 : ℝ) / x = 5 * (1 / x) := by ring
  linarith

/-- Trigonometric `3-4-1` inequality for `riemannZeta` on `1 < re`. -/
lemma norm_zeta_product_ge_one {x : ℝ} (hx : 0 < x) (τ : ℝ) :
    1 ≤ ‖riemannZeta (1 + x)‖ ^ 3 * ‖riemannZeta (1 + x + Complex.I * τ)‖ ^ 4 *
      ‖riemannZeta (1 + x + 2 * Complex.I * τ)‖ := by
  have h := DirichletCharacter.norm_LFunction_product_ge_one (N := 1) (1 : DirichletCharacter ℂ 1) hx τ
  simp only [DirichletCharacter.LFunctionTrivChar, one_pow, DirichletCharacter.LFunction_modOne_eq,
    norm_mul, norm_pow] at h
  exact h

/-- Quantitative de la Vallée Poussin lower bound for `0 < y ≤ 1` and `2 ≤ |τ|`. -/
lemma zeta_lower_large_im {y τ : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) (hτ : 2 ≤ |τ|) :
    ((1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 10) * (𝒜        (|τ| + 4))⁻¹ ^ 10 ≤
      ‖riemannZeta (1 + (y : ℂ) + Complex.I * τ)‖ := by
  let Lτ : ℝ := 𝒜        (|τ| + 4)
  have hLτ_ge1 : 1 ≤ Lτ := by
    have h4 : (4 : ℝ) ≤ |τ| + 4 := by linarith [abs_nonneg τ]
    have hl4 : (1 : ℝ) < 𝒜        4 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, 𝔜           ]; push_cast; linarith [𝔭                 ]
    exact hl4.le.trans (𝒽               (by norm_num) h4)
  have hLτ_pos : 0 < Lτ := zero_lt_one.trans_le hLτ_ge1
  have hpt : ∀ x : ℝ, 0 < x → x ≤ 1 →
      x ^ 3 / (10 ^ 4 * Lτ) ≤ ‖riemannZeta (1 + (x : ℂ) + Complex.I * τ)‖ ^ 4 := by
    intro x hx0 hx1
    have h341 := norm_zeta_product_ge_one hx0 τ
    have hu1 := zeta_real_upper hx0 hx1
    have hu2 : ‖riemannZeta (1 + (x : ℂ) + 2 * Complex.I * τ)‖ ≤ 20 * Lτ := by
      have heq : (1 : ℂ) + (x : ℂ) + 2 * Complex.I * τ = ((1 + x : ℝ) : ℂ) + Complex.I * ((2 * τ : ℝ) : ℂ) := by
        push_cast; ring
      rw [heq]
      have h2τ : 2 ≤ |2 * τ| := by rw [abs_mul, abs_of_pos zero_lt_two]; linarith
      have hb := zeta_upper_large_im (σ := 1 + x) (τ := 2 * τ) (by linarith) (by linarith) h2τ
      have hlog2 : 𝒜        (|2 * τ| + 4) ≤ 2 * Lτ := by
        rw [abs_mul, abs_of_pos zero_lt_two]
        have hle_sq : 2 * |τ| + 4 ≤ (|τ| + 4) ^ 2 := by nlinarith
        have hpos_arg : 0 < 2 * |τ| + 4 := by positivity
        calc 𝒜        (2 * |τ| + 4) ≤ 𝒜        ((|τ| + 4) ^ 2) :=
              𝒽               hpos_arg hle_sq
          _ = 2 * Lτ := by rw [𝔜           ]; push_cast; rfl
      linarith
    have hprod_ub : 1 ≤ (5 / x) ^ 3 * ‖riemannZeta (1 + (x : ℂ) + Complex.I * τ)‖ ^ 4 * (20 * Lτ) := by
      calc (1 : ℝ) ≤ ‖riemannZeta (1 + (x : ℂ))‖ ^ 3 * ‖riemannZeta (1 + (x : ℂ) + Complex.I * τ)‖ ^ 4 *
              ‖riemannZeta (1 + (x : ℂ) + 2 * Complex.I * τ)‖ := h341
        _ ≤ (5 / x) ^ 3 * ‖riemannZeta (1 + (x : ℂ) + Complex.I * τ)‖ ^ 4 * (20 * Lτ) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu1 3) (by positivity))
              hu2 (norm_nonneg _) (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have hclear : (5 / x) ^ 3 * ‖riemannZeta (1 + (x : ℂ) + Complex.I * τ)‖ ^ 4 * (20 * Lτ) * x ^ 3 =
        2500 * Lτ * ‖riemannZeta (1 + (x : ℂ) + Complex.I * τ)‖ ^ 4 := by
      field_simp; ring
    have hx3_pos : 0 < x ^ 3 := pow_pos hx0 3
    have hm := mul_le_mul_of_nonneg_right hprod_ub hx3_pos.le
    rw [one_mul, hclear] at hm
    nlinarith [pow_nonneg (norm_nonneg (riemannZeta (1 + (x : ℂ) + Complex.I * τ))) 4]
  let r₀ : ℝ := (10 : ℝ)⁻¹ ^ 3 * Lτ⁻¹ ^ 3
  let x₀ : ℝ := r₀ ^ 4
  have hr₀_pos : 0 < r₀ := by dsimp [r₀]; positivity
  have hx₀_pos : 0 < x₀ := pow_pos hr₀_pos 4
  have hx₀_le1 : x₀ ≤ 1 := by
    have hr1 : r₀ ≤ 1 := by
      dsimp [r₀]
      have hL_inv : Lτ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hLτ_ge1
      have hL3 : Lτ⁻¹ ^ 3 ≤ 1 := pow_le_one₀ (by positivity) hL_inv
      nlinarith
    exact pow_le_one₀ hr₀_pos.le hr1
  let m : ℝ := (10 : ℝ)⁻¹ ^ 10 * Lτ⁻¹ ^ 10
  have hm_pos : 0 < m := by dsimp [m]; positivity
  have hgoal_eq : ((1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 10) * Lτ⁻¹ ^ 10 = (1 / 2 : ℝ) * m := by
    dsimp [m]; ring
  rw [hgoal_eq]
  have hm_at : ∀ x : ℝ, x₀ ≤ x → x ≤ 1 → m ≤ ‖riemannZeta (1 + (x : ℂ) + Complex.I * τ)‖ := by
    intro x hx_ge hx1
    have hx_pos : 0 < x := hx₀_pos.trans_le hx_ge
    have h4 := hpt x hx_pos hx1
    have hm4 : m ^ 4 ≤ x ^ 3 / (10 ^ 4 * Lτ) := by
      rw [le_div_iff₀ (by positivity)]
      have hL14 : Lτ ≤ Lτ ^ 4 := by
        have h1 : Lτ ^ 1 ≤ Lτ ^ 4 := pow_le_pow_right₀ hLτ_ge1 (by omega)
        simpa using h1
      calc m ^ 4 * (10 ^ 4 * Lτ)
          ≤ m ^ 4 * (10 ^ 4 * Lτ ^ 4) := by gcongr
        _ = x₀ ^ 3 := by dsimp [m, x₀, r₀]; field_simp
        _ ≤ x ^ 3 := pow_le_pow_left₀ hx₀_pos.le hx_ge 3
    exact (pow_le_pow_iff_left₀ hm_pos.le (norm_nonneg _) (by omega : 4 ≠ 0)).mp (hm4.trans h4)
  by_cases hy_ge : x₀ ≤ y
  · have h1 := hm_at y hy_ge hy1
    linarith
  · push Not at hy_ge
    have h_at_x0 := hm_at x₀ le_rfl hx₀_le1
    have h1y : (1 : ℂ) + (y : ℂ) + Complex.I * τ = ((1 + y : ℝ) : ℂ) + Complex.I * τ := by push_cast; ring
    have h1x0 : (1 : ℂ) + (x₀ : ℂ) + Complex.I * τ = ((1 + x₀ : ℝ) : ℂ) + Complex.I * τ := by push_cast; ring
    have hlip := zeta_horizontal_lipschitz (σ := 1 + y) (σ₀ := 1 + x₀) (τ := τ)
      (by linarith) (by linarith) (by linarith) hτ
    rw [← h1y, ← h1x0, show (1 + x₀) - (1 + y) = x₀ - y by ring] at hlip
    have hlip_small : 20 * (x₀ - y) * Lτ ^ 2 ≤ (1 / 2 : ℝ) * m := by
      have hsub : x₀ - y ≤ x₀ := by linarith
      have hL2 : Lτ⁻¹ ^ 12 * Lτ ^ 2 = Lτ⁻¹ ^ 10 := by field_simp
      calc 20 * (x₀ - y) * Lτ ^ 2
          ≤ 20 * x₀ * Lτ ^ 2 := by gcongr
        _ = (20 * (10 : ℝ)⁻¹ ^ 12) * (Lτ⁻¹ ^ 12 * Lτ ^ 2) := by dsimp [x₀, r₀]; ring
        _ = (1 / 5 : ℝ) * m := by rw [hL2]; dsimp [m]; norm_num; ring
        _ ≤ (1 / 2 : ℝ) * m := by linarith
    have htri := norm_sub_norm_le (riemannZeta (1 + (x₀ : ℂ) + Complex.I * τ))
      (riemannZeta (1 + (y : ℂ) + Complex.I * τ))
    rw [norm_sub_rev] at htri
    dsimp [Lτ] at hlip_small
    linarith

/-- Global vertical-line bounds on `z = (1 + I*u)/L` and `z₁ + z₂` for all `u, u₁, u₂ ∈ ℝ` and `L ≥ 2`. -/
theorem zeta_vertical_line_bounds :
    ∃ C_z > 0, ∀ {L : ℝ}, 2 ≤ L →
      (∀ u : ℝ, ‖((((1 : ℂ) + Complex.I * u) / L) *
          riemannZeta (1 + ((1 : ℂ) + Complex.I * u) / L))⁻¹‖ ≤
        C_z * (𝒜        (|u| + 4)) ^ 10) ∧
      (∀ u₁ u₂ : ℝ, ‖riemannZeta (1 + ((1 : ℂ) + Complex.I * u₁) / L + ((1 : ℂ) + Complex.I * u₂) / L) / (L : ℂ)‖ ≤
        C_z * 𝒜        (|u₁| + 4) * 𝒜        (|u₂| + 4)) := by
  obtain ⟨_, _, ε_p, hε_p, hpole⟩ := OAI.LargePrimeGaps.qhJ
  let ε₁ : ℝ := min ε_p (1 / 2)
  have hε₁_pos : 0 < ε₁ := lt_min hε_p (by norm_num)
  let K_box : Set ℂ := (Set.Icc (1 : ℝ) 3) ×ℂ (Set.Icc (-2 : ℝ) 2)
  let K_mid : Set ℂ := K_box ∩ {w : ℂ | ε₁ ≤ ‖w - 1‖}
  have hK_compact : IsCompact K_mid := by
    have hb : IsCompact K_box := isCompact_Icc.reProdIm isCompact_Icc
    exact hb.inter_right (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
  have hcont_zeta : ContinuousOn riemannZeta K_mid := by
    intro w hw
    have hw_ne1 : w ≠ 1 := by
      intro h; subst h; simp [K_mid] at hw; linarith
    exact (differentiableAt_riemannZeta hw_ne1).continuousAt.continuousWithinAt
  have hcont_norm : ContinuousOn (fun w : ℂ => ‖riemannZeta w‖) K_mid :=
    continuous_norm.comp_continuousOn hcont_zeta
  have hex_min : ∃ m₀ > 0, ∀ w ∈ K_mid, m₀ ≤ ‖riemannZeta w‖ := by
    by_cases hne : K_mid.Nonempty
    · obtain ⟨w₀, hw₀, hmin⟩ := hK_compact.exists_isMinOn hne hcont_norm
      have hw₀_re : 1 ≤ w₀.re := hw₀.1.1.1
      have hpos : 0 < ‖riemannZeta w₀‖ := norm_pos_iff.mpr (riemannZeta_ne_zero_of_one_le_re hw₀_re)
      exact ⟨‖riemannZeta w₀‖, hpos, fun w hw => hmin hw⟩
    · exact ⟨1, zero_lt_one, fun w hw => (hne ⟨w, hw⟩).elim⟩
  obtain ⟨m₀, hm₀_pos, hK_min⟩ := hex_min
  have hex_max : ∃ M₀ > 0, ∀ w ∈ K_mid, ‖riemannZeta w‖ ≤ M₀ := by
    by_cases hne : K_mid.Nonempty
    · obtain ⟨w₀, _, hmax⟩ := hK_compact.exists_isMaxOn hne hcont_norm
      exact ⟨‖riemannZeta w₀‖ + 1, by positivity, fun w hw => (hmax hw).trans (by linarith)⟩
    · exact ⟨1, zero_lt_one, fun w hw => (hne ⟨w, hw⟩).elim⟩
  obtain ⟨M₀, hM₀_pos, hK_max⟩ := hex_max
  let C_z : ℝ := max (max 4 ((ε₁ * m₀)⁻¹ + 1)) (max (10 ^ 10) (M₀ + 40))
  have hCz_pos : 0 < C_z := by positivity
  refine ⟨C_z, hCz_pos, ?_⟩
  intro L hL2
  have hL0 : 0 < L := by linarith
  have hLc_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL0.ne'
  have hlog_ge1 : ∀ x : ℝ, 1 ≤ 𝒜        (|x| + 4) := by
    intro x
    have h4 : (4 : ℝ) ≤ |x| + 4 := by linarith [abs_nonneg x]
    have hl4 : (1 : ℝ) < 𝒜        4 := by
      have : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [this, 𝔜           ]; push_cast; linarith [𝔭                 ]
    exact hl4.le.trans (𝒽               (by norm_num) h4)
  constructor
  · -- Part 1: `‖(z * ζ(1 + z))⁻¹‖ ≤ C_z * (log(|u| + 4))^10`
    intro u
    let z : ℂ := ((1 : ℂ) + Complex.I * u) / L
    have hz_split : z = ((1 / L : ℝ) : ℂ) + Complex.I * ((u / L : ℝ) : ℂ) := by
      dsimp [z]; push_cast; field_simp
    have hz_re : z.re = 1 / L := by rw [hz_split]; simp
    have hz_im : z.im = u / L := by rw [hz_split]; simp
    have hz_ne0 : z ≠ 0 := by intro h; have := congrArg 𝔥          h; rw [hz_re] at this; simp at this; linarith [one_div_pos.mpr hL0]
    have hpow_ge1 : 1 ≤ (𝒜        (|u| + 4)) ^ 10 := one_le_pow₀ (hlog_ge1 u)
    rw [norm_inv]
    by_cases hsmall : ‖z‖ < ε₁
    · have hp := (hpole z hz_ne0 (hsmall.trans_le (min_le_left _ _))).2.1
      have hinv : ‖z * riemannZeta (1 + z)‖⁻¹ ≤ 2 :=
        (inv_le_comm₀ (by linarith) zero_lt_two).mpr (by linarith)
      have hC_ge : 2 ≤ C_z := (by norm_num : (2 : ℝ) ≤ 4).trans ((le_max_left _ _).trans (le_max_left _ _))
      nlinarith
    · push Not at hsmall
      by_cases him_le : |u / L| ≤ 2
      · have hmem : 1 + z ∈ K_mid := by
          refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
          · simp [hz_re]; positivity
          · have h1L : 1 / L ≤ 1 := div_le_one_of_le₀ (by linarith) hL0.le
            have hre1 : (1 + z).re = 1 + 1 / L := by simp [hz_re]
            linarith
          · simp [hz_im]; exact (abs_le.mp him_le).1
          · simp [hz_im]; exact (abs_le.mp him_le).2
          · simpa using hsmall
        have hmin_z := hK_min (1 + z) hmem
        have hprod_ge : ε₁ * m₀ ≤ ‖z * riemannZeta (1 + z)‖ := by
          rw [norm_mul]
          exact mul_le_mul hsmall hmin_z hm₀_pos.le (norm_nonneg z)
        have hinv : ‖z * riemannZeta (1 + z)‖⁻¹ ≤ (ε₁ * m₀)⁻¹ :=
          inv_anti₀ (mul_pos hε₁_pos hm₀_pos) hprod_ge
        have hC_ge : (ε₁ * m₀)⁻¹ ≤ C_z :=
          (by linarith : (ε₁ * m₀)⁻¹ ≤ (ε₁ * m₀)⁻¹ + 1).trans ((le_max_right _ _).trans (le_max_left _ _))
        nlinarith
      · push Not at him_le
        have hy0 : 0 < 1 / L := by positivity
        have hy1 : 1 / L ≤ 1 := div_le_one_of_le₀ (by linarith) hL0.le
        have h1z : 1 + z = 1 + ((1 / L : ℝ) : ℂ) + Complex.I * ((u / L : ℝ) : ℂ) := by
          rw [hz_split]; ring
        have hlow := zeta_lower_large_im hy0 hy1 him_le.le
        rw [← h1z] at hlow
        have hnorm_z_ge : 2 ≤ ‖z‖ := him_le.le.trans (hz_im ▸ 𝔗                      z)
        have htau_le_u : |u / L| ≤ |u| := by
          rw [abs_div, abs_of_pos hL0]
          exact div_le_self (abs_nonneg u) (by linarith)
        have hlog_tau_le : 𝒜        (|u / L| + 4) ≤ 𝒜        (|u| + 4) :=
          𝒽               (by positivity) (by linarith)
        have hlog_pos : 0 < 𝒜        (|u / L| + 4) := zero_lt_one.trans_le (hlog_ge1 (u / L))
        have hlog_u_pos : 0 < 𝒜        (|u| + 4) := zero_lt_one.trans_le (hlog_ge1 u)
        have hinv_pow_ge : (𝒜        (|u| + 4))⁻¹ ^ 10 ≤ (𝒜        (|u / L| + 4))⁻¹ ^ 10 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hlog_u_pos.le) (inv_anti₀ hlog_pos hlog_tau_le) 10
        have hlow_pos : 0 < ((1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 10) * (𝒜        (|u / L| + 4))⁻¹ ^ 10 :=
          mul_pos (by positivity) (pow_pos (inv_pos.mpr hlog_pos) 10)
        have hprod_ge : (10 : ℝ)⁻¹ ^ 10 * (𝒜        (|u| + 4))⁻¹ ^ 10 ≤ ‖z * riemannZeta (1 + z)‖ := by
          rw [norm_mul]
          calc (10 : ℝ)⁻¹ ^ 10 * (𝒜        (|u| + 4))⁻¹ ^ 10
              = 2 * (((1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 10) * (𝒜        (|u| + 4))⁻¹ ^ 10) := by ring
            _ ≤ 2 * (((1 / 2 : ℝ) * (10 : ℝ)⁻¹ ^ 10) * (𝒜        (|u / L| + 4))⁻¹ ^ 10) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_pow_ge (by positivity)) zero_le_two
            _ ≤ ‖z‖ * ‖riemannZeta (1 + z)‖ := mul_le_mul hnorm_z_ge hlow hlow_pos.le (norm_nonneg z)
        have hpos_lhs : 0 < (10 : ℝ)⁻¹ ^ 10 * (𝒜        (|u| + 4))⁻¹ ^ 10 :=
          mul_pos (by positivity) (pow_pos (inv_pos.mpr hlog_u_pos) 10)
        have hinv_le := inv_anti₀ hpos_lhs hprod_ge
        have hinv_simp : ((10 : ℝ)⁻¹ ^ 10 * (𝒜        (|u| + 4))⁻¹ ^ 10)⁻¹ =
            10 ^ 10 * (𝒜        (|u| + 4)) ^ 10 := by
          rw [mul_inv, inv_pow, inv_inv, inv_pow, inv_inv]
        rw [hinv_simp] at hinv_le
        have hC_ge : (10 : ℝ) ^ 10 ≤ C_z := (le_max_left _ _).trans (le_max_right _ _)
        exact hinv_le.trans (mul_le_mul_of_nonneg_right hC_ge (pow_nonneg hlog_u_pos.le 10))
  · -- Part 2: `‖ζ(1 + z₁ + z₂) / L‖ ≤ C_z * log(|u₁| + 4) * log(|u₂| + 4)`
    intro u₁ u₂
    let z₁ : ℂ := ((1 : ℂ) + Complex.I * u₁) / L
    let z₂ : ℂ := ((1 : ℂ) + Complex.I * u₂) / L
    let zs : ℂ := z₁ + z₂
    have hzs_split : zs = ((2 / L : ℝ) : ℂ) + Complex.I * (((u₁ + u₂) / L : ℝ) : ℂ) := by
      dsimp [zs, z₁, z₂]; push_cast; field_simp; ring
    have hzs_re : zs.re = 2 / L := by rw [hzs_split]; simp
    have hzs_im : zs.im = (u₁ + u₂) / L := by rw [hzs_split]; simp
    have hzs_ne0 : zs ≠ 0 := by
      intro h; have := congrArg 𝔥          h; rw [hzs_re] at this; simp at this; linarith [div_pos zero_lt_two hL0]
    have hzs_norm_ge : 2 / L ≤ ‖zs‖ := hzs_re ▸ 𝓪                  zs
    have h1zs : 1 + z₁ + z₂ = 1 + zs := by dsimp [zs]; ring
    rw [h1zs, norm_div, 𝒰                , 𝒪               , abs_of_pos hL0]
    have hprod_logs_ge1 : 1 ≤ 𝒜        (|u₁| + 4) * 𝒜        (|u₂| + 4) :=
      one_le_mul_of_one_le_of_one_le (hlog_ge1 u₁) (hlog_ge1 u₂)
    by_cases hsmall : ‖zs‖ < ε₁
    · have hp := (hpole zs hzs_ne0 (hsmall.trans_le (min_le_left _ _))).2.2
      rw [norm_mul] at hp
      have hzeta_le : ‖riemannZeta (1 + zs)‖ ≤ (3 / 4 : ℝ) * L := by
        have h1 : (2 / L) * ‖riemannZeta (1 + zs)‖ ≤ 3 / 2 :=
          (mul_le_mul_of_nonneg_right hzs_norm_ge (norm_nonneg _)).trans hp
        rw [div_mul_eq_mul_div, div_le_iff₀ hL0] at h1
        linarith
      have hdiv_le : ‖riemannZeta (1 + zs)‖ / L ≤ 1 := by
        rw [div_le_one hL0]; linarith
      have hC_ge : 1 ≤ C_z := (by norm_num : (1 : ℝ) ≤ 4).trans ((le_max_left _ _).trans (le_max_left _ _))
      nlinarith
    · push Not at hsmall
      by_cases him_le : |(u₁ + u₂) / L| ≤ 2
      · have hmem : 1 + zs ∈ K_mid := by
          refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, ?_⟩
          · simp [hzs_re]; positivity
          · have h2L : 2 / L ≤ 1 := div_le_one_of_le₀ hL2 hL0.le
            have hre1 : (1 + zs).re = 1 + 2 / L := by simp [hzs_re]
            linarith
          · simp [hzs_im]; exact (abs_le.mp him_le).1
          · simp [hzs_im]; exact (abs_le.mp him_le).2
          · simpa using hsmall
        have hmax_z := hK_max (1 + zs) hmem
        have hdiv_le : ‖riemannZeta (1 + zs)‖ / L ≤ M₀ :=
          (div_le_self (norm_nonneg _) (by linarith)).trans hmax_z
        have hC_ge : M₀ ≤ C_z := (by linarith : M₀ ≤ M₀ + 40).trans ((le_max_right _ _).trans (le_max_right _ _))
        nlinarith
      · push Not at him_le
        have h1zs_eq : 1 + zs = ((1 + 2 / L : ℝ) : ℂ) + Complex.I * (((u₁ + u₂) / L : ℝ) : ℂ) := by
          rw [hzs_split]; push_cast; ring
        have h2L : 2 / L ≤ 1 := div_le_one_of_le₀ hL2 hL0.le
        have h1_lt_sig : 1 < 1 + 2 / L := by linarith [div_pos zero_lt_two hL0]
        have hub := zeta_upper_large_im (σ := 1 + 2 / L) (τ := (u₁ + u₂) / L)
          h1_lt_sig (by linarith) him_le.le
        rw [← h1zs_eq] at hub
        have htau_le : |(u₁ + u₂) / L| + 4 ≤ (|u₁| + 4) * (|u₂| + 4) := by
          have h1 : |(u₁ + u₂) / L| ≤ |u₁ + u₂| := by
            rw [abs_div, abs_of_pos hL0]; exact div_le_self (abs_nonneg _) (by linarith)
          have h2 : |u₁ + u₂| ≤ |u₁| + |u₂| := abs_add_le u₁ u₂
          nlinarith [abs_nonneg u₁, abs_nonneg u₂]
        have hpos_arg : 0 < |(u₁ + u₂) / L| + 4 := by positivity
        have hpos_u1 : 0 < |u₁| + 4 := by linarith [abs_nonneg u₁]
        have hpos_u2 : 0 < |u₂| + 4 := by linarith [abs_nonneg u₂]
        have hlog_prod : 𝒜        (|(u₁ + u₂) / L| + 4) ≤
            2 * 𝒜        (|u₁| + 4) * 𝒜        (|u₂| + 4) := by
          calc 𝒜        (|(u₁ + u₂) / L| + 4)
              ≤ 𝒜        ((|u₁| + 4) * (|u₂| + 4)) := 𝒽               hpos_arg htau_le
            _ = 𝒜        (|u₁| + 4) + 𝒜        (|u₂| + 4) := Ğ            hpos_u1.ne' hpos_u2.ne'
            _ ≤ 2 * 𝒜        (|u₁| + 4) * 𝒜        (|u₂| + 4) := by
                nlinarith [hlog_ge1 u₁, hlog_ge1 u₂]
        have hdiv_le : ‖riemannZeta (1 + zs)‖ / L ≤ 20 * 𝒜        (|u₁| + 4) * 𝒜        (|u₂| + 4) := by
          calc ‖riemannZeta (1 + zs)‖ / L ≤ ‖riemannZeta (1 + zs)‖ := div_le_self (norm_nonneg _) (by linarith)
            _ ≤ 10 * 𝒜        (|(u₁ + u₂) / L| + 4) := hub
            _ ≤ 10 * (2 * 𝒜        (|u₁| + 4) * 𝒜        (|u₂| + 4)) := by gcongr
            _ = 20 * 𝒜        (|u₁| + 4) * 𝒜        (|u₂| + 4) := by ring
        have hC_ge : (20 : ℝ) ≤ C_z :=
          (by linarith : (20 : ℝ) ≤ M₀ + 40).trans ((le_max_right _ _).trans (le_max_right _ _))
        exact hdiv_le.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC_ge (zero_le_one.trans (hlog_ge1 u₁)))
          (zero_le_one.trans (hlog_ge1 u₂)))

/-- Polynomial domination of `(log(|u| + 4))^m` by `(1 + u^2)^(1/8)` for any `m : ℕ`. -/
lemma log_pow_le_one_add_sq_rpow_eighth (m : ℕ) :
    ∃ C_m > 0, ∀ u : ℝ, (𝒜        (|u| + 4)) ^ m ≤ C_m * (1 + u ^ 2) ^ (1 / 8 : ℝ) := by
  refine ⟨4 ^ m * (m.factorial : ℝ) * 4, by positivity, fun u => ?_⟩
  have hu4 : 0 < |u| + 4 := by linarith [abs_nonneg u]
  have hlog_nn : 0 ≤ (1 / 4 : ℝ) * 𝒜        (|u| + 4) := by
    have h1 : 1 ≤ |u| + 4 := by linarith [abs_nonneg u]
    exact mul_nonneg (by norm_num) (𝒳               h1)
  have hexp := 𝕯                             (x := (1 / 4 : ℝ) * 𝒜        (|u| + 4)) hlog_nn m
  have hexp_eq : 𝒞        ((1 / 4 : ℝ) * 𝒜        (|u| + 4)) = (|u| + 4) ^ (1 / 4 : ℝ) := by
    rw [𝓶                    hu4, mul_comm]
  rw [hexp_eq, mul_pow] at hexp
  have hpow_le : (𝒜        (|u| + 4)) ^ m ≤ 4 ^ m * (m.factorial : ℝ) * (|u| + 4) ^ (1 / 4 : ℝ) := by
    have hmfac : (0 : ℝ) < m.factorial := by positivity
    have h4m : (0 : ℝ) < 4 ^ m := by positivity
    rw [div_le_iff₀ hmfac] at hexp
    have hmul := mul_le_mul_of_nonneg_left hexp h4m.le
    have hcancel : 4 ^ m * ((1 / 4 : ℝ) ^ m * (𝒜        (|u| + 4)) ^ m) = (𝒜        (|u| + 4)) ^ m := by
      rw [← mul_assoc, ← mul_pow]; norm_num
    rw [hcancel] at hmul
    linarith
  have hsq_le : (|u| + 4) ^ (1 / 4 : ℝ) ≤ 4 * (1 + u ^ 2) ^ (1 / 8 : ℝ) := by
    have hbase : |u| + 4 ≤ 16 * (1 + u ^ 2) ^ (1 / 2 : ℝ) := by
      rw [← 𝔞                ]
      have hsq : (|u| + 4) ^ 2 ≤ (16 * 𝓣         (1 + u ^ 2)) ^ 2 := by
        rw [mul_pow, 𝖁            (by positivity)]
        have : |u| ^ 2 = u ^ 2 := sq_abs u
        nlinarith [sq_nonneg (|u| - 4)]
      exact le_of_sq_le_sq hsq (by positivity)
    calc (|u| + 4) ^ (1 / 4 : ℝ)
        ≤ (16 * (1 + u ^ 2) ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) :=
          𝔡                 hu4.le hbase (by norm_num)
      _ = (16 : ℝ) ^ (1 / 4 : ℝ) * ((1 + u ^ 2) ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) :=
          𝕼             (by norm_num) (by positivity)
      _ ≤ 4 * (1 + u ^ 2) ^ (1 / 8 : ℝ) := by
          rw [← 𝔎             (by positivity), show (1 / 2 : ℝ) * (1 / 4 : ℝ) = 1 / 8 by norm_num]
          have h16 : (16 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 := by
            have : (16 : ℝ) ≤ 4 ^ (4 : ℝ) := by norm_num
            calc (16 : ℝ) ^ (1 / 4 : ℝ) ≤ (4 ^ (4 : ℝ)) ^ (1 / 4 : ℝ) :=
                  𝔡                 (by norm_num) this (by norm_num)
              _ = 4 := by rw [← 𝔎             (by norm_num)]; norm_num
          exact mul_le_mul_of_nonneg_right h16 (by positivity)
  calc (𝒜        (|u| + 4)) ^ m
      ≤ 4 ^ m * (m.factorial : ℝ) * (|u| + 4) ^ (1 / 4 : ℝ) := hpow_le
    _ ≤ 4 ^ m * (m.factorial : ℝ) * (4 * (1 + u ^ 2) ^ (1 / 8 : ℝ)) := by gcongr
    _ = 4 ^ m * (m.factorial : ℝ) * 4 * (1 + u ^ 2) ^ (1 / 8 : ℝ) := by ring

end GPYH1

namespace GPYH1
open Filter Finset Real MeasureTheory Set
open scoped Topology BigOperators ArithmeticFunction.Moebius

def B2 : Finset (Finset (Fin 2)) := {{0}, {1}, {0, 1}}

lemma B2_eq_qaI_univ : B2 = OAI.LargePrimeGaps.qaI (𝒬           : Finset (Fin 2)) := by
  have huniv : (𝒬           : Finset (Fin 2)) = {0, 1} := by
    ext i; fin_cases i <;> simp
  rw [huniv, OAI.LargePrimeGaps.qlB (by decide : (0 : Fin 2) ≠ 1)]
  rfl

lemma B2_card : B2.card = 3 := by decide

lemma B2_nonempty_mem : ∀ T ∈ B2, T.Nonempty := by
  intro T hT
  rw [B2_eq_qaI_univ] at hT
  exact (OAI.LargePrimeGaps.qey.mp hT).1

noncomputable def locZ (p : ℕ) (z : Fin 2 → ℂ) : ℂ :=
  ∏ T ∈ B2, (1 - (p : ℂ)⁻¹ * OAI.LargePrimeGaps.qr p z T) ^ ((-1 : ℤ) ^ T.card)

noncomputable def locE (S : Finset ℕ) (p : ℕ) (z : Fin 2 → ℂ) : ℂ :=
  1 + ((nuNat S p : ℝ) / (p : ℝ) : ℂ) *
    ∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p z T

noncomputable def locG (S : Finset ℕ) (k : ℕ) (p : ℕ) (z : Fin 2 → ℂ) : ℂ :=
  locE S p z * (locZ p z) ^ k

noncomputable def globalG (S : Finset ℕ) (k : ℕ) (z : Fin 2 → ℂ) : ℂ :=
  ∏' p : 𝒩         , locG S k p z

lemma qb4_B2_eq (z : Fin 2 → ℂ) :
    OAI.LargePrimeGaps.qb4 B2 z =
      riemannZeta (1 + z 0 + z 1) / (riemannZeta (1 + z 0) * riemannZeta (1 + z 1)) := by
  unfold OAI.LargePrimeGaps.qb4 B2
  rw [𝓅                  (by decide), 𝓅                  (by decide), Ŕ                    ]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [Finset.card_singleton, Finset.card_pair h01,
    𝖅                   , ņ               h01]
  norm_num [zpow_neg_one, zpow_two]
  rw [div_eq_mul_inv, mul_inv, add_assoc]
  ring

lemma qax_image_natCast (S : Finset ℕ) (p : ℕ) :
    OAI.LargePrimeGaps.qax (S.image 𝔾       ) p = nuNat S p := by
  unfold OAI.LargePrimeGaps.qax nuNat
  have himg : (S.image (𝔾        : ℕ → ℤ)).image (fun a : ℤ => a % (p : ℤ)) =
      (S.image (fun a : ℕ => a % p)).image (𝔾        : ℕ → ℤ) := by
    ext x
    simp only [𝒿               , exists_exists_and_eq_and]
    constructor <;> (rintro ⟨a, ha, rfl⟩; refine ⟨a, ha, ?_⟩; exact_mod_cast (Int.natCast_emod a p))
  rw [himg, 𝓋                              _ ć                 ]

lemma locG_zero_eq_qR {S : Finset ℕ} {k p : ℕ} (hS : S.card = k) (hp : 2 ≤ p) :
    locG S k p (fun _ => 0) = (OAI.LargePrimeGaps.qR (S.image 𝔾       ) p : ℂ) := by
  have hp_inv_ne : 1 - (p : ℂ)⁻¹ ≠ 0 := OAI.LargePrimeGaps.qcX hp
  have hcardZ : (S.image (𝔾        : ℕ → ℤ)).card = k := by
    rw [𝓋                              _ ć                 , hS]
  have hsumB2 : (∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p (fun _ => 0) T) = -1 := by
    simp only [OAI.LargePrimeGaps.qcD, mul_one, B2_eq_qaI_univ]
    have hZ : (∑ T ∈ OAI.LargePrimeGaps.qaI (𝒬           : Finset (Fin 2)), (-1 : ℤ) ^ T.card) = -1 :=
      OAI.LargePrimeGaps.qjJ ⟨0, 𝓉               0⟩
    exact_mod_cast hZ
  have hlocE : locE S p (fun _ => 0) = 1 - ((nuNat S p : ℝ) / (p : ℝ) : ℂ) := by
    unfold locE; rw [hsumB2]; ring
  have hlocZ : locZ p (fun _ => 0) = (1 - (p : ℂ)⁻¹)⁻¹ := by
    unfold locZ
    simp only [OAI.LargePrimeGaps.qcD, mul_one]
    rw [OAI.LargePrimeGaps.qkw B2 _ hp_inv_ne]
    have hZ : (∑ T ∈ B2, (-1 : ℤ) ^ T.card) = -1 := by decide
    rw [hZ, zpow_neg_one]
  unfold locG OAI.LargePrimeGaps.qR
  rw [hlocE, hlocZ, qax_image_natCast, hcardZ]
  push_cast
  simp only [inv_pow, div_eq_mul_inv, one_mul]

lemma globalG_zero_eq_singNat {S : Finset ℕ} {k : ℕ} (hS : S.card = k) :
    globalG S k (fun _ => 0) = (singNat S : ℂ) := by
  unfold globalG singNat
  exact ((OAI.LargePrimeGaps.qea (S.image 𝔾       )).congr_fun fun p =>
    locG_zero_eq_qR hS p.property.two_le).tprod_eq

lemma nuNat_eq_card_of_gt {S : Finset ℕ} {h p : ℕ} (hS_sub : S ⊆ 𝒱          1 h) (hp : h < p) :
    nuNat S p = S.card := by
  unfold nuNat
  have hid : S.image (fun a => a % p) = S := by
    ext x
    simp only [𝒿               ]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have ha_lt : a < p := lt_of_le_of_lt (𝓃.mp              (hS_sub ha)).2 hp
      rwa [𝓐                ha_lt]
    · intro hx
      have hx_lt : x < p := lt_of_le_of_lt (𝓃.mp              (hS_sub hx)).2 hp
      exact ⟨x, hx, 𝓐                hx_lt⟩
  rw [hid]

/-- For `p > h` and `S ∈ (Icc 1 h).powersetCard k`, `‖locG S k p z - 1‖ ≤ qM (3 * k) / p^2`. -/
lemma locG_tail_sub_one {S : Finset ℕ} {k h p : ℕ}
    (hS : S ∈ (𝒱          1 h).powersetCard k) (hp_gt : h < p) (hp2 : 2 ≤ p)
    (z : Fin 2 → ℂ) (hz : ∀ i, 0 ≤ (z i).re) :
    ‖locG S k p z - 1‖ ≤ OAI.LargePrimeGaps.qM (3 * k) / (p : ℝ) ^ 2 := by
  obtain ⟨hS_sub, hS_card⟩ := 𝓒.mp                       hS
  have hnu : nuNat S p = k := (nuNat_eq_card_of_gt hS_sub hp_gt).trans hS_card
  let sk : Finset (Fin k × Finset (Fin 2)) := (𝒬           : Finset (Fin k)) ×ˢ B2
  have hsk_card : sk.card = 3 * k := by
    rw [𝕕                  , 𝓏               , 𝓖               , B2_card, mul_comm]
  have hloc_qcb : locG S k p z = OAI.LargePrimeGaps.qcb sk
      (fun x => (-1 : ℤ) ^ x.2.card)
      (fun x => (p : ℂ)⁻¹ * OAI.LargePrimeGaps.qr p z x.2) 1 := by
    unfold locG locE locZ OAI.LargePrimeGaps.qcb
    rw [hnu]
    congr 1
    · rw [𝔧                 , one_mul]
      congr 1
      rw [𝖒                 ]
      simp only [𝓊               , 𝓏               , 𝓖               , nsmul_eq_mul]
      push_cast
      rw [𝓁             , 𝓁             ]
      refine 𝒾                rfl fun T _ => ?_
      ring
    · rw [ŕ                  ]
      simp only [𝓳                , 𝓏               , 𝓖               ]
  rw [hloc_qcb]
  have hr : (p : ℝ)⁻¹ ≤ 1 / 2 := OAI.LargePrimeGaps.qcU hp2
  have hb := OAI.LargePrimeGaps.qiN sk
    (fun x => (-1 : ℤ) ^ x.2.card)
    (fun x => (p : ℂ)⁻¹ * OAI.LargePrimeGaps.qr p z x.2)
    (by positivity : 0 ≤ (p : ℝ)⁻¹) hr
    zero_le_one (by norm_num : (1 : ℝ) ≤ 2) (by simp)
    (fun x _ => OAI.LargePrimeGaps.qdB x.2.card)
    (fun x _ => OAI.LargePrimeGaps.qby (by omega) z x.2 (fun i _ => hz i))
  rw [hsk_card] at hb
  simpa only [OAI.LargePrimeGaps.qM, 𝔬           , Nat.cast_ofNat, inv_pow, div_eq_mul_inv] using hb

/-- Pointwise exponential bound `‖locG S k p z‖ ≤ exp(9 * k * p⁻¹)` for `p ≥ 2` and `0 ≤ (z i).re`. -/
lemma locG_norm_le {S : Finset ℕ} {k p : ℕ} (hS : S.card = k) (hp2 : 2 ≤ p)
    (z : Fin 2 → ℂ) (hz : ∀ i, 0 ≤ (z i).re) :
    ‖locG S k p z‖ ≤ 𝒞        (9 * (k : ℝ) * (p : ℝ)⁻¹) := by
  have hnu : (nuNat S p : ℝ) ≤ k := by exact_mod_cast (hS ▸ nuNat_le_card S p)
  have hsum_norm : ‖∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p z T‖ ≤ 3 := by
    calc ‖∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p z T‖
        ≤ ∑ T ∈ B2, ‖(-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p z T‖ := norm_sum_le _ _
      _ ≤ ∑ _T ∈ B2, (1 : ℝ) := 𝒴                 fun T _ => by
          simpa using OAI.LargePrimeGaps.qgw (by omega) z T (fun i _ => hz i)
      _ = 3 := by simp [B2_card]
  have hE_le : ‖locE S p z‖ ≤ 𝒞        (3 * (k : ℝ) * (p : ℝ)⁻¹) := by
    unfold locE
    have hnn : 0 ≤ (nuNat S p : ℝ) / p := by positivity
    have hc_norm : ‖((nuNat S p : ℝ) / (p : ℝ) : ℂ)‖ = (nuNat S p : ℝ) / p := by
      rw [← 𝔍                 , 𝒰                , 𝒪               , abs_of_nonneg hnn]
    calc ‖1 + ((nuNat S p : ℝ) / (p : ℝ) : ℂ) * ∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p z T‖
        ≤ 1 + ((nuNat S p : ℝ) / p) * ‖∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p z T‖ := by
          simpa [norm_mul, hc_norm] using norm_add_le (1 : ℂ)
            (((nuNat S p : ℝ) / (p : ℝ) : ℂ) * ∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p z T)
      _ ≤ 1 + ((k : ℝ) / p) * 3 := by gcongr
      _ = 3 * (k : ℝ) * (p : ℝ)⁻¹ + 1 := by ring
      _ ≤ 𝒞        (3 * (k : ℝ) * (p : ℝ)⁻¹) := 𝔊                   _
  have hZ_le : ‖(locZ p z) ^ k‖ ≤ 𝒞        (6 * (k : ℝ) * (p : ℝ)⁻¹) := by
    rw [norm_pow]
    have h1 := OAI.LargePrimeGaps.qk6 hp2 B2 z (fun _ _ i _ => hz i)
    rw [B2_card] at h1
    calc ‖locZ p z‖ ^ k ≤ (𝒞        (2 * (3 : ℕ) * (p : ℝ)⁻¹)) ^ k :=
          pow_le_pow_left₀ (norm_nonneg _) h1 k
      _ = 𝒞        (6 * (k : ℝ) * (p : ℝ)⁻¹) := by
          rw [← 𝔹               ]; congr 1; push_cast; ring
  unfold locG
  rw [norm_mul]
  calc ‖locE S p z‖ * ‖locZ p z ^ k‖
      ≤ 𝒞        (3 * (k : ℝ) * (p : ℝ)⁻¹) * 𝒞        (6 * (k : ℝ) * (p : ℝ)⁻¹) :=
        mul_le_mul hE_le hZ_le (norm_nonneg _) (𝓙            _).le
    _ = 𝒞        (9 * (k : ℝ) * (p : ℝ)⁻¹) := by rw [← 𝓵           ]; congr 1; ring

/-- Lipschitz bound in `z` for `locG S k p z - locG S k p 0` at a single prime `p ≥ 2`. -/
lemma locG_sub_zero_le {S : Finset ℕ} {k p : ℕ} (hS : S.card = k) (hp2 : 2 ≤ p)
    (z : Fin 2 → ℂ) (hz : ∀ i, 0 ≤ (z i).re) :
    ‖locG S k p z - locG S k p (fun _ => 0)‖ ≤
      𝒞        (9 * (k : ℝ) * (p : ℝ)⁻¹) *
        ((3 + 12 * 𝒞        3) * (k : ℝ) * (p : ℝ)⁻¹ * 𝒜        p * ∑ i : Fin 2, ‖z i‖) := by
  let Z : ℝ := ∑ i : Fin 2, ‖z i‖
  have hZ_nn : 0 ≤ Z := 𝓗                 fun _ _ => norm_nonneg _
  have hlog_nn : 0 ≤ 𝒜        (p : ℝ) := 𝒳               (by exact_mod_cast (show 1 ≤ p by omega))
  have hnu : (nuNat S p : ℝ) ≤ k := by exact_mod_cast (hS ▸ nuNat_le_card S p)
  have hp_inv_half : (p : ℝ)⁻¹ ≤ 1 / 2 := OAI.LargePrimeGaps.qcU hp2
  have hdE : ‖locE S p z - locE S p (fun _ => 0)‖ ≤ 3 * (k : ℝ) * (p : ℝ)⁻¹ * 𝒜        p * Z := by
    have hid : locE S p z - locE S p (fun _ => 0) =
        ((nuNat S p : ℝ) / (p : ℝ) : ℂ) * ∑ T ∈ B2, (-1 : ℂ) ^ T.card * (OAI.LargePrimeGaps.qr p z T - 1) := by
      simp only [locE, OAI.LargePrimeGaps.qcD, mul_one, 𝓩                     , mul_sub]; ring
    rw [hid, norm_mul]
    have hnn : 0 ≤ (nuNat S p : ℝ) / p := by positivity
    have hcoeff : ‖((nuNat S p : ℝ) / (p : ℝ) : ℂ)‖ ≤ (k : ℝ) * (p : ℝ)⁻¹ := by
      have : ‖((nuNat S p : ℝ) / (p : ℝ) : ℂ)‖ = (nuNat S p : ℝ) / p := by
        rw [← 𝔍                 , 𝒰                , 𝒪               , abs_of_nonneg hnn]
      rw [this, div_eq_mul_inv]; gcongr
    have hsum : ‖∑ T ∈ B2, (-1 : ℂ) ^ T.card * (OAI.LargePrimeGaps.qr p z T - 1)‖ ≤ 3 * (𝒜        p * Z) := by
      calc ‖∑ T ∈ B2, (-1 : ℂ) ^ T.card * (OAI.LargePrimeGaps.qr p z T - 1)‖
          ≤ ∑ T ∈ B2, ‖(-1 : ℂ) ^ T.card * (OAI.LargePrimeGaps.qr p z T - 1)‖ := norm_sum_le _ _
        _ ≤ ∑ _T ∈ B2, 𝒜        p * Z := 𝒴                 fun T _ => by
            rw [norm_mul, show ‖(-1 : ℂ) ^ T.card‖ = 1 by simp, one_mul]
            exact (OAI.LargePrimeGaps.qgx (by omega) z T (fun i _ => hz i)).trans
              (mul_le_mul_of_nonneg_left (𝕞                                fun _ => norm_nonneg _) hlog_nn)
        _ = 3 * (𝒜        p * Z) := by simp [B2_card]
    calc ‖((nuNat S p : ℝ) / (p : ℝ) : ℂ)‖ * ‖∑ T ∈ B2, (-1 : ℂ) ^ T.card * (OAI.LargePrimeGaps.qr p z T - 1)‖
        ≤ ((k : ℝ) * (p : ℝ)⁻¹) * (3 * (𝒜        p * Z)) := mul_le_mul hcoeff hsum (norm_nonneg _) (by positivity)
      _ = 3 * (k : ℝ) * (p : ℝ)⁻¹ * 𝒜        p * Z := by ring
  have hZ1_z : ‖locZ p z‖ ≤ 𝒞        (6 * (p : ℝ)⁻¹) := by
    have h := OAI.LargePrimeGaps.qk6 hp2 B2 z (fun _ _ i _ => hz i)
    rw [B2_card] at h; exact h.trans_eq (by congr 1; push_cast; ring)
  have hZ1_0 : ‖locZ p (fun _ => 0)‖ ≤ 𝒞        (6 * (p : ℝ)⁻¹) := by
    have h := OAI.LargePrimeGaps.qk6 hp2 B2 (fun _ : Fin 2 => (0 : ℂ)) (by simp)
    rw [B2_card] at h; exact h.trans_eq (by congr 1; push_cast; ring)
  have hdZ1 : ‖locZ p z - locZ p (fun _ => 0)‖ ≤
      12 * 𝒞        3 * (p : ℝ)⁻¹ * 𝒜        p * Z := by
    have h := OAI.LargePrimeGaps.qke hp2 B2 z hz
    have h0_eq : locZ p (fun _ => 0) = ∏ T ∈ B2, (1 - (p : ℂ)⁻¹) ^ ((-1 : ℤ) ^ T.card) := by
      unfold locZ; simp [OAI.LargePrimeGaps.qcD]
    rw [B2_card] at h
    have hexp_le3 : 𝒞        (2 * (3 : ℕ) * (p : ℝ)⁻¹) ≤ 𝒞        3 :=
      𝓴.mpr               (by push_cast; linarith)
    have hstep : ‖locZ p z - locZ p (fun _ => 0)‖ ≤
        𝒞        (2 * (3 : ℕ) * (p : ℝ)⁻¹) * (4 * (3 : ℕ) * (p : ℝ)⁻¹ * 𝒜        p * Z) := by
      rw [h0_eq]; exact h
    calc ‖locZ p z - locZ p (fun _ => 0)‖
        ≤ 𝒞        3 * (4 * (3 : ℕ) * (p : ℝ)⁻¹ * 𝒜        p * Z) :=
          hstep.trans (mul_le_mul_of_nonneg_right hexp_le3 (by positivity))
      _ = 12 * 𝒞        3 * (p : ℝ)⁻¹ * 𝒜        p * Z := by push_cast; ring
  have hdZk : ‖(locZ p z) ^ k - (locZ p (fun _ => 0)) ^ k‖ ≤
      𝒞        (6 * (k : ℝ) * (p : ℝ)⁻¹) * (12 * 𝒞        3 * (k : ℝ) * (p : ℝ)⁻¹ * 𝒜        p * Z) := by
    have hpow_prod : ∀ w : ℂ, w ^ k = ∏ _i ∈ 𝒶            k, w := fun w => by simp [𝓳                ]
    rw [hpow_prod (locZ p z), hpow_prod (locZ p (fun _ => 0))]
    have hds := OAI.LargePrimeGaps.qdS (𝒶            k)
      (fun _ => locZ p z) (fun _ => locZ p (fun _ => 0))
      (fun _ => 𝒞        (6 * (p : ℝ)⁻¹))
      (fun _ => 12 * 𝒞        3 * (p : ℝ)⁻¹ * 𝒜        p * Z)
      (fun _ _ => 𝓽               (by positivity))
      (fun _ _ => hZ1_z) (fun _ _ => hZ1_0) (fun _ _ => hdZ1)
    refine hds.trans_eq ?_
    simp only [𝓳                , 𝓊               , 𝔁                , nsmul_eq_mul, ← 𝔹               ]
    congr 1 <;> ring
  have hE0_le : ‖locE S p (fun _ => 0)‖ ≤ 𝒞        (3 * (k : ℝ) * (p : ℝ)⁻¹) := by
    unfold locE
    have hnn : 0 ≤ (nuNat S p : ℝ) / p := by positivity
    have hc_norm : ‖((nuNat S p : ℝ) / (p : ℝ) : ℂ)‖ = (nuNat S p : ℝ) / p := by
      rw [← 𝔍                 , 𝒰                , 𝒪               , abs_of_nonneg hnn]
    have hsum0 : ‖∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p (fun _ => 0) T‖ ≤ 3 := by
      calc ‖∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p (fun _ => 0) T‖
          ≤ ∑ T ∈ B2, ‖(-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p (fun _ => 0) T‖ := norm_sum_le _ _
        _ = 3 := by simp [OAI.LargePrimeGaps.qcD, B2_card]
    calc ‖1 + ((nuNat S p : ℝ) / (p : ℝ) : ℂ) * ∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p (fun _ => 0) T‖
        ≤ 1 + ((nuNat S p : ℝ) / p) * 3 := by
          have h1 := norm_add_le (1 : ℂ) (((nuNat S p : ℝ) / (p : ℝ) : ℂ) * ∑ T ∈ B2, (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p (fun _ => 0) T)
          rw [norm_one, norm_mul, hc_norm] at h1
          exact h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left hsum0 hnn) 1)
      _ ≤ 1 + ((k : ℝ) / p) * 3 := by gcongr
      _ = 3 * (k : ℝ) * (p : ℝ)⁻¹ + 1 := by ring
      _ ≤ 𝒞        (3 * (k : ℝ) * (p : ℝ)⁻¹) := 𝔊                   _
  have hZk_le : ‖(locZ p z) ^ k‖ ≤ 𝒞        (6 * (k : ℝ) * (p : ℝ)⁻¹) := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hZ1_z k).trans_eq
      (by rw [← 𝔹               ]; congr 1; ring)
  have hsplitG : locG S k p z - locG S k p (fun _ => 0) =
      (locE S p z - locE S p (fun _ => 0)) * (locZ p z) ^ k +
        locE S p (fun _ => 0) * ((locZ p z) ^ k - (locZ p (fun _ => 0)) ^ k) := by
    unfold locG; ring
  rw [hsplitG]
  have hexp3_ge1 : 1 ≤ 𝒞        (3 * (k : ℝ) * (p : ℝ)⁻¹) := 𝓽               (by positivity)
  calc ‖(locE S p z - locE S p (fun _ => 0)) * (locZ p z) ^ k +
        locE S p (fun _ => 0) * ((locZ p z) ^ k - (locZ p (fun _ => 0)) ^ k)‖
      ≤ ‖locE S p z - locE S p (fun _ => 0)‖ * ‖(locZ p z) ^ k‖ +
          ‖locE S p (fun _ => 0)‖ * ‖(locZ p z) ^ k - (locZ p (fun _ => 0)) ^ k‖ := by
        simpa only [norm_mul] using norm_add_le
          ((locE S p z - locE S p (fun _ => 0)) * (locZ p z) ^ k)
          (locE S p (fun _ => 0) * ((locZ p z) ^ k - (locZ p (fun _ => 0)) ^ k))
    _ ≤ (3 * (k : ℝ) * (p : ℝ)⁻¹ * 𝒜        p * Z) * 𝒞        (6 * (k : ℝ) * (p : ℝ)⁻¹) +
          𝒞        (3 * (k : ℝ) * (p : ℝ)⁻¹) *
            (𝒞        (6 * (k : ℝ) * (p : ℝ)⁻¹) * (12 * 𝒞        3 * (k : ℝ) * (p : ℝ)⁻¹ * 𝒜        p * Z)) := by
        gcongr
    _ ≤ 𝒞        (3 * (k : ℝ) * (p : ℝ)⁻¹) *
          ((3 * (k : ℝ) * (p : ℝ)⁻¹ * 𝒜        p * Z) * 𝒞        (6 * (k : ℝ) * (p : ℝ)⁻¹)) +
          𝒞        (3 * (k : ℝ) * (p : ℝ)⁻¹) *
            (𝒞        (6 * (k : ℝ) * (p : ℝ)⁻¹) * (12 * 𝒞        3 * (k : ℝ) * (p : ℝ)⁻¹ * 𝒜        p * Z)) := by
        exact add_le_add (le_mul_of_one_le_left (by positivity) hexp3_ge1) le_rfl
    _ = 𝒞        (9 * (k : ℝ) * (p : ℝ)⁻¹) *
          ((3 + 12 * 𝒞        3) * (k : ℝ) * (p : ℝ)⁻¹ * 𝒜        p * Z) := by
        have : 𝒞        (3 * (k : ℝ) * (p : ℝ)⁻¹) * 𝒞        (6 * (k : ℝ) * (p : ℝ)⁻¹) =
            𝒞        (9 * (k : ℝ) * (p : ℝ)⁻¹) := by rw [← 𝓵           ]; congr 1; ring
        calc _ = (𝒞        (3 * (k : ℝ) * (p : ℝ)⁻¹) * 𝒞        (6 * (k : ℝ) * (p : ℝ)⁻¹)) *
              ((3 + 12 * 𝒞        3) * (k : ℝ) * (p : ℝ)⁻¹ * 𝒜        p * Z) := by ring
          _ = _ := by rw [this]

/-- Summability and tail bound of `‖locG S k p z - 1‖` for `p > h` (`h ≥ 1`). -/
lemma summable_locG_sub_one {S : Finset ℕ} {k h : ℕ} (hh : 1 ≤ h)
    (hS : S ∈ (𝒱          1 h).powersetCard k) (z : Fin 2 → ℂ) (hz : ∀ i, 0 ≤ (z i).re) :
    Summable (fun p : 𝒩          => ‖locG S k p z - 1‖) ∧
      (∑' p : {p : 𝒩          // p ∉ OAI.LargePrimeGaps.qaK h}, ‖locG S k p.val z - 1‖) ≤
        OAI.LargePrimeGaps.qM (3 * k) / (h : ℝ) := by
  have htail := OAI.LargePrimeGaps.qc7
    (fun p : {p : 𝒩          // p ∉ OAI.LargePrimeGaps.qaK h} => (p.val : ℕ))
    (fun _ _ he => Subtype.ext (Subtype.ext he)) (by omega : 0 < h)
    (fun p => by have := p.property; simpa only [OAI.LargePrimeGaps.qdD, not_le] using this)
    (fun p => ‖locG S k p.val z - 1‖)
    (OAI.LargePrimeGaps.qbp (3 * k)) (fun _ => norm_nonneg _)
    (fun p => locG_tail_sub_one hS
      (by have := p.property; simpa only [OAI.LargePrimeGaps.qdD, not_le] using this)
      p.val.property.two_le z hz)
  exact ⟨(OAI.LargePrimeGaps.qaK h).summable_compl_iff.mp htail.1, htail.2⟩

/-- Uniform upper bound and singular-series approximation for `globalG S k z` (`h ≥ 2`). -/
theorem globalG_bounds {S : Finset ℕ} {k h : ℕ} (hh2 : 2 ≤ h)
    (hS : S ∈ (𝒱          1 h).powersetCard k) (z : Fin 2 → ℂ) (hz : ∀ i, 0 ≤ (z i).re) :
    ‖globalG S k z‖ ≤ 𝒞        (9 * (k : ℝ) * OAI.LargePrimeGaps.qC h + OAI.LargePrimeGaps.qM (3 * k) / h) ∧
      ‖globalG S k z - (singNat S : ℂ)‖ ≤
        𝒞        (9 * (k : ℝ) * OAI.LargePrimeGaps.qC h) *
          ((𝒞        (9 * (k : ℝ)) * ((3 + 12 * 𝒞        3) * (k : ℝ)) * 𝒜        h *
              (∑ i : Fin 2, ‖z i‖) * OAI.LargePrimeGaps.qC h) +
            2 * (𝒞        (OAI.LargePrimeGaps.qM (3 * k) / h) - 1)) := by
  have hS_card : S.card = k := (𝓒.mp                       hS).2
  have hh1 : 1 ≤ h := by omega
  obtain ⟨hf_sum, hf_tail⟩ := summable_locG_sub_one hh1 hS z hz
  obtain ⟨hg_sum, hg_tail⟩ := summable_locG_sub_one hh1 hS (fun _ => 0) (by simp)
  constructor
  · -- Upper bound on `‖globalG S k z‖`
    unfold globalG
    rw [OAI.LargePrimeGaps.qfV (OAI.LargePrimeGaps.qaK h) hf_sum, norm_mul]
    have hpref : ‖∏ p ∈ OAI.LargePrimeGaps.qaK h, locG S k p z‖ ≤
        𝒞        (9 * (k : ℝ) * OAI.LargePrimeGaps.qC h) := by
      rw [norm_prod]
      calc ∏ p ∈ OAI.LargePrimeGaps.qaK h, ‖locG S k p z‖
          ≤ ∏ p ∈ OAI.LargePrimeGaps.qaK h, 𝒞        (9 * (k : ℝ) * (p : ℝ)⁻¹) :=
            𝓈                   (fun _ _ => norm_nonneg _) fun p _ => locG_norm_le hS_card p.property.two_le z hz
        _ = 𝒞        (9 * (k : ℝ) * OAI.LargePrimeGaps.qC h) := by
            rw [← 𝕣           ]; congr 1; simp [OAI.LargePrimeGaps.qC, 𝓁             ]
    have hcompl : ‖∏' p : {p : 𝒩          // p ∉ OAI.LargePrimeGaps.qaK h}, locG S k p.val z‖ ≤
        𝒞        (OAI.LargePrimeGaps.qM (3 * k) / h) := by
      have ht := OAI.LargePrimeGaps.qeF (hf_sum.subtype (fun p => p ∉ OAI.LargePrimeGaps.qaK h))
      have htri := norm_le_norm_sub_add (∏' p : {p : 𝒩          // p ∉ OAI.LargePrimeGaps.qaK h}, locG S k p.val z) 1
      rw [norm_one] at htri
      have hexp := 𝓴.mpr               hf_tail
      linarith
    exact (mul_le_mul hpref hcompl (norm_nonneg _) (𝓙            _).le).trans_eq (𝓵            _ _).symm
  · -- Difference bound `‖globalG S k z - singNat S‖`
    rw [← globalG_zero_eq_singNat hS_card]
    unfold globalG
    let b : 𝒩          → ℝ := fun p => 𝒞        (9 * (k : ℝ) * (p : ℝ)⁻¹)
    let Z : ℝ := ∑ i : Fin 2, ‖z i‖
    have hZ_nn : 0 ≤ Z := 𝓗                 fun _ _ => norm_nonneg _
    let e : 𝒩          → ℝ := fun p =>
      𝒞        (9 * (k : ℝ)) * ((3 + 12 * 𝒞        3) * (k : ℝ)) * 𝒜        h * Z * (p : ℝ)⁻¹
    have hkg := OAI.LargePrimeGaps.qkg (OAI.LargePrimeGaps.qaK h) hf_sum hg_sum b e
      (fun p _ => 𝓽               (by positivity))
      (fun p _ => locG_norm_le hS_card p.property.two_le z hz)
      (fun p _ => locG_norm_le hS_card p.property.two_le (fun _ => 0) (by simp))
      (fun p hp => by
        have hp_le_h : (p.val : ℕ) ≤ h := (OAI.LargePrimeGaps.qdD h p).mp hp
        have hp0 : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
        have hlog_le : 𝒜        (p.val : ℝ) ≤ 𝒜        h := 𝒽               hp0 (by exact_mod_cast hp_le_h)
        have hp_inv_le1 : (p.val : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast p.property.one_le)
        have hexp_le : 𝒞        (9 * (k : ℝ) * (p.val : ℝ)⁻¹) ≤ 𝒞        (9 * (k : ℝ)) :=
          𝓴.mpr               (mul_le_of_le_one_right (by positivity) hp_inv_le1)
        have h1 := locG_sub_zero_le hS_card p.property.two_le z hz
        calc ‖locG S k p z - locG S k p (fun _ => 0)‖
            ≤ 𝒞        (9 * (k : ℝ)) * ((3 + 12 * 𝒞        3) * (k : ℝ) * (p.val : ℝ)⁻¹ * 𝒜        h * Z) := by
              refine h1.trans (mul_le_mul hexp_le ?_ (by positivity) (𝓙            _).le)
              gcongr
          _ = e p := by dsimp [e]; ring)
    have hb_prod : (∏ p ∈ OAI.LargePrimeGaps.qaK h, b p) = 𝒞        (9 * (k : ℝ) * OAI.LargePrimeGaps.qC h) := by
      dsimp [b, OAI.LargePrimeGaps.qC]; rw [← 𝕣           , 𝓁             ]
    have he_sum : (∑ p ∈ OAI.LargePrimeGaps.qaK h, e p) =
        𝒞        (9 * (k : ℝ)) * ((3 + 12 * 𝒞        3) * (k : ℝ)) * 𝒜        h * Z * OAI.LargePrimeGaps.qC h := by
      simp only [e, OAI.LargePrimeGaps.qC, 𝓁             ]
    rw [hb_prod, he_sum] at hkg
    calc _ ≤ 𝒞        (9 * (k : ℝ) * OAI.LargePrimeGaps.qC h) *
            ((𝒞        (9 * (k : ℝ)) * ((3 + 12 * 𝒞        3) * (k : ℝ)) * 𝒜        h * Z * OAI.LargePrimeGaps.qC h) +
              (𝒞        (OAI.LargePrimeGaps.qM (3 * k) / h) - 1) +
              (𝒞        (OAI.LargePrimeGaps.qM (3 * k) / h) - 1)) := by
          refine hkg.trans ?_; gcongr
      _ = _ := by dsimp [Z]; ring

/-- 2-variable squarefree Dirichlet series term at `(d₁, d₂) : ℕ × ℕ`. -/
noncomputable def sqfreePairTerm (S : Finset ℕ) (z : Fin 2 → ℂ) (d : ℕ × ℕ) : ℂ :=
  if Squarefree d.1 ∧ Squarefree d.2 then
    (μ d.1 : ℂ) * (μ d.2 : ℂ) * (nuProd S (Nat.lcm d.1 d.2) : ℂ) / (Nat.lcm d.1 d.2 : ℂ) *
      (d.1 : ℂ) ^ (-z 0) * (d.2 : ℂ) ^ (-z 1)
  else 0

/-- Exact Euler product factorization of `∑' d : ℕ × ℕ, sqfreePairTerm S z d` on `Re(z_i) ≥ ε > 0`. -/
theorem sqfree_pair_euler_eq {S : Finset ℕ} {k h : ℕ} (hh1 : 1 ≤ h)
    (hS : S ∈ (𝒱          1 h).powersetCard k) {z : Fin 2 → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hz : ∀ i : Fin 2, ε ≤ (z i).re) :
    Summable (fun d : ℕ × ℕ => ‖sqfreePairTerm S z d‖) ∧
      (∑' d : ℕ × ℕ, sqfreePairTerm S z d) =
        globalG S k z * (riemannZeta (1 + z 0 + z 1) / (riemannZeta (1 + z 0) * riemannZeta (1 + z 1))) ^ k := by
  classical
  have hS_card : S.card = k := (𝓒.mp                       hS).2
  have hz_nn : ∀ i : Fin 2, 0 ≤ (z i).re := fun i => hε.le.trans (hz i)
  let Ac : ℕ → Finset (Finset (Fin 2)) := fun _ => B2
  let wS : (p : 𝒩         ) → {T // T ∈ Ac p} → ℂ := fun p T =>
    ((nuNat S p : ℝ) / (p : ℝ) : ℂ) * ((-1 : ℂ) ^ T.val.card * OAI.LargePrimeGaps.qr p z T.val)
  -- 1. Summability of `qaT wS`
  have hwS_bound : ∀ p : 𝒩         , OAI.LargePrimeGaps.qaT wS p ≤ (3 * (k : ℝ)) / (p : ℝ) ^ (1 + ε) := by
    intro p
    have hp0 : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    have hnu : (nuNat S p : ℝ) ≤ k := by exact_mod_cast (hS_card ▸ nuNat_le_card S p)
    have hpt : ∀ T : {T // T ∈ Ac p}, ‖wS p T‖ ≤ (k : ℝ) / (p : ℝ) ^ (1 + ε) := by
      intro T
      change ‖((nuNat S p.val : ℝ) / (p.val : ℝ) : ℂ) * ((-1 : ℂ) ^ T.val.card * OAI.LargePrimeGaps.qr p.val z T.val)‖ ≤ _
      rw [norm_mul, norm_mul, ← 𝔍                 , 𝒰                , 𝒪               ,
        abs_of_nonneg (by positivity)]
      have h1 : ‖(-1 : ℂ) ^ T.val.card‖ = 1 := by simp
      rw [h1, one_mul]
      have hqr := OAI.LargePrimeGaps.qiO p.property.one_le z T.val (B2_nonempty_mem T.val T.property)
        hε.le (fun i _ => hz i)
      calc ((nuNat S p : ℝ) / p.val) * ‖OAI.LargePrimeGaps.qr p z T.val‖
          ≤ ((k : ℝ) / p.val) * (p.val : ℝ) ^ (-ε) :=
            mul_le_mul (div_le_div_of_nonneg_right hnu hp0.le) hqr (norm_nonneg _) (by positivity)
        _ = (k : ℝ) / (p.val : ℝ) ^ (1 + ε) := by
            rw [𝔵             hp0.le, 𝓔             hp0, 𝔴            ]; field_simp
    calc OAI.LargePrimeGaps.qaT wS p
        ≤ ∑ _T : {T // T ∈ Ac p}, (k : ℝ) / (p : ℝ) ^ (1 + ε) := 𝒴                 fun T _ => hpt T
      _ = (3 * (k : ℝ)) / (p : ℝ) ^ (1 + ε) := by
          simp only [𝓊               , 𝓏               , 𝖛               , Ac, B2_card, nsmul_eq_mul]
          push_cast; ring
  have hsum_qaT : Summable (OAI.LargePrimeGaps.qaT wS) := by
    have hs := (𝕪.mpr                              (by linarith : 1 < 1 + ε)).comp_injective
      (fun p q : 𝒩          => Subtype.ext)
    have hs' : Summable (fun p : 𝒩          => (3 * (k : ℝ)) / (p : ℝ) ^ (1 + ε)) := by
      simpa only [𝕘                , mul_one_div] using hs.mul_left (3 * (k : ℝ))
    exact hs'.of_nonneg_of_le (OAI.LargePrimeGaps.qbw wS) hwS_bound
  -- 2. `HasProd` of `locE S p z` equals `∑' c, qaS wS c` AND `globalG S k z * (qb4 B2 z) ^ k`
  have hHasProd_E1 : HasProd (fun p : 𝒩          => locE S p z)
      (∑' c : OAI.LargePrimeGaps.q4 (fun p : 𝒩          => {T // T ∈ Ac p}), OAI.LargePrimeGaps.qaS wS c) := by
    refine (OAI.LargePrimeGaps.qlx wS hsum_qaT).congr_fun fun p => ?_
    unfold locE
    dsimp only [wS, Ac]
    rw [← 𝓁             , Ő                   B2 (fun T => (-1 : ℂ) ^ T.card * OAI.LargePrimeGaps.qr p.val z T)]
  have hHasProd_G : HasProd (fun p : 𝒩          => locG S k p z) (globalG S k z) :=
    (OAI.LargePrimeGaps.qa2 (summable_locG_sub_one hh1 hS z hz_nn).1).hasProd
  have hHasProd_Z : HasProd (fun p : 𝒩          =>
      (∏ T ∈ B2, (1 - (p : ℂ)⁻¹ * OAI.LargePrimeGaps.qr p z T) ^ (-((-1 : ℤ) ^ T.card))) ^ k)
      ((OAI.LargePrimeGaps.qb4 B2 z) ^ k) :=
    (OAI.LargePrimeGaps.qjM B2 z B2_nonempty_mem (fun i => hε.trans_le (hz i))).pow k
  have hHasProd_E2 : HasProd (fun p : 𝒩          => locE S p z)
      (globalG S k z * (OAI.LargePrimeGaps.qb4 B2 z) ^ k) := by
    refine (hHasProd_G.mul hHasProd_Z).congr_fun fun p => ?_
    unfold locG locZ
    rw [mul_assoc, ← mul_pow]
    have hcancel : (∏ T ∈ B2, (1 - (p : ℂ)⁻¹ * OAI.LargePrimeGaps.qr p z T) ^ ((-1 : ℤ) ^ T.card)) *
        (∏ T ∈ B2, (1 - (p : ℂ)⁻¹ * OAI.LargePrimeGaps.qr p z T) ^ (-((-1 : ℤ) ^ T.card))) = 1 := by
      rw [← 𝔑                      ]
      refine ś                  fun T _ => ?_
      rw [← zpow_add₀ (OAI.LargePrimeGaps.qji p.property.two_le z T (fun i _ => hz_nn i)),
        add_neg_cancel, zpow_zero]
    rw [hcancel, one_pow, mul_one]
  have htsum_c_eq : (∑' c : OAI.LargePrimeGaps.q4 (fun p : 𝒩          => {T // T ∈ Ac p}), OAI.LargePrimeGaps.qaS wS c) =
      globalG S k z * (riemannZeta (1 + z 0 + z 1) / (riemannZeta (1 + z 0) * riemannZeta (1 + z 1))) ^ k := by
    rw [hHasProd_E1.unique hHasProd_E2, qb4_B2_eq]
  -- 3. Bijection `e : q4 ... ≃ S_set`
  let S_set : Set (ℕ × ℕ) := {d | Squarefree d.1 ∧ Squarefree d.2}
  let e1 := OAI.LargePrimeGaps.qdI Ac (fun _ => B2_nonempty_mem)
  let e2 : OAI.LargePrimeGaps.qB Ac ≃ S_set :=
    { toFun := fun d => ⟨(d.val 0, d.val 1), ⟨d.property.1 0, d.property.1 1⟩⟩
      invFun := fun x => ⟨![x.val.1, x.val.2], ⟨fun i => by fin_cases i <;> simp [x.property.1, x.property.2],
        fun p hne => by
          dsimp [Ac]; rw [B2_eq_qaI_univ, OAI.LargePrimeGaps.qey]
          exact ⟨hne, 𝕙                  _⟩⟩⟩
      left_inv := fun d => Subtype.ext (funext fun i => by fin_cases i <;> rfl)
      right_inv := fun x => Subtype.ext rfl }
  let e := e1.trans e2
  -- Show `qaS wS c = sqfreePairTerm S z (e c).val` for every `c`
  have hterm_eq : ∀ c : OAI.LargePrimeGaps.q4 (fun p : 𝒩          => {T // T ∈ Ac p}),
      OAI.LargePrimeGaps.qaS wS c = sqfreePairTerm S z (e c).val := by
    intro c
    let d₀ := OAI.LargePrimeGaps.qag c 0
    let d₁ := OAI.LargePrimeGaps.qag c 1
    have hd₀_sq : Squarefree d₀ := OAI.LargePrimeGaps.qc0 c 0
    have hd₁_sq : Squarefree d₁ := OAI.LargePrimeGaps.qc0 c 1
    have he_val : (e c).val = (d₀, d₁) := rfl
    -- Show `Nat.lcm d₀ d₁ = ∏ p ∈ c.1, (p.val : ℕ)` and `Squarefree (Nat.lcm d₀ d₁)`
    let P : ℕ := ∏ p ∈ c.1, (p.val : ℕ)
    have hP_sq : Squarefree P := by
      apply 𝔷                                           
      · intro p _ q _ hpq
        exact 𝕸.mp                          ((𝔯                  p.property q.property).mpr
          fun he => hpq (Subtype.ext he))
      · intro p _; exact p.property.prime.squarefree
    have hd₀_dvd : d₀ ∣ P := by
      rw [← 𝓌                                   hd₀_sq, ← 𝓌                                   hP_sq]
      apply 𝔢                             
      intro q hq
      obtain ⟨hqP, hdvd0, _⟩ := 𝓧.mp                    hq
      rw [𝓧                   ]
      refine ⟨hqP, ?_, hP_sq.ne_zero⟩
      let qp : 𝒩          := ⟨q, hqP⟩
      have hi0 : (0 : Fin 2) ∈ OAI.LargePrimeGaps.qai c qp := (OAI.LargePrimeGaps.qe4 c qp 0).mp hdvd0
      have hmem : qp ∈ c.1 := by by_contra hnot; simp [OAI.LargePrimeGaps.qdu c hnot] at hi0
      exact 𝓻                      _ hmem
    have hd₁_dvd : d₁ ∣ P := by
      rw [← 𝓌                                   hd₁_sq, ← 𝓌                                   hP_sq]
      apply 𝔢                             
      intro q hq
      obtain ⟨hqP, hdvd1, _⟩ := 𝓧.mp                    hq
      rw [𝓧                   ]
      refine ⟨hqP, ?_, hP_sq.ne_zero⟩
      let qp : 𝒩          := ⟨q, hqP⟩
      have hi1 : (1 : Fin 2) ∈ OAI.LargePrimeGaps.qai c qp := (OAI.LargePrimeGaps.qe4 c qp 1).mp hdvd1
      have hmem : qp ∈ c.1 := by by_contra hnot; simp [OAI.LargePrimeGaps.qdu c hnot] at hi1
      exact 𝓻                      _ hmem
    have hlcm_dvd_P : Nat.lcm d₀ d₁ ∣ P := Ĥ           hd₀_dvd hd₁_dvd
    have hlcm_sq : Squarefree (Nat.lcm d₀ d₁) := hP_sq.squarefree_of_dvd hlcm_dvd_P
    have hlcm_eq_P : Nat.lcm d₀ d₁ = P := by
      apply (𝕤                      hlcm_sq hP_sq).mpr
      intro q hq
      let qp : 𝒩          := ⟨q, hq⟩
      have hq_P : q ∣ P ↔ qp ∈ c.1 := by
        rw [hq.prime.dvd_finsetProd_iff]
        constructor
        · rintro ⟨p, hp_mem, hpq⟩
          have heq : qp = p := Subtype.ext ((𝔱                          hq p.property).mp hpq)
          rwa [heq]
        · intro hmem; exact ⟨qp, hmem, dvd_refl q⟩
      have hq_lcm : q ∣ Nat.lcm d₀ d₁ ↔ qp ∈ c.1 := by
        constructor
        · intro hdvd
          rcases hq.dvd_mul.mp (dvd_trans hdvd (𝕶               d₀ d₁)) with h0 | h1
          · have hi0 : (0 : Fin 2) ∈ OAI.LargePrimeGaps.qai c qp := (OAI.LargePrimeGaps.qe4 c qp 0).mp h0
            by_contra hnot; simp [OAI.LargePrimeGaps.qdu c hnot] at hi0
          · have hi1 : (1 : Fin 2) ∈ OAI.LargePrimeGaps.qai c qp := (OAI.LargePrimeGaps.qe4 c qp 1).mp h1
            by_contra hnot; simp [OAI.LargePrimeGaps.qdu c hnot] at hi1
        · intro hmem
          obtain ⟨i, hi⟩ := B2_nonempty_mem _ (c.2 ⟨qp, hmem⟩).property
          have hi' : i ∈ OAI.LargePrimeGaps.qai c qp := by rwa [OAI.LargePrimeGaps.qbc c hmem]
          have hd_i : q ∣ OAI.LargePrimeGaps.qag c i := (OAI.LargePrimeGaps.qe4 c qp i).mpr hi'
          fin_cases i
          · exact dvd_trans hd_i (𝕭                d₀ d₁)
          · exact dvd_trans hd_i (č                 d₀ d₁)
      rw [hq_lcm, hq_P]
    let valP : 𝒩          → ℕ := fun p => (p : ℕ)
    have hvalP_inj : 𝒷                  valP := fun _ _ h => Subtype.ext h
    have hpf_eq : (Nat.lcm d₀ d₁).primeFactors = c.1.image valP := by
      rw [hlcm_eq_P]
      ext q
      simp only [𝓧                   , hP_sq.ne_zero, ne_eq, not_false_eq_true, and_true, 𝒿               , valP]
      constructor
      · rintro ⟨hqP, hdvd⟩
        rw [hqP.prime.dvd_finsetProd_iff] at hdvd
        obtain ⟨p, hp_mem, hpq⟩ := hdvd
        exact ⟨p, hp_mem, ((𝔱                          hqP p.property).mp hpq).symm⟩
      · rintro ⟨p, hp_mem, rfl⟩
        exact ⟨p.property, 𝓻                      _ hp_mem⟩
    have hnuProd_eq : (nuProd S (Nat.lcm d₀ d₁) : ℂ) = ∏ p ∈ c.1, (nuNat S p.val : ℂ) := by
      unfold nuProd
      rw [hpf_eq, ř                 (fun p _ q _ h => hvalP_inj h), 𝔐            ]
    have hlcm_cast : (Nat.lcm d₀ d₁ : ℂ) = ∏ p ∈ c.1, (p.val : ℂ) := by
      rw [hlcm_eq_P, 𝔐            ]
    have hmu_eq : (μ d₀ : ℂ) * (μ d₁ : ℂ) = ∏ p ∈ c.1, (-1 : ℂ) ^ (OAI.LargePrimeGaps.qai c p).card := by
      have hZ := OAI.LargePrimeGaps.qiq c
      rw [Fin.prod_univ_two] at hZ
      dsimp [d₀, d₁]
      exact_mod_cast hZ
    have hcpow_eq : (d₀ : ℂ) ^ (-z 0) * (d₁ : ℂ) ^ (-z 1) =
        ∏ p ∈ c.1, OAI.LargePrimeGaps.qr p.val z (OAI.LargePrimeGaps.qai c p) := by
      have hd0_ne : (d₀ : ℂ) ≠ 0 := 𝓥.mpr                hd₀_sq.ne_zero
      have hd1_ne : (d₁ : ℂ) ≠ 0 := 𝓥.mpr                hd₁_sq.ne_zero
      rw [OAI.LargePrimeGaps.qlX c z, Fin.sum_univ_two, neg_add, 𝓘              ,
        𝓇                           hd0_ne, 𝓇                           hd1_ne,
        ← 𝓸                  , ← 𝓸                  ]
      congr 1 <;> (congr 1; ring)
    -- Assemble `qaS wS c`
    rw [he_val]
    unfold sqfreePairTerm
    rw [if_pos ⟨hd₀_sq, hd₁_sq⟩]
    have hlcm_ne : (Nat.lcm d₀ d₁ : ℂ) ≠ 0 := 𝓥.mpr                hlcm_sq.ne_zero
    have hdiv_prod : ((nuProd S (Nat.lcm d₀ d₁) : ℂ) / (Nat.lcm d₀ d₁ : ℂ)) =
        ∏ p ∈ c.1, ((nuNat S p.val : ℝ) / (p.val : ℝ) : ℂ) := by
      rw [hnuProd_eq, hlcm_cast, ← Ŝ                      ]
      refine 𝔀                 rfl fun p _ => ?_
      push_cast; rfl
    have hrhs : (μ d₀ : ℂ) * (μ d₁ : ℂ) * (nuProd S (Nat.lcm d₀ d₁) : ℂ) / (Nat.lcm d₀ d₁ : ℂ) *
        (d₀ : ℂ) ^ (-z 0) * (d₁ : ℂ) ^ (-z 1) =
        ((nuProd S (Nat.lcm d₀ d₁) : ℂ) / (Nat.lcm d₀ d₁ : ℂ)) *
          ((μ d₀ : ℂ) * (μ d₁ : ℂ)) * ((d₀ : ℂ) ^ (-z 0) * (d₁ : ℂ) ^ (-z 1)) := by ring
    rw [hrhs, hdiv_prod, hmu_eq, hcpow_eq, ← 𝔑                      , ← 𝔑                      ]
    unfold OAI.LargePrimeGaps.qaS wS
    rw [← 𝕐                    c.1]
    refine 𝔀                 rfl fun p _ => ?_
    rw [← OAI.LargePrimeGaps.qbc c p.property]
    ring
  -- 4. Transport summability and `tsum` from `q4` to `ℕ × ℕ`!
  have hsum_c_norm : Summable (fun c => ‖OAI.LargePrimeGaps.qaS wS c‖) :=
    OAI.LargePrimeGaps.qcZ wS hsum_qaT
  have hsum_sub_norm : Summable (fun x : S_set => ‖sqfreePairTerm S z x.val‖) := by
    rw [← e.summable_iff]
    exact hsum_c_norm.congr fun c => congrArg norm (hterm_eq c)
  have hsum_all_norm : Summable (fun d : ℕ × ℕ => ‖sqfreePairTerm S z d‖) := by
    refine summable_of_sum_le (c := ∑' x : S_set, ‖sqfreePairTerm S z x.val‖)
      (fun _ => norm_nonneg _) fun F_fin => ?_
    have hfilt : ∑ d ∈ F_fin, ‖sqfreePairTerm S z d‖ =
        ∑ d ∈ F_fin.filter (fun d => d ∈ S_set), ‖sqfreePairTerm S z d‖ := by
      rw [𝓿                ]
      refine 𝒾                rfl fun d _ => ?_
      by_cases hd : d ∈ S_set
      · simp [hd]
      · simp only [hd, ↓reduceIte]
        dsimp [S_set] at hd
        simp [sqfreePairTerm, hd]
    rw [hfilt]
    have hsub_sum : ∑ d ∈ F_fin.filter (fun d => d ∈ S_set), ‖sqfreePairTerm S z d‖ =
        ∑ x ∈ F_fin.subtype (fun d => d ∈ S_set), ‖sqfreePairTerm S z x.val‖ := by
      refine ő              (fun d hd => (⟨d, (𝒢.mp                 hd).2⟩ : S_set)) ?_ ?_ ?_ ?_
      · intro d hd; exact 𝔩.mpr                  (𝒢.mp                 hd).1
      · intro d₁ _ d₂ _ h; exact congrArg Subtype.val h
      · intro x hx; exact ⟨x.val, 𝒢.mpr                 ⟨𝔩.mp                  hx, x.property⟩, Subtype.ext rfl⟩
      · intro _ _; rfl
    rw [hsub_sum]
    exact hsum_sub_norm.sum_le_tsum _ (fun _ _ => norm_nonneg _)
  refine ⟨hsum_all_norm, ?_⟩
  have hind_eq : S_set.indicator (sqfreePairTerm S z) = sqfreePairTerm S z := by
    ext d
    by_cases hd : d ∈ S_set
    · exact 𝔅                    hd _
    · rw [Set.indicator_of_notMem hd]
      dsimp [S_set] at hd
      simp [sqfreePairTerm, hd]
  rw [← hind_eq, ← tsum_subtype S_set (sqfreePairTerm S z),
    ← e.tsum_eq (fun x : S_set => sqfreePairTerm S z x.val)]
  have hcongr_c : (∑' c, sqfreePairTerm S z (e c).val) = ∑' c, OAI.LargePrimeGaps.qaS wS c :=
    tsum_congr fun c => (hterm_eq c).symm
  rw [hcongr_c, htsum_c_eq]

end GPYH1

namespace GPYH1

open Filter Finset Real MeasureTheory Set Asymptotics
open scoped Topology BigOperators ArithmeticFunction.Moebius

lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [𝔒                                  ]
  intro p hp hpp
  have ha_pp : ¬ p * p ∣ a := 𝔒.mp                                   ha p hp
  have hb_pp : ¬ p * p ∣ b := 𝔒.mp                                   hb p hp
  by_cases hpa : p ∣ a
  · by_cases hpb : p ∣ b
    · obtain ⟨qa, rfl⟩ := hpa
      obtain ⟨qb, rfl⟩ := hpb
      have hqa : ¬ p ∣ qa := fun ⟨c, hc⟩ => ha_pp ⟨c, by rw [hc]; ring⟩
      have hqb : ¬ p ∣ qb := fun ⟨c, hc⟩ => hb_pp ⟨c, by rw [hc]; ring⟩
      have hg : p ∣ Nat.gcd (p * qa) (p * qb) :=
        Nat.dvd_gcd ⟨qa, rfl⟩ ⟨qb, rfl⟩
      obtain ⟨qg, hqg⟩ := hg
      obtain ⟨ql, hql⟩ := hpp
      have hprod := Ě               (p * qa) (p * qb)
      rw [hqg, hql] at hprod
      have heq : (p * p) * (p * (qg * ql)) = (p * p) * (qa * qb) := by
        calc (p * p) * (p * (qg * ql)) = (p * qg) * (p * p * ql) := by ring
          _ = (p * qa) * (p * qb) := hprod
          _ = (p * p) * (qa * qb) := by ring
      have hcancel := 𝔳                         (mul_pos hp.pos hp.pos) heq
      rcases hp.dvd_mul.mp ⟨qg * ql, hcancel.symm⟩ with h1 | h2
      · exact hqa h1
      · exact hqb h2
    · have hcop : 𝔙           p b := hp.coprime_iff_not_dvd.mpr hpb
      have hcop2 : 𝔙           (p * p) b := hcop.mul_left hcop
      have hdvd : p * p ∣ b * a := by
        rw [mul_comm b a]
        exact dvd_trans hpp (𝕶               a b)
      exact ha_pp (hcop2.dvd_of_dvd_mul_left hdvd)
  · have hcop : 𝔙           p a := hp.coprime_iff_not_dvd.mpr hpa
    have hcop2 : 𝔙           (p * p) a := hcop.mul_left hcop
    have hdvd : p * p ∣ a * b := dvd_trans hpp (𝕶               a b)
    exact hb_pp (hcop2.dvd_of_dvd_mul_left hdvd)

noncomputable def truncTerm (R : ℝ) (m d : ℕ) : ℝ :=
  (μ d : ℝ) * (𝒜        (R / d)) ^ m / (m.factorial : ℝ)

noncomputable def TS (S : Finset ℕ) (R : ℝ) (m : ℕ) : ℝ :=
  ∑ d₁ ∈ 𝒱          1 ⌊R⌋₊, ∑ d₂ ∈ 𝒱          1 ⌊R⌋₊,
    if Squarefree d₁ ∧ Squarefree d₂ then
      truncTerm R m d₁ * truncTerm R m d₂ * (nuProd S (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)
    else 0

lemma abs_truncTerm_le {R : ℝ} (hR : 1 ≤ R) (m : ℕ) {d : ℕ} (hd : d ∈ 𝒱          1 ⌊R⌋₊) :
    |truncTerm R m d| ≤ (𝒜        R) ^ m := by
  obtain ⟨hd1, hdR⟩ := 𝓃.mp              hd
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hd_leR : (d : ℝ) ≤ R := (𝓭                (by linarith)).mp hdR
  have hdiv_ge1 : 1 ≤ R / d := (one_le_div hd_pos).mpr hd_leR
  have hdiv_leR : R / d ≤ R := div_le_self (by linarith) hd_ge1
  have hlog_nn : 0 ≤ 𝒜        (R / d) := 𝒳               hdiv_ge1
  have hlog_le : 𝒜        (R / d) ≤ 𝒜        R := 𝒽               (by positivity) hdiv_leR
  have hmu_le : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ĕ                                     (n := d)
  have hfac_ge1 : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  have hlogR_nn : 0 ≤ 𝒜        R := 𝒳               hR
  unfold truncTerm
  rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hlog_nn m), abs_of_pos (by positivity : (0 : ℝ) < m.factorial)]
  calc |(μ d : ℝ)| * 𝒜        (R / d) ^ m / m.factorial
      ≤ 1 * (𝒜        R) ^ m / 1 := by
        refine div_le_div₀ (mul_nonneg zero_le_one (pow_nonneg hlogR_nn m)) ?_ zero_lt_one hfac_ge1
        exact mul_le_mul hmu_le (pow_le_pow_left₀ hlog_nn hlog_le m) (pow_nonneg hlog_nn m) zero_le_one
    _ = (𝒜        R) ^ m := by ring

lemma sum_w_approx_TS {k : ℕ} (hk : 0 < k) {S : Finset ℕ} (hS : S.card = k)
    (N : ℕ) {R : ℝ} (hR : 2 ≤ R) (m : ℕ) :
    |(∑ n ∈ 𝒻          N (2 * N),
        ((∑ d ∈ (𝒱          1 ⌊R⌋₊).filter (fun d => d ∣ ∏ a ∈ S, (n + a)),
            (μ d : ℝ) * (𝒜        (R / d)) ^ m) / (m.factorial : ℝ)) ^ 2) -
      (N : ℝ) * TS S R m| ≤
      2 * (k ^ (k ^ 4) : ℝ) * R ^ (5 / 2 : ℝ) * (𝒜        R) ^ (2 * m) := by
  classical
  let I_R := 𝒱          1 ⌊R⌋₊
  let P : ℕ → ℕ := fun n => ∏ a ∈ S, (n + a)
  have hR1 : 1 ≤ R := by linarith
  have hlogR_nn : 0 ≤ 𝒜        R := 𝒳               hR1
  have hterm_sq : ∀ n : ℕ,
      ((∑ d ∈ I_R.filter (fun d => d ∣ P n), (μ d : ℝ) * (𝒜        (R / d)) ^ m) / (m.factorial : ℝ)) ^ 2 =
      ∑ d₁ ∈ I_R, ∑ d₂ ∈ I_R,
        if Squarefree d₁ ∧ Squarefree d₂ then
          truncTerm R m d₁ * truncTerm R m d₂ * (if Nat.lcm d₁ d₂ ∣ P n then (1 : ℝ) else 0)
        else 0 := by
    intro n
    have hdiv : (∑ d ∈ I_R.filter (fun d => d ∣ P n), (μ d : ℝ) * (𝒜        (R / d)) ^ m) / (m.factorial : ℝ) =
        ∑ d ∈ I_R, if d ∣ P n then truncTerm R m d else 0 := by
      rw [𝕴             , 𝓿                ]
      rfl
    rw [hdiv, sq, Ň                 ]
    refine 𝒾                rfl fun d₁ _ => 𝒾                rfl fun d₂ _ => ?_
    by_cases hsq : Squarefree d₁ ∧ Squarefree d₂
    · rw [if_pos hsq]
      by_cases hd1 : d₁ ∣ P n <;> by_cases hd2 : d₂ ∣ P n
      · have hlcm : Nat.lcm d₁ d₂ ∣ P n := Ĥ           hd1 hd2
        simp [hd1, hd2, hlcm]
      · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ P n := fun h => hd2 (dvd_trans (č                 d₁ d₂) h)
        simp [hd1, hd2, hlcm]
      · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ P n := fun h => hd1 (dvd_trans (𝕭                d₁ d₂) h)
        simp [hd1, hd2, hlcm]
      · have hlcm : ¬ Nat.lcm d₁ d₂ ∣ P n := fun h => hd1 (dvd_trans (𝕭                d₁ d₂) h)
        simp [hd1, hd2, hlcm]
    · rw [if_neg hsq]
      by_cases hsq1 : Squarefree d₁
      · have hsq2 : ¬ Squarefree d₂ := fun h2 => hsq ⟨hsq1, h2⟩
        have h0 : truncTerm R m d₂ = 0 := by
          unfold truncTerm; rw [𝔔                                                    hsq2]; simp
        simp [h0]
      · have h0 : truncTerm R m d₁ = 0 := by
          unfold truncTerm; rw [𝔔                                                    hsq1]; simp
        simp [h0]
  have hsum_n : (∑ n ∈ 𝒻          N (2 * N),
      ((∑ d ∈ I_R.filter (fun d => d ∣ P n), (μ d : ℝ) * (𝒜        (R / d)) ^ m) / (m.factorial : ℝ)) ^ 2) =
      ∑ d₁ ∈ I_R, ∑ d₂ ∈ I_R,
        if Squarefree d₁ ∧ Squarefree d₂ then
          truncTerm R m d₁ * truncTerm R m d₂ *
            (((𝒻          N (2 * N)).filter (fun n => Nat.lcm d₁ d₂ ∣ P n)).card : ℝ)
        else 0 := by
    simp_rw [hterm_sq]
    rw [𝕩              ]
    refine 𝒾                rfl fun d₁ _ => ?_
    rw [𝕩              ]
    refine 𝒾                rfl fun d₂ _ => ?_
    by_cases hsq : Squarefree d₁ ∧ Squarefree d₂
    · simp only [if_pos hsq, ← 𝓁             , Ă               ]
    · simp [hsq]
  change |(∑ n ∈ 𝒻          N (2 * N),
      ((∑ d ∈ I_R.filter (fun d => d ∣ P n), (μ d : ℝ) * (𝒜        (R / d)) ^ m) / (m.factorial : ℝ)) ^ 2) -
      (N : ℝ) * TS S R m| ≤ _
  rw [hsum_n]
  unfold TS
  let diff_term : ℕ → ℕ → ℝ := fun d₁ d₂ =>
    (if Squarefree d₁ ∧ Squarefree d₂ then
      truncTerm R m d₁ * truncTerm R m d₂ *
        (((𝒻          N (2 * N)).filter (fun n => Nat.lcm d₁ d₂ ∣ P n)).card : ℝ)
    else 0) -
    (N : ℝ) * (if Squarefree d₁ ∧ Squarefree d₂ then
      truncTerm R m d₁ * truncTerm R m d₂ * (nuProd S (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)
    else 0)
  have hsum_diff : (∑ d₁ ∈ I_R, ∑ d₂ ∈ I_R,
      if Squarefree d₁ ∧ Squarefree d₂ then
        truncTerm R m d₁ * truncTerm R m d₂ *
          (((𝒻          N (2 * N)).filter (fun n => Nat.lcm d₁ d₂ ∣ P n)).card : ℝ)
      else 0) -
      (N : ℝ) * (∑ d₁ ∈ I_R, ∑ d₂ ∈ I_R,
        if Squarefree d₁ ∧ Squarefree d₂ then
          truncTerm R m d₁ * truncTerm R m d₂ * (nuProd S (Nat.lcm d₁ d₂) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)
        else 0) = ∑ d₁ ∈ I_R, ∑ d₂ ∈ I_R, diff_term d₁ d₂ := by
    simp_rw [𝓁             , ← 𝓩                     ]
    rfl
  change |(∑ d₁ ∈ I_R, ∑ d₂ ∈ I_R, _) - (N : ℝ) * (∑ d₁ ∈ I_R, ∑ d₂ ∈ I_R, _)| ≤ _
  rw [hsum_diff]
  let B_term : ℝ := 2 * (k ^ (k ^ 4) : ℝ) * R ^ (5 / 2 - 2 : ℝ) * (𝒜        R) ^ (2 * m)
  have hB_eq : B_term = 2 * (k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ) * (𝒜        R) ^ (2 * m) := by
    dsimp [B_term]; norm_num
  rw [hB_eq] at *
  have hB_nn : 0 ≤ 2 * (k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ) * (𝒜        R) ^ (2 * m) := by positivity
  have hpt : ∀ d₁ ∈ I_R, ∀ d₂ ∈ I_R,
      |diff_term d₁ d₂| ≤ 2 * (k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ) * (𝒜        R) ^ (2 * m) := by
    intro d₁ hd₁ d₂ hd₂
    dsimp [diff_term]
    by_cases hsq : Squarefree d₁ ∧ Squarefree d₂
    · rw [if_pos hsq, if_pos hsq]
      let D := Nat.lcm d₁ d₂
      have hD_sq : Squarefree D := squarefree_lcm hsq.1 hsq.2
      have hrew : truncTerm R m d₁ * truncTerm R m d₂ *
            (((𝒻          N (2 * N)).filter (fun n => D ∣ P n)).card : ℝ) -
          (N : ℝ) * (truncTerm R m d₁ * truncTerm R m d₂ * (nuProd S D : ℝ) / (D : ℝ)) =
          (truncTerm R m d₁ * truncTerm R m d₂) *
            ((((𝒻          N (2 * N)).filter (fun n => D ∣ P n)).card : ℝ) -
              (N : ℝ) * (nuProd S D : ℝ) / (D : ℝ)) := by ring
      change |truncTerm R m d₁ * truncTerm R m d₂ *
            (((𝒻          N (2 * N)).filter (fun n => D ∣ P n)).card : ℝ) -
          (N : ℝ) * (truncTerm R m d₁ * truncTerm R m d₂ * (nuProd S D : ℝ) / (D : ℝ))| ≤ _
      rw [hrew, abs_mul, abs_mul]
      have ht1 := abs_truncTerm_le hR1 m hd₁
      have ht2 := abs_truncTerm_le hR1 m hd₂
      have hsift := sifted_interval_approx S N hD_sq
      have hnu := nuProd_bound hk hS hD_sq
      have hd1_pos : 0 < d₁ := by have := (𝓃.mp              hd₁).1; omega
      have hgcd_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd1_pos
      have hD_le_mul : D ≤ d₁ * d₂ := by
        calc D ≤ Nat.gcd d₁ d₂ * D := 𝕌                      D hgcd_pos
          _ = d₁ * d₂ := Ě               d₁ d₂
      have hd1_R : (d₁ : ℝ) ≤ R := (𝓭                (by linarith)).mp (𝓃.mp              hd₁).2
      have hd2_R : (d₂ : ℝ) ≤ R := (𝓭                (by linarith)).mp (𝓃.mp              hd₂).2
      have hD_le_R2 : (D : ℝ) ≤ R ^ 2 := by
        calc (D : ℝ) ≤ ((d₁ * d₂ : ℕ) : ℝ) := by exact_mod_cast hD_le_mul
          _ = (d₁ : ℝ) * (d₂ : ℝ) := 𝔬            d₁ d₂
          _ ≤ R * R := mul_le_mul hd1_R hd2_R (by positivity) (by linarith)
          _ = R ^ 2 := (sq R).symm
      have hD_rpow : (D : ℝ) ^ (1 / 4 : ℝ) ≤ R ^ (1 / 2 : ℝ) := by
        calc (D : ℝ) ^ (1 / 4 : ℝ) ≤ (R ^ 2) ^ (1 / 4 : ℝ) :=
              𝔡                 (𝒸               D) hD_le_R2 (by norm_num)
          _ = R ^ (1 / 2 : ℝ) := by
              rw [← 𝔟                 R 2, ← 𝔎             (by linarith)]
              norm_num
      have hsift_le : |(((𝒻          N (2 * N)).filter (fun n => D ∣ P n)).card : ℝ) -
          (N : ℝ) * (nuProd S D : ℝ) / (D : ℝ)| ≤ 2 * (k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ) := by
        calc |(((𝒻          N (2 * N)).filter (fun n => D ∣ P n)).card : ℝ) -
              (N : ℝ) * (nuProd S D : ℝ) / (D : ℝ)|
            ≤ 2 * (nuProd S D : ℝ) := hsift
          _ ≤ 2 * ((k ^ (k ^ 4) : ℝ) * (D : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
          _ ≤ 2 * ((k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ)) := by gcongr
          _ = 2 * (k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ) := by ring
      have hprod_t : |truncTerm R m d₁| * |truncTerm R m d₂| ≤ (𝒜        R) ^ (2 * m) := by
        calc |truncTerm R m d₁| * |truncTerm R m d₂|
            ≤ (𝒜        R) ^ m * (𝒜        R) ^ m :=
              mul_le_mul ht1 ht2 (abs_nonneg _) (pow_nonneg hlogR_nn m)
          _ = (𝒜        R) ^ (2 * m) := by rw [← pow_add, two_mul]
      calc (|truncTerm R m d₁| * |truncTerm R m d₂|) *
            |(((𝒻          N (2 * N)).filter (fun n => D ∣ P n)).card : ℝ) -
              (N : ℝ) * (nuProd S D : ℝ) / (D : ℝ)|
          ≤ (𝒜        R) ^ (2 * m) * (2 * (k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ)) :=
            mul_le_mul hprod_t hsift_le (abs_nonneg _) (pow_nonneg hlogR_nn _)
        _ = 2 * (k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ) * (𝒜        R) ^ (2 * m) := by ring
    · rw [if_neg hsq, if_neg hsq]; simp only [mul_zero, sub_zero, abs_zero]; positivity
  have hcard_IR : (I_R.card : ℝ) ≤ R := by
    dsimp [I_R]
    rw [𝖊           ]
    have hfl_pos : 1 ≤ ⌊R⌋₊ := (𝓭                (by linarith)).mpr (by exact_mod_cast hR1)
    have hsub : ⌊R⌋₊ + 1 - 1 = ⌊R⌋₊ := by omega
    rw [hsub]
    exact 𝔫            (by linarith)
  let B0 : ℝ := 2 * (k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ) * (𝒜        R) ^ (2 * m)
  calc |∑ d₁ ∈ I_R, ∑ d₂ ∈ I_R, diff_term d₁ d₂|
      ≤ ∑ d₁ ∈ I_R, |∑ d₂ ∈ I_R, diff_term d₁ d₂| := 𝓱                         _ _
    _ ≤ ∑ d₁ ∈ I_R, ∑ d₂ ∈ I_R, |diff_term d₁ d₂| := 𝒴                 fun d₁ _ => 𝓱                         _ _
    _ ≤ ∑ _d₁ ∈ I_R, ∑ _d₂ ∈ I_R, B0 :=
        𝒴                 fun d₁ hd₁ => 𝒴                 fun d₂ hd₂ => hpt d₁ hd₁ d₂ hd₂
    _ = (I_R.card : ℝ) * ((I_R.card : ℝ) * B0) := by simp [𝓊               , nsmul_eq_mul]
    _ ≤ R * (R * B0) := by
        refine mul_le_mul hcard_IR (mul_le_mul_of_nonneg_right hcard_IR hB_nn) (by positivity) (by linarith)
    _ = 2 * (k ^ (k ^ 4) : ℝ) * R ^ (5 / 2 : ℝ) * (𝒜        R) ^ (2 * m) := by
        dsimp [B0]
        have hR_pow : R * R * R ^ (1 / 2 : ℝ) = R ^ (5 / 2 : ℝ) := by
          have hR0 : 0 < R := by linarith
          calc R * R * R ^ (1 / 2 : ℝ) = R ^ (1 : ℝ) * R ^ (1 : ℝ) * R ^ (1 / 2 : ℝ) := by simp [𝔴            ]
            _ = R ^ ((1 : ℝ) + 1 + 1 / 2) := by rw [← 𝓔             hR0, ← 𝓔             hR0]
            _ = R ^ (5 / 2 : ℝ) := by norm_num
        calc R * (R * (2 * (k ^ (k ^ 4) : ℝ) * R ^ (1 / 2 : ℝ) * (𝒜        R) ^ (2 * m)))
            = 2 * (k ^ (k ^ 4) : ℝ) * (R * R * R ^ (1 / 2 : ℝ)) * (𝒜        R) ^ (2 * m) := by ring
          _ = 2 * (k ^ (k ^ 4) : ℝ) * R ^ (5 / 2 : ℝ) * (𝒜        R) ^ (2 * m) := by rw [hR_pow]

noncomputable def wC (u : ℝ) : ℂ := 1 + Complex.I * u

lemma wC_re (u : ℝ) : (wC u).re = 1 := by simp [wC]
lemma wC_im (u : ℝ) : (wC u).im = u := by simp [wC]
lemma wC_ne_zero (u : ℝ) : wC u ≠ 0 := by
  intro h; have := congrArg 𝔥          h; simp [wC] at this
lemma norm_wC_sq (u : ℝ) : ‖wC u‖ ^ 2 = 1 + u ^ 2 := by
  rw [𝕧              , 𝕍                   , wC_re, wC_im]; ring
lemma one_le_norm_wC (u : ℝ) : 1 ≤ ‖wC u‖ := by
  simpa [wC_re] using 𝓪                  (wC u)
lemma norm_wC_le (u : ℝ) : ‖wC u‖ ≤ 1 + |u| := by
  simpa [wC] using norm_add_le (1 : ℂ) (Complex.I * (u : ℂ))

lemma norm_exp_div_wC_pow_le {m : ℕ} (hm : 1 ≤ m) (u : ℝ) :
    ‖𝒦           (wC u) / (wC u) ^ (m + 1)‖ ≤ 𝒞        1 * (1 + u ^ 2)⁻¹ := by
  rw [norm_div, 𝓺               , wC_re, norm_pow]
  have hm_sub : m + 1 = 2 + (m - 1) := by omega
  rw [hm_sub, pow_add, norm_wC_sq]
  have hp : 1 ≤ ‖wC u‖ ^ (m - 1) := one_le_pow₀ (one_le_norm_wC u)
  calc 𝒞        1 / ((1 + u ^ 2) * ‖wC u‖ ^ (m - 1))
      ≤ 𝒞        1 / ((1 + u ^ 2) * 1) :=
        div_le_div_of_nonneg_left (𝓙            1).le (by positivity) (by nlinarith)
    _ = 𝒞        1 * (1 + u ^ 2)⁻¹ := by ring

lemma perron_rescaled_eq {R : ℝ} (hR : 1 < R) {m : ℕ} (hm : 1 ≤ m) {d : ℕ} (hd : d ≠ 0) :
    ((𝒜        R : ℂ) ^ m * ((2 * Real.pi)⁻¹ : ℂ)) *
      (∫ u : ℝ, (d : ℂ) ^ (-(wC u / (𝒜        R : ℂ))) *
        (𝒦           (wC u) / (wC u) ^ (m + 1))) =
      if (d : ℝ) ≤ R then ((𝒜        (R / d) ^ m / m.factorial : ℝ) : ℂ) else 0 := by
  let L : ℝ := 𝒜        R
  have hL : 0 < L := 𝔇            hR
  have hLc_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hd0 : (0 : ℝ) < d := 𝖈.mpr            (𝓼                  hd)
  have hd_neC : (d : ℂ) ≠ 0 := 𝓥.mpr                hd
  have hp := perron_integral_eq (one_div_pos.mpr hL) hm (div_pos hR0 hd0)
  have hiff : (1 : ℝ) ≤ R / d ↔ (d : ℝ) ≤ R := one_le_div hd0
  simp only [hiff] at hp
  rw [← hp]
  let g : ℝ → ℂ := fun t =>
    𝒦           ((((1 / L : ℝ) : ℂ) + Complex.I * t) * 𝒜        (R / d)) /
      (((1 / L : ℝ) : ℂ) + Complex.I * t) ^ (m + 1)
  have hcomp := Measure.integral_comp_mul_left g L⁻¹
  rw [inv_inv, abs_of_pos hL, 𝖖                ] at hcomp
  have hg_eq : ∀ u : ℝ, g (L⁻¹ * u) =
      (L : ℂ) ^ (m + 1) * ((d : ℂ) ^ (-(wC u / (L : ℂ))) * (𝒦           (wC u) / (wC u) ^ (m + 1))) := by
    intro u
    dsimp [g]
    have harg : (((1 / L : ℝ) : ℂ) + Complex.I * ((L⁻¹ * u : ℝ) : ℂ)) = wC u / (L : ℂ) := by
      dsimp [wC]; push_cast; field_simp
    rw [harg, 𝖃            hR0.ne' hd0.ne', 𝕗                 ]
    have hexp_split : (wC u / (L : ℂ)) * ((L : ℂ) - (𝒜        d : ℂ)) =
        𝕆           (d : ℂ) * (-(wC u / (L : ℂ))) + wC u := by
      rw [← 𝓸                  ]; field_simp; ring
    rw [hexp_split, 𝓘              , ← 𝓇                           hd_neC, div_pow]
    have hw_ne : (wC u) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) (wC_ne_zero u)
    have hL_pow_ne : (L : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hLc_ne
    field_simp
  have hint_eq : (∫ u : ℝ, g (L⁻¹ * u)) =
      (L : ℂ) ^ (m + 1) * ∫ u : ℝ, (d : ℂ) ^ (-(wC u / (L : ℂ))) * (𝒦           (wC u) / (wC u) ^ (m + 1)) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall hg_eq)
  rw [hint_eq] at hcomp
  change ((L : ℂ) ^ m * ((2 * Real.pi)⁻¹ : ℂ)) *
      (∫ u : ℝ, (d : ℂ) ^ (-(wC u / (L : ℂ))) * (𝒦           (wC u) / (wC u) ^ (m + 1))) =
    ((2 * Real.pi)⁻¹ : ℂ) * ∫ t : ℝ, g t
  have hcancel : (∫ t : ℝ, g t) =
      (L : ℂ) ^ m * ∫ u : ℝ, (d : ℂ) ^ (-(wC u / (L : ℂ))) * (𝒦           (wC u) / (wC u) ^ (m + 1)) := by
    have hm_mul := congrArg (fun z : ℂ => (L : ℂ)⁻¹ * z) hcomp
    rw [pow_succ' (L : ℂ) m, mul_assoc (L : ℂ), inv_mul_cancel_left₀ hLc_ne,
      inv_mul_cancel_left₀ hLc_ne] at hm_mul
    exact hm_mul.symm
  rw [hcancel]
  ring

noncomputable def poleFactor (L u₁ u₂ : ℝ) : ℂ :=
  (riemannZeta (1 + ((1 : ℂ) + Complex.I * u₁) / L + ((1 : ℂ) + Complex.I * u₂) / L) / (L : ℂ)) *
    ((((1 : ℂ) + Complex.I * u₁) / L) * riemannZeta (1 + ((1 : ℂ) + Complex.I * u₁) / L))⁻¹ *
    ((((1 : ℂ) + Complex.I * u₂) / L) * riemannZeta (1 + ((1 : ℂ) + Complex.I * u₂) / L))⁻¹

noncomputable def Psi0 (k l : ℕ) (p : ℝ × ℝ) : ℂ :=
  𝒦           (wC p.1 + wC p.2) /
    ((wC p.1 + wC p.2) ^ k * (wC p.1 * wC p.2) ^ (l + 1))

noncomputable def PsiL (S : Finset ℕ) (k l : ℕ) (L : ℝ) (p : ℝ × ℝ) : ℂ :=
  globalG S k ![wC p.1 / (L : ℂ), wC p.2 / (L : ℂ)] *
    (poleFactor L p.1 p.2) ^ k *
    (𝒦           (wC p.1 + wC p.2) / ((wC p.1 * wC p.2) ^ (l + 1)))

lemma norm_sqfreePairTerm_eq_re (S : Finset ℕ) {z : Fin 2 → ℂ} {σ : ℝ}
    (hz0 : (z 0).re = σ) (hz1 : (z 1).re = σ) (d : ℕ × ℕ) :
    ‖sqfreePairTerm S z d‖ = ‖sqfreePairTerm S ![(σ : ℂ), (σ : ℂ)] d‖ := by
  unfold sqfreePairTerm
  split_ifs with hd
  · have hd1_pos : (0 : ℝ) < d.1 := 𝖈.mpr            (𝓼                  hd.1.ne_zero)
    have hd2_pos : (0 : ℝ) < d.2 := 𝖈.mpr            (𝓼                  hd.2.ne_zero)
    simp only [norm_mul, ← 𝓍                     , 𝒲                                   hd1_pos,
      𝒲                                   hd2_pos, 𝔃             , 𝕎                   ,
      𝕔                  , hz0, hz1, 𝓦                ]
  · rfl

lemma TS_eq_double_perron {k l h : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (hh1 : 1 ≤ h)
    {S : Finset ℕ} (hS : S ∈ (𝒱          1 h).powersetCard k)
    {R : ℝ} (hR1 : 1 < R) :
    ((TS S R (k + l) / (𝒜        R) ^ (k + 2 * l) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ 2)⁻¹ : ℂ) * ∫ p : ℝ × ℝ, PsiL S k l (𝒜        R) p := by
  classical
  let m : ℕ := k + l
  have hm : 1 ≤ m := by omega
  let L : ℝ := 𝒜        R
  have hL0 : 0 < L := 𝔇            hR1
  have hLc_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL0.ne'
  let K1 : ℝ → ℂ := fun u => 𝒦           (wC u) / (wC u) ^ (m + 1)
  let F : (ℕ × ℕ) → (ℝ × ℝ) → ℂ := fun d p =>
    sqfreePairTerm S ![wC p.1 / (L : ℂ), wC p.2 / (L : ℂ)] d * (K1 p.1 * K1 p.2)
  let z_real : Fin 2 → ℂ := ![((1 / L : ℝ) : ℂ), ((1 / L : ℝ) : ℂ)]
  have hz_re : ∀ p : ℝ × ℝ, (wC p.1 / (L : ℂ)).re = 1 / L ∧ (wC p.2 / (L : ℂ)).re = 1 / L := by
    intro p
    have h1 : wC p.1 / (L : ℂ) = ((1 / L : ℝ) : ℂ) + Complex.I * ((p.1 / L : ℝ) : ℂ) := by
      dsimp [wC]; push_cast; field_simp
    have h2 : wC p.2 / (L : ℂ) = ((1 / L : ℝ) : ℂ) + Complex.I * ((p.2 / L : ℝ) : ℂ) := by
      dsimp [wC]; push_cast; field_simp
    rw [h1, h2]; simp
  have hdom_u : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have hdom_p : Integrable (fun p : ℝ × ℝ => 𝒞        2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) volume :=
    (hdom_u.mul_prod hdom_u).const_mul (𝒞        2)
  have hK_norm : ∀ p : ℝ × ℝ, ‖K1 p.1 * K1 p.2‖ ≤ 𝒞        2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
    intro p
    rw [norm_mul]
    calc ‖K1 p.1‖ * ‖K1 p.2‖
        ≤ (𝒞        1 * (1 + p.1 ^ 2)⁻¹) * (𝒞        1 * (1 + p.2 ^ 2)⁻¹) :=
          mul_le_mul (norm_exp_div_wC_pow_le hm p.1) (norm_exp_div_wC_pow_le hm p.2)
            (norm_nonneg _) (by positivity)
      _ = (𝒞        1 * 𝒞        1) * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by ring
      _ = 𝒞        2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
          rw [← 𝓵           ]; norm_num
  have hF_norm_le : ∀ d : ℕ × ℕ, ∀ p : ℝ × ℝ,
      ‖F d p‖ ≤ ‖sqfreePairTerm S z_real d‖ * (𝒞        2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) := by
    intro d p
    dsimp [F]
    rw [norm_mul, norm_sqfreePairTerm_eq_re S (hz_re p).1 (hz_re p).2 d]
    exact mul_le_mul_of_nonneg_left (hK_norm p) (norm_nonneg _)
  have hF_int : ∀ d : ℕ × ℕ, Integrable (F d) volume := by
    intro d
    by_cases hd : Squarefree d.1 ∧ Squarefree d.2
    · refine Integrable.mono' (hdom_p.const_mul ‖sqfreePairTerm S z_real d‖)
        (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall (hF_norm_le d))
      have hd1_ne : (d.1 : ℂ) ≠ 0 := 𝓥.mpr                hd.1.ne_zero
      have hd2_ne : (d.2 : ℂ) ≠ 0 := 𝓥.mpr                hd.2.ne_zero
      have hF_eq : F d = fun p : ℝ × ℝ =>
          ((μ d.1 : ℂ) * (μ d.2 : ℂ) * (nuProd S (Nat.lcm d.1 d.2) : ℂ) / (Nat.lcm d.1 d.2 : ℂ)) *
            𝒦           (𝕆           (d.1 : ℂ) * -(wC p.1 / (L : ℂ))) *
            𝒦           (𝕆           (d.2 : ℂ) * -(wC p.2 / (L : ℂ))) *
            (K1 p.1 * K1 p.2) := by
        ext p
        dsimp [F, sqfreePairTerm]
        rw [if_pos hd, 𝓇                           hd1_ne, 𝓇                           hd2_ne]
      rw [hF_eq]
      dsimp [K1, wC]
      refine Continuous.mul (by fun_prop) (Continuous.mul ?_ ?_)
      · exact Continuous.div (by fun_prop) (by fun_prop) fun p => pow_ne_zero (m + 1) (wC_ne_zero p.1)
      · exact Continuous.div (by fun_prop) (by fun_prop) fun p => pow_ne_zero (m + 1) (wC_ne_zero p.2)
    · have h0 : F d = 0 := by ext p; simp [F, sqfreePairTerm, hd]
      rw [h0]; exact integrable_zero _ _ _
  have hsum_real := (sqfree_pair_euler_eq hh1 hS (one_div_pos.mpr hL0)
    (z := z_real) (fun i => by fin_cases i <;> simp [z_real])).1
  have hF_sum : Summable (fun d : ℕ × ℕ => ∫ p : ℝ × ℝ, ‖F d p‖) := by
    let C_I : ℝ := ∫ p : ℝ × ℝ, 𝒞        2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)
    refine (hsum_real.mul_right C_I).of_nonneg_of_le
      (fun d => integral_nonneg fun p => norm_nonneg _) fun d => ?_
    calc (∫ p : ℝ × ℝ, ‖F d p‖)
        ≤ ∫ p : ℝ × ℝ, ‖sqfreePairTerm S z_real d‖ *
            (𝒞        2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) :=
          integral_mono (hF_int d).norm (hdom_p.const_mul _) (hF_norm_le d)
      _ = ‖sqfreePairTerm S z_real d‖ * C_I := integral_const_mul _ _
  have hswap := integral_tsum_of_summable_integral_norm hF_int hF_sum
  -- Evaluate LHS (`∑' d, ∫ p, F d p`)
  let I_R := 𝒱          1 ⌊R⌋₊
  have hlhs_term : ∀ d : ℕ × ℕ,
      ((L : ℂ) ^ (2 * m) * (((2 * Real.pi) ^ 2)⁻¹ : ℂ)) * (∫ p : ℝ × ℝ, F d p) =
      if d ∈ I_R ×ˢ I_R then
        if Squarefree d.1 ∧ Squarefree d.2 then
          ((truncTerm R m d.1 * truncTerm R m d.2 * (nuProd S (Nat.lcm d.1 d.2) : ℝ) /
            (Nat.lcm d.1 d.2 : ℝ) : ℝ) : ℂ)
        else 0
      else 0 := by
    intro d
    by_cases hd : Squarefree d.1 ∧ Squarefree d.2
    · let c_d : ℂ := (μ d.1 : ℂ) * (μ d.2 : ℂ) * (nuProd S (Nat.lcm d.1 d.2) : ℂ) / (Nat.lcm d.1 d.2 : ℂ)
      let g₁ : ℝ → ℂ := fun u => (d.1 : ℂ) ^ (-(wC u / (L : ℂ))) * K1 u
      let g₂ : ℝ → ℂ := fun u => (d.2 : ℂ) ^ (-(wC u / (L : ℂ))) * K1 u
      have hF_prod : F d = fun p : ℝ × ℝ => (c_d * g₁ p.1) * g₂ p.2 := by
        ext p; dsimp [F, sqfreePairTerm, c_d, g₁, g₂]; rw [if_pos hd]; ring
      have hint_prod : (∫ p : ℝ × ℝ, F d p) = c_d * (∫ u₁ : ℝ, g₁ u₁) * (∫ u₂ : ℝ, g₂ u₂) := by
        rw [Measure.volume_eq_prod, hF_prod, integral_prod_mul (fun u₁ : ℝ => c_d * g₁ u₁) g₂,
          integral_const_mul, mul_assoc]
      rw [hint_prod]
      have hsplit_pre : ((L : ℂ) ^ (2 * m) * (((2 * Real.pi) ^ 2)⁻¹ : ℂ)) *
          (c_d * (∫ u₁ : ℝ, g₁ u₁) * (∫ u₂ : ℝ, g₂ u₂)) =
          c_d * (((L : ℂ) ^ m * ((2 * Real.pi)⁻¹ : ℂ)) * ∫ u₁ : ℝ, g₁ u₁) *
            (((L : ℂ) ^ m * ((2 * Real.pi)⁻¹ : ℂ)) * ∫ u₂ : ℝ, g₂ u₂) := by
        rw [two_mul, pow_add]; push_cast; ring
      rw [hsplit_pre, perron_rescaled_eq hR1 hm hd.1.ne_zero, perron_rescaled_eq hR1 hm hd.2.ne_zero]
      have hd1_ge1 : 1 ≤ d.1 := 𝓼                  hd.1.ne_zero
      have hd2_ge1 : 1 ≤ d.2 := 𝓼                  hd.2.ne_zero
      have hmem1 : d.1 ∈ I_R ↔ (d.1 : ℝ) ≤ R := by
        simp only [I_R, 𝓃             , hd1_ge1, true_and]
        exact 𝓭                (zero_lt_one.trans hR1).le
      have hmem2 : d.2 ∈ I_R ↔ (d.2 : ℝ) ≤ R := by
        simp only [I_R, 𝓃             , hd2_ge1, true_and]
        exact 𝓭                (zero_lt_one.trans hR1).le
      simp only [𝔏                 , hmem1, hmem2, hd]
      by_cases h1 : (d.1 : ℝ) ≤ R <;> by_cases h2 : (d.2 : ℝ) ≤ R
      · simp only [h1, h2, and_self, ↓reduceIte]
        dsimp [c_d, truncTerm]
        push_cast
        ring
      · simp [h1, h2]
      · simp [h1, h2]
      · simp [h1, h2]
    · have h0 : ∀ p, F d p = 0 := fun p => by simp [F, sqfreePairTerm, hd]
      simp only [h0, integral_zero, mul_zero]
      split_ifs <;> rfl
  have hlhs_eq : ((L : ℂ) ^ (2 * m) * (((2 * Real.pi) ^ 2)⁻¹ : ℂ)) *
      (∑' d : ℕ × ℕ, ∫ p : ℝ × ℝ, F d p) = ((TS S R m : ℝ) : ℂ) := by
    rw [← tsum_mul_left, tsum_congr hlhs_term, tsum_eq_sum (s := I_R ×ˢ I_R)]
    · simp only [Ŋ                 , 𝖝                ]
      rw [𝖒                 ]
      unfold TS
      push_cast
      refine 𝒾                rfl fun d₁ _ => 𝒾                rfl fun d₂ _ => ?_
      split_ifs
      · push_cast; rfl
      · rfl
    · intro d hd; simp [hd]
  -- Evaluate RHS (`∫ p, ∑' d, F d p`)
  have hrhs_pt : ∀ p : ℝ × ℝ,
      (L : ℂ) ^ k * (∑' d : ℕ × ℕ, F d p) = PsiL S k l L p := by
    intro p
    dsimp [F]
    rw [tsum_mul_right]
    have heul := (sqfree_pair_euler_eq hh1 hS (one_div_pos.mpr hL0)
      (z := ![wC p.1 / (L : ℂ), wC p.2 / (L : ℂ)])
      (fun i => by fin_cases i <;> simp [(hz_re p).1, (hz_re p).2])).2
    rw [heul]
    simp only [𝕎                   , 𝕔                  ]
    unfold PsiL poleFactor K1
    have hw1_ne : wC p.1 ≠ 0 := wC_ne_zero p.1
    have hw2_ne : wC p.2 ≠ 0 := wC_ne_zero p.2
    have hζ1_ne : riemannZeta (1 + wC p.1 / (L : ℂ)) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simp [(hz_re p).1]; positivity)
    have hζ2_ne : riemannZeta (1 + wC p.2 / (L : ℂ)) ≠ 0 :=
      riemannZeta_ne_zero_of_one_le_re (by simp [(hz_re p).2]; positivity)
    have hpole_id : (L : ℂ) * (riemannZeta (1 + wC p.1 / (L : ℂ) + wC p.2 / (L : ℂ)) /
        (riemannZeta (1 + wC p.1 / (L : ℂ)) * riemannZeta (1 + wC p.2 / (L : ℂ)))) =
        ((riemannZeta (1 + ((1 : ℂ) + Complex.I * p.1) / L + ((1 : ℂ) + Complex.I * p.2) / L) / (L : ℂ)) *
          ((((1 : ℂ) + Complex.I * p.1) / L) * riemannZeta (1 + ((1 : ℂ) + Complex.I * p.1) / L))⁻¹ *
          ((((1 : ℂ) + Complex.I * p.2) / L) * riemannZeta (1 + ((1 : ℂ) + Complex.I * p.2) / L))⁻¹) *
          (wC p.1 * wC p.2) := by
      change (L : ℂ) * (riemannZeta (1 + wC p.1 / (L : ℂ) + wC p.2 / (L : ℂ)) /
        (riemannZeta (1 + wC p.1 / (L : ℂ)) * riemannZeta (1 + wC p.2 / (L : ℂ)))) =
        ((riemannZeta (1 + wC p.1 / (L : ℂ) + wC p.2 / (L : ℂ)) / (L : ℂ)) *
          ((wC p.1 / (L : ℂ)) * riemannZeta (1 + wC p.1 / (L : ℂ)))⁻¹ *
          ((wC p.2 / (L : ℂ)) * riemannZeta (1 + wC p.2 / (L : ℂ)))⁻¹) *
          (wC p.1 * wC p.2)
      field_simp
    have hm_split : m + 1 = k + (l + 1) := by dsimp [m]; omega
    rw [hm_split, pow_add (wC p.1) k (l + 1), pow_add (wC p.2) k (l + 1), 𝓘              ]
    calc (L : ℂ) ^ k * (globalG S k ![wC p.1 / (L : ℂ), wC p.2 / (L : ℂ)] *
            (riemannZeta (1 + wC p.1 / (L : ℂ) + wC p.2 / (L : ℂ)) /
              (riemannZeta (1 + wC p.1 / (L : ℂ)) * riemannZeta (1 + wC p.2 / (L : ℂ)))) ^ k *
            ((𝒦           (wC p.1) / (wC p.1 ^ k * wC p.1 ^ (l + 1))) *
              (𝒦           (wC p.2) / (wC p.2 ^ k * wC p.2 ^ (l + 1)))))
        = globalG S k ![wC p.1 / (L : ℂ), wC p.2 / (L : ℂ)] *
            ((L : ℂ) * (riemannZeta (1 + wC p.1 / (L : ℂ) + wC p.2 / (L : ℂ)) /
              (riemannZeta (1 + wC p.1 / (L : ℂ)) * riemannZeta (1 + wC p.2 / (L : ℂ))))) ^ k *
            ((𝒦           (wC p.1) * 𝒦           (wC p.2)) /
              ((wC p.1 * wC p.2) ^ k * (wC p.1 * wC p.2) ^ (l + 1))) := by
          simp only [mul_pow]; ring
      _ = _ := by
          rw [hpole_id, mul_pow]
          have hwk_ne : (wC p.1 * wC p.2) ^ k ≠ 0 := pow_ne_zero k (mul_ne_zero hw1_ne hw2_ne)
          have hwl_ne : (wC p.1 * wC p.2) ^ (l + 1) ≠ 0 := pow_ne_zero (l + 1) (mul_ne_zero hw1_ne hw2_ne)
          field_simp
  rw [𝔍                 , ĵ                 ]
  change ((TS S R m : ℂ)) / (L : ℂ) ^ (k + 2 * l) = _
  rw [← hlhs_eq, hswap]
  have hpow_div : ((L : ℂ) ^ (2 * m) * (((2 * Real.pi) ^ 2)⁻¹ : ℂ)) * (∫ p : ℝ × ℝ, ∑' d : ℕ × ℕ, F d p) /
      (L : ℂ) ^ (k + 2 * l) =
      (((2 * Real.pi) ^ 2)⁻¹ : ℂ) * ((L : ℂ) ^ k * ∫ p : ℝ × ℝ, ∑' d : ℕ × ℕ, F d p) := by
    have hm_exp : 2 * m = (k + 2 * l) + k := by dsimp [m]; omega
    rw [hm_exp, pow_add]
    have hL_kl_ne : (L : ℂ) ^ (k + 2 * l) ≠ 0 := pow_ne_zero _ hLc_ne
    field_simp
  rw [hpow_div, ← integral_const_mul]
  congr 1
  exact integral_congr_ae (Eventually.of_forall hrhs_pt)

/-- Integrability of `(1 + u^2)^(-3/4)` on `ℝ`. -/
lemma integrable_one_add_sq_rpow_neg_three_fourths :
    Integrable (fun u : ℝ => (1 + u ^ 2) ^ (-(3 / 4 : ℝ))) volume := by
  have h1 : Integrable (𝓠             (Icc (-1 : ℝ) 1) (fun _ : ℝ => (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (hs := by simp [Real.volume_Icc]))
  have h2_on : IntegrableOn (fun u : ℝ => u ^ (-(3 / 2 : ℝ))) (Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have h2 : Integrable (𝓠             (Ioi (1 : ℝ)) (fun u : ℝ => u ^ (-(3 / 2 : ℝ)))) volume :=
    (integrable_indicator_iff measurableSet_Ioi).mpr h2_on
  have h3 : Integrable (fun u : ℝ => 𝓠             (Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (-u)) volume :=
    h2.comp_neg
  refine Integrable.mono' ((h1.add h2).add h3)
    (Continuous.aestronglyMeasurable (Continuous.rpow_const (by fun_prop) fun u => Or.inl (by positivity)))
    (Eventually.of_forall fun u => ?_)
  rw [𝔦                   (by positivity)]
  dsimp only [Pi.add_apply]
  by_cases hu_mid : u ∈ Icc (-1 : ℝ) 1
  · have h_i1 : 𝓠             (Icc (-1 : ℝ) 1) (fun _ : ℝ => (1 : ℝ)) u = 1 := 𝔅                    hu_mid _
    have h_i2 : 0 ≤ 𝓠             (Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) u :=
      𝓷                    (fun x hx => 𝔸                (zero_lt_one.trans hx).le _) u
    have h_i3 : 0 ≤ 𝓠             (Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (-u) :=
      𝓷                    (fun x hx => 𝔸                (zero_lt_one.trans hx).le _) (-u)
    have hle1 : (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) ≤ 1 :=
      𝒹                                    (by nlinarith) (by norm_num)
    linarith
  · have h_out : 1 < u ∨ u < -1 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu_mid
      exact hu_mid.symm
    rcases h_out with hu_gt | hu_lt
    · have h_i2 : 𝓠             (Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) u = u ^ (-(3 / 2 : ℝ)) :=
        𝔅                    hu_gt _
      have h_i1 : 0 ≤ 𝓠             (Icc (-1 : ℝ) 1) (fun _ : ℝ => (1 : ℝ)) u :=
        𝓷                    (fun _ _ => zero_le_one) u
      have h_i3 : 0 ≤ 𝓠             (Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (-u) :=
        𝓷                    (fun x hx => 𝔸                (zero_lt_one.trans hx).le _) (-u)
      have hu0 : 0 < u := zero_lt_one.trans hu_gt
      have hle : (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) ≤ u ^ (-(3 / 2 : ℝ)) := by
        calc (1 + u ^ 2) ^ (-(3 / 4 : ℝ))
            ≤ (u ^ 2) ^ (-(3 / 4 : ℝ)) :=
              𝔄                           (sq_pos_of_pos hu0) (by linarith) (by norm_num)
          _ = u ^ (-(3 / 2 : ℝ)) := by
              rw [← 𝔟                 u 2, ← 𝔎             hu0.le]; norm_num
      linarith
    · have hneg_gt : 1 < -u := by linarith
      have h_i3 : 𝓠             (Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) (-u) = (-u) ^ (-(3 / 2 : ℝ)) :=
        𝔅                    hneg_gt _
      have h_i1 : 0 ≤ 𝓠             (Icc (-1 : ℝ) 1) (fun _ : ℝ => (1 : ℝ)) u :=
        𝓷                    (fun _ _ => zero_le_one) u
      have h_i2 : 0 ≤ 𝓠             (Ioi (1 : ℝ)) (fun x : ℝ => x ^ (-(3 / 2 : ℝ))) u :=
        𝓷                    (fun x hx => 𝔸                (zero_lt_one.trans hx).le _) u
      have hnu0 : 0 < -u := zero_lt_one.trans hneg_gt
      have hle : (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) ≤ (-u) ^ (-(3 / 2 : ℝ)) := by
        calc (1 + u ^ 2) ^ (-(3 / 4 : ℝ))
            ≤ ((-u) ^ 2) ^ (-(3 / 4 : ℝ)) :=
              𝔄                           (sq_pos_of_pos hnu0) (by nlinarith) (by norm_num)
          _ = (-u) ^ (-(3 / 2 : ℝ)) := by
              rw [← 𝔟                 (-u) 2, ← 𝔎             hnu0.le]; norm_num
      linarith

/-- Box pole-product approximation on `|u₁| ≤ √L ∧ |u₂| ≤ √L`. -/
lemma poleFactor_pow_sub_box {k : ℕ} :
    ∃ C_p > 0, ∃ L_p ≥ 4, ∀ {L : ℝ}, L_p ≤ L →
      ∀ {u₁ u₂ : ℝ}, |u₁| ≤ 𝓣         L → |u₂| ≤ 𝓣         L →
        ‖(poleFactor L u₁ u₂) ^ k - 1 / (wC u₁ + wC u₂) ^ k‖ ≤ C_p * L ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨c, hc, ε, hε, hpole⟩ := OAI.LargePrimeGaps.qhJ
  let δ_coeff : ℝ := 8 * max c 1
  have hδ_pos : 0 < δ_coeff := by dsimp [δ_coeff]; positivity
  let L_p : ℝ := max 4 (max ((8 / ε) ^ 2 + 1) ((14 * δ_coeff) ^ 2 + 1))
  have hLp_ge4 : 4 ≤ L_p := le_max_left _ _
  let C_p : ℝ := 2 ^ k * (k : ℝ) * (7 * δ_coeff) + 1
  refine ⟨C_p, by dsimp [C_p]; positivity, L_p, hLp_ge4, ?_⟩
  intro L hL u₁ u₂ hu₁ hu₂
  have hL4 : 4 ≤ L := hLp_ge4.trans hL
  have hL0 : 0 < L := by linarith
  have hLc_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL0.ne'
  have hsqrt_pos : 0 < 𝓣         L := Real.sqrt_pos.mpr hL0
  have hsqrt_ge1 : 1 ≤ 𝓣         L := by
    rw [← ě            ]; exact Ą                 (by linarith)
  have h1_add_sqrt : 1 + 𝓣         L ≤ 2 * 𝓣         L := by linarith
  have hdiv_sqrt : (1 + 𝓣         L) / L ≤ 2 * L ^ (-(1 / 2 : ℝ)) := by
    calc (1 + 𝓣         L) / L ≤ (2 * 𝓣         L) / L := by gcongr
      _ = 2 * (L ^ (1 / 2 : ℝ) * L ^ (-1 : ℝ)) := by
          rw [𝔞                , 𝓑                ]; ring
      _ = 2 * L ^ (-(1 / 2 : ℝ)) := by
          rw [← 𝓔             hL0]; norm_num
  have hL_half_lt_eps : 4 * L ^ (-(1 / 2 : ℝ)) < ε := by
    have hgt : (8 / ε) ^ 2 < L :=
      lt_of_lt_of_le (by linarith) (((le_max_left _ _).trans (le_max_right _ _)).trans hL)
    have hsqrt_gt : 8 / ε < 𝓣         L := by
      have hpos8 : 0 ≤ 8 / ε := by positivity
      simpa [ĝ            hpos8] using ă                 (sq_nonneg _) hgt
    have heq : L ^ (-(1 / 2 : ℝ)) = (𝓣         L)⁻¹ := by
      rw [𝔞                , ← 𝔵             hL0.le]
    rw [heq]
    have hinv_lt : (𝓣         L)⁻¹ < ε / 8 := by
      have := inv_strictAnti₀ (by positivity : 0 < 8 / ε) hsqrt_gt
      simpa [inv_div] using this
    linarith
  have hδL_le1 : 7 * (δ_coeff * L ^ (-(1 / 2 : ℝ))) ≤ 1 := by
    have hgt : (14 * δ_coeff) ^ 2 < L :=
      lt_of_lt_of_le (by linarith) (((le_max_right _ _).trans (le_max_right _ _)).trans hL)
    have hsqrt_gt : 14 * δ_coeff < 𝓣         L := by
      have hpos : 0 ≤ 14 * δ_coeff := by positivity
      simpa [ĝ            hpos] using ă                 (sq_nonneg _) hgt
    have heq : L ^ (-(1 / 2 : ℝ)) = (𝓣         L)⁻¹ := by
      rw [𝔞                , ← 𝔵             hL0.le]
    rw [heq]
    have hle : (𝓣         L)⁻¹ ≤ (14 * δ_coeff)⁻¹ :=
      inv_anti₀ (by positivity) hsqrt_gt.le
    calc 7 * (δ_coeff * (𝓣         L)⁻¹)
        ≤ 7 * (δ_coeff * (14 * δ_coeff)⁻¹) := by gcongr
      _ = 1 / 2 := by field_simp; norm_num
      _ ≤ 1 := by norm_num
  let z₁ : ℂ := wC u₁ / (L : ℂ)
  let z₂ : ℂ := wC u₂ / (L : ℂ)
  let zs : ℂ := z₁ + z₂
  have hz₁_norm : ‖z₁‖ ≤ 2 * L ^ (-(1 / 2 : ℝ)) := by
    dsimp [z₁]
    rw [norm_div, 𝒰                , 𝒪               , abs_of_pos hL0]
    exact (div_le_div_of_nonneg_right ((norm_wC_le u₁).trans (by linarith)) hL0.le).trans hdiv_sqrt
  have hz₂_norm : ‖z₂‖ ≤ 2 * L ^ (-(1 / 2 : ℝ)) := by
    dsimp [z₂]
    rw [norm_div, 𝒰                , 𝒪               , abs_of_pos hL0]
    exact (div_le_div_of_nonneg_right ((norm_wC_le u₂).trans (by linarith)) hL0.le).trans hdiv_sqrt
  have hzs_norm : ‖zs‖ ≤ 4 * L ^ (-(1 / 2 : ℝ)) :=
    (norm_add_le z₁ z₂).trans (by linarith)
  have hz₁_ne : z₁ ≠ 0 := div_ne_zero (wC_ne_zero u₁) hLc_ne
  have hz₂_ne : z₂ ≠ 0 := div_ne_zero (wC_ne_zero u₂) hLc_ne
  have hws_re : (wC u₁ + wC u₂).re = 2 := by simp [wC]; norm_num
  have hws_ge1 : 1 ≤ ‖wC u₁ + wC u₂‖ := by
    have := 𝓪                  (wC u₁ + wC u₂); linarith
  have hws_ne : wC u₁ + wC u₂ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hws_ge1)
  have hzs_eq : zs = (wC u₁ + wC u₂) / (L : ℂ) := by dsimp [zs, z₁, z₂]; ring
  have hzs_ne : zs ≠ 0 := by rw [hzs_eq]; exact div_ne_zero hws_ne hLc_ne
  have hp1 := hpole z₁ hz₁_ne (lt_of_le_of_lt (hz₁_norm.trans (by linarith [𝓆                    hL0 (-(1 / 2 : ℝ))])) hL_half_lt_eps)
  have hp2 := hpole z₂ hz₂_ne (lt_of_le_of_lt (hz₂_norm.trans (by linarith [𝓆                    hL0 (-(1 / 2 : ℝ))])) hL_half_lt_eps)
  have hps := hpole zs hzs_ne (lt_of_le_of_lt hzs_norm hL_half_lt_eps)
  let A : ℂ := zs * riemannZeta (1 + zs)
  let B : ℂ := (z₁ * riemannZeta (1 + z₁))⁻¹
  let C : ℂ := (z₂ * riemannZeta (1 + z₂))⁻¹
  let δ : ℝ := δ_coeff * L ^ (-(1 / 2 : ℝ))
  have hδ_nn : 0 ≤ δ := by dsimp [δ]; positivity
  have hc_le : c ≤ max c 1 := le_max_left c 1
  have hA_sub : ‖A - 1‖ ≤ δ := by
    calc ‖A - 1‖ ≤ c * ‖zs‖ := hps.1
      _ ≤ max c 1 * (4 * L ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul hc_le hzs_norm (norm_nonneg _) (by positivity)
      _ ≤ δ := by dsimp [δ, δ_coeff]; nlinarith [𝓆                    hL0 (-(1 / 2 : ℝ))]
  have hB_sub : ‖B - 1‖ ≤ δ := by
    calc ‖B - 1‖ ≤ 2 * ‖z₁ * riemannZeta (1 + z₁) - 1‖ := OAI.LargePrimeGaps.qlV hp1.2.1
      _ ≤ 2 * (c * ‖z₁‖) := mul_le_mul_of_nonneg_left hp1.1 zero_le_two
      _ ≤ 2 * (max c 1 * (2 * L ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hc_le hz₁_norm (norm_nonneg _) (by positivity)) zero_le_two
      _ ≤ δ := by dsimp [δ, δ_coeff]; nlinarith [𝓆                    hL0 (-(1 / 2 : ℝ))]
  have hC_sub : ‖C - 1‖ ≤ δ := by
    calc ‖C - 1‖ ≤ 2 * ‖z₂ * riemannZeta (1 + z₂) - 1‖ := OAI.LargePrimeGaps.qlV hp2.2.1
      _ ≤ 2 * (c * ‖z₂‖) := mul_le_mul_of_nonneg_left hp2.1 zero_le_two
      _ ≤ 2 * (max c 1 * (2 * L ^ (-(1 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hc_le hz₂_norm (norm_nonneg _) (by positivity)) zero_le_two
      _ ≤ δ := by dsimp [δ, δ_coeff]; nlinarith [𝓆                    hL0 (-(1 / 2 : ℝ))]
  have hA_le2 : ‖A‖ ≤ 2 := hps.2.2.trans (by norm_num)
  have hB_le2 : ‖B‖ ≤ 2 := by
    dsimp [B]; rw [norm_inv]; exact (inv_le_comm₀ (by linarith [hp1.2.1]) zero_lt_two).mpr (by linarith [hp1.2.1])
  have hC_le2 : ‖C‖ ≤ 2 := by
    dsimp [C]; rw [norm_inv]; exact (inv_le_comm₀ (by linarith [hp2.2.1]) zero_lt_two).mpr (by linarith [hp2.2.1])
  have hABC_sub : ‖A * B * C - 1‖ ≤ 7 * δ := by
    have hid : A * B * C - 1 = (A - 1) * B * C + (B - 1) * C + (C - 1) := by ring
    rw [hid]
    have ht1 := norm_add_le ((A - 1) * B * C + (B - 1) * C) (C - 1)
    have ht2 := norm_add_le ((A - 1) * B * C) ((B - 1) * C)
    simp only [norm_mul] at ht1 ht2
    have hm1 : ‖A - 1‖ * ‖B‖ * ‖C‖ ≤ δ * 2 * 2 :=
      mul_le_mul (mul_le_mul hA_sub hB_le2 (norm_nonneg _) hδ_nn) hC_le2 (norm_nonneg C) (mul_nonneg hδ_nn zero_le_two)
    have hm2 : ‖B - 1‖ * ‖C‖ ≤ δ * 2 := mul_le_mul hB_sub hC_le2 (norm_nonneg _) hδ_nn
    linarith
  have hABC_le2 : ‖A * B * C‖ ≤ 2 := by
    have ht := norm_le_norm_sub_add (A * B * C) 1
    rw [norm_one] at ht
    linarith
  have hpow_sub : ‖(A * B * C) ^ k - 1‖ ≤ 2 ^ k * ((k : ℝ) * (7 * δ)) := by
    have hprod_eq : (A * B * C) ^ k = ∏ _i ∈ 𝒶            k, (A * B * C) := by simp [𝓳                ]
    rw [hprod_eq]
    simpa [𝔁                ] using OAI.LargePrimeGaps.qlu (𝒶            k) (fun _ => A * B * C)
      (by norm_num : (1 : ℝ) ≤ 2) (fun _ _ => hABC_le2) (fun _ _ => hABC_sub)
  have hpole_eq : poleFactor L u₁ u₂ = (A * B * C) / (wC u₁ + wC u₂) := by
    unfold poleFactor
    change (riemannZeta (1 + z₁ + z₂) / (L : ℂ)) * B * C = (zs * riemannZeta (1 + zs) * B * C) / (wC u₁ + wC u₂)
    have h1 : 1 + z₁ + z₂ = 1 + zs := by dsimp [zs]; ring
    rw [h1, hzs_eq]
    field_simp
  rw [hpole_eq, div_pow, ← sub_div, norm_div, norm_pow]
  have hden_ge1 : 1 ≤ ‖wC u₁ + wC u₂‖ ^ k := one_le_pow₀ hws_ge1
  calc ‖(A * B * C) ^ k - 1‖ / ‖wC u₁ + wC u₂‖ ^ k
      ≤ ‖(A * B * C) ^ k - 1‖ / 1 :=
        div_le_div_of_nonneg_left (norm_nonneg _) zero_lt_one hden_ge1
    _ ≤ 2 ^ k * ((k : ℝ) * (7 * δ)) := by rw [div_one]; exact hpow_sub
    _ ≤ C_p * L ^ (-(1 / 2 : ℝ)) := by
        dsimp [C_p, δ]
        nlinarith [𝓆                    hL0 (-(1 / 2 : ℝ))]

set_option maxHeartbeats 800000 in
/-- Uniform asymptotic for `TS S (R N) (k + l) / (L N)^(k + 2*l)` across all `S ∈ T N`. -/
lemma TS_uniform_asymp {η r : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hr0 : 0 < r)
    {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    ∃ E_B : ℕ → ℝ, Tendsto E_B atTop (𝓝 0) ∧
      ∀ᶠ N : ℕ in atTop, ∀ S ∈ (𝒱          1 ⌊η * 𝒜        (N : ℝ)⌋₊).powersetCard k,
        |TS S ((N : ℝ) ^ r) (k + l) / (𝒜        ((N : ℝ) ^ r)) ^ (k + 2 * l) -
          ((𝕃          (2 * l) l : ℝ) / ((k + 2 * l).factorial : ℝ)) * singNat S| ≤ E_B N := by
  let h : ℕ → ℕ := fun N => ⌊η * 𝒜        (N : ℝ)⌋₊
  let R : ℕ → ℝ := fun N => (N : ℝ) ^ r
  let L : ℕ → ℝ := fun N => 𝒜        (R N)
  let c_kl : ℝ := (𝕃          (2 * l) l : ℝ) / ((k + 2 * l).factorial : ℝ)
  have hk1 : 1 ≤ k := hk
  have hl1 : 1 ≤ l := hl
  obtain ⟨C_z, hCz_pos, hzeta_bd⟩ := zeta_vertical_line_bounds
  obtain ⟨C_m, hCm_pos, hlog_bd⟩ := log_pow_le_one_add_sq_rpow_eighth (11 * k)
  obtain ⟨C_p, hCp_pos, L_p, hLp_ge4, hpole_box⟩ := poleFactor_pow_sub_box (k := k)
  -- Integrable 1D and 2D dominators
  have hu_inv : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have hp_inv : Integrable (fun p : ℝ × ℝ => 𝒞        2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) volume :=
    (hu_inv.mul_prod hu_inv).const_mul (𝒞        2)
  have hu_34 : Integrable (fun u : ℝ => (1 + u ^ 2) ^ (-(3 / 4 : ℝ))) volume :=
    integrable_one_add_sq_rpow_neg_three_fourths
  have hp_34 : Integrable (fun p : ℝ × ℝ => (1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))) volume :=
    hu_34.mul_prod hu_34
  let I_inv : ℝ := ∫ p : ℝ × ℝ, 𝒞        2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)
  let I_34 : ℝ := ∫ p : ℝ × ℝ, (1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))
  have hI_inv_nn : 0 ≤ I_inv := integral_nonneg fun p => by positivity
  have hI_34_nn : 0 ≤ I_34 := integral_nonneg fun p => by positivity
  -- Integrability and integral of `Psi0 k l`
  have hK0_norm : ∀ p : ℝ × ℝ,
      ‖𝒦           (wC p.1 + wC p.2) / ((wC p.1 * wC p.2) ^ (l + 1))‖ ≤
        𝒞        2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
    intro p
    have heq : 𝒦           (wC p.1 + wC p.2) / ((wC p.1 * wC p.2) ^ (l + 1)) =
        (𝒦           (wC p.1) / (wC p.1) ^ (l + 1)) * (𝒦           (wC p.2) / (wC p.2) ^ (l + 1)) := by
      rw [𝓘              , mul_pow]; ring
    rw [heq, norm_mul]
    calc ‖𝒦           (wC p.1) / (wC p.1) ^ (l + 1)‖ * ‖𝒦           (wC p.2) / (wC p.2) ^ (l + 1)‖
        ≤ (𝒞        1 * (1 + p.1 ^ 2)⁻¹) * (𝒞        1 * (1 + p.2 ^ 2)⁻¹) :=
          mul_le_mul (norm_exp_div_wC_pow_le hl1 p.1) (norm_exp_div_wC_pow_le hl1 p.2)
            (norm_nonneg _) (by positivity)
      _ = 𝒞        2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
          rw [show 𝒞        2 = 𝒞        1 * 𝒞        1 by rw [← 𝓵           ]; norm_num]; ring
  have hPsi0_norm : ∀ p : ℝ × ℝ, ‖Psi0 k l p‖ ≤ 𝒞        2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
    intro p
    have heq : Psi0 k l p = (1 / (wC p.1 + wC p.2) ^ k) *
        (𝒦           (wC p.1 + wC p.2) / ((wC p.1 * wC p.2) ^ (l + 1))) := by
      unfold Psi0; simp only [div_eq_mul_inv, mul_inv, one_mul]; ring
    rw [heq, norm_mul, norm_div, norm_one, norm_pow]
    have hre : (wC p.1 + wC p.2).re = 2 := by simp [wC]; norm_num
    have hge1 : 1 ≤ ‖wC p.1 + wC p.2‖ := by
      have := 𝓪                  (wC p.1 + wC p.2); linarith
    have hinv_le1 : 1 / ‖wC p.1 + wC p.2‖ ^ k ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hge1) (by positivity)
    exact (mul_le_of_le_one_left (norm_nonneg _) hinv_le1).trans (hK0_norm p)
  have hPsi0_int : Integrable (Psi0 k l) volume := by
    refine Integrable.mono' hp_inv (Continuous.aestronglyMeasurable ?_) (Eventually.of_forall hPsi0_norm)
    unfold Psi0 wC
    refine Continuous.div (by fun_prop) (by fun_prop) fun p => mul_ne_zero (pow_ne_zero k ?_) (pow_ne_zero (l + 1) ?_)
    · intro h0; have := congrArg 𝔥          h0; simp at this
    · exact mul_ne_zero (wC_ne_zero p.1) (wC_ne_zero p.2)
  have hPsi0_eval : (((2 * Real.pi) ^ 2)⁻¹ : ℂ) * (∫ p : ℝ × ℝ, Psi0 k l p) = (c_kl : ℂ) := by
    rw [Measure.volume_eq_prod, integral_prod (Psi0 k l) hPsi0_int]
    dsimp only [Psi0, wC, c_kl]
    push_cast
    exact double_perron_beta_const hk1 hl1
  -- Asymptotic filters as `N → ∞`
  have hlogN_top : Tendsto (fun N : ℕ => 𝒜        (N : ℝ)) atTop atTop :=
    𝓡.comp                      tendsto_natCast_atTop_atTop
  have hL_ev_eq : ∀ᶠ N : ℕ in atTop, L N = r * 𝒜        (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with N hN1
    dsimp [L, R]
    rw [𝕛             (by exact_mod_cast hN1 : (0 : ℝ) < N)]
  have hL_top : Tendsto L atTop atTop :=
    (hlogN_top.const_mul_atTop hr0).congr' (hL_ev_eq.mono fun _ h => h.symm)
  have hh_top : Tendsto h atTop atTop :=
    tendsto_nat_floor_atTop.comp (hlogN_top.const_mul_atTop hη0)
  -- Growth bound on `M_G (h N)`, `Real.log (h N)`, `qC (h N)` by `(L N) ^ (1 / 16 : ℝ)`
  let a_G : ℝ := 9 * (k : ℝ) * 𝒞        1
  let K_M : ℝ := OAI.LargePrimeGaps.qM (3 * k)
  let C_lip : ℝ := 𝒞        (9 * (k : ℝ)) * ((3 + 12 * 𝒞        3) * (k : ℝ))
  have h_log_pow_o : Tendsto (fun y : ℕ => 𝒞        (a_G + 1) * (𝒜        (y : ℝ)) ^ a_G / (y : ℝ) ^ (1 / 16 : ℝ))
      atTop (𝓝 0) := by
    simpa [mul_div_assoc] using (OAI.LargePrimeGaps.qck a_G (s := 1 / 16) (by norm_num)).const_mul (𝒞        (a_G + 1))
  have h_log1_o : Tendsto (fun y : ℕ => 𝒜        (y : ℝ) / (y : ℝ) ^ (1 / 16 : ℝ)) atTop (𝓝 0) := by
    simpa using OAI.LargePrimeGaps.qck 1 (s := 1 / 16) (by norm_num)
  have hev_y : ∀ᶠ y : ℕ in atTop,
      𝒞        (9 * (k : ℝ) * OAI.LargePrimeGaps.qC y + K_M / (y : ℝ)) ≤ (y : ℝ) ^ (1 / 16 : ℝ) ∧
        𝒜        (y : ℝ) ≤ (y : ℝ) ^ (1 / 16 : ℝ) ∧
        OAI.LargePrimeGaps.qC y ≤ 𝒞        1 * (y : ℝ) ^ (1 / 16 : ℝ) ∧
        𝒞        (K_M / (y : ℝ)) - 1 ≤ 2 * K_M / (y : ℝ) := by
    have hlog_y_top := 𝓡.comp                      (tendsto_natCast_atTop_atTop (R := ℝ))
    filter_upwards [OAI.LargePrimeGaps.qc5, hlog_y_top.eventually_ge_atTop 1,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max K_M 2),
      h_log_pow_o.eventually (Iio_mem_nhds zero_lt_one),
      h_log1_o.eventually (Iio_mem_nhds zero_lt_one)] with y hqc5 hlogy1 hy_ge ho1 ho2
    change 1 ≤ 𝒜        (y : ℝ) at hlogy1
    have hy0 : (0 : ℝ) < y := lt_of_lt_of_le zero_lt_two ((le_max_right _ _).trans hy_ge)
    have hy_rpow_pos : 0 < (y : ℝ) ^ (1 / 16 : ℝ) := 𝓆                    hy0 _
    have hKM0 : 0 ≤ K_M := OAI.LargePrimeGaps.qbp (3 * k)
    have hKMy_le1 : K_M / (y : ℝ) ≤ 1 := (div_le_one hy0).mpr ((le_max_left _ _).trans hy_ge)
    have hqC_le1 : OAI.LargePrimeGaps.qC y ≤ 𝒞        1 * (1 + 𝒜        (𝒜        (y : ℝ))) := by
      simpa only [OAI.LargePrimeGaps.qe6] using hqc5
    have hll_le : 1 + 𝒜        (𝒜        (y : ℝ)) ≤ 𝒜        (y : ℝ) := by
      linarith [𝓢                          (show 0 < 𝒜        (y : ℝ) by linarith)]
    have hqC_le_log : OAI.LargePrimeGaps.qC y ≤ 𝒞        1 * 𝒜        (y : ℝ) :=
      hqC_le1.trans (mul_le_mul_of_nonneg_left hll_le (𝓙            1).le)
    have hlog_le_rpow : 𝒜        (y : ℝ) ≤ (y : ℝ) ^ (1 / 16 : ℝ) :=
      ((div_lt_one hy_rpow_pos).mp ho2).le
    have hexp_le : 𝒞        (9 * (k : ℝ) * OAI.LargePrimeGaps.qC y + K_M / (y : ℝ)) ≤ (y : ℝ) ^ (1 / 16 : ℝ) := by
      have h1 : 𝒞        (9 * (k : ℝ) * OAI.LargePrimeGaps.qC y + K_M / (y : ℝ)) ≤
          𝒞        (a_G + 1) * (𝒜        (y : ℝ)) ^ a_G := by
        calc 𝒞        (9 * (k : ℝ) * OAI.LargePrimeGaps.qC y + K_M / (y : ℝ))
            ≤ 𝒞        (9 * (k : ℝ) * (𝒞        1 * (1 + 𝒜        (𝒜        (y : ℝ)))) + 1) := by gcongr
          _ = 𝒞        (a_G + 1) * (𝒜        (y : ℝ)) ^ a_G := by
              rw [𝓶                    (show 0 < 𝒜        (y : ℝ) by linarith), ← 𝓵           ]
              congr 1; dsimp [a_G]; ring
      exact h1.trans ((div_lt_one hy_rpow_pos).mp ho1).le
    refine ⟨hexp_le, hlog_le_rpow, hqC_le_log.trans (mul_le_mul_of_nonneg_left hlog_le_rpow (𝓙            1).le), ?_⟩
    exact (OAI.LargePrimeGaps.qkL (by positivity) hKMy_le1).trans_eq (by ring)
  -- Define explicit constant `C_tot` so `E_B N := C_tot * (L N) ^ (-(1 / 16 : ℝ))`
  let A_scale : ℝ := (1 / r) ^ (1 / 16 : ℝ)
  let B_tail_coeff : ℝ := A_scale * (C_z ^ (3 * k) * C_m ^ 2 * 𝒞        2 + 𝒞        2) * I_34
  let B_box1_coeff : ℝ := A_scale * C_p * I_inv
  let B_box2_coeff : ℝ := (A_scale ^ 3 * C_lip * 4 * 𝒞        1 + A_scale * (8 * r / η) * K_M) * I_inv
  let C_tot : ℝ := B_tail_coeff + B_box1_coeff + B_box2_coeff + 1
  let E_B : ℕ → ℝ := fun N => C_tot * (L N) ^ (-(1 / 16 : ℝ))
  have hEB_tend : Tendsto E_B atTop (𝓝 0) := by
    simpa [E_B] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 16)).comp hL_top).const_mul C_tot
  refine ⟨E_B, hEB_tend, ?_⟩
  filter_upwards [hL_ev_eq, hL_top.eventually_ge_atTop (max L_p (max 4 (2 * r / η))),
    hh_top.eventually_ge_atTop 2, hh_top.eventually hev_y, eventually_ge_atTop 2] with
    N hL_eq hL_big hh2 hy_bds hN2 S hS
  have hL_ge_Lp : L_p ≤ L N := (le_max_left _ _).trans hL_big
  have hL_ge4 : 4 ≤ L N := ((le_max_left _ _).trans (le_max_right _ _)).trans hL_big
  have hL0 : 0 < L N := by linarith
  have hR_gt1 : 1 < R N := Real.one_lt_rpow (by exact_mod_cast (show 1 < N by omega)) hr0
  have hh1 : 1 ≤ h N := by omega
  -- Relate `h N` and `L N`: `(η / (2 * r)) * L N ≤ h N ≤ (1 / r) * L N`
  have hh_le_L : (h N : ℝ) ≤ (1 / r) * L N := by
    have h1 : (h N : ℝ) ≤ η * 𝒜        (N : ℝ) :=
      𝔫            (mul_nonneg hη0.le (𝒳               (by exact_mod_cast (show 1 ≤ N by omega))))
    have h2 : η * 𝒜        (N : ℝ) ≤ 1 * 𝒜        (N : ℝ) :=
      mul_le_mul_of_nonneg_right hη1 (𝒳               (by exact_mod_cast (show 1 ≤ N by omega)))
    rw [hL_eq]; field_simp; linarith
  have hh_ge_L : (η / (2 * r)) * L N ≤ (h N : ℝ) := by
    have hlt : η * 𝒜        (N : ℝ) < (h N : ℝ) + 1 := 𝔣                    (η * 𝒜        (N : ℝ))
    have h1 : η * 𝒜        (N : ℝ) - 1 ≤ (h N : ℝ) := by linarith
    have h2r : 2 * r / η ≤ L N := ((le_max_right _ _).trans (le_max_right _ _)).trans hL_big
    have h1_le_half : 1 ≤ (η / (2 * r)) * L N := by
      have hpos : 0 < 2 * r / η := by positivity
      calc (1 : ℝ) = (η / (2 * r)) * (2 * r / η) := by field_simp
        _ ≤ (η / (2 * r)) * L N := mul_le_mul_of_nonneg_left h2r (by positivity)
    have heq_eta : η * 𝒜        (N : ℝ) = (η / r) * L N := by rw [hL_eq]; field_simp
    have hdouble : (η / r) * L N = 2 * ((η / (2 * r)) * L N) := by ring
    linarith
  have hh_rpow_le : (h N : ℝ) ^ (1 / 16 : ℝ) ≤ A_scale * (L N) ^ (1 / 16 : ℝ) := by
    calc (h N : ℝ) ^ (1 / 16 : ℝ) ≤ ((1 / r) * L N) ^ (1 / 16 : ℝ) :=
          𝔡                 (𝒸               _) hh_le_L (by norm_num)
      _ = A_scale * (L N) ^ (1 / 16 : ℝ) := 𝕼             (by positivity) hL0.le
  obtain ⟨hMG_le, hlogh_le, hqC_le, hexp_KM_le⟩ := hy_bds
  have hMG_L : 𝒞        (9 * (k : ℝ) * OAI.LargePrimeGaps.qC (h N) + K_M / (h N : ℝ)) ≤
      A_scale * (L N) ^ (1 / 16 : ℝ) := hMG_le.trans hh_rpow_le
  -- Pointwise bound and integrability of `PsiL S k l (L N)`
  have hPsiL_pt_bd : ∀ p : ℝ × ℝ, ‖PsiL S k l (L N) p‖ ≤
      (A_scale * (L N) ^ (1 / 16 : ℝ)) * C_z ^ (3 * k) * C_m ^ 2 * 𝒞        2 *
        ((1 + p.1 ^ 2) ^ (-(7 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(7 / 8 : ℝ))) := by
    intro p
    unfold PsiL
    rw [norm_mul, norm_mul, norm_pow]
    have hz_nn : ∀ i : Fin 2, 0 ≤ (![wC p.1 / (L N : ℂ), wC p.2 / (L N : ℂ)] i).re := by
      intro i; fin_cases i
      · have : wC p.1 / (L N : ℂ) = ((1 / L N : ℝ) : ℂ) + Complex.I * ((p.1 / L N : ℝ) : ℂ) := by
          dsimp [wC]; push_cast; field_simp
        simp [this]; positivity
      · have : wC p.2 / (L N : ℂ) = ((1 / L N : ℝ) : ℂ) + Complex.I * ((p.2 / L N : ℝ) : ℂ) := by
          dsimp [wC]; push_cast; field_simp
        simp [this]; positivity
    have hG_bd : ‖globalG S k ![wC p.1 / (L N : ℂ), wC p.2 / (L N : ℂ)]‖ ≤ A_scale * (L N) ^ (1 / 16 : ℝ) :=
      (globalG_bounds hh2 hS _ hz_nn).1.trans hMG_L
    obtain ⟨hz1_bd, hzs_bd⟩ := hzeta_bd (by linarith : 2 ≤ L N)
    have hpole_bd : ‖poleFactor (L N) p.1 p.2‖ ≤
        C_z ^ 3 * (𝒜        (|p.1| + 4)) ^ 11 * (𝒜        (|p.2| + 4)) ^ 11 := by
      unfold poleFactor
      rw [norm_mul, norm_mul]
      calc ‖riemannZeta (1 + ((1 : ℂ) + Complex.I * p.1) / L N + ((1 : ℂ) + Complex.I * p.2) / L N) / (L N : ℂ)‖ *
            ‖((((1 : ℂ) + Complex.I * p.1) / L N) * riemannZeta (1 + ((1 : ℂ) + Complex.I * p.1) / L N))⁻¹‖ *
            ‖((((1 : ℂ) + Complex.I * p.2) / L N) * riemannZeta (1 + ((1 : ℂ) + Complex.I * p.2) / L N))⁻¹‖
          ≤ (C_z * 𝒜        (|p.1| + 4) * 𝒜        (|p.2| + 4)) *
              (C_z * (𝒜        (|p.1| + 4)) ^ 10) * (C_z * (𝒜        (|p.2| + 4)) ^ 10) := by
            have b1 := hzs_bd p.1 p.2
            have b2 := hz1_bd p.1
            have b3 := hz1_bd p.2
            have hlog1 : 0 ≤ 𝒜        (|p.1| + 4) := 𝒳               (by linarith [abs_nonneg p.1])
            have hlog2 : 0 ≤ 𝒜        (|p.2| + 4) := 𝒳               (by linarith [abs_nonneg p.2])
            exact mul_le_mul (mul_le_mul b1 b2 (norm_nonneg _) (by positivity)) b3 (norm_nonneg _) (by positivity)
        _ = C_z ^ 3 * (𝒜        (|p.1| + 4)) ^ 11 * (𝒜        (|p.2| + 4)) ^ 11 := by ring
    have hpole_k : ‖poleFactor (L N) p.1 p.2‖ ^ k ≤
        C_z ^ (3 * k) * (C_m * (1 + p.1 ^ 2) ^ (1 / 8 : ℝ)) * (C_m * (1 + p.2 ^ 2) ^ (1 / 8 : ℝ)) := by
      calc ‖poleFactor (L N) p.1 p.2‖ ^ k
          ≤ (C_z ^ 3 * (𝒜        (|p.1| + 4)) ^ 11 * (𝒜        (|p.2| + 4)) ^ 11) ^ k :=
            pow_le_pow_left₀ (norm_nonneg _) hpole_bd k
        _ = C_z ^ (3 * k) * (𝒜        (|p.1| + 4)) ^ (11 * k) * (𝒜        (|p.2| + 4)) ^ (11 * k) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        _ ≤ C_z ^ (3 * k) * (C_m * (1 + p.1 ^ 2) ^ (1 / 8 : ℝ)) * (C_m * (1 + p.2 ^ 2) ^ (1 / 8 : ℝ)) := by
            have hlog1 : 0 ≤ (𝒜        (|p.1| + 4)) ^ (11 * k) := pow_nonneg (𝒳               (by linarith [abs_nonneg p.1])) _
            have hlog2 : 0 ≤ (𝒜        (|p.2| + 4)) ^ (11 * k) := pow_nonneg (𝒳               (by linarith [abs_nonneg p.2])) _
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hlog_bd p.1) (by positivity)) (hlog_bd p.2) hlog2 (by positivity)
    have hrpow_78 : ∀ u : ℝ, (1 + u ^ 2) ^ (1 / 8 : ℝ) * (1 + u ^ 2)⁻¹ = (1 + u ^ 2) ^ (-(7 / 8 : ℝ)) := by
      intro u
      rw [← 𝓑                 (1 + u ^ 2), ← 𝓔             (by positivity)]
      norm_num
    calc ‖globalG S k ![wC p.1 / (L N : ℂ), wC p.2 / (L N : ℂ)]‖ *
          ‖poleFactor (L N) p.1 p.2‖ ^ k *
          ‖𝒦           (wC p.1 + wC p.2) / (wC p.1 * wC p.2) ^ (l + 1)‖
        ≤ (A_scale * (L N) ^ (1 / 16 : ℝ)) *
            (C_z ^ (3 * k) * (C_m * (1 + p.1 ^ 2) ^ (1 / 8 : ℝ)) * (C_m * (1 + p.2 ^ 2) ^ (1 / 8 : ℝ))) *
            (𝒞        2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) :=
          mul_le_mul (mul_le_mul hG_bd hpole_k (by positivity) (by positivity)) (hK0_norm p) (norm_nonneg _) (by positivity)
      _ = (A_scale * (L N) ^ (1 / 16 : ℝ)) * C_z ^ (3 * k) * C_m ^ 2 * 𝒞        2 *
            (((1 + p.1 ^ 2) ^ (1 / 8 : ℝ) * (1 + p.1 ^ 2)⁻¹) * ((1 + p.2 ^ 2) ^ (1 / 8 : ℝ) * (1 + p.2 ^ 2)⁻¹)) := by ring
      _ = _ := by rw [hrpow_78 p.1, hrpow_78 p.2]
  -- Continuity / measurability of `PsiL` to get `Integrable (PsiL S k l (L N)) volume`
  have hPsiL_int : Integrable (PsiL S k l (L N)) volume := by
    -- We ALREADY know `PsiL S k l (L N) p = (L N : ℂ) ^ k * ∑' d, F d p` from `TS_eq_double_perron`'s `hasSum_integral_of_summable_integral_norm`!
    -- Even faster: dominate by `hp_34.const_mul _` and check `Continuous (PsiL S k l (L N))`!
    have hdom_PsiL : Integrable (fun p : ℝ × ℝ =>
        ((A_scale * (L N) ^ (1 / 16 : ℝ)) * C_z ^ (3 * k) * C_m ^ 2 * 𝒞        2) *
          ((1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ)))) volume :=
      hp_34.const_mul _
    -- Avoid proving continuity of `globalG` directly: use `hasSum_integral_of_summable_integral_norm`!
    let m := k + l
    have hm : 1 ≤ m := by omega
    let K1 : ℝ → ℂ := fun u => 𝒦           (wC u) / (wC u) ^ (m + 1)
    let F : (ℕ × ℕ) → (ℝ × ℝ) → ℂ := fun d p =>
      sqfreePairTerm S ![wC p.1 / (L N : ℂ), wC p.2 / (L N : ℂ)] d * (K1 p.1 * K1 p.2)
    let z_real : Fin 2 → ℂ := ![((1 / L N : ℝ) : ℂ), ((1 / L N : ℝ) : ℂ)]
    have hz_re : ∀ p : ℝ × ℝ, (wC p.1 / (L N : ℂ)).re = 1 / L N ∧ (wC p.2 / (L N : ℂ)).re = 1 / L N := by
      intro p
      have h1 : wC p.1 / (L N : ℂ) = ((1 / L N : ℝ) : ℂ) + Complex.I * ((p.1 / L N : ℝ) : ℂ) := by
        dsimp [wC]; push_cast; field_simp
      have h2 : wC p.2 / (L N : ℂ) = ((1 / L N : ℝ) : ℂ) + Complex.I * ((p.2 / L N : ℝ) : ℂ) := by
        dsimp [wC]; push_cast; field_simp
      rw [h1, h2]; simp
    have hK_norm : ∀ p : ℝ × ℝ, ‖K1 p.1 * K1 p.2‖ ≤ 𝒞        2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
      intro p; rw [norm_mul]
      calc ‖K1 p.1‖ * ‖K1 p.2‖
          ≤ (𝒞        1 * (1 + p.1 ^ 2)⁻¹) * (𝒞        1 * (1 + p.2 ^ 2)⁻¹) :=
            mul_le_mul (norm_exp_div_wC_pow_le hm p.1) (norm_exp_div_wC_pow_le hm p.2) (norm_nonneg _) (by positivity)
        _ = 𝒞        2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹) := by
            rw [show 𝒞        2 = 𝒞        1 * 𝒞        1 by rw [← 𝓵           ]; norm_num]; ring
    have hF_meas : ∀ d : ℕ × ℕ, AEStronglyMeasurable (F d) volume := by
      intro d
      by_cases hd : Squarefree d.1 ∧ Squarefree d.2
      · refine Continuous.aestronglyMeasurable ?_
        have hd1_ne : (d.1 : ℂ) ≠ 0 := 𝓥.mpr                hd.1.ne_zero
        have hd2_ne : (d.2 : ℂ) ≠ 0 := 𝓥.mpr                hd.2.ne_zero
        have hF_eq : F d = fun p : ℝ × ℝ =>
            ((μ d.1 : ℂ) * (μ d.2 : ℂ) * (nuProd S (Nat.lcm d.1 d.2) : ℂ) / (Nat.lcm d.1 d.2 : ℂ)) *
              𝒦           (𝕆           (d.1 : ℂ) * -(wC p.1 / (L N : ℂ))) *
              𝒦           (𝕆           (d.2 : ℂ) * -(wC p.2 / (L N : ℂ))) *
              (K1 p.1 * K1 p.2) := by
          ext p; dsimp [F, sqfreePairTerm]
          rw [if_pos hd, 𝓇                           hd1_ne, 𝓇                           hd2_ne]
        rw [hF_eq]; dsimp [K1, wC]
        refine Continuous.mul (by fun_prop) (Continuous.mul ?_ ?_)
        · exact Continuous.div (by fun_prop) (by fun_prop) fun p => pow_ne_zero (m + 1) (wC_ne_zero p.1)
        · exact Continuous.div (by fun_prop) (by fun_prop) fun p => pow_ne_zero (m + 1) (wC_ne_zero p.2)
      · have h0 : F d = 0 := by ext p; simp [F, sqfreePairTerm, hd]
        rw [h0]; exact aestronglyMeasurable_const
    have hPsiL_meas : AEStronglyMeasurable (PsiL S k l (L N)) volume := by
      have htsum_meas : AEStronglyMeasurable (fun p : ℝ × ℝ => (L N : ℂ) ^ k * ∑' d : ℕ × ℕ, F d p) volume :=
        ((AEMeasurable.tsum fun d => (hF_meas d).aemeasurable).aestronglyMeasurable).const_mul _
      refine htsum_meas.congr (Eventually.of_forall fun p => ?_)
      dsimp [F]; rw [tsum_mul_right]
      have heul := (sqfree_pair_euler_eq hh1 hS (one_div_pos.mpr hL0)
        (z := ![wC p.1 / (L N : ℂ), wC p.2 / (L N : ℂ)])
        (fun i => by fin_cases i <;> simp [(hz_re p).1, (hz_re p).2])).2
      rw [heul]; simp only [𝕎                   , 𝕔                  ]
      unfold PsiL poleFactor K1
      have hw1_ne : wC p.1 ≠ 0 := wC_ne_zero p.1
      have hw2_ne : wC p.2 ≠ 0 := wC_ne_zero p.2
      have hLc_ne : (L N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL0.ne'
      have hζ1_ne : riemannZeta (1 + wC p.1 / (L N : ℂ)) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp [(hz_re p).1]; positivity)
      have hζ2_ne : riemannZeta (1 + wC p.2 / (L N : ℂ)) ≠ 0 :=
        riemannZeta_ne_zero_of_one_le_re (by simp [(hz_re p).2]; positivity)
      have hpole_id : (L N : ℂ) * (riemannZeta (1 + wC p.1 / (L N : ℂ) + wC p.2 / (L N : ℂ)) /
          (riemannZeta (1 + wC p.1 / (L N : ℂ)) * riemannZeta (1 + wC p.2 / (L N : ℂ)))) =
          ((riemannZeta (1 + ((1 : ℂ) + Complex.I * p.1) / L N + ((1 : ℂ) + Complex.I * p.2) / L N) / (L N : ℂ)) *
            ((((1 : ℂ) + Complex.I * p.1) / L N) * riemannZeta (1 + ((1 : ℂ) + Complex.I * p.1) / L N))⁻¹ *
            ((((1 : ℂ) + Complex.I * p.2) / L N) * riemannZeta (1 + ((1 : ℂ) + Complex.I * p.2) / L N))⁻¹) *
            (wC p.1 * wC p.2) := by
        change (L N : ℂ) * (riemannZeta (1 + wC p.1 / (L N : ℂ) + wC p.2 / (L N : ℂ)) /
          (riemannZeta (1 + wC p.1 / (L N : ℂ)) * riemannZeta (1 + wC p.2 / (L N : ℂ)))) =
          ((riemannZeta (1 + wC p.1 / (L N : ℂ) + wC p.2 / (L N : ℂ)) / (L N : ℂ)) *
            ((wC p.1 / (L N : ℂ)) * riemannZeta (1 + wC p.1 / (L N : ℂ)))⁻¹ *
            ((wC p.2 / (L N : ℂ)) * riemannZeta (1 + wC p.2 / (L N : ℂ)))⁻¹) *
            (wC p.1 * wC p.2)
        field_simp
      have hm_split : m + 1 = k + (l + 1) := by dsimp [m]; omega
      rw [hm_split, pow_add (wC p.1) k (l + 1), pow_add (wC p.2) k (l + 1), 𝓘              ]
      calc (L N : ℂ) ^ k * (globalG S k ![wC p.1 / (L N : ℂ), wC p.2 / (L N : ℂ)] *
              (riemannZeta (1 + wC p.1 / (L N : ℂ) + wC p.2 / (L N : ℂ)) /
                (riemannZeta (1 + wC p.1 / (L N : ℂ)) * riemannZeta (1 + wC p.2 / (L N : ℂ)))) ^ k *
              ((𝒦           (wC p.1) / (wC p.1 ^ k * wC p.1 ^ (l + 1))) *
                (𝒦           (wC p.2) / (wC p.2 ^ k * wC p.2 ^ (l + 1)))))
          = globalG S k ![wC p.1 / (L N : ℂ), wC p.2 / (L N : ℂ)] *
              ((L N : ℂ) * (riemannZeta (1 + wC p.1 / (L N : ℂ) + wC p.2 / (L N : ℂ)) /
                (riemannZeta (1 + wC p.1 / (L N : ℂ)) * riemannZeta (1 + wC p.2 / (L N : ℂ))))) ^ k *
              ((𝒦           (wC p.1) * 𝒦           (wC p.2)) /
                ((wC p.1 * wC p.2) ^ k * (wC p.1 * wC p.2) ^ (l + 1))) := by
            simp only [mul_pow]; ring
        _ = _ := by
            rw [hpole_id, mul_pow]
            have hwk_ne : (wC p.1 * wC p.2) ^ k ≠ 0 := pow_ne_zero k (mul_ne_zero hw1_ne hw2_ne)
            have hwl_ne : (wC p.1 * wC p.2) ^ (l + 1) ≠ 0 := pow_ne_zero (l + 1) (mul_ne_zero hw1_ne hw2_ne)
            field_simp
    refine Integrable.mono' hdom_PsiL hPsiL_meas (Eventually.of_forall fun p => ?_)
    refine (hPsiL_pt_bd p).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul
      (𝒯                                (le_add_of_nonneg_right (sq_nonneg p.1)) (by norm_num))
      (𝒯                                (le_add_of_nonneg_right (sq_nonneg p.2)) (by norm_num))
      (by positivity) (by positivity)
  -- Split `ℝ × ℝ` into `B_U` and `B_Uᶜ`
  let U : ℝ := 𝓣         (L N)
  let B_U : Set (ℝ × ℝ) := Icc (-U) U ×ˢ Icc (-U) U
  have hBU_meas : MeasurableSet B_U := measurableSet_Icc.prod measurableSet_Icc
  -- Bound `singNat S`
  have hS_card : S.card = k := (𝓒.mp                       hS).2
  have hsing_le : singNat S ≤ A_scale * (L N) ^ (1 / 16 : ℝ) := by
    have h0 := (globalG_bounds hh2 hS (fun _ => 0) (by simp)).1.trans hMG_L
    rw [globalG_zero_eq_singNat hS_card, 𝒰                , 𝒪               ,
      abs_of_nonneg (singNat_nonneg S)] at h0
    exact h0
  -- Tail factor on `B_Uᶜ`
  have htail_rpow : ∀ p ∈ B_Uᶜ,
      (1 + p.1 ^ 2) ^ (-(7 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(7 / 8 : ℝ)) ≤
        (L N) ^ (-(1 / 8 : ℝ)) * ((1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))) := by
    intro p hp
    have hsplit : ∀ u : ℝ, (1 + u ^ 2) ^ (-(7 / 8 : ℝ)) =
        (1 + u ^ 2) ^ (-(1 / 8 : ℝ)) * (1 + u ^ 2) ^ (-(3 / 4 : ℝ)) := by
      intro u; rw [← 𝓔             (by positivity)]; norm_num
    rw [hsplit p.1, hsplit p.2]
    have hprod_eq : ((1 + p.1 ^ 2) ^ (-(1 / 8 : ℝ)) * (1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ))) *
        ((1 + p.2 ^ 2) ^ (-(1 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))) =
        ((1 + p.1 ^ 2) ^ (-(1 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(1 / 8 : ℝ))) *
          ((1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))) := by ring
    rw [hprod_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hnot : ¬ (|p.1| ≤ U ∧ |p.2| ≤ U) := by
      intro habs
      exact hp ⟨abs_le.mp habs.1, abs_le.mp habs.2⟩
    rw [not_and_or, not_le, not_le] at hnot
    rcases hnot with hp1 | hp2
    · have hsq_gt : L N ≤ 1 + p.1 ^ 2 := by
        have h1 : U ^ 2 < |p.1| ^ 2 := sq_lt_sq' (by linarith [ċ                (L N)]) hp1
        rw [𝖁            hL0.le, sq_abs] at h1; linarith
      have hr1 : (1 + p.1 ^ 2) ^ (-(1 / 8 : ℝ)) ≤ (L N) ^ (-(1 / 8 : ℝ)) :=
        𝔄                           hL0 hsq_gt (by norm_num)
      have hr2 : (1 + p.2 ^ 2) ^ (-(1 / 8 : ℝ)) ≤ 1 :=
        𝒹                                    (le_add_of_nonneg_right (sq_nonneg p.2)) (by norm_num)
      exact (mul_le_of_le_one_right (by positivity) hr2).trans hr1
    · have hsq_gt : L N ≤ 1 + p.2 ^ 2 := by
        have h1 : U ^ 2 < |p.2| ^ 2 := sq_lt_sq' (by linarith [ċ                (L N)]) hp2
        rw [𝖁            hL0.le, sq_abs] at h1; linarith
      have hr2 : (1 + p.2 ^ 2) ^ (-(1 / 8 : ℝ)) ≤ (L N) ^ (-(1 / 8 : ℝ)) :=
        𝔄                           hL0 hsq_gt (by norm_num)
      have hr1 : (1 + p.1 ^ 2) ^ (-(1 / 8 : ℝ)) ≤ 1 :=
        𝒹                                    (le_add_of_nonneg_right (sq_nonneg p.1)) (by norm_num)
      exact (mul_le_of_le_one_left (by positivity) hr1).trans hr2
  -- Tail integral bound
  have hD_int_all : Integrable (fun p => PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p) volume :=
    hPsiL_int.sub (hPsi0_int.const_mul _)
  have hInt_tail : ‖∫ p in B_Uᶜ, (PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p)‖ ≤
      B_tail_coeff * (L N) ^ (-(1 / 16 : ℝ)) := by
    let C_tail_N : ℝ := A_scale * (C_z ^ (3 * k) * C_m ^ 2 * 𝒞        2 + 𝒞        2) * (L N) ^ (-(1 / 16 : ℝ))
    have hpt_tail : ∀ p ∈ B_Uᶜ,
        ‖PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p‖ ≤
          C_tail_N * ((1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))) := by
      intro p hp
      have h1 := hPsiL_pt_bd p
      have hsing_Psi0 : ‖(singNat S : ℂ) * Psi0 k l p‖ ≤
          (A_scale * (L N) ^ (1 / 16 : ℝ)) * 𝒞        2 *
            ((1 + p.1 ^ 2) ^ (-(7 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(7 / 8 : ℝ))) := by
        rw [norm_mul, 𝒰                , 𝒪               , abs_of_nonneg (singNat_nonneg S)]
        have h_inv_78 : ∀ u : ℝ, (1 + u ^ 2)⁻¹ ≤ (1 + u ^ 2) ^ (-(7 / 8 : ℝ)) := by
          intro u; rw [← 𝓑                ]
          exact 𝒯                                (le_add_of_nonneg_right (sq_nonneg u)) (by norm_num)
        have hPsi0_78 : ‖Psi0 k l p‖ ≤ 𝒞        2 * ((1 + p.1 ^ 2) ^ (-(7 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(7 / 8 : ℝ))) :=
          (hPsi0_norm p).trans (mul_le_mul_of_nonneg_left
            (mul_le_mul (h_inv_78 p.1) (h_inv_78 p.2) (by positivity) (by positivity)) (𝓙            2).le)
        calc singNat S * ‖Psi0 k l p‖
            ≤ (A_scale * (L N) ^ (1 / 16 : ℝ)) *
                (𝒞        2 * ((1 + p.1 ^ 2) ^ (-(7 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(7 / 8 : ℝ)))) :=
              mul_le_mul hsing_le hPsi0_78 (norm_nonneg _) (by positivity)
          _ = _ := by ring
      have hsum_78 : ‖PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p‖ ≤
          (A_scale * (C_z ^ (3 * k) * C_m ^ 2 * 𝒞        2 + 𝒞        2) * (L N) ^ (1 / 16 : ℝ)) *
            ((1 + p.1 ^ 2) ^ (-(7 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(7 / 8 : ℝ))) := by
        calc ‖PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p‖
            ≤ ‖PsiL S k l (L N) p‖ + ‖(singNat S : ℂ) * Psi0 k l p‖ := norm_sub_le _ _
          _ ≤ (A_scale * (L N) ^ (1 / 16 : ℝ)) * C_z ^ (3 * k) * C_m ^ 2 * 𝒞        2 *
                ((1 + p.1 ^ 2) ^ (-(7 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(7 / 8 : ℝ))) +
              (A_scale * (L N) ^ (1 / 16 : ℝ)) * 𝒞        2 *
                ((1 + p.1 ^ 2) ^ (-(7 / 8 : ℝ)) * (1 + p.2 ^ 2) ^ (-(7 / 8 : ℝ))) := add_le_add h1 hsing_Psi0
          _ = _ := by ring
      have hrpow_comb : (L N) ^ (1 / 16 : ℝ) * (L N) ^ (-(1 / 8 : ℝ)) = (L N) ^ (-(1 / 16 : ℝ)) := by
        rw [← 𝓔             hL0]; norm_num
      calc ‖PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p‖
          ≤ (A_scale * (C_z ^ (3 * k) * C_m ^ 2 * 𝒞        2 + 𝒞        2) * (L N) ^ (1 / 16 : ℝ)) *
              ((L N) ^ (-(1 / 8 : ℝ)) * ((1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ)))) :=
            hsum_78.trans (mul_le_mul_of_nonneg_left (htail_rpow p hp) (by positivity))
        _ = (A_scale * (C_z ^ (3 * k) * C_m ^ 2 * 𝒞        2 + 𝒞        2) *
              ((L N) ^ (1 / 16 : ℝ) * (L N) ^ (-(1 / 8 : ℝ)))) *
              ((1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))) := by ring
        _ = C_tail_N * ((1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))) := by
            rw [hrpow_comb]
    calc ‖∫ p in B_Uᶜ, (PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p)‖
        ≤ ∫ p in B_Uᶜ, ‖PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ p in B_Uᶜ, C_tail_N * ((1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))) :=
          setIntegral_mono_on hD_int_all.norm.integrableOn (hp_34.const_mul C_tail_N).integrableOn
            hBU_meas.compl hpt_tail
      _ ≤ ∫ p : ℝ × ℝ, C_tail_N * ((1 + p.1 ^ 2) ^ (-(3 / 4 : ℝ)) * (1 + p.2 ^ 2) ^ (-(3 / 4 : ℝ))) :=
          setIntegral_le_integral (hp_34.const_mul C_tail_N) (Eventually.of_forall fun p => by dsimp [C_tail_N]; positivity)
      _ = B_tail_coeff * (L N) ^ (-(1 / 16 : ℝ)) := by
          rw [integral_const_mul]; dsimp [C_tail_N, B_tail_coeff, I_34]; ring
  -- Box integral bound on `B_U`
  have hInt_box : ‖∫ p in B_U, (PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p)‖ ≤
      (B_box1_coeff + B_box2_coeff) * (L N) ^ (-(1 / 16 : ℝ)) := by
    let C_box_N : ℝ := (A_scale * C_p + (A_scale ^ 3 * C_lip * 4 * 𝒞        1 + A_scale * (8 * r / η) * K_M)) *
      (L N) ^ (-(1 / 16 : ℝ))
    have hL_ge1 : 1 ≤ L N := by linarith
    have hpt_box : ∀ p ∈ B_U,
        ‖PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p‖ ≤
          C_box_N * (𝒞        2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) := by
      intro p hp
      have hp1_abs : |p.1| ≤ U := abs_le.mpr hp.1
      have hp2_abs : |p.2| ≤ U := abs_le.mpr hp.2
      let z : Fin 2 → ℂ := ![wC p.1 / (L N : ℂ), wC p.2 / (L N : ℂ)]
      have hz_nn : ∀ i : Fin 2, 0 ≤ (z i).re := by
        intro i; fin_cases i
        · have : wC p.1 / (L N : ℂ) = ((1 / L N : ℝ) : ℂ) + Complex.I * ((p.1 / L N : ℝ) : ℂ) := by
            dsimp [wC]; push_cast; field_simp
          simp [z, this]; positivity
        · have : wC p.2 / (L N : ℂ) = ((1 / L N : ℝ) : ℂ) + Complex.I * ((p.2 / L N : ℝ) : ℂ) := by
            dsimp [wC]; push_cast; field_simp
          simp [z, this]; positivity
      have hg_bds := globalG_bounds hh2 hS z hz_nn
      have hsplit_D : PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p =
          (globalG S k z * ((poleFactor (L N) p.1 p.2) ^ k - 1 / (wC p.1 + wC p.2) ^ k) +
            (globalG S k z - (singNat S : ℂ)) * (1 / (wC p.1 + wC p.2) ^ k)) *
          (𝒦           (wC p.1 + wC p.2) / ((wC p.1 * wC p.2) ^ (l + 1))) := by
        unfold PsiL Psi0
        dsimp only [z]
        simp only [div_eq_mul_inv, mul_inv, one_mul]
        ring
      rw [hsplit_D, norm_mul]
      -- Piece 1 bound
      have hP1 : ‖globalG S k z * ((poleFactor (L N) p.1 p.2) ^ k - 1 / (wC p.1 + wC p.2) ^ k)‖ ≤
          A_scale * C_p * (L N) ^ (-(1 / 16 : ℝ)) := by
        rw [norm_mul]
        have hp_sub := hpole_box hL_ge_Lp hp1_abs hp2_abs
        calc ‖globalG S k z‖ * ‖(poleFactor (L N) p.1 p.2) ^ k - 1 / (wC p.1 + wC p.2) ^ k‖
            ≤ (A_scale * (L N) ^ (1 / 16 : ℝ)) * (C_p * (L N) ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul (hg_bds.1.trans hMG_L) hp_sub (norm_nonneg _) (by positivity)
          _ = A_scale * C_p * ((L N) ^ (1 / 16 : ℝ) * (L N) ^ (-(1 / 2 : ℝ))) := by ring
          _ = A_scale * C_p * (L N) ^ (-(7 / 16 : ℝ)) := by
              rw [← 𝓔             hL0]; norm_num
          _ ≤ A_scale * C_p * (L N) ^ (-(1 / 16 : ℝ)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact 𝒯                                hL_ge1 (by norm_num)
      -- Piece 2 bound
      have hP2 : ‖(globalG S k z - (singNat S : ℂ)) * (1 / (wC p.1 + wC p.2) ^ k)‖ ≤
          (A_scale ^ 3 * C_lip * 4 * 𝒞        1 + A_scale * (8 * r / η) * K_M) * (L N) ^ (-(1 / 16 : ℝ)) := by
        rw [norm_mul]
        have hws_re : (wC p.1 + wC p.2).re = 2 := by simp [wC]; norm_num
        have hws_ge1 : 1 ≤ ‖wC p.1 + wC p.2‖ := by
          have := 𝓪                  (wC p.1 + wC p.2); linarith
        have hinv_le1 : ‖1 / (wC p.1 + wC p.2) ^ k‖ ≤ 1 := by
          rw [norm_div, norm_one, norm_pow]; exact div_le_one_of_le₀ (one_le_pow₀ hws_ge1) (by positivity)
        have hsum_z : ∑ i : Fin 2, ‖z i‖ ≤ 4 * (L N) ^ (-(1 / 2 : ℝ)) := by
          rw [Fin.sum_univ_two]
          have hsqrt_ge1 : 1 ≤ U := by dsimp [U]; rw [← ě            ]; exact Ą                 hL_ge1
          have hdiv_U : (1 + U) / L N ≤ 2 * (L N) ^ (-(1 / 2 : ℝ)) := by
            calc (1 + U) / L N ≤ (2 * U) / L N := by gcongr; linarith
              _ = 2 * ((L N) ^ (1 / 2 : ℝ) * (L N) ^ (-1 : ℝ)) := by
                  dsimp [U]; rw [𝔞                , 𝓑                ]; ring
              _ = 2 * (L N) ^ (-(1 / 2 : ℝ)) := by rw [← 𝓔             hL0]; norm_num
          have hz0_le : ‖z 0‖ ≤ 2 * (L N) ^ (-(1 / 2 : ℝ)) := by
            dsimp [z]; rw [norm_div, 𝒰                , 𝒪               , abs_of_pos hL0]
            exact (div_le_div_of_nonneg_right ((norm_wC_le p.1).trans (by linarith)) hL0.le).trans hdiv_U
          have hz1_le : ‖z 1‖ ≤ 2 * (L N) ^ (-(1 / 2 : ℝ)) := by
            dsimp [z]; rw [norm_div, 𝒰                , 𝒪               , abs_of_pos hL0]
            exact (div_le_div_of_nonneg_right ((norm_wC_le p.2).trans (by linarith)) hL0.le).trans hdiv_U
          linarith
        have hexp_pref_le : 𝒞        (9 * (k : ℝ) * OAI.LargePrimeGaps.qC (h N)) ≤ A_scale * (L N) ^ (1 / 16 : ℝ) := by
          have hKM_nn : 0 ≤ K_M / (h N : ℝ) := div_nonneg (OAI.LargePrimeGaps.qbp (3 * k)) (𝒸               _)
          exact (𝓴.mpr               (le_add_of_nonneg_right hKM_nn)).trans hMG_L
        have htail_KM_le : 2 * (𝒞        (K_M / (h N : ℝ)) - 1) ≤ (8 * r / η) * K_M * (L N) ^ (-1 : ℝ) := by
          have hKM_nn : 0 ≤ K_M := OAI.LargePrimeGaps.qbp (3 * k)
          have hpos_low : 0 < (η / (2 * r)) * L N := by positivity
          calc 2 * (𝒞        (K_M / (h N : ℝ)) - 1)
              ≤ 2 * (2 * K_M / (h N : ℝ)) := mul_le_mul_of_nonneg_left hexp_KM_le zero_le_two
            _ = (4 * K_M) / (h N : ℝ) := by ring
            _ ≤ (4 * K_M) / ((η / (2 * r)) * L N) :=
                div_le_div_of_nonneg_left (by positivity) hpos_low hh_ge_L
            _ = (8 * r / η) * K_M * (L N) ^ (-1 : ℝ) := by
                rw [𝓑                ]; field_simp; ring
        have hlogh_L : 𝒜        (h N : ℝ) ≤ A_scale * (L N) ^ (1 / 16 : ℝ) := hlogh_le.trans hh_rpow_le
        have hqC_L : OAI.LargePrimeGaps.qC (h N) ≤ 𝒞        1 * (A_scale * (L N) ^ (1 / 16 : ℝ)) :=
          hqC_le.trans (mul_le_mul_of_nonneg_left hh_rpow_le (𝓙            1).le)
        have hlogh_nn : 0 ≤ 𝒜        (h N : ℝ) := 𝒳               (by exact_mod_cast hh1)
        have hqC_nn : 0 ≤ OAI.LargePrimeGaps.qC (h N) := OAI.LargePrimeGaps.qct (h N)
        have hterm1 : C_lip * 𝒜        (h N : ℝ) * (∑ i : Fin 2, ‖z i‖) * OAI.LargePrimeGaps.qC (h N) ≤
            (A_scale ^ 2 * C_lip * 4 * 𝒞        1) * (L N) ^ (-(3 / 8 : ℝ)) := by
          have hrpow_38 : (L N) ^ (1 / 16 : ℝ) * (L N) ^ (-(1 / 2 : ℝ)) * (L N) ^ (1 / 16 : ℝ) =
              (L N) ^ (-(3 / 8 : ℝ)) := by
            rw [← 𝓔             hL0, ← 𝓔             hL0]; norm_num
          calc C_lip * 𝒜        (h N : ℝ) * (∑ i : Fin 2, ‖z i‖) * OAI.LargePrimeGaps.qC (h N)
              ≤ C_lip * (A_scale * (L N) ^ (1 / 16 : ℝ)) * (4 * (L N) ^ (-(1 / 2 : ℝ))) *
                  (𝒞        1 * (A_scale * (L N) ^ (1 / 16 : ℝ))) := by
                have m1 : C_lip * 𝒜        (h N : ℝ) ≤ C_lip * (A_scale * (L N) ^ (1 / 16 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hlogh_L (by dsimp [C_lip]; positivity)
                have m2 := mul_le_mul m1 hsum_z (𝓗                 fun _ _ => norm_nonneg _) (by positivity)
                exact mul_le_mul m2 hqC_L hqC_nn (by positivity)
            _ = (A_scale ^ 2 * C_lip * 4 * 𝒞        1) *
                  ((L N) ^ (1 / 16 : ℝ) * (L N) ^ (-(1 / 2 : ℝ)) * (L N) ^ (1 / 16 : ℝ)) := by ring
            _ = _ := by rw [hrpow_38]
        have hg_diff : ‖globalG S k z - (singNat S : ℂ)‖ ≤
            (A_scale ^ 3 * C_lip * 4 * 𝒞        1 + A_scale * (8 * r / η) * K_M) * (L N) ^ (-(1 / 16 : ℝ)) := by
          have hr1 : (L N) ^ (1 / 16 : ℝ) * (L N) ^ (-(3 / 8 : ℝ)) ≤ (L N) ^ (-(1 / 16 : ℝ)) := by
            rw [← 𝓔             hL0]
            exact 𝒯                                hL_ge1 (by norm_num)
          have hr2 : (L N) ^ (1 / 16 : ℝ) * (L N) ^ (-1 : ℝ) ≤ (L N) ^ (-(1 / 16 : ℝ)) := by
            rw [← 𝓔             hL0]
            exact 𝒯                                hL_ge1 (by norm_num)
          have hexp_sub_nn : 0 ≤ 𝒞        (K_M / (h N : ℝ)) - 1 :=
            sub_nonneg.mpr (𝓽               (div_nonneg (OAI.LargePrimeGaps.qbp (3 * k)) (𝒸               _)))
          calc ‖globalG S k z - (singNat S : ℂ)‖
              ≤ (A_scale * (L N) ^ (1 / 16 : ℝ)) *
                  ((A_scale ^ 2 * C_lip * 4 * 𝒞        1) * (L N) ^ (-(3 / 8 : ℝ)) +
                    (8 * r / η) * K_M * (L N) ^ (-1 : ℝ)) := by
                refine hg_bds.2.trans (mul_le_mul hexp_pref_le (add_le_add hterm1 htail_KM_le) ?_ (by positivity))
                exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hlogh_nn)
                  (𝓗                 fun _ _ => norm_nonneg _)) hqC_nn) (mul_nonneg zero_le_two hexp_sub_nn)
            _ = (A_scale ^ 3 * C_lip * 4 * 𝒞        1) * ((L N) ^ (1 / 16 : ℝ) * (L N) ^ (-(3 / 8 : ℝ))) +
                  (A_scale * (8 * r / η) * K_M) * ((L N) ^ (1 / 16 : ℝ) * (L N) ^ (-1 : ℝ)) := by ring
            _ ≤ (A_scale ^ 3 * C_lip * 4 * 𝒞        1) * (L N) ^ (-(1 / 16 : ℝ)) +
                  (A_scale * (8 * r / η) * K_M) * (L N) ^ (-(1 / 16 : ℝ)) := by
                have c1 : 0 ≤ A_scale ^ 3 * C_lip * 4 * 𝒞        1 := by dsimp [A_scale, C_lip]; positivity
                have c2 : 0 ≤ A_scale * (8 * r / η) * K_M := by
                  have := OAI.LargePrimeGaps.qbp (3 * k); dsimp [A_scale]; positivity
                exact add_le_add (mul_le_mul_of_nonneg_left hr1 c1) (mul_le_mul_of_nonneg_left hr2 c2)
            _ = _ := by ring
        exact (mul_le_of_le_one_right (norm_nonneg _) hinv_le1).trans hg_diff
      have hsum_P12 : ‖globalG S k z * ((poleFactor (L N) p.1 p.2) ^ k - 1 / (wC p.1 + wC p.2) ^ k) +
            (globalG S k z - (singNat S : ℂ)) * (1 / (wC p.1 + wC p.2) ^ k)‖ ≤ C_box_N := by
        calc _ ≤ _ := norm_add_le _ _
          _ ≤ A_scale * C_p * (L N) ^ (-(1 / 16 : ℝ)) +
                (A_scale ^ 3 * C_lip * 4 * 𝒞        1 + A_scale * (8 * r / η) * K_M) * (L N) ^ (-(1 / 16 : ℝ)) :=
              add_le_add hP1 hP2
          _ = C_box_N := by dsimp [C_box_N]; ring
      have hC_box_nn : 0 ≤ C_box_N :=
        (norm_nonneg _).trans hsum_P12
      exact mul_le_mul hsum_P12 (hK0_norm p) (norm_nonneg _) hC_box_nn
    have hC_box_nn : 0 ≤ C_box_N := by
      have := OAI.LargePrimeGaps.qbp (3 * k)
      dsimp [C_box_N, A_scale, C_lip]; positivity
    calc ‖∫ p in B_U, (PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p)‖
        ≤ ∫ p in B_U, ‖PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ p in B_U, C_box_N * (𝒞        2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) :=
          setIntegral_mono_on hD_int_all.norm.integrableOn (hp_inv.const_mul C_box_N).integrableOn hBU_meas hpt_box
      _ ≤ ∫ p : ℝ × ℝ, C_box_N * (𝒞        2 * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹)) :=
          setIntegral_le_integral (hp_inv.const_mul C_box_N) (Eventually.of_forall fun p => by positivity)
      _ = (B_box1_coeff + B_box2_coeff) * (L N) ^ (-(1 / 16 : ℝ)) := by
          rw [integral_const_mul]; dsimp [C_box_N, B_box1_coeff, B_box2_coeff, I_inv]; ring
  -- Combine `B_U` and `B_Uᶜ` with `TS_eq_double_perron` and `hPsi0_eval`
  have hdiff_C : (((TS S (R N) (k + l) / (L N) ^ (k + 2 * l) - c_kl * singNat S : ℝ)) : ℂ) =
      (((2 * Real.pi) ^ 2)⁻¹ : ℂ) * ∫ p : ℝ × ℝ, (PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p) := by
    rw [𝕗                 , 𝖏                 , TS_eq_double_perron hk1 hl1 hh1 hS hR_gt1]
    have hsing_Psi0 : ((c_kl : ℂ) * (singNat S : ℂ)) =
        (((2 * Real.pi) ^ 2)⁻¹ : ℂ) * ∫ p : ℝ × ℝ, (singNat S : ℂ) * Psi0 k l p := by
      rw [integral_const_mul, ← mul_assoc, mul_comm (((2 * Real.pi) ^ 2)⁻¹ : ℂ) (singNat S : ℂ),
        mul_assoc, hPsi0_eval, mul_comm]
    rw [hsing_Psi0, ← mul_sub, ← integral_sub hPsiL_int (hPsi0_int.const_mul _)]
  have habs_eq_norm : |TS S (R N) (k + l) / (L N) ^ (k + 2 * l) - c_kl * singNat S| =
      ‖(((TS S (R N) (k + l) / (L N) ^ (k + 2 * l) - c_kl * singNat S : ℝ)) : ℂ)‖ := by
    rw [𝒰                , 𝒪               ]
  rw [habs_eq_norm, hdiff_C, norm_mul, ← integral_add_compl hBU_meas hD_int_all]
  have h2pi_inv_le1 : ‖(((2 * Real.pi) ^ 2)⁻¹ : ℂ)‖ ≤ 1 := by
    push_cast
    rw [norm_inv, norm_pow, Ļ               , ĺ                 , 𝒰                ,
      𝒪               , abs_of_pos Real.pi_pos]
    have hge1 : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hge1)
  calc ‖(((2 * Real.pi) ^ 2)⁻¹ : ℂ)‖ *
        ‖(∫ p in B_U, (PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p)) +
          ∫ p in B_Uᶜ, (PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p)‖
      ≤ 1 * (‖∫ p in B_U, (PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p)‖ +
          ‖∫ p in B_Uᶜ, (PsiL S k l (L N) p - (singNat S : ℂ) * Psi0 k l p)‖) :=
        mul_le_mul h2pi_inv_le1 (norm_add_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ (B_box1_coeff + B_box2_coeff) * (L N) ^ (-(1 / 16 : ℝ)) +
          B_tail_coeff * (L N) ^ (-(1 / 16 : ℝ)) := by rw [one_mul]; exact add_le_add hInt_box hInt_tail
    _ ≤ E_B N := by
        dsimp [E_B, C_tot]
        nlinarith [𝓆                    hL0 (-(1 / 16 : ℝ))]

end GPYH1

open Filter in
theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_goldston_pintz_yildirim_R1.H1 := by
  intro η r hη0 hη1 hr0 hr4 k l hk hl
  dsimp only []
  let h : ℕ → ℕ := fun N => ⌊η * 𝒜        (N : ℝ)⌋₊
  let R : ℕ → ℝ := fun N => (N : ℝ) ^ r
  let L : ℕ → ℝ := fun N => 𝒜        (R N)
  let T : ℕ → Finset (Finset ℕ) := fun N => (𝒱          1 (h N)).powersetCard k
  let w : ℕ → ℕ → Finset ℕ → ℝ := fun N n S =>
    ((∑ d ∈ (𝒱          1 ⌊R N⌋₊).filter (fun d => d ∣ ∏ a ∈ S, (n + a)),
        (𝔛                          d : ℝ) * (𝒜        (R N / d)) ^ (k + l)) /
      (𝕿             (k + l) : ℝ)) ^ 2
  let C : ℕ → ℝ := fun N =>
    (N : ℝ) * (h N : ℝ) ^ k * (𝒜        (R N)) ^ (k + 2 * l) *
      (𝕃          (2 * l) l : ℝ) / ((𝕿             k : ℝ) * (𝕿             (k + 2 * l) : ℝ))
  let c_kl : ℝ := (𝕃          (2 * l) l : ℝ) / ((k + 2 * l).factorial : ℝ)
  have hc_kl_pos : 0 < c_kl := by
    dsimp [c_kl]
    have hch : 0 < 𝕃          (2 * l) l := Nat.choose_pos (by omega)
    positivity
  let M_sing : ℕ → ℝ := fun N => ((k.factorial : ℝ) / (h N : ℝ) ^ k) * ∑ S ∈ T N, GPYH1.singNat S
  have hlogN_top : Tendsto (fun N : ℕ => 𝒜        (N : ℝ)) atTop atTop :=
    𝕱                   𝓡                      tendsto_natCast_atTop_atTop
  have hh_top : Tendsto h atTop atTop :=
    𝕱                   tendsto_nat_floor_atTop (hlogN_top.const_mul_atTop hη0)
  have hMsing_tend : Tendsto M_sing atTop (nhds 1) :=
    (GPYH1.tendsto_powersetCard_singular_mean hk).comp hh_top
  obtain ⟨E_B, hEB_tend, hEB_ev⟩ := GPYH1.TS_uniform_asymp hη0 hη1 hr0 hk hl
  -- Sieve interval error sequence `E_A N → 0`
  let s_gap : ℝ := 1 - (5 / 2 : ℝ) * r
  have hs_gap_pos : 0 < s_gap := by dsimp [s_gap]; linarith
  let E_A : ℕ → ℝ := fun N =>
    (2 * (k ^ (k ^ 4) : ℝ) * r ^ k / c_kl) * ((𝒜        (N : ℝ)) ^ (k : ℝ) / (N : ℝ) ^ s_gap)
  have hEA_tend : Tendsto E_A atTop (nhds 0) := by
    simpa [E_A] using (OAI.LargePrimeGaps.qck (k : ℝ) hs_gap_pos).const_mul _
  let err : ℕ → ℝ := fun N => E_A N + E_B N / c_kl
  have herr_tend : Tendsto err atTop (nhds 0) := by
    simpa [err, add_zero, zero_div] using hEA_tend.add (hEB_tend.div_const c_kl)
  have hR_top : Tendsto R atTop atTop :=
    (tendsto_rpow_atTop hr0).comp tendsto_natCast_atTop_atTop
  have hbound_ev : ∀ᶠ N : ℕ in atTop,
      |(∑ S ∈ T N, ∑ n ∈ 𝒻          N (2 * N), w N n S) / C N - M_sing N| ≤ err N := by
    filter_upwards [hEB_ev, hh_top.eventually_ge_atTop k, hR_top.eventually_ge_atTop 2,
      eventually_ge_atTop 2] with N hEB_N hhk hR2 hN2
    have hh1 : 1 ≤ h N := le_trans hk hhk
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hh0 : (0 : ℝ) < h N := by exact_mod_cast hh1
    have hL_eq : L N = r * 𝒜        (N : ℝ) := by
      dsimp [L, R]; rw [𝕛             hN0]
    have hL0 : 0 < L N := 𝔇            (by linarith)
    have hC_eq : C N = ((h N : ℝ) ^ k / (k.factorial : ℝ)) * ((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) := by
      dsimp [C, L, c_kl]; ring
    have hC_pos : 0 < C N := by rw [hC_eq]; positivity
    have hMsing_div : M_sing N =
        (∑ S ∈ T N, (N : ℝ) * (L N) ^ (k + 2 * l) * (c_kl * GPYH1.singNat S)) / C N := by
      rw [hC_eq]
      have : (∑ S ∈ T N, (N : ℝ) * (L N) ^ (k + 2 * l) * (c_kl * GPYH1.singNat S)) =
          ((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) * ∑ S ∈ T N, GPYH1.singNat S := by
        rw [𝓁             ]; refine 𝒾                rfl fun S _ => by ring
      rw [this]
      dsimp [M_sing]
      have hhk_ne : (h N : ℝ) ^ k ≠ 0 := pow_ne_zero k hh0.ne'
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := by positivity
      have hN_ne : (N : ℝ) * (L N) ^ (k + 2 * l) * c_kl ≠ 0 := by positivity
      field_simp
    have hcard_T : ((T N).card : ℝ) ≤ (h N : ℝ) ^ k / (k.factorial : ℝ) := by
      dsimp [T]
      rw [Finset.card_powersetCard, 𝖊           , show h N + 1 - 1 = h N by omega]
      rw [le_div_iff₀ (by positivity)]
      have hnat : (h N).choose k * k.factorial ≤ (h N) ^ k := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow (h N) k
      exact_mod_cast hnat
    have hS_err : ∀ S ∈ T N,
        |(∑ n ∈ 𝒻          N (2 * N), w N n S) -
          (N : ℝ) * (L N) ^ (k + 2 * l) * (c_kl * GPYH1.singNat S)| ≤
          ((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) * err N := by
      intro S hS
      have hS_card : S.card = k := (𝓒.mp                       hS).2
      have h1 := GPYH1.sum_w_approx_TS hk hS_card N hR2 (k + l)
      have h2 := hEB_N S hS
      have h2_scaled : |(N : ℝ) * GPYH1.TS S (R N) (k + l) -
          (N : ℝ) * (L N) ^ (k + 2 * l) * (c_kl * GPYH1.singNat S)| ≤
          (N : ℝ) * (L N) ^ (k + 2 * l) * E_B N := by
        have hid : (N : ℝ) * GPYH1.TS S (R N) (k + l) -
            (N : ℝ) * (L N) ^ (k + 2 * l) * (c_kl * GPYH1.singNat S) =
            ((N : ℝ) * (L N) ^ (k + 2 * l)) *
              (GPYH1.TS S (R N) (k + l) / (L N) ^ (k + 2 * l) - c_kl * GPYH1.singNat S) := by
          have hLk_ne : (L N) ^ (k + 2 * l) ≠ 0 := pow_ne_zero _ hL0.ne'
          field_simp
        rw [hid, abs_mul, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      have hEA_id : 2 * (k ^ (k ^ 4) : ℝ) * (R N) ^ (5 / 2 : ℝ) * (𝒜        (R N)) ^ (2 * (k + l)) =
          ((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) * E_A N := by
        dsimp [E_A, L]
        have hlogN_nn : 0 ≤ 𝒜        (N : ℝ) := 𝒳               (by exact_mod_cast (show 1 ≤ N by omega))
        have hR_pow : (R N) ^ (5 / 2 : ℝ) = (N : ℝ) * ((N : ℝ) ^ s_gap)⁻¹ := by
          dsimp [R, s_gap]
          rw [← 𝔎             hN0.le, ← 𝔵             hN0.le, ← Real.rpow_one_add' hN0.le (by linarith)]
          congr 1; ring
        have hL_pow1 : (𝒜        (R N)) ^ (2 * (k + l)) =
            (𝒜        (R N)) ^ (k + 2 * l) * (r ^ k * (𝒜        (N : ℝ)) ^ (k : ℝ)) := by
          have hexp : 2 * (k + l) = (k + 2 * l) + k := by omega
          rw [hexp, pow_add, show 𝒜        (R N) = L N by rfl]
          congr 1
          rw [hL_eq, mul_pow, 𝔟                ]
        rw [hR_pow, hL_pow1]
        have hc_ne : c_kl ≠ 0 := hc_kl_pos.ne'
        field_simp
      calc |(∑ n ∈ 𝒻          N (2 * N), w N n S) -
            (N : ℝ) * (L N) ^ (k + 2 * l) * (c_kl * GPYH1.singNat S)|
          ≤ |(∑ n ∈ 𝒻          N (2 * N), w N n S) - (N : ℝ) * GPYH1.TS S (R N) (k + l)| +
              |(N : ℝ) * GPYH1.TS S (R N) (k + l) -
                (N : ℝ) * (L N) ^ (k + 2 * l) * (c_kl * GPYH1.singNat S)| :=
            abs_sub_le _ _ _
        _ ≤ 2 * (k ^ (k ^ 4) : ℝ) * (R N) ^ (5 / 2 : ℝ) * (𝒜        (R N)) ^ (2 * (k + l)) +
              (N : ℝ) * (L N) ^ (k + 2 * l) * E_B N := add_le_add h1 h2_scaled
        _ = ((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) * E_A N +
              (N : ℝ) * (L N) ^ (k + 2 * l) * E_B N := by rw [hEA_id]
        _ = ((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) * err N := by
            dsimp [err]; have hc_ne : c_kl ≠ 0 := hc_kl_pos.ne'; field_simp
    have hT_ne : (T N).Nonempty := by
      refine ⟨𝒱          1 k, 𝓒.mpr                       ⟨Finset.Icc_subset_Icc_right hhk, ?_⟩⟩
      rw [𝖊           ]; omega
    obtain ⟨S₀, hS₀⟩ := hT_ne
    have herr_prod_nn : 0 ≤ ((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) * err N :=
      (abs_nonneg _).trans (hS_err S₀ hS₀)
    rw [hMsing_div, ← sub_div, ← 𝓩                     , abs_div, abs_of_pos hC_pos, div_le_iff₀ hC_pos]
    calc |∑ S ∈ T N, ((∑ n ∈ 𝒻          N (2 * N), w N n S) -
            (N : ℝ) * (L N) ^ (k + 2 * l) * (c_kl * GPYH1.singNat S))|
        ≤ ∑ S ∈ T N, |(∑ n ∈ 𝒻          N (2 * N), w N n S) -
            (N : ℝ) * (L N) ^ (k + 2 * l) * (c_kl * GPYH1.singNat S)| := 𝓱                         _ _
      _ ≤ ∑ _S ∈ T N, ((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) * err N := 𝒴                 hS_err
      _ = ((T N).card : ℝ) * (((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) * err N) := by
          simp [𝓊               , nsmul_eq_mul]
      _ ≤ ((h N : ℝ) ^ k / (k.factorial : ℝ)) * (((N : ℝ) * (L N) ^ (k + 2 * l) * c_kl) * err N) :=
          mul_le_mul_of_nonneg_right hcard_T herr_prod_nn
      _ = err N * C N := by rw [hC_eq]; ring
  have hlo_ev : ∀ᶠ N : ℕ in atTop, M_sing N - err N ≤ (∑ S ∈ T N, ∑ n ∈ 𝒻          N (2 * N), w N n S) / C N :=
    hbound_ev.mono fun N hN => by linarith [(abs_le.mp hN).1]
  have hhi_ev : ∀ᶠ N : ℕ in atTop, (∑ S ∈ T N, ∑ n ∈ 𝒻          N (2 * N), w N n S) / C N ≤ M_sing N + err N :=
    hbound_ev.mono fun N hN => by linarith [(abs_le.mp hN).2]
  have hlo_tend : Tendsto (fun N => M_sing N - err N) atTop (nhds 1) := by
    simpa using hMsing_tend.sub herr_tend
  have hhi_tend : Tendsto (fun N => M_sing N + err N) atTop (nhds 1) := by
    simpa using hMsing_tend.add herr_tend
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend hlo_ev hhi_ev
