import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1
open ArithmeticFunction renaming prodPrimeFactors_apply → 𝔘,abs_moebius_le_one → 𝔣,prodPrimeFactors → 𝖏,pmul_apply → 𝖐,pmul → 𝖑,one_apply_ne → 𝖒,moebius_mul_coe_zeta → 𝖓,moebius_apply_prime → 𝖔,isMultiplicative_moebius → 𝖕,intCoe_apply → 𝖖,coe_mul_zeta_apply → 𝖗
open ArithmeticFunction.IsMultiplicative renaming prodPrimeFactors_one_add_of_squarefree → 𝕉,prodPrimeFactors → 𝕊,map_prod_of_subset_primeFactors → 𝕌
open Complex renaming Gamma → 𝒝,I → 𝒠,sin → 𝒣,sub_re → 𝒦,norm_cpow_eq_rpow_re_of_pos → 𝒨,one_re → 𝒭,norm_real → 𝒴,norm_le_abs_re_add_abs_im → 𝒶,log → 𝒷,exp → 𝒻,neg_re → 𝒽,cos → 𝓃,norm_natCast_cpow_of_pos → 𝓄,re → 𝓇,ofReal_re → 𝓈,normSq_eq_norm_sq → 𝓊,continuous_ofReal → 𝓋,abs_re_le_norm → 𝓌,ofReal_im → 𝓎,sub_im → 𝓏,differentiableAt_Gamma → 𝓐,cpow_def_of_ne_zero → 𝓓,mul_re → 𝓖,ofReal_natCast → 𝓗,sin_pi_div_two_sub → 𝓘,differentiable_exp → 𝓙,Gamma_add_one → 𝓜,add_re → 𝓡,mem_reProdIm → 𝓢,add_im → 𝓫,continuous_re → 𝓯,mul_im → 𝓰,ofReal_log → 𝓲,abs_im_le_norm → 𝓳,ext → 𝓷,cpow_neg → 𝓹,one_im → 𝔂,mul_conj → 𝔌,ofReal_sinh → 𝔕,ofReal_cosh → 𝔖,ofReal_sin → 𝔛,ofReal_one → 𝔜,ofReal_cos → 𝔝,cos_pi_div_two_sub → 𝔞,mem_slitPlane_iff → 𝔢,norm_exp → 𝔦,ofReal_ne_zero → 𝔫,log_re → 𝔲,log_im → 𝔳,ofReal_mul → 𝔹,natCast_re → 𝔺,slitPlane → 𝔾,differentiableOn_dslope → 𝕄,Gamma_mul_Gamma_one_sub → 𝕅,one_cpow → 𝕇,cos_neg → 𝕏,sin_eq → 𝕑,norm_I → 𝕒,differentiable_sin → 𝕓,measurable_ofReal → 𝕗,Gamma_eq_integral → 𝕘,normSq_add_mul_I → 𝕛,I_re → 𝕠,I_im → 𝕡,GammaIntegral → 𝕦,norm_natCast → 𝕨,exp_ne_zero → 𝕮,ofReal_div → 𝕵,Gamma_conj → 𝕶,zero_cpow → 𝕻,I_ne_zero → 𝕼,cpow_add → 𝖂,dist_eq → 𝖈,I_mul_I → 𝖉,neg_im → 𝖋,sinh → 𝖞,cosh → 𝖟,im → Ć,sin_mul_I → Ĝ,sin_add → ĝ,real_smul → Ğ,ofReal_zero → ğ,ofReal_sum → Ġ,ofReal_sub → ġ,ofReal_prod → Ģ,ofReal_ofNat → ģ,ofReal_exp → Ĥ,norm_ofNat → ĥ,norm_exp_ofReal_mul_I → Ħ,normSq_apply → ħ,natCast_mul_natCast_cpow → Ĩ,inv_eq_conj → ĩ,integral_boundary_rect_eq_zero_of_differentiable_on_off_countable → Ī,exp_sub → ī,exp_add → Ĭ,cpow_zero → ĭ,cpow_one → Į,cpow_neg_one → į,cos_mul_I → İ,conj_ofReal → ı,conj_I → Ĳ,arg_neg_eq_arg_sub_pi_of_im_pos → ĳ,arg_neg_eq_arg_add_pi_of_im_neg → Ĵ,VerticalIntegrable → ĵ,Gamma_one → Ķ,Gamma_neg_nat_eq_zero → ķ,GammaIntegral_eq_mellin → ĸ,GammaIntegral_convergent → Ĺ
open Filter renaming eventually_inf_principal → 𝔊,univ_mem → 𝖊
open Filter.Eventually renaming of_forall → 𝒸
open Finset renaming sum_congr → 𝒧,Icc → 𝒩,mem_Icc → 𝒵,range → 𝒼,mem_filter → 𝓉,sum_le_sum → 𝓑,mem_range → 𝓠,mul_sum → 𝓭,sum_range_succ → 𝓵,sum_filter → 𝓶,sum_mul → 𝓸,prod_le_prod → 𝓼,sum_subset → 𝔄,mem_inter → 𝔎,sum_singleton → 𝔑,sum_comm → 𝔔,abs_sum_le_sum_abs → 𝔤,prod_congr → 𝔥,sum_const → 𝔩,prod_mul_distrib → 𝔪,sum_range_one → 𝔵,sum_le_sum_of_subset_of_nonneg → 𝔶,mem_univ → 𝕐,exists_le_of_sum_le → 𝕖,nonempty_range_iff → 𝕚,inter_subset_left → 𝕟,card_eq_sum_ones → 𝕢,sum_eq_single → 𝕭,range_eq_Ico → 𝕴,sum_ite_eq' → 𝕸,sum_eq_zero → 𝕹,prod_nonneg → 𝕺,card_range → 𝖁,sum_nbij' → 𝖆,prod_cons → 𝖇,Ico → Ċ,sum_mul_sum → ĺ,sum_div → Ļ,sum_apply' → ļ,sum_add_distrib → Ľ,sum_Ico_eq_sum_range → ľ,sum_Ico_consecutive → Ŀ,sum_Icc_succ_top → ŀ,single_le_sum → Ł,prod_singleton → ł,prod_sdiff → Ń,prod_primes_dvd → ń,prod_ne_zero_iff → Ņ,prod_eq_zero → ņ,prod_empty → Ň,prod_dvd_prod_of_subset → ň,prod_const_one → ŉ
open Int renaming fract → 𝔮,self_sub_floor → 𝕆,fract_nonneg → 𝖜,fract_lt_one → 𝖝
open MeasureTheory renaming volume → 𝓬,integral_const_mul → 𝓾,ae_restrict_mem → 𝔃,IntegrableOn → 𝔏,setIntegral_congr_fun → 𝔭,integral_sub → 𝕀,integral_add → 𝕁,Integrable → 𝕈,setIntegral_mono_on → Č,norm_integral_le_of_norm_le → č,norm_integral_le_integral_norm → Ď,measure_singleton → ď,measure_mono_null → Đ,intervalIntegral_tendsto_integral_Ioi → đ,ae_le_set → Ē
open Nat renaming prime_of_mem_primeFactors → 𝒱,pos_of_ne_zero → 𝒲,cast_nonneg → 𝒳,prod_primeFactors_of_squarefree → 𝒺,factorial → 𝒾,mem_divisors → 𝓁,eq_zero_or_pos → 𝓂,cast_zero → 𝓥,gcd_dvd_left → 𝓽,mul_div_cancel' → 𝓿,eq_zero_of_zero_dvd → 𝔅,one_le_iff_ne_zero → 𝔍,le_of_dvd → 𝔓,card_Icc → 𝔱,primeFactors_gcd → 𝔸,sum_divisorsAntidiagonal → 𝕙,dvd_of_mem_primeFactors → 𝕞,pos_of_mem_divisors → 𝕬,floor_le → 𝕰,cast_one → 𝕱,cast_mul → 𝕲,primeFactors_prod → 𝕷,le_ceil → 𝕽,coprime_one_left → 𝖀,pos_iff_ne_zero → 𝖄,ceil_lt_add_one → 𝖅,gcd_dvd_right → 𝖍,factorial_pos → 𝖎,succ_ne_zero → 𝖙,mod_eq_of_lt → 𝖚,gcd_one_left → 𝖛,totient_le → ą,floor_one → Ĉ,cast_prod → ĉ,le_floor → ċ
open Nat.Coprime renaming coprime_dvd_left → 𝔿,prod_right → ĕ,primeFactors_mul → Ė,coprime_dvd_right → ė
open Real renaming exp → 𝒜,log → 𝒞,rpow_le_rpow_of_exponent_le → 𝒡,rpow_nonneg → 𝒢,exp_pos → 𝒤,rpow_def_of_pos → 𝒪,exp_le_exp → 𝒬,norm_eq_abs → 𝒯,exp_add → 𝒰,rpow_le_one_of_one_le_of_nonpos → 𝒹,log_nonneg → 𝒿,add_one_le_exp → 𝓀,sinh → 𝓅,cosh → 𝓆,posLog → 𝓍,rpow_pos_of_pos → 𝓔,log_le_sub_one_of_pos → 𝓚,log_le_log → 𝓛,exp_zero → 𝓣,rpow_natCast → 𝓦,rpow_le_rpow → 𝓧,rpow_one → 𝓩,rpow_add → 𝓪,one_le_rpow → 𝓮,pi_gt_three → 𝓱,pi_pos → 𝓺,rpow_mul → 𝔀,Gamma → 𝔁,exp_log → 𝔆,zero_rpow → 𝔇,le_log_iff_exp_le → 𝔈,Gamma_eq_integral → 𝔉,exp_nat_mul → 𝔐,mul_rpow → 𝔒,GammaIntegral_convergent → 𝔗,pi_le_four → 𝔙,eulerMascheroniConstant → 𝔚,exp_neg → 𝔟,rpow_le_rpow_of_nonpos → 𝔡,rpow_neg → 𝔨,sin → 𝔬,log_div → 𝔯,summable_nat_rpow → 𝔰,exp_one_lt_three → 𝔴,cos → 𝔷,log_two_lt_d9 → 𝕂,exp_one_gt_d9 → 𝕃,rpow_neg_one → 𝕍,rpow_add_one → 𝕎,one_le_exp → 𝕔,tsum_le_of_sum_range_le → 𝕕,hasDerivAt_rpow_const → 𝕝,sinh_neg → 𝕣,one_rpow → 𝕤,cosh_pos → 𝕥,log_pow → 𝕩,log_pos → 𝕪,log_mul → 𝕫,exp_lt_one_iff → 𝕾,exp_le_one_iff → 𝕿,log_two_gt_d9 → 𝖃,pi_ne_zero → 𝖘,two_le_pi → Ā,rpow_zero → ā,log_rpow → Ă,cosh_neg → ă,abs_sinh → Ą,sinh_eq → ć
open Set renaming Ioo_subset_Icc_self → 𝓨,uIcc → 𝓻,uIcc_of_le → 𝔋,preimage_mono → 𝖌,univ → Ę
open ZMod renaming stdAddChar → 𝒥,stdAddChar_apply → 𝕳,card → Ĕ


/-!
Step of `Erdos1057.erdos_1057.variants.agp_infinite.R1.H2.R3.H1.R1.H1.R1.H1.R1.H1.R1` (the logged zero-density
estimate): `H1`, the zero detector: a zero of `L(s, χ)` makes a smoothed contour integral or a twisted dyadic sum large.

Attribution: the mathematics and the Lean code are the work of the GitHub user jdb19937,
repository https://github.com/jdb19937/carmichael (commit 90765b6f, `LoggedDetector.detector_large_value` and its dependencies),
used with the author permission; flattened into one file by the submitter.
-/
section
namespace Carmichael
namespace Detector
open Finset ArithmeticFunction
open scoped Real ArithmeticFunction.Moebius
noncomputable def Rpar (D : ℝ) : ℝ := D ^ (1/100 : ℝ)
noncomputable def M0par (D : ℝ) : ℝ := D ^ (3/5 : ℝ)
lemma posLog_of_le_one {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ 1) : 𝓍 x = 0 := by
  simp only [𝓍, max_eq_left_iff]
  exact Real.log_nonpos h0 hx
lemma posLog_of_one_le {x : ℝ} (hx : 1 ≤ x) : 𝓍 x = 𝒞 x := by
  simp only [𝓍, max_eq_right_iff]
  exact 𝒿 hx
lemma posLog_mul_le {x c : ℝ} (hx : 0 ≤ x) (hc : 1 ≤ c) :
    𝓍 (x * c) ≤ 𝓍 x + 𝒞 c := by
  rcases le_or_gt (x * c) 1 with h | h
  · rw [posLog_of_le_one (by positivity) h]
    exact add_nonneg Real.posLog_nonneg (𝒿 hc)
  · have hx0 : 0 < x := by
      rcases hx.lt_or_eq with h0 | h0
      · exact h0
      · exfalso; rw [← h0, zero_mul] at h; exact absurd h (by norm_num)
    rw [posLog_of_one_le h.le, 𝕫 (ne_of_gt hx0) (by linarith)]
    have hlx : 𝒞 x ≤ 𝓍 x := by
      simp only [𝓍]
      exact le_max_right _ _
    linarith
lemma squarefree_prod_primes {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (∏ p ∈ S, p) := by
  have h0 : (∏ p ∈ S, p) ≠ 0 :=
    Ņ.mpr fun p hp => (hS p hp).ne_zero
  rw [Nat.squarefree_iff_factorization_le_one h0]
  intro q
  rw [Nat.factorization_prod fun p hp => (hS p hp).ne_zero, ļ]
  calc ∑ p ∈ S, p.factorization q = ∑ p ∈ S, if p = q then 1 else 0 := by
        refine 𝒧 rfl fun p hp => ?_
        rw [(hS p hp).factorization, Finsupp.single_apply]
      _ ≤ 1 := by rw [𝕸]; split <;> simp
lemma sf_dvd_radical {δ n : ℕ} (hδ : Squarefree δ) (hdvd : δ ∣ n) (hn : n ≠ 0) :
    δ ∣ ∏ p ∈ n.primeFactors, p := by
  conv_lhs => rw [← 𝒺 hδ]
  exact ň _ _ _ (Nat.primeFactors_mono hdvd hn)
lemma sum_divisors_ite_squarefree_prod {R : Type*} [CommSemiring R] {n : ℕ} (hn : n ≠ 0)
    (gp : ℕ → R) :
    ∑ δ ∈ n.divisors, (if Squarefree δ then ∏ p ∈ δ.primeFactors, gp p else 0)
      = ∏ p ∈ n.primeFactors, (1 + gp p) := by
  classical
  have hprimes : ∀ p ∈ n.primeFactors, p.Prime := fun p hp => 𝒱 hp
  have hsf : Squarefree (∏ p ∈ n.primeFactors, p) := squarefree_prod_primes hprimes
  have hdvd : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
  have hpf : (∏ p ∈ n.primeFactors, p).primeFactors = n.primeFactors := 𝕷 hprimes
  have h1 : ∑ δ ∈ n.divisors, (if Squarefree δ then ∏ p ∈ δ.primeFactors, gp p else 0)
      = ∑ δ ∈ (∏ p ∈ n.primeFactors, p).divisors,
          (if Squarefree δ then ∏ p ∈ δ.primeFactors, gp p else 0) := by
    refine (𝔄 (Nat.divisors_subset_of_dvd hn hdvd) ?_).symm
    intro δ hδ hδ'
    rw [if_neg]
    intro hsfδ
    exact hδ' (𝓁.mpr
      ⟨sf_dvd_radical hsfδ (𝓁.mp hδ).1 hn, hsf.ne_zero⟩)
  have h2 : ∀ δ ∈ (∏ p ∈ n.primeFactors, p).divisors,
      (if Squarefree δ then ∏ p ∈ δ.primeFactors, gp p else 0)
        = 𝖏 gp δ := by
    intro δ hδ
    have hδsf : Squarefree δ :=
      Squarefree.squarefree_of_dvd (𝓁.mp hδ).1 hsf
    rw [if_pos hδsf, ← 𝔘 hδsf.ne_zero]
  rw [h1, 𝒧 rfl h2,
    ← 𝕉
      (𝕊 gp) hsf, hpf]
  refine 𝔥 rfl fun p hp => ?_
  have hp' : p.Prime := 𝒱 hp
  rw [𝔘 hp'.ne_zero, hp'.primeFactors, ł]
noncomputable def bvLam (z1 z2 : ℝ) (δ : ℕ) : ℝ :=
  (μ δ : ℝ) * (𝓍 (z2 / δ) - 𝓍 (z1 / δ)) / 𝒞 (z2 / z1)
noncomputable def bvA (z1 z2 : ℝ) (n : ℕ) : ℝ := ∑ δ ∈ n.divisors, bvLam z1 z2 δ
lemma bvLam_eq_moebius {z1 z2 : ℝ} (hz1 : 1 ≤ z1) (hz12 : z1 < z2) {δ : ℕ}
    (hδ0 : δ ≠ 0) (hδ : (δ : ℝ) ≤ z1) : bvLam z1 z2 δ = (μ δ : ℝ) := by
  have hδ1 : (1 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast 𝔍.mpr hδ0
  have hδpos : (0 : ℝ) < δ := by linarith
  have h1 : (1 : ℝ) ≤ z1 / δ := (one_le_div hδpos).mpr hδ
  have h2 : (1 : ℝ) ≤ z2 / δ := (one_le_div hδpos).mpr (by linarith)
  have hne : 𝒞 z2 - 𝒞 z1 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt (Real.log_lt_log (by linarith) hz12))
  have hz1' : z1 ≠ 0 := by linarith
  have hz2' : z2 ≠ 0 := by linarith
  rw [bvLam, posLog_of_one_le h2, posLog_of_one_le h1, 𝔯 hz2' (ne_of_gt hδpos), 𝔯 hz1' (ne_of_gt hδpos), 𝔯 hz2' hz1']
  have hsimp : 𝒞 z2 - 𝒞 δ - (𝒞 z1 - 𝒞 δ)
      = 𝒞 z2 - 𝒞 z1 := by ring
  rw [hsimp]
  field_simp
lemma bvLam_eq_zero {z1 z2 : ℝ} (hz1 : 0 < z1) (hz12 : z1 ≤ z2) {δ : ℕ}
    (hδ : z2 ≤ (δ : ℝ)) : bvLam z1 z2 δ = 0 := by
  have hδpos : (0 : ℝ) < δ := lt_of_lt_of_le (lt_of_lt_of_le hz1 hz12) hδ
  have h1 : z1 / δ ≤ 1 := (div_le_one hδpos).mpr (le_trans hz12 hδ)
  have h2 : z2 / δ ≤ 1 := (div_le_one hδpos).mpr hδ
  rw [bvLam, posLog_of_le_one (div_nonneg hz1.le hδpos.le) h1,
    posLog_of_le_one (div_nonneg (by linarith) hδpos.le) h2]
  simp
lemma abs_bvLam_le_one {z1 z2 : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2) (δ : ℕ) :
    |bvLam z1 z2 δ| ≤ 1 := by
  rcases 𝓂 δ with rfl | hδpos
  · simp [bvLam]
  have hδR : (0 : ℝ) < δ := by exact_mod_cast hδpos
  have hlogpos : 0 < 𝒞 (z2 / z1) := 𝕪 ((one_lt_div hz1).mpr hz12)
  have hz1' : z1 ≠ 0 := ne_of_gt hz1
  have hδ' : (δ : ℝ) ≠ 0 := ne_of_gt hδR
  have hmono : 𝓍 (z1 / δ) ≤ 𝓍 (z2 / δ) :=
    Real.posLog_le_posLog (div_nonneg hz1.le hδR.le) (by gcongr)
  have hupper : 𝓍 (z2 / δ) ≤ 𝓍 (z1 / δ) + 𝒞 (z2 / z1) := by
    have h : z2 / (δ : ℝ) = z1 / δ * (z2 / z1) := by
      field_simp
    rw [h]
    exact posLog_mul_le (div_nonneg hz1.le hδR.le) (le_of_lt ((one_lt_div hz1).mpr hz12))
  rw [bvLam, abs_div, abs_of_pos hlogpos, div_le_one hlogpos, abs_mul]
  have h1 : |(μ δ : ℝ)| ≤ 1 := by exact_mod_cast 𝔣
  have h2 : |𝓍 (z2 / δ) - 𝓍 (z1 / δ)| ≤ 𝒞 (z2 / z1) := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  calc |(μ δ : ℝ)| * |𝓍 (z2 / δ) - 𝓍 (z1 / δ)|
      ≤ 1 * 𝒞 (z2 / z1) := mul_le_mul h1 h2 (abs_nonneg _) one_pos.le
    _ = 𝒞 (z2 / z1) := one_mul _
lemma bvA_one {z1 z2 : ℝ} (hz1 : 1 ≤ z1) (hz12 : z1 < z2) : bvA z1 z2 1 = 1 := by
  rw [bvA, Nat.divisors_one, 𝔑,
    bvLam_eq_moebius hz1 hz12 one_ne_zero (by exact_mod_cast hz1)]
  simp
lemma bvA_eq_zero {z1 z2 : ℝ} (hz1 : 1 ≤ z1) (hz12 : z1 < z2) {n : ℕ} (hn1 : 1 < n)
    (hn : (n : ℝ) ≤ z1) : bvA z1 z2 n = 0 := by
  have hn0 : n ≠ 0 := by omega
  have h1 : ∀ δ ∈ n.divisors, bvLam z1 z2 δ = (μ δ : ℝ) := by
    intro δ hδ
    obtain ⟨hdvd, -⟩ := 𝓁.mp hδ
    have hδ0 : δ ≠ 0 := by
      rintro rfl
      exact hn0 (𝔅 hdvd)
    refine bvLam_eq_moebius hz1 hz12 hδ0 ?_
    calc (δ : ℝ) ≤ (n : ℝ) := by exact_mod_cast 𝔓 (by omega) hdvd
      _ ≤ z1 := hn
  rw [bvA, 𝒧 rfl h1]
  have h2 : (∑ δ ∈ n.divisors, μ δ) = (0 : ℤ) := by
    have h := (𝖗 (f := μ) (x := n)).symm
    rwa [𝖓, 𝖒 (show n ≠ 1 by omega)] at h
  rw [← Int.cast_sum, h2, Int.cast_zero]
noncomputable def fmp (n : ℕ) : ℝ := (μ n : ℝ) * (n.totient : ℝ)
noncomputable def psi (r n : ℕ) : ℝ := fmp (Nat.gcd r n)
@[simp] lemma fmp_one : fmp 1 = 1 := by simp [fmp]
lemma fmp_prime {p : ℕ} (hp : p.Prime) : fmp p = -((p : ℝ) - 1) := by
  rw [fmp, 𝖔 hp, Nat.totient_prime hp,
    Nat.cast_sub hp.one_lt.le]
  push_cast
  ring
noncomputable def phiA : ArithmeticFunction ℝ := ⟨fun n => (n.totient : ℝ), by simp⟩
lemma phiA_apply (n : ℕ) : phiA n = (n.totient : ℝ) := rfl
lemma phiA_mult : phiA.IsMultiplicative := by
  refine ⟨by simp [phiA_apply], fun {m n} h => ?_⟩
  simp only [phiA_apply]
  rw [Nat.totient_mul h]
  push_cast
  ring
noncomputable def fmpA : ArithmeticFunction ℝ := 𝖑 (μ : ArithmeticFunction ℝ) phiA
lemma fmpA_apply (n : ℕ) : fmpA n = fmp n := by
  simp [fmpA, fmp, 𝖐, 𝖖, phiA_apply]
lemma fmpA_mult : fmpA.IsMultiplicative :=
  𝖕.intCast.pmul phiA_mult
lemma fmp_mul_coprime {a b : ℕ} (h : a.Coprime b) : fmp (a * b) = fmp a * fmp b := by
  rw [← fmpA_apply, ← fmpA_apply, ← fmpA_apply]
  exact fmpA_mult.map_mul_of_coprime h
lemma fmp_prod_primeFactors {m : ℕ} (hm : Squarefree m) :
    fmp m = ∏ p ∈ m.primeFactors, fmp p := by
  conv_lhs => rw [← 𝒺 hm]
  rw [← fmpA_apply, 𝕌 fmpA_mult m _
      Finset.Subset.rfl]
  exact 𝔥 rfl fun p _ => fmpA_apply p
lemma abs_fmp_le_totient (n : ℕ) : |fmp n| ≤ (n.totient : ℝ) := by
  rw [fmp, abs_mul]
  have h1 : |(μ n : ℝ)| ≤ 1 := by exact_mod_cast 𝔣
  calc |(μ n : ℝ)| * |(n.totient : ℝ)| ≤ 1 * |(n.totient : ℝ)| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = (n.totient : ℝ) := by rw [one_mul, abs_of_nonneg (by positivity)]
lemma abs_psi_le {r : ℕ} (hr : r ≠ 0) (n : ℕ) : |psi r n| ≤ (r : ℝ) := by
  refine (abs_fmp_le_totient _).trans ?_
  have h1 : (Nat.gcd r n).totient ≤ Nat.gcd r n := ą _
  have h2 : Nat.gcd r n ≤ r := Nat.gcd_le_left n (𝒲 hr)
  exact_mod_cast h1.trans h2
open scoped Classical in
noncomputable def Rset (N : ℕ) (R : ℝ) : Finset ℕ :=
  (𝒩 1 ⌊R⌋₊).filter fun r => Squarefree r ∧ r.Coprime N
noncomputable def Pfun (N : ℕ) (R : ℝ) (n : ℕ) : ℝ := ∑ r ∈ Rset N R, psi r n / r
noncomputable def P1 (N : ℕ) (R : ℝ) : ℝ := ∑ r ∈ Rset N R, (r : ℝ)⁻¹
lemma mem_Rset {N : ℕ} {R : ℝ} {r : ℕ} :
    r ∈ Rset N R ↔ (1 ≤ r ∧ r ≤ ⌊R⌋₊) ∧ Squarefree r ∧ r.Coprime N := by
  classical
  simp [Rset, 𝓉, 𝒵]
lemma Pfun_one (N : ℕ) (R : ℝ) : Pfun N R 1 = P1 N R := by
  refine 𝒧 rfl fun r _ => ?_
  rw [psi, Nat.gcd_one_right, fmp_one, one_div]
lemma card_Rset_le (N : ℕ) (R : ℝ) : (Rset N R).card ≤ ⌊R⌋₊ := by
  classical
  calc (Rset N R).card ≤ (𝒩 1 ⌊R⌋₊).card := Finset.card_filter_le _ _
    _ = ⌊R⌋₊ := by rw [𝔱]; omega
lemma abs_Pfun_le (N : ℕ) (R : ℝ) (n : ℕ) : |Pfun N R n| ≤ (⌊R⌋₊ : ℝ) := by
  calc |Pfun N R n| ≤ ∑ r ∈ Rset N R, |psi r n / r| := 𝔤 _ _
    _ ≤ ∑ r ∈ Rset N R, 1 := by
        refine 𝓑 fun r hr => ?_
        have hr1 : 1 ≤ r := (mem_Rset.mp hr).1.1
        have hrR : (0 : ℝ) < r := by exact_mod_cast hr1
        rw [abs_div, abs_of_pos hrR, div_le_one hrR]
        exact abs_psi_le (by omega) n
    _ = (Rset N R).card := by simp
    _ ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast card_Rset_le N R
noncomputable def tOf (δ r : ℕ) : ℕ :=
  ∏ p ∈ r.primeFactors.filter (fun p => ¬ p ∣ δ), p
lemma tOf_primes {δ r : ℕ} :
    ∀ p ∈ r.primeFactors.filter (fun p => ¬ p ∣ δ), p.Prime :=
  fun _ hp => 𝒱 (𝓉.mp hp).1
lemma squarefree_tOf (δ r : ℕ) : Squarefree (tOf δ r) :=
  squarefree_prod_primes tOf_primes
lemma tOf_ne_zero (δ r : ℕ) : tOf δ r ≠ 0 := (squarefree_tOf δ r).ne_zero
lemma tOf_primeFactors (δ r : ℕ) :
    (tOf δ r).primeFactors = r.primeFactors.filter (fun p => ¬ p ∣ δ) := 𝕷 tOf_primes
lemma coprime_tOf_left (δ r : ℕ) : Nat.Coprime δ (tOf δ r) := by
  refine ĕ fun p hp => ?_
  obtain ⟨hp1, hp2⟩ := 𝓉.mp hp
  exact (((𝒱 hp1).coprime_iff_not_dvd).mpr hp2).symm
lemma coprime_gcd_gcd_tOf (r δ m : ℕ) :
    (Nat.gcd r δ).Coprime (Nat.gcd (tOf δ r) m) := ė (𝓽 _ _)
    (𝔿 (𝖍 r δ) (coprime_tOf_left δ r))
lemma gcd_mul_split {r : ℕ} (hr : Squarefree r) {δ m : ℕ} (hδ : δ ≠ 0) (hm : m ≠ 0) :
    Nat.gcd r (δ * m) = Nat.gcd r δ * Nat.gcd (tOf δ r) m := by
  have hcop := coprime_gcd_gcd_tOf r δ m
  have h1 : Squarefree (Nat.gcd r (δ * m)) :=
    Squarefree.squarefree_of_dvd (𝓽 _ _) hr
  have hgl : Squarefree (Nat.gcd r δ) :=
    Squarefree.squarefree_of_dvd (𝓽 _ _) hr
  have hgr : Squarefree (Nat.gcd (tOf δ r) m) :=
    Squarefree.squarefree_of_dvd (𝓽 _ _) (squarefree_tOf δ r)
  have h2 : Squarefree (Nat.gcd r δ * Nat.gcd (tOf δ r) m) :=
    (Nat.squarefree_mul hcop).mpr ⟨hgl, hgr⟩
  have hpf : (Nat.gcd r (δ * m)).primeFactors
      = (Nat.gcd r δ * Nat.gcd (tOf δ r) m).primeFactors := by
    rw [𝔸 hr.ne_zero (mul_ne_zero hδ hm), Nat.primeFactors_mul hδ hm, Ė hcop, 𝔸 hr.ne_zero hδ, 𝔸 (tOf_ne_zero δ r) hm, tOf_primeFactors]
    ext p
    simp only [𝔎, Finset.mem_union, 𝓉]
    constructor
    · rintro ⟨hpr, hpδ | hpm⟩
      · exact Or.inl ⟨hpr, hpδ⟩
      · by_cases hdvd : p ∣ δ
        · exact Or.inl ⟨hpr, Nat.mem_primeFactors.mpr
            ⟨𝒱 hpr, hdvd, hδ⟩⟩
        · exact Or.inr ⟨⟨hpr, hdvd⟩, hpm⟩
    · rintro (⟨hpr, hpδ⟩ | ⟨⟨hpr, -⟩, hpm⟩)
      · exact ⟨hpr, Or.inl hpδ⟩
      · exact ⟨hpr, Or.inr hpm⟩
  calc Nat.gcd r (δ * m) = ∏ p ∈ (Nat.gcd r (δ * m)).primeFactors, p :=
        (𝒺 h1).symm
    _ = ∏ p ∈ (Nat.gcd r δ * Nat.gcd (tOf δ r) m).primeFactors, p := by rw [hpf]
    _ = Nat.gcd r δ * Nat.gcd (tOf δ r) m := 𝒺 h2
lemma psi_mul_split {r : ℕ} (hr : Squarefree r) {δ m : ℕ} (hδ : δ ≠ 0) (hm : m ≠ 0) :
    psi r (δ * m) = fmp (Nat.gcd r δ) * psi (tOf δ r) m := by
  rw [psi, psi, gcd_mul_split hr hδ hm, fmp_mul_coprime (coprime_gcd_gcd_tOf r δ m)]
noncomputable def Gker (t e : ℕ) : ℝ :=
  if e ∣ t then ∏ p ∈ e.primeFactors, (fmp p - 1) else 0
lemma psi_eq_sum_Gker {t m : ℕ} (ht : Squarefree t) (hm : m ≠ 0) :
    psi t m = ∑ e ∈ m.divisors, Gker t e := by
  classical
  have hg : Nat.gcd t m ∣ m := 𝖍 t m
  have hg_sf : Squarefree (Nat.gcd t m) :=
    Squarefree.squarefree_of_dvd (𝓽 t m) ht
  have hg0 : Nat.gcd t m ≠ 0 := Nat.gcd_ne_zero_left ht.ne_zero
  have hstep1 : ∀ e ∈ m.divisors, Gker t e
      = if e ∣ Nat.gcd t m then ∏ p ∈ e.primeFactors, (fmp p - 1) else 0 := by
    intro e he
    have hem : e ∣ m := (𝓁.mp he).1
    rw [Gker]
    by_cases h : e ∣ t
    · rw [if_pos h, if_pos (Nat.dvd_gcd h hem)]
    · rw [if_neg h, if_neg (fun hc => h (hc.trans (𝓽 t m)))]
  symm
  calc ∑ e ∈ m.divisors, Gker t e
      = ∑ e ∈ m.divisors, if e ∣ Nat.gcd t m then ∏ p ∈ e.primeFactors, (fmp p - 1) else 0 := 𝒧 rfl hstep1
    _ = ∑ e ∈ m.divisors.filter (fun e => e ∣ Nat.gcd t m),
          ∏ p ∈ e.primeFactors, (fmp p - 1) := (𝓶 _ _).symm
    _ = ∑ e ∈ (Nat.gcd t m).divisors, ∏ p ∈ e.primeFactors, (fmp p - 1) := by
        rw [Nat.divisors_filter_dvd_of_dvd hm hg]
    _ = ∑ e ∈ (Nat.gcd t m).divisors,
          if Squarefree e then ∏ p ∈ e.primeFactors, (fmp p - 1) else 0 := 𝒧 rfl fun e he =>
          (if_pos (Squarefree.squarefree_of_dvd (𝓁.mp he).1 hg_sf)).symm
    _ = ∏ p ∈ (Nat.gcd t m).primeFactors, (1 + (fmp p - 1)) :=
        sum_divisors_ite_squarefree_prod hg0 _
    _ = ∏ p ∈ (Nat.gcd t m).primeFactors, fmp p := 𝔥 rfl fun p _ => by ring
    _ = psi t m := by rw [psi, fmp_prod_primeFactors hg_sf]
section LSeriesFactorisation
variable {N : ℕ} [NeZero N]
noncomputable def eulerT (χ : DirichletCharacter ℂ N) (s : ℂ) (t : ℕ) : ℂ :=
  ∏ p ∈ t.primeFactors, (1 + ((fmp p - 1 : ℝ) : ℂ) * χ p * (p : ℂ) ^ (-s))
lemma natCast_prod_cpow (S : Finset ℕ) (w : ℂ) :
    ((∏ p ∈ S, p : ℕ) : ℂ) ^ w = ∏ p ∈ S, ((p : ℕ) : ℂ) ^ w := by
  classical
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a S ha ih =>
      rw [𝖇, 𝖇, 𝕲, Ĩ, ih]
omit [NeZero N] in
lemma Gker_char_term_eq_zero {t : ℕ} (ht : t ≠ 0) (χ : DirichletCharacter ℂ N) (s : ℂ) :
    ∀ e ∉ t.divisors,
      LSeries.term (fun e => ((Gker t e : ℝ) : ℂ) * χ e) s e = 0 := by
  intro e he
  rcases eq_or_ne e 0 with rfl | he0
  · exact LSeries.term_zero _ _
  · rw [LSeries.term_of_ne_zero he0]
    have h : ¬ e ∣ t := fun hd => he (𝓁.mpr ⟨hd, ht⟩)
    rw [Gker, if_neg h]
    simp
omit [NeZero N] in
lemma LSeriesSummable_Gker_char {t : ℕ} (ht : t ≠ 0) (χ : DirichletCharacter ℂ N) (s : ℂ) :
    LSeriesSummable (fun e => ((Gker t e : ℝ) : ℂ) * χ e) s :=
  summable_of_ne_finset_zero (Gker_char_term_eq_zero ht χ s)
omit [NeZero N] in
lemma LSeries_Gker_char {t : ℕ} (ht : Squarefree t) (χ : DirichletCharacter ℂ N) (s : ℂ) :
    LSeries (fun e => ((Gker t e : ℝ) : ℂ) * χ e) s = eulerT χ s t := by
  classical
  rw [LSeries, tsum_eq_sum (Gker_char_term_eq_zero ht.ne_zero χ s)]
  have hterm : ∀ e ∈ t.divisors,
      LSeries.term (fun e => ((Gker t e : ℝ) : ℂ) * χ e) s e
        = if Squarefree e then
            ∏ p ∈ e.primeFactors, (((fmp p - 1 : ℝ) : ℂ) * χ p * (p : ℂ) ^ (-s))
          else 0 := by
    intro e he
    obtain ⟨het, ht0⟩ := 𝓁.mp he
    have he0 : e ≠ 0 := by
      rintro rfl
      exact ht0 (𝔅 het)
    have hesf : Squarefree e := Squarefree.squarefree_of_dvd het ht
    have hχ : χ (e : ℕ) = ∏ p ∈ e.primeFactors, χ p := by
      conv_lhs => rw [← 𝒺 hesf]
      rw [ĉ, map_prod]
    have hpow : ((e : ℕ) : ℂ) ^ (-s) = ∏ p ∈ e.primeFactors, ((p : ℕ) : ℂ) ^ (-s) := by
      conv_lhs => rw [← 𝒺 hesf]
      exact natCast_prod_cpow _ _
    rw [LSeries.term_of_ne_zero he0, if_pos hesf, Gker, if_pos het, div_eq_mul_inv,
      ← 𝓹, hχ, hpow, Ģ, ← 𝔪,
      ← 𝔪]
  rw [𝒧 rfl hterm, sum_divisors_ite_squarefree_prod ht.ne_zero _, eulerT]
omit [NeZero N] in
lemma LSeriesSummable_char_psi {t : ℕ} (ht : t ≠ 0) (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable (fun k => χ k * ((psi t k : ℝ) : ℂ)) s := by
  refine LSeriesSummable_of_bounded_of_one_lt_re (m := (t : ℝ)) (fun n _ => ?_) hs
  rw [norm_mul, 𝒴, 𝒯]
  calc ‖χ (n : ZMod N)‖ * |psi t n| ≤ 1 * (t : ℝ) :=
        mul_le_mul (χ.norm_le_one _) (abs_psi_le ht n) (abs_nonneg _) one_pos.le
    _ = (t : ℝ) := one_mul _
lemma LSeries_char_psi_eq {t : ℕ} (ht : Squarefree t) (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) :
    LSeries (fun k => χ k * ((psi t k : ℝ) : ℂ)) s = eulerT χ s t * χ.LFunction s := by
  have hχsum : LSeriesSummable (fun n : ℕ => (χ n : ℂ)) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hconv : LSeries (fun k => χ k * ((psi t k : ℝ) : ℂ)) s
      = LSeries (LSeries.convolution (fun e => ((Gker t e : ℝ) : ℂ) * χ e) (fun n : ℕ => (χ n : ℂ))) s := by
    refine LSeries_congr (fun {n} hn => ?_) s
    simp only [LSeries.convolution_def]
    rw [𝕙 (fun a b => (((Gker t a : ℝ) : ℂ) * χ a) * χ b)]
    have h1 : ∀ a ∈ n.divisors,
        (((Gker t a : ℝ) : ℂ) * χ a) * χ ((n / a : ℕ)) = ((Gker t a : ℝ) : ℂ) * χ n := by
      intro a ha
      have hdvd := (𝓁.mp ha).1
      rw [mul_assoc]
      congr 1
      rw [← map_mul, ← 𝕲, 𝓿 hdvd]
    rw [𝒧 rfl h1, ← 𝓸, psi_eq_sum_Gker ht hn]
    push_cast
    ring
  rw [hconv, LSeries_convolution' (LSeriesSummable_Gker_char ht.ne_zero χ s) hχsum,
    LSeries_Gker_char ht χ s, DirichletCharacter.LFunction_eq_LSeries χ hs]
lemma LSeriesSummable_pointMass (δ : ℕ) (c : ℂ) (s : ℂ) :
    LSeriesSummable (fun m => if m = δ then c else 0) s := by
  refine summable_of_ne_finset_zero (s := {δ}) fun m hm => ?_
  have hmδ : m ≠ δ := by simpa using hm
  rcases eq_or_ne m 0 with rfl | h0
  · exact LSeries.term_zero _ _
  · rw [LSeries.term_of_ne_zero h0, if_neg hmδ, zero_div]
lemma LSeries_pointMass {δ : ℕ} (hδ : δ ≠ 0) (c : ℂ) (s : ℂ) :
    LSeries (fun m => if m = δ then c else 0) s = c * (δ : ℂ) ^ (-s) := by
  rw [LSeries, tsum_eq_single δ ?_]
  · rw [LSeries.term_of_ne_zero hδ, if_pos rfl, 𝓹, div_eq_mul_inv]
  · intro m hmδ
    rcases eq_or_ne m 0 with rfl | h0
    · exact LSeries.term_zero _ _
    · rw [LSeries.term_of_ne_zero h0, if_neg hmδ, zero_div]
lemma pointMass_convolution {δ : ℕ} (c : ℂ) (G : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    (LSeries.convolution (fun m => if m = δ then c else 0) G) n
      = if δ ∣ n then c * G (n / δ) else 0 := by
  classical
  simp only [LSeries.convolution_def]
  rw [𝕙 (fun a b => (if a = δ then c else 0) * G b)]
  have h1 : ∀ a ∈ n.divisors,
      (if a = δ then c else 0) * G (n / a) = if a = δ then c * G (n / a) else 0 := by
    intro a _
    split <;> simp
  rw [𝒧 rfl h1, 𝕸 n.divisors δ (fun a => c * G (n / a))]
  by_cases h : δ ∣ n
  · rw [if_pos (𝓁.mpr ⟨h, hn⟩), if_pos h]
  · rw [if_neg (fun hc => h (𝓁.mp hc).1), if_neg h]
noncomputable def Mr (χ : DirichletCharacter ℂ N) (z1 z2 : ℝ) (r : ℕ) (s : ℂ) : ℂ :=
  ∑ δ ∈ 𝒩 1 ⌊z2⌋₊,
    ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ δ * (δ : ℂ) ^ (-s)
      * eulerT χ s (tOf δ r)
omit [NeZero N] in
lemma bvA_psi_char_eq_sum {r : ℕ} (hr : Squarefree r) {z1 z2 : ℝ} (hz1 : 0 < z1)
    (hz12 : z1 ≤ z2) (χ : DirichletCharacter ℂ N) {n : ℕ} (hn : n ≠ 0) :
    ((bvA z1 z2 n * psi r n : ℝ) : ℂ) * χ n
      = ∑ δ ∈ 𝒩 1 ⌊z2⌋₊, ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ)
          * (LSeries.convolution (fun m => if m = δ then χ δ else 0)
              (fun k => χ k * ((psi (tOf δ r) k : ℝ) : ℂ))) n := by
  classical
  have hz2 : 0 ≤ z2 := le_trans hz1.le hz12
  have hstep : ∀ δ ∈ 𝒩 1 ⌊z2⌋₊,
      ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ)
        * (LSeries.convolution (fun m => if m = δ then χ δ else 0)
            (fun k => χ k * ((psi (tOf δ r) k : ℝ) : ℂ))) n
      = if δ ∣ n then ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ n
          * ((psi (tOf δ r) (n / δ) : ℝ) : ℂ) else 0 := by
    intro δ hδ
    rw [pointMass_convolution (χ δ) _ hn]
    by_cases h : δ ∣ n
    · rw [if_pos h, if_pos h]
      have hmul : χ (δ : ℕ) * χ ((n / δ : ℕ)) = χ n := by
        rw [← map_mul, ← 𝕲, 𝓿 h]
      rw [← hmul]
      ring
    · rw [if_neg h, if_neg h, mul_zero]
  rw [𝒧 rfl hstep]
  have hre : (bvA z1 z2 n * psi r n : ℝ)
      = ∑ δ ∈ n.divisors, bvLam z1 z2 δ * fmp (Nat.gcd r δ) * psi (tOf δ r) (n / δ) := by
    rw [bvA, 𝓸]
    refine 𝒧 rfl fun δ hδ => ?_
    have hdvd := (𝓁.mp hδ).1
    have hδ0 : δ ≠ 0 := by
      rintro rfl
      exact hn (𝔅 hdvd)
    have hm0 : n / δ ≠ 0 := by
      have := Nat.div_pos (𝔓 (𝒲 hn) hdvd) (𝒲 hδ0)
      omega
    have hsplit : psi r n = fmp (Nat.gcd r δ) * psi (tOf δ r) (n / δ) := by
      conv_lhs => rw [show n = δ * (n / δ) from (𝓿 hdvd).symm]
      exact psi_mul_split hr hδ0 hm0
    rw [hsplit]
    ring
  have hLHS : ((bvA z1 z2 n * psi r n : ℝ) : ℂ) * χ n
      = ∑ δ ∈ n.divisors, ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ n
          * ((psi (tOf δ r) (n / δ) : ℝ) : ℂ) := by
    rw [hre]
    push_cast
    rw [𝓸]
    exact 𝒧 rfl fun δ _ => by ring
  rw [hLHS]
  have htail : ∀ δ ∈ n.divisors, δ ∉ n.divisors ∩ 𝒩 1 ⌊z2⌋₊ →
      ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ n
        * ((psi (tOf δ r) (n / δ) : ℝ) : ℂ) = 0 := by
    intro δ hδ hδ'
    have hδ1 : 1 ≤ δ := 𝕬 hδ
    have hgt : ⌊z2⌋₊ < δ := by
      by_contra hle
      exact hδ' (𝔎.mpr ⟨hδ, 𝒵.mpr ⟨hδ1, by omega⟩⟩)
    have hz2δ : z2 ≤ (δ : ℝ) := le_of_lt ((Nat.floor_lt hz2).mp hgt)
    rw [bvLam_eq_zero hz1 hz12 hz2δ]
    simp
  have hleft : ∑ δ ∈ n.divisors, ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ n
      * ((psi (tOf δ r) (n / δ) : ℝ) : ℂ)
    = ∑ δ ∈ n.divisors ∩ 𝒩 1 ⌊z2⌋₊,
        ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ n
          * ((psi (tOf δ r) (n / δ) : ℝ) : ℂ) :=
    (𝔄 𝕟 htail).symm
  have hright : ∑ δ ∈ 𝒩 1 ⌊z2⌋₊,
      (if δ ∣ n then ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ n
        * ((psi (tOf δ r) (n / δ) : ℝ) : ℂ) else 0)
    = ∑ δ ∈ n.divisors ∩ 𝒩 1 ⌊z2⌋₊,
        ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ n
          * ((psi (tOf δ r) (n / δ) : ℝ) : ℂ) := by
    rw [← 𝓶]
    refine 𝒧 ?_ fun δ _ => rfl
    ext δ
    simp only [𝓉, 𝔎, 𝒵, 𝓁]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h3, hn⟩, h1, h2⟩
    · rintro ⟨⟨h1, -⟩, h2, h3⟩
      exact ⟨⟨h2, h3⟩, h1⟩
  rw [hleft, hright]
theorem LSeries_bvA_psi_eq_LFunction_mul_Mr {r : ℕ} (hr : Squarefree r) {z1 z2 : ℝ}
    (hz1 : 0 < z1) (hz12 : z1 ≤ z2) (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((bvA z1 z2 n * psi r n : ℝ) : ℂ) * χ n) s
      = χ.LFunction s * Mr χ z1 z2 r s := by
  classical
  have hterm : ∀ n : ℕ,
      LSeries.term (fun n => ((bvA z1 z2 n * psi r n : ℝ) : ℂ) * χ n) s n
        = ∑ δ ∈ 𝒩 1 ⌊z2⌋₊, ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ)
            * LSeries.term (LSeries.convolution (fun m => if m = δ then χ δ else 0)
                (fun k => χ k * ((psi (tOf δ r) k : ℝ) : ℂ))) s n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, bvA_psi_char_eq_sum hr hz1 hz12 χ hn, Ļ]
      refine 𝒧 rfl fun δ _ => ?_
      rw [LSeries.term_of_ne_zero hn, mul_div_assoc]
  have hsummand : ∀ δ ∈ 𝒩 1 ⌊z2⌋₊,
      Summable (fun n => ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ)
        * LSeries.term (LSeries.convolution (fun m => if m = δ then χ δ else 0)
            (fun k => χ k * ((psi (tOf δ r) k : ℝ) : ℂ))) s n) := by
    intro δ _
    exact ((LSeriesSummable_pointMass δ (χ δ) s).convolution
      (LSeriesSummable_char_psi (tOf_ne_zero δ r) χ hs)).mul_left _
  rw [LSeries, tsum_congr hterm, Summable.tsum_finsetSum hsummand]
  have hpiece : ∀ δ ∈ 𝒩 1 ⌊z2⌋₊,
      (∑' n, ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ)
        * LSeries.term (LSeries.convolution (fun m => if m = δ then χ δ else 0)
            (fun k => χ k * ((psi (tOf δ r) k : ℝ) : ℂ))) s n)
      = ((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ)
          * (χ δ * (δ : ℂ) ^ (-s) * (eulerT χ s (tOf δ r) * χ.LFunction s)) := by
    intro δ hδ
    have hδ0 : δ ≠ 0 := by
      have := (𝒵.mp hδ).1
      omega
    rw [tsum_mul_left]
    congr 1
    calc ∑' n, LSeries.term (LSeries.convolution (fun m => if m = δ then χ δ else 0)
            (fun k => χ k * ((psi (tOf δ r) k : ℝ) : ℂ))) s n
        = LSeries (LSeries.convolution (fun m => if m = δ then χ δ else 0)
            (fun k => χ k * ((psi (tOf δ r) k : ℝ) : ℂ))) s := rfl
      _ = LSeries (fun m => if m = δ then χ δ else 0) s
            * LSeries (fun k => χ k * ((psi (tOf δ r) k : ℝ) : ℂ)) s :=
          LSeries_convolution' (LSeriesSummable_pointMass δ (χ δ) s)
            (LSeriesSummable_char_psi (tOf_ne_zero δ r) χ hs)
      _ = χ δ * (δ : ℂ) ^ (-s) * (eulerT χ s (tOf δ r) * χ.LFunction s) := by
          rw [LSeries_pointMass hδ0 (χ δ) s, LSeries_char_psi_eq (squarefree_tOf δ r) χ hs]
  rw [𝒧 rfl hpiece, Mr, 𝓭]
  exact 𝒧 rfl fun δ _ => by ring
omit [NeZero N] in
lemma norm_eulerT_le (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 ≤ s.re) (t : ℕ) :
    ‖eulerT χ s t‖ ≤ ∏ p ∈ t.primeFactors, ((p : ℝ) + 1) := by
  rw [eulerT]
  refine (Finset.norm_prod_le _ _).trans
    (𝓼 (fun p _ => norm_nonneg _) fun p hp => ?_)
  have hp' := 𝒱 hp
  have hfactor : ‖((fmp p - 1 : ℝ) : ℂ) * χ p * (p : ℂ) ^ (-s)‖ ≤ (p : ℝ) := by
    rw [norm_mul, norm_mul, 𝒴, 𝒯]
    have h1 : |fmp p - 1| = (p : ℝ) := by
      rw [fmp_prime hp', show -((p : ℝ) - 1) - 1 = -(p : ℝ) from by ring, abs_neg,
        abs_of_nonneg (by positivity)]
    have h2 : ‖χ (p : ZMod N)‖ ≤ 1 := χ.norm_le_one _
    have h3 : ‖((p : ℕ) : ℂ) ^ (-s)‖ ≤ 1 := by
      rw [𝓄 hp'.pos]
      refine 𝒹 (by exact_mod_cast hp'.one_lt.le) ?_
      simp [hs]
    rw [h1]
    calc (p : ℝ) * ‖χ (p : ZMod N)‖ * ‖((p : ℕ) : ℂ) ^ (-s)‖
        ≤ (p : ℝ) * 1 * 1 := by gcongr
      _ = (p : ℝ) := by ring
  calc ‖1 + ((fmp p - 1 : ℝ) : ℂ) * χ p * (p : ℂ) ^ (-s)‖
      ≤ ‖(1 : ℂ)‖ + ‖((fmp p - 1 : ℝ) : ℂ) * χ p * (p : ℂ) ^ (-s)‖ := norm_add_le _ _
    _ ≤ 1 + (p : ℝ) := by rw [norm_one]; linarith
    _ = (p : ℝ) + 1 := by ring
lemma prod_primeFactors_add_one_le {r : ℕ} (hr : Squarefree r) :
    ∏ p ∈ r.primeFactors, ((p : ℝ) + 1) ≤ (r : ℝ) ^ 2 := by
  have h4 : ∏ p ∈ r.primeFactors, (p : ℝ) = (r : ℝ) := by
    rw [← ĉ, 𝒺 hr]
  calc ∏ p ∈ r.primeFactors, ((p : ℝ) + 1)
      ≤ ∏ p ∈ r.primeFactors, (2 * (p : ℝ)) := by
        refine 𝓼 (fun p _ => by positivity) fun p hp => ?_
        have h : (1 : ℝ) ≤ (p : ℝ) := by
          exact_mod_cast (𝒱 hp).one_lt.le
        linarith
    _ = (∏ p ∈ r.primeFactors, (2 : ℝ)) * ∏ p ∈ r.primeFactors, (p : ℝ) := 𝔪
    _ ≤ (∏ p ∈ r.primeFactors, (p : ℝ)) * ∏ p ∈ r.primeFactors, (p : ℝ) := by
        refine mul_le_mul_of_nonneg_right
          (𝓼 (fun p _ => by norm_num) fun p hp => ?_)
          (𝕺 fun p _ => by positivity)
        exact_mod_cast (𝒱 hp).two_le
    _ = (r : ℝ) ^ 2 := by rw [h4]; ring
omit [NeZero N] in
theorem norm_Mr_le {r : ℕ} (hr : Squarefree r) {z1 z2 : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖Mr χ z1 z2 r s‖ ≤ z2 * (r : ℝ) ^ 3 := by
  have hr1 : 1 ≤ r := 𝔍.mpr hr.ne_zero
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hz2 : 0 ≤ z2 := by linarith
  have hterm : ∀ δ ∈ 𝒩 1 ⌊z2⌋₊,
      ‖((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ δ * (δ : ℂ) ^ (-s)
          * eulerT χ s (tOf δ r)‖ ≤ (r : ℝ) ^ 3 := by
    intro δ hδ
    have hδ1 : 1 ≤ δ := (𝒵.mp hδ).1
    have h1 : ‖((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ)‖ ≤ (r : ℝ) := by
      rw [𝒴, 𝒯, abs_mul]
      calc |bvLam z1 z2 δ| * |fmp (Nat.gcd r δ)| ≤ 1 * (r : ℝ) :=
            mul_le_mul (abs_bvLam_le_one hz1 hz12 δ) (abs_psi_le hr.ne_zero δ)
              (abs_nonneg _) one_pos.le
        _ = (r : ℝ) := one_mul _
    have h2 : ‖χ ((δ : ℕ) : ZMod N)‖ ≤ 1 := χ.norm_le_one _
    have h3 : ‖((δ : ℕ) : ℂ) ^ (-s)‖ ≤ 1 := by
      rw [𝓄 (by omega)]
      exact 𝒹 (by exact_mod_cast hδ1) (by simp [hs])
    have h4 : ‖eulerT χ s (tOf δ r)‖ ≤ (r : ℝ) ^ 2 := by
      refine (norm_eulerT_le χ hs _).trans (le_trans ?_ (prod_primeFactors_add_one_le hr))
      have hsubset : (tOf δ r).primeFactors ⊆ r.primeFactors := by
        rw [tOf_primeFactors]
        exact Finset.filter_subset _ _
      have hone : (1 : ℝ) ≤ ∏ p ∈ r.primeFactors \ (tOf δ r).primeFactors, ((p : ℝ) + 1) := by
        calc (1 : ℝ) = ∏ _p ∈ r.primeFactors \ (tOf δ r).primeFactors, (1 : ℝ) :=
              ŉ.symm
          _ ≤ ∏ p ∈ r.primeFactors \ (tOf δ r).primeFactors, ((p : ℝ) + 1) := by
              refine 𝓼 (fun p _ => zero_le_one) fun p hp => ?_
              have h : (1 : ℝ) ≤ (p : ℝ) := by
                exact_mod_cast
                  (𝒱 (Finset.mem_sdiff.mp hp).1).one_lt.le
              linarith
      calc ∏ p ∈ (tOf δ r).primeFactors, ((p : ℝ) + 1)
          ≤ (∏ p ∈ r.primeFactors \ (tOf δ r).primeFactors, ((p : ℝ) + 1))
            * ∏ p ∈ (tOf δ r).primeFactors, ((p : ℝ) + 1) :=
            le_mul_of_one_le_left (𝕺 fun p _ => by positivity) hone
        _ = ∏ p ∈ r.primeFactors, ((p : ℝ) + 1) := Ń hsubset
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ)‖ * ‖χ ((δ : ℕ) : ZMod N)‖
          * ‖((δ : ℕ) : ℂ) ^ (-s)‖ * ‖eulerT χ s (tOf δ r)‖
        ≤ (r : ℝ) * 1 * 1 * (r : ℝ) ^ 2 := by
          refine mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by linarith))
            h3 (norm_nonneg _) (by positivity)) h4 (norm_nonneg _) (by positivity)
      _ = (r : ℝ) ^ 3 := by ring
  calc ‖Mr χ z1 z2 r s‖
      ≤ ∑ δ ∈ 𝒩 1 ⌊z2⌋₊,
          ‖((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * χ δ * (δ : ℂ) ^ (-s)
            * eulerT χ s (tOf δ r)‖ := norm_sum_le _ _
    _ ≤ ∑ _δ ∈ 𝒩 1 ⌊z2⌋₊, (r : ℝ) ^ 3 := 𝓑 hterm
    _ = (⌊z2⌋₊ : ℝ) * (r : ℝ) ^ 3 := by
        rw [𝔩, 𝔱, nsmul_eq_mul]
        norm_num
    _ ≤ z2 * (r : ℝ) ^ 3 := by
        refine mul_le_mul_of_nonneg_right (𝕰 hz2) (by positivity)
lemma sum_Icc_inv_le (K : ℕ) :
    ∑ k ∈ 𝒩 1 K, ((k : ℝ))⁻¹ ≤ 1 + 𝒞 K := by
  have h1 : ∑ k ∈ 𝒩 1 K, ((k : ℝ))⁻¹ = ((harmonic K : ℚ) : ℝ) := by
    induction K with
    | zero => simp [harmonic_zero]
    | succ n ih =>
        rw [ŀ (by omega : 1 ≤ n + 1), ih, harmonic_succ]
        push_cast
        ring
  rw [h1]
  exact harmonic_le_one_add_log K
lemma sum_inv_multiples_le {r M : ℕ} (hr : 1 ≤ r) {z2 : ℝ} (hM : (M : ℝ) ≤ z2)
    (hz2 : 1 ≤ z2) :
    ∑ δ ∈ (𝒩 1 M).filter (fun δ => r ∣ δ), ((δ : ℝ))⁻¹
      ≤ (r : ℝ)⁻¹ * (1 + 𝒞 z2) := by
  classical
  have hr0 : r ≠ 0 := by omega
  have hreindex : ∑ δ ∈ (𝒩 1 M).filter (fun δ => r ∣ δ), ((δ : ℝ))⁻¹
      = ∑ k ∈ 𝒩 1 (M / r), ((r * k : ℕ) : ℝ)⁻¹ := by
    refine 𝖆 (i := fun δ => δ / r) (j := fun k => r * k) ?_ ?_ ?_ ?_ ?_
    · intro δ hδ
      obtain ⟨hδI, hdvd⟩ := 𝓉.mp hδ
      obtain ⟨hδ1, hδM⟩ := 𝒵.mp hδI
      refine 𝒵.mpr ⟨?_, Nat.div_le_div_right hδM⟩
      rw [Nat.one_le_div_iff (by omega)]
      exact 𝔓 (by omega) hdvd
    · intro k hk
      obtain ⟨hk1, hkM⟩ := 𝒵.mp hk
      have hkr : k * r ≤ M := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp hkM
      have hrk : r * k ≤ M := by rwa [Nat.mul_comm r k]
      refine 𝓉.mpr ⟨𝒵.mpr ⟨?_, hrk⟩, dvd_mul_right r k⟩
      exact 𝔍.mpr (Nat.mul_ne_zero (by omega) (by omega))
    · intro δ hδ
      exact 𝓿 (𝓉.mp hδ).2
    · intro k _
      exact Nat.mul_div_cancel_left k (by omega)
    · intro δ hδ
      rw [𝓿 (𝓉.mp hδ).2]
  rw [hreindex]
  have hsplit : ∑ k ∈ 𝒩 1 (M / r), ((r * k : ℕ) : ℝ)⁻¹
      = (r : ℝ)⁻¹ * ∑ k ∈ 𝒩 1 (M / r), ((k : ℝ))⁻¹ := by
    rw [𝓭]
    refine 𝒧 rfl fun k _ => ?_
    push_cast
    rw [mul_inv]
  rw [hsplit]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_Icc_inv_le (M / r)).trans ?_
  have hlog : 𝒞 (M / r : ℕ) ≤ 𝒞 z2 := by
    rcases 𝓂 (M / r) with h0 | hpos
    · rw [h0]
      simp only [𝓥, Real.log_zero]
      exact 𝒿 hz2
    · refine 𝓛 (by exact_mod_cast hpos) ?_
      calc ((M / r : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.div_le_self M r
        _ ≤ z2 := hM
  linarith
omit [NeZero N] in
theorem norm_Mr_one_principal_le {r : ℕ} (hr : Squarefree r) (hrN : r.Coprime N)
    {z1 z2 : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2) (hz2 : 1 ≤ z2) :
    ‖Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1‖
      ≤ ((r.totient : ℝ) / r) * (1 + 𝒞 z2) := by
  classical
  have hr1 : 1 ≤ r := 𝔍.mpr hr.ne_zero
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have heuler0 : ∀ δ : ℕ, ¬ r ∣ δ →
      eulerT (1 : DirichletCharacter ℂ N) 1 (tOf δ r) = 0 := by
    intro δ hnd
    have hex : ∃ p ∈ r.primeFactors, ¬ p ∣ δ := by
      by_contra hcon
      push Not at hcon
      apply hnd
      calc r = ∏ p ∈ r.primeFactors, p := (𝒺 hr).symm
        _ ∣ δ := ń δ
            (fun p hp => (𝒱 hp).prime) hcon
    obtain ⟨p, hpr, hpδ⟩ := hex
    have hp' := 𝒱 hpr
    refine ņ (i := p) ?_ ?_
    · rw [tOf_primeFactors, 𝓉]
      exact ⟨hpr, hpδ⟩
    · have hpN : IsUnit ((p : ℕ) : ZMod N) := by
        rw [ZMod.isUnit_iff_coprime]
        exact 𝔿 (𝕞 hpr) hrN
      rw [MulChar.one_apply hpN, fmp_prime hp',
        show ((-((p : ℝ) - 1) - 1 : ℝ) : ℂ) = -((p : ℕ) : ℂ) from by push_cast; ring]
      have hp0 : ((p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hp'.ne_zero
      rw [į]
      field_simp
      norm_num
  have htOf_one : ∀ δ : ℕ, r ∣ δ → tOf δ r = 1 := by
    intro δ hdvd
    rw [tOf]
    have hempty : r.primeFactors.filter (fun p => ¬ p ∣ δ) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      simp only [not_not]
      exact (𝕞 hp).trans hdvd
    rw [hempty, Ň]
  have hterm : ∀ δ ∈ 𝒩 1 ⌊z2⌋₊,
      ‖((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * (1 : DirichletCharacter ℂ N) δ
          * (δ : ℂ) ^ (-(1 : ℂ)) * eulerT (1 : DirichletCharacter ℂ N) 1 (tOf δ r)‖
        ≤ if r ∣ δ then (r.totient : ℝ) * ((δ : ℝ))⁻¹ else 0 := by
    intro δ hδ
    have hδ1 : 1 ≤ δ := (𝒵.mp hδ).1
    by_cases h : r ∣ δ
    · rw [if_pos h, htOf_one δ h,
        show eulerT (1 : DirichletCharacter ℂ N) 1 1 = 1 from by simp [eulerT], mul_one,
        Nat.gcd_eq_left h, norm_mul, norm_mul]
      have h1 : ‖((bvLam z1 z2 δ * fmp r : ℝ) : ℂ)‖ ≤ (r.totient : ℝ) := by
        rw [𝒴, 𝒯, abs_mul]
        calc |bvLam z1 z2 δ| * |fmp r| ≤ 1 * (r.totient : ℝ) :=
              mul_le_mul (abs_bvLam_le_one hz1 hz12 δ) (abs_fmp_le_totient r)
                (abs_nonneg _) one_pos.le
          _ = (r.totient : ℝ) := one_mul _
      have h2 : ‖(1 : DirichletCharacter ℂ N) ((δ : ℕ) : ZMod N)‖ ≤ 1 :=
        (1 : DirichletCharacter ℂ N).norm_le_one _
      have h3 : ‖((δ : ℕ) : ℂ) ^ (-(1 : ℂ))‖ = ((δ : ℝ))⁻¹ := by
        rw [𝓄 (by omega)]
        norm_num [𝕍]
      rw [h3]
      calc ‖((bvLam z1 z2 δ * fmp r : ℝ) : ℂ)‖ * ‖(1 : DirichletCharacter ℂ N) ((δ:ℕ) : ZMod N)‖
            * ((δ : ℝ))⁻¹
          ≤ (r.totient : ℝ) * 1 * ((δ : ℝ))⁻¹ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) (by positivity)
        _ = (r.totient : ℝ) * ((δ : ℝ))⁻¹ := by ring
    · rw [if_neg h, heuler0 δ h, mul_zero, norm_zero]
  calc ‖Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1‖
      ≤ ∑ δ ∈ 𝒩 1 ⌊z2⌋₊,
          ‖((bvLam z1 z2 δ * fmp (Nat.gcd r δ) : ℝ) : ℂ) * (1 : DirichletCharacter ℂ N) δ
            * (δ : ℂ) ^ (-(1 : ℂ)) * eulerT (1 : DirichletCharacter ℂ N) 1 (tOf δ r)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ δ ∈ 𝒩 1 ⌊z2⌋₊, (if r ∣ δ then (r.totient : ℝ) * ((δ : ℝ))⁻¹ else 0) := 𝓑 hterm
    _ = (r.totient : ℝ) * ∑ δ ∈ (𝒩 1 ⌊z2⌋₊).filter (fun δ => r ∣ δ), ((δ : ℝ))⁻¹ := by
        rw [← 𝓶, 𝓭]
    _ ≤ (r.totient : ℝ) * ((r : ℝ)⁻¹ * (1 + 𝒞 z2)) := by
        refine mul_le_mul_of_nonneg_left
          (sum_inv_multiples_le hr1 (𝕰 (by linarith)) hz2) (by positivity)
    _ = ((r.totient : ℝ) / r) * (1 + 𝒞 z2) := by ring
end LSeriesFactorisation
noncomputable def Fdet {N : ℕ} (χ : DirichletCharacter ℂ N) (z1 z2 R X : ℝ) (ρ : ℂ) : ℂ :=
  ∑' n : ℕ, if z1 < (n : ℝ) then
    ((bvA z1 z2 n * Pfun N R n * 𝒜 (-(n : ℝ) / X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ)
  else 0
lemma abs_bvA_le {z1 z2 : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2) (n : ℕ) :
    |bvA z1 z2 n| ≤ (n : ℝ) := by
  calc |bvA z1 z2 n| ≤ ∑ δ ∈ n.divisors, |bvLam z1 z2 δ| := 𝔤 _ _
    _ ≤ ∑ _δ ∈ n.divisors, 1 := 𝓑 fun δ _ => abs_bvLam_le_one hz1 hz12 δ
    _ = (n.divisors.card : ℝ) := by simp
    _ ≤ (n : ℝ) := by
        rcases 𝓂 n with rfl | hn
        · simp
        · have hsub : n.divisors ⊆ 𝒩 1 n := fun d hd =>
            𝒵.mpr ⟨𝕬 hd, 𝔓 hn (𝓁.mp hd).1⟩
          have hcard := Finset.card_le_card hsub
          rw [𝔱, Nat.add_sub_cancel] at hcard
          exact_mod_cast hcard
set_option maxHeartbeats 4000000 in
lemma summable_fdetTerm {N : ℕ} (χ : DirichletCharacter ℂ N) {z1 z2 R X : ℝ}
    (hz1 : 0 < z1) (hz12 : z1 < z2) (hX : 0 < X) {ρ : ℂ} (hρ : 0 ≤ ρ.re) :
    Summable (fun n : ℕ => if z1 < (n : ℝ) then
      ((bvA z1 z2 n * Pfun N R n * 𝒜 (-(n : ℝ) / X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ)
    else 0) := by
  have hq1 : |𝒜 (-1 / X)| < 1 := by
    rw [abs_of_pos (𝒤 _), 𝕾, neg_div]
    have h0 : (0 : ℝ) < 1 / X := one_div_pos.mpr hX
    linarith
  have hsum : Summable (fun n : ℕ => (⌊R⌋₊ : ℝ) * ((n : ℝ) ^ (1 : ℕ)
      * 𝒜 (-1 / X) ^ n)) :=
    (summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [𝒯])).mul_left _
  refine Summable.of_norm_bounded hsum ?_
  intro n
  by_cases h : z1 < (n : ℝ)
  · rw [if_pos h]
    have hn1 : 1 ≤ n := by
      rcases 𝓂 n with rfl | h1
      · rw [𝓥] at h
        linarith
      · exact h1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [norm_mul, norm_mul, 𝒴, 𝒯]
    have h1 : |bvA z1 z2 n * Pfun N R n * 𝒜 (-(n : ℝ) / X)|
        ≤ (n : ℝ) * (⌊R⌋₊ : ℝ) * 𝒜 (-1 / X) ^ n := by
      rw [abs_mul, abs_mul, abs_of_pos (𝒤 _)]
      have hexp : 𝒜 (-(n : ℝ) / X) = 𝒜 (-1 / X) ^ n := by
        rw [← 𝔐]
        congr 1
        field_simp
      rw [hexp]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (𝒤 _).le n)
      exact mul_le_mul (abs_bvA_le hz1 hz12 n) (abs_Pfun_le N R n) (abs_nonneg _)
        (𝒳 n)
    have h2 : ‖χ ((n : ℕ) : ZMod N)‖ ≤ 1 := χ.norm_le_one _
    have h3 : ‖((n : ℕ) : ℂ) ^ (-ρ)‖ ≤ 1 := by
      rw [𝓄 (by omega)]
      exact 𝒹 (by exact_mod_cast hn1) (by simp [hρ])
    calc |bvA z1 z2 n * Pfun N R n * 𝒜 (-(n : ℝ) / X)| * ‖χ ((n : ℕ) : ZMod N)‖
          * ‖((n : ℕ) : ℂ) ^ (-ρ)‖
        ≤ ((n : ℝ) * (⌊R⌋₊ : ℝ) * 𝒜 (-1 / X) ^ n) * 1 * 1 := by
          have hb0 : (0 : ℝ) ≤ (n : ℝ) * (⌊R⌋₊ : ℝ) * 𝒜 (-1 / X) ^ n :=
            mul_nonneg (mul_nonneg (𝒳 n) (𝒳 _))
              (pow_nonneg (𝒤 _).le n)
          exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) hb0) h3 (norm_nonneg _)
            (mul_nonneg hb0 zero_le_one)
      _ = (⌊R⌋₊ : ℝ) * ((n : ℝ) ^ (1 : ℕ) * 𝒜 (-1 / X) ^ n) := by ring
  · rw [if_neg h, norm_zero]
    exact mul_nonneg (𝒳 _)
      (mul_nonneg (pow_nonneg (𝒳 _) _) (pow_nonneg (𝒤 _).le _))
open scoped Classical in
noncomputable def Epole {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 R X : ℝ) (ρ : ℂ) : ℂ :=
  if χ = 1 then
    𝒝 (1 - ρ) * (X : ℂ) ^ ((1 : ℂ) - ρ) * ((N.totient : ℂ) / N)
      * ∑ r ∈ Rset N R, ((r : ℂ))⁻¹ * Mr χ z1 z2 r 1
  else 0
lemma Epole_eq_zero {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    (z1 z2 R X : ℝ) (ρ : ℂ) : Epole χ z1 z2 R X ρ = 0 := by
  rw [Epole, if_neg hχ]
def DetectionEstimate {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 R X : ℝ) (ρ : ℂ) : Prop :=
  ‖Fdet χ z1 z2 R X ρ + ((𝒜 (-1 / X) * P1 N R : ℝ) : ℂ)
      - Epole χ z1 z2 R X ρ‖ ≤ P1 N R / 8
end Detector
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section RealLemmas
lemma exp_abs_le_two_mul_cosh (x : ℝ) : 𝒜 |x| ≤ 2 * 𝓆 x := by
  rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;>
    rw [h, Real.cosh_eq] <;>
    [linarith [(𝒤 (-x)).le]; linarith [(𝒤 x).le]]
lemma norm_sin_le_exp (z : ℂ) : ‖𝒣 z‖ ≤ 𝒜 |z.im| := by
  rw [𝕑]
  calc ‖𝒣 z.re * 𝖟 z.im + 𝓃 z.re * 𝖞 z.im * I‖
      ≤ ‖𝒣 z.re * 𝖟 z.im‖ +
        ‖𝓃 z.re * 𝖞 z.im * I‖ := norm_add_le _ _
    _ = ‖((𝔬 z.re * 𝓆 z.im : ℝ) : ℂ)‖ +
        ‖((𝔷 z.re * 𝓅 z.im : ℝ) : ℂ) * I‖ := by
        rw [← 𝔛, ← 𝔖, ← 𝔝,
          ← 𝔕, ← 𝔹, ← 𝔹]
    _ = |𝔬 z.re * 𝓆 z.im| + |𝔷 z.re * 𝓅 z.im| := by
        rw [norm_mul, 𝕒, mul_one, 𝒴, 𝒴, 𝒯, 𝒯]
    _ = |𝔬 z.re| * |𝓆 z.im| + |𝔷 z.re| * |𝓅 z.im| := by
        rw [abs_mul, abs_mul]
    _ ≤ 1 * 𝓆 |z.im| + 1 * 𝓅 |z.im| := by
        rw [abs_of_pos (𝕥 _)]
        gcongr
        · exact Real.abs_sin_le_one _
        · rw [Real.cosh_abs]
        · exact Real.abs_cos_le_one _
        · rw [Ą]
    _ = 𝒜 |z.im| := by rw [one_mul, one_mul, Real.cosh_add_sinh]
lemma norm_Gamma_le_Gamma_re {z : ℂ} (hz : 0 < z.re) :
    ‖𝒝 z‖ ≤ 𝔁 z.re := by
  rw [𝕘 hz, 𝔉 hz, 𝕦]
  refine (Ď _).trans (le_of_eq ?_)
  refine 𝔭 measurableSet_Ioi fun x hx => ?_
  rw [norm_mul, 𝒴, 𝒯, Real.abs_exp, 𝒨 hx, 𝒦, 𝒭]
lemma Real_Gamma_le_two {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : 𝔁 x ≤ 2 := by
  have hint1 : 𝔏
      (fun t : ℝ => 𝒜 (-t) * t ^ ((1:ℝ) - 1)) (Ioi 0) := 𝔗 one_pos
  have hint2 : 𝔏
      (fun t : ℝ => 𝒜 (-t) * t ^ ((2:ℝ) - 1)) (Ioi 0) := 𝔗 two_pos
  have hx0 : 0 < x := by linarith
  rw [𝔉 hx0]
  have step : ∫ t in Ioi (0:ℝ), 𝒜 (-t) * t ^ (x - 1) ≤
      ∫ t in Ioi (0:ℝ), (𝒜 (-t) * t ^ ((1:ℝ) - 1) + 𝒜 (-t) * t ^ ((2:ℝ) - 1)) := by
    refine Č (𝔗 hx0)
      (hint1.add hint2) measurableSet_Ioi fun t ht => ?_
    have ht0 : (0:ℝ) < t := ht
    have hbound : t ^ (x - 1) ≤ t ^ ((1:ℝ) - 1) + t ^ ((2:ℝ) - 1) := by
      rcases le_or_gt t 1 with h | h
      · have : t ^ (x - 1) ≤ (1:ℝ) := Real.rpow_le_one ht0.le h (by linarith)
        have h0 : t ^ ((1:ℝ) - 1) = 1 := by norm_num
        have h1' : (0:ℝ) ≤ t ^ ((2:ℝ) - 1) := 𝒢 ht0.le _
        linarith
      · have : t ^ (x - 1) ≤ t ^ ((2:ℝ) - 1) := 𝒡 h.le (by linarith)
        have h1' : (0:ℝ) ≤ t ^ ((1:ℝ) - 1) := 𝒢 ht0.le _
        linarith
    have := mul_le_mul_of_nonneg_left hbound (Real.exp_nonneg (-t))
    linarith [this]
  calc ∫ t in Ioi (0:ℝ), 𝒜 (-t) * t ^ (x - 1)
      ≤ ∫ t in Ioi (0:ℝ), (𝒜 (-t) * t ^ ((1:ℝ) - 1) + 𝒜 (-t) * t ^ ((2:ℝ) - 1)) := step
    _ = (∫ t in Ioi (0:ℝ), 𝒜 (-t) * t ^ ((1:ℝ) - 1)) +
        ∫ t in Ioi (0:ℝ), 𝒜 (-t) * t ^ ((2:ℝ) - 1) := 𝕁 hint1 hint2
    _ = 𝔁 1 + 𝔁 2 := by
      rw [← 𝔉 one_pos, ← 𝔉 two_pos]
    _ = 2 := by rw [Real.Gamma_one, Real.Gamma_two]; norm_num
lemma Real_Gamma_le_four {x : ℝ} (h1 : 1/2 ≤ x) (h2 : x ≤ 3/2) : 𝔁 x ≤ 4 := by
  rcases le_or_gt 1 x with h | h
  · linarith [Real_Gamma_le_two h (by linarith)]
  · have hx0 : 0 < x := by linarith
    have hΓ1 : 𝔁 (x + 1) ≤ 2 := Real_Gamma_le_two (by linarith) (by linarith)
    have hΓ2 : 𝔁 (x + 1) = x * 𝔁 x := Real.Gamma_add_one hx0.ne'
    have hpos : 0 < 𝔁 x := Real.Gamma_pos_of_pos hx0
    nlinarith
lemma rpow_mvt {σ : ℝ} (hσ : 0 < σ) {x : ℝ} (hx : 1 ≤ x) :
    σ * (x + 1) ^ (-σ - 1) ≤ x ^ (-σ) - (x + 1) ^ (-σ) := by
  have hx0 : (0:ℝ) < x := lt_of_lt_of_le one_pos hx
  have hderiv : ∀ y ∈ Ioo x (x + 1),
      HasDerivAt (fun y : ℝ => -(y ^ (-σ))) (σ * y ^ (-σ - 1)) y := by
    intro y hy
    have hy0 : y ≠ 0 := by nlinarith [hy.1]
    have h0 := (𝕝 (p := -σ) (x := y) (Or.inl hy0)).neg
    rw [show -(-σ * y ^ (-σ - 1)) = σ * y ^ (-σ - 1) from by ring] at h0
    exact h0
  have hcont : ContinuousOn (fun y : ℝ => -(y ^ (-σ))) (Icc x (x + 1)) := by
    intro y hy
    have hy0 : y ≠ 0 := by nlinarith [hy.1]
    exact ((𝕝 (p := -σ) (Or.inl hy0)).neg).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ => -(y ^ (-σ)))
    (fun y => σ * y ^ (-σ - 1)) (by linarith : x < x + 1) hcont hderiv
  have hcx : 0 < c := lt_trans hx0 hc.1
  have hmono : (x + 1) ^ (-σ - 1) ≤ c ^ (-σ - 1) := 𝔡 hcx hc.2.le (by linarith)
  have heq : σ * c ^ (-σ - 1) = x ^ (-σ) - (x + 1) ^ (-σ) := by
    rw [hc']
    have : x + 1 - x = 1 := by ring
    rw [this, div_one]
    ring
  nlinarith [hmono, hσ.le]
private lemma sum_range_rpow_aux {σ : ℝ} (hσ : 0 < σ) (K : ℕ) :
    σ * ∑ k ∈ range (K + 2), (k : ℝ) ^ (-σ - 1) ≤ σ + 1 - ((K : ℝ) + 1) ^ (-σ) := by
  induction K with
  | zero =>
      have h0 : ((0:ℕ) : ℝ) ^ (-σ - 1) = 0 := by
        rw [𝓥]; exact 𝔇 (ne_of_lt (by linarith))
      have h1 : ((1:ℕ) : ℝ) ^ (-σ - 1) = 1 := by rw [𝕱]; exact 𝕤 _
      rw [show (0:ℕ) + 2 = 2 from rfl, 𝓵, 𝔵, h0, h1]
      norm_num [𝕤]
  | succ K ih =>
      rw [show K + 1 + 2 = (K + 2) + 1 from rfl, 𝓵, mul_add]
      have hmvt := rpow_mvt hσ (x := (K : ℝ) + 1)
        (by have := 𝒳 (α := ℝ) K; linarith)
      have hcast : ((K + 2 : ℕ) : ℝ) = ((K : ℝ) + 1) + 1 := by push_cast; ring
      have hcast2 : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
      rw [hcast, hcast2]
      linarith
lemma sum_range_rpow_le {σ : ℝ} (hσ : 0 < σ) (K : ℕ) :
    ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ 1 + 1 / σ := by
  have hmono : ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤
      ∑ k ∈ range (K + 2), (k : ℝ) ^ (-σ - 1) := by
    have hsub : range K ⊆ range (K + 2) := fun x hx =>
      𝓠.mpr (by have := 𝓠.mp hx; omega)
    exact 𝔶 hsub
      fun k _ _ => 𝒢 (𝒳 k) _
  have haux := sum_range_rpow_aux hσ K
  have hpow : (0:ℝ) ≤ ((K : ℝ) + 1) ^ (-σ) := 𝒢 (by positivity) _
  have h2 : σ * ∑ k ∈ range (K + 2), (k : ℝ) ^ (-σ - 1) ≤ σ + 1 := by linarith
  have h3 : σ * ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ σ + 1 :=
    le_trans (mul_le_mul_of_nonneg_left hmono hσ.le) h2
  have h4 : ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ (σ + 1) / σ :=
    (le_div_iff₀' hσ).mpr h3
  calc ∑ k ∈ range K, (k : ℝ) ^ (-σ - 1) ≤ (σ + 1) / σ := h4
    _ = 1 + 1 / σ := by rw [add_div, div_self hσ.ne']
lemma norm_cpow_sub_cpow_le {s : ℂ} (hs : 0 < s.re) {k : ℕ} (hk : 1 ≤ k) :
    ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
  have hk0 : (0:ℝ) < (k : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  have hsne : -s ≠ 0 := by
    simp only [ne_eq, neg_eq_zero]
    intro h; rw [h] at hs; simp at hs
  have hIcc : Convex ℝ (Icc (k:ℝ) ((k:ℝ) + 1)) := convex_Icc _ _
  have hderiv : ∀ y ∈ Icc (k:ℝ) ((k:ℝ) + 1),
      HasDerivWithinAt (fun y : ℝ => ((y : ℝ) : ℂ) ^ (-s))
        ((-s) * ((y : ℝ) : ℂ) ^ (-s - 1)) (Icc (k:ℝ) ((k:ℝ) + 1)) y := by
    intro y hy
    have hy0 : y ≠ 0 := by have := hy.1; nlinarith
    exact (hasDerivAt_ofReal_cpow_const hy0 hsne).hasDerivWithinAt
  have hbound : ∀ y ∈ Icc (k:ℝ) ((k:ℝ) + 1),
      ‖(-s) * ((y : ℝ) : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
    intro y hy
    have hy0 : (0:ℝ) < y := lt_of_lt_of_le hk0 hy.1
    rw [norm_mul, norm_neg, 𝒨 hy0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    gcongr ‖s‖ * ?_
    exact 𝔡 hk0 hy.1 (by linarith)
  have hx : (k:ℝ) ∈ Icc (k:ℝ) ((k:ℝ) + 1) := ⟨le_refl _, by linarith⟩
  have hy : (k:ℝ) + 1 ∈ Icc (k:ℝ) ((k:ℝ) + 1) := ⟨by linarith, le_refl _⟩
  have key := hIcc.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound hx hy
  have hcast : (((k:ℝ) + 1 : ℝ) : ℂ) = ((k + 1 : ℕ) : ℂ) := by push_cast; ring
  have hcast2 : (((k:ℝ) : ℝ) : ℂ) = ((k : ℕ) : ℂ) := by push_cast; ring
  calc ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖
      = ‖(((k:ℝ) + 1 : ℝ) : ℂ) ^ (-s) - (((k:ℝ) : ℝ) : ℂ) ^ (-s)‖ := by
        rw [hcast, hcast2, norm_sub_rev]
    _ ≤ ‖s‖ * (k : ℝ) ^ (-s.re - 1) * ‖((k:ℝ) + 1) - (k:ℝ)‖ := key
    _ = ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by norm_num
end RealLemmas
section CharSum
variable {N : ℕ} [NeZero N]
noncomputable def charSum (χ : DirichletCharacter ℂ N) (n : ℕ) : ℂ :=
  ∑ k ∈ range n, χ (k : ZMod N)
private lemma sum_range_zmod (φ : ZMod N → ℂ) :
    ∑ j ∈ range N, φ ((j : ℕ) : ZMod N) = ∑ x : ZMod N, φ x := by
  refine 𝖆 (i := fun j => ((j : ℕ) : ZMod N)) (j := fun x => x.val)
    (fun a _ => 𝕐 _)
    (fun x _ => 𝓠.mpr (ZMod.val_lt x))
    (fun a ha => ?_) (fun x _ => ZMod.natCast_zmod_val x) (fun a _ => rfl)
  have := 𝓠.mp ha
  rw [ZMod.val_natCast, 𝖚 this]
private lemma charSum_add_period (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    charSum χ (n + N) = charSum χ n := by
  unfold charSum
  have hcast : ∀ j : ℕ, ((n + j : ℕ) : ZMod N) = ((n : ℕ) : ZMod N) + ((j : ℕ) : ZMod N) := by
    intro j; push_cast; ring
  have htail : ∑ i ∈ Ċ n (n + N), χ ((i : ℕ) : ZMod N) = 0 := by
    rw [ľ, Nat.add_sub_cancel_left]
    have h1 : ∑ j ∈ range N, χ ((n + j : ℕ) : ZMod N)
        = ∑ x : ZMod N, χ (((n : ℕ) : ZMod N) + x) := by
      rw [← sum_range_zmod (fun x => χ (((n : ℕ) : ZMod N) + x))]
      exact 𝒧 rfl fun j _ => by rw [hcast]
    have h2 : ∑ x : ZMod N, χ (((n : ℕ) : ZMod N) + x) = ∑ x : ZMod N, χ x :=
      Fintype.sum_equiv (Equiv.addLeft ((n : ℕ) : ZMod N)) _ _ fun x => rfl
    rw [h1, h2, χ.sum_eq_zero_of_ne_one hχ]
  have hsplit : ∑ k ∈ range (n + N), χ ((k : ℕ) : ZMod N)
      = (∑ k ∈ range n, χ ((k : ℕ) : ZMod N))
        + ∑ i ∈ Ċ n (n + N), χ ((i : ℕ) : ZMod N) := by
    rw [𝕴, 𝕴]
    exact (Ŀ _ (Nat.zero_le n) (Nat.le_add_right n N)).symm
  rw [hsplit, htail, add_zero]
private lemma charSum_mod (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    charSum χ n = charSum χ (n % N) := by
  have hN : 0 < N := 𝒲 (NeZero.ne N)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n N with h | h
    · rw [𝖚 h]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + N := ⟨n - N, by omega⟩
      rw [charSum_add_period χ hχ, ih m (by omega), Nat.add_mod_right]
lemma norm_charSum_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (n : ℕ) :
    ‖charSum χ n‖ ≤ N := by
  have hN : 0 < N := 𝒲 (NeZero.ne N)
  rw [charSum_mod χ hχ]
  calc ‖∑ k ∈ range (n % N), χ ((k : ℕ) : ZMod N)‖
      ≤ ∑ k ∈ range (n % N), ‖χ ((k : ℕ) : ZMod N)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ range (n % N), (1:ℝ) := 𝓑 fun k _ => χ.norm_le_one _
    _ = (n % N : ℕ) := by simp
    _ ≤ N := by exact_mod_cast (Nat.mod_lt n hN).le
private lemma char_zero_val (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    χ ((0 : ℕ) : ZMod N) = 0 := by
  have hN1 : N ≠ 1 := fun h => hχ (χ.level_one' h)
  have hN : 1 < N := by
    have := NeZero.ne N; omega
  have : Fact (1 < N) := ⟨hN⟩
  have : ¬IsUnit ((0 : ℕ) : ZMod N) := by
    rw [𝓥]
    exact not_isUnit_zero
  exact χ.map_nonunit this
end CharSum
section Abel
variable {N : ℕ} [NeZero N]
noncomputable def Aterm (χ : DirichletCharacter ℂ N) (s : ℂ) (k : ℕ) : ℂ :=
  charSum χ (k + 1) * (((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s))
noncomputable def Afun (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  ∑' k, Aterm χ s k
omit [NeZero N] in
private lemma abel_identity (χ : DirichletCharacter ℂ N) (s : ℂ) (M : ℕ) :
    ∑ k ∈ range (M + 1), χ ((k : ℕ) : ZMod N) * ((k : ℕ) : ℂ) ^ (-s)
      = (∑ k ∈ range M, Aterm χ s k) + charSum χ (M + 1) * ((M : ℕ) : ℂ) ^ (-s) := by
  induction M with
  | zero => simp [Aterm, charSum]
  | succ M ih =>
      rw [𝓵, ih, 𝓵 (f := Aterm χ s)]
      have hcs : charSum χ (M + 2) = charSum χ (M + 1) + χ ((M + 1 : ℕ) : ZMod N) := by
        unfold charSum; rw [𝓵]
      rw [Aterm, hcs]
      ring
private lemma norm_Aterm_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) (k : ℕ) :
    ‖Aterm χ s k‖ ≤ (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by
  rcases 𝓂 k with rfl | hk
  · have h0 : charSum χ 1 = 0 := by
      unfold charSum; rw [𝔵, char_zero_val χ hχ]
    rw [Aterm, h0, zero_mul, norm_zero, 𝓥, 𝔇 (ne_of_lt (by linarith) : -s.re - 1 ≠ 0), mul_zero]
  · rw [Aterm, norm_mul]
    have h1 := norm_charSum_le χ hχ (k + 1)
    have h2 := norm_cpow_sub_cpow_le hs hk
    calc ‖charSum χ (k + 1)‖ * ‖((k : ℕ) : ℂ) ^ (-s) - ((k + 1 : ℕ) : ℂ) ^ (-s)‖
        ≤ (N : ℝ) * (‖s‖ * (k : ℝ) ^ (-s.re - 1)) := by
          exact mul_le_mul h1 h2 (norm_nonneg _) (𝒳 N)
      _ = (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) := by ring
private lemma summable_majorant {s : ℂ} (hs : 0 < s.re) (c : ℝ) :
    Summable fun k : ℕ => c * (k : ℝ) ^ (-s.re - 1) :=
  (𝔰.mpr (by linarith)).mul_left c
private lemma summable_norm_Aterm (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : Summable fun k => ‖Aterm χ s k‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_Aterm_le χ hχ hs)
    (summable_majorant hs _)
private lemma norm_Afun_le (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : ‖Afun χ s‖ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
  have hsum := summable_norm_Aterm χ hχ hs
  calc ‖Afun χ s‖ ≤ ∑' k, ‖Aterm χ s k‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℕ, (N : ℝ) * ‖s‖ * (k : ℝ) ^ (-s.re - 1) :=
        hsum.tsum_le_tsum (norm_Aterm_le χ hχ hs) (summable_majorant hs _)
    _ = (N : ℝ) * ‖s‖ * ∑' k : ℕ, (k : ℝ) ^ (-s.re - 1) := tsum_mul_left
    _ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity : (0:ℝ) ≤ (N:ℝ) * ‖s‖)
        exact 𝕕
          (fun k => 𝒢 (𝒳 k) _) (sum_range_rpow_le hs)
private lemma LSeries_eq_Afun (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1 < s.re) : LSeries (χ ·) s = Afun χ s := by
  have hs0 : 0 < s.re := lt_trans one_pos hs
  have hsne : s ≠ 0 := fun h => by rw [h] at hs0; simp at hs0
  have hsum : LSeriesSummable (χ ·) s := χ.LSeriesSummable_of_one_lt_re hs
  have hterm : ∀ k : ℕ, LSeries.term (χ ·) s k = χ ((k : ℕ) : ZMod N) * ((k : ℕ) : ℂ) ^ (-s) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · rw [LSeries.term_zero]
      have h0 : ((0:ℕ) : ℂ) = 0 := 𝓥
      rw [h0, 𝕻 (neg_ne_zero.mpr hsne), mul_zero]
    · rw [LSeries.term_of_ne_zero hk, 𝓹, div_eq_mul_inv]
  have h1 : Tendsto (fun M => ∑ k ∈ range M, LSeries.term (χ ·) s k) atTop
      (𝓝 (LSeries (χ ·) s)) := hsum.hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun M => ∑ k ∈ range (M + 1), χ ((k : ℕ) : ZMod N) * ((k : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (LSeries (χ ·) s)) := by
    have := (tendsto_add_atTop_iff_nat 1).mpr h1
    refine this.congr fun M => 𝒧 rfl fun k _ => hterm k
  have h3 : Tendsto (fun M => (∑ k ∈ range M, Aterm χ s k) +
      charSum χ (M + 1) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 (LSeries (χ ·) s)) := by
    refine h2.congr fun M => ?_
    exact abel_identity χ s M
  have h4 : Tendsto (fun M => ∑ k ∈ range M, Aterm χ s k) atTop (𝓝 (Afun χ s)) :=
    ((summable_norm_Aterm χ hχ hs0).of_norm).hasSum.tendsto_sum_nat
  have h5 : Tendsto (fun M => charSum χ (M + 1) * ((M : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hb : ∀ M : ℕ, ‖charSum χ (M + 1) * ((M : ℕ) : ℂ) ^ (-s)‖
        ≤ (N : ℝ) * (M : ℝ) ^ (-s.re) := by
      intro M
      rcases 𝓂 M with rfl | hM
      · have h0 : ((0:ℕ) : ℂ) = 0 := 𝓥
        rw [h0, 𝕻 (neg_ne_zero.mpr hsne), mul_zero, norm_zero, 𝓥, 𝔇 (ne_of_lt (by linarith) : -s.re ≠ 0), mul_zero]
      · rw [norm_mul]
        have hM0 : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
        have hnn : ‖((M : ℕ) : ℂ) ^ (-s)‖ = (M : ℝ) ^ (-s.re) := by
          rw [← 𝓗, 𝒨 hM0, 𝒽]
        rw [hnn]
        exact mul_le_mul_of_nonneg_right (norm_charSum_le χ hχ (M + 1))
          (𝒢 hM0.le _)
    have htend : Tendsto (fun M : ℕ => (N : ℝ) * (M : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      have hbase : Tendsto (fun x : ℝ => x ^ (-s.re)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hs0
      have := (hbase.comp tendsto_natCast_atTop_atTop).const_mul (N : ℝ)
      simpa using this
    exact squeeze_zero_norm hb htend
  have := h4.add h5
  rw [add_zero] at this
  exact tendsto_nhds_unique h3 this
private lemma differentiableOn_Afun (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (Afun χ) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ : 0 < s₀.re := hs₀
  set r : ℝ := s₀.re / 2 with hr
  have hrpos : 0 < r := by positivity
  suffices h : DifferentiableOn ℂ (Afun χ) (Metric.ball s₀ r) by
    exact (h.differentiableAt (Metric.ball_mem_nhds s₀ hrpos)).differentiableWithinAt
  have hre : ∀ w ∈ Metric.ball s₀ r, r ≤ w.re := by
    intro w hw
    rw [Metric.mem_ball, 𝖈] at hw
    have h1 : |(w - s₀).re| ≤ ‖w - s₀‖ := 𝓌 _
    have h2 : |(w - s₀).re| < r := lt_of_le_of_lt h1 hw
    rw [𝒦, abs_lt] at h2
    have := h2.1
    linarith [h2.1]
  have hnorm : ∀ w ∈ Metric.ball s₀ r, ‖w‖ ≤ ‖s₀‖ + r := by
    intro w hw
    rw [Metric.mem_ball, 𝖈] at hw
    calc ‖w‖ = ‖s₀ + (w - s₀)‖ := by ring_nf
      _ ≤ ‖s₀‖ + ‖w - s₀‖ := norm_add_le _ _
      _ ≤ ‖s₀‖ + r := by linarith
  refine differentiableOn_tsum_of_summable_norm
    (u := fun k : ℕ => (N : ℝ) * (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1))
    ?_ ?_ Metric.isOpen_ball ?_
  · exact ((𝔰.mpr (by linarith)).mul_left _)
  · intro k
    rcases 𝓂 k with rfl | hk
    · have h0 : (fun s : ℂ => Aterm χ s 0) = fun _ => 0 := by
        funext w
        have : charSum χ 1 = 0 := by
          unfold charSum; rw [𝔵, char_zero_val χ hχ]
        rw [Aterm, this, zero_mul]
      rw [h0]
      exact differentiableOn_const 0
    · have hk0 : ((k : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast 𝖄.mp hk
      have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast 𝖙 k
      have hneg : Differentiable ℂ (fun s : ℂ => -s) := differentiable_id.neg
      have hd : Differentiable ℂ (fun s : ℂ => Aterm χ s k) := by
        unfold Aterm
        exact ((hneg.const_cpow (Or.inl hk0)).sub
          (hneg.const_cpow (Or.inl hk1))).const_mul _
      exact hd.differentiableOn
  · intro k w hw
    have hwre : 0 < w.re := lt_of_lt_of_le hrpos (hre w hw)
    calc ‖Aterm χ w k‖ ≤ (N : ℝ) * ‖w‖ * (k : ℝ) ^ (-w.re - 1) := norm_Aterm_le χ hχ hwre k
      _ ≤ (N : ℝ) * (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1) := by
          rcases 𝓂 k with rfl | hk
          · rw [𝓥, 𝔇 (ne_of_lt (by linarith) : -w.re - 1 ≠ 0), 𝔇 (ne_of_lt (by linarith) : -r - 1 ≠ 0), mul_zero, mul_zero]
          · have hk1 : (1:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have hrw : (k : ℝ) ^ (-w.re - 1) ≤ (k : ℝ) ^ (-r - 1) := 𝒡 hk1 (by linarith [hre w hw])
            have h1 : (0:ℝ) ≤ (N : ℝ) := 𝒳 N
            have h2 : ‖w‖ ≤ ‖s₀‖ + r := hnorm w hw
            have h3 : (0:ℝ) ≤ (k : ℝ) ^ (-w.re - 1) := 𝒢 (by positivity) _
            have h4 : (0:ℝ) ≤ ‖s₀‖ + r := by positivity
            calc (N : ℝ) * ‖w‖ * (k : ℝ) ^ (-w.re - 1)
                = (N : ℝ) * (‖w‖ * (k : ℝ) ^ (-w.re - 1)) := by ring
              _ ≤ (N : ℝ) * ((‖s₀‖ + r) * (k : ℝ) ^ (-r - 1)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul h2 hrw h3 h4) h1
              _ = (N : ℝ) * (‖s₀‖ + r) * (k : ℝ) ^ (-r - 1) := by ring
private lemma LFunction_eqOn_Afun (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) :
    Set.EqOn (DirichletCharacter.LFunction χ) (Afun χ) {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := by
    have : {s : ℂ | 0 < s.re} = 𝓇 ⁻¹' (Set.Ioi 0) := rfl
    rw [this]
    exact isOpen_Ioi.preimage 𝓯
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ)
    (f := DirichletCharacter.LFunction χ) (g := Afun χ) (z₀ := (2 : ℂ)) ?_ ?_ ?_ ?_ ?_
  · exact ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn).analyticOnNhd hopen
  · exact (differentiableOn_Afun χ hχ).analyticOnNhd hopen
  · exact (convex_halfSpace_re_gt 0).isPreconnected
  · show (0:ℝ) < (2:ℂ).re
    norm_num
  · have hmem : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 : ℂ) := by
      have : IsOpen {s : ℂ | 1 < s.re} := by
        have : {s : ℂ | 1 < s.re} = 𝓇 ⁻¹' (Set.Ioi 1) := rfl
        rw [this]
        exact isOpen_Ioi.preimage 𝓯
      refine this.mem_nhds ?_
      show (1:ℝ) < (2:ℂ).re
      norm_num
    filter_upwards [hmem] with z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz, LSeries_eq_Afun χ hχ hz]
theorem norm_LFunction_le_of_re_pos (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
  rw [LFunction_eqOn_Afun χ hχ (by exact hs : s ∈ {s : ℂ | 0 < s.re})]
  exact norm_Afun_le χ hχ hs
theorem norm_LFunction_le_of_one_quarter_le_re (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 1/4 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 5 * (N : ℝ) * (2 + ‖s‖) := by
  have hs0 : 0 < s.re := lt_of_lt_of_le (by norm_num) hs
  have h1 : 1 + 1 / s.re ≤ 5 := by
    have : 1 / s.re ≤ 4 := by
      rw [div_le_iff₀ hs0]; linarith
    linarith
  have hN0 : (0:ℝ) ≤ (N : ℝ) := 𝒳 N
  calc ‖DirichletCharacter.LFunction χ s‖ ≤ (N : ℝ) * ‖s‖ * (1 + 1 / s.re) :=
        norm_LFunction_le_of_re_pos χ hχ hs0
    _ ≤ (N : ℝ) * (2 + ‖s‖) * 5 := by
        have hb : (0:ℝ) ≤ 1 + 1 / s.re := by positivity
        have hs2 : ‖s‖ ≤ 2 + ‖s‖ := by linarith [norm_nonneg s]
        nlinarith [norm_nonneg s, mul_nonneg hN0 (norm_nonneg s)]
    _ = 5 * (N : ℝ) * (2 + ‖s‖) := by ring
end Abel
section TwoLine
variable {N : ℕ} [NeZero N]
end TwoLine
section PLStrip
lemma norm_Gamma_sq_of_re_half {w : ℂ} (hw : w.re = 1/2) :
    ‖𝒝 w‖ ^ 2 = π / 𝓆 (π * w.im) := by
  have hconj : (starRingEnd ℂ) w = 1 - w := by
    apply 𝓷
    · simp [hw]; norm_num
    · simp
  have h1 : 𝒝 w * 𝒝 (1 - w) = ↑π / 𝒣 (↑π * w) := 𝕅 w
  rw [← hconj, 𝕶] at h1
  have hsin : 𝒣 (↑π * w) = ↑(𝓆 (π * w.im)) := by
    have hw' : (↑π * w) = ↑(π/2) + ↑(π * w.im) * I := by
      apply 𝓷
      · simp [𝓖, hw]; ring
      · simp [𝓰, hw]
    rw [hw', ĝ]
    have h2 : 𝒣 ↑(π/2) = 1 := by
      rw [← 𝔛, Real.sin_pi_div_two, 𝔜]
    have h3 : 𝓃 ↑(π/2) = 0 := by
      rw [← 𝔝, Real.cos_pi_div_two, ğ]
    rw [h2, h3, İ, 𝔖]
    ring
  rw [hsin] at h1
  have h2 : 𝒝 w * (starRingEnd ℂ) (𝒝 w)
      = ↑(‖𝒝 w‖ ^ 2) := by
    rw [𝔌, 𝓊]
  rw [h2, ← 𝕵] at h1
  exact_mod_cast h1
private lemma im_pi_mul (a : ℝ) (z : ℂ) : (↑π * (z + ↑a) / 2).im = π * z.im / 2 := by
  have h : ↑π * (z + ↑a) / 2 = ↑(π/2) * (z + ↑a) := by
    push_cast; ring
  rw [h, 𝓰, 𝓈, 𝓎, 𝓫, 𝓎, add_zero, zero_mul, add_zero]
  ring
private lemma norm_sin_pi_mul_le (a : ℝ) (z : ℂ) :
    ‖𝒣 (↑π * (z + ↑a) / 2)‖ ≤ 𝒜 (π * |z.im| / 2) := by
  refine (norm_sin_le_exp _).trans (le_of_eq ?_)
  rw [im_pi_mul, abs_div, abs_mul, abs_of_pos 𝓺, abs_of_pos (by norm_num : (0:ℝ) < 2)]
lemma norm_Gamma_one_sub_mul_sin_le (a : ℝ) {s : ℂ}
    (h1 : -(1/2 : ℝ) ≤ s.re) (h2 : s.re ≤ 1/2) :
    ‖𝒝 (1 - s) * 𝒣 (↑π * (s + ↑a) / 2)‖ ≤ 3 * (2 + ‖s‖) := by
  set F : ℂ → ℂ :=
    fun z => 𝒝 (1 - z) * 𝒣 (↑π * (z + ↑a) / 2) / (2 - z) with hF
  have hden_ne : ∀ z : ℂ, z.re < 1 → (2 : ℂ) - z ≠ 0 := by
    intro z hz h
    have : ((2:ℂ) - z).re = 0 := by rw [h]; simp
    rw [𝒦] at this
    norm_num at this
    linarith [this]
  have hden_ge : ∀ z : ℂ, z.re ≤ 1/2 → (3/2 : ℝ) ≤ ‖(2:ℂ) - z‖ := by
    intro z hz
    have h1' : ((2:ℂ) - z).re = 2 - z.re := by simp
    calc (3/2 : ℝ) ≤ 2 - z.re := by linarith
      _ ≤ |((2:ℂ) - z).re| := by rw [h1']; exact le_abs_self _
      _ ≤ ‖(2:ℂ) - z‖ := 𝓌 _
  have hΓbound : ∀ z : ℂ, -(1/2 : ℝ) ≤ z.re → z.re ≤ 1/2 →
      ‖𝒝 (1 - z)‖ ≤ 4 := by
    intro z hza hzb
    have hre : (1 - z : ℂ).re = 1 - z.re := by simp
    have hpos : 0 < (1 - z : ℂ).re := by rw [hre]; linarith
    refine (norm_Gamma_le_Gamma_re hpos).trans ?_
    rw [hre]
    exact Real_Gamma_le_four (by linarith) (by linarith)
  have main : ‖F s‖ ≤ 3 := by
    apply PhragmenLindelof.vertical_strip (a := -(1/2 : ℝ)) (b := (1/2 : ℝ)) (C := 3)
    · have hdiff : DifferentiableOn ℂ F {z : ℂ | z.re < 1} := by
        intro z hz
        have hz1 : z.re < 1 := hz
        have hΓ : DifferentiableAt ℂ (fun w : ℂ => 𝒝 (1 - w)) z := by
          have hne : ∀ m : ℕ, 1 - z ≠ -m := by
            intro m h
            have := congrArg 𝓇 h
            simp at this
            have hm : (0:ℝ) ≤ (m:ℝ) := 𝒳 m
            linarith
          exact (𝓐 _ hne).comp z (by fun_prop)
        have hsin : DifferentiableAt ℂ (fun w : ℂ => 𝒣 (↑π * (w + ↑a) / 2)) z := by
          apply 𝕓.differentiableAt.comp
          fun_prop
        exact ((hΓ.mul hsin).div (by fun_prop) (hden_ne z hz1)).differentiableWithinAt
      apply DifferentiableOn.diffContOnCl
      refine hdiff.mono ?_
      have hsub : closure (𝓇 ⁻¹' (Set.Ioo (-(1/2:ℝ)) (1/2)))
          ⊆ 𝓇 ⁻¹' (Set.Icc (-(1/2:ℝ)) (1/2)) :=
        closure_minimal (𝖌 𝓨)
          (isClosed_Icc.preimage 𝓯)
      refine hsub.trans ?_
      intro z hz
      have := hz.2
      show z.re < 1
      linarith
    · refine ⟨π/2, ?_, 5, ?_⟩
      · rw [show (1/2 : ℝ) - -(1/2) = 1 by norm_num, div_one]
        linarith [𝓺]
      · rw [Asymptotics.isBigO_iff]
        refine ⟨1, ?_⟩
        rw [𝔊]
        apply 𝒸
        intro z hz
        have hz1 : -(1/2:ℝ) < z.re := hz.1
        have hz2 : z.re < 1/2 := hz.2
        have hFle : ‖F z‖ ≤ 3 * 𝒜 (π/2 * |z.im|) := by
          rw [hF]
          simp only []
          rw [norm_div, norm_mul]
          have hd := hden_ge z hz2.le
          have hnum : ‖𝒝 (1 - z)‖ * ‖𝒣 (↑π * (z + ↑a) / 2)‖
              ≤ 4 * 𝒜 (π/2 * |z.im|) := by
            have h1' := hΓbound z hz1.le hz2.le
            have h2' := norm_sin_pi_mul_le a z
            have h3' : 𝒜 (π * |z.im| / 2) = 𝒜 (π/2 * |z.im|) := by ring_nf
            rw [h3'] at h2'
            nlinarith [norm_nonneg (𝒝 (1 - z)),
              norm_nonneg (𝒣 (↑π * (z + ↑a) / 2)), 𝒤 (π/2 * |z.im|)]
          rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hd)]
          nlinarith [𝒤 (π/2 * |z.im|)]
        have hexp : 3 * 𝒜 (π/2 * |z.im|) ≤ 𝒜 (5 * 𝒜 (π/2 * |z.im|)) := by
          set y := 𝒜 (π/2 * |z.im|) with hy
          have hy1 : 1 ≤ y := 𝕔 (by positivity)
          have h3 : (3:ℝ) ≤ 𝒜 2 := by
            have := 𝓀 (2:ℝ)
            linarith
          calc 3 * y ≤ 𝒜 2 * y := by nlinarith
            _ = 𝒜 (2 + π/2 * |z.im|) := by
                rw [𝒰, hy]
            _ ≤ 𝒜 (5 * y) := by
                apply 𝒬.mpr
                have h5 := 𝓀 (π/2 * |z.im|)
                rw [← hy] at h5
                linarith [hy1]
        rw [one_mul, 𝒯, abs_of_pos (𝒤 _)]
        exact hFle.trans hexp
    · intro z hz
      set t := z.im with ht
      have h1z : (1 : ℂ) - z = ((1/2 : ℂ) + (-t : ℝ) * I) + 1 := by
        apply 𝓷
        · simp [hz]; norm_num
        · simp [ht]
      have hw : ((1/2 : ℂ) + (-t : ℝ) * I).re = 1/2 := by simp
      have hwne : (1/2 : ℂ) + (-t : ℝ) * I ≠ 0 := by
        intro h
        have := congrArg 𝓇 h
        rw [hw] at this
        norm_num at this
      have hΓrec : 𝒝 (1 - z)
          = ((1/2 : ℂ) + (-t : ℝ) * I) * 𝒝 ((1/2 : ℂ) + (-t : ℝ) * I) := by
        rw [h1z, 𝓜 _ hwne]
      have hΓsq : ‖𝒝 ((1/2 : ℂ) + (-t : ℝ) * I)‖ ^ 2
          = π / 𝓆 (π * t) := by
        rw [norm_Gamma_sq_of_re_half hw]
        have him : ((1/2 : ℂ) + (-t : ℝ) * I).im = -t := by simp
        rw [him, mul_neg, ă]
      have hwsq : ‖(1/2 : ℂ) + (-t : ℝ) * I‖ ^ 2 = 1/4 + t^2 := by
        rw [← 𝓊]
        rw [show (1/2 : ℂ) + (-t : ℝ) * I = ((1/2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I by push_cast; rfl]
        rw [𝕛]
        ring
      have hdsq : ‖(2:ℂ) - z‖ ^ 2 = 25/4 + t^2 := by
        rw [← 𝓊]
        have : (2:ℂ) - z = ((5/2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by
          apply 𝓷
          · simp [hz]; norm_num
          · simp [ht]
        rw [this, 𝕛]
        ring
      have hsin := norm_sin_pi_mul_le a z
      have hcosh := exp_abs_le_two_mul_cosh (π * t)
      have habs : |π * t| = π * |t| := by
        rw [abs_mul, abs_of_pos 𝓺]
      rw [habs] at hcosh
      have hcoshpos : 0 < 𝓆 (π * t) := 𝕥 _
      have hsinexp : ‖𝒣 (↑π * (z + ↑a) / 2)‖ ^ 2 ≤ 𝒜 (π * |t|) := by
        have h := hsin
        have h2 : 𝒜 (π * |t| / 2) ^ 2 = 𝒜 (π * |t|) := by
          rw [sq, ← 𝒰]
          congr 1
          ring
        nlinarith [norm_nonneg (𝒣 (↑π * (z + ↑a) / 2)), 𝒤 (π * |t| / 2)]
      rw [hF]
      simp only []
      rw [norm_div, norm_mul, hΓrec, norm_mul]
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hden_ge z (by rw [hz]; norm_num)))]
      have hsq : (‖(1/2 : ℂ) + (-t : ℝ) * I‖ * ‖𝒝 ((1/2 : ℂ) + (-t : ℝ) * I)‖ *
          ‖𝒣 (↑π * (z + ↑a) / 2)‖) ^ 2 ≤ (3 * ‖(2:ℂ) - z‖) ^ 2 := by
        have expand : (‖(1/2 : ℂ) + (-t : ℝ) * I‖ * ‖𝒝 ((1/2 : ℂ) + (-t : ℝ) * I)‖ *
            ‖𝒣 (↑π * (z + ↑a) / 2)‖) ^ 2
            = (1/4 + t^2) * (π / 𝓆 (π * t)) *
              ‖𝒣 (↑π * (z + ↑a) / 2)‖ ^ 2 := by
          rw [mul_pow, mul_pow, hwsq, hΓsq]
        rw [expand, mul_pow, hdsq]
        have hπ4 : π ≤ 4 := 𝔙
        have hcosh' : 𝒜 (π * |t|) / 𝓆 (π * t) ≤ 2 := by
          rw [div_le_iff₀ hcoshpos]; linarith
        have hkey : (π / 𝓆 (π * t)) * ‖𝒣 (↑π * (z + ↑a) / 2)‖ ^ 2 ≤ 2 * π := by
          have h1' : (π / 𝓆 (π * t)) * ‖𝒣 (↑π * (z + ↑a) / 2)‖ ^ 2
              ≤ (π / 𝓆 (π * t)) * 𝒜 (π * |t|) := by
            apply mul_le_mul_of_nonneg_left hsinexp (by positivity)
          have h2' : (π / 𝓆 (π * t)) * 𝒜 (π * |t|)
              = π * (𝒜 (π * |t|) / 𝓆 (π * t)) := by ring
          rw [h2'] at h1'
          have h3' : π * (𝒜 (π * |t|) / 𝓆 (π * t)) ≤ π * 2 :=
            mul_le_mul_of_nonneg_left hcosh' 𝓺.le
          linarith
        have hsinsq : 0 ≤ ‖𝒣 (↑π * (z + ↑a) / 2)‖ ^ 2 := sq_nonneg _
        nlinarith [𝓺, sq_nonneg t]
      have h3z : (0:ℝ) ≤ 3 * ‖(2:ℂ) - z‖ := by positivity
      nlinarith [hsq, norm_nonneg ((1/2 : ℂ) + (-t : ℝ) * I),
        norm_nonneg (𝒝 ((1/2 : ℂ) + (-t : ℝ) * I)),
        norm_nonneg (𝒣 (↑π * (z + ↑a) / 2)),
        mul_nonneg (mul_nonneg (norm_nonneg ((1/2 : ℂ) + (-t : ℝ) * I))
          (norm_nonneg (𝒝 ((1/2 : ℂ) + (-t : ℝ) * I))))
          (norm_nonneg (𝒣 (↑π * (z + ↑a) / 2)))]
    · intro z hz
      set t := z.im with ht
      have h1z : ((1 : ℂ) - z).re = 1/2 := by simp [hz]; norm_num
      have hΓsq : ‖𝒝 (1 - z)‖ ^ 2 = π / 𝓆 (π * t) := by
        rw [norm_Gamma_sq_of_re_half h1z]
        have him : ((1:ℂ) - z).im = -t := by simp [ht]
        rw [him, mul_neg, ă]
      have hsin := norm_sin_pi_mul_le a z
      have hcosh := exp_abs_le_two_mul_cosh (π * t)
      have habs : |π * t| = π * |t| := by rw [abs_mul, abs_of_pos 𝓺]
      rw [habs] at hcosh
      have hcoshpos : 0 < 𝓆 (π * t) := 𝕥 _
      have hsinexp : ‖𝒣 (↑π * (z + ↑a) / 2)‖ ^ 2 ≤ 𝒜 (π * |t|) := by
        have h2 : 𝒜 (π * |t| / 2) ^ 2 = 𝒜 (π * |t|) := by
          rw [sq, ← 𝒰]
          congr 1
          ring
        nlinarith [norm_nonneg (𝒣 (↑π * (z + ↑a) / 2)), 𝒤 (π * |t| / 2)]
      rw [hF]
      simp only []
      rw [norm_div, norm_mul]
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hden_ge z (by rw [hz])))]
      have hd := hden_ge z (by rw [hz])
      have hsq : (‖𝒝 (1 - z)‖ * ‖𝒣 (↑π * (z + ↑a) / 2)‖) ^ 2
          ≤ 2 * π := by
        rw [mul_pow, hΓsq]
        have hπ4 : π ≤ 4 := 𝔙
        have h1' : (π / 𝓆 (π * t)) * ‖𝒣 (↑π * (z + ↑a) / 2)‖ ^ 2
            ≤ (π / 𝓆 (π * t)) * 𝒜 (π * |t|) :=
          mul_le_mul_of_nonneg_left hsinexp (by positivity)
        have hcosh' : 𝒜 (π * |t|) / 𝓆 (π * t) ≤ 2 := by
          rw [div_le_iff₀ hcoshpos]; linarith
        have h2' : (π / 𝓆 (π * t)) * 𝒜 (π * |t|)
            = π * (𝒜 (π * |t|) / 𝓆 (π * t)) := by ring
        rw [h2'] at h1'
        have h3' : π * (𝒜 (π * |t|) / 𝓆 (π * t)) ≤ π * 2 :=
          mul_le_mul_of_nonneg_left hcosh' 𝓺.le
        linarith
      have hπ4 : π ≤ 4 := 𝔙
      nlinarith [norm_nonneg (𝒝 (1 - z)),
        norm_nonneg (𝒣 (↑π * (z + ↑a) / 2)),
        mul_nonneg (norm_nonneg (𝒝 (1 - z)))
          (norm_nonneg (𝒣 (↑π * (z + ↑a) / 2))), 𝓺]
    · exact h1
    · exact h2
  have hne : (2:ℂ) - s ≠ 0 := hden_ne s (by linarith)
  have hFs : ‖𝒝 (1 - s) * 𝒣 (↑π * (s + ↑a) / 2)‖
      = ‖F s‖ * ‖(2:ℂ) - s‖ := by
    rw [hF]
    simp only []
    rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hne)]
  rw [hFs]
  have hle : ‖(2:ℂ) - s‖ ≤ 2 + ‖s‖ := by
    calc ‖(2:ℂ) - s‖ ≤ ‖(2:ℂ)‖ + ‖s‖ := norm_sub_le _ _
      _ = 2 + ‖s‖ := by norm_num
  calc ‖F s‖ * ‖(2:ℂ) - s‖ ≤ 3 * ‖(2:ℂ) - s‖ :=
        mul_le_mul_of_nonneg_right main (norm_nonneg _)
    _ ≤ 3 * (2 + ‖s‖) := by linarith
end PLStrip
section LeftStrip
variable {N : ℕ} [NeZero N]
omit [NeZero N] in
private lemma inv_mul_neg_one_m1 (χ : DirichletCharacter ℂ N) :
    χ (-1) * χ⁻¹ (-1) = 1 := by
  have h : (χ * χ⁻¹) (-1) = 1 := by
    rw [mul_inv_cancel]
    exact MulChar.one_apply isUnit_one.neg
  rwa [MulChar.mul_apply] at h
omit [NeZero N] in
private lemma even_inv_m1 {χ : DirichletCharacter ℂ N} (h : χ.Even) : (χ⁻¹).Even := by
  have := inv_mul_neg_one_m1 χ
  rw [h] at this
  rwa [one_mul] at this
omit [NeZero N] in
private lemma odd_inv_m1 {χ : DirichletCharacter ℂ N} (h : χ.Odd) : (χ⁻¹).Odd := by
  have hmul := inv_mul_neg_one_m1 χ
  rw [h] at hmul
  show χ⁻¹ (-1) = -1
  linear_combination -hmul
private lemma norm_gaussSum_le (χ : DirichletCharacter ℂ N) :
    ‖gaussSum χ 𝒥‖ ≤ N := by
  rw [gaussSum]
  calc ‖∑ a : ZMod N, χ a * 𝒥 a‖
      ≤ ∑ a : ZMod N, ‖χ a * 𝒥 a‖ := norm_sum_le _ _
    _ ≤ ∑ _a : ZMod N, (1:ℝ) := by
        refine 𝓑 fun x _ => ?_
        rw [norm_mul]
        have h1 := χ.norm_le_one x
        have h2 : ‖𝒥 (N := N) x‖ = 1 := by
          rw [𝕳]
          exact Circle.norm_coe _
        rw [h2, mul_one]
        exact h1
    _ = N := by
        rw [𝔩, Finset.card_univ, Ĕ]
        simp
private lemma norm_rootNumber_le (χ : DirichletCharacter ℂ N) :
    ‖DirichletCharacter.rootNumber χ‖ ≤ N := by
  classical
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    have := 𝒲 (NeZero.ne N)
    exact_mod_cast this
  rw [DirichletCharacter.rootNumber]
  rw [norm_div, norm_div]
  have hI : ∀ b : ℕ, ‖(I : ℂ) ^ b‖ = 1 := fun b => by
    rw [norm_pow, 𝕒, one_pow]
  have hNhalf : ‖((N : ℂ)) ^ ((1:ℂ)/2)‖ = (N:ℝ) ^ ((1:ℝ)/2) := by
    rw [← 𝓗, 𝒨 (by linarith)]
    norm_num
  have h1 : (1:ℝ) ≤ (N:ℝ) ^ ((1:ℝ)/2) := 𝓮 hN1 (by norm_num)
  rw [hI, div_one, hNhalf]
  calc ‖gaussSum χ 𝒥‖ / (N:ℝ) ^ ((1:ℝ)/2)
      ≤ ‖gaussSum χ 𝒥‖ / 1 := by
        apply div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) h1
    _ = ‖gaussSum χ 𝒥‖ := div_one _
    _ ≤ N := norm_gaussSum_le χ
private lemma one_sub_ne_neg_nat_m1 {s : ℂ} (hs : s.re ≤ 1/2) :
    ∀ n : ℕ, (1:ℂ) - s ≠ -n := by
  intro n h
  have := congrArg 𝓇 h
  simp only [𝒦, 𝒭, 𝒽, 𝔺] at this
  have hn : (0:ℝ) ≤ (n:ℝ) := 𝒳 n
  linarith
private lemma LFunction_left_even_m1 {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hE : χ.Even) {s : ℂ} (hs : s.re ≤ 1/2) :
    DirichletCharacter.LFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        (Complex.Gammaℂ (1 - s) * 𝒣 (↑π * s / 2)) *
        DirichletCharacter.LFunction χ⁻¹ (1 - s) := by
  have hN : N ≠ 1 := fun h => hχ (χ.level_one' h)
  have hre1s : 0 < (1 - s : ℂ).re := by
    rw [𝒦, 𝒭]; linarith
  have hEinv : (χ⁻¹).Even := even_inv_m1 hE
  have hΓne : Complex.Gammaℝ (1 - s) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre1s
  have hΛinv : DirichletCharacter.completedLFunction χ⁻¹ (1 - s)
      = DirichletCharacter.LFunction χ⁻¹ (1 - s) * Complex.Gammaℝ (1 - s) := by
    have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inr hN)
    rw [hEinv.gammaFactor_def] at h
    rw [h, div_mul_cancel₀ _ hΓne]
  have hFE : DirichletCharacter.completedLFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - s) := by
    have h := hχp.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at h
    rw [show ((1:ℂ) - s - 1/2) = (1:ℂ)/2 - s from by ring] at h
    exact h
  have hrefl : (Complex.Gammaℝ s)⁻¹
      = Complex.Gammaℂ (1 - s) * 𝒣 (↑π * s / 2) * (Complex.Gammaℝ (1 - s))⁻¹ := by
    have h := Complex.inv_Gammaℝ_one_sub (s := 1 - s) (one_sub_ne_neg_nat_m1 hs)
    rw [sub_sub_cancel] at h
    rw [h]
    congr 2
    rw [show ↑π * (1 - s) / 2 = ↑π/2 - ↑π * s / 2 from by ring, 𝔞]
  have hL : DirichletCharacter.LFunction χ s
      = DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ s)⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hN),
      hE.gammaFactor_def, div_eq_mul_inv]
  rw [hL, hFE, hΛinv, hrefl]
  field_simp
private lemma LFunction_left_odd_m1 {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hO : χ.Odd) {s : ℂ} (hs : s.re ≤ 1/2) :
    DirichletCharacter.LFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        (Complex.Gammaℂ (1 - s) * 𝓃 (↑π * s / 2)) *
        DirichletCharacter.LFunction χ⁻¹ (1 - s) := by
  have hN : N ≠ 1 := fun h => hχ (χ.level_one' h)
  have hre2s : 0 < ((1 - s : ℂ) + 1).re := by
    rw [𝓡, 𝒦, 𝒭]; linarith
  have hOinv : (χ⁻¹).Odd := odd_inv_m1 hO
  have hΓne : Complex.Gammaℝ ((1 - s) + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre2s
  have hΛinv : DirichletCharacter.completedLFunction χ⁻¹ (1 - s)
      = DirichletCharacter.LFunction χ⁻¹ (1 - s) * Complex.Gammaℝ ((1 - s) + 1) := by
    have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inr hN)
    rw [hOinv.gammaFactor_def] at h
    rw [h, div_mul_cancel₀ _ hΓne]
  have hFE : DirichletCharacter.completedLFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - s) := by
    have h := hχp.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at h
    rw [show ((1:ℂ) - s - 1/2) = (1:ℂ)/2 - s from by ring] at h
    exact h
  have hrefl : (Complex.Gammaℝ (s + 1))⁻¹
      = Complex.Gammaℂ (1 - s) * 𝓃 (↑π * s / 2) * (Complex.Gammaℝ ((1 - s) + 1))⁻¹ := by
    have h := Complex.inv_Gammaℝ_two_sub (s := 1 - s) (one_sub_ne_neg_nat_m1 hs)
    rw [show (2:ℂ) - (1 - s) = s + 1 from by ring] at h
    rw [h]
    congr 2
    rw [show ↑π * (1 - s) / 2 = ↑π/2 - ↑π * s / 2 from by ring, 𝓘]
  have hL : DirichletCharacter.LFunction χ s
      = DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ (s + 1))⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hN),
      hO.gammaFactor_def, div_eq_mul_inv]
  rw [hL, hFE, hΛinv, hrefl]
  field_simp
private lemma norm_GammaC_mul_trig_le {s : ℂ} (h1 : -(1/2 : ℝ) ≤ s.re) (h2 : s.re ≤ 1/2)
    {T : ℂ} (hT : T = 𝒣 (↑π * s / 2) ∨ T = 𝓃 (↑π * s / 2)) :
    ‖Complex.Gammaℂ (1 - s) * T‖ ≤ 6 * (2 + ‖s‖) := by
  have hstrip : ‖𝒝 (1 - s) * T‖ ≤ 3 * (2 + ‖s‖) := by
    rcases hT with rfl | rfl
    · have := norm_Gamma_one_sub_mul_sin_le 0 h1 h2
      rw [show ((0:ℝ):ℂ) = 0 from by norm_num, add_zero] at this
      exact this
    · have := norm_Gamma_one_sub_mul_sin_le 1 h1 h2
      rw [show ↑π * (s + ((1:ℝ):ℂ)) / 2 = ↑π/2 - -(↑π * s / 2) from by push_cast; ring, 𝓘, 𝕏] at this
      exact this
  have hpow : ‖((2:ℂ) * ↑π) ^ (-(1 - s))‖ ≤ 1 := by
    rw [show ((2:ℂ) * ↑π) = (((2 * π : ℝ)):ℂ) from by push_cast; ring, 𝒨 (by positivity)]
    apply 𝒹
    · nlinarith [Ā]
    · rw [𝒽, 𝒦, 𝒭]
      linarith
  have hexpand : Complex.Gammaℂ (1 - s) * T
      = 2 * (((2:ℂ) * ↑π) ^ (-(1 - s))) * (𝒝 (1 - s) * T) := by
    rw [Complex.Gammaℂ_def]
    ring
  rw [hexpand, norm_mul, norm_mul]
  have h2' : ‖(2:ℂ)‖ = 2 := by norm_num
  rw [h2']
  calc 2 * ‖((2:ℂ) * ↑π) ^ (-(1 - s))‖ * ‖𝒝 (1 - s) * T‖
      ≤ 2 * 1 * (3 * (2 + ‖s‖)) := by
        apply mul_le_mul
        · apply mul_le_mul_of_nonneg_left hpow (by norm_num)
        · exact hstrip
        · exact norm_nonneg _
        · norm_num
    _ = 6 * (2 + ‖s‖) := by ring
theorem norm_LFunction_le_left_strip {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive)
    (hχ : χ ≠ 1) {s : ℂ} (h1 : -(1/2 : ℝ) ≤ s.re) (h2 : s.re ≤ 1/2) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 18 * (N:ℝ)^3 * (2 + ‖s‖)^2 := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    have := 𝒲 (NeZero.ne N)
    exact_mod_cast this
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hb1 : ‖(N:ℂ) ^ ((1:ℂ)/2 - s)‖ ≤ (N:ℝ) := by
    rw [← 𝓗, 𝒨 hNpos]
    calc (N:ℝ) ^ ((1:ℂ)/2 - s).re ≤ (N:ℝ) ^ (1:ℝ) := by
          apply 𝒡 hN1
          rw [𝒦]
          norm_num
          linarith
      _ = (N:ℝ) := 𝓩 _
  have hb2 := norm_rootNumber_le χ
  have hb4 : ‖DirichletCharacter.LFunction χ⁻¹ (1 - s)‖ ≤ 3 * (N:ℝ) * (2 + ‖s‖) := by
    have hinv1 : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.mp h)
    have hre : 0 < (1 - s : ℂ).re := by
      rw [𝒦, 𝒭]; linarith
    have hre' : (1 - s : ℂ).re = 1 - s.re := by
      rw [𝒦, 𝒭]
    have h := norm_LFunction_le_of_re_pos χ⁻¹ hinv1 hre
    have hfrac : 1 + 1 / (1 - s : ℂ).re ≤ 3 := by
      rw [hre']
      have hpos : (0:ℝ) < 1 - s.re := by linarith
      have : 1 / (1 - s.re) ≤ 2 := by
        rw [div_le_iff₀ hpos]; linarith
      linarith
    have hnorm1s : ‖(1 - s : ℂ)‖ ≤ 2 + ‖s‖ := by
      calc ‖(1 - s : ℂ)‖ ≤ ‖(1:ℂ)‖ + ‖s‖ := norm_sub_le _ _
        _ = 1 + ‖s‖ := by rw [norm_one]
        _ ≤ 2 + ‖s‖ := by linarith
    calc ‖DirichletCharacter.LFunction χ⁻¹ (1 - s)‖
        ≤ (N:ℝ) * ‖(1 - s : ℂ)‖ * (1 + 1 / (1 - s : ℂ).re) := h
      _ ≤ (N:ℝ) * (2 + ‖s‖) * 3 := by
          have hfr0 : (0:ℝ) ≤ 1 + 1 / (1 - s : ℂ).re := by
            rw [hre']
            have : (0:ℝ) < 1 - s.re := by linarith
            positivity
          have := mul_le_mul (mul_le_mul_of_nonneg_left hnorm1s hNpos.le) hfrac hfr0
            (by positivity : (0:ℝ) ≤ (N:ℝ) * (2 + ‖s‖))
          linarith [this]
      _ = 3 * (N:ℝ) * (2 + ‖s‖) := by ring
  have hfinal : ∀ T : ℂ, (T = 𝒣 (↑π * s / 2) ∨ T = 𝓃 (↑π * s / 2)) →
      ‖(N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        (Complex.Gammaℂ (1 - s) * T) * DirichletCharacter.LFunction χ⁻¹ (1 - s)‖
      ≤ 18 * (N:ℝ)^3 * (2 + ‖s‖)^2 := by
    intro T hT
    have hb3 := norm_GammaC_mul_trig_le h1 h2 hT
    rw [norm_mul, norm_mul, norm_mul]
    have hnn : (0:ℝ) ≤ 2 + ‖s‖ := by positivity
    calc ‖(N:ℂ) ^ ((1:ℂ)/2 - s)‖ * ‖DirichletCharacter.rootNumber χ‖ *
        ‖Complex.Gammaℂ (1 - s) * T‖ * ‖DirichletCharacter.LFunction χ⁻¹ (1 - s)‖
        ≤ (N:ℝ) * (N:ℝ) * (6 * (2 + ‖s‖)) * (3 * (N:ℝ) * (2 + ‖s‖)) := by
          gcongr
      _ = 18 * (N:ℝ)^3 * (2 + ‖s‖)^2 := by ring
  rcases χ.even_or_odd with hE | hO
  · rw [LFunction_left_even_m1 hχp hχ hE h2]
    exact hfinal _ (Or.inl rfl)
  · rw [LFunction_left_odd_m1 hχp hχ hO h2]
    exact hfinal _ (Or.inr rfl)
theorem norm_LFunction_le_of_neg_half_le_re {χ : DirichletCharacter ℂ N}
    (hχp : χ.IsPrimitive) (hχ : χ ≠ 1) {s : ℂ} (hs : -(1/2 : ℝ) ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 18 * ((N:ℝ) * (2 + ‖s‖))^3 := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    have := 𝒲 (NeZero.ne N)
    exact_mod_cast this
  have hb : (1:ℝ) ≤ 2 + ‖s‖ := by linarith [norm_nonneg s]
  have hbN : (1:ℝ) ≤ (N:ℝ) * (2 + ‖s‖) := by nlinarith
  have hN0 : (0:ℝ) ≤ (N:ℝ) := by linarith
  have hb0 : (0:ℝ) ≤ 2 + ‖s‖ := by linarith
  rcases le_or_gt s.re (1/2) with h | h
  · have hstrip := norm_LFunction_le_left_strip hχp hχ hs h
    calc ‖DirichletCharacter.LFunction χ s‖ ≤ 18 * (N:ℝ)^3 * (2 + ‖s‖)^2 := hstrip
      _ ≤ 18 * (N:ℝ)^3 * (2 + ‖s‖)^3 := by
          have hle : (2 + ‖s‖)^2 ≤ (2 + ‖s‖)^3 := pow_le_pow_right₀ hb (by norm_num)
          have hN3 : (0:ℝ) ≤ (N:ℝ)^3 := by positivity
          nlinarith
      _ = 18 * ((N:ℝ) * (2 + ‖s‖))^3 := by rw [mul_pow]; ring
  · have h4 : (1/4 : ℝ) ≤ s.re := by linarith
    have hq := norm_LFunction_le_of_one_quarter_le_re χ hχ h4
    have hx1 : (1:ℝ) ≤ ((N:ℝ) * (2 + ‖s‖))^2 := one_le_pow₀ hbN
    have hx0 : (0:ℝ) ≤ (N:ℝ) * (2 + ‖s‖) := by linarith
    calc ‖DirichletCharacter.LFunction χ s‖ ≤ 5 * (N:ℝ) * (2 + ‖s‖) := hq
      _ = 5 * ((N:ℝ) * (2 + ‖s‖)) := by ring
      _ ≤ 18 * (((N:ℝ) * (2 + ‖s‖)) * ((N:ℝ) * (2 + ‖s‖))^2) := by nlinarith
      _ = 18 * ((N:ℝ) * (2 + ‖s‖))^3 := by ring
end LeftStrip
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section Helpers
set_option maxHeartbeats 2000000 in
private lemma le_of_sq_le_sq' {A B : ℝ} (_hA : 0 ≤ A) (hB : 0 ≤ B) (h : A ^ 2 ≤ B ^ 2) :
    A ≤ B := by nlinarith
set_option maxHeartbeats 2000000 in
private lemma exp_one_le_three_m2 : 𝒜 1 ≤ 3 := 𝔴.le
set_option maxHeartbeats 2000000 in
private lemma exp_four_le_m2 : 𝒜 4 ≤ 81 := by
  have h1 : 𝒜 1 ≤ 3 := exp_one_le_three_m2
  have h0 : (0:ℝ) ≤ 𝒜 1 := (𝒤 1).le
  have h2 : 𝒜 1 * 𝒜 1 ≤ 9 := by nlinarith
  have h02 : (0:ℝ) ≤ 𝒜 1 * 𝒜 1 := by positivity
  have h4 : 𝒜 4 = 𝒜 1 * 𝒜 1 * (𝒜 1 * 𝒜 1) := by
    rw [← 𝒰, ← 𝒰]; norm_num
  calc 𝒜 4 = 𝒜 1 * 𝒜 1 * (𝒜 1 * 𝒜 1) := h4
    _ ≤ 9 * 9 := mul_le_mul h2 h2 h02 (by norm_num)
    _ = 81 := by norm_num
set_option maxHeartbeats 2000000 in
private lemma one_add_abs_mul_exp_neg_sq_le_m2 (v : ℝ) : (1 + |v|) * 𝒜 (-v ^ 2) ≤ 3 := by
  have h1 : 1 + |v| ≤ 𝒜 |v| := by
    have := 𝓀 |v|; linarith
  have h2 : (1 + |v|) * 𝒜 (-v ^ 2) ≤ 𝒜 |v| * 𝒜 (-v ^ 2) :=
    mul_le_mul_of_nonneg_right h1 (𝒤 _).le
  have h3 : 𝒜 |v| * 𝒜 (-v ^ 2) = 𝒜 (|v| + -v ^ 2) := by
    rw [← 𝒰]
  have h4 : |v| + -v ^ 2 ≤ 1 := by
    nlinarith [sq_abs v, sq_nonneg (|v| - 1/2)]
  calc (1 + |v|) * 𝒜 (-v ^ 2) ≤ 𝒜 (|v| + -v ^ 2) := by rw [← h3]; exact h2
    _ ≤ 𝒜 1 := 𝒬.mpr h4
    _ ≤ 3 := exp_one_le_three_m2
set_option maxHeartbeats 2000000 in
private lemma norm_exp_sq_sub_m2 (z w : ℂ) :
    ‖𝒻 ((z - w) ^ 2)‖ = 𝒜 ((z.re - w.re) ^ 2 - (z.im - w.im) ^ 2) := by
  rw [𝔦]
  congr 1
  rw [sq, 𝓖, 𝒦, 𝓏]
  ring
set_option maxHeartbeats 2000000 in
private lemma norm_exp_mul_ofReal_m2 (u : ℂ) (c : ℝ) :
    ‖𝒻 (u * (c : ℂ))‖ = 𝒜 (u.re * c) := by
  rw [𝔦, 𝓖, 𝓈, 𝓎,
    mul_zero, sub_zero]
set_option maxHeartbeats 2000000 in
private lemma two_add_abs_le_m2 (y y₀ : ℝ) : 2 + |y| ≤ (2 + |y₀|) * (1 + |y - y₀|) := by
  have hy : y = y₀ + (y - y₀) := by ring
  have h1 : |y| ≤ |y₀| + |y - y₀| := by
    calc |y| = |y₀ + (y - y₀)| := by rw [← hy]
      _ ≤ |y₀| + |y - y₀| := abs_add_le _ _
  nlinarith [abs_nonneg y₀, abs_nonneg (y - y₀),
    mul_nonneg (abs_nonneg y₀) (abs_nonneg (y - y₀))]
end Helpers
section GaussModulus
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 2000000 in
private lemma conj_stdAddChar (x : ZMod N) :
    (starRingEnd ℂ) (𝒥 x) = 𝒥 (-x) := by
  have h : ‖𝒥 (N := N) x‖ = 1 := by
    rw [𝕳]
    exact Circle.norm_coe _
  rw [AddChar.map_neg_eq_inv, ĩ h]
set_option maxHeartbeats 2000000 in
omit [NeZero N] in
private lemma char_mul_conj_of_isUnit {χ : DirichletCharacter ℂ N} {x : ZMod N}
    (hx : IsUnit x) : χ x * (starRingEnd ℂ) (χ x) = 1 := by
  have h : ‖χ x‖ = 1 := by
    have := χ.unit_norm_eq_one hx.unit
    rwa [IsUnit.unit_spec] at this
  rw [𝔌, 𝓊, h]
  norm_num
set_option maxHeartbeats 2000000 in
private lemma sum_char_mul_conj_eq (χ : DirichletCharacter ℂ N) :
    ∑ x : ZMod N, χ⁻¹ x * (starRingEnd ℂ) (χ⁻¹ x)
      = ∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x) := by
  refine 𝒧 rfl fun x _ => ?_
  by_cases hx : IsUnit x
  · rw [char_mul_conj_of_isUnit hx, char_mul_conj_of_isUnit hx]
  · rw [MulChar.map_nonunit χ hx, MulChar.map_nonunit χ⁻¹ hx]
set_option maxHeartbeats 2000000 in
private lemma sum_char_mul_conj_ne_zero (χ : DirichletCharacter ℂ N) :
    ∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x) ≠ 0 := by
  have hre : ∀ x : ZMod N, χ x * (starRingEnd ℂ) (χ x) = ((‖χ x‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    rw [𝔌, 𝓊]
  have hcast : ∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x)
      = ((∑ x : ZMod N, ‖χ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Ġ]
    exact 𝒧 rfl fun x _ => hre x
  rw [hcast]
  have h1 : ‖χ (1 : ZMod N)‖ ^ 2 = 1 := by
    rw [map_one]
    norm_num
  have h2 : ‖χ (1 : ZMod N)‖ ^ 2 ≤ ∑ x : ZMod N, ‖χ x‖ ^ 2 := Ł (fun x _ => sq_nonneg ‖χ x‖) (𝕐 1)
  rw [h1] at h2
  exact 𝔫.mpr (by linarith)
set_option maxHeartbeats 2000000 in
lemma gaussSum_mul_conj {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive) :
    gaussSum χ 𝒥 * (starRingEnd ℂ) (gaussSum χ 𝒥) = (N : ℂ) := by
  have hexpand : ∀ a : ZMod N,
      gaussSum χ (𝒥.mulShift a) *
          (starRingEnd ℂ) (gaussSum χ (𝒥.mulShift a))
        = ∑ x : ZMod N, ∑ y : ZMod N,
            χ x * (starRingEnd ℂ) (χ y) * 𝒥 (a * (x - y)) := by
    intro a
    simp only [gaussSum]
    rw [map_sum, ĺ]
    refine 𝒧 rfl fun x _ => 𝒧 rfl fun y _ => ?_
    simp only [AddChar.mulShift_apply]
    rw [map_mul (starRingEnd ℂ) (χ y) (𝒥 (a * y)), conj_stdAddChar]
    have he : 𝒥 (a * x) * 𝒥 (-(a * y))
        = 𝒥 (a * (x - y)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    calc χ x * 𝒥 (a * x) *
          ((starRingEnd ℂ) (χ y) * 𝒥 (-(a * y)))
        = χ x * (starRingEnd ℂ) (χ y) *
            (𝒥 (a * x) * 𝒥 (-(a * y))) := by ring
      _ = χ x * (starRingEnd ℂ) (χ y) * 𝒥 (a * (x - y)) := by rw [he]
  have hway2 : ∑ a : ZMod N,
      gaussSum χ (𝒥.mulShift a) *
          (starRingEnd ℂ) (gaussSum χ (𝒥.mulShift a))
        = (N : ℂ) * ∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x) := by
    have horth : ∀ w : ZMod N,
        ∑ a : ZMod N, 𝒥 (a * w) = if w = 0 then (N : ℂ) else 0 := by
      intro w
      have h := AddChar.sum_mulShift w (ZMod.isPrimitive_stdAddChar N)
      rw [Ĕ] at h
      push_cast at h
      exact h
    have hswap : ∀ x : ZMod N,
        ∑ a : ZMod N, ∑ y : ZMod N,
            χ x * (starRingEnd ℂ) (χ y) * 𝒥 (a * (x - y))
          = ∑ y : ZMod N, χ x * (starRingEnd ℂ) (χ y) *
              ∑ a : ZMod N, 𝒥 (a * (x - y)) := by
      intro x
      rw [𝔔]
      exact 𝒧 rfl fun y _ => by rw [𝓭]
    have hcollapse : ∀ x : ZMod N,
        ∑ y : ZMod N, χ x * (starRingEnd ℂ) (χ y) *
            (if x - y = 0 then (N : ℂ) else 0)
          = χ x * (starRingEnd ℂ) (χ x) * (N : ℂ) := by
      intro x
      rw [𝕭 x]
      · rw [if_pos (sub_self x)]
      · intro y _ hyx
        rw [if_neg (sub_ne_zero.mpr (Ne.symm hyx)), mul_zero]
      · intro h
        exact absurd (𝕐 x) h
    calc ∑ a : ZMod N,
        gaussSum χ (𝒥.mulShift a) *
          (starRingEnd ℂ) (gaussSum χ (𝒥.mulShift a))
        = ∑ a : ZMod N, ∑ x : ZMod N, ∑ y : ZMod N,
            χ x * (starRingEnd ℂ) (χ y) * 𝒥 (a * (x - y)) := 𝒧 rfl fun a _ => hexpand a
      _ = ∑ x : ZMod N, ∑ a : ZMod N, ∑ y : ZMod N,
            χ x * (starRingEnd ℂ) (χ y) * 𝒥 (a * (x - y)) := 𝔔
      _ = ∑ x : ZMod N, ∑ y : ZMod N, χ x * (starRingEnd ℂ) (χ y) *
            ∑ a : ZMod N, 𝒥 (a * (x - y)) := 𝒧 rfl fun x _ => hswap x
      _ = ∑ x : ZMod N, ∑ y : ZMod N, χ x * (starRingEnd ℂ) (χ y) *
            (if x - y = 0 then (N : ℂ) else 0) := 𝒧 rfl fun x _ => 𝒧 rfl fun y _ => by
            rw [horth (x - y)]
      _ = ∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x) * (N : ℂ) := 𝒧 rfl fun x _ => hcollapse x
      _ = (N : ℂ) * ∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x) := by
          rw [← 𝓸]
          ring
  have hway1 : ∑ a : ZMod N,
      gaussSum χ (𝒥.mulShift a) *
          (starRingEnd ℂ) (gaussSum χ (𝒥.mulShift a))
        = (∑ a : ZMod N, χ⁻¹ a * (starRingEnd ℂ) (χ⁻¹ a)) *
            (gaussSum χ 𝒥 * (starRingEnd ℂ) (gaussSum χ 𝒥)) := by
    rw [𝓸]
    refine 𝒧 rfl fun a _ => ?_
    rw [gaussSum_mulShift_of_isPrimitive 𝒥 hχp a, map_mul]
    ring
  have hkey : (∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x)) *
      (gaussSum χ 𝒥 * (starRingEnd ℂ) (gaussSum χ 𝒥))
      = (∑ x : ZMod N, χ x * (starRingEnd ℂ) (χ x)) * (N : ℂ) := by
    rw [← sum_char_mul_conj_eq χ, ← hway1, hway2, sum_char_mul_conj_eq χ]
    ring
  exact mul_left_cancel₀ (sum_char_mul_conj_ne_zero χ) hkey
set_option maxHeartbeats 2000000 in
lemma norm_gaussSum_sq {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive) :
    ‖gaussSum χ 𝒥‖ ^ 2 = (N : ℝ) := by
  have h := gaussSum_mul_conj hχp
  rw [𝔌, 𝓊] at h
  exact_mod_cast h
set_option maxHeartbeats 2000000 in
lemma norm_rootNumber_eq_one {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive) :
    ‖DirichletCharacter.rootNumber χ‖ = 1 := by
  classical
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    have := 𝒲 (NeZero.ne N)
    exact_mod_cast this
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hg : ‖gaussSum χ 𝒥‖ = (N : ℝ) ^ ((1:ℝ)/2) := by
    have hsq : ‖gaussSum χ 𝒥‖ ^ 2 = ((N:ℝ) ^ ((1:ℝ)/2)) ^ 2 := by
      rw [norm_gaussSum_sq hχp]
      rw [← 𝓦 ((N:ℝ) ^ ((1:ℝ)/2)) 2, ← 𝔀 hNpos.le]
      norm_num
    have h1 : (0:ℝ) ≤ (N:ℝ) ^ ((1:ℝ)/2) := 𝒢 hNpos.le _
    exact le_antisymm (le_of_sq_le_sq' (norm_nonneg _) h1 hsq.le)
      (le_of_sq_le_sq' h1 (norm_nonneg _) hsq.ge)
  rw [DirichletCharacter.rootNumber, norm_div, norm_div]
  have hI : ∀ b : ℕ, ‖(I : ℂ) ^ b‖ = 1 := fun b => by
    rw [norm_pow, 𝕒, one_pow]
  have hNhalf : ‖((N : ℂ)) ^ ((1:ℂ)/2)‖ = (N:ℝ) ^ ((1:ℝ)/2) := by
    rw [← 𝓗, 𝒨 hNpos]
    norm_num
  have hpos : (0:ℝ) < (N:ℝ) ^ ((1:ℝ)/2) := 𝓔 hNpos _
  rw [hI, div_one, hNhalf, hg, div_self hpos.ne']
end GaussModulus
section RightEdge
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 2000000 in
lemma norm_LFunction_le_of_one_lt_re (χ : DirichletCharacter ℂ N) {z : ℂ} (hz : 1 < z.re) :
    ‖DirichletCharacter.LFunction χ z‖ ≤ 1 + 1 / (z.re - 1) := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
  have hbound : ∀ n : ℕ, ‖LSeries.term (χ ·) z n‖ ≤ (n : ℝ) ^ (-z.re) := by
    intro n
    rcases 𝓂 n with rfl | hn
    · rw [LSeries.term_zero, norm_zero, 𝓥, 𝔇 (ne_of_lt (by linarith : -z.re < 0))]
    · rw [LSeries.term_of_ne_zero (𝖄.mp hn), norm_div]
      have hn0 : (0:ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hnorm : ‖((n : ℕ) : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
        rw [← 𝓗, 𝒨 hn0]
      rw [hnorm, 𝔨 hn0.le, div_eq_mul_inv]
      have h1 := χ.norm_le_one ((n : ℕ) : ZMod N)
      have h2 : (0:ℝ) ≤ ((n : ℝ) ^ z.re)⁻¹ := by positivity
      calc ‖χ ((n : ℕ) : ZMod N)‖ * ((n : ℝ) ^ z.re)⁻¹
          ≤ 1 * ((n : ℝ) ^ z.re)⁻¹ := mul_le_mul_of_nonneg_right h1 h2
        _ = ((n : ℝ) ^ z.re)⁻¹ := one_mul _
  have hmaj : Summable (fun n : ℕ => (n : ℝ) ^ (-z.re)) :=
    𝔰.mpr (by linarith)
  have hsumnorm : Summable fun n : ℕ => ‖LSeries.term (χ ·) z n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hmaj
  have htsum : ∑' n : ℕ, (n : ℝ) ^ (-z.re) ≤ 1 + 1 / (z.re - 1) := by
    apply 𝕕 (fun n => 𝒢 (𝒳 n) _)
    intro K
    have h := sum_range_rpow_le (σ := z.re - 1) (by linarith) K
    calc ∑ k ∈ range K, (k : ℝ) ^ (-z.re)
        = ∑ k ∈ range K, (k : ℝ) ^ (-(z.re - 1) - 1) := by
          refine 𝒧 rfl fun k _ => ?_
          congr 1
          ring
      _ ≤ 1 + 1 / (z.re - 1) := h
  calc ‖LSeries (χ ·) z‖ ≤ ∑' n, ‖LSeries.term (χ ·) z n‖ := norm_tsum_le_tsum_norm hsumnorm
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-z.re) := hsumnorm.tsum_le_tsum hbound hmaj
    _ ≤ 1 + 1 / (z.re - 1) := htsum
end RightEdge
section GammaLineOne
set_option maxHeartbeats 2000000 in
lemma norm_Gamma_sq_of_re_one {v : ℝ} (hv : v ≠ 0) :
    ‖𝒝 (1 + (v : ℂ) * I)‖ ^ 2 = π * v / 𝓅 (π * v) := by
  have hvC : (v : ℂ) * I ≠ 0 :=
    mul_ne_zero (𝔫.mpr hv) 𝕼
  have hconj : (starRingEnd ℂ) (1 + (v : ℂ) * I) = 1 - (v : ℂ) * I := by
    rw [map_add, map_one, map_mul, ı, Ĳ]
    ring
  have hmul : 𝒝 (1 + (v : ℂ) * I) *
      (starRingEnd ℂ) (𝒝 (1 + (v : ℂ) * I))
      = ((‖𝒝 (1 + (v : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) := by
    rw [𝔌, 𝓊]
  have hGconj : (starRingEnd ℂ) (𝒝 (1 + (v : ℂ) * I))
      = 𝒝 (1 - (v : ℂ) * I) := by
    rw [← 𝕶, hconj]
  have hΓ1 : 𝒝 (1 + (v : ℂ) * I)
      = ((v : ℂ) * I) * 𝒝 ((v : ℂ) * I) := by
    rw [show (1 : ℂ) + (v : ℂ) * I = ((v : ℂ) * I) + 1 from by ring, 𝓜 _ hvC]
  have hrefl : 𝒝 ((v : ℂ) * I) * 𝒝 (1 - (v : ℂ) * I)
      = ↑π / 𝒣 (↑π * ((v : ℂ) * I)) := 𝕅 _
  have hsin : 𝒣 (↑π * ((v : ℂ) * I)) = ((𝓅 (π * v) : ℝ) : ℂ) * I := by
    rw [show ↑π * ((v : ℂ) * I) = ((π * v : ℝ) : ℂ) * I from by push_cast; ring, Ĝ, ← 𝔕]
  have hsinh0 : 𝓅 (π * v) ≠ 0 := by
    intro h
    have h2 : π * v = 0 := Real.sinh_eq_zero.mp h
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact 𝖘 h3
    · exact hv h3
  have hchain : ((‖𝒝 (1 + (v : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)
      = ((π * v / 𝓅 (π * v) : ℝ) : ℂ) := by
    rw [← hmul, hGconj, hΓ1, mul_assoc, hrefl, hsin]
    have hI : (I : ℂ) ≠ 0 := 𝕼
    have hs : ((𝓅 (π * v) : ℝ) : ℂ) ≠ 0 := 𝔫.mpr hsinh0
    push_cast
    field_simp
  exact_mod_cast hchain
set_option maxHeartbeats 2000000 in
private lemma norm_sin_pi_shift_le (a : ℝ) (z : ℂ) :
    ‖𝒣 (↑π * (z + ↑a) / 2)‖ ≤ 𝒜 (π * |z.im| / 2) := by
  refine (norm_sin_le_exp _).trans (le_of_eq ?_)
  congr 1
  have h2 : ↑π * (z + ↑a) / 2 = ↑(π / 2) * (z + ↑a) := by push_cast; ring
  rw [h2, 𝓰, 𝓈, 𝓎, 𝓫, 𝓎, add_zero, zero_mul, add_zero]
  rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < π / 2)]
  ring
set_option maxHeartbeats 2000000 in
lemma norm_Gamma_one_sub_mul_sin_line_zero (a : ℝ) {z : ℂ} (hz : z.re = 0) :
    ‖𝒝 (1 - z) * 𝒣 (↑π * (z + ↑a) / 2)‖
      ≤ 3 * (2 + |z.im|) ^ ((1:ℝ)/2) := by
  have hy0 : (0:ℝ) ≤ |z.im| := abs_nonneg _
  have hrpow1 : (1:ℝ) ≤ (2 + |z.im|) ^ ((1:ℝ)/2) := 𝓮 (by linarith) (by norm_num)
  have hrpow0 : (0:ℝ) ≤ (2 + |z.im|) ^ ((1:ℝ)/2) := by linarith
  rcases eq_or_ne z.im 0 with hy | hy
  ·
    have h1z : (1 : ℂ) - z = 1 := by
      apply 𝓷
      · simp [hz]
      · simp [hy]
    rw [h1z, Ķ, one_mul]
    calc ‖𝒣 (↑π * (z + ↑a) / 2)‖ ≤ 𝒜 (π * |z.im| / 2) :=
          norm_sin_pi_shift_le a z
      _ = 1 := by rw [hy]; simp
      _ ≤ 3 * (2 + |z.im|) ^ ((1:ℝ)/2) := by nlinarith
  ·
    have h1z : (1 : ℂ) - z = 1 + ((-z.im : ℝ) : ℂ) * I := by
      apply 𝓷
      · simp [hz]
      · simp
    have hΓsq : ‖𝒝 (1 - z)‖ ^ 2 = π * z.im / 𝓅 (π * z.im) := by
      rw [h1z, norm_Gamma_sq_of_re_one (neg_ne_zero.mpr hy)]
      rw [mul_neg, 𝕣, neg_div_neg_eq]
    have hu0 : 0 < |z.im| := abs_pos.mpr hy
    have huval : π * z.im / 𝓅 (π * z.im) = π * |z.im| / 𝓅 (π * |z.im|) := by
      rcases abs_cases z.im with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [h1]
      · rw [h1, mul_neg, 𝕣, neg_div_neg_eq]
    have hkey : π * |z.im| * 𝒜 (π * |z.im|)
        ≤ (1 + 2 * (π * |z.im|)) * 𝓅 (π * |z.im|) := by
      set X : ℝ := π * |z.im| with hX
      have hX0 : 0 < X := by positivity
      set A : ℝ := 𝒜 X with hA
      have hA0 : 0 < A := 𝒤 X
      have hE : 1 + 2 * X ≤ A * A := by
        have h1 : 1 + 2 * X ≤ 𝒜 (2 * X) := by
          have := 𝓀 (2 * X); linarith
        have h2 : 𝒜 (2 * X) = A * A := by
          rw [hA, ← 𝒰]; congr 1; ring
        rw [h2] at h1
        exact h1
      have hgoal2 : 2 * X * (A * A) ≤ (1 + 2 * X) * (A * A - 1) := by nlinarith
      have hsinh' : 𝓅 X = (A * A - 1) / (2 * A) := by
        rw [ć, 𝔟, ← hA]
        field_simp
      rw [hsinh']
      rw [show X * A = (2 * X * (A * A)) / (2 * A) from by field_simp]
      calc (2 * X * (A * A)) / (2 * A) ≤ ((1 + 2 * X) * (A * A - 1)) / (2 * A) := by
            gcongr
      _ = (1 + 2 * X) * ((A * A - 1) / (2 * A)) := by ring
    have hsinh0 : 0 < 𝓅 (π * |z.im|) := by
      rw [Real.sinh_pos_iff]
      positivity
    have hsin := norm_sin_pi_shift_le a z
    have hsin2 : ‖𝒣 (↑π * (z + ↑a) / 2)‖ ^ 2 ≤ 𝒜 (π * |z.im|) := by
      have h2 : 𝒜 (π * |z.im| / 2) ^ 2 = 𝒜 (π * |z.im|) := by
        rw [sq, ← 𝒰]
        congr 1
        ring
      nlinarith [norm_nonneg (𝒣 (↑π * (z + ↑a) / 2)), 𝒤 (π * |z.im| / 2)]
    have hsq : (‖𝒝 (1 - z)‖ * ‖𝒣 (↑π * (z + ↑a) / 2)‖) ^ 2
        ≤ 1 + 2 * (π * |z.im|) := by
      rw [mul_pow, hΓsq, huval]
      have h1 : π * |z.im| / 𝓅 (π * |z.im|) *
          ‖𝒣 (↑π * (z + ↑a) / 2)‖ ^ 2
          ≤ π * |z.im| / 𝓅 (π * |z.im|) * 𝒜 (π * |z.im|) :=
        mul_le_mul_of_nonneg_left hsin2 (by positivity)
      have h2 : π * |z.im| / 𝓅 (π * |z.im|) * 𝒜 (π * |z.im|)
          ≤ 1 + 2 * (π * |z.im|) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hsinh0]
        linarith [hkey]
      linarith
    have hfin : (3 * (2 + |z.im|) ^ ((1:ℝ)/2)) ^ 2 = 9 * (2 + |z.im|) := by
      rw [mul_pow]
      have h1 : ((2 + |z.im|) ^ ((1:ℝ)/2)) ^ 2 = 2 + |z.im| := by
        rw [← 𝓦 ((2 + |z.im|) ^ ((1:ℝ)/2)) 2,
          ← 𝔀 (by linarith : (0:ℝ) ≤ 2 + |z.im|)]
        norm_num
      rw [h1]
      norm_num
    have hle : 1 + 2 * (π * |z.im|) ≤ 9 * (2 + |z.im|) := by
      nlinarith [𝔙, hu0]
    rw [norm_mul]
    apply le_of_sq_le_sq' (by positivity) (by positivity)
    calc (‖𝒝 (1 - z)‖ * ‖𝒣 (↑π * (z + ↑a) / 2)‖) ^ 2
        ≤ 1 + 2 * (π * |z.im|) := hsq
      _ ≤ 9 * (2 + |z.im|) := hle
      _ = (3 * (2 + |z.im|) ^ ((1:ℝ)/2)) ^ 2 := hfin.symm
end GammaLineOne
section Growth
set_option maxHeartbeats 2000000 in
private lemma isBigO_double_exp_m2 {P : ℝ} (hP : 1 ≤ P) {f : ℂ → ℂ} {S : Set ℂ}
    (hf : ∀ z ∈ S, ‖f z‖ ≤ P * (4 + |z.im|) ^ 3) :
    f =O[comap (_root_.abs ∘ Ć) atTop ⊓ 𝓟 S]
      (fun z : ℂ => 𝒜 ((𝒞 P + 12) * 𝒜 |z.im|)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  rw [𝔊]
  apply 𝒸
  intro z hz
  rw [one_mul, 𝒯, abs_of_pos (𝒤 _)]
  refine (hf z hz).trans ?_
  have hu0 : (0:ℝ) ≤ |z.im| := abs_nonneg _
  have hP0 : (0:ℝ) < P := by linarith
  have hlogP : 0 ≤ 𝒞 P := 𝒿 hP
  have h4u : (0:ℝ) < 4 + |z.im| := by linarith
  have hlog : 𝒞 (4 + |z.im|) ≤ 3 + |z.im| := by
    have := 𝓚 h4u
    linarith
  have hexpu : 1 ≤ 𝒜 |z.im| := 𝕔 hu0
  have huexp : |z.im| ≤ 𝒜 |z.im| := by
    have := 𝓀 |z.im|
    linarith
  have heq : P * (4 + |z.im|) ^ 3
      = 𝒜 (𝒞 P + 3 * 𝒞 (4 + |z.im|)) := by
    rw [𝒰, 𝔆 hP0]
    congr 1
    rw [show (3:ℝ) * 𝒞 (4 + |z.im|) = ((3:ℕ) : ℝ) * 𝒞 (4 + |z.im|) from
      by norm_num, ← 𝕩, 𝔆 (by positivity)]
  rw [heq]
  apply 𝒬.mpr
  nlinarith [mul_nonneg hlogP (sub_nonneg.mpr hexpu)]
end Growth
section GammaInterp
set_option maxHeartbeats 2000000 in
lemma norm_Gamma_one_sub_mul_sin_interp (a : ℝ) {w : ℂ}
    (h1 : -(1/2 : ℝ) ≤ w.re) (h2 : w.re ≤ 0) :
    ‖𝒝 (1 - w) * 𝒣 (↑π * (w + ↑a) / 2)‖
      ≤ 34 * (2 + |w.im|) ^ ((1:ℝ)/2 - w.re) := by
  set q : ℝ := 2 + |w.im| with hqdef
  have hq2 : (2:ℝ) ≤ q := by
    rw [hqdef]
    linarith [abs_nonneg w.im]
  have hq0 : (0:ℝ) < q := by linarith
  have hq1 : (1:ℝ) ≤ q := by linarith
  have hlogq : (0:ℝ) ≤ 𝒞 q := 𝒿 hq1
  have hqq : q * q ^ (-(1/2 : ℝ)) = q ^ ((1:ℝ)/2) := by
    nth_rewrite 1 [← 𝓩 q]
    rw [← 𝓪 hq0]
    norm_num
  set G : ℂ → ℂ := fun z => 𝒝 (1 - z) * 𝒣 (↑π * (z + ↑a) / 2) *
    (𝒻 ((z - w) ^ 2) * 𝒻 (z * (𝒞 q : ℂ))) with hG
  have hnormG : ∀ z : ℂ, ‖G z‖
      = ‖𝒝 (1 - z) * 𝒣 (↑π * (z + ↑a) / 2)‖ *
        (𝒜 ((z.re - w.re) ^ 2 - (z.im - w.im) ^ 2) * 𝒜 (z.re * 𝒞 q)) := by
    intro z
    rw [hG]
    simp only []
    rw [norm_mul,
      norm_mul (𝒻 ((z - w) ^ 2)) (𝒻 (z * (𝒞 q : ℂ))),
      norm_exp_sq_sub_m2, norm_exp_mul_ofReal_m2]
  have hgaussE : ∀ x y : ℝ, (x - w.re) ^ 2 ≤ 1 →
      𝒜 ((x - w.re) ^ 2 - (y - w.im) ^ 2)
        ≤ 3 * 𝒜 (-(y - w.im) ^ 2) := by
    intro x y hre
    rw [show (x - w.re) ^ 2 - (y - w.im) ^ 2
        = (x - w.re) ^ 2 + -(y - w.im) ^ 2 from by ring, 𝒰]
    apply mul_le_mul_of_nonneg_right _ (𝒤 _).le
    calc 𝒜 ((x - w.re) ^ 2) ≤ 𝒜 1 := 𝒬.mpr hre
      _ ≤ 3 := exp_one_le_three_m2
  have main : ‖G w‖ ≤ 34 * q ^ ((1:ℝ)/2) := by
    apply PhragmenLindelof.vertical_strip (a := -(1/2 : ℝ)) (b := (0:ℝ))
      (C := 34 * q ^ ((1:ℝ)/2))
    · have hdiff : DifferentiableOn ℂ G {z : ℂ | z.re < 1} := by
        intro z hz
        have hz1 : z.re < 1 := hz
        have hΓ : DifferentiableAt ℂ (fun x : ℂ => 𝒝 (1 - x)) z := by
          have hne : ∀ m : ℕ, 1 - z ≠ -m := by
            intro m h
            have := congrArg 𝓇 h
            simp at this
            have hm : (0:ℝ) ≤ (m : ℝ) := 𝒳 m
            linarith
          exact (𝓐 _ hne).comp z (by fun_prop)
        have hsin : DifferentiableAt ℂ (fun x : ℂ => 𝒣 (↑π * (x + ↑a) / 2)) z := by
          apply 𝕓.differentiableAt.comp
          fun_prop
        have hexp1 : DifferentiableAt ℂ (fun x : ℂ => 𝒻 ((x - w) ^ 2)) z := by
          apply 𝓙.differentiableAt.comp
          fun_prop
        have hexp2 : DifferentiableAt ℂ
            (fun x : ℂ => 𝒻 (x * (𝒞 q : ℂ))) z := by
          apply 𝓙.differentiableAt.comp
          fun_prop
        exact ((hΓ.mul hsin).mul (hexp1.mul hexp2)).differentiableWithinAt
      apply DifferentiableOn.diffContOnCl
      refine hdiff.mono ?_
      have hsub : closure (𝓇 ⁻¹' (Set.Ioo (-(1/2:ℝ)) 0))
          ⊆ 𝓇 ⁻¹' (Set.Icc (-(1/2:ℝ)) 0) :=
        closure_minimal (𝖌 𝓨)
          (isClosed_Icc.preimage 𝓯)
      refine hsub.trans ?_
      intro z hz
      have := hz.2
      show z.re < 1
      linarith
    · refine ⟨1, ?_, 𝒞 9 + 12, ?_⟩
      · rw [show (0:ℝ) - -(1/2) = 1/2 from by norm_num, lt_div_iff₀ (by norm_num : (0:ℝ) < 1/2)]
        nlinarith [𝓱]
      · have hb : ∀ z ∈ 𝓇 ⁻¹' (Set.Ioo (-(1/2:ℝ)) 0),
            ‖G z‖ ≤ 9 * (4 + |z.im|) ^ 3 := by
          intro z hz
          have hz1 : -(1/2:ℝ) < z.re := hz.1
          have hz2 : z.re < 0 := hz.2
          rw [hnormG z]
          have hF : ‖𝒝 (1 - z) * 𝒣 (↑π * (z + ↑a) / 2)‖
              ≤ 3 * (2 + ‖z‖) := norm_Gamma_one_sub_mul_sin_le a hz1.le (by linarith)
          have hE1 : 𝒜 ((z.re - w.re) ^ 2 - (z.im - w.im) ^ 2) ≤ 3 := by
            calc 𝒜 ((z.re - w.re) ^ 2 - (z.im - w.im) ^ 2) ≤ 𝒜 1 := by
                  apply 𝒬.mpr
                  nlinarith [sq_nonneg (z.im - w.im)]
              _ ≤ 3 := exp_one_le_three_m2
          have hE2 : 𝒜 (z.re * 𝒞 q) ≤ 1 := by
            rw [show (1:ℝ) = 𝒜 0 from 𝓣.symm]
            apply 𝒬.mpr
            exact mul_nonpos_iff.mpr (Or.inr ⟨hz2.le, hlogq⟩)
          have hzn : 2 + ‖z‖ ≤ 4 + |z.im| := by
            have h := 𝒶 z
            have h2 : |z.re| ≤ 2 := by
              rw [abs_le]
              constructor <;> linarith
            linarith
          have hcube : (4:ℝ) + |z.im| ≤ (4 + |z.im|) ^ 3 := by
            have h1 : (1:ℝ) ≤ 4 + |z.im| := by linarith [abs_nonneg z.im]
            calc (4:ℝ) + |z.im| = (4 + |z.im|) ^ 1 := (pow_one _).symm
              _ ≤ (4 + |z.im|) ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
          calc ‖𝒝 (1 - z) * 𝒣 (↑π * (z + ↑a) / 2)‖ *
              (𝒜 ((z.re - w.re) ^ 2 - (z.im - w.im) ^ 2) * 𝒜 (z.re * 𝒞 q))
              ≤ (3 * (2 + ‖z‖)) * (3 * 1) := by
                apply mul_le_mul hF _ (by positivity) (by positivity)
                exact mul_le_mul hE1 hE2 (𝒤 _).le (by norm_num)
            _ = 9 * (2 + ‖z‖) := by ring
            _ ≤ 9 * (4 + |z.im|) := by linarith
            _ ≤ 9 * (4 + |z.im|) ^ 3 := by linarith
        simpa only [one_mul] using isBigO_double_exp_m2 (by norm_num : (1:ℝ) ≤ 9) hb
    · intro z hz
      rw [hnormG z, hz]
      have hpow : 𝒜 (-(1/2) * 𝒞 q) = q ^ (-(1/2 : ℝ)) := by
        rw [𝒪 hq0, mul_comm]
      rw [hpow]
      have hF : ‖𝒝 (1 - z) * 𝒣 (↑π * (z + ↑a) / 2)‖
          ≤ (15/4) * (q * (1 + |z.im - w.im|)) := by
        have hFs := norm_Gamma_one_sub_mul_sin_le a hz.symm.le
          (by rw [hz]; norm_num : z.re ≤ 1/2)
        have hzn : ‖z‖ ≤ 1/2 + |z.im| := by
          have h := 𝒶 z
          rw [hz] at h
          have h2 : |(-(1/2) : ℝ)| = 1/2 := by norm_num
          rw [h2] at h
          exact h
        calc ‖𝒝 (1 - z) * 𝒣 (↑π * (z + ↑a) / 2)‖
            ≤ 3 * (2 + ‖z‖) := hFs
          _ ≤ 3 * (2 + (1/2 + |z.im|)) := by linarith
          _ ≤ (15/4) * (2 + |z.im|) := by nlinarith [abs_nonneg z.im]
          _ ≤ (15/4) * (q * (1 + |z.im - w.im|)) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              rw [hqdef]
              exact two_add_abs_le_m2 z.im w.im
      have hE1 : 𝒜 ((-(1/2) - w.re) ^ 2 - (z.im - w.im) ^ 2)
          ≤ 3 * 𝒜 (-(z.im - w.im) ^ 2) :=
        hgaussE (-(1/2)) z.im (by nlinarith)
      calc ‖𝒝 (1 - z) * 𝒣 (↑π * (z + ↑a) / 2)‖ *
          (𝒜 ((-(1/2) - w.re) ^ 2 - (z.im - w.im) ^ 2) * q ^ (-(1/2 : ℝ)))
          ≤ ((15/4) * (q * (1 + |z.im - w.im|))) *
              ((3 * 𝒜 (-(z.im - w.im) ^ 2)) * q ^ (-(1/2 : ℝ))) := by
            apply mul_le_mul hF _ (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hE1 (𝒢 hq0.le _)
        _ = (45/4) * ((1 + |z.im - w.im|) * 𝒜 (-(z.im - w.im) ^ 2)) *
              (q * q ^ (-(1/2 : ℝ))) := by ring
        _ ≤ (45/4) * 3 * (q * q ^ (-(1/2 : ℝ))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left (one_add_abs_mul_exp_neg_sq_le_m2 _) (by norm_num)
        _ = (135/4) * q ^ ((1:ℝ)/2) := by rw [hqq]; ring
        _ ≤ 34 * q ^ ((1:ℝ)/2) := by
            apply mul_le_mul_of_nonneg_right (by norm_num) (𝒢 hq0.le _)
    · intro z hz
      rw [hnormG z, hz, zero_mul, 𝓣, mul_one]
      have hF := norm_Gamma_one_sub_mul_sin_line_zero a hz
      have hchain : (2 + |z.im|) ^ ((1:ℝ)/2)
          ≤ q ^ ((1:ℝ)/2) * (1 + |z.im - w.im|) := by
        calc (2 + |z.im|) ^ ((1:ℝ)/2)
            ≤ (q * (1 + |z.im - w.im|)) ^ ((1:ℝ)/2) := by
              apply 𝓧 (by positivity) _ (by norm_num)
              rw [hqdef]
              exact two_add_abs_le_m2 z.im w.im
          _ = q ^ ((1:ℝ)/2) * (1 + |z.im - w.im|) ^ ((1:ℝ)/2) := 𝔒 hq0.le (by positivity)
          _ ≤ q ^ ((1:ℝ)/2) * (1 + |z.im - w.im|) := by
              have h1v : (1:ℝ) ≤ 1 + |z.im - w.im| := by linarith [abs_nonneg (z.im - w.im)]
              have h2v : (1 + |z.im - w.im|) ^ ((1:ℝ)/2) ≤ (1 + |z.im - w.im|) ^ (1:ℝ) := 𝒡 h1v (by norm_num)
              rw [𝓩] at h2v
              exact mul_le_mul_of_nonneg_left h2v (𝒢 hq0.le _)
      have hE1 : 𝒜 ((0 - w.re) ^ 2 - (z.im - w.im) ^ 2)
          ≤ 3 * 𝒜 (-(z.im - w.im) ^ 2) :=
        hgaussE 0 z.im (by nlinarith)
      calc ‖𝒝 (1 - z) * 𝒣 (↑π * (z + ↑a) / 2)‖ * 𝒜 ((0 - w.re) ^ 2 - (z.im - w.im) ^ 2)
          ≤ (3 * (q ^ ((1:ℝ)/2) * (1 + |z.im - w.im|))) *
              (3 * 𝒜 (-(z.im - w.im) ^ 2)) := by
            apply mul_le_mul _ hE1 (𝒤 _).le (by positivity)
            exact hF.trans (mul_le_mul_of_nonneg_left hchain (by norm_num))
        _ = 9 * q ^ ((1:ℝ)/2) *
              ((1 + |z.im - w.im|) * 𝒜 (-(z.im - w.im) ^ 2)) := by ring
        _ ≤ 9 * q ^ ((1:ℝ)/2) * 3 := by
            apply mul_le_mul_of_nonneg_left (one_add_abs_mul_exp_neg_sq_le_m2 _) (by positivity)
        _ = 27 * q ^ ((1:ℝ)/2) := by ring
        _ ≤ 34 * q ^ ((1:ℝ)/2) := by
            apply mul_le_mul_of_nonneg_right (by norm_num) (𝒢 hq0.le _)
    · exact h1
    · exact h2
  have hqw : 𝒜 (w.re * 𝒞 q) = q ^ w.re := by
    rw [𝒪 hq0, mul_comm]
  have hGw : ‖G w‖ = ‖𝒝 (1 - w) * 𝒣 (↑π * (w + ↑a) / 2)‖ *
      q ^ w.re := by
    rw [hnormG w, show (w.re - w.re) ^ 2 - (w.im - w.im) ^ 2 = 0 from by ring, 𝓣, one_mul, hqw]
  rw [hGw] at main
  have hqw0 : (0:ℝ) < q ^ w.re := 𝓔 hq0 _
  have hle : ‖𝒝 (1 - w) * 𝒣 (↑π * (w + ↑a) / 2)‖ * q ^ w.re
      ≤ (34 * (2 + |w.im|) ^ ((1:ℝ)/2 - w.re)) * q ^ w.re := by
    rw [mul_assoc, ← hqdef, ← 𝓪 hq0,
      show (1:ℝ)/2 - w.re + w.re = 1/2 from by ring]
    exact main
  exact le_of_mul_le_mul_right hle hqw0
end GammaInterp
section LeftEdge
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 2000000 in
private lemma norm_GammaC_mul_trig_interp {z : ℂ} (h1 : -(1/2 : ℝ) ≤ z.re) (h2 : z.re ≤ 0)
    {T : ℂ} (hT : T = 𝒣 (↑π * z / 2) ∨ T = 𝓃 (↑π * z / 2)) :
    ‖Complex.Gammaℂ (1 - z) * T‖ ≤ 12 * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by
  have hπ : (0:ℝ) < π := 𝓺
  have hrp : (0:ℝ) ≤ (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := 𝒢 (by positivity) _
  have hstrip : ‖𝒝 (1 - z) * T‖ ≤ 34 * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by
    rcases hT with rfl | rfl
    · have h := norm_Gamma_one_sub_mul_sin_interp 0 h1 h2
      rw [show ((0:ℝ) : ℂ) = 0 from by norm_num, add_zero] at h
      exact h
    · have h := norm_Gamma_one_sub_mul_sin_interp 1 h1 h2
      rw [show ↑π * (z + ((1:ℝ) : ℂ)) / 2 = ↑π/2 - -(↑π * z / 2) from by push_cast; ring, 𝓘, 𝕏] at h
      exact h
  have hpow : ‖((2:ℂ) * ↑π) ^ (-(1 - z))‖ ≤ (2*π)⁻¹ := by
    rw [show ((2:ℂ) * ↑π) = (((2 * π : ℝ)) : ℂ) from by push_cast; ring, 𝒨 (by positivity)]
    have h2π : (1:ℝ) ≤ 2*π := by nlinarith [Ā]
    have hre : (-(1-z)).re ≤ -1 := by
      simp only [𝒽, 𝒦, 𝒭]
      linarith
    calc (2*π) ^ (-(1-z)).re ≤ (2*π) ^ (-1 : ℝ) := 𝒡 h2π hre
      _ = (2*π)⁻¹ := 𝕍 _
  have hexpand : Complex.Gammaℂ (1 - z) * T
      = 2 * (((2:ℂ) * ↑π) ^ (-(1 - z))) * (𝒝 (1 - z) * T) := by
    rw [Complex.Gammaℂ_def]
    ring
  rw [hexpand, norm_mul, norm_mul, show ‖(2:ℂ)‖ = 2 from by norm_num]
  calc 2 * ‖((2:ℂ) * ↑π) ^ (-(1 - z))‖ * ‖𝒝 (1 - z) * T‖
      ≤ 2 * (2*π)⁻¹ * (34 * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re)) := by
        apply mul_le_mul _ hstrip (norm_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hpow (by norm_num)
    _ = (34/π) * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by
        field_simp
    _ ≤ 12 * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by
        apply mul_le_mul_of_nonneg_right _ hrp
        rw [div_le_iff₀ hπ]
        nlinarith [𝓱]
set_option maxHeartbeats 2000000 in
omit [NeZero N] in
private lemma inv_mul_neg_one_m2 (χ : DirichletCharacter ℂ N) :
    χ (-1) * χ⁻¹ (-1) = 1 := by
  have h : (χ * χ⁻¹) (-1) = 1 := by
    rw [mul_inv_cancel]
    exact MulChar.one_apply isUnit_one.neg
  rwa [MulChar.mul_apply] at h
set_option maxHeartbeats 2000000 in
omit [NeZero N] in
private lemma even_inv_m2 {χ : DirichletCharacter ℂ N} (h : χ.Even) : (χ⁻¹).Even := by
  have := inv_mul_neg_one_m2 χ
  rw [h] at this
  rwa [one_mul] at this
set_option maxHeartbeats 2000000 in
omit [NeZero N] in
private lemma odd_inv_m2 {χ : DirichletCharacter ℂ N} (h : χ.Odd) : (χ⁻¹).Odd := by
  have hmul := inv_mul_neg_one_m2 χ
  rw [h] at hmul
  show χ⁻¹ (-1) = -1
  linear_combination -hmul
set_option maxHeartbeats 2000000 in
private lemma one_sub_ne_neg_nat_m2 {s : ℂ} (hs : s.re ≤ 1/2) :
    ∀ n : ℕ, (1:ℂ) - s ≠ -n := by
  intro n h
  have := congrArg 𝓇 h
  simp only [𝒦, 𝒭, 𝒽, 𝔺] at this
  have hn : (0:ℝ) ≤ (n:ℝ) := 𝒳 n
  linarith
set_option maxHeartbeats 2000000 in
private lemma LFunction_left_even_m2 {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hE : χ.Even) {s : ℂ} (hs : s.re ≤ 1/2) :
    DirichletCharacter.LFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        (Complex.Gammaℂ (1 - s) * 𝒣 (↑π * s / 2)) *
        DirichletCharacter.LFunction χ⁻¹ (1 - s) := by
  have hN : N ≠ 1 := fun h => hχ (χ.level_one' h)
  have hre1s : 0 < (1 - s : ℂ).re := by
    rw [𝒦, 𝒭]; linarith
  have hEinv : (χ⁻¹).Even := even_inv_m2 hE
  have hΓne : Complex.Gammaℝ (1 - s) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre1s
  have hΛinv : DirichletCharacter.completedLFunction χ⁻¹ (1 - s)
      = DirichletCharacter.LFunction χ⁻¹ (1 - s) * Complex.Gammaℝ (1 - s) := by
    have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inr hN)
    rw [hEinv.gammaFactor_def] at h
    rw [h, div_mul_cancel₀ _ hΓne]
  have hFE : DirichletCharacter.completedLFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - s) := by
    have h := hχp.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at h
    rw [show ((1:ℂ) - s - 1/2) = (1:ℂ)/2 - s from by ring] at h
    exact h
  have hrefl : (Complex.Gammaℝ s)⁻¹
      = Complex.Gammaℂ (1 - s) * 𝒣 (↑π * s / 2) * (Complex.Gammaℝ (1 - s))⁻¹ := by
    have h := Complex.inv_Gammaℝ_one_sub (s := 1 - s) (one_sub_ne_neg_nat_m2 hs)
    rw [sub_sub_cancel] at h
    rw [h]
    congr 2
    rw [show ↑π * (1 - s) / 2 = ↑π/2 - ↑π * s / 2 from by ring, 𝔞]
  have hL : DirichletCharacter.LFunction χ s
      = DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ s)⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hN),
      hE.gammaFactor_def, div_eq_mul_inv]
  rw [hL, hFE, hΛinv, hrefl]
  field_simp
set_option maxHeartbeats 2000000 in
private lemma LFunction_left_odd_m2 {χ : DirichletCharacter ℂ N} (hχp : χ.IsPrimitive)
    (hχ : χ ≠ 1) (hO : χ.Odd) {s : ℂ} (hs : s.re ≤ 1/2) :
    DirichletCharacter.LFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        (Complex.Gammaℂ (1 - s) * 𝓃 (↑π * s / 2)) *
        DirichletCharacter.LFunction χ⁻¹ (1 - s) := by
  have hN : N ≠ 1 := fun h => hχ (χ.level_one' h)
  have hre2s : 0 < ((1 - s : ℂ) + 1).re := by
    rw [𝓡, 𝒦, 𝒭]; linarith
  have hOinv : (χ⁻¹).Odd := odd_inv_m2 hO
  have hΓne : Complex.Gammaℝ ((1 - s) + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos hre2s
  have hΛinv : DirichletCharacter.completedLFunction χ⁻¹ (1 - s)
      = DirichletCharacter.LFunction χ⁻¹ (1 - s) * Complex.Gammaℝ ((1 - s) + 1) := by
    have h := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ (1 - s) (Or.inr hN)
    rw [hOinv.gammaFactor_def] at h
    rw [h, div_mul_cancel₀ _ hΓne]
  have hFE : DirichletCharacter.completedLFunction χ s
      = (N:ℂ) ^ ((1:ℂ)/2 - s) * DirichletCharacter.rootNumber χ *
        DirichletCharacter.completedLFunction χ⁻¹ (1 - s) := by
    have h := hχp.completedLFunction_one_sub (1 - s)
    rw [sub_sub_cancel] at h
    rw [show ((1:ℂ) - s - 1/2) = (1:ℂ)/2 - s from by ring] at h
    exact h
  have hrefl : (Complex.Gammaℝ (s + 1))⁻¹
      = Complex.Gammaℂ (1 - s) * 𝓃 (↑π * s / 2) *
        (Complex.Gammaℝ ((1 - s) + 1))⁻¹ := by
    have h := Complex.inv_Gammaℝ_two_sub (s := 1 - s) (one_sub_ne_neg_nat_m2 hs)
    rw [show (2:ℂ) - (1 - s) = s + 1 from by ring] at h
    rw [h]
    congr 2
    rw [show ↑π * (1 - s) / 2 = ↑π/2 - ↑π * s / 2 from by ring, 𝓘]
  have hL : DirichletCharacter.LFunction χ s
      = DirichletCharacter.completedLFunction χ s * (Complex.Gammaℝ (s + 1))⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inr hN),
      hO.gammaFactor_def, div_eq_mul_inv]
  rw [hL, hFE, hΛinv, hrefl]
  field_simp
set_option maxHeartbeats 2000000 in
lemma norm_LFunction_le_left_edge {χ : DirichletCharacter ℂ N}
    (hχp : χ.IsPrimitive) (hχ : χ ≠ 1) {z : ℂ} (h1 : -(1/2 : ℝ) ≤ z.re) (h2 : z.re < 0) :
    ‖DirichletCharacter.LFunction χ z‖
      ≤ 12 * (1 + 1/(-z.re)) * ((N:ℝ) * (2 + |z.im|)) ^ ((1:ℝ)/2 - z.re) := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    have := 𝒲 (NeZero.ne N)
    exact_mod_cast this
  have hNpos : (0:ℝ) < (N:ℝ) := by linarith
  have hb1 : ‖(N:ℂ) ^ ((1:ℂ)/2 - z)‖ = (N:ℝ) ^ ((1:ℝ)/2 - z.re) := by
    rw [← 𝓗, 𝒨 hNpos]
    congr 1
    rw [show ((1:ℂ)/2) = (((1:ℝ)/2 : ℝ) : ℂ) from by norm_num, 𝒦, 𝓈]
  have hb2 : ‖DirichletCharacter.rootNumber χ‖ = 1 := norm_rootNumber_eq_one hχp
  have hb4 : ‖DirichletCharacter.LFunction χ⁻¹ (1 - z)‖ ≤ 1 + 1/(-z.re) := by
    have hinv1 : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.mp h)
    have hre : 1 < (1 - z : ℂ).re := by
      rw [𝒦, 𝒭]; linarith
    have h := norm_LFunction_le_of_one_lt_re χ⁻¹ hre
    have heq : (1 - z : ℂ).re - 1 = -z.re := by
      rw [𝒦, 𝒭]; ring
    rwa [heq] at h
  have hfrac0 : (0:ℝ) ≤ 1 + 1/(-z.re) := by
    have hpos : 0 < -z.re := by linarith
    positivity
  have hmulrp : ((N:ℝ) * (2 + |z.im|)) ^ ((1:ℝ)/2 - z.re)
      = (N:ℝ) ^ ((1:ℝ)/2 - z.re) * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := 𝔒 hNpos.le (by positivity)
  have hNrp0 : (0:ℝ) ≤ (N:ℝ) ^ ((1:ℝ)/2 - z.re) := 𝒢 hNpos.le _
  have hfinal : ∀ T : ℂ, (T = 𝒣 (↑π * z / 2) ∨ T = 𝓃 (↑π * z / 2)) →
      ‖(N:ℂ) ^ ((1:ℂ)/2 - z) * DirichletCharacter.rootNumber χ *
        (Complex.Gammaℂ (1 - z) * T) * DirichletCharacter.LFunction χ⁻¹ (1 - z)‖
      ≤ 12 * (1 + 1/(-z.re)) * ((N:ℝ) * (2 + |z.im|)) ^ ((1:ℝ)/2 - z.re) := by
    intro T hT
    have hb3 := norm_GammaC_mul_trig_interp h1 h2.le hT
    rw [norm_mul, norm_mul, norm_mul, hb1, hb2, mul_one, hmulrp]
    calc (N:ℝ) ^ ((1:ℝ)/2 - z.re) * ‖Complex.Gammaℂ (1 - z) * T‖ *
        ‖DirichletCharacter.LFunction χ⁻¹ (1 - z)‖
        ≤ (N:ℝ) ^ ((1:ℝ)/2 - z.re) * (12 * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re)) *
            (1 + 1/(-z.re)) := by
          apply mul_le_mul _ hb4 (norm_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hb3 hNrp0
      _ = 12 * (1 + 1/(-z.re)) *
            ((N:ℝ) ^ ((1:ℝ)/2 - z.re) * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re)) := by ring
  rcases χ.even_or_odd with hE | hO
  · rw [LFunction_left_even_m2 hχp hχ hE (by linarith : z.re ≤ 1/2)]
    exact hfinal _ (Or.inl rfl)
  · rw [LFunction_left_odd_m2 hχp hχ hO (by linarith : z.re ≤ 1/2)]
    exact hfinal _ (Or.inr rfl)
end LeftEdge
section Convexity
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 2000000 in
theorem norm_LFunction_le_convexity' {χ : DirichletCharacter ℂ N}
    (hχp : χ.IsPrimitive) (hχ : χ ≠ 1) {s : ℂ}
    (hσ1 : 1/200 ≤ s.re) (hσ2 : s.re ≤ 2) :
    ‖DirichletCharacter.LFunction χ s‖
      ≤ 100000 * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
          * 𝒞 ((N:ℝ) * (|s.im| + 3)) := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    have := 𝒲 (NeZero.ne N)
    exact_mod_cast this
  set D : ℝ := (N:ℝ) * (|s.im| + 2) with hDdef
  set M : ℝ := (N:ℝ) * (|s.im| + 3) with hMdef
  have habs : (0:ℝ) ≤ |s.im| := abs_nonneg _
  have hD1 : (1:ℝ) ≤ D := by rw [hDdef]; nlinarith
  have hD0 : (0:ℝ) < D := by linarith
  have hM3 : (3:ℝ) ≤ M := by rw [hMdef]; nlinarith
  have hM0 : (0:ℝ) < M := by linarith
  have hDM : D ≤ M := by rw [hDdef, hMdef]; nlinarith
  have hlogM1 : (1:ℝ) ≤ 𝒞 M := by
    rw [𝔈 hM0]
    linarith [exp_one_le_three_m2]
  set L : ℝ := 1 + 𝒞 M with hLdef
  have hL2 : (2:ℝ) ≤ L := by rw [hLdef]; linarith
  have hL0 : (0:ℝ) < L := by linarith
  have h1L0 : (0:ℝ) < 1 + L := by linarith
  have hiL : (1:ℝ)/L ≤ 1/2 := by
    rw [div_le_iff₀ hL0]
    linarith
  have hiL0 : (0:ℝ) < 1/L := by positivity
  have hlogD : 𝒞 D ≤ L := by
    have h := 𝓛 hD0 hDM
    rw [hLdef]
    linarith
  have hD3 : D ^ ((1:ℝ)/L) ≤ 3 := by
    rw [𝒪 hD0]
    calc 𝒜 (𝒞 D * (1/L)) ≤ 𝒜 1 := by
          apply 𝒬.mpr
          rw [mul_one_div, div_le_one hL0]
          exact hlogD
      _ ≤ 3 := exp_one_le_three_m2
  have hmaxE0 : (0:ℝ) ≤ max ((1 - s.re)/2) 0 := le_max_right _ _
  have hDmax0 : (0:ℝ) ≤ D ^ (max ((1 - s.re)/2) 0) := 𝒢 hD0.le _
  have hDmax1 : (1:ℝ) ≤ D ^ (max ((1 - s.re)/2) 0) := 𝓮 hD1 hmaxE0
  set σR : ℝ := 1 + 1/L with hσRdef
  have hσR1 : 1 < σR := by rw [hσRdef]; linarith
  have hσR32 : σR ≤ 3/2 := by rw [hσRdef]; linarith
  set σL : ℝ := -(1/L) with hσLdef
  have hσLhalf : -(1/2 : ℝ) ≤ σL := by rw [hσLdef]; linarith
  have hσL0 : σL < 0 := by rw [hσLdef]; linarith
  set W : ℝ := σR - σL with hWdef
  have hW : W = 1 + 2/L := by
    rw [hWdef, hσRdef, hσLdef]
    ring
  have hiL2 : (2:ℝ)/L ≤ 1 := by
    rw [div_le_iff₀ hL0]
    linarith
  have hW1 : 1 ≤ W := by
    have h2L0 : (0:ℝ) < 2/L := div_pos two_pos hL0
    rw [hW]
    linarith
  have hW2 : W ≤ 2 := by rw [hW]; linarith
  have hW0 : (0:ℝ) < W := by linarith
  have h1L3logM : 1 + L ≤ 3 * 𝒞 M := by rw [hLdef]; linarith
  rcases le_or_gt s.re σR with hcase | hcase
  ·
    set b : ℝ := 108 * D ^ ((1:ℝ)/2) with hbdef
    have hDhalf1 : (1:ℝ) ≤ D ^ ((1:ℝ)/2) := 𝓮 hD1 (by norm_num)
    have hDhalf0 : (0:ℝ) < D ^ ((1:ℝ)/2) := by linarith
    have hb1 : (1:ℝ) ≤ b := by rw [hbdef]; nlinarith
    have hb0 : (0:ℝ) < b := by linarith
    set c : ℝ := 𝒞 b / W with hcdef
    have hc0 : (0:ℝ) ≤ c := div_nonneg (𝒿 hb1) hW0.le
    set K : ℂ → ℂ := fun z =>
      DirichletCharacter.LFunction χ z * 𝒻 ((z - s) ^ 2) * 𝒻 ((z - (σR : ℂ)) * (c : ℂ)) with hKdef
    have hnormK : ∀ z : ℂ, ‖K z‖ = ‖DirichletCharacter.LFunction χ z‖ * 𝒜 ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) * 𝒜 ((z.re - σR) * c) := by
      intro z
      rw [hKdef]
      simp only []
      rw [norm_mul, norm_mul, norm_exp_sq_sub_m2, norm_exp_mul_ofReal_m2, 𝒦, 𝓈]
    have hright : ∀ z : ℂ, z.re = σR → ‖K z‖ ≤ 81 * (1 + L) := by
      intro z hz
      rw [hnormK z, hz, sub_self, zero_mul, 𝓣, mul_one]
      have hLz : ‖DirichletCharacter.LFunction χ z‖ ≤ 1 + L := by
        have h := norm_LFunction_le_of_one_lt_re χ (z := z) (by rw [hz]; exact hσR1)
        rw [hz, show σR - 1 = 1/L from by rw [hσRdef]; ring, one_div_one_div] at h
        exact h
      have hgauss : 𝒜 ((σR - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ 81 := by
        calc 𝒜 ((σR - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ 𝒜 4 := by
              apply 𝒬.mpr
              nlinarith [sq_nonneg (z.im - s.im)]
          _ ≤ 81 := exp_four_le_m2
      calc ‖DirichletCharacter.LFunction χ z‖ * 𝒜 ((σR - s.re) ^ 2 - (z.im - s.im) ^ 2)
          ≤ (1 + L) * 81 := mul_le_mul hLz hgauss (𝒤 _).le h1L0.le
        _ = 81 * (1 + L) := by ring
    have hcancel : 108 * D ^ ((1:ℝ)/2) * b⁻¹ = 1 := by
      rw [← hbdef]
      exact mul_inv_cancel₀ hb0.ne'
    have hleft : ∀ z : ℂ, z.re = σL → ‖K z‖ ≤ 81 * (1 + L) := by
      intro z hz
      rw [hnormK z, hz]
      have hnorm2 : 𝒜 ((σL - σR) * c) = b⁻¹ := by
        have h1 : (σL - σR) * c = -𝒞 b := by
          rw [hcdef, show σL - σR = -W from by rw [hWdef]; ring]
          field_simp
        rw [h1, 𝔟, 𝔆 hb0]
      rw [hnorm2]
      have hL1b : ‖DirichletCharacter.LFunction χ z‖
          ≤ 12 * (1 + L) * (D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|)) := by
        have h := norm_LFunction_le_left_edge hχp hχ (z := z)
          (by rw [hz]; exact hσLhalf) (by rw [hz]; exact hσL0)
        rw [hz, show 1 + 1/(-σL) = 1 + L from by
          rw [hσLdef, neg_neg, one_div_one_div, hLdef]] at h
        have hE : (1:ℝ)/2 - σL = 1/2 + 1/L := by rw [hσLdef]; ring
        have hbase : ((N:ℝ) * (2 + |z.im|)) ^ ((1:ℝ)/2 - σL)
            ≤ D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|) := by
          have hstep1 : (N:ℝ) * (2 + |z.im|) ≤ D * (1 + |z.im - s.im|) := by
            have h3 := mul_le_mul_of_nonneg_left (two_add_abs_le_m2 z.im s.im)
              (by linarith : (0:ℝ) ≤ (N:ℝ))
            calc (N:ℝ) * (2 + |z.im|)
                ≤ (N:ℝ) * ((2 + |s.im|) * (1 + |z.im - s.im|)) := h3
              _ = D * (1 + |z.im - s.im|) := by rw [hDdef]; ring
          have hexp0 : (0:ℝ) ≤ (1:ℝ)/2 - σL := by rw [hE]; positivity
          have hexple : (1:ℝ)/2 - σL ≤ 1 := by rw [hE]; linarith
          calc ((N:ℝ) * (2 + |z.im|)) ^ ((1:ℝ)/2 - σL)
              ≤ (D * (1 + |z.im - s.im|)) ^ ((1:ℝ)/2 - σL) := 𝓧 (by positivity) hstep1 hexp0
            _ = D ^ ((1:ℝ)/2 - σL) * (1 + |z.im - s.im|) ^ ((1:ℝ)/2 - σL) := 𝔒 hD0.le (by positivity)
            _ ≤ D ^ ((1:ℝ)/2 - σL) * (1 + |z.im - s.im|) := by
                have h1v : (1:ℝ) ≤ 1 + |z.im - s.im| := by
                  linarith [abs_nonneg (z.im - s.im)]
                have h2v : (1 + |z.im - s.im|) ^ ((1:ℝ)/2 - σL)
                    ≤ (1 + |z.im - s.im|) ^ (1:ℝ) := 𝒡 h1v hexple
                rw [𝓩] at h2v
                exact mul_le_mul_of_nonneg_left h2v (𝒢 hD0.le _)
            _ = D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|) := by
                rw [hE, 𝓪 hD0]
        calc ‖DirichletCharacter.LFunction χ z‖
            ≤ 12 * (1 + L) * (((N:ℝ) * (2 + |z.im|)) ^ ((1:ℝ)/2 - σL)) := h
          _ ≤ 12 * (1 + L) * (D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|)) := by
              apply mul_le_mul_of_nonneg_left hbase
              nlinarith
      have hgauss : 𝒜 ((σL - s.re) ^ 2 - (z.im - s.im) ^ 2)
          ≤ 81 * 𝒜 (-(z.im - s.im) ^ 2) := by
        rw [show (σL - s.re) ^ 2 - (z.im - s.im) ^ 2
            = (σL - s.re) ^ 2 + -(z.im - s.im) ^ 2 from by ring, 𝒰]
        apply mul_le_mul_of_nonneg_right _ (𝒤 _).le
        calc 𝒜 ((σL - s.re) ^ 2) ≤ 𝒜 4 := by
              apply 𝒬.mpr
              nlinarith
          _ ≤ 81 := exp_four_le_m2
      have hA0 : (0:ℝ) ≤ 12 * 81 * (1 + L) * D ^ ((1:ℝ)/2) := by
        have := hDhalf0.le
        nlinarith
      calc ‖DirichletCharacter.LFunction χ z‖ * 𝒜 ((σL - s.re) ^ 2 - (z.im - s.im) ^ 2) * b⁻¹
          ≤ (12 * (1 + L) * (D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|))) *
              (81 * 𝒜 (-(z.im - s.im) ^ 2)) * b⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hb0.le)
            apply mul_le_mul hL1b hgauss (𝒤 _).le
            have h0a : (0:ℝ) ≤ D ^ ((1:ℝ)/L) := 𝒢 hD0.le _
            have h0b : (0:ℝ) ≤ 1 + |z.im - s.im| := by
              linarith [abs_nonneg (z.im - s.im)]
            nlinarith [hDhalf0.le, mul_nonneg (mul_nonneg hDhalf0.le h0a) h0b]
        _ = 12 * 81 * (1 + L) * D ^ ((1:ℝ)/2) * (D ^ ((1:ℝ)/L)) *
              ((1 + |z.im - s.im|) * 𝒜 (-(z.im - s.im) ^ 2)) * b⁻¹ := by ring
        _ ≤ 12 * 81 * (1 + L) * D ^ ((1:ℝ)/2) * 3 * 3 * b⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hb0.le)
            apply mul_le_mul (mul_le_mul_of_nonneg_left hD3 hA0)
              (one_add_abs_mul_exp_neg_sq_le_m2 _) (by positivity)
            nlinarith
        _ = 81 * (1 + L) * (108 * D ^ ((1:ℝ)/2) * b⁻¹) := by ring
        _ = 81 * (1 + L) := by rw [hcancel, mul_one]
    have hN3 : (1:ℝ) ≤ (N:ℝ) ^ 3 := one_le_pow₀ hN1
    have hP1 : (1:ℝ) ≤ 1458 * (N:ℝ) ^ 3 := by nlinarith
    have hgrowth : ∀ z ∈ 𝓇 ⁻¹' (Set.Ioo σL σR),
        ‖K z‖ ≤ (1458 * (N:ℝ) ^ 3) * (4 + |z.im|) ^ 3 := by
      intro z hz
      have hz1 : σL < z.re := hz.1
      have hz2 : z.re < σR := hz.2
      rw [hnormK z]
      have hLb : ‖DirichletCharacter.LFunction χ z‖ ≤ 18 * ((N:ℝ) * (2 + ‖z‖)) ^ 3 :=
        norm_LFunction_le_of_neg_half_le_re hχp hχ (by linarith)
      have hgauss : 𝒜 ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ 81 := by
        calc 𝒜 ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ 𝒜 4 := by
              apply 𝒬.mpr
              nlinarith [sq_nonneg (z.im - s.im)]
          _ ≤ 81 := exp_four_le_m2
      have hnorm1 : 𝒜 ((z.re - σR) * c) ≤ 1 := by
        rw [show (1:ℝ) = 𝒜 0 from 𝓣.symm]
        apply 𝒬.mpr
        exact mul_nonpos_iff.mpr (Or.inr ⟨by linarith, hc0⟩)
      have hzb : (N:ℝ) * (2 + ‖z‖) ≤ (N:ℝ) * (4 + |z.im|) := by
        have h := 𝒶 z
        have h2 : |z.re| ≤ 2 := by
          rw [abs_le]
          constructor <;> linarith
        have h3 : 2 + ‖z‖ ≤ 4 + |z.im| := by linarith
        exact mul_le_mul_of_nonneg_left h3 (by linarith)
      have hcube : ((N:ℝ) * (2 + ‖z‖)) ^ 3 ≤ ((N:ℝ) * (4 + |z.im|)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hzb 3
      calc ‖DirichletCharacter.LFunction χ z‖ * 𝒜 ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) * 𝒜 ((z.re - σR) * c)
          ≤ (18 * ((N:ℝ) * (2 + ‖z‖)) ^ 3) * 81 * 1 := by
            apply mul_le_mul _ hnorm1 (𝒤 _).le (by positivity)
            exact mul_le_mul hLb hgauss (𝒤 _).le (by positivity)
        _ = 1458 * ((N:ℝ) * (2 + ‖z‖)) ^ 3 := by ring
        _ ≤ 1458 * ((N:ℝ) * (4 + |z.im|)) ^ 3 := by linarith
        _ = (1458 * (N:ℝ) ^ 3) * (4 + |z.im|) ^ 3 := by rw [mul_pow]; ring
    have main : ‖K s‖ ≤ 81 * (1 + L) := by
      apply PhragmenLindelof.vertical_strip (a := σL) (b := σR) (C := 81 * (1 + L))
      · have hKd : Differentiable ℂ K := by
          apply Differentiable.mul
          · apply Differentiable.mul
            · exact DirichletCharacter.differentiable_LFunction hχ
            · apply 𝓙.comp
              fun_prop
          · apply 𝓙.comp
            fun_prop
        exact hKd.diffContOnCl
      · refine ⟨1, ?_, 𝒞 (1458 * (N:ℝ) ^ 3) + 12, ?_⟩
        · rw [← hWdef, lt_div_iff₀ hW0]
          nlinarith [𝓱]
        · simpa only [one_mul] using isBigO_double_exp_m2 hP1 hgrowth
      · exact hleft
      · exact hright
      · linarith
      · exact hcase
    have hKs : ‖K s‖ = ‖DirichletCharacter.LFunction χ s‖ * 𝒜 ((s.re - σR) * c) := by
      rw [hnormK s, show (s.re - s.re) ^ 2 - (s.im - s.im) ^ 2 = 0 from by ring, 𝓣, mul_one]
    have hLs : ‖DirichletCharacter.LFunction χ s‖
        = ‖K s‖ * 𝒜 ((σR - s.re) * c) := by
      rw [hKs, mul_assoc, ← 𝒰,
        show (s.re - σR) * c + (σR - s.re) * c = 0 from by ring, 𝓣, mul_one]
    set θ : ℝ := (σR - s.re) / W with hθdef
    have hθ0 : (0:ℝ) ≤ θ := div_nonneg (by linarith) hW0.le
    have hθ1 : θ ≤ 1 := by
      rw [hθdef, div_le_one hW0]
      linarith
    have hbθ : 𝒜 ((σR - s.re) * c) = b ^ θ := by
      rw [𝒪 hb0]
      congr 1
      rw [hcdef, hθdef]
      ring
    have hθhalf : θ/2 ≤ max ((1 - s.re)/2) 0 + 1/L := by
      have hexpand : θ/2 = (σR - s.re) / (W * 2) := by
        rw [hθdef, div_div]
      rcases le_total s.re 1 with hσle | hσge
      · rw [max_eq_left (by linarith : (0:ℝ) ≤ (1 - s.re)/2), hexpand,
          div_le_iff₀ (by linarith : (0:ℝ) < W * 2), hσRdef, hW]
        nlinarith [mul_nonneg hiL0.le (by linarith : (0:ℝ) ≤ 1 - s.re),
          sq_nonneg (1/L)]
      · rw [max_eq_right (by linarith : (1 - s.re)/2 ≤ 0), zero_add, hexpand,
          div_le_iff₀ (by linarith : (0:ℝ) < W * 2), hσRdef, hW]
        nlinarith [sq_nonneg (1/L)]
    have hbθle : b ^ θ ≤ 324 * D ^ (max ((1 - s.re)/2) 0) := by
      have h108 : (108:ℝ) ^ θ ≤ 108 := by
        calc (108:ℝ) ^ θ ≤ (108:ℝ) ^ (1:ℝ) := 𝒡 (by norm_num) hθ1
          _ = 108 := 𝓩 _
      have hsplit : b ^ θ = 108 ^ θ * (D ^ ((1:ℝ)/2)) ^ θ := by
        rw [hbdef, 𝔒 (by norm_num) (𝒢 hD0.le _)]
      have hDθ : (D ^ ((1:ℝ)/2)) ^ θ = D ^ (θ/2) := by
        rw [← 𝔀 hD0.le]
        congr 1
        ring
      calc b ^ θ = 108 ^ θ * (D ^ ((1:ℝ)/2)) ^ θ := hsplit
        _ ≤ 108 * D ^ (θ/2) := by
            rw [hDθ]
            exact mul_le_mul_of_nonneg_right h108 (𝒢 hD0.le _)
        _ ≤ 108 * D ^ (max ((1 - s.re)/2) 0 + 1/L) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact 𝒡 hD1 hθhalf
        _ = 108 * (D ^ (max ((1 - s.re)/2) 0) * D ^ ((1:ℝ)/L)) := by
            rw [𝓪 hD0]
        _ ≤ 108 * (D ^ (max ((1 - s.re)/2) 0) * 3) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hD3 hDmax0
        _ = 324 * D ^ (max ((1 - s.re)/2) 0) := by ring
    calc ‖DirichletCharacter.LFunction χ s‖
        = ‖K s‖ * 𝒜 ((σR - s.re) * c) := hLs
      _ ≤ (81 * (1 + L)) * (324 * D ^ (max ((1 - s.re)/2) 0)) := by
          apply mul_le_mul main _ (𝒤 _).le (by positivity)
          rw [hbθ]
          exact hbθle
      _ = 26244 * (1 + L) * D ^ (max ((1 - s.re)/2) 0) := by ring
      _ ≤ 26244 * (3 * 𝒞 M) * D ^ (max ((1 - s.re)/2) 0) := by
          apply mul_le_mul_of_nonneg_right _ hDmax0
          apply mul_le_mul_of_nonneg_left h1L3logM (by norm_num)
      _ = 78732 * D ^ (max ((1 - s.re)/2) 0) * 𝒞 M := by ring
      _ ≤ 100000 * D ^ (max ((1 - s.re)/2) 0) * 𝒞 M := by
          nlinarith [mul_nonneg hDmax0 (by linarith : (0:ℝ) ≤ 𝒞 M)]
  ·
    have hσgt1 : 1 < s.re := lt_trans hσR1 hcase
    have h := norm_LFunction_le_of_one_lt_re χ hσgt1
    have h2 : 1/(s.re - 1) ≤ L := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < s.re - 1)]
      have h3 : 1/L ≤ s.re - 1 := by
        have : σR - 1 = 1/L := by rw [hσRdef]; ring
        linarith
      calc (1:ℝ) = L * (1/L) := by field_simp
        _ ≤ L * (s.re - 1) := mul_le_mul_of_nonneg_left h3 hL0.le
    have hDlog : 𝒞 M ≤ D ^ (max ((1 - s.re)/2) 0) * 𝒞 M := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hDmax1)
        (by linarith : (0:ℝ) ≤ 𝒞 M)]
    calc ‖DirichletCharacter.LFunction χ s‖ ≤ 1 + 1/(s.re - 1) := h
      _ ≤ 1 + L := by linarith
      _ ≤ 3 * 𝒞 M := h1L3logM
      _ ≤ 100000 * (D ^ (max ((1 - s.re)/2) 0) * 𝒞 M) := by nlinarith
      _ = 100000 * D ^ (max ((1 - s.re)/2) 0) * 𝒞 M := by ring
end Convexity
end Carmichael
end
section
namespace Carmichael
open Complex Finset
open scoped Real
namespace Detector
end Detector
end Carmichael
end
section
namespace Carmichael
open Complex
open scoped Real
namespace GammaStrip
def CGamma : ℝ := 5184
private lemma le_of_sq_le_sq₀ {A B : ℝ} (hB : 0 ≤ B) (h : A ^ 2 ≤ B ^ 2) : A ≤ B := by
  nlinarith
lemma norm_sin_sq (w : ℂ) :
    ‖𝒣 w‖ ^ 2 = 𝔬 w.re ^ 2 + 𝓅 w.im ^ 2 := by
  have hre : (𝒣 w).re = 𝔬 w.re * 𝓆 w.im := by
    rw [𝕑]
    simp [𝓡, 𝓖, ← 𝔛, ← 𝔖,
      ← 𝔝, ← 𝔕]
  have him : (𝒣 w).im = 𝔷 w.re * 𝓅 w.im := by
    rw [𝕑]
    simp [𝓫, 𝓰, ← 𝔛, ← 𝔖,
      ← 𝔝, ← 𝔕]
  have hn : ‖𝒣 w‖ ^ 2 = (𝒣 w).re ^ 2 + (𝒣 w).im ^ 2 := by
    rw [← 𝓊, ħ]; ring
  rw [hn, hre, him]
  linear_combination (𝔬 w.re ^ 2) * Real.cosh_sq_sub_sinh_sq w.im
    + (𝓅 w.im ^ 2) * Real.sin_sq_add_cos_sq w.re
lemma abs_sin_re_le_norm_sin (w : ℂ) : |𝔬 w.re| ≤ ‖𝒣 w‖ :=
  le_of_sq_le_sq₀ (norm_nonneg _) (by
    rw [sq_abs, norm_sin_sq]; nlinarith [sq_nonneg (𝓅 w.im)])
lemma abs_sinh_im_le_norm_sin (w : ℂ) : |𝓅 w.im| ≤ ‖𝒣 w‖ :=
  le_of_sq_le_sq₀ (norm_nonneg _) (by
    rw [sq_abs, norm_sin_sq]; nlinarith [sq_nonneg (𝔬 w.re)])
private lemma cos_eq_sin_sub (w : ℂ) :
    𝓃 w = 𝒣 ((↑π / 2 : ℂ) - w) := (𝓘 w).symm
lemma abs_cos_re_le_norm_cos (w : ℂ) : |𝔷 w.re| ≤ ‖𝓃 w‖ := by
  have h := abs_sin_re_le_norm_sin ((↑π / 2 : ℂ) - w)
  rw [← cos_eq_sin_sub w] at h
  have hre : ((↑π / 2 : ℂ) - w).re = π / 2 - w.re := by
    simp [𝒦]
  rw [hre, Real.sin_pi_div_two_sub] at h
  exact h
lemma abs_sinh_im_le_norm_cos (w : ℂ) : |𝓅 w.im| ≤ ‖𝓃 w‖ := by
  have h := abs_sinh_im_le_norm_sin ((↑π / 2 : ℂ) - w)
  rw [← cos_eq_sin_sub w] at h
  have him : ((↑π / 2 : ℂ) - w).im = -w.im := by
    simp [𝓏]
  rw [him, 𝕣, abs_neg] at h
  exact h
lemma norm_Gamma_one_sub_mul_cos_le {s : ℂ} (h1 : -(1/2 : ℝ) ≤ s.re) (h2 : s.re ≤ 1/2) :
    ‖𝒝 (1 - s) * 𝓃 (↑π * s / 2)‖ ≤ 3 * (2 + ‖s‖) := by
  have h := Carmichael.norm_Gamma_one_sub_mul_sin_le 1 h1 h2
  rw [show (↑π * (s + ((1:ℝ):ℂ)) / 2) = ↑π/2 - -(↑π * s / 2) from by push_cast; ring, 𝓘, 𝕏] at h
  exact h
set_option maxHeartbeats 1000000 in
theorem norm_Gamma_mid (z : ℂ) (h1 : (1:ℝ)/2 ≤ z.re) (h2 : z.re ≤ 3/2) :
    ‖𝒝 z‖ ≤ 12 * (5/2 + |z.im|) * 𝒜 (-(3/2) * |z.im|) := by
  set u : ℝ := |z.im| with hu
  have hu0 : (0:ℝ) ≤ u := abs_nonneg _
  have hpi1 : (3:ℝ) ≤ π := by linarith [𝓱]
  have hpi2 : π ≤ 3.15 := by linarith [Real.pi_lt_d2]
  set s : ℂ := 1 - z with hsdef
  have hsre : s.re = 1 - z.re := by rw [hsdef]; simp [𝒦]
  have hsim : s.im = -z.im := by rw [hsdef]; simp [𝓏]
  have hs1 : -(1/2 : ℝ) ≤ s.re := by rw [hsre]; linarith
  have hs2 : s.re ≤ 1/2 := by rw [hsre]; linarith
  have hstrip := norm_Gamma_one_sub_mul_cos_le hs1 hs2
  rw [show (1:ℂ) - s = z from by rw [hsdef]; ring] at hstrip
  set w : ℂ := (↑π * s / 2) with hwdef
  have hwval : w = ((π/2 : ℝ) : ℂ) * s := by rw [hwdef]; push_cast; ring
  have hwre : w.re = (π/2) * s.re := by
    rw [hwval, 𝓖, 𝓈, 𝓎]; ring
  have hwim : w.im = (π/2) * s.im := by
    rw [hwval, 𝓰, 𝓈, 𝓎]; ring
  have hwre_abs : |w.re| ≤ 0.7875 := by
    rw [hwre, abs_mul, abs_of_pos (by linarith : (0:ℝ) < π/2)]
    have : |s.re| ≤ 1/2 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg s.re]
  have hcosre : (0.68 : ℝ) ≤ 𝔷 w.re := by
    have hb := Real.one_sub_sq_div_two_le_cos (x := w.re)
    nlinarith [abs_nonneg w.re, sq_abs w.re]
  have hA : (0.68 : ℝ) ≤ ‖𝓃 w‖ := by
    have h := abs_cos_re_le_norm_cos w
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 𝔷 w.re)] at h
    linarith
  have hwim_abs : |w.im| = π * u / 2 := by
    rw [hwim, hsim, abs_mul, abs_neg, abs_of_pos (by linarith : (0:ℝ) < π/2), ← hu]
    ring
  have hB : 𝓅 (π * u / 2) ≤ ‖𝓃 w‖ := by
    have h := abs_sinh_im_le_norm_cos w
    rwa [Ą, hwim_abs] at h
  have hB' : 𝓅 (3 * u / 2) ≤ ‖𝓃 w‖ := by
    refine le_trans (Real.sinh_le_sinh.mpr ?_) hB
    nlinarith
  have hsinh_low : (𝒜 (3 * u / 2) - 1) / 2 ≤ 𝓅 (3 * u / 2) := by
    rw [ć]
    have h1 : 𝒜 (-(3 * u / 2)) ≤ 1 := by
      rw [𝕿]; linarith
    linarith
  have hE : (0:ℝ) < 𝒜 (3 * u / 2) := 𝒤 _
  have hcos_low : 𝒜 (3 * u / 2) / 4 ≤ ‖𝓃 w‖ := by
    linarith [hA, hB', hsinh_low]
  have hnorm_s : ‖s‖ ≤ 1/2 + u := by
    refine (𝒶 _).trans ?_
    have hre : |s.re| ≤ 1/2 := by rw [hsre, abs_le]; constructor <;> linarith
    have him : |s.im| = u := by rw [hsim, abs_neg, hu]
    linarith
  have hG0 : (0:ℝ) ≤ ‖𝒝 z‖ := norm_nonneg _
  have hkey : ‖𝒝 z‖ * ‖𝓃 w‖ ≤ 3 * (5/2 + u) := by
    rw [← norm_mul]
    exact hstrip.trans (by linarith)
  have hfinal : ‖𝒝 z‖ * 𝒜 (3 * u / 2) ≤ 12 * (5/2 + u) := by
    nlinarith [hkey, hcos_low, hG0]
  calc ‖𝒝 z‖
      = (‖𝒝 z‖ * 𝒜 (3 * u / 2)) * (𝒜 (3 * u / 2))⁻¹ := by
        field_simp
    _ ≤ (12 * (5/2 + u)) * (𝒜 (3 * u / 2))⁻¹ :=
        mul_le_mul_of_nonneg_right hfinal (by positivity)
    _ = 12 * (5/2 + u) * 𝒜 (-(3/2) * u) := by
        rw [← 𝔟]; ring_nf
private lemma poly_le_exp_half (u : ℝ) (hu : 0 ≤ u) :
    12 * (2 + u) * (1 + u) * (5/2 + u) ≤ 2592 * 𝒜 (u/2) := by
  have h6 : (1:ℝ) + u/6 ≤ 𝒜 (u/6) := by linarith [𝓀 (u/6)]
  have hpos : (0:ℝ) ≤ 1 + u/6 := by linarith
  have hE : (0:ℝ) < 𝒜 (u/6) := 𝒤 _
  have hsq : (1 + u/6) * (1 + u/6) ≤ 𝒜 (u/6) * 𝒜 (u/6) :=
    mul_le_mul h6 h6 hpos hE.le
  have hcube : (1 + u/6) * (1 + u/6) * (1 + u/6)
      ≤ 𝒜 (u/6) * 𝒜 (u/6) * 𝒜 (u/6) :=
    mul_le_mul hsq h6 hpos (by positivity)
  have hexp : 𝒜 (u/6) * 𝒜 (u/6) * 𝒜 (u/6) = 𝒜 (u/2) := by
    rw [← 𝒰, ← 𝒰]; ring_nf
  rw [← hexp]
  nlinarith [hcube, hu]
private lemma norm_Gamma_mid_at (z : ℂ) (h1 : (1:ℝ)/2 ≤ z.re) (h2 : z.re ≤ 3/2)
    (u : ℝ) (hueq : |z.im| = u) :
    ‖𝒝 z‖ ≤ 12 * (5/2 + u) * 𝒜 (-(3/2) * u) := by
  rw [← hueq]; exact norm_Gamma_mid z h1 h2
private lemma Gamma_eq_shift (z : ℂ) (hz : z - 1 ≠ 0) :
    𝒝 z = (z - 1) * 𝒝 (z - 1) := by
  have h := 𝓜 (z - 1) hz
  rwa [sub_add_cancel] at h
set_option maxHeartbeats 1000000 in
theorem norm_Gamma_right (z : ℂ) (h1 : (1:ℝ)/2 ≤ z.re) (h2 : z.re ≤ 3) :
    ‖𝒝 z‖ ≤ 2592 * 𝒜 (-|z.im|) := by
  set u : ℝ := |z.im| with hu
  have hu0 : (0:ℝ) ≤ u := abs_nonneg _
  have hu2 : (0:ℝ) ≤ u ^ 2 := sq_nonneg u
  have hu3 : (0:ℝ) ≤ u ^ 3 := by positivity
  have hE0 : (0:ℝ) < 𝒜 (-(3/2) * u) := 𝒤 _
  set P : ℝ := 12 * (2 + u) * (1 + u) * (5/2 + u) with hPdef
  have hP0 : (0:ℝ) ≤ P := by rw [hPdef]; positivity
  have hmain : ‖𝒝 z‖ ≤ P * 𝒜 (-(3/2) * u) := by
    rcases le_or_gt z.re (3/2 : ℝ) with hA | hA
    · have h := norm_Gamma_mid_at z h1 hA u rfl
      have hfac : 12 * (5/2 + u) ≤ P := by rw [hPdef]; nlinarith [hu0, hu2, hu3]
      calc ‖𝒝 z‖ ≤ 12 * (5/2 + u) * 𝒜 (-(3/2) * u) := h
        _ ≤ P * 𝒜 (-(3/2) * u) := mul_le_mul_of_nonneg_right hfac hE0.le
    rcases le_or_gt z.re (5/2 : ℝ) with hB | hB
    ·
      have hre1 : (z - 1).re = z.re - 1 := by simp [𝒦]
      have him1 : (z - 1).im = z.im := by simp [𝓏]
      have hne : z - 1 ≠ 0 := by
        intro h
        rw [h] at hre1
        simp at hre1
        linarith
      have hb := norm_Gamma_mid_at (z - 1) (by rw [hre1]; linarith) (by rw [hre1]; linarith)
        u (by rw [him1, hu])
      have hnz : ‖z - 1‖ ≤ 3/2 + u := by
        refine (𝒶 _).trans ?_
        have hr : |(z - 1).re| ≤ 3/2 := by rw [hre1, abs_le]; constructor <;> linarith
        have hi : |(z - 1).im| = u := by rw [him1, hu]
        linarith
      have hfac : (3/2 + u) * (12 * (5/2 + u)) ≤ P := by rw [hPdef]; nlinarith [hu0, hu2, hu3]
      calc ‖𝒝 z‖ = ‖z - 1‖ * ‖𝒝 (z - 1)‖ := by
            rw [← norm_mul, ← Gamma_eq_shift z hne]
        _ ≤ (3/2 + u) * (12 * (5/2 + u) * 𝒜 (-(3/2) * u)) := by
            refine mul_le_mul hnz hb (norm_nonneg _) (by linarith)
        _ = ((3/2 + u) * (12 * (5/2 + u))) * 𝒜 (-(3/2) * u) := by ring
        _ ≤ P * 𝒜 (-(3/2) * u) := mul_le_mul_of_nonneg_right hfac hE0.le
    ·
      have hre1 : (z - 1).re = z.re - 1 := by simp [𝒦]
      have him1 : (z - 1).im = z.im := by simp [𝓏]
      have hre2 : (z - 1 - 1).re = z.re - 2 := by simp [𝒦]; ring
      have him2 : (z - 1 - 1).im = z.im := by simp [𝓏]
      have hne1 : z - 1 ≠ 0 := by
        intro h; rw [h] at hre1; simp at hre1; linarith
      have hne2 : (z - 1) - 1 ≠ 0 := by
        intro h; rw [h] at hre2; simp at hre2; linarith
      have hb := norm_Gamma_mid_at (z - 1 - 1) (by rw [hre2]; linarith)
        (by rw [hre2]; linarith) u (by rw [him2, hu])
      have hn1 : ‖z - 1‖ ≤ 2 + u := by
        refine (𝒶 _).trans ?_
        have hr : |(z - 1).re| ≤ 2 := by rw [hre1, abs_le]; constructor <;> linarith
        have hi : |(z - 1).im| = u := by rw [him1, hu]
        linarith
      have hn2 : ‖z - 1 - 1‖ ≤ 1 + u := by
        refine (𝒶 _).trans ?_
        have hr : |(z - 1 - 1).re| ≤ 1 := by rw [hre2, abs_le]; constructor <;> linarith
        have hi : |(z - 1 - 1).im| = u := by rw [him2, hu]
        linarith
      have hfac : (2 + u) * ((1 + u) * (12 * (5/2 + u))) ≤ P := by rw [hPdef]; nlinarith [hu0, hu2, hu3]
      have hstep : ‖𝒝 (z - 1)‖
          ≤ (1 + u) * (12 * (5/2 + u) * 𝒜 (-(3/2) * u)) := by
        calc ‖𝒝 (z - 1)‖ = ‖z - 1 - 1‖ * ‖𝒝 (z - 1 - 1)‖ := by
              rw [← norm_mul, ← Gamma_eq_shift (z - 1) hne2]
          _ ≤ (1 + u) * (12 * (5/2 + u) * 𝒜 (-(3/2) * u)) :=
              mul_le_mul hn2 hb (norm_nonneg _) (by linarith)
      calc ‖𝒝 z‖ = ‖z - 1‖ * ‖𝒝 (z - 1)‖ := by
            rw [← norm_mul, ← Gamma_eq_shift z hne1]
        _ ≤ (2 + u) * ((1 + u) * (12 * (5/2 + u) * 𝒜 (-(3/2) * u))) := by
            refine mul_le_mul hn1 hstep (norm_nonneg _) (by linarith)
        _ = ((2 + u) * ((1 + u) * (12 * (5/2 + u)))) * 𝒜 (-(3/2) * u) := by ring
        _ ≤ P * 𝒜 (-(3/2) * u) := mul_le_mul_of_nonneg_right hfac hE0.le
  have hEh : (0:ℝ) < 𝒜 (u/2) := 𝒤 _
  have hEn : (0:ℝ) < 𝒜 (-(u/2)) := 𝒤 _
  have heq : 𝒜 (-(u/2)) * 𝒜 (u/2) = 1 := by
    rw [← 𝒰]; simp
  have hPabs : P * 𝒜 (-(u/2)) ≤ 2592 := by
    have hpoly : P ≤ 2592 * 𝒜 (u/2) := by rw [hPdef]; exact poly_le_exp_half u hu0
    nlinarith [hpoly, hEn, heq]
  have hsplit : 𝒜 (-(3/2) * u) = 𝒜 (-(u/2)) * 𝒜 (-u) := by
    rw [← 𝒰]; ring_nf
  calc ‖𝒝 z‖ ≤ P * 𝒜 (-(3/2) * u) := hmain
    _ = (P * 𝒜 (-(u/2))) * 𝒜 (-u) := by rw [hsplit]; ring
    _ ≤ 2592 * 𝒜 (-u) := mul_le_mul_of_nonneg_right hPabs (𝒤 _).le
lemma CGamma_def : CGamma = 5184 := rfl
lemma CGamma_pos : 0 < CGamma := by rw [CGamma_def]; norm_num
private lemma inv_mul_le_two_mul_add_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : 1 ≤ a + b) : (a * b)⁻¹ ≤ 2 * (a⁻¹ + b⁻¹) := by
  have hai : (0:ℝ) < a⁻¹ := by positivity
  have hbi : (0:ℝ) < b⁻¹ := by positivity
  rw [mul_inv]
  rcases le_or_gt (1/2 : ℝ) a with h | h
  · have h2 : a⁻¹ ≤ 2 := by
      have hc : a⁻¹ * a = 1 := inv_mul_cancel₀ ha.ne'
      nlinarith
    nlinarith
  · have hb2 : (1:ℝ)/2 ≤ b := by linarith
    have h2 : b⁻¹ ≤ 2 := by
      have hc : b⁻¹ * b = 1 := inv_mul_cancel₀ hb.ne'
      nlinarith
    nlinarith
private lemma Gamma_zero' : 𝒝 0 = 0 := by simp
private lemma Gamma_neg_one' : 𝒝 (-1) = 0 := by
  have h := ķ 1
  norm_num at h
  exact h
set_option maxHeartbeats 1000000 in
theorem norm_Gamma_strip (z : ℂ) (h1 : -(101/100 : ℝ) ≤ z.re) (h2 : z.re ≤ 3) :
    ‖𝒝 z‖ ≤ CGamma * (‖z‖⁻¹ + ‖z + 1‖⁻¹ + 1) * 𝒜 (-|z.im|) := by
  rw [CGamma_def]
  have hia : (0:ℝ) ≤ ‖z‖⁻¹ := by positivity
  have hib : (0:ℝ) ≤ ‖z + 1‖⁻¹ := by positivity
  have hexp0 : (0:ℝ) < 𝒜 (-|z.im|) := 𝒤 _
  rcases le_or_gt (1/2 : ℝ) z.re with hR | hL
  · calc ‖𝒝 z‖ ≤ 2592 * 𝒜 (-|z.im|) := norm_Gamma_right z hR h2
      _ ≤ 5184 * (‖z‖⁻¹ + ‖z + 1‖⁻¹ + 1) * 𝒜 (-|z.im|) := by
          have hc : (2592:ℝ) ≤ 5184 * (‖z‖⁻¹ + ‖z + 1‖⁻¹ + 1) := by linarith
          exact mul_le_mul_of_nonneg_right hc hexp0.le
  · by_cases hz0 : z = 0
    · rw [hz0, Gamma_zero', norm_zero]
      positivity
    by_cases hz1 : z = -1
    · rw [hz1, Gamma_neg_one', norm_zero]
      positivity
    have hz1ne : z + 1 ≠ 0 := fun h => hz1 (by linear_combination h)
    have hnz : (0:ℝ) < ‖z‖ := norm_pos_iff.mpr hz0
    have hnz1 : (0:ℝ) < ‖z + 1‖ := norm_pos_iff.mpr hz1ne
    have hstep1 : 𝒝 (z + 1) = z * 𝒝 z := 𝓜 z hz0
    have hstep2 : 𝒝 (z + 2) = (z + 1) * 𝒝 (z + 1) := by
      have h := 𝓜 (z + 1) hz1ne
      rw [show z + 1 + 1 = z + 2 from by ring] at h
      exact h
    have hprod : 𝒝 (z + 2) = (z + 1) * z * 𝒝 z := by
      rw [hstep2, hstep1]; ring
    have hre2 : (z + 2).re = z.re + 2 := by simp [𝓡]
    have him2 : (z + 2).im = z.im := by simp [𝓫]
    have hb := norm_Gamma_right (z + 2) (by rw [hre2]; linarith) (by rw [hre2]; linarith)
    rw [him2] at hb
    have hG : ‖𝒝 z‖ * (‖z‖ * ‖z + 1‖) ≤ 2592 * 𝒜 (-|z.im|) := by
      calc ‖𝒝 z‖ * (‖z‖ * ‖z + 1‖)
          = ‖(z + 1) * z * 𝒝 z‖ := by
            rw [norm_mul, norm_mul]; ring
        _ = ‖𝒝 (z + 2)‖ := by rw [hprod]
        _ ≤ 2592 * 𝒜 (-|z.im|) := hb
    have hsum : (1:ℝ) ≤ ‖z‖ + ‖z + 1‖ := by
      have h := norm_sub_le (z + 1) z
      rw [show z + 1 - z = (1:ℂ) from by ring, norm_one] at h
      linarith
    have hkey := inv_mul_le_two_mul_add_inv hnz hnz1 hsum
    have hA0 : (0:ℝ) < ‖z‖ * ‖z + 1‖ := by positivity
    calc ‖𝒝 z‖
        = (‖𝒝 z‖ * (‖z‖ * ‖z + 1‖)) * (‖z‖ * ‖z + 1‖)⁻¹ := by
          field_simp
      _ ≤ (2592 * 𝒜 (-|z.im|)) * (‖z‖ * ‖z + 1‖)⁻¹ :=
          mul_le_mul_of_nonneg_right hG (by positivity)
      _ ≤ (2592 * 𝒜 (-|z.im|)) * (2 * (‖z‖⁻¹ + ‖z + 1‖⁻¹)) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ ≤ 5184 * (‖z‖⁻¹ + ‖z + 1‖⁻¹ + 1) * 𝒜 (-|z.im|) := by
          nlinarith [hexp0.le, hia, hib]
theorem norm_Gamma_le_of_dist (z : ℂ) (h1 : -(101/100 : ℝ) ≤ z.re) (h2 : z.re ≤ 3)
    (h3 : 1/100 ≤ ‖z‖) (h4 : 1/100 ≤ ‖z + 1‖) :
    ‖𝒝 z‖ ≤ 201 * CGamma * 𝒜 (-|z.im|) := by
  have hnz : (0:ℝ) < ‖z‖ := by linarith
  have hnz1 : (0:ℝ) < ‖z + 1‖ := by linarith
  have hia : ‖z‖⁻¹ ≤ 100 := by
    have hc : ‖z‖⁻¹ * ‖z‖ = 1 := inv_mul_cancel₀ hnz.ne'
    have : (0:ℝ) < ‖z‖⁻¹ := by positivity
    nlinarith
  have hib : ‖z + 1‖⁻¹ ≤ 100 := by
    have hc : ‖z + 1‖⁻¹ * ‖z + 1‖ = 1 := inv_mul_cancel₀ hnz1.ne'
    have : (0:ℝ) < ‖z + 1‖⁻¹ := by positivity
    nlinarith
  have hexp0 : (0:ℝ) < 𝒜 (-|z.im|) := 𝒤 _
  refine (norm_Gamma_strip z h1 h2).trans ?_
  have hc : CGamma * (‖z‖⁻¹ + ‖z + 1‖⁻¹ + 1) ≤ 201 * CGamma := by
    have := CGamma_pos
    nlinarith
  exact mul_le_mul_of_nonneg_right hc hexp0.le
open MeasureTheory in
private lemma integrable_exp_neg_abs_half :
    Integrable (fun u : ℝ => 𝒜 (-(1/2) * |u|)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0:ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic (a := 1/2) (by norm_num) 0).congr_fun ?_ measurableSet_Iic
    intro x hx
    simp only [Set.mem_Iic] at hx
    show 𝒜 (1/2 * x) = 𝒜 (-(1/2) * |x|)
    rw [abs_of_nonpos hx]
    congr 1
    ring
  · refine (integrableOn_exp_mul_Ioi (a := -(1/2)) (by norm_num) 0).congr_fun ?_
      measurableSet_Ioi
    intro x hx
    simp only [Set.mem_Ioi] at hx
    show 𝒜 (-(1/2) * x) = 𝒜 (-(1/2) * |x|)
    rw [abs_of_pos hx]
private lemma weight_le (t : ℝ) (ht : 0 ≤ t) :
    (1 + t) ^ 2 * 𝒜 (-t) ≤ 8 * 𝒜 (-(1/2) * t) := by
  have h6 : (1:ℝ) + t/6 ≤ 𝒜 (t/6) := by linarith [𝓀 (t/6)]
  have hpos : (0:ℝ) ≤ 1 + t/6 := by linarith
  have hE : (0:ℝ) < 𝒜 (t/6) := 𝒤 _
  have hsq : (1 + t/6) * (1 + t/6) ≤ 𝒜 (t/6) * 𝒜 (t/6) :=
    mul_le_mul h6 h6 hpos hE.le
  have hcube : (1 + t/6) * (1 + t/6) * (1 + t/6)
      ≤ 𝒜 (t/6) * 𝒜 (t/6) * 𝒜 (t/6) :=
    mul_le_mul hsq h6 hpos (by positivity)
  have hexp : 𝒜 (t/6) * 𝒜 (t/6) * 𝒜 (t/6) = 𝒜 (t/2) := by
    rw [← 𝒰, ← 𝒰]; ring_nf
  have hkey : (1 + t) ^ 2 ≤ 8 * 𝒜 (t/2) := by
    rw [← hexp]
    nlinarith [hcube, ht, mul_nonneg ht (sq_nonneg (t - 4.5))]
  have hsplit : 𝒜 (-t) = 𝒜 (-(1/2) * t) * 𝒜 (-(t/2)) := by
    rw [← 𝒰]; ring_nf
  have hinv : 𝒜 (t/2) * 𝒜 (-(t/2)) = 1 := by
    rw [← 𝒰]; simp
  have hEn : (0:ℝ) < 𝒜 (-(t/2)) := 𝒤 _
  calc (1 + t) ^ 2 * 𝒜 (-t)
      = ((1 + t) ^ 2 * 𝒜 (-(t/2))) * 𝒜 (-(1/2) * t) := by rw [hsplit]; ring
    _ ≤ 8 * 𝒜 (-(1/2) * t) := by
        have h8 : (1 + t) ^ 2 * 𝒜 (-(t/2)) ≤ 8 := by nlinarith [hkey, hEn, hinv]
        exact mul_le_mul_of_nonneg_right h8 (𝒤 _).le
private lemma line_ne_neg_nat {x₀ : ℝ} (h1 : -(101/100 : ℝ) ≤ x₀)
    (h3 : 1/100 ≤ |x₀|) (h4 : 1/100 ≤ |x₀ + 1|) (u : ℝ) (m : ℕ) :
    ((x₀ : ℂ) + (u : ℂ) * 𝒠) ≠ -(m : ℂ) := by
  intro hm
  have hre : x₀ = -(m : ℝ) := by
    have := congrArg 𝓇 hm
    simpa using this
  match m with
  | 0 => rw [show ((0:ℕ):ℝ) = 0 from by norm_num] at hre; rw [hre] at h3; norm_num at h3
  | 1 => rw [show ((1:ℕ):ℝ) = 1 from by norm_num] at hre; rw [hre] at h4; norm_num at h4
  | (n+2) =>
    have hn : (0:ℝ) ≤ (n : ℝ) := 𝒳 n
    have : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
    rw [this] at hre
    linarith
open MeasureTheory in
private lemma continuous_Gamma_line {x₀ : ℝ} (h1 : -(101/100 : ℝ) ≤ x₀)
    (h3 : 1/100 ≤ |x₀|) (h4 : 1/100 ≤ |x₀ + 1|) :
    Continuous (fun u : ℝ => 𝒝 ((x₀ : ℂ) + (u : ℂ) * 𝒠)) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have hinner : Continuous (fun u : ℝ => ((x₀ : ℂ) + (u : ℂ) * 𝒠)) := by fun_prop
  have hΓ : ContinuousAt 𝒝 ((x₀ : ℂ) + (u : ℂ) * 𝒠) :=
    (𝓐 _ (line_ne_neg_nat h1 h3 h4 u)).continuousAt
  exact ContinuousAt.comp (f := fun u : ℝ => ((x₀ : ℂ) + (u : ℂ) * 𝒠)) hΓ
    hinner.continuousAt
private lemma line_ptwise {x₀ : ℝ} (h1 : -(101/100 : ℝ) ≤ x₀) (h2 : x₀ ≤ 3)
    (h3 : 1/100 ≤ |x₀|) (h4 : 1/100 ≤ |x₀ + 1|) (u : ℝ) :
    ‖𝒝 ((x₀ : ℂ) + (u : ℂ) * 𝒠)‖ * (1 + |u|) ^ 2
      ≤ (8 * (201 * CGamma)) * 𝒜 (-(1/2) * |u|) := by
  have hCpos := CGamma_pos
  have hzre : ((x₀ : ℂ) + (u : ℂ) * 𝒠).re = x₀ := by simp
  have hzim : ((x₀ : ℂ) + (u : ℂ) * 𝒠).im = u := by simp
  have hnz : 1/100 ≤ ‖(x₀ : ℂ) + (u : ℂ) * 𝒠‖ := by
    have h := 𝓌 ((x₀ : ℂ) + (u : ℂ) * 𝒠)
    rw [hzre] at h; linarith
  have hz1re : ((x₀ : ℂ) + (u : ℂ) * 𝒠 + 1).re = x₀ + 1 := by
    rw [𝓡, hzre]; simp
  have hnz1 : 1/100 ≤ ‖(x₀ : ℂ) + (u : ℂ) * 𝒠 + 1‖ := by
    have h := 𝓌 ((x₀ : ℂ) + (u : ℂ) * 𝒠 + 1)
    rw [hz1re] at h; linarith
  have hg := norm_Gamma_le_of_dist ((x₀ : ℂ) + (u : ℂ) * 𝒠)
    (by rw [hzre]; linarith) (by rw [hzre]; linarith) hnz hnz1
  rw [hzim] at hg
  have hw := weight_le |u| (abs_nonneg u)
  have hK0 : (0:ℝ) ≤ 201 * CGamma := by linarith
  calc ‖𝒝 ((x₀ : ℂ) + (u : ℂ) * 𝒠)‖ * (1 + |u|) ^ 2
      ≤ (201 * CGamma * 𝒜 (-|u|)) * (1 + |u|) ^ 2 :=
        mul_le_mul_of_nonneg_right hg (by positivity)
    _ = (201 * CGamma) * ((1 + |u|) ^ 2 * 𝒜 (-|u|)) := by ring
    _ ≤ (201 * CGamma) * (8 * 𝒜 (-(1/2) * |u|)) :=
        mul_le_mul_of_nonneg_left hw hK0
    _ = (8 * (201 * CGamma)) * 𝒜 (-(1/2) * |u|) := by ring
open MeasureTheory in
theorem integrable_norm_Gamma_line {x₀ : ℝ} (h1 : -(101/100 : ℝ) ≤ x₀) (h2 : x₀ ≤ 3)
    (h3 : 1/100 ≤ |x₀|) (h4 : 1/100 ≤ |x₀ + 1|) :
    Integrable (fun u : ℝ =>
      ‖𝒝 ((x₀ : ℂ) + (u : ℂ) * 𝒠)‖ * (1 + |u|) ^ 2) := by
  have hcont : Continuous (fun u : ℝ =>
      ‖𝒝 ((x₀ : ℂ) + (u : ℂ) * 𝒠)‖ * (1 + |u|) ^ 2) :=
    ((continuous_Gamma_line h1 h3 h4).norm).mul (by fun_prop)
  refine Integrable.mono' (g := fun u : ℝ => (8 * (201 * CGamma)) * 𝒜 (-(1/2) * |u|))
    (integrable_exp_neg_abs_half.const_mul _) hcont.aestronglyMeasurable ?_
  refine 𝒸 fun u => ?_
  rw [𝒯, abs_of_nonneg (by positivity)]
  exact line_ptwise h1 h2 h3 h4 u
end GammaStrip
end Carmichael
end
section
namespace Carmichael
open Complex Set intervalIntegral
open scoped Real Topology Interval
section Helpers
lemma re_coord (x t : ℝ) : ((x : ℂ) + t * I).re = x := by simp
lemma im_coord (x t : ℝ) : ((x : ℂ) + t * I).im = t := by simp
end Helpers
section RectInt
noncomputable def rectInt (f : ℂ → ℂ) (z w : ℂ) : ℂ :=
  (∫ x : ℝ in z.re..w.re, f (x + z.im * I)) - (∫ x : ℝ in z.re..w.re, f (x + w.im * I)) +
    I • (∫ y : ℝ in z.im..w.im, f (w.re + y * I)) -
    I • (∫ y : ℝ in z.im..w.im, f (z.re + y * I))
theorem rectInt_eq_zero {f : ℂ → ℂ} {z w : ℂ} (s : Set ℂ) (hs : s.Countable)
    (Hc : ContinuousOn f ([[z.re, w.re]] ×ℂ [[z.im, w.im]]))
    (Hd : ∀ x ∈ (Set.Ioo (min z.re w.re) (max z.re w.re) ×ℂ
        Set.Ioo (min z.im w.im) (max z.im w.im)) \ s,
      DifferentiableAt ℂ f x) :
    rectInt f z w = 0 := Ī f z w s hs Hc Hd
def rectFrame (z w : ℂ) : Set ℂ :=
  {s | (s.re ∈ [[z.re, w.re]] ∧ (s.im = z.im ∨ s.im = w.im)) ∨
       (s.im ∈ [[z.im, w.im]] ∧ (s.re = z.re ∨ s.re = w.re))}
lemma mem_rectFrame_horiz {z w : ℂ} {x t : ℝ} (hx : x ∈ [[z.re, w.re]])
    (ht : t = z.im ∨ t = w.im) : ((x : ℂ) + t * I) ∈ rectFrame z w := by
  left
  refine ⟨?_, ?_⟩
  · rwa [re_coord]
  · rw [im_coord]; exact ht
lemma mem_rectFrame_vert {z w : ℂ} {x t : ℝ} (ht : t ∈ [[z.im, w.im]])
    (hx : x = z.re ∨ x = w.re) : ((x : ℂ) + t * I) ∈ rectFrame z w := by
  right
  refine ⟨?_, ?_⟩
  · rwa [im_coord]
  · rw [re_coord]; exact hx
lemma rectFrame_subset (z w : ℂ) :
    rectFrame z w ⊆ [[z.re, w.re]] ×ℂ [[z.im, w.im]] := by
  rintro s hs
  rw [𝓢]
  rcases hs with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact ⟨h1, h2 ▸ left_mem_uIcc⟩
  · exact ⟨h1, h2 ▸ right_mem_uIcc⟩
  · exact ⟨h2 ▸ left_mem_uIcc, h1⟩
  · exact ⟨h2 ▸ right_mem_uIcc, h1⟩
lemma continuousOn_horiz {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectFrame z w))
    {t : ℝ} (ht : t = z.im ∨ t = w.im) :
    ContinuousOn (fun x : ℝ => f ((x : ℂ) + t * I)) [[z.re, w.re]] := by
  apply hf.comp ((𝓋.add continuous_const).continuousOn)
  intro x hx
  exact mem_rectFrame_horiz hx ht
lemma continuousOn_vert {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectFrame z w))
    {x : ℝ} (hx : x = z.re ∨ x = w.re) :
    ContinuousOn (fun t : ℝ => f ((x : ℂ) + t * I)) [[z.im, w.im]] := by
  apply hf.comp
  · exact (continuous_const.add ((𝓋.mul continuous_const))).continuousOn
  · intro t ht
    exact mem_rectFrame_vert ht hx
lemma intervalIntegrable_horiz {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectFrame z w))
    {t : ℝ} (ht : t = z.im ∨ t = w.im) :
    IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + t * I)) 𝓬 z.re w.re :=
  (continuousOn_horiz hf ht).intervalIntegrable
lemma intervalIntegrable_vert {f : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectFrame z w))
    {x : ℝ} (hx : x = z.re ∨ x = w.re) :
    IntervalIntegrable (fun t : ℝ => f ((x : ℂ) + t * I)) 𝓬 z.im w.im :=
  (continuousOn_vert hf hx).intervalIntegrable
theorem rectInt_congr {f g : ℂ → ℂ} {z w : ℂ} (h : ∀ s ∈ rectFrame z w, f s = g s) :
    rectInt f z w = rectInt g z w := by
  unfold rectInt
  rw [intervalIntegral.integral_congr (g := fun x : ℝ => g ((x : ℂ) + z.im * I))
      (fun x hx => h _ (mem_rectFrame_horiz hx (Or.inl rfl))),
    intervalIntegral.integral_congr (g := fun x : ℝ => g ((x : ℂ) + w.im * I))
      (fun x hx => h _ (mem_rectFrame_horiz hx (Or.inr rfl))),
    intervalIntegral.integral_congr (g := fun y : ℝ => g ((w.re : ℂ) + y * I))
      (fun y hy => h _ (mem_rectFrame_vert hy (Or.inr rfl))),
    intervalIntegral.integral_congr (g := fun y : ℝ => g ((z.re : ℂ) + y * I))
      (fun y hy => h _ (mem_rectFrame_vert hy (Or.inl rfl)))]
theorem rectInt_const_mul (c : ℂ) (f : ℂ → ℂ) (z w : ℂ) :
    rectInt (fun s => c * f s) z w = c * rectInt f z w := by
  unfold rectInt
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring
theorem rectInt_add {f g : ℂ → ℂ} {z w : ℂ} (hf : ContinuousOn f (rectFrame z w))
    (hg : ContinuousOn g (rectFrame z w)) :
    rectInt (fun s => f s + g s) z w = rectInt f z w + rectInt g z w := by
  unfold rectInt
  rw [intervalIntegral.integral_add (intervalIntegrable_horiz hf (Or.inl rfl))
      (intervalIntegrable_horiz hg (Or.inl rfl)),
    intervalIntegral.integral_add (intervalIntegrable_horiz hf (Or.inr rfl))
      (intervalIntegrable_horiz hg (Or.inr rfl)),
    intervalIntegral.integral_add (intervalIntegrable_vert hf (Or.inr rfl))
      (intervalIntegrable_vert hg (Or.inr rfl)),
    intervalIntegral.integral_add (intervalIntegrable_vert hf (Or.inl rfl))
      (intervalIntegrable_vert hg (Or.inl rfl))]
  simp only [smul_eq_mul]
  ring
end RectInt
section Winding
lemma log_sub_log_neg_of_im_pos {v : ℂ} (hv : 0 < v.im) :
    𝒷 v - 𝒷 (-v) = π * I := by
  apply 𝓷
  · rw [𝒦, 𝔲, 𝔲, norm_neg, sub_self]
    simp [𝓖]
  · rw [𝓏, 𝔳, 𝔳, ĳ hv]
    simp [𝓰]
lemma log_neg_sub_log_of_im_neg {v : ℂ} (hv : v.im < 0) :
    𝒷 (-v) - 𝒷 v = π * I := by
  apply 𝓷
  · rw [𝒦, 𝔲, 𝔲, norm_neg, sub_self]
    simp [𝓖]
  · rw [𝓏, 𝔳, 𝔳, Ĵ hv]
    simp [𝓰]
lemma integral_horiz_inv {p : ℂ} {t : ℝ} (ht : t ≠ p.im) (a b : ℝ) :
    (∫ x : ℝ in a..b, ((x : ℂ) + t * I - p)⁻¹) = 𝒷 ((b : ℂ) + t * I - p) - 𝒷 ((a : ℂ) + t * I - p) := by
  have him : ∀ x : ℝ, ((x : ℂ) + t * I - p).im ≠ 0 := by
    intro x
    rw [𝓏, im_coord]
    exact sub_ne_zero.mpr ht
  have hne : ∀ x : ℝ, ((x : ℂ) + t * I - p) ≠ 0 := fun x h => him x (by rw [h]; rfl)
  have hderiv : ∀ x ∈ [[a, b]],
      HasDerivAt (fun x : ℝ => 𝒷 ((x : ℂ) + t * I - p))
        (((x : ℂ) + t * I - p)⁻¹) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℂ => s + (t * I - p)) 1 (x : ℂ) :=
      (hasDerivAt_id _).add_const _
    have h2 : ((x : ℂ) + (t * I - p)) ∈ 𝔾 := by
      rw [𝔢]
      right
      have := him x
      rwa [sub_eq_add_neg, add_assoc, ← sub_eq_add_neg (t * I : ℂ) p] at this
    have h3 := (h1.clog h2).comp_ofReal (z := x)
    have h4 : (fun y : ℝ => 𝒷 ((y : ℂ) + (t * I - p))) =
        fun y : ℝ => 𝒷 ((y : ℂ) + t * I - p) := by
      funext y
      rw [add_sub_assoc]
    rw [h4] at h3
    simpa [one_div, add_sub_assoc] using h3
  have hcont : Continuous fun x : ℝ => ((x : ℂ) + t * I - p)⁻¹ := by
    apply Continuous.inv₀
    · exact (𝓋.add continuous_const).sub continuous_const
    · exact hne
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
lemma integral_vert_inv_right {p : ℂ} {x : ℝ} (hx : p.re < x) (t₁ t₂ : ℝ) :
    (∫ y : ℝ in t₁..t₂, I * ((x : ℂ) + y * I - p)⁻¹) = 𝒷 ((x : ℂ) + t₂ * I - p) - 𝒷 ((x : ℂ) + t₁ * I - p) := by
  have hre : ∀ y : ℝ, ((x : ℂ) + y * I - p).re = x - p.re := by
    intro y
    rw [𝒦, re_coord]
  have hne : ∀ y : ℝ, ((x : ℂ) + y * I - p) ≠ 0 := by
    intro y h
    have := hre y
    rw [h] at this
    simp at this
    linarith
  have hderiv : ∀ y ∈ [[t₁, t₂]],
      HasDerivAt (fun y : ℝ => 𝒷 ((x : ℂ) + y * I - p))
        (I * ((x : ℂ) + y * I - p)⁻¹) y := by
    intro y _
    have h1 : HasDerivAt (fun s : ℂ => (x : ℂ) + s * I - p) I (y : ℂ) := by
      simpa using (((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ)).sub_const p
    have h2 : ((x : ℂ) + (y : ℂ) * I - p) ∈ 𝔾 := by
      rw [𝔢]
      left
      rw [hre y]
      linarith
    have h3 := (h1.clog h2).comp_ofReal (z := y)
    simpa [div_eq_mul_inv] using h3
  have hcont : Continuous fun y : ℝ => I * ((x : ℂ) + y * I - p)⁻¹ := by
    apply continuous_const.mul
    apply Continuous.inv₀
    · exact (continuous_const.add (𝓋.mul continuous_const)).sub
        continuous_const
    · exact hne
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
lemma integral_vert_inv_left {p : ℂ} {x : ℝ} (hx : x < p.re) (t₁ t₂ : ℝ) :
    (∫ y : ℝ in t₁..t₂, I * ((x : ℂ) + y * I - p)⁻¹) = 𝒷 (p - ((x : ℂ) + t₂ * I)) - 𝒷 (p - ((x : ℂ) + t₁ * I)) := by
  have hre : ∀ y : ℝ, (p - ((x : ℂ) + y * I)).re = p.re - x := by
    intro y
    rw [𝒦, re_coord]
  have hne : ∀ y : ℝ, (p - ((x : ℂ) + y * I)) ≠ 0 := by
    intro y h
    have := hre y
    rw [h] at this
    simp at this
    linarith
  have hint : ∀ y : ℝ, I * ((x : ℂ) + y * I - p)⁻¹ = -I / (p - ((x : ℂ) + y * I)) := by
    intro y
    have h1 : ((x : ℂ) + y * I - p) = -(p - ((x : ℂ) + y * I)) := by ring
    rw [h1, inv_neg, div_eq_mul_inv]
    ring
  have hderiv : ∀ y ∈ [[t₁, t₂]],
      HasDerivAt (fun y : ℝ => 𝒷 (p - ((x : ℂ) + y * I)))
        (-I / (p - ((x : ℂ) + y * I))) y := by
    intro y _
    have h1 : HasDerivAt (fun s : ℂ => p - ((x : ℂ) + s * I)) (-I) (y : ℂ) := by
      simpa using (((hasDerivAt_id (y : ℂ)).mul_const I).const_add (x : ℂ)).const_sub p
    have h2 : (p - ((x : ℂ) + (y : ℂ) * I)) ∈ 𝔾 := by
      rw [𝔢]
      left
      rw [hre y]
      linarith
    exact (h1.clog h2).comp_ofReal (z := y)
  have hcont : Continuous fun y : ℝ => -I / (p - ((x : ℂ) + y * I)) := by
    apply continuous_const.div
    · exact continuous_const.sub
        (continuous_const.add (𝓋.mul continuous_const))
    · exact hne
  rw [intervalIntegral.integral_congr (g := fun y : ℝ => -I / (p - ((x : ℂ) + y * I)))
    (fun y _ => hint y)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)
theorem rectInt_inv_sub_pole {z w p : ℂ} (h1 : z.re < p.re) (h2 : p.re < w.re)
    (h3 : z.im < p.im) (h4 : p.im < w.im) :
    rectInt (fun s => (s - p)⁻¹) z w = 2 * π * I := by
  unfold rectInt
  rw [show (∫ x : ℝ in z.re..w.re, ((x : ℂ) + z.im * I - p)⁻¹) = 𝒷 ((w.re : ℂ) + z.im * I - p) - 𝒷 ((z.re : ℂ) + z.im * I - p) from
    integral_horiz_inv h3.ne z.re w.re,
    show (∫ x : ℝ in z.re..w.re, ((x : ℂ) + w.im * I - p)⁻¹) = 𝒷 ((w.re : ℂ) + w.im * I - p) - 𝒷 ((z.re : ℂ) + w.im * I - p) from
    integral_horiz_inv h4.ne' z.re w.re]
  rw [smul_eq_mul, smul_eq_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul,
    integral_vert_inv_right h2 z.im w.im, integral_vert_inv_left h1 z.im w.im]
  have e₂ : p - ((z.re : ℂ) + w.im * I) = -((z.re : ℂ) + w.im * I - p) := by ring
  have e₁ : p - ((z.re : ℂ) + z.im * I) = -((z.re : ℂ) + z.im * I - p) := by ring
  rw [e₁, e₂]
  have hA : 𝒷 ((z.re : ℂ) + w.im * I - p) - 𝒷 (-((z.re : ℂ) + w.im * I - p)) = π * I := by
    apply log_sub_log_neg_of_im_pos
    rw [𝓏, im_coord]
    linarith
  have hB : 𝒷 (-((z.re : ℂ) + z.im * I - p)) - 𝒷 ((z.re : ℂ) + z.im * I - p) = π * I := by
    apply log_neg_sub_log_of_im_neg
    rw [𝓏, im_coord]
    linarith
  linear_combination hA + hB
end Winding
section CauchyFormula
lemma notMem_rectFrame {z w p : ℂ} (h1 : z.re < p.re) (h2 : p.re < w.re)
    (h3 : z.im < p.im) (h4 : p.im < w.im) : p ∉ rectFrame z w := by
  rintro (⟨-, h | h⟩ | ⟨-, h | h⟩)
  · exact absurd h h3.ne'
  · exact absurd h h4.ne
  · exact absurd h h1.ne'
  · exact absurd h h2.ne
end CauchyFormula
section PerronKernel
noncomputable def perronIntegrand (u c t : ℝ) : ℂ :=
  (u : ℂ) ^ ((c : ℂ) + t * I) / ((c : ℂ) + t * I)
noncomputable def perronKernel (u c T : ℝ) : ℂ :=
  (1 / (2 * π) : ℝ) • ∫ t : ℝ in (-T)..T, perronIntegrand u c t
end PerronKernel
end Carmichael
end
section
namespace Carmichael
open Complex Finset Filter Set
open scoped Real Topology
section EulerFactors
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma norm_prod_euler_factors_le {N : ℕ} {s : ℂ} (hσ : 0 ≤ s.re) (c : ℕ → ℂ)
    (hc : ∀ p ∈ N.primeFactors, ‖c p‖ ≤ 1) :
    ‖∏ p ∈ N.primeFactors, (1 - c p * (p : ℂ) ^ (-s))‖ ≤ 2 ^ N.primeFactors.card := by
  rw [norm_prod]
  have hterm : ∀ p ∈ N.primeFactors, ‖1 - c p * (p : ℂ) ^ (-s)‖ ≤ 2 := by
    intro p hp
    have hp2 : 2 ≤ p := (𝒱 hp).two_le
    have hp0 : 0 < p := by omega
    have hcpow : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
      rw [𝓄 hp0, 𝒽]
    have hple : (p : ℝ) ^ (-s.re) ≤ 1 := by
      apply 𝒹
      · exact_mod_cast Nat.one_le_of_lt hp2
      · linarith
    calc ‖1 - c p * (p : ℂ) ^ (-s)‖ ≤ ‖(1 : ℂ)‖ + ‖c p * (p : ℂ) ^ (-s)‖ :=
          norm_sub_le _ _
      _ = 1 + ‖c p‖ * ‖(p : ℂ) ^ (-s)‖ := by rw [norm_one, norm_mul]
      _ ≤ 1 + 1 * 1 := by
          have h1 := hc p hp
          have h2 : ‖c p‖ * ‖(p : ℂ) ^ (-s)‖ ≤ 1 * 1 := by
            apply mul_le_mul h1 _ (norm_nonneg _) zero_le_one
            rw [hcpow]
            exact hple
          linarith
      _ = 2 := by norm_num
  calc ∏ p ∈ N.primeFactors, ‖1 - c p * (p : ℂ) ^ (-s)‖
      ≤ ∏ _p ∈ N.primeFactors, (2 : ℝ) := 𝓼 (fun p _ => norm_nonneg _) hterm
    _ = 2 ^ N.primeFactors.card := Finset.prod_const 2
end EulerFactors
section DivisorBound
end DivisorBound
section Imprimitive
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma LFunction_eq_primitive_mul_prod {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (s : ℂ) :
    have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    DirichletCharacter.LFunction χ s
      = DirichletCharacter.LFunction χ.primitiveCharacter s *
          ∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s)) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hχ' : χ.primitiveCharacter ≠ 1 := by
    intro h
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter, h, DirichletCharacter.changeLevel_one]
  have h := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
    χ.primitiveCharacter (Or.inl hχ') (s := s)
  rwa [χ.changeLevel_primitiveCharacter] at h
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem norm_LFunction_le_convexity_nonprincipal {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s : ℂ} (hσ1 : 1/200 ≤ s.re) (hσ2 : s.re ≤ 2) :
    ‖DirichletCharacter.LFunction χ s‖
      ≤ 100000 * 2 ^ N.primeFactors.card
          * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
          * 𝒞 ((N:ℝ) * (|s.im| + 3)) := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hχ' : χ.primitiveCharacter ≠ 1 := by
    intro h
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter, h, DirichletCharacter.changeLevel_one]
  have hNpos : 0 < N := 𝒲 (NeZero.ne N)
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by exact_mod_cast hNpos
  have habs : (0:ℝ) ≤ |s.im| := abs_nonneg _
  have hdN : (χ.conductor : ℝ) ≤ (N:ℝ) := by
    exact_mod_cast 𝔓 hNpos χ.conductor_dvd_level
  have hd1 : (1:ℝ) ≤ (χ.conductor : ℝ) := by
    have := 𝒲 χ.conductor_ne_zero
    exact_mod_cast this
  have hprim := norm_LFunction_le_convexity' χ.primitiveCharacter_isPrimitive hχ' hσ1 hσ2
  have hmax0 : (0:ℝ) ≤ max ((1 - s.re)/2) 0 := le_max_right _ _
  have hbase2 : (0:ℝ) < (χ.conductor : ℝ) * (|s.im| + 2) := by positivity
  have hbase2' : (χ.conductor : ℝ) * (|s.im| + 2) ≤ (N:ℝ) * (|s.im| + 2) := by
    apply mul_le_mul_of_nonneg_right hdN (by linarith)
  have hDpow : ((χ.conductor : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
      ≤ ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0) := 𝓧 hbase2.le hbase2' hmax0
  have hlog : 𝒞 ((χ.conductor : ℝ) * (|s.im| + 3))
      ≤ 𝒞 ((N:ℝ) * (|s.im| + 3)) := by
    apply 𝓛 (by positivity)
    apply mul_le_mul_of_nonneg_right hdN (by linarith)
  have hlog0 : (0:ℝ) ≤ 𝒞 ((χ.conductor : ℝ) * (|s.im| + 3)) := by
    apply 𝒿
    nlinarith
  have hDpow0 : (0:ℝ) ≤ ((χ.conductor : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0) := 𝒢 hbase2.le _
  have hDpowN0 : (0:ℝ) ≤ ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0) := 𝒢 (by positivity) _
  have hlogN0 : (0:ℝ) ≤ 𝒞 ((N:ℝ) * (|s.im| + 3)) := hlog0.trans hlog
  have hprimN : ‖DirichletCharacter.LFunction χ.primitiveCharacter s‖
      ≤ 100000 * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
          * 𝒞 ((N:ℝ) * (|s.im| + 3)) := by
    calc ‖DirichletCharacter.LFunction χ.primitiveCharacter s‖
        ≤ 100000 * ((χ.conductor : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * 𝒞 ((χ.conductor : ℝ) * (|s.im| + 3)) := hprim
      _ ≤ 100000 * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * 𝒞 ((N:ℝ) * (|s.im| + 3)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hDpow (by norm_num)
          · exact hlog
          · exact hlog0
          · positivity
  have hprod : ‖∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))‖
      ≤ 2 ^ N.primeFactors.card := by
    apply norm_prod_euler_factors_le (by linarith : (0:ℝ) ≤ s.re)
    intro p _
    exact χ.primitiveCharacter.norm_le_one _
  rw [LFunction_eq_primitive_mul_prod hχ s, norm_mul]
  calc ‖DirichletCharacter.LFunction χ.primitiveCharacter s‖ *
      ‖∏ p ∈ N.primeFactors, (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))‖
      ≤ (100000 * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
          * 𝒞 ((N:ℝ) * (|s.im| + 3))) * 2 ^ N.primeFactors.card := by
        apply mul_le_mul hprimN hprod (norm_nonneg _) (by positivity)
    _ = 100000 * 2 ^ N.primeFactors.card
          * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
          * 𝒞 ((N:ℝ) * (|s.im| + 3)) := by ring
end Imprimitive
section ZetaRep
open MeasureTheory intervalIntegral
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private noncomputable def saw (t : ℝ) : ℝ := 𝔮 t - 1/2
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private noncomputable def qpoly (y : ℝ) : ℝ := (y^2 - y)/2
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private noncomputable def sawInt (t : ℝ) : ℝ := qpoly (𝔮 t)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma abs_saw_le (t : ℝ) : |saw t| ≤ 1/2 := by
  have h1 := 𝖜 t
  have h2 := 𝖝 t
  rw [saw, abs_le]
  constructor <;> nlinarith
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma abs_sawInt_le (t : ℝ) : |sawInt t| ≤ 1/8 := by
  have h1 := 𝖜 t
  have h2 := 𝖝 t
  rw [sawInt, qpoly, abs_le]
  constructor <;> nlinarith [sq_nonneg (𝔮 t - 1/2)]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma sawInt_intCast (n : ℤ) : sawInt (n : ℝ) = 0 := by
  rw [sawInt, Int.fract_intCast, qpoly]
  norm_num
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma continuous_qpoly : Continuous qpoly := by
  unfold qpoly
  fun_prop
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma continuous_sawInt : Continuous sawInt := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne ((⌊x⌋ : ℤ) : ℝ) x with hx | hx
  ·
    set n : ℤ := ⌊x⌋ with hn
    have hleft : Tendsto sawInt (𝓝[<] ((n : ℤ) : ℝ)) (𝓝 0) := by
      have h1 : Tendsto 𝔮 (𝓝[<] ((n : ℤ) : ℝ)) (𝓝 1) := tendsto_fract_left' n
      have h2 := (continuous_qpoly.tendsto 1).comp h1
      have h3 : qpoly 1 = 0 := by rw [qpoly]; norm_num
      rw [h3] at h2
      exact h2.congr (fun y => rfl)
    have hright : Tendsto sawInt (𝓝[≥] ((n : ℤ) : ℝ)) (𝓝 0) := by
      have h1 : Tendsto 𝔮 (𝓝[≥] ((n : ℤ) : ℝ)) (𝓝 0) := tendsto_fract_right' n
      have h2 := (continuous_qpoly.tendsto 0).comp h1
      have h3 : qpoly 0 = 0 := by rw [qpoly]; norm_num
      rw [h3] at h2
      exact h2.congr (fun y => rfl)
    have hcomb : Tendsto sawInt (𝓝 ((n : ℤ) : ℝ)) (𝓝 0) := by
      rw [← nhdsLT_sup_nhdsGE ((n : ℤ) : ℝ)]
      exact hleft.sup hright
    rw [← hx]
    show Tendsto sawInt (𝓝 ((n : ℤ) : ℝ)) (𝓝 (sawInt ((n : ℤ) : ℝ)))
    rw [sawInt_intCast n]
    exact hcomb
  ·
    have h1 : ContinuousAt 𝔮 x := continuousAt_fract (Ne.symm hx)
    exact continuous_qpoly.continuousAt.comp h1
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma hasDerivWithinAt_sawInt (x : ℝ) :
    HasDerivWithinAt sawInt (saw x) (Ioi x) x := by
  set n : ℤ := ⌊x⌋ with hn
  set q : ℝ → ℝ := fun t => ((t - (n : ℝ))^2 - (t - (n : ℝ)))/2 with hq
  have hqd : HasDerivAt q (x - (n : ℝ) - 1/2) x := by
    rw [hq]
    have h1 : HasDerivAt (fun t : ℝ => t - (n : ℝ)) 1 x := (hasDerivAt_id x).sub_const _
    have h3 := ((h1.pow 2).sub h1).div_const 2
    have hv : ((2:ℕ) * (x - (n : ℝ)) ^ 1 * 1 - 1) / 2 = x - (n : ℝ) - 1/2 := by
      push_cast
      ring
    rw [← hv]
    exact h3
  have hev : sawInt =ᶠ[𝓝[>] x] q := by
    have hmem : Iio ((n : ℝ) + 1) ∈ 𝓝[>] x :=
      nhdsWithin_le_nhds (Iio_mem_nhds (Int.lt_floor_add_one x))
    filter_upwards [hmem, self_mem_nhdsWithin] with t ht1 ht2
    have hfloor : ⌊t⌋ = n := by
      rw [Int.floor_eq_iff]
      exact ⟨le_trans (Int.floor_le x) (le_of_lt ht2), by exact_mod_cast ht1⟩
    rw [sawInt, qpoly, ← 𝕆, hfloor, hq]
  have hx0 : sawInt x = q x := by
    rw [sawInt, qpoly, ← 𝕆, ← hn, hq]
  have hval : saw x = x - (n : ℝ) - 1/2 := by
    rw [saw, ← 𝕆, ← hn]
  rw [hval]
  exact (hqd.hasDerivWithinAt).congr_of_eventuallyEq hev hx0
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma aestronglyMeasurable_cpow_Ioi (c : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ c)
      (volume.restrict (Ioi (1:ℝ))) := by
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro t ht
  have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [ĭ]
    exact continuousWithinAt_const
  · exact ((hasDerivAt_ofReal_cpow_const ht0.ne' hc).differentiableAt.continuousAt).continuousWithinAt
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma norm_ofReal_mul_cpow {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t) (c : ℂ) :
    ‖((f t : ℝ) : ℂ) * (t : ℂ) ^ c‖ = |f t| * t ^ c.re := by
  rw [norm_mul, 𝒴, 𝒯, 𝒨 ht]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma aestronglyMeasurable_saw_mul (c : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => ((saw t : ℝ) : ℂ) * (t : ℂ) ^ c)
      (volume.restrict (Ioi (1:ℝ))) := by
  apply AEStronglyMeasurable.mul _ (aestronglyMeasurable_cpow_Ioi c)
  apply Measurable.aestronglyMeasurable
  apply 𝕗.comp
  exact (measurable_fract.sub measurable_const)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma aestronglyMeasurable_sawInt_mul (c : ℂ) :
    AEStronglyMeasurable (fun t : ℝ => ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ c)
      (volume.restrict (Ioi (1:ℝ))) := by
  apply AEStronglyMeasurable.mul _ (aestronglyMeasurable_cpow_Ioi c)
  exact (𝓋.comp continuous_sawInt).aestronglyMeasurable
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma integrableOn_saw_mul {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1)) (Ioi 1) := by
  apply Integrable.mono' ((integrableOn_Ioi_rpow_of_lt
    (by linarith : -s.re - 1 < -1) zero_lt_one).const_mul (1/2 : ℝ))
    (aestronglyMeasurable_saw_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht
  rw [norm_ofReal_mul_cpow ht0]
  have hre : (-s-1).re = -s.re - 1 := by
    simp [𝒦, 𝒽]
  rw [hre]
  apply mul_le_mul_of_nonneg_right (abs_saw_le t) (𝒢 ht0.le _)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma integrableOn_sawInt_mul {s : ℂ} (hs : -1 < s.re) :
    IntegrableOn (fun t : ℝ => ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2)) (Ioi 1) := by
  apply Integrable.mono' ((integrableOn_Ioi_rpow_of_lt
    (by linarith : -s.re - 2 < -1) zero_lt_one).const_mul (1/8 : ℝ))
    (aestronglyMeasurable_sawInt_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht
  rw [norm_ofReal_mul_cpow ht0]
  have hre : (-s-2).re = -s.re - 2 := by
    simp [𝒦, 𝒽]
  rw [hre]
  apply mul_le_mul_of_nonneg_right (abs_sawInt_le t) (𝒢 ht0.le _)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma zeta_eq_sub_saw_integral {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s/(s-1) - 1/2
      - s * ∫ t in Ioi (1:ℝ), ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1) := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    simp at hs
    linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : s = 1 := by linear_combination h
    rw [this] at hs
    simp at hs
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖(1 : ℕ → ℂ) k‖) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    apply Asymptotics.isBigO_of_le atTop
    intro n
    have h1 : ∑ k ∈ Icc 1 n, ‖(1 : ℕ → ℂ) k‖ = (n : ℝ) := by
      simp [𝔱]
    rw [h1, 𝓩]
  have base := LSeries_eq_mul_integral' (1 : ℕ → ℂ) (by norm_num : (0:ℝ) ≤ 1) hs hO
  rw [← LSeries_one_eq_riemannZeta hs, base]
  have hptwise : ∀ t ∈ Ioi (1:ℝ),
      (∑ k ∈ Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) * (t : ℂ) ^ (-(s+1))
        = (t : ℂ) ^ (-s) - (1/2 : ℂ) * (t : ℂ) ^ (-s-1)
            - ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1) := by
    intro t ht
    have ht1 : (1:ℝ) < t := ht
    have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht1
    have htC : (t : ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt ht0
    have hsum2 : (∑ k ∈ Icc 1 ⌊t⌋₊, (1 : ℕ → ℂ) k) = ((⌊t⌋₊ : ℕ) : ℂ) := by
      simp [𝔱]
    have hfl : ((⌊t⌋₊ : ℕ) : ℝ) = t - 𝔮 t := by
      have h1 : ((⌊t⌋₊ : ℕ) : ℤ) = ⌊t⌋ := Int.natCast_floor_eq_floor (le_of_lt ht0)
      have h2 : ((⌊t⌋₊ : ℕ) : ℝ) = ((⌊t⌋ : ℤ) : ℝ) := by
        exact_mod_cast congrArg (fun z : ℤ => (z : ℝ)) h1
      rw [h2, ← Int.self_sub_fract]
    have hflC : ((⌊t⌋₊ : ℕ) : ℂ) = (t : ℂ) - (1/2 : ℂ) - ((saw t : ℝ) : ℂ) := by
      have h3 : ((⌊t⌋₊ : ℕ) : ℂ) = (((⌊t⌋₊ : ℕ) : ℝ) : ℂ) := by push_cast; ring
      rw [h3, hfl, saw]
      push_cast
      ring
    have hexp : -(s+1) = -s-1 := by ring
    have hcpow : (t : ℂ) * (t : ℂ) ^ (-s-1) = (t : ℂ) ^ (-s) := by
      have h4 : (t : ℂ) ^ (-s) = (t : ℂ) ^ (-s-1) * (t : ℂ) ^ (1:ℂ) := by
        rw [← 𝖂 _ _ htC]
        congr 1
        ring
      rw [h4, Į]
      exact mul_comm ((t : ℂ)) ((t : ℂ) ^ (-s-1))
    rw [hsum2, hexp, hflC]
    calc ((t : ℂ) - 1/2 - ((saw t : ℝ) : ℂ)) * (t : ℂ) ^ (-s-1)
        = (t : ℂ) * (t : ℂ) ^ (-s-1) - (1/2 : ℂ) * (t : ℂ) ^ (-s-1)
            - ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1) := by ring
      _ = (t : ℂ) ^ (-s) - (1/2 : ℂ) * (t : ℂ) ^ (-s-1)
            - ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1) := by rw [hcpow]
  rw [𝔭 measurableSet_Ioi hptwise]
  have hI1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-s)) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp only [𝒽]; linarith) zero_lt_one
  have hI2 : IntegrableOn (fun t : ℝ => (1/2 : ℂ) * (t : ℂ) ^ (-s-1)) (Ioi 1) := by
    apply Integrable.const_mul
    exact integrableOn_Ioi_cpow_of_lt
      (by simp only [𝒦, 𝒽, 𝒭]; linarith) zero_lt_one
  have hI3 : IntegrableOn (fun t : ℝ => ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1)) (Ioi 1) :=
    integrableOn_saw_mul (by linarith)
  have hsubint : IntegrableOn
      (fun x : ℝ => (x : ℂ) ^ (-s) - (1/2 : ℂ) * (x : ℂ) ^ (-s-1)) (Ioi 1) := hI1.sub hI2
  have hsplit1 : (∫ x in Ioi (1:ℝ),
        ((x : ℂ) ^ (-s) - (1/2 : ℂ) * (x : ℂ) ^ (-s-1) - ((saw x : ℝ) : ℂ) * (x : ℂ) ^ (-s-1)))
      = (∫ x in Ioi (1:ℝ), ((x : ℂ) ^ (-s) - (1/2 : ℂ) * (x : ℂ) ^ (-s-1)))
        - ∫ x in Ioi (1:ℝ), ((saw x : ℝ) : ℂ) * (x : ℂ) ^ (-s-1) := 𝕀 hsubint hI3
  have hsplit2 : (∫ x in Ioi (1:ℝ), ((x : ℂ) ^ (-s) - (1/2 : ℂ) * (x : ℂ) ^ (-s-1)))
      = (∫ x in Ioi (1:ℝ), (x : ℂ) ^ (-s))
        - ∫ x in Ioi (1:ℝ), (1/2 : ℂ) * (x : ℂ) ^ (-s-1) := 𝕀 hI1 hI2
  rw [hsplit1, hsplit2, 𝓾]
  have hval1 : (∫ t in Ioi (1:ℝ), (t : ℂ) ^ (-s)) = 1/(s-1) := by
    rw [integral_Ioi_cpow_of_lt (by simp only [𝒽]; linarith) zero_lt_one]
    rw [𝔜, 𝕇]
    have h5 : -s + 1 ≠ 0 := by
      intro h
      apply hs1
      linear_combination -h
    field_simp
    ring
  have hval2 : (∫ t in Ioi (1:ℝ), (t : ℂ) ^ (-s-1)) = 1/s := by
    rw [integral_Ioi_cpow_of_lt
      (by simp only [𝒦, 𝒽, 𝒭]; linarith) zero_lt_one]
    rw [𝔜, 𝕇]
    have h6 : -s - 1 + 1 = -s := by ring
    rw [h6]
    field_simp
  rw [hval1, hval2]
  field_simp
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma saw_integral_eq_sawInt {s : ℂ} (hs : 1 < s.re) :
    (∫ t in Ioi (1:ℝ), ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1))
      = (s+1) * ∫ t in Ioi (1:ℝ), ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2) := by
  set g : ℝ → ℂ := fun t => ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1) with hg
  set g' : ℝ → ℂ := fun t => ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1)
    + ((sawInt t : ℝ) : ℂ) * ((-s-1) * (t : ℂ) ^ (-s-2)) with hg'
  have hr0 : (-s-1 : ℂ) ≠ 0 := by
    intro h
    have : (-s-1 : ℂ).re = 0 := by rw [h]; simp
    simp only [𝒦, 𝒽, 𝒭] at this
    linarith
  have hIoi : IntegrableOn g' (Ioi (1:ℝ)) := by
    apply 𝕈.add
    · exact integrableOn_saw_mul (by linarith)
    · have h7 : IntegrableOn
          (fun t : ℝ => (-s-1) * (((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2)))
          (Ioi (1:ℝ)) := (integrableOn_sawInt_mul (by linarith)).const_mul _
      apply h7.congr_fun _ measurableSet_Ioi
      intro t _
      ring
  have hFTC : ∀ T : ℝ, 1 ≤ T → (∫ t in (1:ℝ)..T, g' t) = g T := by
    intro T hT
    have hcont : ContinuousOn g (Icc 1 T) := by
      apply ContinuousOn.mul
      · exact (𝓋.comp continuous_sawInt).continuousOn
      · intro t ht
        have ht0 : (0:ℝ) < t := lt_of_lt_of_le zero_lt_one ht.1
        exact ((hasDerivAt_ofReal_cpow_const ht0.ne' hr0).differentiableAt.continuousAt).continuousWithinAt
    have hderiv : ∀ t ∈ Ioo (1:ℝ) T, HasDerivWithinAt g (g' t) (Ioi t) t := by
      intro t ht
      have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht.1
      have h1 : HasDerivWithinAt (fun u : ℝ => ((sawInt u : ℝ) : ℂ)) ((saw t : ℝ) : ℂ)
          (Ioi t) t := (hasDerivWithinAt_sawInt t).ofReal_comp
      have h2 : HasDerivWithinAt (fun u : ℝ => (u : ℂ) ^ (-s-1))
          ((-s-1) * (t : ℂ) ^ (-s-2)) (Ioi t) t := by
        have h3 := (hasDerivAt_ofReal_cpow_const ht0.ne' hr0).hasDerivWithinAt
          (s := Ioi t)
        have h4 : (-s-1-1 : ℂ) = -s-2 := by ring
        rwa [h4] at h3
      exact h1.mul h2
    have hint : IntervalIntegrable g' 𝓬 1 T := by
      apply 𝔏.intervalIntegrable
      rw [uIcc_of_le hT]
      apply hIoi.mono_set_ae
      rw [Ē]
      have h8 : Icc (1:ℝ) T \ Ioi 1 ⊆ {1} := by
        intro x hx
        have h8a : (1:ℝ) ≤ x := hx.1.1
        have h8b : ¬ (1:ℝ) < x := hx.2
        have h8c : x = 1 := le_antisymm (not_lt.mp h8b) h8a
        simp [h8c]
      exact Đ h8 (ď 1)
    have h9 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT hcont hderiv hint
    rw [h9]
    have h10 : g 1 = 0 := by
      rw [hg]
      have h11 : sawInt (1:ℝ) = 0 := by
        have := sawInt_intCast 1
        simpa using this
      simp [h11]
    rw [h10, sub_zero]
  have hglim : Tendsto (fun T : ℝ => g T) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun T => (1/8 : ℝ) * T ^ (-s.re - 1))
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
      have hT0 : (0:ℝ) < T := lt_of_lt_of_le zero_lt_one hT
      rw [hg]
      have h12 := norm_ofReal_mul_cpow (f := sawInt) hT0 (-s-1)
      simp only [] at h12 ⊢
      rw [h12]
      have hre : (-s-1 : ℂ).re = -s.re - 1 := by
        simp [𝒦, 𝒽]
      rw [hre]
      exact mul_le_mul_of_nonneg_right (abs_sawInt_le T) (𝒢 hT0.le _)
    · have h13 : Tendsto (fun T : ℝ => T ^ (-(s.re + 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by linarith)
      have h14 := h13.const_mul (1/8 : ℝ)
      rw [mul_zero] at h14
      apply h14.congr
      intro T
      congr 1
      ring_nf
  have hlim1 : Tendsto (fun T : ℝ => ∫ t in (1:ℝ)..T, g' t) atTop
      (𝓝 (∫ t in Ioi (1:ℝ), g' t)) := đ 1 hIoi tendsto_id
  have hlim2 : Tendsto (fun T : ℝ => ∫ t in (1:ℝ)..T, g' t) atTop (𝓝 0) := by
    apply hglim.congr'
    filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
    exact (hFTC T hT).symm
  have hzero : (∫ t in Ioi (1:ℝ), g' t) = 0 := tendsto_nhds_unique hlim1 hlim2
  have hsplit : (∫ t in Ioi (1:ℝ), g' t)
      = (∫ t in Ioi (1:ℝ), ((saw t : ℝ) : ℂ) * (t : ℂ) ^ (-s-1))
        + (-s-1) * ∫ t in Ioi (1:ℝ), ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2) := by
    rw [hg']
    rw [𝕁 (integrableOn_saw_mul (by linarith)) _]
    · congr 1
      have h15 : (fun t : ℝ => ((sawInt t : ℝ) : ℂ) * ((-s-1) * (t : ℂ) ^ (-s-2)))
          = fun t : ℝ => (-s-1) * (((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2)) := by
        funext t
        ring
      rw [h15, 𝓾]
    · have h7 : IntegrableOn
          (fun t : ℝ => (-s-1) * (((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2)))
          (Ioi (1:ℝ)) := (integrableOn_sawInt_mul (by linarith)).const_mul _
      apply h7.congr_fun _ measurableSet_Ioi
      intro t _
      ring
  rw [hsplit] at hzero
  linear_combination hzero
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private noncomputable def Kint (s : ℂ) : ℂ :=
  ∫ t in Ioi (1:ℝ), ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-s-2)
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma differentiableAt_Kint {s₀ : ℂ} (hs₀ : -1 < s₀.re) :
    DifferentiableAt ℂ Kint s₀ := by
  set r : ℝ := (s₀.re + 1)/2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set ρ : ℝ := s₀.re - r with hρ
  have hρ1 : -1 < ρ := by rw [hρ, hr]; linarith
  set δ : ℝ := (ρ + 1)/2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hexp : δ - ρ - 2 < -1 := by rw [hδ]; linarith
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (z : ℂ) (t : ℝ) => ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-z-2))
    (F' := fun (z : ℂ) (t : ℝ) =>
      ((sawInt t : ℝ) : ℂ) * (-((𝒞 t : ℝ) : ℂ) * (t : ℂ) ^ (-z-2)))
    (μ := 𝓬.restrict (Ioi (1:ℝ)))
    (x₀ := s₀)
    (bound := fun t => (1/(8*δ)) * t ^ (δ - ρ - 2))
    (s := Metric.ball s₀ r)
    (Metric.ball_mem_nhds s₀ hr0)
    (Eventually.of_forall (fun z => aestronglyMeasurable_sawInt_mul _))
    (integrableOn_sawInt_mul hs₀)
    ?_ ?_ ?_ ?_
  · exact key.2.differentiableAt
  ·
    apply AEStronglyMeasurable.mul
      ((𝓋.comp continuous_sawInt).aestronglyMeasurable)
    apply AEStronglyMeasurable.mul
    · exact ((𝕗.comp Real.measurable_log).neg).aestronglyMeasurable
    · exact aestronglyMeasurable_cpow_Ioi _
  ·
    filter_upwards [𝔃 measurableSet_Ioi] with t ht
    intro z hz
    have ht1 : (1:ℝ) < t := ht
    have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht1
    have hzre : ρ ≤ z.re := by
      have h1 : |z.re - s₀.re| ≤ ‖z - s₀‖ := by
        rw [show z.re - s₀.re = (z - s₀).re from by simp [𝒦]]
        exact 𝓌 _
      have h2 : ‖z - s₀‖ < r := by
        rw [← dist_eq_norm]
        exact Metric.mem_ball.mp hz
      have h3 := abs_le.mp (le_of_lt (lt_of_le_of_lt h1 h2))
      rw [hρ]
      linarith [h3.1]
    have hlogpos : (0:ℝ) ≤ 𝒞 t := 𝒿 ht1.le
    have hnorm : ‖((sawInt t : ℝ) : ℂ) * (-((𝒞 t : ℝ) : ℂ) * (t : ℂ) ^ (-z-2))‖
        = |sawInt t| * (𝒞 t * t ^ ((-z-2).re)) := by
      rw [norm_mul, norm_mul, norm_neg, 𝒴, 𝒴, 𝒯, 𝒯, 𝒨 ht0,
        abs_of_nonneg hlogpos]
    rw [hnorm]
    have hre2 : (-z-2 : ℂ).re = -z.re - 2 := by
      simp [𝒦, 𝒽]
    rw [hre2]
    have hb1 : t ^ (-z.re - 2) ≤ t ^ (-ρ - 2) := 𝒡 ht1.le (by linarith)
    have hb2 : 𝒞 t ≤ t ^ δ / δ := by
      have h4 : 𝒞 (t ^ δ) ≤ t ^ δ - 1 := 𝓚 (𝓔 ht0 _)
      rw [Ă ht0] at h4
      have h5 : δ * 𝒞 t ≤ t ^ δ := by linarith
      rw [le_div_iff₀ hδ0, mul_comm]
      exact h5
    calc |sawInt t| * (𝒞 t * t ^ (-z.re - 2))
        ≤ (1/8) * (𝒞 t * t ^ (-z.re - 2)) := by
          apply mul_le_mul_of_nonneg_right (abs_sawInt_le t)
          exact mul_nonneg hlogpos (𝒢 ht0.le _)
      _ ≤ (1/8) * ((t ^ δ / δ) * t ^ (-ρ - 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply mul_le_mul hb2 hb1 (𝒢 ht0.le _)
          positivity
      _ = (1/(8*δ)) * t ^ (δ - ρ - 2) := by
          rw [show δ - ρ - 2 = δ + (-ρ - 2) from by ring, 𝓪 ht0]
          field_simp
  ·
    exact (integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul _
  ·
    filter_upwards [𝔃 measurableSet_Ioi] with t ht
    intro z _
    have ht1 : (1:ℝ) < t := ht
    have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt ht0
    have h1 : HasDerivAt (fun w : ℂ => -w-2) (-1) z := by
      have := ((hasDerivAt_id z).neg).sub_const (2:ℂ)
      simpa using this
    have h2 : HasDerivAt (fun w : ℂ => (t : ℂ) ^ w)
        ((t : ℂ) ^ (-z-2) * 𝒷 (t : ℂ) * 1) (-z-2) :=
      (hasDerivAt_id (-z-2)).const_cpow (Or.inl htC)
    have h3 := (h2.comp z h1)
    have h4 := h3.const_mul ((sawInt t : ℝ) : ℂ)
    have hlog : 𝒷 ((t : ℝ) : ℂ) = ((𝒞 t : ℝ) : ℂ) :=
      (𝓲 ht0.le).symm
    have h5 : HasDerivAt (fun w : ℂ => ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-w-2))
        (((sawInt t : ℝ) : ℂ) * ((t : ℂ) ^ (-z-2) * 𝒷 ((t : ℝ) : ℂ) * 1 * -1))
        z := h4
    rw [hlog] at h5
    have hval : ((sawInt t : ℝ) : ℂ) * ((t : ℂ) ^ (-z-2) * ((𝒞 t : ℝ) : ℂ) * 1 * -1)
        = ((sawInt t : ℝ) : ℂ) * (-((𝒞 t : ℝ) : ℂ) * (t : ℂ) ^ (-z-2)) := by
      ring
    rw [hval] at h5
    exact h5
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma zeta0_eq_Kint {s : ℂ} (hs : -1 < s.re) :
    riemannZeta₀ s = 1/2 - s*(s+1)*Kint s := by
  set U : Set ℂ := {z : ℂ | -1 < z.re} with hU
  have hUopen : IsOpen U := isOpen_lt continuous_const 𝓯
  have hUpre : IsPreconnected U := (convex_halfSpace_re_gt (-1)).isPreconnected
  have h2U : (2:ℂ) ∈ U := by
    show (-1:ℝ) < (2:ℂ).re
    norm_num
  have hf : AnalyticOnNhd ℂ riemannZeta₀ U :=
    DifferentiableOn.analyticOnNhd differentiable_riemannZeta₀.differentiableOn hUopen
  have hg : AnalyticOnNhd ℂ (fun z => 1/2 - z*(z+1)*Kint z) U := by
    apply DifferentiableOn.analyticOnNhd _ hUopen
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.const_sub
    exact (differentiableAt_id.mul (differentiableAt_id.add_const 1)).mul
      (differentiableAt_Kint hz)
  have hev : riemannZeta₀ =ᶠ[𝓝 (2:ℂ)] (fun z => 1/2 - z*(z+1)*Kint z) := by
    have hopen2 : {z : ℂ | 1 < z.re} ∈ 𝓝 (2:ℂ) := by
      apply (isOpen_lt continuous_const 𝓯).mem_nhds
      norm_num
    filter_upwards [hopen2] with z hz
    have hz1 : z ≠ 1 := by
      intro h
      have h1 : (1:ℝ) < (1:ℂ).re := by rw [← h]; exact hz
      rw [𝒭] at h1
      linarith
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hzeta0 : riemannZeta₀ z = riemannZeta z - (z-1)⁻¹ := by
      rw [riemannZeta_eq_inv_sub_add hz1]
      ring
    rw [hzeta0, zeta_eq_sub_saw_integral hz, saw_integral_eq_sawInt hz]
    simp only [Kint]
    field_simp
    ring
  exact (hf.eqOn_of_preconnected_of_eventuallyEq hg hUpre h2U hev) hs
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
lemma norm_riemannZeta₀_le {z : ℂ} (hz : -(1/2:ℝ) ≤ z.re) :
    ‖riemannZeta₀ z‖ ≤ 1/2 + ‖z‖ * ‖z+1‖ / 4 := by
  have h1 : -1 < z.re := by linarith
  rw [zeta0_eq_Kint h1]
  have hK : ‖Kint z‖ ≤ 1/4 := by
    have hb : ∀ᵐ t ∂(𝓬.restrict (Ioi (1:ℝ))),
        ‖((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-z-2)‖ ≤ (1/8) * t ^ (-(3/2) : ℝ) := by
      filter_upwards [𝔃 measurableSet_Ioi] with t ht
      have ht1 : (1:ℝ) < t := ht
      have ht0 : (0:ℝ) < t := lt_trans zero_lt_one ht1
      rw [norm_ofReal_mul_cpow ht0]
      have hre2 : (-z-2 : ℂ).re = -z.re - 2 := by
        simp [𝒦, 𝒽]
      rw [hre2]
      have hb1 : t ^ (-z.re - 2) ≤ t ^ (-(3/2) : ℝ) := 𝒡 ht1.le (by linarith)
      calc |sawInt t| * t ^ (-z.re - 2)
          ≤ (1/8) * t ^ (-z.re - 2) :=
            mul_le_mul_of_nonneg_right (abs_sawInt_le t) (𝒢 ht0.le _)
        _ ≤ (1/8) * t ^ (-(3/2) : ℝ) := by
            apply mul_le_mul_of_nonneg_left hb1 (by norm_num)
    have hint : 𝕈 (fun t : ℝ => (1/8 : ℝ) * t ^ (-(3/2) : ℝ))
        (𝓬.restrict (Ioi (1:ℝ))) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    have h2 := č hint hb
    have h3 : (∫ t in Ioi (1:ℝ), (1/8 : ℝ) * t ^ (-(3/2) : ℝ)) = 1/4 := by
      rw [𝓾, integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one]
      norm_num
    rw [Kint]
    calc ‖∫ t in Ioi (1:ℝ), ((sawInt t : ℝ) : ℂ) * (t : ℂ) ^ (-z-2)‖
        ≤ ∫ t in Ioi (1:ℝ), (1/8 : ℝ) * t ^ (-(3/2) : ℝ) := h2
      _ = 1/4 := h3
  have hhalf : ‖(1/2 : ℂ)‖ = 1/2 := by
    rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) from by norm_num, 𝒴]
    norm_num
  calc ‖(1/2 : ℂ) - z*(z+1)*Kint z‖
      ≤ ‖(1/2 : ℂ)‖ + ‖z*(z+1)*Kint z‖ := norm_sub_le _ _
    _ = 1/2 + ‖z‖ * ‖z+1‖ * ‖Kint z‖ := by
        rw [hhalf, norm_mul, norm_mul]
    _ ≤ 1/2 + ‖z‖ * ‖z+1‖ * (1/4) := by
        have h4 : ‖z‖ * ‖z+1‖ * ‖Kint z‖ ≤ ‖z‖ * ‖z+1‖ * (1/4) :=
          mul_le_mul_of_nonneg_left hK (by positivity)
        linarith
    _ = 1/2 + ‖z‖ * ‖z+1‖ / 4 := by ring
end ZetaRep
section ZetaHelpers
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma exp_one_le_three_m6 : 𝒜 1 ≤ 3 := 𝔴.le
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma exp_four_le_m6 : 𝒜 4 ≤ 81 := by
  have h1 : 𝒜 1 ≤ 3 := exp_one_le_three_m6
  have h0 : (0:ℝ) ≤ 𝒜 1 := (𝒤 1).le
  have h2 : 𝒜 1 * 𝒜 1 ≤ 9 := by nlinarith
  have h02 : (0:ℝ) ≤ 𝒜 1 * 𝒜 1 := by positivity
  have h4 : 𝒜 4 = 𝒜 1 * 𝒜 1 * (𝒜 1 * 𝒜 1) := by
    rw [← 𝒰, ← 𝒰]; norm_num
  calc 𝒜 4 = 𝒜 1 * 𝒜 1 * (𝒜 1 * 𝒜 1) := h4
    _ ≤ 9 * 9 := mul_le_mul h2 h2 h02 (by norm_num)
    _ = 81 := by norm_num
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma one_add_abs_mul_exp_neg_sq_le_m6 (v : ℝ) : (1 + |v|) * 𝒜 (-v ^ 2) ≤ 3 := by
  have h1 : 1 + |v| ≤ 𝒜 |v| := by
    have := 𝓀 |v|; linarith
  have h2 : (1 + |v|) * 𝒜 (-v ^ 2) ≤ 𝒜 |v| * 𝒜 (-v ^ 2) :=
    mul_le_mul_of_nonneg_right h1 (𝒤 _).le
  have h3 : 𝒜 |v| * 𝒜 (-v ^ 2) = 𝒜 (|v| + -v ^ 2) := by
    rw [← 𝒰]
  have h4 : |v| + -v ^ 2 ≤ 1 := by
    nlinarith [sq_abs v, sq_nonneg (|v| - 1/2)]
  calc (1 + |v|) * 𝒜 (-v ^ 2) ≤ 𝒜 (|v| + -v ^ 2) := by rw [← h3]; exact h2
    _ ≤ 𝒜 1 := 𝒬.mpr h4
    _ ≤ 3 := exp_one_le_three_m6
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma norm_exp_sq_sub_m6 (z w : ℂ) :
    ‖𝒻 ((z - w) ^ 2)‖ = 𝒜 ((z.re - w.re) ^ 2 - (z.im - w.im) ^ 2) := by
  rw [𝔦]
  congr 1
  rw [sq, 𝓖, 𝒦, 𝓏]
  ring
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma norm_exp_mul_ofReal_m6 (u : ℂ) (c : ℝ) :
    ‖𝒻 (u * (c : ℂ))‖ = 𝒜 (u.re * c) := by
  rw [𝔦, 𝓖, 𝓈, 𝓎,
    mul_zero, sub_zero]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma two_add_abs_le_m6 (y y₀ : ℝ) : 2 + |y| ≤ (2 + |y₀|) * (1 + |y - y₀|) := by
  have hy : y = y₀ + (y - y₀) := by ring
  have h1 : |y| ≤ |y₀| + |y - y₀| := by
    calc |y| = |y₀ + (y - y₀)| := by rw [← hy]
      _ ≤ |y₀| + |y - y₀| := abs_add_le _ _
  nlinarith [abs_nonneg y₀, abs_nonneg (y - y₀),
    mul_nonneg (abs_nonneg y₀) (abs_nonneg (y - y₀))]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma isBigO_double_exp_m6 {P : ℝ} (hP : 1 ≤ P) {f : ℂ → ℂ} {S : Set ℂ}
    (hf : ∀ z ∈ S, ‖f z‖ ≤ P * (4 + |z.im|) ^ 3) :
    f =O[comap (_root_.abs ∘ Ć) atTop ⊓ 𝓟 S]
      (fun z : ℂ => 𝒜 ((𝒞 P + 12) * 𝒜 |z.im|)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  rw [𝔊]
  apply 𝒸
  intro z hz
  rw [one_mul, 𝒯, abs_of_pos (𝒤 _)]
  refine (hf z hz).trans ?_
  have hu0 : (0:ℝ) ≤ |z.im| := abs_nonneg _
  have hP0 : (0:ℝ) < P := by linarith
  have hlogP : 0 ≤ 𝒞 P := 𝒿 hP
  have h4u : (0:ℝ) < 4 + |z.im| := by linarith
  have hlog : 𝒞 (4 + |z.im|) ≤ 3 + |z.im| := by
    have := 𝓚 h4u
    linarith
  have hexpu : 1 ≤ 𝒜 |z.im| := 𝕔 hu0
  have huexp : |z.im| ≤ 𝒜 |z.im| := by
    have := 𝓀 |z.im|
    linarith
  have heq : P * (4 + |z.im|) ^ 3
      = 𝒜 (𝒞 P + 3 * 𝒞 (4 + |z.im|)) := by
    rw [𝒰, 𝔆 hP0]
    congr 1
    rw [show (3:ℝ) * 𝒞 (4 + |z.im|) = ((3:ℕ) : ℝ) * 𝒞 (4 + |z.im|) from
      by norm_num, ← 𝕩, 𝔆 (by positivity)]
  rw [heq]
  apply 𝒬.mpr
  nlinarith [mul_nonneg hlogP (sub_nonneg.mpr hexpu)]
end ZetaHelpers
section ZetaEdges
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma norm_zeta_le_of_one_lt_re {z : ℂ} (hz : 1 < z.re) :
    ‖riemannZeta z‖ ≤ 1 + 1 / (z.re - 1) := by
  have h := norm_LFunction_le_of_one_lt_re (N := 1) (1 : DirichletCharacter ℂ 1) hz
  rwa [DirichletCharacter.LFunction_modOne_eq] at h
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma norm_zeta_le_left_edge {z : ℂ} (h1 : -(1/2:ℝ) ≤ z.re) (h2 : z.re < 0) :
    ‖riemannZeta z‖ ≤ 12 * (1 + 1/(-z.re)) * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at h2
    simp at h2
  have hs1 : ∀ n : ℕ, (1 - z : ℂ) ≠ -(n : ℂ) := by
    intro n h
    have hre := congrArg 𝓇 h
    simp only [𝒦, 𝒭, 𝒽, 𝔺] at hre
    have hn : (0:ℝ) ≤ (n:ℝ) := 𝒳 n
    linarith
  have hs2 : (1 - z : ℂ) ≠ 1 := by
    intro h
    apply hz0
    linear_combination -h
  have hFE := riemannZeta_one_sub hs1 hs2
  have hz' : (1 : ℂ) - (1 - z) = z := by ring
  rw [hz'] at hFE
  have hcos : 𝓃 (↑π * (1 - z) / 2) = 𝒣 (↑π * (z + (0:ℝ)) / 2) := by
    rw [show (↑π * (1 - z) / 2 : ℂ) = ↑π/2 - ↑π * (z + (0:ℝ))/2 from by push_cast; ring]
    exact 𝔞 _
  rw [hcos] at hFE
  rw [hFE]
  have hnorm : ‖(2 : ℂ) * (2 * ↑π) ^ (-(1 - z)) * 𝒝 (1 - z) * 𝒣 (↑π * (z + (0:ℝ)) / 2) * riemannZeta (1 - z)‖
      = 2 * ‖(2 * (π:ℂ)) ^ (-(1 - z))‖ *
          ‖𝒝 (1 - z) * 𝒣 (↑π * (z + (0:ℝ)) / 2)‖ *
          ‖riemannZeta (1 - z)‖ := by
    simp only [norm_mul, ĥ]
    ring
  rw [hnorm]
  have hpi0 : (0:ℝ) < 2 * π := by positivity
  have h2pi : ‖(2 * (π:ℂ)) ^ (-(1 - z))‖ ≤ 1/6 := by
    have hbase : (2 * (π:ℂ)) = (((2 * π : ℝ)) : ℂ) := by push_cast; ring
    rw [hbase, 𝒨 hpi0]
    have hre : (-(1 - z)).re = z.re - 1 := by
      simp [𝒦]
    rw [hre]
    have hexple : z.re - 1 ≤ -1 := by linarith
    have h6pi : (6:ℝ) ≤ 2 * π := by nlinarith [𝓱]
    calc (2*π) ^ (z.re - 1) ≤ (2*π) ^ (-1 : ℝ) := 𝒡 (by linarith) hexple
      _ = 1/(2*π) := by
          rw [𝕍]
          ring
      _ ≤ 1/6 := by
          apply div_le_div_of_nonneg_left (by norm_num) (by norm_num) h6pi
  have hΓ := norm_Gamma_one_sub_mul_sin_interp (0:ℝ) h1 h2.le
  have hζ : ‖riemannZeta (1 - z)‖ ≤ 1 + 1/(-z.re) := by
    have hre1 : (1:ℝ) < (1 - z).re := by
      simp only [𝒦, 𝒭]
      linarith
    have h := norm_zeta_le_of_one_lt_re hre1
    have hre2 : (1 - z).re - 1 = -z.re := by
      simp [𝒦, 𝒭]
    rwa [hre2] at h
  have hq0 : (0:ℝ) ≤ (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := 𝒢 (by linarith [abs_nonneg z.im]) _
  have hL0 : (0:ℝ) ≤ 1 + 1/(-z.re) := by
    have : (0:ℝ) < -z.re := by linarith
    positivity
  calc 2 * ‖(2 * (π:ℂ)) ^ (-(1 - z))‖ *
      ‖𝒝 (1 - z) * 𝒣 (↑π * (z + (0:ℝ)) / 2)‖ *
      ‖riemannZeta (1 - z)‖
      ≤ 2 * (1/6) * (34 * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re)) * (1 + 1/(-z.re)) := by
        apply mul_le_mul _ hζ (norm_nonneg _) (by positivity)
        apply mul_le_mul _ hΓ (norm_nonneg _) (by positivity)
        apply mul_le_mul_of_nonneg_left h2pi (by norm_num)
    _ = (34/3) * (1 + 1/(-z.re)) * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by ring
    _ ≤ 12 * (1 + 1/(-z.re)) * (2 + |z.im|) ^ ((1:ℝ)/2 - z.re) := by
        apply mul_le_mul_of_nonneg_right _ hq0
        apply mul_le_mul_of_nonneg_right (by norm_num) hL0
end ZetaEdges
section ZetaConvexity
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem norm_riemannZeta₀_le_convexity {s : ℂ}
    (hσ1 : 1/200 ≤ s.re) (hσ2 : s.re ≤ 2) :
    ‖riemannZeta₀ s‖
      ≤ 200000 * (|s.im| + 2) ^ (max ((1 - s.re)/2) 0) * 𝒞 (|s.im| + 3) := by
  set D : ℝ := |s.im| + 2 with hDdef
  set M : ℝ := |s.im| + 3 with hMdef
  have habs : (0:ℝ) ≤ |s.im| := abs_nonneg _
  have hD1 : (1:ℝ) ≤ D := by rw [hDdef]; linarith
  have hD0 : (0:ℝ) < D := by linarith
  have hM3 : (3:ℝ) ≤ M := by rw [hMdef]; linarith
  have hM0 : (0:ℝ) < M := by linarith
  have hDM : D ≤ M := by rw [hDdef, hMdef]; linarith
  have hlogM1 : (1:ℝ) ≤ 𝒞 M := by
    rw [𝔈 hM0]
    linarith [exp_one_le_three_m6]
  set L : ℝ := 1 + 𝒞 M with hLdef
  have hL2 : (2:ℝ) ≤ L := by rw [hLdef]; linarith
  have hL0 : (0:ℝ) < L := by linarith
  have h1L0 : (0:ℝ) < 1 + L := by linarith
  have hiL : (1:ℝ)/L ≤ 1/2 := by
    rw [div_le_iff₀ hL0]
    linarith
  have hiL0 : (0:ℝ) < 1/L := by positivity
  have hlogD : 𝒞 D ≤ L := by
    have h := 𝓛 hD0 hDM
    rw [hLdef]
    linarith
  have hD3 : D ^ ((1:ℝ)/L) ≤ 3 := by
    rw [𝒪 hD0]
    calc 𝒜 (𝒞 D * (1/L)) ≤ 𝒜 1 := by
          apply 𝒬.mpr
          rw [mul_one_div, div_le_one hL0]
          exact hlogD
      _ ≤ 3 := exp_one_le_three_m6
  have hmaxE0 : (0:ℝ) ≤ max ((1 - s.re)/2) 0 := le_max_right _ _
  have hDmax0 : (0:ℝ) ≤ D ^ (max ((1 - s.re)/2) 0) := 𝒢 hD0.le _
  have hDmax1 : (1:ℝ) ≤ D ^ (max ((1 - s.re)/2) 0) := 𝓮 hD1 hmaxE0
  set σR : ℝ := 1 + 1/L with hσRdef
  have hσR1 : 1 < σR := by rw [hσRdef]; linarith
  have hσR32 : σR ≤ 3/2 := by rw [hσRdef]; linarith
  set σL : ℝ := -(1/L) with hσLdef
  have hσLhalf : -(1/2 : ℝ) ≤ σL := by rw [hσLdef]; linarith
  have hσL0 : σL < 0 := by rw [hσLdef]; linarith
  set W : ℝ := σR - σL with hWdef
  have hW : W = 1 + 2/L := by
    rw [hWdef, hσRdef, hσLdef]
    ring
  have hiL2 : (2:ℝ)/L ≤ 1 := by
    rw [div_le_iff₀ hL0]
    linarith
  have hW1 : 1 ≤ W := by
    have h2L0 : (0:ℝ) < 2/L := div_pos two_pos hL0
    rw [hW]
    linarith
  have hW2 : W ≤ 2 := by rw [hW]; linarith
  have hW0 : (0:ℝ) < W := by linarith
  have h1L3logM : 1 + L ≤ 3 * 𝒞 M := by rw [hLdef]; linarith
  have hpole : ∀ z : ℂ, z.re ≠ 1 → riemannZeta₀ z = riemannZeta z - (z-1)⁻¹ := by
    intro z hz
    have hz1 : z ≠ 1 := by
      intro h
      apply hz
      rw [h, 𝒭]
    rw [riemannZeta_eq_inv_sub_add hz1]
    ring
  rcases le_or_gt s.re σR with hcase | hcase
  ·
    set b : ℝ := 117 * D ^ ((1:ℝ)/2) with hbdef
    have hDhalf1 : (1:ℝ) ≤ D ^ ((1:ℝ)/2) := 𝓮 hD1 (by norm_num)
    have hDhalf0 : (0:ℝ) < D ^ ((1:ℝ)/2) := by linarith
    have hb1 : (1:ℝ) ≤ b := by rw [hbdef]; nlinarith
    have hb0 : (0:ℝ) < b := by linarith
    set c : ℝ := 𝒞 b / W with hcdef
    have hc0 : (0:ℝ) ≤ c := div_nonneg (𝒿 hb1) hW0.le
    set K : ℂ → ℂ := fun z =>
      riemannZeta₀ z * 𝒻 ((z - s) ^ 2) * 𝒻 ((z - (σR : ℂ)) * (c : ℂ)) with hKdef
    have hnormK : ∀ z : ℂ, ‖K z‖ = ‖riemannZeta₀ z‖ * 𝒜 ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) * 𝒜 ((z.re - σR) * c) := by
      intro z
      rw [hKdef]
      simp only []
      rw [norm_mul, norm_mul, norm_exp_sq_sub_m6, norm_exp_mul_ofReal_m6, 𝒦, 𝓈]
    have hright : ∀ z : ℂ, z.re = σR → ‖K z‖ ≤ 162 * (1 + L) := by
      intro z hz
      rw [hnormK z, hz, sub_self, zero_mul, 𝓣, mul_one]
      have hζ0z : ‖riemannZeta₀ z‖ ≤ 1 + 2*L := by
        rw [hpole z (by rw [hz]; linarith)]
        have hζz : ‖riemannZeta z‖ ≤ 1 + L := by
          have h := norm_zeta_le_of_one_lt_re (z := z) (by rw [hz]; exact hσR1)
          rw [hz, show σR - 1 = 1/L from by rw [hσRdef]; ring, one_div_one_div] at h
          exact h
        have hinv : ‖(z-1)⁻¹‖ ≤ L := by
          rw [norm_inv]
          have hre : (z-1).re = 1/L := by
            rw [𝒦, 𝒭, hz, hσRdef]
            ring
          have hn : 1/L ≤ ‖z-1‖ := by
            calc 1/L = (z-1).re := hre.symm
              _ ≤ |(z-1).re| := le_abs_self _
              _ ≤ ‖z-1‖ := 𝓌 _
          have hn0 : (0:ℝ) < ‖z-1‖ := lt_of_lt_of_le hiL0 hn
          rw [inv_le_comm₀ hn0 hL0] at *
          · calc L⁻¹ = 1/L := (one_div L).symm
              _ ≤ ‖z-1‖ := hn
        calc ‖riemannZeta z - (z-1)⁻¹‖ ≤ ‖riemannZeta z‖ + ‖(z-1)⁻¹‖ := norm_sub_le _ _
          _ ≤ (1 + L) + L := add_le_add hζz hinv
          _ = 1 + 2*L := by ring
      have hgauss : 𝒜 ((σR - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ 81 := by
        calc 𝒜 ((σR - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ 𝒜 4 := by
              apply 𝒬.mpr
              nlinarith [sq_nonneg (z.im - s.im)]
          _ ≤ 81 := exp_four_le_m6
      calc ‖riemannZeta₀ z‖ * 𝒜 ((σR - s.re) ^ 2 - (z.im - s.im) ^ 2)
          ≤ (1 + 2*L) * 81 := by
            apply mul_le_mul hζ0z hgauss (𝒤 _).le
            linarith
        _ ≤ 162 * (1 + L) := by nlinarith
    have hcancel : 117 * D ^ ((1:ℝ)/2) * b⁻¹ = 1 := by
      rw [← hbdef]
      exact mul_inv_cancel₀ hb0.ne'
    have hleft : ∀ z : ℂ, z.re = σL → ‖K z‖ ≤ 162 * (1 + L) := by
      intro z hz
      rw [hnormK z, hz]
      have hnorm2 : 𝒜 ((σL - σR) * c) = b⁻¹ := by
        have h1 : (σL - σR) * c = -𝒞 b := by
          rw [hcdef, show σL - σR = -W from by rw [hWdef]; ring]
          field_simp
        rw [h1, 𝔟, 𝔆 hb0]
      rw [hnorm2]
      have hζ0b : ‖riemannZeta₀ z‖
          ≤ 13 * (1 + L) * (D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|)) := by
        have hq1 : (1:ℝ) ≤ (2 + |z.im|) ^ ((1:ℝ)/2 - σL) := by
          apply 𝓮 (by linarith [abs_nonneg z.im])
          rw [hσLdef]
          linarith [hiL0]
        have hζz : ‖riemannZeta z‖ ≤ 12 * (1 + L) * (2 + |z.im|) ^ ((1:ℝ)/2 - σL) := by
          have h := norm_zeta_le_left_edge (z := z)
            (by rw [hz]; exact hσLhalf) (by rw [hz]; exact hσL0)
          rw [hz, show 1 + 1/(-σL) = 1 + L from by
            rw [hσLdef, neg_neg, one_div_one_div, hLdef]] at h
          exact h
        have hinv : ‖(z-1)⁻¹‖ ≤ 1 := by
          rw [norm_inv]
          have hre : (z-1).re = σL - 1 := by
            rw [𝒦, 𝒭, hz]
          have hn : (1:ℝ) ≤ ‖z-1‖ := by
            calc (1:ℝ) ≤ 1 - σL := by linarith
              _ = |(z-1).re| := by
                  rw [hre, abs_of_nonpos (by linarith)]
                  ring
              _ ≤ ‖z-1‖ := 𝓌 _
          exact inv_le_one_of_one_le₀ hn
        have hζ0z : ‖riemannZeta₀ z‖ ≤ 13 * (1 + L) * (2 + |z.im|) ^ ((1:ℝ)/2 - σL) := by
          rw [hpole z (by rw [hz]; linarith)]
          calc ‖riemannZeta z - (z-1)⁻¹‖ ≤ ‖riemannZeta z‖ + ‖(z-1)⁻¹‖ := norm_sub_le _ _
            _ ≤ 12 * (1 + L) * (2 + |z.im|) ^ ((1:ℝ)/2 - σL) + 1 := add_le_add hζz hinv
            _ ≤ 12 * (1 + L) * (2 + |z.im|) ^ ((1:ℝ)/2 - σL)
                + (1 + L) * (2 + |z.im|) ^ ((1:ℝ)/2 - σL) := by
                nlinarith [hq1, h1L0]
            _ = 13 * (1 + L) * (2 + |z.im|) ^ ((1:ℝ)/2 - σL) := by ring
        have hE : (1:ℝ)/2 - σL = 1/2 + 1/L := by rw [hσLdef]; ring
        have hbase : (2 + |z.im|) ^ ((1:ℝ)/2 - σL)
            ≤ D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|) := by
          have hstep1 : 2 + |z.im| ≤ D * (1 + |z.im - s.im|) := by
            calc 2 + |z.im| ≤ (2 + |s.im|) * (1 + |z.im - s.im|) := two_add_abs_le_m6 z.im s.im
              _ = D * (1 + |z.im - s.im|) := by rw [hDdef]; ring
          have hexp0 : (0:ℝ) ≤ (1:ℝ)/2 - σL := by rw [hE]; positivity
          have hexple : (1:ℝ)/2 - σL ≤ 1 := by rw [hE]; linarith
          calc (2 + |z.im|) ^ ((1:ℝ)/2 - σL)
              ≤ (D * (1 + |z.im - s.im|)) ^ ((1:ℝ)/2 - σL) := 𝓧 (by positivity) hstep1 hexp0
            _ = D ^ ((1:ℝ)/2 - σL) * (1 + |z.im - s.im|) ^ ((1:ℝ)/2 - σL) := 𝔒 hD0.le (by positivity)
            _ ≤ D ^ ((1:ℝ)/2 - σL) * (1 + |z.im - s.im|) := by
                have h1v : (1:ℝ) ≤ 1 + |z.im - s.im| := by
                  linarith [abs_nonneg (z.im - s.im)]
                have h2v : (1 + |z.im - s.im|) ^ ((1:ℝ)/2 - σL)
                    ≤ (1 + |z.im - s.im|) ^ (1:ℝ) := 𝒡 h1v hexple
                rw [𝓩] at h2v
                exact mul_le_mul_of_nonneg_left h2v (𝒢 hD0.le _)
            _ = D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|) := by
                rw [hE, 𝓪 hD0]
        calc ‖riemannZeta₀ z‖
            ≤ 13 * (1 + L) * ((2 + |z.im|) ^ ((1:ℝ)/2 - σL)) := hζ0z
          _ ≤ 13 * (1 + L) * (D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|)) := by
              apply mul_le_mul_of_nonneg_left hbase
              nlinarith
      have hgauss : 𝒜 ((σL - s.re) ^ 2 - (z.im - s.im) ^ 2)
          ≤ 81 * 𝒜 (-(z.im - s.im) ^ 2) := by
        rw [show (σL - s.re) ^ 2 - (z.im - s.im) ^ 2
            = (σL - s.re) ^ 2 + -(z.im - s.im) ^ 2 from by ring, 𝒰]
        apply mul_le_mul_of_nonneg_right _ (𝒤 _).le
        calc 𝒜 ((σL - s.re) ^ 2) ≤ 𝒜 4 := by
              apply 𝒬.mpr
              nlinarith
          _ ≤ 81 := exp_four_le_m6
      have hA0 : (0:ℝ) ≤ 13 * 81 * (1 + L) * D ^ ((1:ℝ)/2) := by
        nlinarith
      calc ‖riemannZeta₀ z‖ * 𝒜 ((σL - s.re) ^ 2 - (z.im - s.im) ^ 2) * b⁻¹
          ≤ (13 * (1 + L) * (D ^ ((1:ℝ)/2) * D ^ ((1:ℝ)/L) * (1 + |z.im - s.im|))) *
              (81 * 𝒜 (-(z.im - s.im) ^ 2)) * b⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hb0.le)
            apply mul_le_mul hζ0b hgauss (𝒤 _).le
            have h0a : (0:ℝ) ≤ D ^ ((1:ℝ)/L) := 𝒢 hD0.le _
            have h0b : (0:ℝ) ≤ 1 + |z.im - s.im| := by
              linarith [abs_nonneg (z.im - s.im)]
            nlinarith [hDhalf0.le, mul_nonneg (mul_nonneg hDhalf0.le h0a) h0b]
        _ = 13 * 81 * (1 + L) * D ^ ((1:ℝ)/2) * (D ^ ((1:ℝ)/L)) *
              ((1 + |z.im - s.im|) * 𝒜 (-(z.im - s.im) ^ 2)) * b⁻¹ := by ring
        _ ≤ 13 * 81 * (1 + L) * D ^ ((1:ℝ)/2) * 3 * 3 * b⁻¹ := by
            apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr hb0.le)
            apply mul_le_mul (mul_le_mul_of_nonneg_left hD3 hA0)
              (one_add_abs_mul_exp_neg_sq_le_m6 _) (by positivity)
            nlinarith
        _ = 81 * (1 + L) * (117 * D ^ ((1:ℝ)/2) * b⁻¹) := by ring
        _ = 81 * (1 + L) := by rw [hcancel, mul_one]
        _ ≤ 162 * (1 + L) := by nlinarith
    have hgrowth : ∀ z ∈ 𝓇 ⁻¹' (Set.Ioo σL σR),
        ‖K z‖ ≤ (81 : ℝ) * (4 + |z.im|) ^ 3 := by
      intro z hz
      have hz1 : σL < z.re := hz.1
      have hz2 : z.re < σR := hz.2
      rw [hnormK z]
      have hζ0z : ‖riemannZeta₀ z‖ ≤ (4 + |z.im|) ^ 3 := by
        have h := norm_riemannZeta₀_le (z := z) (by linarith)
        have hz3 : ‖z‖ ≤ 4 + |z.im| := by
          have h1 := 𝒶 z
          have h2 : |z.re| ≤ 2 := by
            rw [abs_le]
            constructor <;> linarith
          linarith
        have hz4 : ‖z+1‖ ≤ 4 + |z.im| := by
          have h1 := 𝒶 (z+1)
          have h2 : |(z+1).re| ≤ 3 := by
            rw [𝓡, 𝒭, abs_le]
            constructor <;> linarith
          have h3 : (z+1).im = z.im := by
            rw [𝓫, 𝔂, add_zero]
          rw [h3] at h1
          linarith
        have h4u : (0:ℝ) < 4 + |z.im| := by positivity
        have hsq : ‖z‖ * ‖z+1‖ ≤ (4 + |z.im|)^2 := by
          calc ‖z‖ * ‖z+1‖ ≤ (4 + |z.im|) * (4 + |z.im|) :=
                mul_le_mul hz3 hz4 (norm_nonneg _) h4u.le
            _ = (4 + |z.im|)^2 := (sq _).symm
        have hcube : (4 + |z.im|)^2 ≤ (4 + |z.im|)^3 := by
          have h1 : (1:ℝ) ≤ 4 + |z.im| := by linarith [abs_nonneg z.im]
          calc (4 + |z.im|)^2 = (4 + |z.im|)^2 * 1 := (mul_one _).symm
            _ ≤ (4 + |z.im|)^2 * (4 + |z.im|) := by nlinarith
            _ = (4 + |z.im|)^3 := by ring
        calc ‖riemannZeta₀ z‖ ≤ 1/2 + ‖z‖ * ‖z+1‖ / 4 := h
          _ ≤ 1/2 + (4 + |z.im|)^2 / 4 := by linarith
          _ ≤ (4 + |z.im|)^2 := by nlinarith [sq_nonneg (4 + |z.im|), h4u]
          _ ≤ (4 + |z.im|)^3 := hcube
      have hgauss : 𝒜 ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ 81 := by
        calc 𝒜 ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) ≤ 𝒜 4 := by
              apply 𝒬.mpr
              nlinarith [sq_nonneg (z.im - s.im)]
          _ ≤ 81 := exp_four_le_m6
      have hnorm1 : 𝒜 ((z.re - σR) * c) ≤ 1 := by
        rw [show (1:ℝ) = 𝒜 0 from 𝓣.symm]
        apply 𝒬.mpr
        exact mul_nonpos_iff.mpr (Or.inr ⟨by linarith, hc0⟩)
      calc ‖riemannZeta₀ z‖ * 𝒜 ((z.re - s.re) ^ 2 - (z.im - s.im) ^ 2) * 𝒜 ((z.re - σR) * c)
          ≤ ((4 + |z.im|) ^ 3) * 81 * 1 := by
            apply mul_le_mul _ hnorm1 (𝒤 _).le (by positivity)
            exact mul_le_mul hζ0z hgauss (𝒤 _).le (by positivity)
        _ = 81 * (4 + |z.im|) ^ 3 := by ring
    have main : ‖K s‖ ≤ 162 * (1 + L) := by
      apply PhragmenLindelof.vertical_strip (a := σL) (b := σR) (C := 162 * (1 + L))
      · have hKd : Differentiable ℂ K := by
          apply Differentiable.mul
          · apply Differentiable.mul
            · exact differentiable_riemannZeta₀
            · apply 𝓙.comp
              fun_prop
          · apply 𝓙.comp
            fun_prop
        exact hKd.diffContOnCl
      · refine ⟨1, ?_, 𝒞 81 + 12, ?_⟩
        · rw [← hWdef, lt_div_iff₀ hW0]
          nlinarith [𝓱]
        · simpa only [one_mul] using isBigO_double_exp_m6 (by norm_num : (1:ℝ) ≤ 81) hgrowth
      · exact hleft
      · exact hright
      · linarith
      · exact hcase
    have hKs : ‖K s‖ = ‖riemannZeta₀ s‖ * 𝒜 ((s.re - σR) * c) := by
      rw [hnormK s, show (s.re - s.re) ^ 2 - (s.im - s.im) ^ 2 = 0 from by ring, 𝓣, mul_one]
    have hζ0s : ‖riemannZeta₀ s‖ = ‖K s‖ * 𝒜 ((σR - s.re) * c) := by
      rw [hKs, mul_assoc, ← 𝒰,
        show (s.re - σR) * c + (σR - s.re) * c = 0 from by ring, 𝓣, mul_one]
    set θ : ℝ := (σR - s.re) / W with hθdef
    have hθ0 : (0:ℝ) ≤ θ := div_nonneg (by linarith) hW0.le
    have hθ1 : θ ≤ 1 := by
      rw [hθdef, div_le_one hW0]
      linarith
    have hbθ : 𝒜 ((σR - s.re) * c) = b ^ θ := by
      rw [𝒪 hb0]
      congr 1
      rw [hcdef, hθdef]
      ring
    have hθhalf : θ/2 ≤ max ((1 - s.re)/2) 0 + 1/L := by
      have hexpand : θ/2 = (σR - s.re) / (W * 2) := by
        rw [hθdef, div_div]
      rcases le_total s.re 1 with hσle | hσge
      · rw [max_eq_left (by linarith : (0:ℝ) ≤ (1 - s.re)/2), hexpand,
          div_le_iff₀ (by linarith : (0:ℝ) < W * 2), hσRdef, hW]
        nlinarith [mul_nonneg hiL0.le (by linarith : (0:ℝ) ≤ 1 - s.re),
          sq_nonneg (1/L)]
      · rw [max_eq_right (by linarith : (1 - s.re)/2 ≤ 0), zero_add, hexpand,
          div_le_iff₀ (by linarith : (0:ℝ) < W * 2), hσRdef, hW]
        nlinarith [sq_nonneg (1/L)]
    have hbθle : b ^ θ ≤ 351 * D ^ (max ((1 - s.re)/2) 0) := by
      have h117 : (117:ℝ) ^ θ ≤ 117 := by
        calc (117:ℝ) ^ θ ≤ (117:ℝ) ^ (1:ℝ) := 𝒡 (by norm_num) hθ1
          _ = 117 := 𝓩 _
      have hsplit : b ^ θ = 117 ^ θ * (D ^ ((1:ℝ)/2)) ^ θ := by
        rw [hbdef, 𝔒 (by norm_num) (𝒢 hD0.le _)]
      have hDθ : (D ^ ((1:ℝ)/2)) ^ θ = D ^ (θ/2) := by
        rw [← 𝔀 hD0.le]
        congr 1
        ring
      calc b ^ θ = 117 ^ θ * (D ^ ((1:ℝ)/2)) ^ θ := hsplit
        _ ≤ 117 * D ^ (θ/2) := by
            rw [hDθ]
            exact mul_le_mul_of_nonneg_right h117 (𝒢 hD0.le _)
        _ ≤ 117 * D ^ (max ((1 - s.re)/2) 0 + 1/L) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact 𝒡 hD1 hθhalf
        _ = 117 * (D ^ (max ((1 - s.re)/2) 0) * D ^ ((1:ℝ)/L)) := by
            rw [𝓪 hD0]
        _ ≤ 117 * (D ^ (max ((1 - s.re)/2) 0) * 3) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact mul_le_mul_of_nonneg_left hD3 hDmax0
        _ = 351 * D ^ (max ((1 - s.re)/2) 0) := by ring
    calc ‖riemannZeta₀ s‖
        = ‖K s‖ * 𝒜 ((σR - s.re) * c) := hζ0s
      _ ≤ (162 * (1 + L)) * (351 * D ^ (max ((1 - s.re)/2) 0)) := by
          apply mul_le_mul main _ (𝒤 _).le (by positivity)
          rw [hbθ]
          exact hbθle
      _ = 56862 * (1 + L) * D ^ (max ((1 - s.re)/2) 0) := by ring
      _ ≤ 56862 * (3 * 𝒞 M) * D ^ (max ((1 - s.re)/2) 0) := by
          apply mul_le_mul_of_nonneg_right _ hDmax0
          apply mul_le_mul_of_nonneg_left h1L3logM (by norm_num)
      _ = 170586 * D ^ (max ((1 - s.re)/2) 0) * 𝒞 M := by ring
      _ ≤ 200000 * D ^ (max ((1 - s.re)/2) 0) * 𝒞 M := by
          nlinarith [mul_nonneg hDmax0 (by linarith : (0:ℝ) ≤ 𝒞 M)]
  ·
    have hσgt1 : 1 < s.re := lt_trans hσR1 hcase
    have hζ0s : ‖riemannZeta₀ s‖ ≤ 1 + 2*L := by
      rw [hpole s (by linarith)]
      have hζs : ‖riemannZeta s‖ ≤ 1 + L := by
        have h := norm_zeta_le_of_one_lt_re hσgt1
        have h2 : 1/(s.re - 1) ≤ L := by
          rw [div_le_iff₀ (by linarith : (0:ℝ) < s.re - 1)]
          have h3 : 1/L ≤ s.re - 1 := by
            have h4 : σR - 1 = 1/L := by rw [hσRdef]; ring
            linarith
          calc (1:ℝ) = L * (1/L) := by field_simp
            _ ≤ L * (s.re - 1) := mul_le_mul_of_nonneg_left h3 hL0.le
        linarith
      have hinv : ‖(s-1)⁻¹‖ ≤ L := by
        rw [norm_inv]
        have hre : 1/L ≤ (s-1).re := by
          rw [𝒦, 𝒭]
          have h4 : σR - 1 = 1/L := by rw [hσRdef]; ring
          linarith
        have hn : 1/L ≤ ‖s-1‖ := by
          calc 1/L ≤ (s-1).re := hre
            _ ≤ |(s-1).re| := le_abs_self _
            _ ≤ ‖s-1‖ := 𝓌 _
        have hn0 : (0:ℝ) < ‖s-1‖ := lt_of_lt_of_le hiL0 hn
        rw [inv_le_comm₀ hn0 hL0]
        calc L⁻¹ = 1/L := (one_div L).symm
          _ ≤ ‖s-1‖ := hn
      calc ‖riemannZeta s - (s-1)⁻¹‖ ≤ ‖riemannZeta s‖ + ‖(s-1)⁻¹‖ := norm_sub_le _ _
        _ ≤ (1 + L) + L := add_le_add hζs hinv
        _ = 1 + 2*L := by ring
    have hlogm0 : (0:ℝ) ≤ 𝒞 M := by linarith
    calc ‖riemannZeta₀ s‖ ≤ 1 + 2*L := hζ0s
      _ ≤ 6 * 𝒞 M := by rw [hLdef]; linarith
      _ ≤ 200000 * (D ^ (max ((1 - s.re)/2) 0) * 𝒞 M) := by nlinarith
      _ = 200000 * D ^ (max ((1 - s.re)/2) 0) * 𝒞 M := by ring
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem norm_riemannZeta_le_convexity {s : ℂ} (hσ1 : 1/200 ≤ s.re) (hσ2 : s.re ≤ 2) :
    ‖riemannZeta s‖
      ≤ 200000 * (|s.im| + 2) ^ (max ((1 - s.re)/2) 0) * 𝒞 (|s.im| + 3)
        + 200000 / ‖s - 1‖ := by
  rcases eq_or_ne s 1 with rfl | hs1
  ·
    have hLHS : ‖riemannZeta 1‖ ≤ 8 := by
      have hlogC : 𝒷 (4 * (π:ℂ)) = ((𝒞 (4*π) : ℝ) : ℂ) := by
        rw [show (4 * (π:ℂ)) = ((4*π : ℝ) : ℂ) from by push_cast; ring]
        exact (𝓲 (by positivity)).symm
      rw [riemannZeta_one, hlogC, ← ġ, norm_div, 𝒴, 𝒯]
      have hγu : 𝔚 < 2/3 :=
        Real.eulerMascheroniConstant_lt_two_thirds
      have hγl : (1:ℝ)/2 < 𝔚 :=
        Real.one_half_lt_eulerMascheroniConstant
      have hπ4 : π ≤ 4 := 𝔙
      have hπ3 : 3 < π := 𝓱
      have hl0 : (0:ℝ) ≤ 𝒞 (4*π) := 𝒿 (by nlinarith)
      have hlu : 𝒞 (4*π) ≤ 15 := by
        have := 𝓚 (show (0:ℝ) < 4*π by positivity)
        nlinarith
      have habs8 : |𝔚 - 𝒞 (4*π)| ≤ 16 := by
        rw [abs_le]
        constructor <;> nlinarith
      have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
      rw [h2]
      linarith
    have hRHS : (8:ℝ) ≤ 200000 * (|(1:ℂ).im| + 2) ^ (max ((1 - (1:ℂ).re)/2) 0)
        * 𝒞 (|(1:ℂ).im| + 3) + 200000 / ‖(1:ℂ) - 1‖ := by
      simp only [𝔂, 𝒭, abs_zero, zero_add]
      have hmax : max ((1 - (1:ℝ))/2) 0 = 0 := by norm_num
      rw [hmax, ā, sub_self, norm_zero, div_zero, add_zero, mul_one]
      have hlog : (1:ℝ) ≤ 𝒞 3 := by
        rw [𝔈 (by norm_num)]
        linarith [exp_one_le_three_m6]
      linarith
    linarith [hLHS, hRHS]
  ·
    have hd := norm_riemannZeta₀_le_convexity hσ1 hσ2
    have hs10 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have hn0 : (0:ℝ) < ‖s - 1‖ := norm_pos_iff.mpr hs10
    calc ‖riemannZeta s‖ = ‖(s-1)⁻¹ + riemannZeta₀ s‖ := by
          rw [← riemannZeta_eq_inv_sub_add hs1]
      _ ≤ ‖(s-1)⁻¹‖ + ‖riemannZeta₀ s‖ := norm_add_le _ _
      _ = 1/‖s-1‖ + ‖riemannZeta₀ s‖ := by rw [norm_inv, one_div]
      _ ≤ 200000/‖s-1‖ + 200000 * (|s.im| + 2) ^ (max ((1 - s.re)/2) 0)
            * 𝒞 (|s.im| + 3) := by
          apply add_le_add _ hd
          gcongr
          norm_num
      _ = 200000 * (|s.im| + 2) ^ (max ((1 - s.re)/2) 0) * 𝒞 (|s.im| + 3)
            + 200000 / ‖s-1‖ := by ring
end ZetaConvexity
section Principal
variable {N : ℕ} [NeZero N]
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem norm_LFunctionTrivChar_le_convexity {s : ℂ} (hs : s ≠ 1)
    (hσ1 : 1/200 ≤ s.re) (hσ2 : s.re ≤ 2) :
    ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s‖
      ≤ 200000 * 2 ^ N.primeFactors.card *
          (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
              * 𝒞 ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖) := by
  have hN1 : (1:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast 𝒲 (NeZero.ne N)
  have habs : (0:ℝ) ≤ |s.im| := abs_nonneg _
  have hfac := DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta (N := N) hs
  have hLerw : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s
      = (∏ p ∈ N.primeFactors, (1 - (p:ℂ) ^ (-s))) * riemannZeta s := hfac
  rw [hLerw, norm_mul]
  have hprod : ‖∏ p ∈ N.primeFactors, (1 - (p:ℂ) ^ (-s))‖ ≤ 2 ^ N.primeFactors.card := by
    have hcongr : (∏ p ∈ N.primeFactors, (1 - (p:ℂ) ^ (-s)))
        = ∏ p ∈ N.primeFactors, (1 - (1:ℂ) * (p:ℂ) ^ (-s)) := by
      apply 𝔥 rfl
      intro p _
      rw [one_mul]
    rw [hcongr]
    apply norm_prod_euler_factors_le (by linarith : (0:ℝ) ≤ s.re)
    intro p _
    rw [norm_one]
  have hmax0 : (0:ℝ) ≤ max ((1 - s.re)/2) 0 := le_max_right _ _
  have hDle : (|s.im| + 2) ^ (max ((1 - s.re)/2) 0)
      ≤ ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0) := by
    apply 𝓧 (by linarith) _ hmax0
    nlinarith
  have hlogle : 𝒞 (|s.im| + 3) ≤ 𝒞 ((N:ℝ) * (|s.im| + 3)) := by
    apply 𝓛 (by linarith)
    nlinarith
  have hlog0 : (0:ℝ) ≤ 𝒞 (|s.im| + 3) := by
    apply 𝒿
    linarith
  have hDpow0 : (0:ℝ) ≤ (|s.im| + 2) ^ (max ((1 - s.re)/2) 0) := 𝒢 (by linarith) _
  have hζ : ‖riemannZeta s‖
      ≤ 200000 * (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
          * 𝒞 ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖) := by
    have h := norm_riemannZeta_le_convexity hσ1 hσ2
    have hmono : 200000 * (|s.im| + 2) ^ (max ((1 - s.re)/2) 0) * 𝒞 (|s.im| + 3)
        ≤ 200000 * (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * 𝒞 ((N:ℝ) * (|s.im| + 3))) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul hDle hlogle hlog0 (𝒢 (by nlinarith) _)
    have hpole : (200000:ℝ) / ‖s - 1‖ = 200000 * (1 / ‖s - 1‖) := by ring
    calc ‖riemannZeta s‖
        ≤ 200000 * (|s.im| + 2) ^ (max ((1 - s.re)/2) 0) * 𝒞 (|s.im| + 3)
          + 200000 / ‖s - 1‖ := h
      _ ≤ 200000 * (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * 𝒞 ((N:ℝ) * (|s.im| + 3))) + 200000 * (1 / ‖s - 1‖) := by
          rw [← hpole]
          exact add_le_add hmono le_rfl
      _ = 200000 * (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * 𝒞 ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖) := by ring
  have hRHS0 : (0:ℝ) ≤ ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
      * 𝒞 ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖ := by
    apply add_nonneg
    · exact mul_nonneg (𝒢 (by nlinarith) _) (hlog0.trans hlogle)
    · positivity
  calc ‖∏ p ∈ N.primeFactors, (1 - (p:ℂ) ^ (-s))‖ * ‖riemannZeta s‖
      ≤ (2 ^ N.primeFactors.card : ℝ) *
          (200000 * (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
              * 𝒞 ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖)) := by
        apply mul_le_mul hprod hζ (norm_nonneg _) (by positivity)
    _ = 200000 * 2 ^ N.primeFactors.card *
          (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
              * 𝒞 ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖) := by ring
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem norm_LFunction_le_convexity_all (χ : DirichletCharacter ℂ N) {s : ℂ}
    (h : χ ≠ 1 ∨ s ≠ 1) (hσ1 : 1/200 ≤ s.re) (hσ2 : s.re ≤ 2) :
    ‖DirichletCharacter.LFunction χ s‖
      ≤ 200000 * 2 ^ N.primeFactors.card *
          (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
              * 𝒞 ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖) := by
  rcases eq_or_ne χ 1 with rfl | hχ
  · exact norm_LFunctionTrivChar_le_convexity
      (h.resolve_left (fun h' => h' rfl)) hσ1 hσ2
  · have hnp := norm_LFunction_le_convexity_nonprincipal hχ hσ1 hσ2
    have hN1 : (1:ℝ) ≤ (N:ℝ) := by
      exact_mod_cast 𝒲 (NeZero.ne N)
    have habs : (0:ℝ) ≤ |s.im| := abs_nonneg _
    have hpow0 : (0:ℝ) ≤ ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0) := 𝒢 (by nlinarith) _
    have hlog0 : (0:ℝ) ≤ 𝒞 ((N:ℝ) * (|s.im| + 3)) := by
      apply 𝒿
      nlinarith
    have hpole0 : (0:ℝ) ≤ 1 / ‖s - 1‖ := by positivity
    have h2ω : (0:ℝ) ≤ (2:ℝ) ^ N.primeFactors.card := by positivity
    calc ‖DirichletCharacter.LFunction χ s‖
        ≤ 100000 * 2 ^ N.primeFactors.card
            * ((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * 𝒞 ((N:ℝ) * (|s.im| + 3)) := hnp
      _ ≤ 200000 * 2 ^ N.primeFactors.card *
            (((N:ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
                * 𝒞 ((N:ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖) := by
          nlinarith [mul_nonneg (mul_nonneg h2ω hpow0) hlog0,
            mul_nonneg h2ω hpole0]
end Principal
end Carmichael
end
section
namespace Carmichael
open Complex MeasureTheory
open scoped Real
namespace DetectionShift
noncomputable def expNeg : ℝ → ℂ := fun x => ((𝒜 (-x) : ℝ) : ℂ)
lemma mellin_expNeg {s : ℂ} (hs : 0 < s.re) : mellin expNeg s = 𝒝 s := by
  have h : mellin expNeg s = 𝕦 s :=
    (congrFun ĸ s).symm
  rw [h, 𝕘 hs]
lemma mellinConvergent_expNeg {c : ℝ} (hc : 0 < c) :
    MellinConvergent expNeg (c : ℂ) := by
  have h := Ĺ (s := (c : ℂ)) (by simpa using hc)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro x hx
  simp only [expNeg, smul_eq_mul]
  ring
lemma continuous_Gamma_line' {c : ℝ} (hc : 0 < c) :
    Continuous (fun u : ℝ => 𝒝 ((c : ℂ) + (u : ℂ) * 𝒠)) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have hinner : Continuous (fun u : ℝ => ((c : ℂ) + (u : ℂ) * 𝒠)) := by fun_prop
  have hne : ∀ n : ℕ, ((c : ℂ) + (u : ℂ) * 𝒠) ≠ -n := by
    intro n hcontra
    have := congrArg 𝓇 hcontra
    simp at this
    linarith [𝒳 (α := ℝ) n]
  exact ContinuousAt.comp (f := fun u : ℝ => ((c : ℂ) + (u : ℂ) * 𝒠))
    (𝓐 _ hne).continuousAt hinner.continuousAt
lemma integrable_Gamma_line {c : ℝ} (hc1 : 1/100 ≤ c) (hc2 : c ≤ 3) :
    Integrable (fun u : ℝ => 𝒝 ((c : ℂ) + (u : ℂ) * 𝒠)) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have h1 : -(101/100 : ℝ) ≤ c := by linarith
  have h3 : (1:ℝ)/100 ≤ |c| := by rwa [abs_of_pos hc0]
  have h4 : (1:ℝ)/100 ≤ |c + 1| := by rw [abs_of_pos (by linarith)]; linarith
  refine Integrable.mono' (GammaStrip.integrable_norm_Gamma_line h1 hc2 h3 h4)
    (continuous_Gamma_line' hc0).aestronglyMeasurable ?_
  refine 𝒸 fun u => ?_
  have : (1 : ℝ) ≤ (1 + |u|) ^ 2 := by nlinarith [abs_nonneg u]
  nlinarith [norm_nonneg (𝒝 ((c : ℂ) + (u : ℂ) * 𝒠))]
lemma verticalIntegrable_mellin_expNeg {c : ℝ} (hc1 : 1/100 ≤ c) (hc2 : c ≤ 3) :
    ĵ (mellin expNeg) c := by
  have hc0 : (0 : ℝ) < c := by linarith
  refine (integrable_Gamma_line hc1 hc2).congr ?_
  refine 𝒸 fun u => ?_
  refine (mellin_expNeg ?_).symm
  simp [hc0]
theorem integral_Gamma_cpow_line {c : ℝ} (hc1 : 1/100 ≤ c) (hc2 : c ≤ 3) {y : ℝ} (hy : 0 < y) :
    ∫ u : ℝ, (y : ℂ) ^ (-((c : ℂ) + (u : ℂ) * 𝒠))
        * 𝒝 ((c : ℂ) + (u : ℂ) * 𝒠)
      = ((2 * π : ℝ) : ℂ) * ((𝒜 (-y) : ℝ) : ℂ) := by
  have hc0 : (0 : ℝ) < c := by linarith
  have hcont : Continuous expNeg := by
    unfold expNeg
    fun_prop
  have hkey : mellinInv c (mellin expNeg) y = expNeg y :=
    mellinInv_mellin_eq c expNeg hy (mellinConvergent_expNeg hc0)
      (verticalIntegrable_mellin_expNeg hc1 hc2) hcont.continuousAt
  rw [mellinInv] at hkey
  have hrw : ∀ u : ℝ, (y : ℂ) ^ (-((c : ℂ) + (u : ℂ) * 𝒠))
      • mellin expNeg ((c : ℂ) + (u : ℂ) * 𝒠)
      = (y : ℂ) ^ (-((c : ℂ) + (u : ℂ) * 𝒠))
        * 𝒝 ((c : ℂ) + (u : ℂ) * 𝒠) := by
    intro u
    rw [smul_eq_mul, mellin_expNeg (by simp [hc0])]
  simp only [hrw] at hkey
  set J : ℂ := ∫ u : ℝ, (y : ℂ) ^ (-((c : ℂ) + (u : ℂ) * 𝒠))
      * 𝒝 ((c : ℂ) + (u : ℂ) * 𝒠) with hJ
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have h2 : ((2 * π : ℝ) : ℂ) * (((1 : ℝ) / (2 * π) : ℝ) : ℂ) = 1 := by
    rw [← 𝔹, show (2 * π) * (1 / (2 * π)) = 1 from by field_simp]
    norm_num
  calc J = (((2 * π : ℝ) : ℂ) * (((1 : ℝ) / (2 * π) : ℝ) : ℂ)) * J := by rw [h2, one_mul]
    _ = ((2 * π : ℝ) : ℂ) * ((((1 : ℝ) / (2 * π) : ℝ) : ℂ) * J) := by ring
    _ = ((2 * π : ℝ) : ℂ) * ((𝒜 (-y) : ℝ) : ℂ) := by
        have hsm : (((1 : ℝ) / (2 * π) : ℝ) : ℂ) * J = ((1 : ℝ) / (2 * π)) • J :=
          Ğ.symm
        rw [hsm, hkey]
        rfl
open Detector
noncomputable def ectrInt {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) (c u : ℝ) : ℂ := 𝒝 ((c : ℂ) + (u : ℂ) * 𝒠)
    * (X : ℂ) ^ ((c : ℂ) + (u : ℂ) * 𝒠)
    * DirichletCharacter.LFunction χ (ρ + ((c : ℂ) + (u : ℂ) * 𝒠))
    * Mr χ z1 z2 r (ρ + ((c : ℂ) + (u : ℂ) * 𝒠))
lemma differentiable_cpow_neg {a : ℕ} (ha : a ≠ 0) :
    Differentiable ℂ (fun s : ℂ => ((a : ℕ) : ℂ) ^ (-s)) := by
  have ha0 : ((a : ℕ) : ℂ) ≠ 0 := by exact_mod_cast ha
  exact fun s => (differentiableAt_id.neg).const_cpow (Or.inl ha0)
lemma differentiable_eulerT {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℕ) :
    Differentiable ℂ (fun s : ℂ => eulerT χ s t) := by
  unfold eulerT
  refine Differentiable.fun_finsetProd ?_
  intro p hp
  have hp0 : p ≠ 0 := (Nat.pos_of_mem_primeFactors hp).ne'
  exact (differentiable_const 1).add
    ((differentiable_const _).mul (differentiable_cpow_neg hp0))
lemma differentiable_Mr {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (z1 z2 : ℝ)
    (r : ℕ) : Differentiable ℂ (fun s : ℂ => Mr χ z1 z2 r s) := by
  unfold Mr
  refine Differentiable.fun_sum ?_
  intro δ hδ
  have hδ0 : δ ≠ 0 := by
    have := (𝒵.mp hδ).1
    omega
  exact (((differentiable_const _).mul (differentiable_cpow_neg hδ0)).mul
    (differentiable_eulerT χ _))
noncomputable def Hfun {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) (w : ℂ) : ℂ :=
  (X : ℂ) ^ w * DirichletCharacter.LFunction χ (ρ + w) * Mr χ z1 z2 r (ρ + w)
noncomputable def Ghat {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) (w : ℂ) : ℂ := 𝒝 (w + 1) * dslope (Hfun χ z1 z2 X r ρ) 0 w
lemma differentiableAt_Hfun {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {X : ℝ} (hX : 0 < X) (z1 z2 : ℝ) (r : ℕ) (ρ : ℂ) {w : ℂ} (hw : ρ + w ≠ 1 ∨ χ ≠ 1) :
    DifferentiableAt ℂ (Hfun χ z1 z2 X r ρ) w := by
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (X : ℂ) ^ w) w :=
    differentiableAt_id.const_cpow (Or.inl hX0)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => DirichletCharacter.LFunction χ (ρ + w)) w :=
    (DirichletCharacter.differentiableAt_LFunction χ (ρ + w) hw).comp w
      ((differentiableAt_const ρ).add differentiableAt_id)
  have h3 : DifferentiableAt ℂ (fun w : ℂ => Mr χ z1 z2 r (ρ + w)) w :=
    ((differentiable_Mr χ z1 z2 r) (ρ + w)).comp w
      ((differentiableAt_const ρ).add differentiableAt_id)
  exact (h1.mul h2).mul h3
lemma differentiableAt_dslope_Hfun {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {X : ℝ} (hX : 0 < X) (z1 z2 : ℝ) (r : ℕ) {ρ : ℂ} (hρ : ρ ≠ 1 ∨ χ ≠ 1)
    {w : ℂ} (hw : ρ + w ≠ 1 ∨ χ ≠ 1) :
    DifferentiableAt ℂ (dslope (Hfun χ z1 z2 X r ρ) 0) w := by
  rcases eq_or_ne w 0 with rfl | hw0
  · set s : Set ℂ := {v | ρ + v ≠ 1 ∨ χ ≠ 1} with hs
    have hopen : IsOpen s := by
      rcases eq_or_ne χ 1 with hχ | hχ
      · have heq : s = {v : ℂ | ρ + v ≠ 1} := by ext v; simp [hs, hχ]
        rw [heq]
        exact isOpen_ne_fun (continuous_const.add continuous_id) continuous_const
      · have : s = Ę := by ext v; simp [hs, hχ]
        rw [this]; exact isOpen_univ
    have hmem : s ∈ nhds (0 : ℂ) := hopen.mem_nhds (by simpa [hs] using hρ)
    have h := (𝕄 (f := Hfun χ z1 z2 X r ρ) (s := s) (c := 0)
      hmem).mpr (fun v hv => (differentiableAt_Hfun χ hX z1 z2 r ρ hv).differentiableWithinAt)
    exact h.differentiableAt hmem
  · exact (differentiableAt_dslope_of_ne hw0).mpr (differentiableAt_Hfun χ hX z1 z2 r ρ hw)
lemma differentiableAt_Ghat {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {X : ℝ} (hX : 0 < X) (z1 z2 : ℝ) (r : ℕ) {ρ : ℂ} (hρ : ρ ≠ 1 ∨ χ ≠ 1)
    {w : ℂ} (hw : -1 < w.re) (hw' : ρ + w ≠ 1 ∨ χ ≠ 1) :
    DifferentiableAt ℂ (Ghat χ z1 z2 X r ρ) w := by
  have hne : ∀ n : ℕ, w + 1 ≠ -n := by
    intro n hcontra
    have := congrArg 𝓇 hcontra
    simp at this
    linarith [𝒳 (α := ℝ) n]
  have hΓ : DifferentiableAt ℂ (fun z : ℂ => 𝒝 (z + 1)) w :=
    (𝓐 _ hne).comp w (differentiableAt_id.add_const 1)
  exact hΓ.mul (differentiableAt_dslope_Hfun χ hX z1 z2 r hρ hw')
lemma Ghat_eq_of_ne {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (z1 z2 X : ℝ) (r : ℕ)
    {ρ : ℂ} (hρ : Hfun χ z1 z2 X r ρ 0 = 0) {w : ℂ} (hw : w ≠ 0) :
    Ghat χ z1 z2 X r ρ w = 𝒝 w * Hfun χ z1 z2 X r ρ w := by
  rw [Ghat, dslope_of_ne _ hw, slope_def_field, hρ, sub_zero, sub_zero, 𝓜 w hw]
  field_simp
lemma Hfun_zero_of_LFunction_eq_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) {ρ : ℂ} (hρ : DirichletCharacter.LFunction χ ρ = 0) :
    Hfun χ z1 z2 X r ρ 0 = 0 := by
  rw [Hfun, add_zero, hρ]
  simp
lemma prod_one_sub_inv_eq_totient_div (N : ℕ) [NeZero N] :
    ∏ p ∈ N.primeFactors, (1 - (p : ℂ)⁻¹) = (N.totient : ℂ) / N := by
  have h := Nat.totient_eq_mul_prod_factors N
  have h' : ((N.totient : ℚ) : ℂ)
      = (((N : ℚ) * ∏ p ∈ N.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℂ) := by rw [h]
  push_cast at h'
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  rw [h']
  field_simp
lemma LFunctionTrivChar₁_of_ne (N : ℕ) [NeZero N] {s : ℂ} (hs : s ≠ 1) :
    DirichletCharacter.LFunctionTrivChar₁ N s
      = (s - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) s := by
  simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
lemma LFunctionTrivChar₁_one (N : ℕ) [NeZero N] :
    DirichletCharacter.LFunctionTrivChar₁ N 1 = (N.totient : ℂ) / N := by
  simp only [DirichletCharacter.LFunctionTrivChar₁, Function.update_self]
  exact prod_one_sub_inv_eq_totient_div N
noncomputable def Hone (N : ℕ) [NeZero N] (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) (w : ℂ) : ℂ :=
  (X : ℂ) ^ w * DirichletCharacter.LFunctionTrivChar₁ N (ρ + w)
    * Mr (1 : DirichletCharacter ℂ N) z1 z2 r (ρ + w)
noncomputable def Gone (N : ℕ) [NeZero N] (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) (w : ℂ) : ℂ := 𝒝 (w + 1) * dslope (Hone N z1 z2 X r ρ) 0 w
lemma differentiable_Hone (N : ℕ) [NeZero N] (z1 z2 : ℝ) {X : ℝ} (hX : 0 < X) (r : ℕ)
    (ρ : ℂ) : Differentiable ℂ (Hone N z1 z2 X r ρ) := by
  have hX0 : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have h1 : Differentiable ℂ (fun w : ℂ => (X : ℂ) ^ w) := fun w =>
    differentiableAt_id.const_cpow (Or.inl hX0)
  have h2 : Differentiable ℂ (fun w : ℂ => DirichletCharacter.LFunctionTrivChar₁ N (ρ + w)) :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ N).comp
      ((differentiable_const ρ).add (differentiable_id (𝕜 := ℂ)))
  have h3 : Differentiable ℂ (fun w : ℂ => Mr (1 : DirichletCharacter ℂ N) z1 z2 r (ρ + w)) :=
    (differentiable_Mr _ z1 z2 r).comp ((differentiable_const ρ).add (differentiable_id (𝕜 := ℂ)))
  exact (h1.mul h2).mul h3
lemma Hone_eq_of_ne (N : ℕ) [NeZero N] (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) {w : ℂ}
    (hw : ρ + w ≠ 1) :
    Hone N z1 z2 X r ρ w = (ρ + w - 1) * Hfun (1 : DirichletCharacter ℂ N) z1 z2 X r ρ w := by
  rw [Hone, Hfun, LFunctionTrivChar₁_of_ne N hw]; ring
lemma Hone_zero (N : ℕ) [NeZero N] (z1 z2 X : ℝ) (r : ℕ) {ρ : ℂ} (hρ : ρ ≠ 1)
    (hLρ : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) ρ = 0) :
    Hone N z1 z2 X r ρ 0 = 0 := by
  rw [Hone, add_zero, LFunctionTrivChar₁_of_ne N hρ, hLρ]; simp
lemma Hone_at_pole (N : ℕ) [NeZero N] (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) :
    Hone N z1 z2 X r ρ (1 - ρ)
      = (X : ℂ) ^ ((1 : ℂ) - ρ) * ((N.totient : ℂ) / N)
          * Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1 := by
  rw [Hone, show ρ + (1 - ρ) = 1 from by ring, LFunctionTrivChar₁_one]
lemma differentiableAt_Gone (N : ℕ) [NeZero N] (z1 z2 : ℝ) {X : ℝ} (hX : 0 < X) (r : ℕ)
    (ρ : ℂ) {w : ℂ} (hw : -1 < w.re) : DifferentiableAt ℂ (Gone N z1 z2 X r ρ) w := by
  have hne : ∀ n : ℕ, w + 1 ≠ -n := by
    intro n hcontra
    have := congrArg 𝓇 hcontra
    simp at this
    linarith [𝒳 (α := ℝ) n]
  have hΓ : DifferentiableAt ℂ (fun z : ℂ => 𝒝 (z + 1)) w :=
    (𝓐 _ hne).comp w (differentiableAt_id.add_const 1)
  have hd : Differentiable ℂ (dslope (Hone N z1 z2 X r ρ) 0) := by
    have h := (𝕄 (f := Hone N z1 z2 X r ρ)
      (s := (Ę : Set ℂ)) (c := 0) 𝖊).mpr
        (differentiable_Hone N z1 z2 hX r ρ).differentiableOn
    intro v
    exact h.differentiableAt 𝖊
  exact hΓ.mul (hd w)
lemma Gone_eq_of_ne (N : ℕ) [NeZero N] (z1 z2 X : ℝ) (r : ℕ) {ρ : ℂ}
    (hH0 : Hone N z1 z2 X r ρ 0 = 0) {w : ℂ} (hw : w ≠ 0) :
    Gone N z1 z2 X r ρ w = 𝒝 w * Hone N z1 z2 X r ρ w := by
  rw [Gone, dslope_of_ne _ hw, slope_def_field, hH0, sub_zero, sub_zero, 𝓜 w hw]
  field_simp
lemma ofReal_div_cpow {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    ((a / b : ℝ) : ℂ) ^ w = (a : ℂ) ^ w / (b : ℂ) ^ w := by
  rw [𝓓 (by exact_mod_cast (div_pos ha hb).ne'), 𝓓 (by exact_mod_cast ha.ne'), 𝓓 (by exact_mod_cast hb.ne'), ← ī]
  congr 1
  rw [← 𝓲 (div_pos ha hb).le, ← 𝓲 ha.le,
    ← 𝓲 hb.le, 𝔯 ha.ne' hb.ne']
  push_cast
  ring
lemma ectrInt_eq_Gamma_mul_Hfun {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) (c u : ℝ) :
    ectrInt χ z1 z2 X r ρ c u
      = 𝒝 ((c : ℂ) + (u : ℂ) * 𝒠)
        * Hfun χ z1 z2 X r ρ ((c : ℂ) + (u : ℂ) * 𝒠) := by
  rw [ectrInt, Hfun]; ring
noncomputable def Fterm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) (n : ℕ) (u : ℝ) : ℂ :=
  ((bvA z1 z2 n * psi r n : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ)
    * (((n : ℝ) / X : ℝ) : ℂ) ^ (-((3 : ℂ) + (u : ℂ) * 𝒠))
    * 𝒝 ((3 : ℂ) + (u : ℂ) * 𝒠)
noncomputable def Sterm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) (n : ℕ) : ℂ :=
  ((bvA z1 z2 n * psi r n : ℝ) : ℂ) * χ n
    * ((𝒜 (-(n : ℝ) / X) : ℝ) : ℂ) * (n : ℂ) ^ (-ρ)
lemma bvA_zero (z1 z2 : ℝ) : bvA z1 z2 0 = 0 := by simp [bvA]
lemma Fterm_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) (u : ℝ) :
    Fterm χ z1 z2 X r ρ 0 u = 0 := by
  simp [Fterm, bvA_zero]
lemma Sterm_zero {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) (ρ : ℂ) :
    Sterm χ z1 z2 X r ρ 0 = 0 := by
  simp [Sterm, bvA_zero]
lemma norm_Fterm_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2) (hX : 0 < X) {r : ℕ} (hr : r ≠ 0)
    {ρ : ℂ} (hβ : 0 ≤ ρ.re) (n : ℕ) (u : ℝ) :
    ‖Fterm χ z1 z2 X r ρ n u‖
      ≤ ((r : ℝ) * X ^ 3 * ((n : ℝ) ^ 2)⁻¹)
        * ‖𝒝 ((3 : ℂ) + (u : ℂ) * 𝒠)‖ := by
  rcases 𝓂 n with rfl | hn
  · simp [Fterm, bvA_zero]
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Fterm, norm_mul, norm_mul, norm_mul, norm_mul]
  have h1 : ‖((bvA z1 z2 n * psi r n : ℝ) : ℂ)‖ ≤ (n : ℝ) * r := by
    rw [𝒴, 𝒯, abs_mul]
    exact mul_le_mul (abs_bvA_le hz1 hz12 n) (abs_psi_le hr n) (abs_nonneg _)
      (le_trans zero_le_one hn1)
  have h2 : ‖χ ((n : ℕ) : ZMod N)‖ ≤ 1 := χ.norm_le_one _
  have h3 : ‖((n : ℕ) : ℂ) ^ (-ρ)‖ ≤ 1 := by
    rw [𝓄 hn]
    exact 𝒹 hn1 (by simp [hβ])
  have h4 : ‖(((n : ℝ) / X : ℝ) : ℂ) ^ (-((3 : ℂ) + (u : ℂ) * 𝒠))‖
      = X ^ 3 * ((n : ℝ) ^ 2)⁻¹ * (n : ℝ)⁻¹ := by
    rw [𝒨 (by positivity)]
    have hre : (-((3 : ℂ) + (u : ℂ) * 𝒠)).re = -3 := by simp
    rw [hre, 𝔨 (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) from by norm_num, 𝓦, div_pow]
    field_simp
  have hnn : (0 : ℝ) ≤ (n : ℝ) * r := by positivity
  calc ‖((bvA z1 z2 n * psi r n : ℝ) : ℂ)‖ * ‖χ ((n : ℕ) : ZMod N)‖
        * ‖((n : ℕ) : ℂ) ^ (-ρ)‖
        * ‖(((n : ℝ) / X : ℝ) : ℂ) ^ (-((3 : ℂ) + (u : ℂ) * 𝒠))‖
        * ‖𝒝 ((3 : ℂ) + (u : ℂ) * 𝒠)‖
      ≤ ((n : ℝ) * r) * 1 * 1 * (X ^ 3 * ((n : ℝ) ^ 2)⁻¹ * (n : ℝ)⁻¹)
        * ‖𝒝 ((3 : ℂ) + (u : ℂ) * 𝒠)‖ := by
        rw [h4]
        gcongr
    _ = ((r : ℝ) * X ^ 3 * ((n : ℝ) ^ 2)⁻¹)
        * ‖𝒝 ((3 : ℂ) + (u : ℂ) * 𝒠)‖ := by
        have hne : (n : ℝ) ≠ 0 := hn0.ne'
        field_simp
lemma integral_Gamma_cpow_line_three {y : ℝ} (hy : 0 < y) :
    ∫ u : ℝ, (y : ℂ) ^ (-((3 : ℂ) + (u : ℂ) * 𝒠))
        * 𝒝 ((3 : ℂ) + (u : ℂ) * 𝒠)
      = ((2 * π : ℝ) : ℂ) * ((𝒜 (-y) : ℝ) : ℂ) := by
  have h := integral_Gamma_cpow_line (c := 3) (by norm_num) (by norm_num) hy
  simpa only [ģ] using h
lemma continuous_Fterm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 : ℝ) {X : ℝ} (hX : 0 < X) (r : ℕ) (ρ : ℂ) (n : ℕ) :
    Continuous (fun u : ℝ => Fterm χ z1 z2 X r ρ n u) := by
  rcases 𝓂 n with rfl | hn
  · simpa [Fterm, bvA_zero] using continuous_const
  have hy : (0 : ℝ) < (n : ℝ) / X := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    positivity
  have hyc : (((n : ℝ) / X : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have hG : Continuous (fun u : ℝ => 𝒝 ((3 : ℂ) + (u : ℂ) * 𝒠)) := by
    have := continuous_Gamma_line' (c := 3) (by norm_num)
    simpa using this
  have hc : Continuous (fun u : ℝ =>
      (((n : ℝ) / X : ℝ) : ℂ) ^ (-((3 : ℂ) + (u : ℂ) * 𝒠))) := by
    have hinner : Continuous (fun u : ℝ => -((3 : ℂ) + (u : ℂ) * 𝒠)) := by fun_prop
    exact hinner.const_cpow (Or.inl hyc)
  unfold Fterm
  exact (((continuous_const.mul continuous_const).mul continuous_const).mul hc).mul hG
lemma integrable_Fterm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2) (hX : 0 < X) {r : ℕ} (hr : r ≠ 0)
    {ρ : ℂ} (hβ : 0 ≤ ρ.re) (n : ℕ) :
    Integrable (fun u : ℝ => Fterm χ z1 z2 X r ρ n u) := by
  have hΓ : Integrable (fun u : ℝ => ‖𝒝 ((3 : ℂ) + (u : ℂ) * 𝒠)‖) := by
    have := (integrable_Gamma_line (c := 3) (by norm_num) le_rfl).norm
    simpa using this
  refine Integrable.mono' (hΓ.const_mul ((r : ℝ) * X ^ 3 * ((n : ℝ) ^ 2)⁻¹))
    (continuous_Fterm χ z1 z2 hX r ρ n).aestronglyMeasurable
    (𝒸 fun u => ?_)
  exact norm_Fterm_le χ hz1 hz12 hX hr hβ n u
lemma integral_Fterm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 : ℝ) {X : ℝ} (hX : 0 < X) (r : ℕ) (ρ : ℂ) {n : ℕ} (hn : 0 < n) :
    ∫ u : ℝ, Fterm χ z1 z2 X r ρ n u
      = ((2 * π : ℝ) : ℂ) * Sterm χ z1 z2 X r ρ n := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hy : (0 : ℝ) < (n : ℝ) / X := by positivity
  set K : ℂ := ((bvA z1 z2 n * psi r n : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ) with hK
  have hrw : ∀ u : ℝ, Fterm χ z1 z2 X r ρ n u
      = K * ((((n : ℝ) / X : ℝ) : ℂ) ^ (-((3 : ℂ) + (u : ℂ) * 𝒠))
        * 𝒝 ((3 : ℂ) + (u : ℂ) * 𝒠)) := by
    intro u; rw [Fterm, hK]; ring
  simp only [hrw]
  rw [integral_const_mul, integral_Gamma_cpow_line_three hy]
  rw [hK, Sterm]
  have hexp : ((𝒜 (-((n : ℝ) / X)) : ℝ) : ℂ)
      = ((𝒜 (-(n : ℝ) / X) : ℝ) : ℂ) := by
    congr 2
    ring
  rw [hexp]
  ring
lemma Fterm_eq_term {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 : ℝ) {X : ℝ} (hX : 0 < X) (r : ℕ) (ρ : ℂ) (u : ℝ) (n : ℕ) :
    Fterm χ z1 z2 X r ρ n u
      = (𝒝 ((3 : ℂ) + (u : ℂ) * 𝒠)
          * (X : ℂ) ^ ((3 : ℂ) + (u : ℂ) * 𝒠))
        * LSeries.term (fun m => ((bvA z1 z2 m * psi r m : ℝ) : ℂ) * χ m)
            (ρ + ((3 : ℂ) + (u : ℂ) * 𝒠)) n := by
  rcases 𝓂 n with rfl | hn
  · rw [Fterm_zero, LSeries.term_zero, mul_zero]
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX.ne'
  have hpn : ∀ y : ℂ, (n : ℂ) ^ y ≠ 0 := fun y => by
    rw [𝓓 hnc]; exact 𝕮 _
  have hpX : ∀ y : ℂ, (X : ℂ) ^ y ≠ 0 := fun y => by
    rw [𝓓 hXc]; exact 𝕮 _
  have hsplit2 : (n : ℂ) ^ (ρ + ((3 : ℂ) + (u : ℂ) * 𝒠))
      = (n : ℂ) ^ ρ * (n : ℂ) ^ ((3 : ℂ) + (u : ℂ) * 𝒠) := 𝖂 _ _ hnc
  rw [LSeries.term_of_ne_zero (by omega : n ≠ 0), Fterm, ofReal_div_cpow hn0 hX,
    show (((n : ℕ) : ℝ) : ℂ) = ((n : ℕ) : ℂ) from by push_cast; ring, 𝓹, 𝓹, 𝓹, hsplit2,
    div_eq_mul_inv, div_eq_mul_inv, inv_inv, mul_inv]
  ring
lemma tsum_Fterm {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 ≤ z2) (hX : 0 < X)
    {r : ℕ} (hr : Squarefree r) {ρ : ℂ} (hβ : 0 ≤ ρ.re) (u : ℝ) :
    ∑' n : ℕ, Fterm χ z1 z2 X r ρ n u = ectrInt χ z1 z2 X r ρ 3 u := by
  simp only [Fterm_eq_term χ z1 z2 hX r ρ u]
  rw [tsum_mul_left]
  have hs : 1 < (ρ + ((3 : ℂ) + (u : ℂ) * 𝒠)).re := by
    simp only [𝓡, 𝓈, 𝓖, 𝕠, 𝕡, 𝓎]
    norm_num
    linarith
  have hL : ∑' n : ℕ, LSeries.term (fun m => ((bvA z1 z2 m * psi r m : ℝ) : ℂ) * χ m)
      (ρ + ((3 : ℂ) + (u : ℂ) * 𝒠)) n
      = χ.LFunction (ρ + ((3 : ℂ) + (u : ℂ) * 𝒠))
        * Mr χ z1 z2 r (ρ + ((3 : ℂ) + (u : ℂ) * 𝒠)) :=
    LSeries_bvA_psi_eq_LFunction_mul_Mr hr hz1 hz12 χ hs
  rw [hL, ectrInt]
  norm_num
  ring
theorem anchor_identity {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2) (hX : 0 < X)
    {r : ℕ} (hr : Squarefree r) {ρ : ℂ} (hβ : 0 ≤ ρ.re) :
    ∑' n : ℕ, Sterm χ z1 z2 X r ρ n
      = (((1 / (2 * π) : ℝ)) : ℂ) * ∫ u : ℝ, ectrInt χ z1 z2 X r ρ 3 u := by
  have hr0 : r ≠ 0 := hr.ne_zero
  have hΓnorm : Integrable (fun u : ℝ => ‖𝒝 ((3 : ℂ) + (u : ℂ) * 𝒠)‖) := by
    have := (integrable_Gamma_line (c := 3) (by norm_num) le_rfl).norm
    simpa using this
  set CG : ℝ := ∫ u : ℝ, ‖𝒝 ((3 : ℂ) + (u : ℂ) * 𝒠)‖ with hCG
  have hCG0 : 0 ≤ CG := integral_nonneg fun u => norm_nonneg _
  have hbnd : ∀ n : ℕ, ∫ u : ℝ, ‖Fterm χ z1 z2 X r ρ n u‖
      ≤ ((r : ℝ) * X ^ 3 * ((n : ℝ) ^ 2)⁻¹) * CG := by
    intro n
    have hmaj : Integrable (fun u : ℝ => ((r : ℝ) * X ^ 3 * ((n : ℝ) ^ 2)⁻¹)
        * ‖𝒝 ((3 : ℂ) + (u : ℂ) * 𝒠)‖) := hΓnorm.const_mul _
    calc ∫ u : ℝ, ‖Fterm χ z1 z2 X r ρ n u‖
        ≤ ∫ u : ℝ, ((r : ℝ) * X ^ 3 * ((n : ℝ) ^ 2)⁻¹)
            * ‖𝒝 ((3 : ℂ) + (u : ℂ) * 𝒠)‖ :=
          integral_mono_of_nonneg (𝒸 fun u => norm_nonneg _) hmaj
            (𝒸 fun u => norm_Fterm_le χ hz1 hz12 hX hr0 hβ n u)
      _ = ((r : ℝ) * X ^ 3 * ((n : ℝ) ^ 2)⁻¹) * CG := integral_const_mul _ _
  have hsummable : Summable fun n : ℕ => ∫ u : ℝ, ‖Fterm χ z1 z2 X r ρ n u‖ := by
    refine Summable.of_nonneg_of_le
      (fun n => integral_nonneg fun u => norm_nonneg _) hbnd ?_
    have hb : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) := by
      simp
    have := (hb.mul_left ((r : ℝ) * X ^ 3)).mul_right CG
    refine this.congr fun n => ?_
    ring
  have hswap : ∑' n : ℕ, (∫ u : ℝ, Fterm χ z1 z2 X r ρ n u)
      = ∫ u : ℝ, ∑' n : ℕ, Fterm χ z1 z2 X r ρ n u :=
    integral_tsum_of_summable_integral_norm
      (fun n => integrable_Fterm χ hz1 hz12 hX hr0 hβ n) hsummable
  have hinner : ∀ u : ℝ, ∑' n : ℕ, Fterm χ z1 z2 X r ρ n u = ectrInt χ z1 z2 X r ρ 3 u :=
    fun u => tsum_Fterm χ hz1 hz12.le hX hr hβ u
  simp only [hinner] at hswap
  have hval : ∀ n : ℕ, (∫ u : ℝ, Fterm χ z1 z2 X r ρ n u)
      = ((2 * π : ℝ) : ℂ) * Sterm χ z1 z2 X r ρ n := by
    intro n
    rcases 𝓂 n with rfl | hn
    · simp [Fterm_zero, Sterm_zero]
    · exact integral_Fterm χ z1 z2 hX r ρ hn
  simp only [hval, tsum_mul_left] at hswap
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hne : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  rw [← hswap]
  rw [show (((1 / (2 * π) : ℝ)) : ℂ) = (((2 * π : ℝ) : ℂ))⁻¹ from by
    rw [𝕵, 𝔜, one_div]]
  field_simp
lemma continuous_Ghat_line {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {X : ℝ} (hX : 0 < X) (z1 z2 : ℝ) (r : ℕ) {ρ : ℂ} (hρ : ρ ≠ 1 ∨ χ ≠ 1)
    {a : ℝ} (ha : -1 < a) (ha' : ρ.re + a ≠ 1) :
    Continuous (fun u : ℝ => Ghat χ z1 z2 X r ρ ((a : ℂ) + (u : ℂ) * 𝒠)) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have hinner : Continuous (fun u : ℝ => ((a : ℂ) + (u : ℂ) * 𝒠)) := by fun_prop
  have hre : (((a : ℂ) + (u : ℂ) * 𝒠)).re = a := by simp
  have hne : ρ + ((a : ℂ) + (u : ℂ) * 𝒠) ≠ 1 := by
    intro h
    have := congrArg 𝓇 h
    simp only [𝓡, hre, 𝒭] at this
    exact ha' this
  exact ContinuousAt.comp (f := fun u : ℝ => ((a : ℂ) + (u : ℂ) * 𝒠))
    (differentiableAt_Ghat χ hX z1 z2 r hρ (by rw [hre]; exact ha) (Or.inl hne)).continuousAt
    hinner.continuousAt
theorem rectInt_cauchy_on {f : ℂ → ℂ} {z w p : ℂ}
    (hf : ∀ x ∈ 𝓻 z.re w.re ×ℂ 𝓻 z.im w.im, DifferentiableAt ℂ f x)
    (h1 : z.re < p.re) (h2 : p.re < w.re) (h3 : z.im < p.im) (h4 : p.im < w.im) :
    rectInt (fun s => f s / (s - p)) z w = 2 * π * 𝒠 * f p := by
  have hpf : p ∉ rectFrame z w := notMem_rectFrame h1 h2 h3 h4
  have hne : ∀ s ∈ rectFrame z w, s ≠ p := fun s hs h => hpf (h ▸ hs)
  have hrect_nhds : (𝓻 z.re w.re ×ℂ 𝓻 z.im w.im) ∈ nhds p := by
    have hopen : IsOpen (Set.Ioo z.re w.re ×ℂ Set.Ioo z.im w.im) :=
      isOpen_Ioo.reProdIm isOpen_Ioo
    refine Filter.mem_of_superset (hopen.mem_nhds ?_) ?_
    · exact 𝓢.mpr ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · intro x hx
      rw [𝓢] at hx ⊢
      rw [𝔋 (h1.le.trans h2.le), 𝔋 (h3.le.trans h4.le)]
      exact ⟨𝓨 hx.1, 𝓨 hx.2⟩
  have key : ∀ s ∈ rectFrame z w, f s / (s - p) = f p * (s - p)⁻¹ + dslope f p s := by
    intro s hs
    rw [dslope_of_ne f (hne s hs), slope_def_field]
    have h0 : s - p ≠ 0 := sub_ne_zero.mpr (hne s hs)
    field_simp
    ring
  have cont1 : ContinuousOn (fun s : ℂ => f p * (s - p)⁻¹) (rectFrame z w) := by
    apply continuousOn_const.mul
    apply ContinuousOn.inv₀ ((continuousOn_id.sub continuousOn_const))
    intro s hs
    exact sub_ne_zero.mpr (hne s hs)
  have hpmem : p ∈ 𝓻 z.re w.re ×ℂ 𝓻 z.im w.im := mem_of_mem_nhds hrect_nhds
  have cont2full : ContinuousOn (dslope f p) (𝓻 z.re w.re ×ℂ 𝓻 z.im w.im) := by
    rw [continuousOn_dslope hrect_nhds]
    exact ⟨fun x hx => (hf x hx).continuousAt.continuousWithinAt, hf p hpmem⟩
  have cont2 : ContinuousOn (dslope f p) (rectFrame z w) :=
    cont2full.mono (rectFrame_subset z w)
  have hds0 : rectInt (dslope f p) z w = 0 := by
    apply rectInt_eq_zero {p} (Set.countable_singleton p)
    · exact cont2full
    · intro x hx
      have hxp : x ≠ p := by
        intro h
        exact hx.2 (h ▸ rfl)
      have hxmem : x ∈ 𝓻 z.re w.re ×ℂ 𝓻 z.im w.im := by
        have hx1 := hx.1
        rw [𝓢] at hx1 ⊢
        rw [min_eq_left (h1.le.trans h2.le), max_eq_right (h1.le.trans h2.le),
          min_eq_left (h3.le.trans h4.le), max_eq_right (h3.le.trans h4.le)] at hx1
        rw [𝔋 (h1.le.trans h2.le), 𝔋 (h3.le.trans h4.le)]
        exact ⟨𝓨 hx1.1, 𝓨 hx1.2⟩
      exact (differentiableAt_dslope_of_ne hxp).mpr (hf x hxmem)
  rw [rectInt_congr key, rectInt_add cont1 cont2, hds0, add_zero,
    rectInt_const_mul, rectInt_inv_sub_pole h1 h2 h3 h4]
  ring
lemma rectInt_coord (f : ℂ → ℂ) (a b T₁ T₂ : ℝ) :
    rectInt f ((a : ℂ) + (T₁ : ℂ) * 𝒠) ((b : ℂ) + (T₂ : ℂ) * 𝒠)
      = (∫ x : ℝ in a..b, f ((x : ℂ) + (T₁ : ℂ) * 𝒠))
        - (∫ x : ℝ in a..b, f ((x : ℂ) + (T₂ : ℂ) * 𝒠))
        + 𝒠 • (∫ y : ℝ in T₁..T₂, f ((b : ℂ) + (y : ℂ) * 𝒠))
        - 𝒠 • (∫ y : ℝ in T₁..T₂, f ((a : ℂ) + (y : ℂ) * 𝒠)) := by
  simp [rectInt]
open Filter Topology in
theorem shift_lines_residue {f : ℂ → ℂ} {a b T₀ : ℝ} {K : ℂ}
    (hrect : ∀ T : ℝ, T₀ ≤ T →
      rectInt f ((a : ℂ) + ((-T : ℝ) : ℂ) * 𝒠)
        ((b : ℂ) + ((T : ℝ) : ℂ) * 𝒠) = K)
    (hia : Integrable (fun u : ℝ => f ((a : ℂ) + (u : ℂ) * 𝒠)))
    (hib : Integrable (fun u : ℝ => f ((b : ℂ) + (u : ℂ) * 𝒠)))
    (htop : Tendsto (fun T : ℝ => ∫ x in a..b, f ((x : ℂ) + ((T : ℝ) : ℂ) * 𝒠))
      atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ => ∫ x in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * 𝒠))
      atTop (𝓝 0)) :
    (∫ u : ℝ, f ((b : ℂ) + (u : ℂ) * 𝒠))
      - (∫ u : ℝ, f ((a : ℂ) + (u : ℂ) * 𝒠)) = -𝒠 * K := by
  have hrect' : ∀ T : ℝ, T₀ ≤ T →
      (∫ x in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * 𝒠))
        - (∫ x in a..b, f ((x : ℂ) + ((T : ℝ) : ℂ) * 𝒠))
        + 𝒠 • (∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * 𝒠))
        - 𝒠 • (∫ y in (-T)..T, f ((a : ℂ) + (y : ℂ) * 𝒠)) = K := by
    intro T hT
    have h := hrect T hT
    rwa [rectInt_coord] at h
  have hL : Tendsto (fun T : ℝ => ∫ y in (-T)..T, f ((a : ℂ) + (y : ℂ) * 𝒠))
      atTop (𝓝 (∫ u : ℝ, f ((a : ℂ) + (u : ℂ) * 𝒠))) :=
    intervalIntegral_tendsto_integral hia tendsto_neg_atTop_atBot tendsto_id
  have hR : Tendsto (fun T : ℝ => ∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * 𝒠))
      atTop (𝓝 (∫ u : ℝ, f ((b : ℂ) + (u : ℂ) * 𝒠))) :=
    intervalIntegral_tendsto_integral hib tendsto_neg_atTop_atBot tendsto_id
  have hcomb : Tendsto (fun T : ℝ =>
      (∫ x in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * 𝒠))
        - (∫ x in a..b, f ((x : ℂ) + ((T : ℝ) : ℂ) * 𝒠))
        + 𝒠 • (∫ y in (-T)..T, f ((b : ℂ) + (y : ℂ) * 𝒠))
        - 𝒠 • (∫ y in (-T)..T, f ((a : ℂ) + (y : ℂ) * 𝒠)))
      atTop (𝓝 (0 - 0 + 𝒠 • (∫ u : ℝ, f ((b : ℂ) + (u : ℂ) * 𝒠))
        - 𝒠 • (∫ u : ℝ, f ((a : ℂ) + (u : ℂ) * 𝒠)))) :=
    ((hbot.sub htop).add (hR.const_smul 𝒠)).sub (hL.const_smul 𝒠)
  have hconst : Tendsto (fun _ : ℝ => K) atTop (𝓝 K) := tendsto_const_nhds
  have hlim := tendsto_nhds_unique
    (hcomb.congr' (by filter_upwards [eventually_ge_atTop T₀] with T hT using hrect' T hT))
    hconst
  simp only [smul_eq_mul, sub_zero] at hlim
  set R := ∫ u : ℝ, f ((b : ℂ) + (u : ℂ) * 𝒠)
  set L := ∫ u : ℝ, f ((a : ℂ) + (u : ℂ) * 𝒠)
  have hIK : 𝒠 * (R - L) = K := by rw [mul_sub]; linear_combination hlim
  calc R - L = -𝒠 * (𝒠 * (R - L)) := by
        rw [← mul_assoc, neg_mul, 𝖉, neg_neg, one_mul]
    _ = -𝒠 * K := by rw [hIK]
open Filter Topology in
theorem shift_lines {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hdiff : ∀ w : ℂ, a ≤ w.re → w.re ≤ b → DifferentiableAt ℂ f w)
    (hia : Integrable (fun u : ℝ => f ((a : ℂ) + (u : ℂ) * 𝒠)))
    (hib : Integrable (fun u : ℝ => f ((b : ℂ) + (u : ℂ) * 𝒠)))
    (htop : Tendsto (fun T : ℝ => ∫ x in a..b, f ((x : ℂ) + ((T : ℝ) : ℂ) * 𝒠))
      atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ => ∫ x in a..b, f ((x : ℂ) + ((-T : ℝ) : ℂ) * 𝒠))
      atTop (𝓝 0)) :
    ∫ u : ℝ, f ((a : ℂ) + (u : ℂ) * 𝒠)
      = ∫ u : ℝ, f ((b : ℂ) + (u : ℂ) * 𝒠) := by
  have hrect : ∀ T : ℝ, (0 : ℝ) ≤ T →
      rectInt f ((a : ℂ) + ((-T : ℝ) : ℂ) * 𝒠)
        ((b : ℂ) + ((T : ℝ) : ℂ) * 𝒠) = 0 := by
    intro T _
    set z : ℂ := (a : ℂ) + ((-T : ℝ) : ℂ) * 𝒠 with hz
    set w : ℂ := (b : ℂ) + ((T : ℝ) : ℂ) * 𝒠 with hw
    have hzre : z.re = a := by rw [hz]; simp
    have hwre : w.re = b := by rw [hw]; simp
    have hmemre : ∀ x : ℂ, x.re ∈ 𝓻 a b → a ≤ x.re ∧ x.re ≤ b := by
      intro x hx
      rw [𝔋 hab] at hx
      exact ⟨hx.1, hx.2⟩
    refine rectInt_eq_zero ∅ Set.countable_empty ?_ ?_
    · intro x hx
      rw [hzre, hwre] at hx
      have hx' := (𝓢.mp hx).1
      obtain ⟨h1, h2⟩ := hmemre x hx'
      exact (hdiff x h1 h2).continuousAt.continuousWithinAt
    · intro x hx
      have hx1 := (𝓢.mp hx.1).1
      rw [hzre, hwre, min_eq_left hab, max_eq_right hab] at hx1
      exact hdiff x hx1.1.le hx1.2.le
  have h := shift_lines_residue hrect hia hib htop hbot
  rw [mul_zero, sub_eq_zero] at h
  exact h.symm
open Filter Topology in
lemma tendsto_one_add_sq_mul_exp_neg :
    Tendsto (fun T : ℝ => (1 + T) ^ 2 * 𝒜 (-T)) atTop (𝓝 0) := by
  have hbase : Tendsto (fun x : ℝ => x ^ 2 * 𝒜 (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have hshift : Tendsto (fun T : ℝ => 1 + T) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 tendsto_id
  have hcomp : Tendsto (fun T : ℝ => (1 + T) ^ 2 * 𝒜 (-(1 + T))) atTop (𝓝 0) :=
    hbase.comp hshift
  have hmul : Tendsto (fun T : ℝ => 𝒜 1 * ((1 + T) ^ 2 * 𝒜 (-(1 + T))))
      atTop (𝓝 0) := by
    simpa using hcomp.const_mul (𝒜 1)
  refine hmul.congr fun T => ?_
  have hexp : 𝒜 1 * 𝒜 (-(1 + T)) = 𝒜 (-T) := by
    rw [← 𝒰]; congr 1; ring
  calc 𝒜 1 * ((1 + T) ^ 2 * 𝒜 (-(1 + T)))
      = (1 + T) ^ 2 * (𝒜 1 * 𝒜 (-(1 + T))) := by ring
    _ = (1 + T) ^ 2 * 𝒜 (-T) := by rw [hexp]
lemma tsum_detector_split {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 R X : ℝ} (hz1 : 1 ≤ z1) (hz12 : z1 < z2) (hX : 0 < X) {ρ : ℂ} (hρ : 0 ≤ ρ.re) :
    ∑' n : ℕ, ((bvA z1 z2 n * Pfun N R n * 𝒜 (-(n : ℝ) / X) : ℝ) : ℂ) * χ n
        * (n : ℂ) ^ (-ρ)
      = Fdet χ z1 z2 R X ρ + ((𝒜 (-1 / X) * P1 N R : ℝ) : ℂ) := by
  have hz10 : (0 : ℝ) < z1 := by linarith
  set f1 : ℕ → ℂ := fun n => if z1 < (n : ℝ) then
      ((bvA z1 z2 n * Pfun N R n * 𝒜 (-(n : ℝ) / X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ)
    else 0 with hf1
  set f2 : ℕ → ℂ := fun n => if n = 1 then ((𝒜 (-1 / X) * P1 N R : ℝ) : ℂ) else 0
    with hf2
  have hsplit : ∀ n : ℕ,
      ((bvA z1 z2 n * Pfun N R n * 𝒜 (-(n : ℝ) / X) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ)
      = f1 n + f2 n := by
    intro n
    simp only [hf1, hf2]
    by_cases hgt : z1 < (n : ℝ)
    · have hn1 : n ≠ 1 := by
        intro h
        rw [h] at hgt
        norm_num at hgt
        linarith
      rw [if_pos hgt, if_neg hn1, add_zero]
    · rw [if_neg hgt, zero_add]
      push Not at hgt
      match n with
      | 0 => simp [bvA_zero]
      | 1 =>
          rw [if_pos rfl, bvA_one hz1 hz12, Pfun_one]
          simp only [𝕱, map_one, 𝕇, mul_one]
          push_cast
          ring
      | (k + 2) =>
          have hn0 : 1 < k + 2 := by omega
          rw [if_neg (by omega), bvA_eq_zero hz1 hz12 hn0 hgt]
          simp
  have hsum1 : Summable f1 := summable_fdetTerm χ hz10 hz12 hX hρ
  have hsum2 : Summable f2 := by
    refine summable_of_ne_finset_zero (s := {1}) fun n hn => ?_
    have hne : n ≠ 1 := by simpa using hn
    simp only [hf2, if_neg hne]
  calc ∑' n : ℕ, ((bvA z1 z2 n * Pfun N R n * 𝒜 (-(n : ℝ) / X) : ℝ) : ℂ) * χ n
        * (n : ℂ) ^ (-ρ)
      = ∑' n : ℕ, (f1 n + f2 n) := tsum_congr hsplit
    _ = (∑' n : ℕ, f1 n) + ∑' n : ℕ, f2 n := hsum1.tsum_add hsum2
    _ = Fdet χ z1 z2 R X ρ + ((𝒜 (-1 / X) * P1 N R : ℝ) : ℂ) := by
        congr 1
        simp only [hf2]
        exact tsum_ite_eq 1 _
lemma ectrInt_line_eq_Ghat {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (z1 z2 X : ℝ) (r : ℕ) {ρ : ℂ} (hLρ : DirichletCharacter.LFunction χ ρ = 0)
    {c : ℝ} (hc : c ≠ 0) :
    (fun u : ℝ => ectrInt χ z1 z2 X r ρ c u)
      = fun u : ℝ => Ghat χ z1 z2 X r ρ ((c : ℂ) + (u : ℂ) * 𝒠) := by
  have hH0 : Hfun χ z1 z2 X r ρ 0 = 0 :=
    Hfun_zero_of_LFunction_eq_zero χ z1 z2 X r hLρ
  funext u
  have hw : (c : ℂ) + (u : ℂ) * 𝒠 ≠ 0 := by
    intro hcontra
    have hre := congrArg 𝓇 hcontra
    simp at hre
    exact hc hre
  rw [ectrInt_eq_Gamma_mul_Hfun, ← Ghat_eq_of_ne χ z1 z2 X r hH0 hw]
end DetectionShift
end Carmichael
end
section
namespace Carmichael.LoggedDetector
open Real
noncomputable def Ypar (D : ℝ) : ℝ := D ^ (151/100 : ℝ)
noncomputable def Nmax (D : ℝ) : ℕ := ⌈8 * Ypar D * 𝒞 D⌉₊
noncomputable def Jpar (D : ℝ) : ℕ := ⌈𝒞 D⌉₊
noncomputable def EctrHalf {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (D Y : ℝ) (ρ : ℂ) : ℂ :=
  (((1 / (2 * π) : ℝ)) : ℂ) *
    ∫ u : ℝ, DetectionShift.ectrInt χ D (2 * D) Y 1 ρ (1/2 - ρ.re) u
noncomputable def coeffJK (D σ : ℝ) (j k : ℕ) (n : ℕ) : ℂ :=
  if 2 ^ j * D < (n : ℝ) ∧ (n : ℝ) ≤ 2 ^ (j + 1) * D ∧ n ≤ Nmax D then
    ((Detector.bvA D (2 * D) n * 𝒜 (-(n : ℝ) / Ypar D)
        * (-(𝒞 ((n : ℝ) / (2 ^ j * D)))) ^ k * (n : ℝ) ^ (-σ) : ℝ) : ℂ)
  else 0
noncomputable def blockRange (D : ℝ) (j : ℕ) : Finset ℕ := 𝒩 1 ⌈2 ^ (j + 1) * D⌉₊
end Carmichael.LoggedDetector
end
section
namespace Carmichael
open Complex MeasureTheory
open scoped Real
namespace LoggedDetector
open Detector DetectionShift
lemma Rset_one (N : ℕ) : Rset N 1 = {1} := by
  ext r
  rw [mem_Rset, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨h1, h2⟩, -, -⟩
    have : ⌊(1 : ℝ)⌋₊ = 1 := Ĉ
    omega
  · rintro rfl
    exact ⟨⟨le_rfl, by rw [Ĉ]⟩, squarefree_one, 𝖀 N⟩
lemma P1_one (N : ℕ) : P1 N 1 = 1 := by
  rw [P1, Rset_one, 𝔑]
  simp
lemma psi_one_left (n : ℕ) : psi 1 n = 1 := by
  rw [psi, 𝖛, fmp_one]
lemma Pfun_one_eq_one (N : ℕ) (n : ℕ) : Pfun N 1 n = 1 := by
  rw [Pfun, Rset_one, 𝔑, psi_one_left]
  simp
lemma tOf_one_right (δ : ℕ) : tOf δ 1 = 1 := by
  simp [tOf]
lemma eulerT_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
    eulerT χ s 1 = 1 := by
  simp [eulerT]
lemma Mr_one_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (z1 z2 : ℝ) (s : ℂ) :
    Mr χ z1 z2 1 s
      = ∑ δ ∈ 𝒩 1 ⌊z2⌋₊, ((bvLam z1 z2 δ : ℝ) : ℂ) * χ δ * (δ : ℂ) ^ (-s) := by
  unfold Mr
  refine 𝒧 rfl fun δ _ => ?_
  rw [𝖛, fmp_one, mul_one, tOf_one_right, eulerT_one, mul_one]
lemma Sterm_one_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (z1 z2 X : ℝ) (ρ : ℂ)
    (n : ℕ) :
    Sterm χ z1 z2 X 1 ρ n
      = ((bvA z1 z2 n * Pfun N 1 n * 𝒜 (-(n : ℝ) / X) : ℝ) : ℂ) * χ n
        * (n : ℂ) ^ (-ρ) := by
  rw [Sterm, psi_one_left, Pfun_one_eq_one]
  push_cast
  ring
open scoped Classical in
lemma Epole_one_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (z1 z2 X : ℝ) (ρ : ℂ) :
    Epole χ z1 z2 1 X ρ
      = if χ = 1 then
          𝒝 (1 - ρ) * (X : ℂ) ^ ((1 : ℂ) - ρ) * ((N.totient : ℂ) / N)
            * Mr χ z1 z2 1 1
        else 0 := by
  rw [Epole, Rset_one, 𝔑]
  simp
lemma pole_threshold_numeric {x : ℝ} (hx : 40 ≤ x) :
    16671744 * x ≤ 𝒜 ((3339/5000 : ℝ) * x) := by
  have h1 : 𝒜 20 ≤ 𝒜 (x / 2) := 𝒬.mpr (by linarith)
  have h2 : (2.7 : ℝ) ^ 20 ≤ 𝒜 20 := by
    have := 𝕃
    calc (2.7 : ℝ) ^ 20 ≤ (𝒜 1) ^ 20 :=
          pow_le_pow_left₀ (by norm_num) (by linarith) 20
      _ = 𝒜 20 := by rw [← 𝔐]; norm_num
  have h3 : x / 6 + 1 ≤ 𝒜 (x / 6) := 𝓀 _
  have h4 : 𝒜 (x / 2) * 𝒜 (x / 6) ≤ 𝒜 ((3339/5000 : ℝ) * x) := by
    rw [← 𝒰]
    exact 𝒬.mpr (by linarith)
  have h5 : (0 : ℝ) ≤ x / 6 + 1 := by linarith
  have h6 : (0 : ℝ) ≤ 𝒜 (x / 2) := (𝒤 _).le
  calc 16671744 * x ≤ (2.7 : ℝ) ^ 20 * (x / 6 + 1) := by norm_num; nlinarith
    _ ≤ 𝒜 (x / 2) * 𝒜 (x / 6) := by
        refine mul_le_mul (h2.trans h1) h3 h5 h6
    _ ≤ 𝒜 ((3339/5000 : ℝ) * x) := h4
lemma norm_LFunction_strip_le_half {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1/2 ≤ ‖s - 1‖) (h1 : 1/100 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖
      ≤ 600000 * 2 ^ N.primeFactors.card
        * (((N : ℝ) * (|s.im| + 2)) ^ (1/2 : ℝ) * 𝒞 ((N : ℝ) * (|s.im| + 3))) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have := 𝒲 (NeZero.ne N)
    exact_mod_cast this
  have ha : (0 : ℝ) ≤ |s.im| := abs_nonneg _
  have hb2 : (2 : ℝ) ≤ (N : ℝ) * (|s.im| + 2) := by nlinarith
  have hb3 : (3 : ℝ) ≤ (N : ℝ) * (|s.im| + 3) := by nlinarith
  have hlog1 : (1 : ℝ) ≤ 𝒞 ((N : ℝ) * (|s.im| + 3)) := by
    rw [𝔈 (by linarith)]
    have : 𝒜 1 ≤ 3 := 𝔴.le
    linarith
  have hpow1 : (1 : ℝ) ≤ ((N : ℝ) * (|s.im| + 2)) ^ (1/2 : ℝ) := by
    calc (1 : ℝ) = (1 : ℝ) ^ (1/2 : ℝ) := (𝕤 _).symm
      _ ≤ ((N : ℝ) * (|s.im| + 2)) ^ (1/2 : ℝ) := 𝓧 zero_le_one (by linarith) (by norm_num)
  have hω1 : (1 : ℝ) ≤ (2 : ℝ) ^ N.primeFactors.card := one_le_pow₀ (by norm_num)
  have hP1 : (1 : ℝ) ≤ ((N : ℝ) * (|s.im| + 2)) ^ (1/2 : ℝ)
      * 𝒞 ((N : ℝ) * (|s.im| + 3)) := by nlinarith
  rcases le_or_gt s.re 2 with h | h
  · have hs1 : s ≠ 1 := by
      intro h; rw [h, sub_self, norm_zero] at hs; norm_num at hs
    refine (norm_LFunction_le_convexity_all χ (Or.inr hs1) (by linarith) h).trans ?_
    have hexp : max ((1 - s.re)/2) 0 ≤ (1/2 : ℝ) := by
      refine max_le ?_ (by norm_num)
      linarith
    have hmono : ((N : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
        ≤ ((N : ℝ) * (|s.im| + 2)) ^ (1/2 : ℝ) := 𝒡 (by linarith) hexp
    have hL0 : (0 : ℝ) ≤ 𝒞 ((N : ℝ) * (|s.im| + 3)) := by linarith
    have h0 : (0 : ℝ) ≤ ((N : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0) := 𝒢 (by linarith) _
    have hpole : 1 / ‖s - 1‖ ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hin : ((N : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
        * 𝒞 ((N : ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖
        ≤ 3 * (((N : ℝ) * (|s.im| + 2)) ^ (1/2 : ℝ) * 𝒞 ((N : ℝ) * (|s.im| + 3))) := by
      have := mul_le_mul_of_nonneg_right hmono hL0
      linarith
    calc 200000 * (2 : ℝ) ^ N.primeFactors.card
          * (((N : ℝ) * (|s.im| + 2)) ^ (max ((1 - s.re)/2) 0)
            * 𝒞 ((N : ℝ) * (|s.im| + 3)) + 1 / ‖s - 1‖)
        ≤ 200000 * (2 : ℝ) ^ N.primeFactors.card
          * (3 * (((N : ℝ) * (|s.im| + 2)) ^ (1/2 : ℝ)
            * 𝒞 ((N : ℝ) * (|s.im| + 3)))) :=
          mul_le_mul_of_nonneg_left hin (by positivity)
      _ = 600000 * 2 ^ N.primeFactors.card
          * (((N : ℝ) * (|s.im| + 2)) ^ (1/2 : ℝ) * 𝒞 ((N : ℝ) * (|s.im| + 3))) := by
          ring
  · refine (norm_LFunction_le_of_one_lt_re χ (by linarith)).trans ?_
    have h1' : (1 : ℝ) / (s.re - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    nlinarith
lemma norm_Hfun_le_half {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (hX1 : 1 ≤ X) {r : ℕ} (hr : Squarefree r) {ρ : ℂ}
    {w : ℂ} (hw1 : 1/100 ≤ ρ.re + w.re) (hw2 : w.re ≤ 3) (hw3 : 1/2 ≤ ‖ρ + w - 1‖) :
    ‖Hfun χ z1 z2 X r ρ w‖
      ≤ (X ^ 3 * (600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|ρ.im| + 3)) ^ 2)
          * (z2 * (r : ℝ) ^ 3)) * (1 + |w.im|) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by
    have := 𝒲 (NeZero.ne N)
    exact_mod_cast this
  have hX0 : (0 : ℝ) < X := by linarith
  have hv0 : (0 : ℝ) ≤ |w.im| := abs_nonneg _
  have hv1 : (1 : ℝ) ≤ 1 + |w.im| := by linarith
  have hγ0 : (0 : ℝ) ≤ |ρ.im| := abs_nonneg _
  set A0 : ℝ := (N : ℝ) * (|ρ.im| + 3) with hA0
  have hA3 : (3 : ℝ) ≤ A0 := by rw [hA0]; nlinarith
  have hA0' : (0 : ℝ) ≤ A0 := by linarith
  have hre : (ρ + w).re = ρ.re + w.re := by simp
  have him : (ρ + w).im = ρ.im + w.im := by simp
  have hlow : 1/100 ≤ (ρ + w).re := by rw [hre]; exact hw1
  have hXn : ‖(X : ℂ) ^ w‖ ≤ X ^ 3 := by
    rw [𝒨 hX0,
      show (X : ℝ) ^ (3 : ℕ) = X ^ ((3 : ℕ) : ℝ) from (𝓦 X 3).symm]
    exact 𝒡 hX1 (by exact_mod_cast hw2)
  have hMn : ‖Mr χ z1 z2 r (ρ + w)‖ ≤ z2 * (r : ℝ) ^ 3 :=
    norm_Mr_le hr hz1 hz12 χ (by linarith)
  have habs : |(ρ + w).im| ≤ |ρ.im| + |w.im| := by rw [him]; exact abs_add_le _ _
  have hbase2 : (N : ℝ) * (|(ρ + w).im| + 2) ≤ A0 * (1 + |w.im|) := by
    have h1 : (N : ℝ) * (|(ρ + w).im| + 2) ≤ (N : ℝ) * ((|ρ.im| + 3) * (1 + |w.im|)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith
    rw [hA0]; linarith [h1]
  have hbase3 : (N : ℝ) * (|(ρ + w).im| + 3) ≤ A0 * (1 + |w.im|) := by
    have h1 : (N : ℝ) * (|(ρ + w).im| + 3) ≤ (N : ℝ) * ((|ρ.im| + 3) * (1 + |w.im|)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      nlinarith
    rw [hA0]; linarith [h1]
  have hA1 : (1 : ℝ) ≤ A0 * (1 + |w.im|) := by nlinarith
  have hpow : ((N : ℝ) * (|(ρ + w).im| + 2)) ^ (1/2 : ℝ) ≤ A0 * (1 + |w.im|) := by
    calc ((N : ℝ) * (|(ρ + w).im| + 2)) ^ (1/2 : ℝ)
        ≤ (A0 * (1 + |w.im|)) ^ (1/2 : ℝ) := 𝓧 (by positivity) hbase2 (by norm_num)
      _ ≤ (A0 * (1 + |w.im|)) ^ (1 : ℝ) := 𝒡 hA1 (by norm_num)
      _ = A0 * (1 + |w.im|) := 𝓩 _
  have hlogb : 𝒞 ((N : ℝ) * (|(ρ + w).im| + 3)) ≤ A0 * (1 + |w.im|) := by
    have h1 : 𝒞 ((N : ℝ) * (|(ρ + w).im| + 3)) ≤ 𝒞 (A0 * (1 + |w.im|)) := 𝓛 (by positivity) hbase3
    have h2 : 𝒞 (A0 * (1 + |w.im|)) ≤ A0 * (1 + |w.im|) - 1 := 𝓚 (by linarith)
    linarith
  have hLn : ‖DirichletCharacter.LFunction χ (ρ + w)‖
      ≤ 600000 * 2 ^ N.primeFactors.card * A0 ^ 2 * (1 + |w.im|) ^ 2 := by
    refine (norm_LFunction_strip_le_half χ hw3 hlow).trans ?_
    have hl0 : (0 : ℝ) ≤ 𝒞 ((N : ℝ) * (|(ρ + w).im| + 3)) := by
      refine 𝒿 ?_
      nlinarith [abs_nonneg (ρ + w).im]
    have hprod : ((N : ℝ) * (|(ρ + w).im| + 2)) ^ (1/2 : ℝ)
        * 𝒞 ((N : ℝ) * (|(ρ + w).im| + 3)) ≤ A0 ^ 2 * (1 + |w.im|) ^ 2 := by
      calc ((N : ℝ) * (|(ρ + w).im| + 2)) ^ (1/2 : ℝ)
            * 𝒞 ((N : ℝ) * (|(ρ + w).im| + 3))
          ≤ (A0 * (1 + |w.im|)) * (A0 * (1 + |w.im|)) :=
            mul_le_mul hpow hlogb hl0 (by positivity)
        _ = A0 ^ 2 * (1 + |w.im|) ^ 2 := by ring
    calc 600000 * (2 : ℝ) ^ N.primeFactors.card
          * (((N : ℝ) * (|(ρ + w).im| + 2)) ^ (1/2 : ℝ)
            * 𝒞 ((N : ℝ) * (|(ρ + w).im| + 3)))
        ≤ 600000 * (2 : ℝ) ^ N.primeFactors.card * (A0 ^ 2 * (1 + |w.im|) ^ 2) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = 600000 * 2 ^ N.primeFactors.card * A0 ^ 2 * (1 + |w.im|) ^ 2 := by ring
  have h1 : (0 : ℝ) ≤ X ^ 3 := by positivity
  have h2 : (0 : ℝ) ≤ 600000 * 2 ^ N.primeFactors.card * A0 ^ 2 * (1 + |w.im|) ^ 2 := by
    positivity
  have h3 : (0 : ℝ) ≤ z2 * (r : ℝ) ^ 3 := by
    have : (0 : ℝ) ≤ z2 := by linarith
    positivity
  rw [Hfun, norm_mul, norm_mul]
  calc ‖(X : ℂ) ^ w‖ * ‖DirichletCharacter.LFunction χ (ρ + w)‖ * ‖Mr χ z1 z2 r (ρ + w)‖
      ≤ X ^ 3 * (600000 * 2 ^ N.primeFactors.card * A0 ^ 2 * (1 + |w.im|) ^ 2)
        * (z2 * (r : ℝ) ^ 3) := by
        refine mul_le_mul (mul_le_mul hXn hLn (norm_nonneg _) h1) hMn (norm_nonneg _) ?_
        positivity
    _ = (X ^ 3 * (600000 * 2 ^ N.primeFactors.card * A0 ^ 2) * (z2 * (r : ℝ) ^ 3))
        * (1 + |w.im|) ^ 2 := by ring
lemma norm_Ghat_le_half {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (hX1 : 1 ≤ X) {r : ℕ} (hr : Squarefree r) {ρ : ℂ} (hβ1 : ρ.re ≤ 1)
    (hLρ : DirichletCharacter.LFunction χ ρ = 0)
    {w : ℂ} (hw1 : 1/100 ≤ ρ.re + w.re) (hw2 : w.re ≤ 3)
    (hn1 : 1/100 ≤ ‖w‖) (hn2 : 1/100 ≤ ‖w + 1‖) (hw3 : 1/2 ≤ ‖ρ + w - 1‖) :
    ‖Ghat χ z1 z2 X r ρ w‖
      ≤ (201 * GammaStrip.CGamma
          * (X ^ 3 * (600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|ρ.im| + 3)) ^ 2)
            * (z2 * (r : ℝ) ^ 3)))
        * ((1 + |w.im|) ^ 2 * 𝒜 (-|w.im|)) := by
  have hwne : w ≠ 0 := by
    intro h
    rw [h] at hn1
    simp at hn1
    linarith
  have hre1 : -(101/100 : ℝ) ≤ w.re := by linarith
  have hΓ : ‖𝒝 w‖ ≤ 201 * GammaStrip.CGamma * 𝒜 (-|w.im|) :=
    GammaStrip.norm_Gamma_le_of_dist w hre1 hw2 hn1 hn2
  have hH := norm_Hfun_le_half χ hz1 hz12 hX1 hr hw1 hw2 hw3
  rw [Ghat_eq_of_ne χ z1 z2 X r (Hfun_zero_of_LFunction_eq_zero χ z1 z2 X r hLρ) hwne, norm_mul]
  have h1 : (0 : ℝ) ≤ 201 * GammaStrip.CGamma * 𝒜 (-|w.im|) := by
    rw [GammaStrip.CGamma_def]; positivity
  have h2 : (0 : ℝ) ≤ X ^ 3 * (600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|ρ.im| + 3)) ^ 2)
      * (z2 * (r : ℝ) ^ 3) := by
    have hz20 : (0 : ℝ) ≤ z2 := by linarith
    have hX0 : (0 : ℝ) ≤ X := by linarith
    positivity
  calc ‖𝒝 w‖ * ‖Hfun χ z1 z2 X r ρ w‖
      ≤ (201 * GammaStrip.CGamma * 𝒜 (-|w.im|))
        * ((X ^ 3 * (600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|ρ.im| + 3)) ^ 2)
          * (z2 * (r : ℝ) ^ 3)) * (1 + |w.im|) ^ 2) := mul_le_mul hΓ hH (norm_nonneg _) h1
    _ = (201 * GammaStrip.CGamma
          * (X ^ 3 * (600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|ρ.im| + 3)) ^ 2)
            * (z2 * (r : ℝ) ^ 3)))
        * ((1 + |w.im|) ^ 2 * 𝒜 (-|w.im|)) := by ring
lemma integrable_Ghat_line_half {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (hX1 : 1 ≤ X) {r : ℕ} (hr : Squarefree r) {ρ : ℂ} (hβ1 : ρ.re ≤ 1)
    (hρ : ρ ≠ 1 ∨ χ ≠ 1) (hLρ : DirichletCharacter.LFunction χ ρ = 0)
    {a : ℝ} (ha1 : 1/100 ≤ ρ.re + a) (ha2 : a ≤ 3) (ha3 : 1/100 ≤ |a|) (ha4 : 1/100 ≤ |a + 1|)
    (ha5 : 1/2 ≤ |ρ.re + a - 1|) :
    Integrable (fun u : ℝ => Ghat χ z1 z2 X r ρ ((a : ℂ) + (u : ℂ) * 𝒠)) := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hane : -1 < a := by linarith
  have ha' : ρ.re + a ≠ 1 := by
    intro h; rw [h, sub_self, abs_zero] at ha5; norm_num at ha5
  have hre1 : -(101/100 : ℝ) ≤ a := by linarith
  have hGint := GammaStrip.integrable_norm_Gamma_line hre1 ha2 ha3 ha4
  set CH : ℝ := X ^ 3 * (600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|ρ.im| + 3)) ^ 2)
    * (z2 * (r : ℝ) ^ 3) with hCH
  refine Integrable.mono' (hGint.const_mul CH)
    (continuous_Ghat_line χ hX0 z1 z2 r hρ hane ha').aestronglyMeasurable
    (𝒸 fun u => ?_)
  have hre : (((a : ℂ) + (u : ℂ) * 𝒠)).re = a := by simp
  have him : (((a : ℂ) + (u : ℂ) * 𝒠)).im = u := by simp
  have hwne : ((a : ℂ) + (u : ℂ) * 𝒠) ≠ 0 := by
    intro h
    have := congrArg 𝓇 h
    rw [hre] at this
    rw [this] at ha3
    simp at ha3
    linarith
  have hw3 : 1/2 ≤ ‖ρ + ((a : ℂ) + (u : ℂ) * 𝒠) - 1‖ := by
    have := 𝓌 (ρ + ((a : ℂ) + (u : ℂ) * 𝒠) - 1)
    simp only [𝒦, 𝓡, hre, 𝒭] at this
    linarith
  rw [Ghat_eq_of_ne χ z1 z2 X r (Hfun_zero_of_LFunction_eq_zero χ z1 z2 X r hLρ) hwne, norm_mul]
  have hH := norm_Hfun_le_half χ hz1 hz12 hX1 hr (w := (a : ℂ) + (u : ℂ) * 𝒠)
    (by rw [hre]; exact ha1) (by rw [hre]; exact ha2) hw3
  rw [him] at hH
  have hG0 : (0 : ℝ) ≤ ‖𝒝 ((a : ℂ) + (u : ℂ) * 𝒠)‖ := norm_nonneg _
  calc ‖𝒝 ((a : ℂ) + (u : ℂ) * 𝒠)‖
        * ‖Hfun χ z1 z2 X r ρ ((a : ℂ) + (u : ℂ) * 𝒠)‖
      ≤ ‖𝒝 ((a : ℂ) + (u : ℂ) * 𝒠)‖ * (CH * (1 + |u|) ^ 2) :=
        mul_le_mul_of_nonneg_left hH hG0
    _ = CH * (‖𝒝 ((a : ℂ) + (u : ℂ) * 𝒠)‖ * (1 + |u|) ^ 2) := by ring
lemma norm_integral_Ghat_horiz_le_half {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (hX1 : 1 ≤ X) {r : ℕ} (hr : Squarefree r) {ρ : ℂ} (hβ1 : ρ.re ≤ 1)
    (hLρ : DirichletCharacter.LFunction χ ρ = 0)
    {c : ℝ} (hc0 : 1/100 ≤ ρ.re + c) (hc3 : c ≤ 3)
    {T : ℝ} (hT : |ρ.im| + 1 ≤ T) {v : ℝ} (hv : v = T ∨ v = -T) :
    ‖∫ x in c..(3 : ℝ), Ghat χ z1 z2 X r ρ ((x : ℂ) + (v : ℂ) * 𝒠)‖
      ≤ ((201 * GammaStrip.CGamma
          * (X ^ 3 * (600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|ρ.im| + 3)) ^ 2)
            * (z2 * (r : ℝ) ^ 3))) * ((1 + T) ^ 2 * 𝒜 (-T)))
        * |(3 : ℝ) - c| := by
  have hT1 : 1 ≤ T := by linarith [abs_nonneg ρ.im]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
  rw [Set.uIoc_of_le hc3] at hx
  have hxre : ((x : ℂ) + (v : ℂ) * 𝒠).re = x := by simp
  have hxim : ((x : ℂ) + (v : ℂ) * 𝒠).im = v := by simp
  have habsv : |v| = T := by
    rcases hv with rfl | rfl
    · exact abs_of_nonneg (by linarith)
    · rw [abs_neg]; exact abs_of_nonneg (by linarith)
  have hnorm1 : (1 : ℝ) ≤ ‖(x : ℂ) + (v : ℂ) * 𝒠‖ := by
    have := 𝓳 ((x : ℂ) + (v : ℂ) * 𝒠)
    rw [hxim, habsv] at this
    linarith
  have hnorm2 : (1 : ℝ) ≤ ‖((x : ℂ) + (v : ℂ) * 𝒠) + 1‖ := by
    have := 𝓳 (((x : ℂ) + (v : ℂ) * 𝒠) + 1)
    simp only [𝓫, 𝔂, add_zero, hxim] at this
    rw [habsv] at this
    linarith
  have hw3 : 1/2 ≤ ‖ρ + ((x : ℂ) + (v : ℂ) * 𝒠) - 1‖ := by
    have hle := 𝓳 (ρ + ((x : ℂ) + (v : ℂ) * 𝒠) - 1)
    simp only [𝓏, 𝓫, hxim, 𝔂, sub_zero] at hle
    have h := abs_sub_abs_le_abs_sub v (-ρ.im)
    rw [abs_neg, sub_neg_eq_add, habsv] at h
    have h3 : |ρ.im + v| = |v + ρ.im| := by rw [add_comm]
    linarith
  have hbd := norm_Ghat_le_half χ hz1 hz12 hX1 hr hβ1 hLρ
    (w := (x : ℂ) + (v : ℂ) * 𝒠)
    (by rw [hxre]; linarith [hx.1]) (by rw [hxre]; exact hx.2)
    (by linarith) (by linarith) hw3
  rw [hxim, habsv] at hbd
  exact hbd
open Filter Topology in
lemma tendsto_Ghat_horiz_half {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (hX1 : 1 ≤ X) {r : ℕ} (hr : Squarefree r) {ρ : ℂ} (hβ1 : ρ.re ≤ 1)
    (hLρ : DirichletCharacter.LFunction χ ρ = 0)
    {c : ℝ} (hc0 : 1/100 ≤ ρ.re + c) (hc3 : c ≤ 3) :
    Tendsto (fun T : ℝ => ∫ x in c..(3 : ℝ),
        Ghat χ z1 z2 X r ρ ((x : ℂ) + ((T : ℝ) : ℂ) * 𝒠)) atTop (𝓝 0)
    ∧ Tendsto (fun T : ℝ => ∫ x in c..(3 : ℝ),
        Ghat χ z1 z2 X r ρ ((x : ℂ) + ((-T : ℝ) : ℂ) * 𝒠)) atTop (𝓝 0) := by
  set KK : ℝ := 201 * GammaStrip.CGamma
      * (X ^ 3 * (600000 * 2 ^ N.primeFactors.card * ((N : ℝ) * (|ρ.im| + 3)) ^ 2)
        * (z2 * (r : ℝ) ^ 3)) with hKK
  have hlim0 : Tendsto (fun T : ℝ => (KK * ((1 + T) ^ 2 * 𝒜 (-T)))
      * |(3 : ℝ) - c|) atTop (𝓝 0) := by
    have := (tendsto_one_add_sq_mul_exp_neg.const_mul KK).mul_const |(3 : ℝ) - c|
    simpa using this
  constructor
  · refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop (|ρ.im| + 1)] with T hT
    exact norm_integral_Ghat_horiz_le_half χ hz1 hz12 hX1 hr hβ1 hLρ hc0 hc3 hT (Or.inl rfl)
  · refine squeeze_zero_norm' ?_ hlim0
    filter_upwards [eventually_ge_atTop (|ρ.im| + 1)] with T hT
    exact norm_integral_Ghat_horiz_le_half χ hz1 hz12 hX1 hr hβ1 hLρ hc0 hc3 hT (Or.inr rfl)
theorem rectInt_Ghat_principal_half {N : ℕ} [NeZero N] (z1 z2 : ℝ) {X : ℝ} (hX : 0 < X) (r : ℕ)
    {ρ : ℂ} (hβ1 : ρ.re ≤ 1) (hρ1 : ρ ≠ 1)
    (hLρ : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) ρ = 0)
    {c : ℝ} (hc0 : 1/100 ≤ ρ.re + c) (hc2 : c ≤ -(1/4 : ℝ))
    {T : ℝ} (hT : |ρ.im| + 1 ≤ T) :
    rectInt (Ghat (1 : DirichletCharacter ℂ N) z1 z2 X r ρ)
        ((c : ℂ) + ((-T : ℝ) : ℂ) * 𝒠)
        (((3 : ℝ) : ℂ) + ((T : ℝ) : ℂ) * 𝒠)
      = 2 * π * 𝒠 * (𝒝 (1 - ρ) * (X : ℂ) ^ ((1 : ℂ) - ρ)
          * ((N.totient : ℂ) / N) * Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1) := by
  set z : ℂ := (c : ℂ) + ((-T : ℝ) : ℂ) * 𝒠 with hz
  set w : ℂ := ((3 : ℝ) : ℂ) + ((T : ℝ) : ℂ) * 𝒠 with hw
  set p : ℂ := 1 - ρ with hp
  have hzre : z.re = c := by rw [hz]; simp
  have hzim : z.im = -T := by rw [hz]; simp
  have hwre : w.re = 3 := by rw [hw]; simp
  have hwim : w.im = T := by rw [hw]; simp
  have hpre : p.re = 1 - ρ.re := by rw [hp]; simp
  have hpim : p.im = -ρ.im := by rw [hp]; simp
  have hγ : |ρ.im| < T := by linarith
  have h1 : z.re < p.re := by rw [hzre, hpre]; linarith
  have h2 : p.re < w.re := by rw [hpre, hwre]; linarith
  have h3 : z.im < p.im := by rw [hzim, hpim]; linarith [le_abs_self ρ.im]
  have h4 : p.im < w.im := by rw [hpim, hwim]; linarith [neg_le_abs ρ.im]
  have h1' : z.re < (0 : ℂ).re := by rw [hzre]; simp; linarith
  have h2' : (0 : ℂ).re < w.re := by rw [hwre]; simp
  have h3' : z.im < (0 : ℂ).im := by rw [hzim]; simp; linarith [abs_nonneg ρ.im]
  have h4' : (0 : ℂ).im < w.im := by rw [hwim]; simp; linarith [abs_nonneg ρ.im]
  have hp0 : p ∉ rectFrame z w := notMem_rectFrame h1 h2 h3 h4
  have h00 : (0 : ℂ) ∉ rectFrame z w := notMem_rectFrame h1' h2' h3' h4'
  have hH0 : Hfun (1 : DirichletCharacter ℂ N) z1 z2 X r ρ 0 = 0 :=
    Hfun_zero_of_LFunction_eq_zero _ z1 z2 X r hLρ
  have hH10 : Hone N z1 z2 X r ρ 0 = 0 := Hone_zero N z1 z2 X r hρ1 hLρ
  have hpne : p ≠ 0 := by
    intro h; apply hρ1; rw [hp] at h; linear_combination -h
  have key : ∀ s ∈ rectFrame z w, Ghat (1 : DirichletCharacter ℂ N) z1 z2 X r ρ s
      = Gone N z1 z2 X r ρ s / (s - p) := by
    intro s hs
    have hs0 : s ≠ 0 := fun h => h00 (h ▸ hs)
    have hsp : s ≠ p := fun h => hp0 (h ▸ hs)
    have hsp' : ρ + s ≠ 1 := by
      intro h; apply hsp; rw [hp]; linear_combination h
    have hspne : s - p ≠ 0 := sub_ne_zero.mpr hsp
    rw [Ghat_eq_of_ne _ z1 z2 X r hH0 hs0, Gone_eq_of_ne N z1 z2 X r hH10 hs0,
      Hone_eq_of_ne N z1 z2 X r ρ hsp', show ρ + s - 1 = s - p from by rw [hp]; ring]
    field_simp
  rw [rectInt_congr key]
  have hdiff : ∀ x ∈ 𝓻 z.re w.re ×ℂ 𝓻 z.im w.im,
      DifferentiableAt ℂ (Gone N z1 z2 X r ρ) x := by
    intro x hx
    rw [𝓢, 𝔋 (h1.le.trans h2.le)] at hx
    have hxre : z.re ≤ x.re := hx.1.1
    rw [hzre] at hxre
    exact differentiableAt_Gone N z1 z2 hX r ρ (by linarith)
  rw [rectInt_cauchy_on hdiff h1 h2 h3 h4, Gone_eq_of_ne N z1 z2 X r hH10 hpne, hp,
    Hone_at_pole]
  ring
open Filter Topology in
theorem Ghat_line_shift_half {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (hX1 : 1 ≤ X) {r : ℕ} (hr : Squarefree r) {ρ : ℂ} (hβ1 : ρ.re ≤ 1)
    (hLρ : DirichletCharacter.LFunction χ ρ = 0)
    {c : ℝ} (hc0 : 1/100 ≤ ρ.re + c) (hc2 : c ≤ -(1/4 : ℝ)) (hc3 : ρ.re + c ≤ 1/2) :
    ∫ u : ℝ, Ghat χ z1 z2 X r ρ ((c : ℂ) + (u : ℂ) * 𝒠)
      = ∫ u : ℝ, Ghat χ z1 z2 X r ρ (((3 : ℝ) : ℂ) + (u : ℂ) * 𝒠) := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hab : c ≤ (3 : ℝ) := by linarith
  obtain ⟨htop, hbot⟩ := tendsto_Ghat_horiz_half χ hz1 hz12 hX1 hr hβ1 hLρ hc0 hab
  refine shift_lines hab ?_ ?_ ?_ htop hbot
  · intro w h1 _
    exact differentiableAt_Ghat χ hX0 z1 z2 r (Or.inr hχ) (by linarith) (Or.inr hχ)
  · exact integrable_Ghat_line_half χ hz1 hz12 hX1 hr hβ1 (Or.inr hχ) hLρ hc0 hab
      (by rw [abs_of_nonpos (by linarith)]; linarith)
      (by rw [abs_of_nonneg (by linarith)]; linarith)
      (by rw [abs_of_nonpos (by linarith)]; linarith)
  · exact integrable_Ghat_line_half χ hz1 hz12 hX1 hr hβ1 (Or.inr hχ) hLρ (by linarith) le_rfl
      (by rw [abs_of_nonneg (by norm_num)]; norm_num)
      (by rw [abs_of_nonneg (by norm_num)]; norm_num)
      (by rw [abs_of_nonneg (by linarith)]; linarith)
open Filter Topology in
theorem Ghat_line_shift_principal_half {N : ℕ} [NeZero N]
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (hX1 : 1 ≤ X) {r : ℕ} (hr : Squarefree r) {ρ : ℂ} (hβ1 : ρ.re ≤ 1)
    (hρ1 : ρ ≠ 1)
    (hLρ : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) ρ = 0)
    {c : ℝ} (hc0 : 1/100 ≤ ρ.re + c) (hc2 : c ≤ -(1/4 : ℝ)) (hc3 : ρ.re + c ≤ 1/2) :
    ∫ u : ℝ, Ghat (1 : DirichletCharacter ℂ N) z1 z2 X r ρ
        (((3 : ℝ) : ℂ) + (u : ℂ) * 𝒠)
      = (∫ u : ℝ, Ghat (1 : DirichletCharacter ℂ N) z1 z2 X r ρ
          ((c : ℂ) + (u : ℂ) * 𝒠))
        + 2 * (π : ℂ) * (𝒝 (1 - ρ) * (X : ℂ) ^ ((1 : ℂ) - ρ)
          * ((N.totient : ℂ) / N) * Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1) := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hab : c ≤ (3 : ℝ) := by linarith
  obtain ⟨htop, hbot⟩ :=
    tendsto_Ghat_horiz_half (1 : DirichletCharacter ℂ N) hz1 hz12 hX1 hr hβ1 hLρ hc0 hab
  set c₀ : ℂ := 𝒝 (1 - ρ) * (X : ℂ) ^ ((1 : ℂ) - ρ)
    * ((N.totient : ℂ) / N) * Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1 with hc₀
  have hrect : ∀ T : ℝ, |ρ.im| + 1 ≤ T →
      rectInt (Ghat (1 : DirichletCharacter ℂ N) z1 z2 X r ρ)
        ((c : ℂ) + ((-T : ℝ) : ℂ) * 𝒠)
        (((3 : ℝ) : ℂ) + ((T : ℝ) : ℂ) * 𝒠) = 2 * π * 𝒠 * c₀ :=
    fun T hT => rectInt_Ghat_principal_half z1 z2 hX0 r hβ1 hρ1 hLρ hc0 hc2 hT
  have hia := integrable_Ghat_line_half (1 : DirichletCharacter ℂ N) hz1 hz12 hX1 hr hβ1
    (Or.inl hρ1) hLρ hc0 hab
    (by rw [abs_of_nonpos (by linarith)]; linarith)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
    (by rw [abs_of_nonpos (by linarith)]; linarith)
  have hib := integrable_Ghat_line_half (1 : DirichletCharacter ℂ N) hz1 hz12 hX1 hr hβ1
    (Or.inl hρ1) hLρ (by linarith) le_rfl
    (by rw [abs_of_nonneg (by norm_num)]; norm_num)
    (by rw [abs_of_nonneg (by norm_num)]; norm_num)
    (by rw [abs_of_nonneg (by linarith)]; linarith)
  have h := shift_lines_residue hrect hia hib htop hbot
  have hI : -𝒠 * (2 * π * 𝒠 * c₀) = 2 * (π : ℂ) * c₀ := by
    linear_combination (-(2 * (π : ℂ) * c₀)) * 𝖉
  rw [hI] at h
  linear_combination h
lemma tsum_Sterm_eq_integral_shift_half {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (hX1 : 1 ≤ X) {r : ℕ} (hr : Squarefree r) {ρ : ℂ}
    (hβ1 : ρ.re ≤ 1) (hLρ : DirichletCharacter.LFunction χ ρ = 0)
    {c : ℝ} (hc0 : 1/100 ≤ ρ.re + c) (hc2 : c ≤ -(1/4 : ℝ)) (hc3 : ρ.re + c ≤ 1/2) :
    ∑' n : ℕ, Sterm χ z1 z2 X r ρ n
      = (((1 / (2 * π) : ℝ)) : ℂ) * ∫ u : ℝ, ectrInt χ z1 z2 X r ρ c u := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hcne : c ≠ 0 := ne_of_lt (by linarith)
  calc ∑' n : ℕ, Sterm χ z1 z2 X r ρ n
      = (((1 / (2 * π) : ℝ)) : ℂ) * ∫ u : ℝ, ectrInt χ z1 z2 X r ρ 3 u :=
        anchor_identity χ hz1 hz12 hX0 hr (by linarith)
    _ = (((1 / (2 * π) : ℝ)) : ℂ)
          * ∫ u : ℝ, Ghat χ z1 z2 X r ρ (((3 : ℝ) : ℂ) + (u : ℂ) * 𝒠) := by
        rw [ectrInt_line_eq_Ghat χ z1 z2 X r hLρ (by norm_num : (3 : ℝ) ≠ 0)]
    _ = (((1 / (2 * π) : ℝ)) : ℂ)
          * ∫ u : ℝ, Ghat χ z1 z2 X r ρ ((c : ℂ) + (u : ℂ) * 𝒠) := by
        rw [← Ghat_line_shift_half hχ hz1 hz12 hX1 hr hβ1 hLρ hc0 hc2 hc3]
    _ = (((1 / (2 * π) : ℝ)) : ℂ) * ∫ u : ℝ, ectrInt χ z1 z2 X r ρ c u := by
        rw [ectrInt_line_eq_Ghat χ z1 z2 X r hLρ hcne]
lemma tsum_Sterm_eq_integral_shift_principal_half {N : ℕ} [NeZero N]
    {z1 z2 X : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2)
    (hX1 : 1 ≤ X) {r : ℕ} (hr : Squarefree r) {ρ : ℂ}
    (hβ1 : ρ.re ≤ 1) (hρ1 : ρ ≠ 1)
    (hLρ : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ N) ρ = 0)
    {c : ℝ} (hc0 : 1/100 ≤ ρ.re + c) (hc2 : c ≤ -(1/4 : ℝ)) (hc3 : ρ.re + c ≤ 1/2) :
    ∑' n : ℕ, Sterm (1 : DirichletCharacter ℂ N) z1 z2 X r ρ n
      = (((1 / (2 * π) : ℝ)) : ℂ)
          * (∫ u : ℝ, ectrInt (1 : DirichletCharacter ℂ N) z1 z2 X r ρ c u)
        + 𝒝 (1 - ρ) * (X : ℂ) ^ ((1 : ℂ) - ρ) * ((N.totient : ℂ) / N)
          * Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1 := by
  have hX0 : (0 : ℝ) < X := by linarith
  have hcne : c ≠ 0 := ne_of_lt (by linarith)
  have hπ0 : (π : ℂ) ≠ 0 := by exact_mod_cast 𝖘
  have hπ : (((1 / (2 * π) : ℝ)) : ℂ) * (2 * (π : ℂ)) = 1 := by
    push_cast
    field_simp
  calc ∑' n : ℕ, Sterm (1 : DirichletCharacter ℂ N) z1 z2 X r ρ n
      = (((1 / (2 * π) : ℝ)) : ℂ)
          * ∫ u : ℝ, ectrInt (1 : DirichletCharacter ℂ N) z1 z2 X r ρ 3 u :=
        anchor_identity _ hz1 hz12 hX0 hr (by linarith)
    _ = (((1 / (2 * π) : ℝ)) : ℂ)
          * ∫ u : ℝ, Ghat (1 : DirichletCharacter ℂ N) z1 z2 X r ρ
              (((3 : ℝ) : ℂ) + (u : ℂ) * 𝒠) := by
        rw [ectrInt_line_eq_Ghat _ z1 z2 X r hLρ (by norm_num : (3 : ℝ) ≠ 0)]
    _ = (((1 / (2 * π) : ℝ)) : ℂ)
          * ((∫ u : ℝ, Ghat (1 : DirichletCharacter ℂ N) z1 z2 X r ρ
              ((c : ℂ) + (u : ℂ) * 𝒠))
            + 2 * (π : ℂ) * (𝒝 (1 - ρ) * (X : ℂ) ^ ((1 : ℂ) - ρ)
              * ((N.totient : ℂ) / N) * Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1)) := by
        rw [Ghat_line_shift_principal_half hz1 hz12 hX1 hr hβ1 hρ1 hLρ hc0 hc2 hc3]
    _ = (((1 / (2 * π) : ℝ)) : ℂ)
          * (∫ u : ℝ, ectrInt (1 : DirichletCharacter ℂ N) z1 z2 X r ρ c u)
        + 𝒝 (1 - ρ) * (X : ℂ) ^ ((1 : ℂ) - ρ) * ((N.totient : ℂ) / N)
          * Mr (1 : DirichletCharacter ℂ N) z1 z2 r 1 := by
        rw [ectrInt_line_eq_Ghat _ z1 z2 X r hLρ hcne, mul_add,
          ← mul_assoc, hπ, one_mul]
theorem detection_identity_half {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {D : ℝ} (hD : 1 < D) {ρ : ℂ} (hβ : 39/50 ≤ ρ.re) (hβ1 : ρ.re ≤ 1) (hρ1 : χ = 1 → ρ ≠ 1)
    (hLρ : DirichletCharacter.LFunction χ ρ = 0) :
    Detector.Fdet χ D (2 * D) 1 (Ypar D) ρ + ((𝒜 (-1 / Ypar D) : ℝ) : ℂ)
      = EctrHalf χ D (Ypar D) ρ + Detector.Epole χ D (2 * D) 1 (Ypar D) ρ := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hD1 : (1 : ℝ) ≤ D := hD.le
  have hz12 : D < 2 * D := by linarith
  have hY1 : 1 ≤ Ypar D := by
    rw [Ypar]
    calc (1 : ℝ) = D ^ (0 : ℝ) := (ā D).symm
      _ ≤ D ^ (151/100 : ℝ) := 𝒡 hD1 (by norm_num)
  have hY0 : (0 : ℝ) < Ypar D := by linarith
  have hρ0 : (0 : ℝ) ≤ ρ.re := by linarith
  have hc0 : 1/100 ≤ ρ.re + (1/2 - ρ.re) := by linarith
  have hc2 : 1/2 - ρ.re ≤ -(1/4 : ℝ) := by linarith
  have hc3 : ρ.re + (1/2 - ρ.re) ≤ 1/2 := by linarith
  have hpre : Fdet χ D (2 * D) 1 (Ypar D) ρ + ((𝒜 (-1 / Ypar D) : ℝ) : ℂ)
      = ∑' n : ℕ, Sterm χ D (2 * D) (Ypar D) 1 ρ n := by
    have h := tsum_detector_split χ (R := 1) hD1 hz12 hY0 hρ0
    rw [P1_one, mul_one] at h
    rw [← h]
    exact tsum_congr fun n => (Sterm_one_eq χ D (2 * D) (Ypar D) ρ n).symm
  rw [hpre, EctrHalf]
  by_cases hχ : χ = 1
  · subst hχ
    rw [tsum_Sterm_eq_integral_shift_principal_half hD0 hz12 hY1 squarefree_one hβ1 (hρ1 rfl)
      hLρ hc0 hc2 hc3, Epole_one_eq, if_pos rfl]
  · rw [tsum_Sterm_eq_integral_shift_half hχ hD0 hz12 hY1 squarefree_one hβ1 hLρ hc0 hc2 hc3,
      Epole_eq_zero hχ, add_zero]
theorem norm_Epole_le_of_height (N : ℕ) [NeZero N] {D : ℝ} (hL : 40 ≤ 𝒞 D)
    {σ : ℝ} (hσ : 39/50 ≤ σ) {ρ : ℂ} (hβ : σ ≤ ρ.re) (hβ1 : ρ.re ≤ 1)
    (hγ : 𝒞 D ≤ |ρ.im|) :
    ‖Detector.Epole (1 : DirichletCharacter ℂ N) D (2 * D) 1 (Ypar D) ρ‖ ≤ 1/8 := by
  rw [Epole_one_eq, if_pos rfl]
  rcases le_or_gt D 0 with hD0 | hD0
  ·
    have hfl : ⌊2 * D⌋₊ = 0 := Nat.floor_of_nonpos (by linarith)
    rw [Mr_one_eq, hfl]
    simp
  have hD1 : 1 < D := by
    by_contra h
    push Not at h
    have := 𝓛 hD0 h
    rw [Real.log_one] at this
    linarith
  have hz12 : D < 2 * D := by linarith
  have hY0 : (0 : ℝ) < Ypar D := 𝓔 hD0 _
  have hre : (1 - ρ).re = 1 - ρ.re := by simp
  have him : (1 - ρ).im = -ρ.im := by simp
  have hΓ : ‖𝒝 (1 - ρ)‖
      ≤ 201 * GammaStrip.CGamma * 𝒜 (-|(1 - ρ).im|) := by
    refine GammaStrip.norm_Gamma_le_of_dist (1 - ρ) ?_ ?_ ?_ ?_
    · rw [hre]; linarith
    · rw [hre]; linarith
    · have := 𝓳 (1 - ρ)
      rw [him, abs_neg] at this
      linarith
    · have := 𝓳 (1 - ρ + 1)
      simp only [𝓫, him, 𝔂, add_zero, abs_neg] at this
      linarith
  have hexp : 𝒜 (-|(1 - ρ).im|) ≤ 𝒜 (-𝒞 D) := by
    rw [him, abs_neg]
    exact 𝒬.mpr (by linarith)
  have hYn : ‖(Ypar D : ℂ) ^ ((1 : ℂ) - ρ)‖ = Ypar D ^ (1 - ρ.re) := by
    rw [𝒨 hY0, hre]
  have hYle : Ypar D ^ (1 - ρ.re) ≤ D ^ (1661/5000 : ℝ) := by
    rw [Ypar, ← 𝔀 hD0.le]
    exact 𝒡 hD1.le (by linarith)
  have hφ : ‖((N.totient : ℂ) / N)‖ ≤ 1 := by
    rw [norm_div, 𝕨, 𝕨]
    have hN : (0 : ℝ) < N := by exact_mod_cast 𝒲 (NeZero.ne N)
    rw [div_le_one hN]
    exact_mod_cast ą N
  have hM : ‖Mr (1 : DirichletCharacter ℂ N) D (2 * D) 1 1‖ ≤ 2 * 𝒞 D := by
    have h := norm_Mr_one_principal_le squarefree_one (𝖀 N) hD0 hz12
      (by linarith : (1 : ℝ) ≤ 2 * D)
    rw [Nat.totient_one, 𝕱, div_one, one_mul, 𝕫 (by norm_num) hD0.ne'] at h
    have hlog2 : 𝒞 2 ≤ 2 - 1 := 𝓚 (by norm_num)
    linarith
  have hC0 : (0 : ℝ) ≤ 201 * GammaStrip.CGamma := by rw [GammaStrip.CGamma_def]; norm_num
  have hE0 : (0 : ℝ) ≤ 𝒜 (-𝒞 D) := (𝒤 _).le
  have hP0 : (0 : ℝ) ≤ D ^ (1661/5000 : ℝ) := 𝒢 hD0.le _
  have hL0 : (0 : ℝ) ≤ 2 * 𝒞 D := by linarith
  have hstep : ‖𝒝 (1 - ρ)‖ * ‖(Ypar D : ℂ) ^ ((1 : ℂ) - ρ)‖
        * ‖((N.totient : ℂ) / N)‖ * ‖Mr (1 : DirichletCharacter ℂ N) D (2 * D) 1 1‖
      ≤ (201 * GammaStrip.CGamma * 𝒜 (-𝒞 D)) * D ^ (1661/5000 : ℝ) * 1
        * (2 * 𝒞 D) := by
    refine mul_le_mul (mul_le_mul (mul_le_mul (hΓ.trans ?_) ?_ (norm_nonneg _) ?_) hφ
      (norm_nonneg _) ?_) hM (norm_nonneg _) ?_
    · exact mul_le_mul_of_nonneg_left hexp hC0
    · rw [hYn]; exact hYle
    · positivity
    · positivity
    · positivity
  rw [norm_mul, norm_mul, norm_mul]
  refine hstep.trans ?_
  have hkey : 𝒜 (-𝒞 D) * D ^ (1661/5000 : ℝ)
      = (𝒜 ((3339/5000 : ℝ) * 𝒞 D))⁻¹ := by
    rw [𝒪 hD0, ← 𝒰, ← 𝔟]
    congr 1
    ring
  have hnum := pole_threshold_numeric hL
  have hEpos : (0 : ℝ) < 𝒜 ((3339/5000 : ℝ) * 𝒞 D) := 𝒤 _
  rw [GammaStrip.CGamma_def]
  calc 201 * 5184 * 𝒜 (-𝒞 D) * D ^ (1661/5000 : ℝ) * 1 * (2 * 𝒞 D)
      = (2083968 * 𝒞 D)
          * (𝒜 (-𝒞 D) * D ^ (1661/5000 : ℝ)) := by ring
    _ = (2083968 * 𝒞 D) * (𝒜 ((3339/5000 : ℝ) * 𝒞 D))⁻¹ := by rw [hkey]
    _ ≤ 1/8 := by
        rw [mul_inv_le_iff₀ hEpos]
        linarith
end LoggedDetector
end Carmichael
end
section
namespace Carmichael
namespace MeanValue
open Complex MeasureTheory Finset intervalIntegral Filter
open scoped Real ComplexConjugate FourierTransform Classical
end MeanValue
end Carmichael
end
section
namespace Carmichael
namespace LargeValues
open Complex MeasureTheory Finset intervalIntegral Filter Carmichael.MeanValue
open scoped Real ComplexConjugate Classical
end LargeValues
end Carmichael
end
section
namespace Carmichael
open Complex MeasureTheory
open scoped Real
namespace LoggedDetector
open Detector DetectionShift
lemma Ypar_pos {D : ℝ} (hD : 0 < D) : 0 < Ypar D := 𝓔 hD _
lemma one_le_Ypar {D : ℝ} (hD : 1 ≤ D) : 1 ≤ Ypar D := 𝓮 hD (by norm_num)
lemma le_Ypar {D : ℝ} (hD : 1 ≤ D) : D ≤ Ypar D := by
  rw [Ypar]
  calc D = D ^ (1 : ℝ) := (𝓩 D).symm
    _ ≤ D ^ (151/100 : ℝ) := 𝒡 hD (by norm_num)
lemma exp_forty_le {D : ℝ} (hD : 0 < D) (hL : 40 ≤ 𝒞 D) : 𝒜 40 ≤ D := by
  calc 𝒜 40 ≤ 𝒜 (𝒞 D) := 𝒬.mpr hL
    _ = D := 𝔆 hD
lemma four_le_of_log {D : ℝ} (hD : 0 < D) (hL : 40 ≤ 𝒞 D) : 4 ≤ D := by
  have h1 := exp_forty_le hD hL
  have h2 : 𝒜 2 ≤ 𝒜 40 := 𝒬.mpr (by norm_num)
  have h3 := Real.quadratic_le_exp_of_nonneg (x := 2) (by norm_num)
  linarith
lemma four_le_Ypar {D : ℝ} (hD : 0 < D) (hL : 40 ≤ 𝒞 D) : 4 ≤ Ypar D :=
  (four_le_of_log hD hL).trans (le_Ypar (by linarith [four_le_of_log hD hL]))
lemma log_le_Jpar (D : ℝ) : 𝒞 D ≤ Jpar D := 𝕽 _
lemma Jpar_le {D : ℝ} (hL : 0 ≤ 𝒞 D) : (Jpar D : ℝ) ≤ 𝒞 D + 1 :=
  (𝖅 hL).le
lemma one_le_Jpar {D : ℝ} (hL : 1 ≤ 𝒞 D) : 1 ≤ Jpar D := by
  have := log_le_Jpar D
  exact_mod_cast (show (1 : ℝ) ≤ Jpar D by linarith)
lemma Jpar_le_two_mul {D : ℝ} (hL : 1 ≤ 𝒞 D) : (Jpar D : ℝ) ≤ 2 * 𝒞 D := by
  have := Jpar_le (by linarith : 0 ≤ 𝒞 D)
  linarith
lemma le_Nmax {D : ℝ} : 8 * Ypar D * 𝒞 D ≤ Nmax D := 𝕽 _
lemma Nmax_le {D : ℝ} (hD : 0 < D) (hL : 0 ≤ 𝒞 D) :
    (Nmax D : ℝ) ≤ 8 * Ypar D * 𝒞 D + 1 :=
  (𝖅 (by have := Ypar_pos hD; positivity)).le
lemma numeric_tail {x : ℝ} (hx : 40 ≤ x) : (128 : ℝ) ≤ 𝒜 ((98/100 : ℝ) * x) := by
  have h1 : 𝒜 5 ≤ 𝒜 ((98/100 : ℝ) * x) := 𝒬.mpr (by linarith)
  have h2 : (2.7 : ℝ) ^ 5 ≤ 𝒜 5 := by
    have := 𝕃
    calc (2.7 : ℝ) ^ 5 ≤ (𝒜 1) ^ 5 := pow_le_pow_left₀ (by norm_num) (by linarith) 5
      _ = 𝒜 5 := by rw [← 𝔐]; norm_num
  have h3 : (128 : ℝ) ≤ 2.7 ^ 5 := by norm_num
  linarith
lemma numeric_blocks {x : ℝ} (hx : 40 ≤ x) : 9 * x ≤ 𝒜 ((1831/10000 : ℝ) * x) := by
  have h1 : 𝒜 ((1831/10000 : ℝ) * x)
      = 𝒜 7 * 𝒜 ((1831/10000 : ℝ) * x - 7) := by
    rw [← 𝒰]; congr 1; ring
  have h2 : (2.7 : ℝ) ^ 7 ≤ 𝒜 7 := by
    have := 𝕃
    calc (2.7 : ℝ) ^ 7 ≤ (𝒜 1) ^ 7 := pow_le_pow_left₀ (by norm_num) (by linarith) 7
      _ = 𝒜 7 := by rw [← 𝔐]; norm_num
  have h3 : ((1831/10000 : ℝ) * x - 7) + 1 ≤ 𝒜 ((1831/10000 : ℝ) * x - 7) := 𝓀 _
  have h4 : (0 : ℝ) ≤ (1831/10000 : ℝ) * x - 7 + 1 := by linarith
  rw [h1]
  calc 9 * x ≤ (2.7 : ℝ) ^ 7 * ((1831/10000 : ℝ) * x - 7 + 1) := by norm_num; nlinarith
    _ ≤ 𝒜 7 * 𝒜 ((1831/10000 : ℝ) * x - 7) :=
        mul_le_mul h2 h3 h4 (𝒤 _).le
lemma numeric_taylor {x : ℝ} (hx : 40 ≤ x) : 64 * x ^ 2 ≤ 𝒜 ((961/1000 : ℝ) * x) := by
  have h := Real.pow_div_factorial_le_exp (x := (961/1000 : ℝ) * x) (by linarith) 6
  have hx4 : (40 : ℝ) ^ 4 ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx 4
  have hx6 : (40 : ℝ) ^ 4 * x ^ 2 ≤ x ^ 6 := by
    have := mul_le_mul_of_nonneg_right hx4 (sq_nonneg x)
    calc (40 : ℝ) ^ 4 * x ^ 2 ≤ x ^ 4 * x ^ 2 := this
      _ = x ^ 6 := by ring
  have h6 : ((961/1000 : ℝ) * x) ^ 6 / (𝒾 6 : ℝ)
      = (961/1000 : ℝ) ^ 6 / 720 * x ^ 6 := by
    rw [show (𝒾 6 : ℝ) = 720 by norm_num [𝒾]]; ring
  rw [h6] at h
  have hx2 : (0 : ℝ) ≤ x ^ 2 := sq_nonneg x
  nlinarith
lemma abs_bvA_le_card_divisors {z1 z2 : ℝ} (hz1 : 0 < z1) (hz12 : z1 < z2) (n : ℕ) :
    |bvA z1 z2 n| ≤ (n.divisors.card : ℝ) := by
  calc |bvA z1 z2 n| ≤ ∑ δ ∈ n.divisors, |bvLam z1 z2 δ| := 𝔤 _ _
    _ ≤ ∑ _δ ∈ n.divisors, (1 : ℝ) := 𝓑 fun δ _ => abs_bvLam_le_one hz1 hz12 δ
    _ = (n.divisors.card : ℝ) := by simp
lemma sum_card_divisors_eq (x : ℕ) :
    ∑ n ∈ 𝒩 1 x, n.divisors.card = ∑ d ∈ 𝒩 1 x, x / d := by
  have h1 : ∀ n ∈ 𝒩 1 x,
      n.divisors.card = ((𝒩 1 x).filter (fun d => d ∣ n)).card := by
    intro n hn
    rw [𝒵] at hn
    congr 1
    ext d
    simp only [𝓁, 𝓉, 𝒵]
    constructor
    · rintro ⟨hd, hn0⟩
      refine ⟨⟨𝒲 ?_, (𝔓 (by omega) hd).trans hn.2⟩, hd⟩
      rintro rfl
      exact hn0 (𝔅 hd)
    · rintro ⟨-, hd⟩
      exact ⟨hd, by omega⟩
  rw [𝒧 rfl h1]
  simp_rw [𝕢, 𝓶]
  rw [𝔔]
  refine 𝒧 rfl fun d _ => ?_
  rw [← 𝓶, ← 𝕢, ← Nat.Ioc_filter_dvd_card_eq_div x d]
  congr 1
lemma sum_card_divisors_le (x : ℕ) :
    ∑ n ∈ 𝒩 1 x, (n.divisors.card : ℝ) ≤ x * (1 + 𝒞 x) := by
  have h := sum_card_divisors_eq x
  have h' : (∑ n ∈ 𝒩 1 x, (n.divisors.card : ℝ))
      = ∑ d ∈ 𝒩 1 x, ((x / d : ℕ) : ℝ) := by exact_mod_cast h
  rw [h']
  calc ∑ d ∈ 𝒩 1 x, ((x / d : ℕ) : ℝ)
      ≤ ∑ d ∈ 𝒩 1 x, (x : ℝ) / d := 𝓑 fun d _ => Nat.cast_div_le
    _ = x * ∑ d ∈ 𝒩 1 x, ((d : ℝ))⁻¹ := by
        rw [𝓭]
        refine 𝒧 rfl fun d _ => ?_
        rw [div_eq_mul_inv]
    _ = x * ((harmonic x : ℚ) : ℝ) := by
        rw [harmonic_eq_sum_Icc]
        push_cast
        rfl
    _ ≤ x * (1 + 𝒞 x) :=
        mul_le_mul_of_nonneg_left (harmonic_le_one_add_log x) (𝒳 x)
lemma natCast_cpow_neg_eq {n : ℕ} (hn : 0 < n) (ρ : ℂ) :
    (n : ℂ) ^ (-ρ) = (((n : ℝ) ^ (-ρ.re) : ℝ) : ℂ)
      * 𝒻 ((-𝒞 n * ρ.im : ℝ) * 𝒠) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [𝓓 hn0, 𝒪 hnR, Ĥ,
    ← Ĭ]
  congr 1
  have hlog : 𝒷 (n : ℂ) = ((𝒞 n : ℝ) : ℂ) := by
    rw [← 𝓗, 𝓲 (𝒳 n)]
  rw [hlog]
  apply 𝓷
  · simp only [𝓡, 𝓖, 𝓈, 𝓎, 𝕠, 𝕡, 𝒽, 𝖋]
    ring
  · simp only [𝓫, 𝓰, 𝓈, 𝓎, 𝕠, 𝕡, 𝒽, 𝖋]
    ring
lemma taylor_remainder_le {x : ℝ} (hx : |x| ≤ 1/6) {J : ℕ} (hJ : 3 ≤ J) :
    |𝒜 x - ∑ k ∈ 𝒼 (J + 1), x ^ k / (𝒾 k : ℝ)|
      ≤ (1/5 : ℝ) ^ (J + 1) := by
  have h := Real.exp_bound (x := x) (by linarith [abs_nonneg x]) (n := J + 1) (by omega)
  refine h.trans ?_
  have hfac : (1 : ℝ) ≤ (𝒾 (J + 1) : ℝ) := by exact_mod_cast 𝖎 _
  have hJ1 : (1 : ℝ) ≤ ((J + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos J
  have hfrac : (((J + 1).succ : ℕ) : ℝ) / ((𝒾 (J + 1) : ℝ) * ((J + 1 : ℕ) : ℝ))
      ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast
    nlinarith
  have hpow : |x| ^ (J + 1) ≤ (1/6 : ℝ) ^ (J + 1) :=
    pow_le_pow_left₀ (abs_nonneg x) hx _
  have h2 : (2 : ℝ) * (1/6 : ℝ) ^ (J + 1) ≤ (1/5 : ℝ) ^ (J + 1) := by
    have h65 : (2 : ℝ) ≤ (6/5 : ℝ) ^ (J + 1) := by
      calc (2 : ℝ) ≤ (6/5 : ℝ) ^ 4 := by norm_num
        _ ≤ (6/5 : ℝ) ^ (J + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h56 : (1/5 : ℝ) ^ (J + 1) = (6/5 : ℝ) ^ (J + 1) * (1/6 : ℝ) ^ (J + 1) := by
      rw [← mul_pow]; norm_num
    rw [h56]
    exact mul_le_mul_of_nonneg_right h65 (by positivity)
  calc |x| ^ (J + 1) * ((((J + 1).succ : ℕ) : ℝ)
        / ((𝒾 (J + 1) : ℝ) * ((J + 1 : ℕ) : ℝ)))
      ≤ (1/6 : ℝ) ^ (J + 1) * 2 := mul_le_mul hpow hfrac (by positivity) (by positivity)
    _ = 2 * (1/6 : ℝ) ^ (J + 1) := by ring
    _ ≤ (1/5 : ℝ) ^ (J + 1) := h2
noncomputable def truncTerm {N : ℕ} (χ : DirichletCharacter ℂ N) (D : ℝ) (ρ : ℂ) (n : ℕ) : ℂ :=
  if D < (n : ℝ) then
    ((bvA D (2 * D) n * 𝒜 (-(n : ℝ) / Ypar D) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ)
  else 0
lemma fdetTerm_one_eq {N : ℕ} (χ : DirichletCharacter ℂ N) (D : ℝ) (ρ : ℂ) (n : ℕ) :
    (if D < (n : ℝ) then
      ((bvA D (2 * D) n * Pfun N 1 n * 𝒜 (-(n : ℝ) / Ypar D) : ℝ) : ℂ) * χ n
        * (n : ℂ) ^ (-ρ) else 0) = truncTerm χ D ρ n := by
  rw [truncTerm, Pfun_one_eq_one, mul_one]
lemma Fdet_eq_tsum_truncTerm {N : ℕ} (χ : DirichletCharacter ℂ N) (D : ℝ) (ρ : ℂ) :
    Fdet χ D (2 * D) 1 (Ypar D) ρ = ∑' n : ℕ, truncTerm χ D ρ n := by
  rw [Fdet]
  exact tsum_congr fun n => fdetTerm_one_eq χ D ρ n
lemma summable_truncTerm {N : ℕ} (χ : DirichletCharacter ℂ N) {D : ℝ} (hD : 0 < D)
    {ρ : ℂ} (hρ : 0 ≤ ρ.re) : Summable (fun n : ℕ => truncTerm χ D ρ n) := by
  have h := summable_fdetTerm χ (z1 := D) (z2 := 2 * D) (R := 1) (X := Ypar D) hD
    (by linarith) (Ypar_pos hD) hρ
  exact h.congr fun n => fdetTerm_one_eq χ D ρ n
lemma norm_truncTerm_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {D : ℝ} (hD : 0 < D)
    {ρ : ℂ} (hρ : 0 ≤ ρ.re) {n : ℕ} (hn : 1 ≤ n) :
    ‖truncTerm χ D ρ n‖ ≤ (n : ℝ) * 𝒜 (-(n : ℝ) / Ypar D) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [truncTerm]
  split_ifs with h
  · rw [norm_mul, norm_mul, 𝒴, 𝒯, abs_mul,
      abs_of_pos (𝒤 _)]
    have h1 : |bvA D (2 * D) n| ≤ (n : ℝ) := abs_bvA_le hD (by linarith) n
    have h2 : ‖χ ((n : ℕ) : ZMod N)‖ ≤ 1 := χ.norm_le_one _
    have h3 : ‖((n : ℕ) : ℂ) ^ (-ρ)‖ ≤ 1 := by
      rw [𝓄 (by omega)]
      exact 𝒹 (by exact_mod_cast hn) (by simp [hρ])
    have hb0 : (0 : ℝ) ≤ (n : ℝ) * 𝒜 (-(n : ℝ) / Ypar D) := by positivity
    calc |bvA D (2 * D) n| * 𝒜 (-(n : ℝ) / Ypar D) * ‖χ ((n : ℕ) : ZMod N)‖
          * ‖((n : ℕ) : ℂ) ^ (-ρ)‖
        ≤ ((n : ℝ) * 𝒜 (-(n : ℝ) / Ypar D)) * 1 * 1 := by
          refine mul_le_mul (mul_le_mul ?_ h2 (norm_nonneg _) hb0) h3 (norm_nonneg _)
            (by positivity)
          exact mul_le_mul_of_nonneg_right h1 (𝒤 _).le
      _ = (n : ℝ) * 𝒜 (-(n : ℝ) / Ypar D) := by ring
  · rw [norm_zero]; positivity
lemma half_le_one_sub_exp_neg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ 1 - 𝒜 (-x) := by
  have h1 : x + 1 ≤ 𝒜 x := 𝓀 x
  have h2 : 𝒜 (-x) = (𝒜 x)⁻¹ := 𝔟 x
  have hpos : 0 < 𝒜 x := 𝒤 x
  have h3 : 𝒜 (-x) ≤ 1 / (1 + x) := by
    rw [h2, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h4 : 1 / (1 + x) ≤ 1 - x / 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith
lemma tail_numeric {D : ℝ} (hD : 1 < D) (hL : 40 ≤ 𝒞 D) :
    16 * Ypar D ^ 2 * 𝒜 (-4 * 𝒞 D) ≤ 1/8 := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hY2 : Ypar D ^ 2 = D ^ (302/100 : ℝ) := by
    rw [Ypar, ← 𝓦, ← 𝔀 hD0.le]; norm_num
  have hE : 𝒜 (-4 * 𝒞 D) = D ^ (-4 : ℝ) := by
    rw [𝒪 hD0]; congr 1; ring
  have h98 : (128 : ℝ) ≤ D ^ (98/100 : ℝ) := by
    rw [𝒪 hD0, mul_comm]
    exact numeric_tail hL
  have hprod : D ^ (302/100 : ℝ) * D ^ (-4 : ℝ) = (D ^ (98/100 : ℝ))⁻¹ := by
    rw [← 𝓪 hD0, ← 𝔨 hD0.le]; norm_num
  rw [hY2, hE, mul_assoc, hprod]
  have hpos : (0 : ℝ) < D ^ (98/100 : ℝ) := 𝓔 hD0 _
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  linarith
theorem norm_Fdet_sub_truncation_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {D : ℝ} (hD : 1 < D) (hL : 40 ≤ 𝒞 D) {ρ : ℂ} (hβ : 39/50 ≤ ρ.re) (_hβ1 : ρ.re ≤ 1) :
    ‖Fdet χ D (2 * D) 1 (Ypar D) ρ
      - ∑ n ∈ 𝒩 1 (Nmax D), (if D < (n : ℝ) then
          ((bvA D (2 * D) n * 𝒜 (-(n : ℝ) / Ypar D) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ)
        else 0)‖ ≤ 1/8 := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hρ0 : 0 ≤ ρ.re := by linarith
  have hY := Ypar_pos hD0
  have hY4 := four_le_Ypar hD0 hL
  have hL0 : (0 : ℝ) ≤ 𝒞 D := by linarith
  set M : ℕ := Nmax D with hM
  have hg := summable_truncTerm χ hD0 hρ0 (ρ := ρ)
  have hfin : (∑ n ∈ 𝒩 1 M, (if D < (n : ℝ) then
      ((bvA D (2 * D) n * 𝒜 (-(n : ℝ) / Ypar D) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ)
        else 0)) = ∑ n ∈ 𝒼 (M + 1), truncTerm χ D ρ n := by
    refine 𝔄 ?_ ?_
    · intro n hn
      rw [𝒵] at hn
      rw [𝓠]; omega
    · intro n hn hn'
      rw [𝓠] at hn
      rw [𝒵] at hn'
      have hn0 : n = 0 := by omega
      subst hn0
      simp only [𝓥]
      rw [if_neg (by linarith)]
  rw [hfin, Fdet_eq_tsum_truncTerm, ← hg.sum_add_tsum_nat_add (M + 1), add_sub_cancel_left]
  set q : ℝ := 𝒜 (-1 / (2 * Ypar D)) with hq
  have hq0 : 0 < q := 𝒤 _
  have hq1 : q < 1 := by
    rw [hq, 𝕾]
    have : (0 : ℝ) < 1 / (2 * Ypar D) := by positivity
    rw [neg_div]; linarith
  have hqn : ‖q‖ < 1 := by rw [𝒯, abs_of_pos hq0]; exact hq1
  set c : ℝ := 𝒜 (-4 * 𝒞 D) with hc
  have hc0 : 0 < c := 𝒤 _
  have hmaj : Summable (fun m : ℕ => (m : ℝ) * q ^ m * c) := by
    have := (summable_pow_mul_geometric_of_norm_lt_one 1 hqn).mul_right c
    simpa using this
  have hM1 : 8 * Ypar D * 𝒞 D ≤ ((M + 1 : ℕ) : ℝ) := by
    have := le_Nmax (D := D)
    push_cast; linarith
  have hpt : ∀ i : ℕ, ‖truncTerm χ D ρ (i + (M + 1))‖
      ≤ ((i + (M + 1) : ℕ) : ℝ) * q ^ (i + (M + 1)) * c := by
    intro i
    set m : ℕ := i + (M + 1) with hm
    have hm1 : 1 ≤ m := by omega
    have hmR : ((M + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ m)
    refine (norm_truncTerm_le χ hD0 hρ0 hm1).trans ?_
    have hsplit : 𝒜 (-(m : ℝ) / Ypar D)
        = 𝒜 (-(m : ℝ) / (2 * Ypar D)) * 𝒜 (-(m : ℝ) / (2 * Ypar D)) := by
      rw [← 𝒰]; congr 1; field_simp; ring
    have hpow : 𝒜 (-(m : ℝ) / (2 * Ypar D)) = q ^ m := by
      rw [hq, ← 𝔐]; congr 1; ring
    have hdecay : 𝒜 (-(m : ℝ) / (2 * Ypar D)) ≤ c := by
      rw [hc]
      refine 𝒬.mpr ?_
      have h4 : 4 * 𝒞 D ≤ (m : ℝ) / (2 * Ypar D) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h5 : -(m : ℝ) / (2 * Ypar D) = -((m : ℝ) / (2 * Ypar D)) := by ring
      rw [h5]
      linarith
    have hre : (m : ℝ) * (𝒜 (-(m : ℝ) / (2 * Ypar D)) * 𝒜 (-(m : ℝ) / (2 * Ypar D)))
        = ((m : ℝ) * q ^ m) * 𝒜 (-(m : ℝ) / (2 * Ypar D)) := by
      rw [hpow]; ring
    rw [hsplit, hre]
    exact mul_le_mul_of_nonneg_left hdecay (by positivity)
  have hsumnorm : Summable (fun i : ℕ => ‖truncTerm χ D ρ (i + (M + 1))‖) :=
    summable_norm_iff.mpr ((summable_nat_add_iff (M + 1)).mpr hg)
  have htsum : ∑' i : ℕ, ‖truncTerm χ D ρ (i + (M + 1))‖ ≤ ∑' m : ℕ, (m : ℝ) * q ^ m * c := by
    refine Summable.tsum_le_tsum_of_inj (fun i => i + (M + 1)) (add_left_injective _)
      (fun m _ => by positivity) hpt hsumnorm hmaj
  have hgeo : ∑' m : ℕ, (m : ℝ) * q ^ m * c = q / (1 - q) ^ 2 * c := by
    rw [tsum_mul_right, tsum_coe_mul_geometric_of_norm_lt_one hqn]
  have h1q : 1 / (4 * Ypar D) ≤ 1 - q := by
    have hx0 : (0 : ℝ) ≤ 1 / (2 * Ypar D) := by positivity
    have hx1 : 1 / (2 * Ypar D) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have := half_le_one_sub_exp_neg hx0 hx1
    have heq : 𝒜 (-(1 / (2 * Ypar D))) = q := by rw [hq, neg_div]
    rw [heq] at this
    calc 1 / (4 * Ypar D) = 1 / (2 * Ypar D) / 2 := by field_simp; ring
      _ ≤ 1 - q := this
  have hfrac : q / (1 - q) ^ 2 ≤ 16 * Ypar D ^ 2 := by
    have h1 : (1 / (4 * Ypar D)) ^ 2 ≤ (1 - q) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1q 2
    have h2 : (0 : ℝ) < (1 / (4 * Ypar D)) ^ 2 := by positivity
    calc q / (1 - q) ^ 2 ≤ 1 / (1 - q) ^ 2 :=
          div_le_div_of_nonneg_right hq1.le (by positivity)
      _ ≤ 1 / (1 / (4 * Ypar D)) ^ 2 := one_div_le_one_div_of_le h2 h1
      _ = 16 * Ypar D ^ 2 := by field_simp; ring
  calc ‖∑' i : ℕ, truncTerm χ D ρ (i + (M + 1))‖
      ≤ ∑' i : ℕ, ‖truncTerm χ D ρ (i + (M + 1))‖ := norm_tsum_le_tsum_norm hsumnorm
    _ ≤ q / (1 - q) ^ 2 * c := htsum.trans hgeo.le
    _ ≤ 16 * Ypar D ^ 2 * c := mul_le_mul_of_nonneg_right hfrac hc0.le
    _ ≤ 1/8 := tail_numeric hD hL
lemma Nmax_le_two_pow_Jpar_mul {D : ℝ} (hD : 1 < D) (hL : 40 ≤ 𝒞 D) :
    (Nmax D : ℝ) ≤ 2 ^ Jpar D * D := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hL0 : (0 : ℝ) ≤ 𝒞 D := by linarith
  have hY := Ypar_pos hD0
  have hY1 := one_le_Ypar hD.le
  have h1 : (Nmax D : ℝ) ≤ 9 * Ypar D * 𝒞 D := by
    have := Nmax_le hD0 hL0
    have : 1 ≤ Ypar D * 𝒞 D := by nlinarith
    linarith
  have h2 : D ^ (𝒞 2) ≤ (2 : ℝ) ^ Jpar D := by
    rw [← 𝓦, 𝒪 hD0, 𝒪 (by norm_num : (0 : ℝ) < 2)]
    apply 𝒬.mpr
    have := log_le_Jpar D
    have := 𝕪 (by norm_num : (1 : ℝ) < 2)
    nlinarith
  have h3 : 9 * 𝒞 D ≤ D ^ (𝒞 2 - 51/100) := by
    rw [𝒪 hD0]
    have hl2 := 𝖃
    calc 9 * 𝒞 D ≤ 𝒜 ((1831/10000 : ℝ) * 𝒞 D) := numeric_blocks hL
      _ ≤ 𝒜 (𝒞 D * (𝒞 2 - 51/100)) :=
          𝒬.mpr (by nlinarith)
  have h4 : D ^ (𝒞 2) * D = Ypar D * D ^ (𝒞 2 - 51/100) := by
    rw [Ypar, ← 𝕎 hD0.ne', ← 𝓪 hD0]
    congr 1; ring
  calc (Nmax D : ℝ) ≤ 9 * Ypar D * 𝒞 D := h1
    _ = Ypar D * (9 * 𝒞 D) := by ring
    _ ≤ Ypar D * D ^ (𝒞 2 - 51/100) := mul_le_mul_of_nonneg_left h3 hY.le
    _ = D ^ (𝒞 2) * D := h4.symm
    _ ≤ 2 ^ Jpar D * D := mul_le_mul_of_nonneg_right h2 hD0.le
lemma exists_block {D : ℝ} (_hD : 0 < D) {n : ℕ} (hn : D < n) :
    ∀ J : ℕ, (n : ℝ) ≤ 2 ^ J * D →
      ∃ j < J, 2 ^ j * D < (n : ℝ) ∧ (n : ℝ) ≤ 2 ^ (j + 1) * D := by
  intro J
  induction J with
  | zero => intro h; simp at h; linarith
  | succ J ih =>
    intro h
    by_cases h' : (n : ℝ) ≤ 2 ^ J * D
    · obtain ⟨j, hj, hb⟩ := ih h'
      exact ⟨j, by omega, hb⟩
    · exact ⟨J, by omega, lt_of_not_ge h', h⟩
lemma block_unique {D : ℝ} (hD : 0 < D) {n : ℕ} {j j' : ℕ}
    (h : 2 ^ j * D < (n : ℝ) ∧ (n : ℝ) ≤ 2 ^ (j + 1) * D)
    (h' : 2 ^ j' * D < (n : ℝ) ∧ (n : ℝ) ≤ 2 ^ (j' + 1) * D) : j = j' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have : (2 : ℝ) ^ (j + 1) ≤ 2 ^ j' := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (2 : ℝ) ^ (j + 1) * D ≤ 2 ^ j' * D := mul_le_mul_of_nonneg_right this hD.le
    linarith [h.2, h'.1]
  · have : (2 : ℝ) ^ (j' + 1) ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (2 : ℝ) ^ (j' + 1) * D ≤ 2 ^ j * D := mul_le_mul_of_nonneg_right this hD.le
    linarith [h'.2, h.1]
noncomputable def blockSum {N : ℕ} (χ : DirichletCharacter ℂ N) (D : ℝ) (ρ : ℂ) (j : ℕ) : ℂ :=
  ∑ n ∈ 𝒩 1 (Nmax D),
    if 2 ^ j * D < (n : ℝ) ∧ (n : ℝ) ≤ 2 ^ (j + 1) * D then
      ((bvA D (2 * D) n * 𝒜 (-(n : ℝ) / Ypar D) : ℝ) : ℂ) * χ n * (n : ℂ) ^ (-ρ)
    else 0
noncomputable def taylorSum {N : ℕ} (χ : DirichletCharacter ℂ N) (D σ γ : ℝ) (j k : ℕ) : ℂ :=
  ∑ n ∈ 𝒩 1 (Nmax D),
    coeffJK D σ j k n * χ n * 𝒻 ((-𝒞 n * γ : ℝ) * 𝒠)
noncomputable def taylorRem (δ Nb : ℝ) (J : ℕ) (n : ℕ) : ℝ := 𝒜 (δ * (-(𝒞 ((n : ℝ) / Nb))))
    - ∑ k ∈ 𝒼 (J + 1), δ ^ k / (𝒾 k : ℝ) * (-(𝒞 ((n : ℝ) / Nb))) ^ k
noncomputable def remTerm {N : ℕ} (χ : DirichletCharacter ℂ N) (D σ : ℝ) (ρ : ℂ) (j : ℕ)
    (n : ℕ) : ℂ :=
  if 2 ^ j * D < (n : ℝ) ∧ (n : ℝ) ≤ 2 ^ (j + 1) * D then
    ((bvA D (2 * D) n * 𝒜 (-(n : ℝ) / Ypar D) * (n : ℝ) ^ (-σ)
        * taylorRem (ρ.re - σ) (2 ^ j * D) (Jpar D) n : ℝ) : ℂ)
      * χ n * 𝒻 ((-𝒞 n * ρ.im : ℝ) * 𝒠)
  else 0
noncomputable def remSum {N : ℕ} (χ : DirichletCharacter ℂ N) (D σ : ℝ) (ρ : ℂ) (j : ℕ) : ℂ :=
  ∑ n ∈ 𝒩 1 (Nmax D), remTerm χ D σ ρ j n
lemma sum_truncTerm_eq_sum_blockSum {N : ℕ} (χ : DirichletCharacter ℂ N) {D : ℝ} (hD : 1 < D)
    (hL : 40 ≤ 𝒞 D) (ρ : ℂ) :
    ∑ n ∈ 𝒩 1 (Nmax D), truncTerm χ D ρ n
      = ∑ j ∈ 𝒼 (Jpar D), blockSum χ D ρ j := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hcov := Nmax_le_two_pow_Jpar_mul hD hL
  unfold blockSum
  rw [𝔔]
  refine 𝒧 rfl fun n hn => ?_
  rw [𝒵] at hn
  have hnN : (n : ℝ) ≤ 2 ^ Jpar D * D := by
    calc (n : ℝ) ≤ (Nmax D : ℝ) := by exact_mod_cast hn.2
      _ ≤ 2 ^ Jpar D * D := hcov
  by_cases hDn : D < (n : ℝ)
  · obtain ⟨j0, hj0, hb⟩ := exists_block hD0 hDn (Jpar D) hnN
    rw [𝕭 j0]
    · rw [truncTerm, if_pos hDn, if_pos hb]
    · intro j _ hne
      rw [if_neg]
      intro hb'
      exact hne (block_unique hD0 hb' hb)
    · intro h
      exact absurd (𝓠.mpr hj0) h
  · rw [truncTerm, if_neg hDn]
    symm
    apply 𝕹
    intro j _
    rw [if_neg]
    rintro ⟨h1, -⟩
    have : D ≤ 2 ^ j * D := le_mul_of_one_le_left hD0.le (one_le_pow₀ (by norm_num))
    linarith
lemma coeffJK_eq_zero_of_not_block {D σ : ℝ} {j k n : ℕ}
    (h : ¬ (2 ^ j * D < (n : ℝ) ∧ (n : ℝ) ≤ 2 ^ (j + 1) * D)) : coeffJK D σ j k n = 0 := by
  rw [coeffJK, if_neg]
  rintro ⟨h1, h2, -⟩
  exact h ⟨h1, h2⟩
lemma rpow_neg_eq_taylor {Nb : ℝ} (hN : 0 < Nb) {n : ℕ} (hn : 0 < n) (σ δ : ℝ) (J : ℕ) :
    (n : ℝ) ^ (-(σ + δ)) = Nb ^ (-δ) * ((n : ℝ) ^ (-σ)
      * (∑ k ∈ 𝒼 (J + 1), δ ^ k / (𝒾 k : ℝ)
          * (-(𝒞 ((n : ℝ) / Nb))) ^ k + taylorRem δ Nb J n)) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hSr : (∑ k ∈ 𝒼 (J + 1), δ ^ k / (𝒾 k : ℝ)
      * (-(𝒞 ((n : ℝ) / Nb))) ^ k) + taylorRem δ Nb J n
      = 𝒜 (δ * (-(𝒞 ((n : ℝ) / Nb)))) := by
    rw [taylorRem]; ring
  rw [hSr, 𝒪 hN, 𝒪 hnR, 𝒪 hnR,
    ← 𝒰, ← 𝒰]
  congr 1
  rw [𝔯 hnR.ne' hN.ne']
  ring
lemma blockSum_eq_taylor {N : ℕ} (χ : DirichletCharacter ℂ N) {D : ℝ} (hD : 0 < D)
    (σ : ℝ) (ρ : ℂ) (j : ℕ) :
    blockSum χ D ρ j
      = (((2 ^ j * D) ^ (-(ρ.re - σ)) : ℝ) : ℂ)
        * (∑ k ∈ 𝒼 (Jpar D + 1),
            (((ρ.re - σ) ^ k / (𝒾 k : ℝ) : ℝ) : ℂ) * taylorSum χ D σ ρ.im j k
          + remSum χ D σ ρ j) := by
  have hN0 : (0 : ℝ) < 2 ^ j * D := by positivity
  unfold blockSum taylorSum remSum
  simp_rw [𝓭]
  rw [𝔔, ← Ľ, 𝓭]
  refine 𝒧 rfl fun n hn => ?_
  rw [𝒵] at hn
  have hn0 : 0 < n := hn.1
  by_cases hb : 2 ^ j * D < (n : ℝ) ∧ (n : ℝ) ≤ 2 ^ (j + 1) * D
  · rw [if_pos hb]
    have hcoef : ∀ k, coeffJK D σ j k n
        = ((bvA D (2 * D) n * 𝒜 (-(n : ℝ) / Ypar D)
            * (-(𝒞 ((n : ℝ) / (2 ^ j * D)))) ^ k * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
      intro k
      rw [coeffJK, if_pos ⟨hb.1, hb.2, hn.2⟩]
    simp_rw [hcoef]
    rw [remTerm, if_pos hb]
    obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ k ∈ 𝒼 (Jpar D + 1),
        (ρ.re - σ) ^ k / (𝒾 k : ℝ) * (-(𝒞 ((n : ℝ) / (2 ^ j * D)))) ^ k :=
      ⟨_, rfl⟩
    have hsum : ∑ k ∈ 𝒼 (Jpar D + 1),
        (((ρ.re - σ) ^ k / (𝒾 k : ℝ) : ℝ) : ℂ)
          * (((bvA D (2 * D) n * 𝒜 (-(n : ℝ) / Ypar D)
              * (-(𝒞 ((n : ℝ) / (2 ^ j * D)))) ^ k * (n : ℝ) ^ (-σ) : ℝ) : ℂ)
            * χ n * 𝒻 ((-𝒞 n * ρ.im : ℝ) * 𝒠))
        = ((bvA D (2 * D) n * 𝒜 (-(n : ℝ) / Ypar D) * (n : ℝ) ^ (-σ) * S : ℝ) : ℂ)
            * χ n * 𝒻 ((-𝒞 n * ρ.im : ℝ) * 𝒠) := by
      rw [hS]
      push_cast
      rw [𝓭, 𝓸, 𝓸]
      refine 𝒧 rfl fun k _ => ?_
      ring
    rw [hsum]
    have hR := rpow_neg_eq_taylor hN0 hn0 σ (ρ.re - σ) (Jpar D)
    rw [← hS] at hR
    have hβ : -(σ + (ρ.re - σ)) = -ρ.re := by ring
    rw [hβ] at hR
    rw [natCast_cpow_neg_eq hn0, hR]
    push_cast
    ring
  · rw [if_neg hb]
    have hz : ∀ k ∈ 𝒼 (Jpar D + 1),
        (((ρ.re - σ) ^ k / (𝒾 k : ℝ) : ℝ) : ℂ)
          * (coeffJK D σ j k n * χ n * 𝒻 ((-𝒞 n * ρ.im : ℝ) * 𝒠)) = 0 := by
      intro k _
      rw [coeffJK_eq_zero_of_not_block hb]; ring
    rw [𝕹 hz, remTerm, if_neg hb]
    ring
lemma norm_blockSum_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {D : ℝ} (hD : 1 ≤ D)
    {σ : ℝ} {ρ : ℂ} (hβ : σ ≤ ρ.re) (hβ1 : ρ.re ≤ 1) (hσ : 0 ≤ σ) (j : ℕ) :
    ‖blockSum χ D ρ j‖
      ≤ ∑ k ∈ 𝒼 (Jpar D + 1), ‖taylorSum χ D σ ρ.im j k‖ + ‖remSum χ D σ ρ j‖ := by
  have hD0 : (0 : ℝ) < D := by linarith
  rw [blockSum_eq_taylor χ hD0 σ ρ j, norm_mul, 𝒴, 𝒯,
    abs_of_nonneg (𝒢 (by positivity) _)]
  have hN1 : (1 : ℝ) ≤ 2 ^ j * D := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hD
  have hpow1 : (2 ^ j * D) ^ (-(ρ.re - σ)) ≤ 1 := 𝒹 hN1 (by linarith)
  have hδ0 : 0 ≤ ρ.re - σ := by linarith
  have hδ1 : ρ.re - σ ≤ 1 := by linarith
  have hck : ∀ k : ℕ, (ρ.re - σ) ^ k / (𝒾 k : ℝ) ≤ 1 := by
    intro k
    have h1 : (ρ.re - σ) ^ k ≤ 1 := pow_le_one₀ hδ0 hδ1
    have h2 : (1 : ℝ) ≤ (𝒾 k : ℝ) := by exact_mod_cast 𝖎 k
    rw [div_le_one (by linarith)]
    linarith
  calc (2 ^ j * D) ^ (-(ρ.re - σ))
        * ‖∑ k ∈ 𝒼 (Jpar D + 1),
            (((ρ.re - σ) ^ k / (𝒾 k : ℝ) : ℝ) : ℂ) * taylorSum χ D σ ρ.im j k
          + remSum χ D σ ρ j‖
      ≤ 1 * (∑ k ∈ 𝒼 (Jpar D + 1),
            ‖(((ρ.re - σ) ^ k / (𝒾 k : ℝ) : ℝ) : ℂ) * taylorSum χ D σ ρ.im j k‖
          + ‖remSum χ D σ ρ j‖) := by
        refine mul_le_mul hpow1 ((norm_add_le _ _).trans ?_) (norm_nonneg _) zero_le_one
        exact add_le_add (norm_sum_le _ _) le_rfl
    _ ≤ ∑ k ∈ 𝒼 (Jpar D + 1), ‖taylorSum χ D σ ρ.im j k‖ + ‖remSum χ D σ ρ j‖ := by
        rw [one_mul]
        refine add_le_add (𝓑 fun k _ => ?_) le_rfl
        rw [norm_mul, 𝒴, 𝒯,
          abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_left (norm_nonneg _) (hck k)
lemma abs_taylorRem_le {δ Nb : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 11/50) (hN : 0 < Nb) {n : ℕ}
    (hn1 : Nb < n) (hn2 : (n : ℝ) ≤ 2 * Nb) {J : ℕ} (hJ : 3 ≤ J) :
    |taylorRem δ Nb J n| ≤ (1/5 : ℝ) ^ (J + 1) := by
  have hq1 : 1 < (n : ℝ) / Nb := (one_lt_div hN).mpr hn1
  have hq2 : (n : ℝ) / Nb ≤ 2 := by rw [div_le_iff₀ hN]; linarith
  have hlog0 : 0 ≤ 𝒞 ((n : ℝ) / Nb) := 𝒿 hq1.le
  have hlog2 : 𝒞 ((n : ℝ) / Nb) ≤ 𝒞 2 := 𝓛 (by linarith) hq2
  have hl2 := 𝕂
  set x : ℝ := δ * (-(𝒞 ((n : ℝ) / Nb))) with hx
  have hxabs : |x| ≤ 1/6 := by
    rw [hx, abs_mul, abs_of_nonneg hδ0, abs_neg, abs_of_nonneg hlog0]
    nlinarith
  have hsum : ∑ k ∈ 𝒼 (J + 1), δ ^ k / (𝒾 k : ℝ)
      * (-(𝒞 ((n : ℝ) / Nb))) ^ k
      = ∑ k ∈ 𝒼 (J + 1), x ^ k / (𝒾 k : ℝ) := by
    refine 𝒧 rfl fun k _ => ?_
    rw [hx, mul_pow]; ring
  rw [taylorRem, hsum]
  exact taylor_remainder_le hxabs hJ
lemma norm_remTerm_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {D : ℝ} (hD : 0 < D)
    {σ : ℝ} (hσ : 0 ≤ σ) {ρ : ℂ} (hβ : σ ≤ ρ.re) (hβ1 : ρ.re ≤ σ + 11/50)
    (hJ : 3 ≤ Jpar D) {j n : ℕ} (hn : 1 ≤ n) :
    ‖remTerm χ D σ ρ j n‖
      ≤ if n ≤ ⌊2 * (2 ^ j * D)⌋₊ then
          (1/5 : ℝ) ^ (Jpar D + 1) * (2 ^ j * D) ^ (-σ) * (n.divisors.card : ℝ)
        else 0 := by
  have hN0 : (0 : ℝ) < 2 ^ j * D := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h2N : (2 : ℝ) ^ (j + 1) * D = 2 * (2 ^ j * D) := by ring
  rw [remTerm]
  split_ifs with hb hfl hfl
  · rw [norm_mul, norm_mul, 𝒴, 𝒯, Ħ,
      mul_one]
    have hχ : ‖χ ((n : ℕ) : ZMod N)‖ ≤ 1 := χ.norm_le_one _
    have hA : |bvA D (2 * D) n| ≤ (n.divisors.card : ℝ) :=
      abs_bvA_le_card_divisors hD (by linarith) n
    have hexp : 𝒜 (-(n : ℝ) / Ypar D) ≤ 1 := by
      rw [𝕿, neg_div]
      have := Ypar_pos hD
      have : 0 ≤ (n : ℝ) / Ypar D := by positivity
      linarith
    have hpow : (n : ℝ) ^ (-σ) ≤ (2 ^ j * D) ^ (-σ) := 𝔡 hN0 hb.1.le (by linarith)
    have hrem : |taylorRem (ρ.re - σ) (2 ^ j * D) (Jpar D) n| ≤ (1/5 : ℝ) ^ (Jpar D + 1) :=
      abs_taylorRem_le (by linarith) (by linarith) hN0 hb.1 (h2N ▸ hb.2) hJ
    have h0 : (0 : ℝ) ≤ (2 ^ j * D) ^ (-σ) := 𝒢 hN0.le _
    have h1 : (0 : ℝ) ≤ (n : ℝ) ^ (-σ) := 𝒢 hnR.le _
    calc |bvA D (2 * D) n * 𝒜 (-(n : ℝ) / Ypar D) * (n : ℝ) ^ (-σ)
          * taylorRem (ρ.re - σ) (2 ^ j * D) (Jpar D) n| * ‖χ ((n : ℕ) : ZMod N)‖
        ≤ |bvA D (2 * D) n * 𝒜 (-(n : ℝ) / Ypar D) * (n : ℝ) ^ (-σ)
          * taylorRem (ρ.re - σ) (2 ^ j * D) (Jpar D) n| * 1 :=
          mul_le_mul_of_nonneg_left hχ (abs_nonneg _)
      _ = |bvA D (2 * D) n| * 𝒜 (-(n : ℝ) / Ypar D) * (n : ℝ) ^ (-σ)
          * |taylorRem (ρ.re - σ) (2 ^ j * D) (Jpar D) n| := by
          rw [mul_one, abs_mul, abs_mul, abs_mul, abs_of_pos (𝒤 _), abs_of_nonneg h1]
      _ ≤ (n.divisors.card : ℝ) * 1 * (2 ^ j * D) ^ (-σ) * (1/5 : ℝ) ^ (Jpar D + 1) := by
          refine mul_le_mul (mul_le_mul (mul_le_mul hA hexp (𝒤 _).le (by positivity))
            hpow h1 (by positivity)) hrem (abs_nonneg _) (by positivity)
      _ = (1/5 : ℝ) ^ (Jpar D + 1) * (2 ^ j * D) ^ (-σ) * (n.divisors.card : ℝ) := by ring
  · exfalso
    exact hfl (ċ (h2N ▸ hb.2))
  · rw [norm_zero]
    have h0 : (0 : ℝ) ≤ (2 ^ j * D) ^ (-σ) := 𝒢 hN0.le _
    positivity
  · rw [norm_zero]
lemma rem_numeric {D : ℝ} (hD : 1 < D) (hL : 40 ≤ 𝒞 D) {j : ℕ} (hj : j < Jpar D)
    {σ : ℝ} (hσ : 3/4 ≤ σ) (_hσ1 : σ ≤ 1) :
    (1/5 : ℝ) ^ (Jpar D + 1)
      * ((2 ^ j * D) ^ (-σ) * (2 * (2 ^ j * D) * (1 + 𝒞 (2 * (2 ^ j * D)))))
      ≤ 1 / (8 * (Jpar D : ℝ)) := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hL0 : (0 : ℝ) ≤ 𝒞 D := by linarith
  set Nb : ℝ := 2 ^ j * D with hNb
  have hN0 : 0 < Nb := by positivity
  have hN1 : 1 ≤ Nb := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hD.le
  have hJ1 : (1 : ℝ) ≤ Jpar D := by exact_mod_cast one_le_Jpar (by linarith)
  have hJ2 : (Jpar D : ℝ) ≤ 2 * 𝒞 D := Jpar_le_two_mul (by linarith)
  have hjL : (j : ℝ) ≤ 𝒞 D := by
    have h1 : ((j : ℕ) : ℝ) + 1 ≤ (Jpar D : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
    have h2 := Jpar_le hL0
    linarith
  have h2j : (2 : ℝ) ^ j ≤ D ^ (7/10 : ℝ) := by
    rw [← 𝓦, 𝒪 (by norm_num : (0 : ℝ) < 2), 𝒪 hD0]
    apply 𝒬.mpr
    have := 𝕂
    have := 𝕪 (by norm_num : (1 : ℝ) < 2)
    nlinarith
  have hNle : Nb ≤ D ^ (17/10 : ℝ) := by
    calc Nb = 2 ^ j * D := rfl
      _ ≤ D ^ (7/10 : ℝ) * D := mul_le_mul_of_nonneg_right h2j hD0.le
      _ = D ^ (17/10 : ℝ) := by rw [← 𝕎 hD0.ne']; norm_num
  have hb : Nb ^ (-σ) * Nb = Nb ^ (1 - σ) := by
    rw [← 𝕎 hN0.ne']; congr 1; ring
  have hb2 : Nb ^ (1 - σ) ≤ D ^ (17/40 : ℝ) := by
    calc Nb ^ (1 - σ) ≤ Nb ^ (1/4 : ℝ) := 𝒡 hN1 (by linarith)
      _ ≤ (D ^ (17/10 : ℝ)) ^ (1/4 : ℝ) := 𝓧 hN0.le hNle (by norm_num)
      _ = D ^ (17/40 : ℝ) := by rw [← 𝔀 hD0.le]; norm_num
  have hc : 1 + 𝒞 (2 * Nb) ≤ 2 * 𝒞 D := by
    rw [𝕫 two_ne_zero hN0.ne']
    have hlogN : 𝒞 Nb ≤ (17/10 : ℝ) * 𝒞 D := by
      calc 𝒞 Nb ≤ 𝒞 (D ^ (17/10 : ℝ)) := 𝓛 hN0 hNle
        _ = (17/10 : ℝ) * 𝒞 D := Ă hD0 _
    have := 𝕂
    linarith
  have hc0 : 0 ≤ 1 + 𝒞 (2 * Nb) := by
    have : 0 ≤ 𝒞 (2 * Nb) := 𝒿 (by linarith)
    linarith
  have hd : (1/5 : ℝ) ^ (Jpar D + 1) ≤ D ^ (-(1386/1000 : ℝ)) := by
    have hlog4 : (1386/1000 : ℝ) ≤ 𝒞 4 := by
      have : 𝒞 4 = 2 * 𝒞 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝕩]; norm_num
      have := 𝖃
      linarith
    have h5 : D ^ (1386/1000 : ℝ) ≤ (5 : ℝ) ^ (Jpar D + 1) := by
      calc D ^ (1386/1000 : ℝ) ≤ D ^ (𝒞 4) := 𝒡 hD.le hlog4
        _ = (4 : ℝ) ^ (𝒞 D) := by
            rw [𝒪 hD0, 𝒪 (by norm_num : (0 : ℝ) < 4),
              mul_comm]
        _ ≤ (4 : ℝ) ^ (((Jpar D + 1 : ℕ) : ℝ)) := by
            refine 𝒡 (by norm_num) ?_
            have := log_le_Jpar D
            push_cast; linarith
        _ = (4 : ℝ) ^ (Jpar D + 1) := 𝓦 _ _
        _ ≤ (5 : ℝ) ^ (Jpar D + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    rw [𝔨 hD0.le, one_div_pow, one_div]
    exact inv_anti₀ (𝓔 hD0 _) h5
  have hfac2 : 2 * (Nb ^ (-σ) * Nb) * (1 + 𝒞 (2 * Nb))
      ≤ 2 * D ^ (17/40 : ℝ) * (2 * 𝒞 D) := by
    rw [hb]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb2 (by norm_num)) hc hc0 (by positivity)
  have hfac2' : 0 ≤ 2 * (Nb ^ (-σ) * Nb) * (1 + 𝒞 (2 * Nb)) := by
    have : 0 ≤ Nb ^ (-σ) := 𝒢 hN0.le _
    positivity
  have hP : (64 : ℝ) * 𝒞 D ^ 2 ≤ D ^ (961/1000 : ℝ) := by
    rw [𝒪 hD0,
      show 𝒞 D * (961/1000 : ℝ) = (961/1000 : ℝ) * 𝒞 D by ring]
    exact numeric_taylor hL
  have hP0 : (0 : ℝ) < D ^ (961/1000 : ℝ) := 𝓔 hD0 _
  calc (1/5 : ℝ) ^ (Jpar D + 1) * (Nb ^ (-σ) * (2 * Nb * (1 + 𝒞 (2 * Nb))))
      = (1/5 : ℝ) ^ (Jpar D + 1) * (2 * (Nb ^ (-σ) * Nb) * (1 + 𝒞 (2 * Nb))) := by ring
    _ ≤ D ^ (-(1386/1000 : ℝ)) * (2 * D ^ (17/40 : ℝ) * (2 * 𝒞 D)) :=
        mul_le_mul hd hfac2 hfac2' (𝒢 hD0.le _)
    _ = 4 * 𝒞 D * (D ^ (-(1386/1000 : ℝ)) * D ^ (17/40 : ℝ)) := by ring
    _ = 4 * 𝒞 D * D ^ (-(961/1000 : ℝ)) := by rw [← 𝓪 hD0]; norm_num
    _ = 4 * 𝒞 D / D ^ (961/1000 : ℝ) := by rw [𝔨 hD0.le]; ring
    _ ≤ 1 / (8 * (Jpar D : ℝ)) := by
        rw [div_le_div_iff₀ hP0 (by positivity)]
        nlinarith
lemma norm_remSum_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {D : ℝ} (hD : 1 < D)
    (hL : 40 ≤ 𝒞 D) {σ : ℝ} (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) {ρ : ℂ} (hβ : σ ≤ ρ.re)
    (hβ1 : ρ.re ≤ 1) {j : ℕ} (hj : j < Jpar D) :
    ‖remSum χ D σ ρ j‖ ≤ 1 / (8 * (Jpar D : ℝ)) := by
  have hD0 : (0 : ℝ) < D := by linarith
  have hJ3 : 3 ≤ Jpar D := by
    have := log_le_Jpar D
    exact_mod_cast (show (3 : ℝ) ≤ Jpar D by linarith)
  set Nb : ℝ := 2 ^ j * D with hNb
  have hN0 : 0 < Nb := by positivity
  have hN1 : 1 ≤ Nb := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hD.le
  set M2 : ℕ := ⌊2 * Nb⌋₊ with hM2
  set c : ℝ := (1/5 : ℝ) ^ (Jpar D + 1) * Nb ^ (-σ) with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ Nb ^ (-σ) := 𝒢 hN0.le _
    positivity
  have hpt : ∀ n ∈ 𝒩 1 (Nmax D), ‖remTerm χ D σ ρ j n‖
      ≤ if n ≤ M2 then c * (n.divisors.card : ℝ) else 0 := by
    intro n hn
    rw [𝒵] at hn
    exact norm_remTerm_le χ hD0 (by linarith) hβ (by linarith) hJ3 hn.1
  have hM2le : (M2 : ℝ) ≤ 2 * Nb := 𝕰 (by positivity)
  have hM2pos : 1 ≤ M2 := ċ (by push_cast; linarith)
  have hM2R : (1 : ℝ) ≤ M2 := by exact_mod_cast hM2pos
  calc ‖remSum χ D σ ρ j‖ ≤ ∑ n ∈ 𝒩 1 (Nmax D), ‖remTerm χ D σ ρ j n‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ 𝒩 1 (Nmax D), (if n ≤ M2 then c * (n.divisors.card : ℝ) else 0) := 𝓑 hpt
    _ = ∑ n ∈ (𝒩 1 (Nmax D)).filter (fun n => n ≤ M2), c * (n.divisors.card : ℝ) :=
        (𝓶 _ _).symm
    _ ≤ ∑ n ∈ 𝒩 1 M2, c * (n.divisors.card : ℝ) := by
        refine 𝔶 ?_ fun n _ _ => by positivity
        intro n hn
        rw [𝓉, 𝒵] at hn
        rw [𝒵]
        exact ⟨hn.1.1, hn.2⟩
    _ = c * ∑ n ∈ 𝒩 1 M2, (n.divisors.card : ℝ) := by rw [𝓭]
    _ ≤ c * (M2 * (1 + 𝒞 M2)) :=
        mul_le_mul_of_nonneg_left (sum_card_divisors_le M2) hc0
    _ ≤ c * (2 * Nb * (1 + 𝒞 (2 * Nb))) := by
        refine mul_le_mul_of_nonneg_left ?_ hc0
        have hlog : 𝒞 M2 ≤ 𝒞 (2 * Nb) := 𝓛 (by linarith) hM2le
        have hlog0 : 0 ≤ 𝒞 M2 := 𝒿 hM2R
        nlinarith
    _ = (1/5 : ℝ) ^ (Jpar D + 1)
        * (Nb ^ (-σ) * (2 * Nb * (1 + 𝒞 (2 * Nb)))) := by rw [hc]; ring
    _ ≤ 1 / (8 * (Jpar D : ℝ)) := rem_numeric hD hL hj (by linarith) hσ1
lemma exists_block_large {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {D : ℝ} (hD : 1 < D)
    (hL : 40 ≤ 𝒞 D) (ρ : ℂ)
    (h : 1/4 ≤ ‖∑ n ∈ 𝒩 1 (Nmax D), truncTerm χ D ρ n‖) :
    ∃ j < Jpar D, 1 / (4 * (Jpar D : ℝ)) ≤ ‖blockSum χ D ρ j‖ := by
  rw [sum_truncTerm_eq_sum_blockSum χ hD hL ρ] at h
  have hJ1 : 1 ≤ Jpar D := one_le_Jpar (by linarith)
  have hJR : (0 : ℝ) < Jpar D := by exact_mod_cast hJ1
  have hsum : ∑ _j ∈ 𝒼 (Jpar D), 1 / (4 * (Jpar D : ℝ))
      ≤ ∑ j ∈ 𝒼 (Jpar D), ‖blockSum χ D ρ j‖ := by
    rw [𝔩, 𝖁, nsmul_eq_mul]
    calc (Jpar D : ℝ) * (1 / (4 * (Jpar D : ℝ))) = 1/4 := by field_simp
      _ ≤ ‖∑ j ∈ 𝒼 (Jpar D), blockSum χ D ρ j‖ := h
      _ ≤ ∑ j ∈ 𝒼 (Jpar D), ‖blockSum χ D ρ j‖ := norm_sum_le _ _
  obtain ⟨j, hj, hle⟩ := 𝕖 (𝕚.mpr (by omega)) hsum
  exact ⟨j, 𝓠.mp hj, hle⟩
lemma exists_taylor_index_large {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {D : ℝ}
    (hD : 1 < D) (hL : 40 ≤ 𝒞 D) {σ : ℝ} (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1) {ρ : ℂ}
    (hβ : σ ≤ ρ.re) (hβ1 : ρ.re ≤ 1) {j : ℕ} (hj : j < Jpar D)
    (h : 1 / (4 * (Jpar D : ℝ)) ≤ ‖blockSum χ D ρ j‖) :
    ∃ k ≤ Jpar D, 1 / (8 * (Jpar D : ℝ) * ((Jpar D : ℝ) + 1)) ≤ ‖taylorSum χ D σ ρ.im j k‖ := by
  have hJ1 : 1 ≤ Jpar D := one_le_Jpar (by linarith)
  have hJR : (0 : ℝ) < Jpar D := by exact_mod_cast hJ1
  have h1 := norm_blockSum_le χ hD.le hβ hβ1 (by linarith) j
  have h2 := norm_remSum_le χ hD hL hσ hσ1 hβ hβ1 hj
  have h3 : 1 / (4 * (Jpar D : ℝ)) = 2 * (1 / (8 * (Jpar D : ℝ))) := by field_simp; ring
  have hsum : ∑ _k ∈ 𝒼 (Jpar D + 1), 1 / (8 * (Jpar D : ℝ) * ((Jpar D : ℝ) + 1))
      ≤ ∑ k ∈ 𝒼 (Jpar D + 1), ‖taylorSum χ D σ ρ.im j k‖ := by
    rw [𝔩, 𝖁, nsmul_eq_mul]
    push_cast
    calc ((Jpar D : ℝ) + 1) * (1 / (8 * (Jpar D : ℝ) * ((Jpar D : ℝ) + 1)))
        = 1 / (8 * (Jpar D : ℝ)) := by field_simp
      _ ≤ ∑ k ∈ 𝒼 (Jpar D + 1), ‖taylorSum χ D σ ρ.im j k‖ := by linarith
  obtain ⟨k, hk, hle⟩ := 𝕖 (𝕚.mpr (𝖙 _)) hsum
  exact ⟨k, Nat.lt_succ_iff.mp (𝓠.mp hk), hle⟩
lemma coeffJK_eq_zero_of_not_mem_Icc_Nmax {D σ : ℝ} (hD : 0 < D) {j k n : ℕ}
    (h : n ∉ 𝒩 1 (Nmax D)) : coeffJK D σ j k n = 0 := by
  rw [𝒵] at h
  rw [coeffJK, if_neg]
  rintro ⟨h1, -, h3⟩
  have hn : 0 < n := by
    by_contra h0
    push Not at h0
    have : n = 0 := by omega
    subst this
    have : (0 : ℝ) < 2 ^ j * D := by positivity
    simp at h1
    linarith
  exact h ⟨hn, h3⟩
lemma coeffJK_eq_zero_of_not_mem_blockRange {D σ : ℝ} (hD : 0 < D) {j k n : ℕ}
    (h : n ∉ blockRange D j) : coeffJK D σ j k n = 0 := by
  rw [blockRange, 𝒵] at h
  rw [coeffJK, if_neg]
  rintro ⟨h1, h2, -⟩
  have hn : 0 < n := by
    by_contra h0
    push Not at h0
    have : n = 0 := by omega
    subst this
    have : (0 : ℝ) < 2 ^ j * D := by positivity
    simp at h1
    linarith
  have hn2 : n ≤ ⌈2 ^ (j + 1) * D⌉₊ := by
    by_contra hlt
    push Not at hlt
    have h1 : ((⌈2 ^ (j + 1) * D⌉₊ : ℕ) : ℝ) < n := by exact_mod_cast hlt
    have h2' := 𝕽 (2 ^ (j + 1) * D)
    linarith
  exact h ⟨hn, hn2⟩
lemma taylorSum_eq_blockRange {N : ℕ} (χ : DirichletCharacter ℂ N) {D : ℝ} (hD : 0 < D)
    (σ γ : ℝ) (j k : ℕ) :
    taylorSum χ D σ γ j k
      = ∑ n ∈ blockRange D j,
          coeffJK D σ j k n * χ n * 𝒻 ((-𝒞 n * γ : ℝ) * 𝒠) := by
  unfold taylorSum
  have h1 : ∑ n ∈ 𝒩 1 (Nmax D) ∩ blockRange D j,
      coeffJK D σ j k n * χ n * 𝒻 ((-𝒞 n * γ : ℝ) * 𝒠)
      = ∑ n ∈ 𝒩 1 (Nmax D),
      coeffJK D σ j k n * χ n * 𝒻 ((-𝒞 n * γ : ℝ) * 𝒠) := by
    refine 𝔄 𝕟 fun n hn hn' => ?_
    have : n ∉ blockRange D j := fun h => hn' (𝔎.mpr ⟨hn, h⟩)
    rw [coeffJK_eq_zero_of_not_mem_blockRange hD this]; ring
  have h2 : ∑ n ∈ 𝒩 1 (Nmax D) ∩ blockRange D j,
      coeffJK D σ j k n * χ n * 𝒻 ((-𝒞 n * γ : ℝ) * 𝒠)
      = ∑ n ∈ blockRange D j,
      coeffJK D σ j k n * χ n * 𝒻 ((-𝒞 n * γ : ℝ) * 𝒠) := by
    refine 𝔄 Finset.inter_subset_right fun n hn hn' => ?_
    have : n ∉ 𝒩 1 (Nmax D) := fun h => hn' (𝔎.mpr ⟨h, hn⟩)
    rw [coeffJK_eq_zero_of_not_mem_Icc_Nmax hD this]; ring
  rw [← h1, h2]
theorem detector_large_value {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {D σ : ℝ} (hD : 1 < D) (hL : 40 ≤ 𝒞 D) (hσ : 39/50 ≤ σ) (hσ1 : σ ≤ 1)
    {ρ : ℂ} (hβ : σ ≤ ρ.re) (hβ1 : ρ.re ≤ 1) (hρ1 : χ = 1 → 𝒞 D ≤ |ρ.im|)
    (hLρ : DirichletCharacter.LFunction χ ρ = 0) :
    1/4 ≤ ‖EctrHalf χ D (Ypar D) ρ‖ ∨
    ∃ j < Jpar D, ∃ k ≤ Jpar D,
      1 / (8 * (Jpar D : ℝ) * ((Jpar D : ℝ) + 1)) ≤
        ‖∑ n ∈ blockRange D j, coeffJK D σ j k n * χ n
            * 𝒻 ((-𝒞 n * ρ.im : ℝ) * 𝒠)‖ := by
  have hD0 : (0 : ℝ) < D := by linarith
  by_cases hE : 1/4 ≤ ‖EctrHalf χ D (Ypar D) ρ‖
  · exact Or.inl hE
  right
  push Not at hE
  have hβ' : 39/50 ≤ ρ.re := hσ.trans hβ
  have hρ1' : χ = 1 → ρ ≠ 1 := by
    intro hχ hρ
    have := hρ1 hχ
    rw [hρ, 𝔂, abs_zero] at this
    linarith
  have hid := detection_identity_half χ hD hβ' hβ1 hρ1' hLρ
  have hpole : ‖Epole χ D (2 * D) 1 (Ypar D) ρ‖ ≤ 1/8 := by
    by_cases hχ : χ = 1
    · subst hχ
      exact norm_Epole_le_of_height N hL hσ hβ hβ1 (hρ1 rfl)
    · rw [Epole_one_eq, if_neg hχ, norm_zero]; norm_num
  have hexp : (3/4 : ℝ) ≤ 𝒜 (-1 / Ypar D) := by
    have hY4 := four_le_Ypar hD0 hL
    have h1 := 𝓀 (-1 / Ypar D)
    have h2 : -(1/4 : ℝ) ≤ -1 / Ypar D := by
      rw [neg_div, neg_le_neg_iff, div_le_iff₀ (by linarith)]
      linarith
    linarith
  have htr : ‖Fdet χ D (2 * D) 1 (Ypar D) ρ - ∑ n ∈ 𝒩 1 (Nmax D), truncTerm χ D ρ n‖
      ≤ 1/8 := norm_Fdet_sub_truncation_le χ hD hL hβ' hβ1
  have hF : 3/8 ≤ ‖Fdet χ D (2 * D) 1 (Ypar D) ρ‖ := by
    have h3 : ((𝒜 (-1 / Ypar D) : ℝ) : ℂ)
        = EctrHalf χ D (Ypar D) ρ + Epole χ D (2 * D) 1 (Ypar D) ρ
          - Fdet χ D (2 * D) 1 (Ypar D) ρ := by rw [← hid]; ring
    have h2 : ‖((𝒜 (-1 / Ypar D) : ℝ) : ℂ)‖ = 𝒜 (-1 / Ypar D) := by
      rw [𝒴, 𝒯, abs_of_pos (𝒤 _)]
    have h4 := norm_sub_le (EctrHalf χ D (Ypar D) ρ + Epole χ D (2 * D) 1 (Ypar D) ρ)
      (Fdet χ D (2 * D) 1 (Ypar D) ρ)
    have h5 := norm_add_le (EctrHalf χ D (Ypar D) ρ) (Epole χ D (2 * D) 1 (Ypar D) ρ)
    rw [← h3, h2] at h4
    linarith
  have hS : 1/4 ≤ ‖∑ n ∈ 𝒩 1 (Nmax D), truncTerm χ D ρ n‖ := by
    have h := norm_sub_norm_le (Fdet χ D (2 * D) 1 (Ypar D) ρ)
      (∑ n ∈ 𝒩 1 (Nmax D), truncTerm χ D ρ n)
    linarith
  obtain ⟨j, hj, hjl⟩ := exists_block_large χ hD hL ρ hS
  obtain ⟨k, hk, hkl⟩ := exists_taylor_index_large χ hD hL hσ hσ1 hβ hβ1 hj hjl
  refine ⟨j, hj, k, hk, ?_⟩
  rw [← taylorSum_eq_blockRange χ hD0]
  exact hkl
end LoggedDetector
end Carmichael
end
theorem OMA.solution : OMA.R_Erdos1057_erdos_1057_variants_agp_infinite_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R1.H1 :=
  @Carmichael.LoggedDetector.detector_large_value
