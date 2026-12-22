import OMAReductions.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R2
import Mathlib
open ArithmeticFunction renaming vonMangoldt → 𝒦,moebius → 𝒬,vonMangoldt_nonneg → 𝒺,moebius_eq_zero_of_not_squarefree → 𝓥,moebius_sq_eq_one_of_squarefree → 𝔹,moebius_apply_of_squarefree → 𝕁,isMultiplicative_moebius → 𝕇,moebius_mul_coe_zeta → 𝕎,abs_moebius_le_one → 𝕔,one_apply → 𝕪,zeta → 𝕹
open Complex renaming I → 𝓆,exp → 𝓙,norm_real → 𝓱,norm_natCast → 𝔥,exp_int_mul_two_pi_mul_I → 𝔵,norm_exp_ofReal_mul_I → 𝕃,exp_add → 𝕆,continuous_ofReal → 𝕓,mul_conj → 𝕜,ofReal_ne_zero → 𝕡,conj_ofReal → 𝕳,ofReal_re → 𝖅,star_def → 𝖊,sq_norm → 𝖓,re_sum → 𝖘,normSq_eq_norm_sq → 𝖟,ofReal_injective → ą,continuous_exp → č,exp_mul_I → ı,I_ne_zero → Ĳ,exp_zero → Ŀ
open Finset renaming mem_filter → 𝒜,Icc → 𝒞,sum_congr → 𝒢,sum_le_sum_of_subset_of_nonneg → 𝒣,range → 𝒥,mem_Icc → 𝒨,sum_le_sum → 𝒩,mul_sum → 𝒭,sum_filter_add_sum_filter_not → 𝒱,mem_powerset → 𝒲,mem_coe → 𝒳,sum_nonneg → 𝒶,Ico → 𝒷,mem_range → 𝒻,sum_const → 𝒿,univ → 𝓂,sum_eq_zero → 𝓄,sum_mul → 𝓇,sum_filter → 𝓉,mem_univ → 𝓍,sum_add_distrib → 𝓑,prod_congr → 𝓒,mem_sigma → 𝓔,mem_insert_self → 𝓖,prod_insert → 𝓗,mem_insert_of_mem → 𝓘,sum_comm → 𝓚,sum_image → 𝓛,Ioc → 𝓦,prod_primes_dvd → 𝓧,mem_Ico → 𝓪,image_subset_iff → 𝓮,induction_on → 𝓲,mem_product → 𝓶,add_sum_erase → 𝓸,card_le_card → 𝓻,prod_nonneg → 𝓽,sum_eq_single → 𝓾,sum_sigma' → 𝔀,prod_inv_distrib → 𝔂,ne_of_mem_erase → 𝔃,mem_image → 𝔅,single_le_sum → 𝔍,filter_subset → 𝔎,prod_one_add → 𝔕,prod_le_prod → 𝔖,mem_erase → 𝔗,sum_Icc_succ_top → 𝔘,mem_of_mem_erase → 𝔙,sum_sub_distrib → 𝔝,mem_Ioc → 𝔦,sum_nbij' → 𝔧,prod_ne_zero_iff → 𝔯,prod_mul_distrib → 𝔰,card_eq_sum_card_fiberwise → 𝔳,sum_div → 𝔶,sum_insert → 𝔷,card_range → 𝔸,sum_singleton → 𝕄,card_le_card_of_injOn → 𝕈,mem_insert → 𝕚,prod_div_distrib → 𝕟,squarefree_prod_of_pairwise_isCoprime → 𝕠,sum_bij' → 𝕣,prod_pow → 𝕤,filter_filter → 𝕱,prod_filter_mul_prod_filter_not → 𝕲,sum_product' → 𝕴,sum_mul_sum → 𝕻,sum_ite_eq' → 𝕼,mem_biUnion → 𝕽,prod_empty → 𝖇,sum_fiberwise_of_maps_to → 𝖌,sum_mul_sq_le_sq_mul_sq → 𝖏,prod_dvd_prod_of_subset → 𝖐,sum_nbij → 𝖔,prod_pos → 𝖕,measurableSet_biUnion → 𝖖,sum_bij → 𝖛,le_sup' → 𝖜,card_image_of_injOn → 𝖝,mem_singleton_self → ă,abs_sum_le_sum_abs → Ą,le_sup → Ć,mem_union_right → Đ,dvd_prod_of_mem → đ,sum_range_succ → Ĕ,mul_prod_erase → ĕ,mem_union_left → Ė,measurable_sum → ė,subset_insert → ĝ,prod_le_prod' → Ğ,mem_singleton → ğ,Icc_eq_empty → ĩ,one_le_prod → İ,sum_subset → Ľ,prod_sdiff → ľ,sum_sigma → Ł,sum_empty → ł
open Finset.Subset renaming trans → 𝖞
open Fintype renaming card_prod → į,card_fun → Ļ,card_fin → ļ
open Function renaming Periodic → 𝔡
open Function.Embedding renaming some → 𝕸
open Int renaming natCast_dvd_natCast → 𝔜,natCast_dvd → 𝕍,natAbs_ne_zero → 𝖉,cast_abs → ħ,eq_one_of_dvd_one → Į,natCast_nonneg → Ň
open MeasureTheory renaming integral_Icc_eq_integral_Ioc → 𝓐,integral_finsetSum → 𝕯
open Nat renaming prime_of_mem_primeFactors → 𝒡,Coprime → 𝒧,dvd_of_mem_divisors → 𝒪,cast_nonneg → 𝒰,mem_divisors → 𝒸,dvd_of_mem_primeFactors → 𝒹,prod_primeFactors_of_squarefree → 𝒼,sqrt → 𝒽,factorization_eq_zero_of_not_dvd → 𝒾,pos_of_ne_zero → 𝓀,Prime → 𝓁,prime_dvd_prime_iff_eq → 𝓅,le_of_dvd → 𝓌,mem_primeFactors → 𝓨,totient_pos → 𝓫,primesLE → 𝓭,pow_le_pow_right → 𝓰,eq_of_mul_eq_mul_left → 𝓳,mul_div_cancel' → 𝓵,card_Icc → 𝓷,eq_zero_or_pos → 𝓹,mul_div_cancel_left → 𝓺,cast_one → 𝓿,mul_le_mul_right → 𝔁,pow_log_le_self → 𝔄,cast_sub → 𝔆,prime_two → 𝔇,squarefree_iff_prime_squarefree → 𝔉,succ_le_succ → 𝔊,pos_of_dvd_of_pos → 𝔌,mem_primesLE → 𝔚,pos_of_mem_divisors → 𝔛,div_add_mod → 𝔢,primeFactors_mono → 𝔤,le_log_of_pow_le → 𝔨,prime_of_mem_primesLE → 𝔫,isCoprime_iff_coprime → 𝔬,div_mul_le_self → 𝔭,lt_pow_succ_log_self → 𝔮,ordProj_dvd → 𝔱,coprime_primes → 𝔴,totient_eq_mul_prod_factors → 𝕂,coprime_comm → 𝕅,not_odd_iff_even → 𝕉,coprime_two_left → 𝕊,totient_mul → 𝕌,sqrt_eq' → 𝕑,cast_pow → 𝕒,mod_lt → 𝕖,cast_ofNat → 𝕗,one_le_two_pow → 𝕘,log_mono_right → 𝕙,add_sub_of_le → 𝕞,eq_zero_of_zero_dvd → 𝕥,floor_le → 𝕫,squarefree_mul_iff → 𝕬,factorization_prod → 𝕭,odd_iff → 𝕵,div_pos → 𝕶,pow_le_pow_left → 𝖃,mul_le_mul_left → 𝖄,sub_le → 𝖈,le_floor → 𝖑,totient_prime → 𝖒,le_ceil → 𝖙,div_le_self → Ā,totient_eq_card_coprime → ć,totient_le → Ĉ,mul_div_le → ĉ,mul_lt_mul_of_pos_left → Ċ,mod_two_eq_zero_or_one → ċ,coprime_iff_isRelPrime → Č,lt_of_mul_lt_mul_left → ď,gcd_pos_of_pos_right → ē,pow_right_injective → ě,succ_pos → Ĥ,lt_or_ge → ĥ,card_Ico → Ħ,dvd_of_mod_eq_zero → Ĩ,mem_divisors_self → ī,le_div_iff_mul_le → Ĭ,factorization_lcm → ĭ,sqrt_le → ĳ,mul_add → Ĵ,le_sqrt → ĵ,lcm_dvd → Ķ,dvd_gcd → ķ,lt_floor_add_one → Ĺ,div_le_div_right → ĺ,ceil_lt_add_one → ŀ,div_mul_cancel → ń,coprime_of_dvd → Ņ,add_sub_cancel → ņ
open Nat.Coprime renaming coprime_dvd_left → 𝕀,prod_right → 𝕛,coprime_mul_right_right → 𝕩,coprime_mul_left_right → 𝕮,coprime_dvd_right → 𝕾,mul_left → Ă
open Nat.Prime renaming pow_dvd_iff_le_factorization → 𝓯,dvd_iff_one_le_factorization → 𝕦,primeFactors → ā
open Rat renaming cast_natCast → 𝖗,cast_prod → Ē,cast_sub → Ġ,cast_one → ġ,cast_mul → Ģ,cast_inv → ģ
open Real renaming log → 𝒝,exp → 𝒠,sqrt → 𝒤,log_le_log → 𝒯,log_nonneg → 𝒴,exp_pos → 𝓊,add_one_le_exp → 𝓎,rpow_pos_of_pos → 𝓏,rpow_natCast → 𝓓,norm_eq_abs → 𝓜,exp_nat_mul → 𝓠,log_natCast_nonneg → 𝓡,log_le_sub_one_of_pos → 𝓢,rpow_le_rpow → 𝓣,log_pow → 𝓩,rpow_mul → 𝓬,pi_pos → 𝓴,cos → 𝓼,sqrt_nonneg → 𝔈,exp_le_exp → 𝔏,sq_sqrt → 𝔐,log_pos → 𝔑,rpow_le_rpow_of_exponent_le → 𝔒,log_rpow → 𝔓,mul_self_sqrt → 𝔞,log_two_lt_d9 → 𝔟,sqrt_le_sqrt → 𝔣,one_le_rpow → 𝔩,exp_one_lt_d9 → 𝔲,sqrt_eq_rpow → 𝔾,log_le_iff_le_exp → 𝔿,sqrt_sq → 𝕏,log_mul → 𝕐,exp_one_gt_d9 → 𝕕,rpow_add → 𝕝,sin → 𝕢,log_exp → 𝕧,log_lt_iff_lt_exp → 𝕨,add_one_lt_exp → 𝕺,sqrt_pos → 𝕿,sqrt_mul → 𝖀,rpow_one → 𝖁,rpow_neg → 𝖂,log_two_gt_d9 → 𝖆,exp_sum → 𝖍,sqrt_le_left → 𝖎,one_le_exp → 𝖚,mul_rpow → Ď,exp_log → Ę,exp_add → ę,le_log_iff_exp_le → Ě,rpow_def_of_pos → Ī,exp_le_one_iff → ĸ,rpow_neg_one → Ń
open Set renaming indicator_of_notMem → 𝓃,indicator_of_mem → 𝓋,inter_subset_left → 𝔋,InjOn → 𝔪,indicator_nonneg → 𝕷,mem_ofPred_eq → ň
open ZMod renaming stdAddChar → 𝒵,isUnit_iff_coprime → 𝓈,natCast_eq_zero_iff → 𝔔,inv_coe_unit → 𝔺,natCast_zmod_val → 𝕰,intCast_zmod_eq_zero_iff_dvd → 𝖋


/- Step Erdos10.erdos_10.variants.gallagher.R1.H2.R2.H3 (Erdős 10, Gallagher variant), Lean 4 / Mathlib.
H3: short-interval estimate ⇒ major-arc mean square (Gallagher, Section 1: main term, Gauss sums, induced characters, Brun-Titchmarsh upper bound).
The modules of the Gallagher development are concatenated below in dependency order, restricted to
the declarations this step uses; each sits in its own section.
-/

section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
namespace Gallagher
noncomputable def eC (x : ℝ) : ℂ := 𝓙 (2 * Real.pi * 𝓆 * (x : ℂ))
lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  unfold eC
  have h : (2 * Real.pi * 𝓆 * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * 𝓆 := by
    push_cast; ring
  rw [h]
  exact 𝕃 _
lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  unfold eC
  rw [← 𝕆]
  congr 1
  push_cast
  ring
lemma eC_neg (x : ℝ) : eC (-x) = star (eC x) := by
  unfold eC
  rw [𝖊, ← Complex.exp_conj]
  congr 1
  simp [map_mul, map_ofNat, 𝕳, Complex.conj_I]
lemma eC_sub (x y : ℝ) : eC (x - y) = eC x * star (eC y) := by
  rw [sub_eq_add_neg, eC_add, eC_neg]
lemma eC_int (m : ℤ) : eC (m : ℝ) = 1 := by
  unfold eC
  have h : 2 * Real.pi * 𝓆 * ((m : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * 𝓆) := by
    push_cast; ring
  rw [h, 𝔵]
lemma eC_add_int (x : ℝ) (m : ℤ) : eC (x + m) = eC x := by
  rw [eC_add, eC_int, mul_one]
lemma eC_re (x : ℝ) : (eC x).re = 𝓼 (2 * Real.pi * x) := by
  unfold eC
  have h : 2 * Real.pi * 𝓆 * (x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * 𝓆 := by
    push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re]
lemma eC_zero : eC 0 = 1 := by
  simpa using eC_int 0
noncomputable def Gsum (L : ℕ) (α : ℝ) : ℂ :=
  ∑ ν ∈ 𝒞 1 L, eC (((2 ^ ν : ℕ) : ℝ) * α)
def tupleSum {k L : ℕ} (v : Fin k → Fin L) : ℕ :=
  ∑ i : Fin k, 2 ^ ((v i : ℕ) + 1)
def rkk (k L : ℕ) (n : ℤ) : ℕ :=
  ((𝓂 : Finset ((Fin k → Fin L) × (Fin k → Fin L))).filter
    (fun p => (tupleSum p.1 : ℤ) - (tupleSum p.2 : ℤ) = n)).card
lemma Gsum_eq_fin (L : ℕ) (α : ℝ) :
    Gsum L α = ∑ i : Fin L, eC (((2 ^ ((i : ℕ) + 1) : ℕ) : ℝ) * α) := by
  unfold Gsum
  symm
  refine 𝖔 (fun i : Fin L => (i : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro i _
    exact 𝒨.mpr ⟨Ĥ _, i.isLt⟩
  · intro i _ j _ h
    dsimp only at h
    exact Fin.ext (by omega)
  · intro ν hν
    have h1 := (𝒨.mp (𝒳.mp hν)).1
    have h2 := (𝒨.mp (𝒳.mp hν)).2
    exact ⟨⟨ν - 1, by omega⟩, 𝒳.mpr (𝓍 _), by dsimp; omega⟩
  · intro i _
    rfl
lemma Gsum_pow_eq (k L : ℕ) (α : ℝ) :
    (Gsum L α) ^ k = ∑ v : Fin k → Fin L, eC ((tupleSum v : ℝ) * α) := by
  rw [Gsum_eq_fin, Fintype.sum_pow]
  refine 𝒢 rfl fun v _ => ?_
  unfold tupleSum
  have hprod : ∀ s : Finset (Fin k),
      ∏ i ∈ s, eC (((2 ^ ((v i : ℕ) + 1) : ℕ) : ℝ) * α) =
        eC (((∑ i ∈ s, 2 ^ ((v i : ℕ) + 1) : ℕ) : ℝ) * α) := by
    intro s
    induction s using 𝓲 with
    | empty => simp [eC_zero]
    | insert a s ha ih =>
      rw [𝓗 ha, ih, 𝔷 ha]
      push_cast
      rw [add_mul, eC_add]
  exact hprod 𝓂
lemma tupleSum_le {k L : ℕ} (v : Fin k → Fin L) : tupleSum v ≤ k * 2 ^ L := by
  unfold tupleSum
  calc ∑ i : Fin k, 2 ^ ((v i : ℕ) + 1)
      ≤ ∑ _i : Fin k, 2 ^ L := by
        refine 𝒩 fun i _ => 𝓰 (by norm_num) (v i).isLt
    _ = k * 2 ^ L := by simp
lemma norm_Gsum_pow_sq_eq_rkk (k L : ℕ) (α : ℝ) :
    ((‖Gsum L α‖ ^ (2 * k) : ℝ) : ℂ) =
      ∑ n ∈ 𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L), (rkk k L n : ℂ) * eC ((n : ℝ) * α) := by
  have h1 : ((‖Gsum L α‖ ^ (2 * k) : ℝ) : ℂ) = (Gsum L α) ^ k * star ((Gsum L α) ^ k) := by
    rw [mul_comm 2 k, pow_mul, ← norm_pow]
    have hsq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
      intro z
      rw [𝖓, 𝖊, 𝕜]
    exact hsq ((Gsum L α) ^ k)
  rw [h1, Gsum_pow_eq, star_sum, 𝕻, ← 𝕴,
    Finset.univ_product_univ]
  have hterm : ∀ p : (Fin k → Fin L) × (Fin k → Fin L),
      eC ((tupleSum p.1 : ℝ) * α) * star (eC ((tupleSum p.2 : ℝ) * α)) =
        eC ((((tupleSum p.1 : ℤ) - (tupleSum p.2 : ℤ) : ℤ) : ℝ) * α) := by
    intro p
    rw [← eC_sub]
    congr 1
    push_cast
    ring
  simp_rw [hterm]
  have hmaps : ∀ p ∈ (𝓂 : Finset ((Fin k → Fin L) × (Fin k → Fin L))),
      (tupleSum p.1 : ℤ) - (tupleSum p.2 : ℤ) ∈ 𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L) := by
    intro p _
    have h1 : (tupleSum p.1 : ℤ) ≤ (k * 2 ^ L : ℤ) := by exact_mod_cast tupleSum_le p.1
    have h2 : (tupleSum p.2 : ℤ) ≤ (k * 2 ^ L : ℤ) := by exact_mod_cast tupleSum_le p.2
    have h10 : (0 : ℤ) ≤ tupleSum p.1 := 𝒰 _
    have h20 : (0 : ℤ) ≤ tupleSum p.2 := 𝒰 _
    exact 𝒨.mpr ⟨by omega, by omega⟩
  rw [← 𝖌 hmaps]
  refine 𝒢 rfl fun n _ => ?_
  have hc : ∀ p ∈ 𝓂.filter (fun p : (Fin k → Fin L) × (Fin k → Fin L) =>
      (tupleSum p.1 : ℤ) - (tupleSum p.2 : ℤ) = n),
      eC ((((tupleSum p.1 : ℤ) - (tupleSum p.2 : ℤ) : ℤ) : ℝ) * α) = eC ((n : ℝ) * α) := by
    intro p hp
    rw [(𝒜.mp hp).2]
  rw [𝒢 rfl hc, 𝒿, nsmul_eq_mul]
  rfl
noncomputable def distInt (x : ℝ) : ℝ := |x - (round x : ℝ)|
lemma distInt_le_abs_sub_int (x : ℝ) (m : ℤ) : distInt x ≤ |x - (m : ℝ)| := by
  unfold distInt
  by_cases hm : m = round x
  · rw [hm]
  · have hge1 : (1 : ℝ) ≤ |(m : ℝ) - (round x : ℝ)| := by
      have : (1 : ℤ) ≤ |m - round x| := by rw [le_abs]; omega
      exact_mod_cast this
    have htri : |(m : ℝ) - (round x : ℝ)| ≤ |x - (m : ℝ)| + |x - (round x : ℝ)| := by
      have : (m : ℝ) - (round x : ℝ) = (x - (round x : ℝ)) - (x - (m : ℝ)) := by ring
      rw [this]
      linarith [abs_sub (x - (round x : ℝ)) (x - (m : ℝ))]
    linarith [abs_sub_round x]
lemma distInt_add_int (x : ℝ) (m : ℤ) : distInt (x + m) = distInt x := by
  unfold distInt
  have hr : round (x + (m : ℝ)) = round x + m := round_add_intCast x m
  rw [hr]
  push_cast
  ring_nf
lemma distInt_neg (x : ℝ) : distInt (-x) = distInt x := by
  refine le_antisymm ?_ ?_
  · calc distInt (-x) ≤ |-x - ((-round x : ℤ) : ℝ)| := distInt_le_abs_sub_int (-x) (-round x)
      _ = |-(x - (round x : ℝ))| := by push_cast; ring_nf
      _ = distInt x := by rw [abs_neg]; rfl
  · calc distInt x ≤ |x - ((-round (-x) : ℤ) : ℝ)| := distInt_le_abs_sub_int x (-round (-x))
      _ = |-((-x) - (round (-x) : ℝ))| := by push_cast; ring_nf
      _ = distInt (-x) := by rw [abs_neg]; rfl
lemma distInt_add_le (x y : ℝ) : distInt (x + y) ≤ distInt x + distInt y := by
  calc distInt (x + y) ≤ |(x + y) - ((round x + round y : ℤ) : ℝ)| :=
        distInt_le_abs_sub_int (x + y) (round x + round y)
    _ = |(x - (round x : ℝ)) + (y - (round y : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (round x : ℝ)| + |y - (round y : ℝ)| := abs_add_le _ _
lemma distInt_sub_le (x y : ℝ) : distInt (x - y) ≤ distInt x + distInt y := by
  rw [sub_eq_add_neg]
  exact (distInt_add_le x (-y)).trans_eq (by rw [distInt_neg])
lemma one_sub_cos_ge_eight_distInt_sq (x : ℝ) :
    8 * (distInt x) ^ 2 ≤ 1 - 𝓼 (2 * Real.pi * x) := by
  set u : ℝ := x - (round x : ℝ) with hu_def
  have hcos : 𝓼 (2 * Real.pi * x) = 𝓼 (2 * Real.pi * u) := by
    have hx : 2 * Real.pi * x = 2 * Real.pi * u + (round x : ℤ) * (2 * Real.pi) := by
      dsimp [u]; ring
    rw [hx, Real.cos_add_int_mul_two_pi]
  rw [hcos]
  have htrig : 1 - 𝓼 (2 * Real.pi * u) = 2 * (𝕢 (Real.pi * |u|)) ^ 2 := by
    have h1 : 𝓼 (2 * Real.pi * u) = 𝓼 (2 * (Real.pi * |u|)) := by
      rcases le_or_gt 0 u with h | h
      · rw [abs_of_nonneg h]; ring_nf
      · rw [abs_of_neg h, show 2 * (Real.pi * -u) = -(2 * Real.pi * u) by ring, Real.cos_neg]
    rw [h1, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (Real.pi * |u|)]
  rw [htrig]
  have hu0 : 0 ≤ Real.pi * |u| := mul_nonneg 𝓴.le (abs_nonneg u)
  have hu_le : Real.pi * |u| ≤ Real.pi / 2 := by
    have hhalf : |u| ≤ 1 / 2 := abs_sub_round x
    nlinarith [𝓴]
  have hsin : 2 * |u| ≤ 𝕢 (Real.pi * |u|) := by
    have h := Real.mul_le_sin hu0 hu_le
    have heq : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by
      have hpi : Real.pi ≠ 0 := 𝓴.ne'
      field_simp
    linarith
  have hsq : (2 * |u|) ^ 2 ≤ (𝕢 (Real.pi * |u|)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  have hdu : distInt x = |u| := rfl
  rw [hdu]
  nlinarith
lemma one_sub_cos_nonneg (x : ℝ) : 0 ≤ 1 - 𝓼 (2 * Real.pi * x) := by
  linarith [Real.cos_le_one (2 * Real.pi * x)]
noncomputable def ord2 (q : ℕ) : ℕ := orderOf (2 : ZMod q)
lemma ord2_one : ord2 1 = 1 := by
  unfold ord2
  have h2 : (2 : ZMod 1) = 1 := Subsingleton.elim _ _
  rw [h2, orderOf_one]
lemma ord2_pos_of_odd {q : ℕ} (hq : Odd q) : 0 < ord2 q := by
  unfold ord2
  have hq0 : q ≠ 0 := by obtain ⟨k, rfl⟩ := hq; omega
  have : NeZero q := ⟨hq0⟩
  have hcop : 𝒧 2 q := 𝕊.mpr hq
  let u : (ZMod q)ˣ := ZMod.unitOfCoprime 2 hcop
  have hu_val : (u : ZMod q) = 2 := by
    simp [u, ZMod.coe_unitOfCoprime]
  rw [← hu_val, orderOf_units]
  exact orderOf_pos u
lemma dvd_two_pow_sub_one_iff {q m : ℕ} (hq : Odd q) :
    q ∣ (2 ^ m - 1) ↔ ord2 q ∣ m := by
  have hq0 : q ≠ 0 := by obtain ⟨k, rfl⟩ := hq; omega
  have : NeZero q := ⟨hq0⟩
  have h1le : 1 ≤ 2 ^ m := 𝕘
  rw [← 𝔔, 𝔆 h1le, 𝕒, 𝕗, 𝓿,
    sub_eq_zero]
  exact orderOf_dvd_iff_pow_eq_one.symm
lemma ord2_ge_two_of_odd_gt_one {q : ℕ} (hq : Odd q) (hq1 : 1 < q) : 2 ≤ ord2 q := by
  have hpos := ord2_pos_of_odd hq
  by_contra hlt
  have heq : ord2 q = 1 := by omega
  have hdvd : q ∣ 2 ^ 1 - 1 := (dvd_two_pow_sub_one_iff hq).mpr (by rw [heq])
  have : q ≤ 1 := 𝓌 (by norm_num) hdvd
  omega
lemma lt_two_pow_ord2 {q : ℕ} (hq : Odd q) (_hq1 : 1 < q) : q < 2 ^ ord2 q := by
  have hpos := ord2_pos_of_odd hq
  have hdvd : q ∣ 2 ^ ord2 q - 1 := (dvd_two_pow_sub_one_iff hq).mpr dvd_rfl
  have h2pos : 0 < 2 ^ ord2 q - 1 := by
    have : 2 ≤ 2 ^ ord2 q := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ord2 q := 𝓰 (by norm_num) hpos
    omega
  have hle : q ≤ 2 ^ ord2 q - 1 := 𝓌 h2pos hdvd
  omega
lemma ord2_lcm_ge_left {a b : ℕ} (ha : Odd a) (hb : Odd b) :
    ord2 a ≤ ord2 (Nat.lcm a b) := by
  have hlab : Odd (Nat.lcm a b) := by
    rw [𝕵] at ha hb ⊢
    by_contra h
    have h2 : 2 ∣ Nat.lcm a b := by omega
    have h2' := (𝕦 𝔇
      (Nat.lcm_ne_zero (by omega) (by omega))).mp h2
    rw [ĭ (by omega) (by omega), Finsupp.sup_apply] at h2'
    have ha2 : (a.factorization 2) = 0 := 𝒾 (by omega)
    have hb2 : (b.factorization 2) = 0 := 𝒾 (by omega)
    simp [ha2, hb2] at h2'
  have hdvd : a ∣ 2 ^ ord2 (Nat.lcm a b) - 1 :=
    (Nat.dvd_lcm_left a b).trans ((dvd_two_pow_sub_one_iff hlab).mpr dvd_rfl)
  exact 𝓌 (ord2_pos_of_odd hlab) ((dvd_two_pow_sub_one_iff ha).mp hdvd)
theorem norm_Gsum_rat_le {L a q : ℕ} (hq : Odd q) (hq1 : 1 < q) (hcop : 𝒧 a q)
    (heL : ord2 q ≤ L) :
    ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ≤ (1 - 1 / (16 * (ord2 q : ℝ))) * (L : ℝ) := by
  set e : ℕ := ord2 q with he_def
  have he2 : 2 ≤ e := ord2_ge_two_of_odd_gt_one hq hq1
  have hL2 : 2 ≤ L := le_trans he2 heL
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hepos : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  set α : ℝ := (a : ℝ) / (q : ℝ)
  by_cases hG0 : Gsum L α = 0
  · rw [hG0, norm_zero]
    have he2r : (2 : ℝ) ≤ e := by exact_mod_cast he2
    have h1 : 1 / (16 * (e : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    nlinarith
  set φ : ℝ := (Gsum L α).arg / (2 * Real.pi)
  have hrot : (Gsum L α * eC (-φ)).re = ‖Gsum L α‖ := by
    have harg : eC (-φ) = 𝓙 (-(Gsum L α).arg * 𝓆) := by
      unfold eC; congr 1; dsimp [φ]
      have hpi : (Real.pi : ℂ) ≠ 0 := 𝕡.mpr 𝓴.ne'
      push_cast; field_simp
    rw [harg]
    have hpolar := Complex.norm_mul_exp_arg_mul_I (Gsum L α)
    have hmul : Gsum L α * 𝓙 (-(Gsum L α).arg * 𝓆) = (‖Gsum L α‖ : ℂ) := by
      calc Gsum L α * 𝓙 (-(Gsum L α).arg * 𝓆)
          = ((‖Gsum L α‖ : ℂ) * 𝓙 (((Gsum L α).arg : ℂ) * 𝓆)) * 𝓙 (-(Gsum L α).arg * 𝓆) := by rw [hpolar]
        _ = (‖Gsum L α‖ : ℂ) * 𝓙 (((Gsum L α).arg : ℂ) * 𝓆 +
              -((Gsum L α).arg : ℂ) * 𝓆) := by rw [mul_assoc, ← 𝕆]
        _ = (‖Gsum L α‖ : ℂ) := by
            rw [show ((Gsum L α).arg : ℂ) * 𝓆 + -((Gsum L α).arg : ℂ) * 𝓆 = 0 by ring, Ŀ, mul_one]
    rw [hmul, 𝖅]
  have hre : (Gsum L α * eC (-φ)).re =
      ∑ ν ∈ 𝒞 1 L, 𝓼 (2 * Real.pi * (((2 ^ ν : ℕ) : ℝ) * α - φ)) := by
    unfold Gsum
    rw [𝓇, 𝖘]
    refine 𝒢 rfl fun ν _ => ?_
    rw [← eC_add, ← sub_eq_add_neg, eC_re]
  have hblock : ∀ m : ℕ, 1 ≤ m →
      (1 / 8 : ℝ) ≤ ∑ r ∈ 𝒥 e,
        (1 - 𝓼 (2 * Real.pi * (((2 ^ (m + r) : ℕ) : ℝ) * α - φ))) := by
    intro m hm
    by_contra hlt
    push Not at hlt
    have hall : ∀ r < e, distInt (((2 ^ (m + r) : ℕ) : ℝ) * α - φ) < 1 / 8 := by
      intro r hr
      by_contra hge
      push Not at hge
      have hterm : (1 / 8 : ℝ) ≤
          1 - 𝓼 (2 * Real.pi * (((2 ^ (m + r) : ℕ) : ℝ) * α - φ)) := by
        have hsq : (1 / 8 : ℝ) ^ 2 ≤ (distInt (((2 ^ (m + r) : ℕ) : ℝ) * α - φ)) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hge 2
        linarith [one_sub_cos_ge_eight_distInt_sq (((2 ^ (m + r) : ℕ) : ℝ) * α - φ)]
      have hle_sum : 1 - 𝓼 (2 * Real.pi * (((2 ^ (m + r) : ℕ) : ℝ) * α - φ)) ≤
          ∑ r' ∈ 𝒥 e,
            (1 - 𝓼 (2 * Real.pi * (((2 ^ (m + r') : ℕ) : ℝ) * α - φ))) := 𝔍
          (f := fun r' => 1 - 𝓼 (2 * Real.pi * (((2 ^ (m + r') : ℕ) : ℝ) * α - φ)))
          (fun r' _ => one_sub_cos_nonneg _) (𝒻.mpr hr)
      linarith
    have hper : ∀ r : ℕ,
        distInt (((2 ^ (m + (r + e)) : ℕ) : ℝ) * α - φ) =
          distInt (((2 ^ (m + r) : ℕ) : ℝ) * α - φ) := by
      intro r
      obtain ⟨t, ht⟩ := (dvd_two_pow_sub_one_iff hq).mpr (dvd_refl e)
      have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      have hpow_nat : 2 ^ (m + (r + e)) = 2 ^ (m + r) + q * (2 ^ (m + r) * t) := by
        have h1 : 2 ^ e = q * t + 1 := by
          have : 1 ≤ 2 ^ e := 𝕘
          omega
        have h2 : 2 ^ (m + (r + e)) = 2 ^ (m + r) * 2 ^ e := by
          rw [← pow_add]; congr 1; omega
        rw [h2, h1]; ring
      have heq : (((2 ^ (m + (r + e)) : ℕ) : ℝ) * α - φ) =
          (((2 ^ (m + r) : ℕ) : ℝ) * α - φ) + (((2 ^ (m + r) * t * a : ℕ) : ℤ) : ℝ) := by
        dsimp [α]
        have hpd : ((2 ^ (m + (r + e)) : ℕ) : ℝ) =
            ((2 ^ (m + r) : ℕ) : ℝ) + (q : ℝ) * ((2 ^ (m + r) * t : ℕ) : ℝ) := by
          exact_mod_cast hpow_nat
        rw [hpd]
        have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
        push_cast
        field_simp [hqne]
        ring
      rw [heq, distInt_add_int]
    have hsmall : ∀ r : ℕ, r < e → distInt (((2 ^ (m + r) : ℕ) : ℝ) * α) < 1 / 4 := by
      intro r hr
      have h1 := hall r hr
      have h2 : distInt (((2 ^ (m + (r + 1)) : ℕ) : ℝ) * α - φ) < 1 / 8 := by
        by_cases hr1 : r + 1 < e
        · exact hall (r + 1) hr1
        · have heq : r + 1 = e := by omega
          rw [heq, show m + e = m + (0 + e) by omega, hper 0, add_zero]
          exact hall 0 (by omega)
      have hdiff : ((2 ^ (m + r) : ℕ) : ℝ) * α =
          (((2 ^ (m + (r + 1)) : ℕ) : ℝ) * α - φ) - (((2 ^ (m + r) : ℕ) : ℝ) * α - φ) := by
        rw [show m + (r + 1) = (m + r) + 1 by omega, pow_succ]; push_cast; ring
      have htri := distInt_sub_le (((2 ^ (m + (r + 1)) : ℕ) : ℝ) * α - φ)
        (((2 ^ (m + r) : ℕ) : ℝ) * α - φ)
      rw [← hdiff] at htri
      linarith
    let x : ℕ → ℝ := fun r => ((2 ^ (m + r) : ℕ) : ℝ) * α - (round (((2 ^ (m + r) : ℕ) : ℝ) * α) : ℝ)
    have hx_abs : ∀ r < e, |x r| < 1 / 4 := fun r hr => hsmall r hr
    have hx_e : x e = x 0 := by
      obtain ⟨t, ht⟩ := (dvd_two_pow_sub_one_iff hq).mpr (dvd_refl e)
      have hqpos : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
      have h1 : 2 ^ e = q * t + 1 := by
        have : 1 ≤ 2 ^ e := 𝕘; omega
      have heq : ((2 ^ (m + e) : ℕ) : ℝ) * α = ((2 ^ (m + 0) : ℕ) : ℝ) * α + (((2 ^ m * t * a : ℕ) : ℤ) : ℝ) := by
        dsimp [α]
        have h2nat : 2 ^ (m + e) = 2 ^ m * (q * t + 1) := by rw [pow_add, h1]
        have h2 : ((2 ^ (m + e) : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) * ((q * t + 1 : ℕ) : ℝ) := by
          exact_mod_cast h2nat
        rw [h2]
        have hqne : (q : ℝ) ≠ 0 := hqpos.ne'
        push_cast; field_simp [hqne]; ring
      dsimp [x]
      rw [heq, round_add_intCast]
      push_cast; ring
    have hx_step : ∀ r < e, x (r + 1) = 2 * x r := by
      intro r hr
      have hxr : |x r| < 1 / 4 := hx_abs r hr
      have hxr1 : |x (r + 1)| < 1 / 4 := by
        by_cases hr1 : r + 1 < e
        · exact hx_abs (r + 1) hr1
        · have : r + 1 = e := by omega
          rw [this, hx_e]; exact hx_abs 0 (by omega)
      have hint : ∃ k : ℤ, x (r + 1) - 2 * x r = (k : ℝ) := by
        refine ⟨2 * round (((2 ^ (m + r) : ℕ) : ℝ) * α) -
          round (((2 ^ (m + (r + 1)) : ℕ) : ℝ) * α), ?_⟩
        dsimp [x]
        rw [show m + (r + 1) = (m + r) + 1 by omega, pow_succ]
        push_cast; ring
      obtain ⟨k, hk⟩ := hint
      have hk_abs : |(k : ℝ)| < 1 := by
        rw [← hk]
        calc |x (r + 1) - 2 * x r| ≤ |x (r + 1)| + |2 * x r| := abs_sub _ _
          _ = |x (r + 1)| + 2 * |x r| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          _ < 1 / 4 + 2 * (1 / 4) := by linarith
          _ < 1 := by norm_num
      have hk0 : k = 0 := by
        have hk_lt : |k| < 1 := by exact_mod_cast hk_abs
        have := abs_lt.mp hk_lt
        omega
      rw [hk0, Int.cast_zero] at hk
      linarith
    have hx_pow : ∀ r ≤ e, x r = (2 : ℝ) ^ r * x 0 := by
      intro r hr
      induction r with
      | zero => simp
      | succ r ih =>
        rw [hx_step r (by omega), ih (by omega), pow_succ]
        ring
    have hx0_eq : (2 : ℝ) ^ e * x 0 = x 0 := by rw [← hx_pow e le_rfl, hx_e]
    have h2e_ne : (2 : ℝ) ^ e - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (2 : ℝ) ^ e := by
        have : 2 ≤ 2 ^ e := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ e := 𝓰 (by norm_num) (by omega)
        exact_mod_cast this
      linarith
    have hx0 : x 0 = 0 := by
      have : ((2 : ℝ) ^ e - 1) * x 0 = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left h2e_ne
    have hint0 : ((2 ^ m : ℕ) : ℝ) * ((a : ℝ) / (q : ℝ)) =
        (round (((2 ^ (m + 0) : ℕ) : ℝ) * α) : ℝ) := by
      dsimp [x, α] at hx0; simp only [add_zero] at hx0 ⊢; linarith
    set z : ℤ := round (((2 ^ (m + 0) : ℕ) : ℝ) * α)
    have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hmul_r : ((2 ^ m * a : ℕ) : ℝ) = (z : ℝ) * (q : ℝ) := by
      have h1 : ((2 ^ m : ℕ) : ℝ) * (a : ℝ) / (q : ℝ) = (z : ℝ) := by
        simpa [mul_div_assoc] using hint0
      have h2 := (div_eq_iff hqne).mp h1
      push_cast at h2 ⊢; exact h2
    have hmul_z : ((2 ^ m * a : ℕ) : ℤ) = z * (q : ℤ) := by exact_mod_cast hmul_r
    have hdvd_z : (q : ℤ) ∣ ((2 ^ m * a : ℕ) : ℤ) := ⟨z, by linarith⟩
    have hdvd_n : q ∣ 2 ^ m * a := 𝔜.mp hdvd_z
    have hcop2 : 𝒧 q (2 ^ m) := (Nat.coprime_two_right.mpr hq).pow_right m
    have hdvd_a : q ∣ a := hcop2.dvd_of_dvd_mul_left hdvd_n
    have hq_dvd_1 : q ∣ 1 := ķ hdvd_a dvd_rfl |> fun h => by
      rwa [𝒧.gcd_eq_one hcop] at h
    have : q ≤ 1 := 𝓌 one_pos hq_dvd_1
    omega
  set B : ℕ := L / e
  have hB1 : 1 ≤ B := 𝕶 heL (by omega)
  have hsum_low : (B : ℝ) * (1 / 8 : ℝ) ≤
      ∑ ν ∈ 𝒞 1 L, (1 - 𝓼 (2 * Real.pi * (((2 ^ ν : ℕ) : ℝ) * α - φ))) := by
    have h1 : (B : ℝ) * (1 / 8 : ℝ) ≤
        ∑ b ∈ 𝒥 B, ∑ r ∈ 𝒥 e,
          (1 - 𝓼 (2 * Real.pi * (((2 ^ (1 + b * e + r) : ℕ) : ℝ) * α - φ))) := by
      have hconst : (B : ℝ) * (1 / 8 : ℝ) = ∑ _b ∈ 𝒥 B, (1 / 8 : ℝ) := by
        simp [nsmul_eq_mul]
      rw [hconst]
      refine 𝒩 fun b _ => hblock (1 + b * e) (by omega)
    refine h1.trans ?_
    rw [← 𝕴]
    have hmaps : ∀ p ∈ (𝒥 B) ×ˢ (𝒥 e),
        1 + p.1 * e + p.2 ∈ 𝒞 1 L := by
      intro p hp
      obtain ⟨hb, hr⟩ := 𝓶.mp hp
      have hb' := 𝒻.mp hb
      have hr' := 𝒻.mp hr
      have hBe : B * e ≤ L := 𝔭 L e
      refine 𝒨.mpr ⟨by omega, ?_⟩
      have : (p.1 + 1) * e ≤ B * e := 𝔁 e hb'
      nlinarith
    have hinj : 𝔪 (fun p : ℕ × ℕ => 1 + p.1 * e + p.2)
        ↑((𝒥 B) ×ˢ (𝒥 e)) := by
      intro p1 hp1 p2 hp2 heq
      dsimp only at heq
      have hr1 := 𝒻.mp (𝓶.mp (𝒳.mp hp1)).2
      have hr2 := 𝒻.mp (𝓶.mp (𝒳.mp hp2)).2
      have hdiv : (e * p1.1 + p1.2) / e = (e * p2.1 + p2.2) / e := by
        congr 1; nlinarith
      rw [Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt hr1, Nat.div_eq_of_lt hr2, add_zero, add_zero] at hdiv
      exact Prod.ext hdiv (by nlinarith)
    have hsum_img : ∑ p ∈ (𝒥 B) ×ˢ (𝒥 e),
        (1 - 𝓼 (2 * Real.pi * (((2 ^ (1 + p.1 * e + p.2) : ℕ) : ℝ) * α - φ))) =
        ∑ ν ∈ ((𝒥 B) ×ˢ (𝒥 e)).image (fun p => 1 + p.1 * e + p.2),
          (1 - 𝓼 (2 * Real.pi * (((2 ^ ν : ℕ) : ℝ) * α - φ))) :=
      (𝓛
        (f := fun ν => 1 - 𝓼 (2 * Real.pi * (((2 ^ ν : ℕ) : ℝ) * α - φ))) hinj).symm
    rw [hsum_img]
    refine 𝒣 (𝓮.mpr hmaps)
      (fun ν _ _ => one_sub_cos_nonneg _)
  have hBL : (L : ℝ) / (2 * (e : ℝ)) ≤ (B : ℝ) := by
    have hdiv : e * B + L % e = L := 𝔢 L e
    have hmod : L % e < e := 𝕖 L (show 0 < e by omega)
    have hle : L < (B + 1) * e := by nlinarith
    have hle2 : L ≤ B * (2 * e) := by
      have : B + 1 ≤ 2 * B := by omega
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hle2
  have hsum_eq : ∑ ν ∈ 𝒞 1 L, (1 - 𝓼 (2 * Real.pi * (((2 ^ ν : ℕ) : ℝ) * α - φ))) =
      (L : ℝ) - ‖Gsum L α‖ := by
    rw [𝔝, 𝒿, 𝓷,
      show L + 1 - 1 = L by omega, nsmul_eq_mul, mul_one, ← hre, hrot]
  have hstep : (L : ℝ) / (16 * (e : ℝ)) ≤ (B : ℝ) * (1 / 8 : ℝ) := by
    have : (L : ℝ) / (16 * (e : ℝ)) = ((L : ℝ) / (2 * (e : ℝ))) * (1 / 8 : ℝ) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right hBL (by norm_num)
  have hfinal : (L : ℝ) / (16 * (e : ℝ)) ≤ (L : ℝ) - ‖Gsum L α‖ := by linarith
  have : (1 - 1 / (16 * (e : ℝ))) * (L : ℝ) = (L : ℝ) - (L : ℝ) / (16 * (e : ℝ)) := by ring
  linarith
lemma sum_inv_primes_dyadic (j : ℕ) (hj : 1 ≤ j) :
    ∑ p ∈ (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁, (1 : ℝ) / (p : ℝ) ≤ 4 / (j : ℝ) := by
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hlog2 : 0 < 𝒝 2 := 𝔑 (by norm_num)
  have h1 : ∀ p ∈ (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁,
      (1 : ℝ) / (p : ℝ) ≤ (𝒝 p / (2 ^ j : ℝ)) / ((j : ℝ) * 𝒝 2) := by
    intro p hp
    have ⟨hpI, hpr⟩ := 𝒜.mp hp
    have hplo := (𝔦.mp hpI).1
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have h2j_lt : (2 : ℝ) ^ j < (p : ℝ) := by exact_mod_cast hplo
    have hlogp : (j : ℝ) * 𝒝 2 ≤ 𝒝 (p : ℝ) := by
      calc (j : ℝ) * 𝒝 2 = 𝒝 ((2 : ℝ) ^ j) := (𝓩 2 j).symm
        _ ≤ 𝒝 (p : ℝ) := 𝒯 (by positivity) h2j_lt.le
    rw [le_div_iff₀ (by positivity)]
    have hinv : (1 : ℝ) / (p : ℝ) ≤ 1 / (2 ^ j : ℝ) :=
      one_div_le_one_div_of_le (by positivity) h2j_lt.le
    calc (1 : ℝ) / (p : ℝ) * ((j : ℝ) * 𝒝 2)
        ≤ (1 / (2 ^ j : ℝ)) * 𝒝 (p : ℝ) :=
          mul_le_mul hinv hlogp (by positivity) (by positivity)
      _ = 𝒝 (p : ℝ) / (2 ^ j : ℝ) := by ring
  calc ∑ p ∈ (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁, (1 : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁,
          (𝒝 p / (2 ^ j : ℝ)) / ((j : ℝ) * 𝒝 2) := 𝒩 h1
    _ = (∑ p ∈ (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁, 𝒝 p) /
          ((2 ^ j : ℝ) * ((j : ℝ) * 𝒝 2)) := by
        simp_rw [div_div, ← 𝔶]
    _ ≤ (Chebyshev.theta (2 ^ (j + 1) : ℕ)) / ((2 ^ j : ℝ) * ((j : ℝ) * 𝒝 2)) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        refine 𝒣 ?_ (fun p hp _ => 𝒴 (by exact_mod_cast (𝔫 hp).one_lt.le))
        intro p hp
        obtain ⟨hpI, hpr⟩ := 𝒜.mp hp
        exact 𝔚.mpr ⟨(𝔦.mp hpI).2, hpr⟩
    _ ≤ (𝒝 4 * ((2 ^ (j + 1) : ℕ) : ℝ)) / ((2 ^ j : ℝ) * ((j : ℝ) * 𝒝 2)) := by
        apply div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (𝒰 _))
          (by positivity)
    _ = 4 / (j : ℝ) := by
        have hlog4 : 𝒝 4 = 2 * 𝒝 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝓩]; norm_num
        rw [hlog4, 𝕒, 𝕗, pow_succ]
        have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
        field_simp [h2j, hjpos.ne', hlog2.ne']
        ring
lemma harmonic_le_log_add_one (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ 𝒞 1 n, (1 : ℝ) / (k : ℝ) ≤ 𝒝 (n : ℝ) + 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := 𝓀 hm
      rw [𝔘 (by omega)]
      have hih := ih hm1
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 𝒝 ((m + 1 : ℕ) : ℝ) - 𝒝 (m : ℝ) := by
        have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
        have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hm1pos.ne' hmpos.ne']
        have hinv : 𝒝 ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
            (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 := 𝓢 (div_pos hmpos hm1pos)
        have hneg : 𝒝 (((m + 1 : ℕ) : ℝ) / (m : ℝ)) =
            -𝒝 ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          rw [← Real.log_inv, inv_div]
        rw [hneg]
        have halg : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp [hm1pos.ne']; ring
        linarith
      linarith
lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hinter : 0 ≤ ∑ x ∈ s ∩ t, f x := 𝒶 fun x _ => hf x
  linarith
lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] {s : Finset α} {t : α → Finset β}
    {f : β → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using 𝓲 with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, 𝔷 ha]
    exact (sum_union_le_of_nonneg hf).trans (add_le_add le_rfl ih)
lemma sum_inv_primes_le (n : ℕ) (hn : 2 ≤ n) :
    ∑ p ∈ 𝓭 n, (1 : ℝ) / (p : ℝ) ≤ 4 * 𝒝 (𝒝 (n : ℝ) + 2) + 9 := by
  set K : ℕ := Nat.log 2 n with hK_def
  have hK1 : 1 ≤ K := 𝔨 (by norm_num) (by simpa using hn)
  have hsub : 𝓭 n ⊆
      ({2} : Finset ℕ) ∪ (𝒞 1 K).biUnion
        (fun j => (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁) := by
    intro p hp
    have ⟨hpn, hpr⟩ := 𝔚.mp hp
    rcases eq_or_lt_of_le hpr.two_le with rfl | hp2
    · exact Ė _ (ă 2)
    · refine Đ _ ?_
      refine 𝕽.mpr ⟨Nat.log 2 (p - 1), ?_, ?_⟩
      · refine 𝒨.mpr ⟨?_, ?_⟩
        · exact 𝔨 (by norm_num) (by omega)
        · exact 𝕙 (by omega)
      · refine 𝒜.mpr ⟨𝔦.mpr ⟨?_, ?_⟩, hpr⟩
        · have := 𝔄 2 (by omega : p - 1 ≠ 0)
          omega
        · have := 𝔮 (by norm_num : 1 < 2) (p - 1)
          omega
  have h1 : ∑ p ∈ 𝓭 n, (1 : ℝ) / (p : ℝ) ≤
      (1 / 2 : ℝ) + ∑ j ∈ 𝒞 1 K,
        ∑ p ∈ (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁, (1 : ℝ) / (p : ℝ) := by
    calc ∑ p ∈ 𝓭 n, (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ ({2} : Finset ℕ) ∪ (𝒞 1 K).biUnion
            (fun j => (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁), (1 : ℝ) / (p : ℝ) := 𝒣 hsub (fun _ _ _ => by positivity)
      _ ≤ (∑ p ∈ ({2} : Finset ℕ), (1 : ℝ) / (p : ℝ)) +
          ∑ p ∈ (𝒞 1 K).biUnion
            (fun j => (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁), (1 : ℝ) / (p : ℝ) :=
          sum_union_le_of_nonneg (fun _ => by positivity)
      _ ≤ (1 / 2 : ℝ) + ∑ j ∈ 𝒞 1 K,
            ∑ p ∈ (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁, (1 : ℝ) / (p : ℝ) := by
          simp only [𝕄, 𝕗]
          exact add_le_add le_rfl (sum_biUnion_le_of_nonneg (f := fun p : ℕ => (1 : ℝ) / (p : ℝ))
            (fun _ => by positivity))
  have h2 : ∑ j ∈ 𝒞 1 K,
      ∑ p ∈ (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁, (1 : ℝ) / (p : ℝ) ≤
      4 * (𝒝 (K : ℝ) + 1) := by
    calc _ ≤ ∑ j ∈ 𝒞 1 K, (4 : ℝ) / (j : ℝ) := 𝒩 fun j hj => sum_inv_primes_dyadic j (𝒨.mp hj).1
      _ = 4 * ∑ j ∈ 𝒞 1 K, (1 : ℝ) / (j : ℝ) := by
          rw [𝒭]; refine 𝒢 rfl fun j _ => by ring
      _ ≤ 4 * (𝒝 (K : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (harmonic_le_log_add_one K hK1) (by norm_num)
  have hK_le : (K : ℝ) ≤ 𝒝 (n : ℝ) / 𝒝 2 := by
    have h2K : (2 : ℝ) ^ K ≤ (n : ℝ) := by
      exact_mod_cast 𝔄 2 (by omega : n ≠ 0)
    have hlog := 𝒯 (by positivity) h2K
    rw [𝓩] at hlog
    exact (le_div_iff₀ (𝔑 (by norm_num))).mpr hlog
  have hlogK : 𝒝 (K : ℝ) ≤ 𝒝 (𝒝 (n : ℝ) + 2) + 1 := by
    have hlog2_ge : (1 / 2 : ℝ) ≤ 𝒝 2 := by linarith [𝖆]
    have hK_le2 : (K : ℝ) ≤ 2 * (𝒝 (n : ℝ) + 2) := by
      have hln : 0 ≤ 𝒝 (n : ℝ) := 𝒴 (by exact_mod_cast (by omega : 1 ≤ n))
      have hdiv : 𝒝 (n : ℝ) / 𝒝 2 ≤ 𝒝 (n : ℝ) / (1 / 2) :=
        div_le_div_of_nonneg_left hln (by norm_num) hlog2_ge
      linarith
    calc 𝒝 (K : ℝ) ≤ 𝒝 (2 * (𝒝 (n : ℝ) + 2)) := 𝒯 (by exact_mod_cast hK1) hK_le2
      _ = 𝒝 2 + 𝒝 (𝒝 (n : ℝ) + 2) := 𝕐 (by norm_num) (by
            have := 𝒴 (show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))
            linarith)
      _ ≤ 𝒝 (𝒝 (n : ℝ) + 2) + 1 := by linarith [𝔟]
  linarith
lemma prod_prime_ratio_le {M : ℕ} (hM : 3 ≤ M) :
    ((M : ℝ) / (M.totient : ℝ)) ≤ 𝒠 20 * (𝒝 (𝒝 (M : ℝ) + 2) + 2) ^ 8 := by
  have hM0 : M ≠ 0 := by omega
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hφpos : (0 : ℝ) < M.totient := by exact_mod_cast 𝓫.mpr (by omega)
  have hprod_eq : (M : ℝ) / (M.totient : ℝ) =
      ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hcast : (M.totient : ℝ) = (M : ℝ) * ∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹) := by
      have hq := 𝕂 M
      have hcast_q : ((M.totient : ℚ) : ℝ) =
          (((M : ℚ) * ∏ p ∈ M.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
        exact_mod_cast hq
      simpa only [𝖗, Ģ, Ē, Ġ, ġ, ģ] using hcast_q
    rw [hcast, div_mul_eq_div_div, div_self hMpos.ne', one_div, ← 𝔂]
    refine 𝓒 rfl fun p hp => ?_
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒡 hp).two_le
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp0, hp1]
  rw [hprod_eq]
  set y : ℕ := max 2 ⌈𝒝 (M : ℝ)⌉₊
  have hy2 : 2 ≤ y := le_max_left _ _
  have hy_ge_log : 𝒝 (M : ℝ) ≤ (y : ℝ) :=
    (𝖙 _).trans (by exact_mod_cast le_max_right 2 ⌈𝒝 (M : ℝ)⌉₊)
  have hy_le_log : (y : ℝ) ≤ 𝒝 (M : ℝ) + 2 := by
    have hlogM1 : 1 ≤ 𝒝 (M : ℝ) := by
      have h3 : 𝒠 1 ≤ (M : ℝ) := by
        have hM3r : (3 : ℝ) ≤ M := by exact_mod_cast hM
        linarith [𝔲]
      calc (1 : ℝ) = 𝒝 (𝒠 1) := (𝕧 1).symm
        _ ≤ 𝒝 (M : ℝ) := 𝒯 (𝓊 1) h3
    have hceil : (⌈𝒝 (M : ℝ)⌉₊ : ℝ) < 𝒝 (M : ℝ) + 1 := ŀ (by linarith)
    have hmax : (y : ℝ) = max (2 : ℝ) (⌈𝒝 (M : ℝ)⌉₊ : ℝ) := by
      dsimp [y]; push_cast; rfl
    rw [hmax]
    exact max_le (by linarith) (by linarith)
  have hsplit := (𝕲 M.primeFactors (fun p => p ≤ y)
    (fun p => (p : ℝ) / ((p : ℝ) - 1))).symm
  rw [hsplit]
  have hsmall : ∏ p ∈ M.primeFactors.filter (fun p => p ≤ y), ((p : ℝ) / ((p : ℝ) - 1)) ≤ 𝒠 18 * (𝒝 (𝒝 (M : ℝ) + 2) + 2) ^ 8 := by
    have hstep : ∏ p ∈ M.primeFactors.filter (fun p => p ≤ y), ((p : ℝ) / ((p : ℝ) - 1)) ≤
        ∏ p ∈ 𝓭 y, 𝒠 (2 / (p : ℝ)) := by
      have hsub : M.primeFactors.filter (fun p => p ≤ y) ⊆ 𝓭 y := by
        intro p hp
        obtain ⟨hpm, hpy⟩ := 𝒜.mp hp
        exact 𝔚.mpr ⟨hpy, 𝒡 hpm⟩
      calc _ ≤ ∏ p ∈ M.primeFactors.filter (fun p => p ≤ y), 𝒠 (2 / (p : ℝ)) := by
            refine 𝔖 (fun p hp => by
              have h2 : (2 : ℝ) ≤ p := by
                exact_mod_cast (𝒡 (𝒜.mp hp).1).two_le
              have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
              positivity) fun p hp => ?_
            have h2 : (2 : ℝ) ≤ p := by
              exact_mod_cast (𝒡 (𝒜.mp hp).1).two_le
            have hle : (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 2 / (p : ℝ) := by
              rw [div_le_iff₀ (by linarith)]
              have : (1 + 2 / (p : ℝ)) * ((p : ℝ) - 1) = (p : ℝ) + 1 - 2 / (p : ℝ) := by
                field_simp; ring
              have : 2 / (p : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr h2
              linarith
            exact hle.trans (by linarith [𝓎 (2 / (p : ℝ))])
        _ ≤ ∏ p ∈ 𝓭 y, 𝒠 (2 / (p : ℝ)) := by
            rw [← ľ hsub]
            exact le_mul_of_one_le_left (𝓽 fun _ _ => (𝓊 _).le)
              (İ fun _ _ => 𝖚 (by positivity))
    refine hstep.trans ?_
    rw [← 𝖍]
    have hsum : ∑ p ∈ 𝓭 y, (2 : ℝ) / (p : ℝ) ≤
        8 * 𝒝 (𝒝 (y : ℝ) + 2) + 18 := by
      have : ∑ p ∈ 𝓭 y, (2 : ℝ) / (p : ℝ) = 2 * ∑ p ∈ 𝓭 y, (1 : ℝ) / (p : ℝ) := by
        rw [𝒭]; refine 𝒢 rfl fun _ _ => by ring
      rw [this]
      linarith [sum_inv_primes_le y hy2]
    calc 𝒠 (∑ p ∈ 𝓭 y, (2 : ℝ) / (p : ℝ))
        ≤ 𝒠 (8 * 𝒝 (𝒝 (y : ℝ) + 2) + 18) := 𝔏.mpr hsum
      _ = 𝒠 18 * 𝒠 (8 * 𝒝 (𝒝 (y : ℝ) + 2)) := by
          rw [ę]; ring
      _ = 𝒠 18 * (𝒝 (y : ℝ) + 2) ^ 8 := by
          rw [show (8 : ℝ) * 𝒝 (𝒝 (y : ℝ) + 2) =
            ((8 : ℕ) : ℝ) * 𝒝 (𝒝 (y : ℝ) + 2) by norm_num]
          rw [𝓠, Ę (by
            have := 𝒴 (show (1 : ℝ) ≤ y by exact_mod_cast (by omega : 1 ≤ y))
            linarith)]
      _ ≤ 𝒠 18 * (𝒝 (𝒝 (M : ℝ) + 2) + 2) ^ 8 := by
          apply mul_le_mul_of_nonneg_left _ (𝓊 18).le
          apply pow_le_pow_left₀ (by
            have := 𝒴 (show (1 : ℝ) ≤ y by exact_mod_cast (by omega : 1 ≤ y))
            linarith)
          linarith [𝒯 (by exact_mod_cast (by omega : 0 < y)) hy_le_log]
  have hlarge : ∏ p ∈ M.primeFactors.filter (fun p => ¬ p ≤ y), ((p : ℝ) / ((p : ℝ) - 1)) ≤ 𝒠 2 := by
    set Lset := M.primeFactors.filter (fun p => ¬ p ≤ y)
    have hprod_le_M : (∏ p ∈ Lset, p) ≤ M := by
      have hdvd : (∏ p ∈ Lset, p) ∣ M := by
        refine 𝓧 M (fun p hp => (𝒡 (𝒜.mp hp).1).prime)
          (fun p hp => 𝒹 (𝒜.mp hp).1)
      exact 𝓌 (by omega) hdvd
    have hcard_le : (Lset.card : ℝ) ≤ 2 * (y : ℝ) := by
      have hlow : (y : ℝ) ^ Lset.card ≤ (M : ℝ) := by
        have h1 : y ^ Lset.card ≤ ∏ p ∈ Lset, p := by
          calc y ^ Lset.card = ∏ _p ∈ Lset, y := by simp
            _ ≤ ∏ p ∈ Lset, p := Ğ fun p hp => by
              have := (𝒜.mp hp).2; omega
        exact_mod_cast h1.trans hprod_le_M
      have hylog : (1 / 2 : ℝ) ≤ 𝒝 (y : ℝ) := by
        have h2y : (2 : ℝ) ≤ y := by exact_mod_cast hy2
        have hlog2 := 𝒯 (by norm_num) h2y
        linarith [𝖆]
      have hlog := 𝒯 (by positivity) hlow
      rw [𝓩] at hlog
      have h1 : (Lset.card : ℝ) * (1 / 2 : ℝ) ≤ (Lset.card : ℝ) * 𝒝 (y : ℝ) :=
        mul_le_mul_of_nonneg_left hylog (𝒰 _)
      linarith [hy_ge_log]
    have hterm : ∀ p ∈ Lset, (p : ℝ) / ((p : ℝ) - 1) ≤ 𝒠 (1 / (y : ℝ)) := by
      intro p hp
      have hpy : y + 1 ≤ p := by have := (𝒜.mp hp).2; omega
      have hp1 : (y : ℝ) ≤ (p : ℝ) - 1 := by
        have : (y : ℝ) + 1 ≤ p := by exact_mod_cast hpy
        linarith
      have hypos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
      have hfrac : (p : ℝ) / ((p : ℝ) - 1) ≤ 1 + 1 / (y : ℝ) := by
        have : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
          have : (p : ℝ) - 1 ≠ 0 := by linarith
          field_simp; ring
        rw [this]
        exact add_le_add le_rfl (one_div_le_one_div_of_le hypos hp1)
      exact hfrac.trans (by linarith [𝓎 (1 / (y : ℝ))])
    calc ∏ p ∈ Lset, (p : ℝ) / ((p : ℝ) - 1)
        ≤ ∏ _p ∈ Lset, 𝒠 (1 / (y : ℝ)) := 𝔖 (fun p hp => by
            have h2 : (2 : ℝ) ≤ p := by
              exact_mod_cast (𝒡 (𝒜.mp hp).1).two_le
            have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity) hterm
      _ = (𝒠 (1 / (y : ℝ))) ^ Lset.card := by simp
      _ = 𝒠 ((Lset.card : ℝ) * (1 / (y : ℝ))) := by rw [← 𝓠]
      _ ≤ 𝒠 2 := by
          apply 𝔏.mpr
          have hypos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
          rw [mul_one_div, div_le_iff₀ hypos]
          linarith
  calc (∏ p ∈ M.primeFactors.filter (fun p => p ≤ y), (p : ℝ) / ((p : ℝ) - 1)) *
        (∏ p ∈ M.primeFactors.filter (fun p => ¬ p ≤ y), (p : ℝ) / ((p : ℝ) - 1))
      ≤ (𝒠 18 * (𝒝 (𝒝 (M : ℝ) + 2) + 2) ^ 8) * 𝒠 2 :=
        mul_le_mul hsmall hlarge (𝓽 fun p hp => by
          have h2 : (2 : ℝ) ≤ p := by
            exact_mod_cast (𝒡 (𝒜.mp hp).1).two_le
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity) (by positivity)
    _ = 𝒠 20 * (𝒝 (𝒝 (M : ℝ) + 2) + 2) ^ 8 := by
        rw [show (20 : ℝ) = 18 + 2 by norm_num, ę]; ring
lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ 𝒞 1 N, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  induction N with
  | zero => simp
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have hm1 : 1 ≤ m := 𝓀 hm
      have htel : ∀ n : ℕ, 1 ≤ n →
          ∑ k ∈ 𝒞 1 n, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (n : ℝ) := by
        intro n hn
        induction n with
        | zero => omega
        | succ r ihr =>
          by_cases hr : r = 0
          · subst hr; norm_num
          · have hr1 : 1 ≤ r := 𝓀 hr
            rw [𝔘 (by omega)]
            have hstep := ihr hr1
            have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
            have hr1pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
            have hcmp : (1 : ℝ) / (((r + 1 : ℕ) : ℝ) ^ 2) ≤
                1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
              push_cast
              have : 1 / (r : ℝ) - 1 / ((r : ℝ) + 1) = 1 / ((r : ℝ) * ((r : ℝ) + 1)) := by
                field_simp [hrpos.ne', hr1pos.ne']; ring
              rw [this]
              apply one_div_le_one_div_of_le (mul_pos hrpos hr1pos)
              nlinarith
            linarith
      have h := htel (m + 1) (by omega)
      have : (0 : ℝ) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by positivity
      linarith
lemma primeFactors_prod_of_prime {T : Finset ℕ} (hpr : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).primeFactors = T := by
  induction T using 𝓲 with
  | empty => simp
  | insert a s ha ih =>
    have ha_pr := hpr a (𝓖 a s)
    have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hpr p (𝓘 hp)
    have hs_ne : (∏ p ∈ s, p) ≠ 0 := 𝔯.mpr fun p hp => (hs_pr p hp).ne_zero
    rw [𝓗 ha, Nat.primeFactors_mul ha_pr.ne_zero hs_ne, ā ha_pr, ih hs_pr, Finset.singleton_union]
lemma sum_sqfree_divisors_eq_prod {M : ℕ} (hM : M ≠ 0) :
    ∑ q ∈ M.divisors.filter Squarefree, ((q : ℝ) / ((q.totient : ℝ) ^ 2)) =
      ∏ p ∈ M.primeFactors, (1 + (p : ℝ) / (((p : ℝ) - 1) ^ 2)) := by
  rw [𝔕]
  symm
  refine 𝔧 (fun T : Finset ℕ => ∏ p ∈ T, p) (fun q => q.primeFactors)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have hsub := 𝒲.mp hT
    have hpr : ∀ p ∈ T, p.Prime := fun p hp => 𝒡 (hsub hp)
    refine 𝒜.mpr ⟨𝒸.mpr ⟨?_, hM⟩, ?_⟩
    · exact 𝓧 M (fun p hp => (hpr p hp).prime)
        (fun p hp => 𝒹 (hsub hp))
    · exact 𝔉.mpr fun p hp => by
        intro hsq
        have hprod_ne : (∏ q ∈ T, q) ≠ 0 :=
          𝔯.mpr fun q hq => (hpr q hq).ne_zero
        rw [← sq] at hsq
        have hfac := (𝓯 hp hprod_ne).mp hsq
        rw [𝕭 (fun q hq => (hpr q hq).ne_zero), Finsupp.finsetSum_apply] at hfac
        have hsum_le : ∑ q ∈ T, (q.factorization p) ≤ 1 := by
          by_cases hpT : p ∈ T
          · rw [← 𝓸 _ _ hpT]
            have h1 : p.factorization p = 1 := hp.factorization_self
            have h2 : ∑ q ∈ T.erase p, q.factorization p = 0 := 𝓄 fun q hq => by
                have hqpr := hpr q (𝔙 hq)
                have hne : q ≠ p := 𝔃 hq
                exact 𝒾
                  (fun hd => hne (((𝓅 hp hqpr).mp hd).symm))
            omega
          · have h2 : ∑ q ∈ T, q.factorization p = 0 := 𝓄 fun q hq => by
                have hqpr := hpr q hq
                have hne : q ≠ p := fun h => hpT (h ▸ hq)
                exact 𝒾
                  (fun hd => hne (((𝓅 hp hqpr).mp hd).symm))
            omega
        omega
  · intro q hq
    obtain ⟨hdvd, _⟩ := 𝒜.mp hq
    exact 𝒲.mpr (𝔤 (𝒪 hdvd) hM)
  · intro T hT
    have hsub := 𝒲.mp hT
    have hpr : ∀ p ∈ T, p.Prime := fun p hp => 𝒡 (hsub hp)
    exact primeFactors_prod_of_prime hpr
  · intro q hq
    obtain ⟨hdvd, hsq⟩ := 𝒜.mp hq
    exact 𝒼 hsq
  · intro T hT
    have hsub := 𝒲.mp hT
    have hpr : ∀ p ∈ T, p.Prime := fun p hp => 𝒡 (hsub hp)
    have htot : (∏ p ∈ T, p).totient = ∏ p ∈ T, (p - 1) := by
      induction T using 𝓲 with
      | empty => simp
      | insert a s ha ih =>
        have ha_pr := hpr a (𝓖 a s)
        have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hpr p (𝓘 hp)
        have hcop : 𝒧 a (∏ p ∈ s, p) := 𝕛 fun p hp =>
            (𝔴 ha_pr (hs_pr p hp)).mpr fun h => ha (h ▸ hp)
        rw [𝓗 ha, 𝕌 hcop, 𝖒 ha_pr,
          ih (𝒲.mpr (𝖞 (ĝ a s) hsub))
            (𝖞 (ĝ a s) hsub) hs_pr, 𝓗 ha]
    rw [htot]
    push_cast
    rw [𝕟, 𝕤]
    congr 1
    congr 1
    refine 𝓒 rfl fun p hp => ?_
    rw [𝔆 (hpr p hp).one_lt.le, 𝓿]
theorem erdos_ord2_sum {x : ℕ} (hx : 1 ≤ x)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q ∧ ord2 q ≤ x) :
    ∑ q ∈ S, ((q : ℝ) / ((q.totient : ℝ) ^ 2)) ≤ 𝒠 22 * (𝒝 ((x : ℝ) ^ 2 + 2) + 2) ^ 8 := by
  set M := ∏ e ∈ 𝒞 1 x, (2 ^ e - 1)
  have hMpos : 0 < M := by
    refine 𝖕 fun e he => ?_
    have he1 := (𝒨.mp he).1
    have : 2 ≤ 2 ^ e := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ e := 𝓰 (by norm_num) he1
    omega
  have hS_sub : S ⊆ M.divisors.filter Squarefree := by
    intro q hq
    obtain ⟨hodd, hsq, hord⟩ := hS q hq
    refine 𝒜.mpr ⟨𝒸.mpr ⟨?_, hMpos.ne'⟩, hsq⟩
    have hord_pos := ord2_pos_of_odd hodd
    have hdvd1 : q ∣ 2 ^ ord2 q - 1 := (dvd_two_pow_sub_one_iff hodd).mpr dvd_rfl
    exact hdvd1.trans (đ (fun e => 2 ^ e - 1)
      (𝒨.mpr ⟨hord_pos, hord⟩))
  have hsum_le : ∑ q ∈ S, ((q : ℝ) / ((q.totient : ℝ) ^ 2)) ≤
      ∏ p ∈ M.primeFactors, (1 + (p : ℝ) / (((p : ℝ) - 1) ^ 2)) := by
    rw [← sum_sqfree_divisors_eq_prod hMpos.ne']
    exact 𝒣 hS_sub (fun _ _ _ => by positivity)
  refine hsum_le.trans ?_
  have hfac : ∏ p ∈ M.primeFactors, (1 + (p : ℝ) / (((p : ℝ) - 1) ^ 2)) ≤
      (∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) *
        (∏ p ∈ M.primeFactors, (1 + 1 / (((p : ℝ) - 1) ^ 2))) := by
    rw [← 𝔰]
    refine 𝔖 (fun _ _ => by positivity) fun p hp => ?_
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒡 hp).two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hlhs : 1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2 = ((p : ℝ) ^ 2 - (p : ℝ) + 1) / ((p : ℝ) - 1) ^ 2 := by
      field_simp [hp1.ne']; ring
    have hrhs : (p : ℝ) / ((p : ℝ) - 1) * (1 + 1 / ((p : ℝ) - 1) ^ 2) =
        ((p : ℝ) * (((p : ℝ) - 1) ^ 2 + 1)) / ((p : ℝ) - 1) ^ 3 := by
      field_simp [hp1.ne']
    rw [hlhs, hrhs, div_le_div_iff₀ (pow_pos hp1 2) (pow_pos hp1 3)]
    nlinarith
  refine hfac.trans ?_
  have hprod2 : ∏ p ∈ M.primeFactors, (1 + 1 / (((p : ℝ) - 1) ^ 2)) ≤ 𝒠 2 := by
    have h1 : ∏ p ∈ M.primeFactors, (1 + 1 / (((p : ℝ) - 1) ^ 2)) ≤
        ∏ p ∈ M.primeFactors, 𝒠 (1 / (((p : ℝ) - 1) ^ 2)) := 𝔖 (fun _ _ => by positivity)
        (fun p _ => by linarith [𝓎 (1 / (((p : ℝ) - 1) ^ 2))])
    refine h1.trans ?_
    rw [← 𝖍]
    apply 𝔏.mpr
    have hsum_img : ∑ p ∈ M.primeFactors, (1 : ℝ) / (((p : ℝ) - 1) ^ 2) =
        ∑ k ∈ M.primeFactors.image (fun p : ℕ => p - 1), (1 : ℝ) / ((k : ℝ) ^ 2) := by
      rw [𝓛 (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2))]
      · refine 𝒢 rfl fun p hp => ?_
        have h1p : 1 ≤ p := (𝒡 hp).one_lt.le
        rw [𝔆 h1p, 𝓿]
      · intro a ha b hb hab
        dsimp only at hab
        have ha1 := (𝒡 (𝒳.mp ha)).two_le
        have hb1 := (𝒡 (𝒳.mp hb)).two_le
        omega
    rw [hsum_img]
    have hsub : M.primeFactors.image (fun p : ℕ => p - 1) ⊆ 𝒞 1 M := by
      intro k hk
      obtain ⟨p, hp, rfl⟩ := 𝔅.mp hk
      have hpr := 𝒡 hp
      have hle := 𝓌 hMpos (𝒹 hp)
      exact 𝒨.mpr ⟨by have := hpr.two_le; omega, by omega⟩
    exact (𝒣 hsub (fun _ _ _ => by positivity)).trans
      (sum_inv_sq_le_two M)
  have hprod1 : ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤ 𝒠 20 * (𝒝 ((x : ℝ) ^ 2 + 2) + 2) ^ 8 := by
    by_cases hM3 : 3 ≤ M
    · have hM_le_2pow : M ≤ 2 ^ (x ^ 2) := by
        calc M = ∏ e ∈ 𝒞 1 x, (2 ^ e - 1) := rfl
          _ ≤ ∏ _e ∈ 𝒞 1 x, 2 ^ x := by
              refine Ğ fun e he => ?_
              have hex := (𝒨.mp he).2
              exact le_trans (𝖈 _ 1) (𝓰 (by norm_num) hex)
          _ = (2 ^ x) ^ x := by
              rw [Finset.prod_const, 𝓷, show x + 1 - 1 = x by omega]
          _ = 2 ^ (x ^ 2) := by rw [← pow_mul, sq]
      have hlogM : 𝒝 (M : ℝ) ≤ (x : ℝ) ^ 2 := by
        have hM_r : (M : ℝ) ≤ (2 : ℝ) ^ (x ^ 2) := by exact_mod_cast hM_le_2pow
        calc 𝒝 (M : ℝ) ≤ 𝒝 ((2 : ℝ) ^ (x ^ 2)) := 𝒯 (by exact_mod_cast hMpos) hM_r
          _ = ((x ^ 2 : ℕ) : ℝ) * 𝒝 2 := 𝓩 2 (x ^ 2)
          _ ≤ (x : ℝ) ^ 2 := by
              push_cast
              have h2 : 𝒝 2 ≤ 1 := by linarith [𝔟]
              nlinarith [sq_nonneg (x : ℝ)]
      have hprod_eq : ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
          (M : ℝ) / (M.totient : ℝ) := by
        have hcast : (M.totient : ℝ) = (M : ℝ) * ∏ p ∈ M.primeFactors, (1 - ((p : ℝ))⁻¹) := by
          have hq := 𝕂 M
          have hcast_q : ((M.totient : ℚ) : ℝ) =
              (((M : ℚ) * ∏ p ∈ M.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by
            exact_mod_cast hq
          simpa only [𝖗, Ģ, Ē, Ġ, ġ, ģ] using hcast_q
        rw [hcast, div_mul_eq_div_div, div_self (by exact_mod_cast hMpos.ne'), one_div,
          ← 𝔂]
        refine 𝓒 rfl fun p hp => ?_
        have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒡 hp).two_le
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp0, hp1]
      rw [hprod_eq]
      refine (prod_prime_ratio_le hM3).trans ?_
      apply mul_le_mul_of_nonneg_left _ (𝓊 20).le
      apply pow_le_pow_left₀ (by
        have := 𝒴 (show (1 : ℝ) ≤ 𝒝 (M : ℝ) + 2 by
          linarith [𝒴 (show (1 : ℝ) ≤ M by exact_mod_cast (by omega : 1 ≤ M))])
        linarith)
      have hlogM0 : 0 ≤ 𝒝 (M : ℝ) := 𝒴 (by exact_mod_cast (by omega : 1 ≤ M))
      linarith [𝒯 (by linarith) (show 𝒝 (M : ℝ) + 2 ≤ (x : ℝ) ^ 2 + 2 by linarith)]
    ·
      have hM_cases : M = 1 ∨ M = 2 := by omega
      have hle2 : ∏ p ∈ M.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤ 2 := by
        rcases hM_cases with hM1 | hM2
        · rw [hM1]; simp
        · rw [hM2, ā 𝔇]; norm_num
      have hlog_nn : 0 ≤ 𝒝 ((x : ℝ) ^ 2 + 2) := 𝒴 (by nlinarith [sq_nonneg (x : ℝ)])
      have hpow : (2 : ℝ) ≤ (𝒝 ((x : ℝ) ^ 2 + 2) + 2) ^ 8 := by
        calc (2 : ℝ) ≤ 2 ^ 8 := by norm_num
          _ ≤ (𝒝 ((x : ℝ) ^ 2 + 2) + 2) ^ 8 := pow_le_pow_left₀ (by norm_num) (by linarith) 8
      have he20 : (1 : ℝ) ≤ 𝒠 20 := 𝖚 (by norm_num)
      nlinarith
  calc (∏ p ∈ M.primeFactors, (p : ℝ) / ((p : ℝ) - 1)) *
        (∏ p ∈ M.primeFactors, (1 + 1 / (((p : ℝ) - 1) ^ 2)))
      ≤ (𝒠 20 * (𝒝 ((x : ℝ) ^ 2 + 2) + 2) ^ 8) * 𝒠 2 :=
        mul_le_mul hprod1 hprod2 (𝓽 fun _ _ => by positivity) (by positivity)
    _ = 𝒠 22 * (𝒝 ((x : ℝ) ^ 2 + 2) + 2) ^ 8 := by
        rw [show (22 : ℝ) = 20 + 2 by norm_num, ę]; ring
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex
namespace Gallagher
lemma two_pow_add_eq_iff {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d)
    (heq : 2 ^ a + 2 ^ b = 2 ^ c + 2 ^ d) : a = c ∧ b = d := by
  have hodd_gt1 : ∀ m : ℕ, 1 ≤ m → ¬ (2 ∣ 1 + 2 ^ m) := by
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [pow_succ]; omega
  have hval : ∀ x m : ℕ, 1 ≤ m → (2 ^ x * (1 + 2 ^ m)).factorization 2 = x := by
    intro x m hm
    have hne1 : 2 ^ x ≠ 0 := by positivity
    have hne2 : 1 + 2 ^ m ≠ 0 := by positivity
    rw [Nat.factorization_mul hne1 hne2, Finsupp.add_apply,
      𝓁.factorization_pow 𝔇, Finsupp.single_eq_same, 𝒾 (hodd_gt1 m hm), add_zero]
  by_cases h1 : a = b
  · subst h1
    have h2 : 2 ^ a + 2 ^ a = 2 ^ (a + 1) := by rw [pow_succ]; ring
    rw [h2] at heq
    by_cases h3 : c = d
    · subst h3
      have h4 : 2 ^ c + 2 ^ c = 2 ^ (c + 1) := by rw [pow_succ]; ring
      rw [h4] at heq
      have h5 : a + 1 = c + 1 := ě (by norm_num : 1 < 2) heq
      omega
    · have hlt : c < d := lt_of_le_of_ne hcd h3
      have hfac : 2 ^ c + 2 ^ d = 2 ^ c * (1 + 2 ^ (d - c)) := by
        rw [mul_add, mul_one, ← pow_add, 𝕞 hcd]
      rw [hfac] at heq
      have hdvd : 1 + 2 ^ (d - c) ∣ 2 ^ (a + 1) := ⟨2 ^ c, by linarith⟩
      obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow 𝔇).mp hdvd
      have hr_gt1 : 1 < 2 ^ r := by
        rw [← hr]
        have : 1 ≤ 2 ^ (d - c) := 𝕘
        have : 2 ≤ 2 ^ (d - c) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (d - c) := 𝓰 (by norm_num) (by omega)
        omega
      have hr_pos : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        subst hr0; norm_num at hr_gt1
      have h2dvd : 2 ∣ 1 + 2 ^ (d - c) := by
        rw [hr]; exact dvd_pow_self 2 (by omega)
      exact (hodd_gt1 (d - c) (by omega) h2dvd).elim
  · have hlt1 : a < b := lt_of_le_of_ne hab h1
    by_cases h3 : c = d
    · subst h3
      have h4 : 2 ^ c + 2 ^ c = 2 ^ (c + 1) := by rw [pow_succ]; ring
      have hfac : 2 ^ a + 2 ^ b = 2 ^ a * (1 + 2 ^ (b - a)) := by
        rw [mul_add, mul_one, ← pow_add, 𝕞 hab]
      rw [h4, hfac] at heq
      have hdvd : 1 + 2 ^ (b - a) ∣ 2 ^ (c + 1) := ⟨2 ^ a, by linarith⟩
      obtain ⟨r, -, hr⟩ := (Nat.dvd_prime_pow 𝔇).mp hdvd
      have hr_pos : 1 ≤ r := by
        by_contra h0
        have hr0 : r = 0 := by omega
        subst hr0
        have : 2 ≤ 2 ^ (b - a) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (b - a) := 𝓰 (by norm_num) (by omega)
        rw [pow_zero] at hr; omega
      have h2dvd : 2 ∣ 1 + 2 ^ (b - a) := by rw [hr]; exact dvd_pow_self 2 (by omega)
      exact (hodd_gt1 (b - a) (by omega) h2dvd).elim
    · have hlt2 : c < d := lt_of_le_of_ne hcd h3
      have hfac1 : 2 ^ a + 2 ^ b = 2 ^ a * (1 + 2 ^ (b - a)) := by
        rw [mul_add, mul_one, ← pow_add, 𝕞 hab]
      have hfac2 : 2 ^ c + 2 ^ d = 2 ^ c * (1 + 2 ^ (d - c)) := by
        rw [mul_add, mul_one, ← pow_add, 𝕞 hcd]
      rw [hfac1, hfac2] at heq
      have hac : a = c := by
        have hv := congrArg (fun n : ℕ => n.factorization 2) heq
        rw [hval a (b - a) (by omega), hval c (d - c) (by omega)] at hv
        exact hv
      subst hac
      have hbd_pow : 2 ^ b = 2 ^ d := by
        have : 2 ^ a + 2 ^ b = 2 ^ a + 2 ^ d := by rw [hfac1, hfac2]; exact heq
        omega
      exact ⟨rfl, ě (by norm_num : 1 < 2) hbd_pow⟩
lemma card_two_pow_pair_eq_le (L m : ℕ) :
    ((𝓂 : Finset (Fin L × Fin L)).filter
      (fun p => 2 ^ ((p.1 : ℕ) + 1) + 2 ^ ((p.2 : ℕ) + 1) = m)).card ≤ 2 := by
  set S := (𝓂 : Finset (Fin L × Fin L)).filter
    (fun p => 2 ^ ((p.1 : ℕ) + 1) + 2 ^ ((p.2 : ℕ) + 1) = m)
  by_cases hne : S.Nonempty
  · obtain ⟨p0, hp0⟩ := hne
    have hm0 : 2 ^ ((p0.1 : ℕ) + 1) + 2 ^ ((p0.2 : ℕ) + 1) = m := (𝒜.mp hp0).2
    have hsub : S ⊆ {p0, (p0.2, p0.1)} := by
      intro p hp
      have hm : 2 ^ ((p.1 : ℕ) + 1) + 2 ^ ((p.2 : ℕ) + 1) = m := (𝒜.mp hp).2
      rcases le_total (p.1 : ℕ) (p.2 : ℕ) with h1 | h1 <;>
      rcases le_total (p0.1 : ℕ) (p0.2 : ℕ) with h2 | h2
      · have ⟨ha, hb⟩ := two_pow_add_eq_iff (𝔊 h1) (𝔊 h2)
          (hm.trans hm0.symm)
        have hpeq : p = p0 := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        simp [hpeq]
      · have ⟨ha, hb⟩ := two_pow_add_eq_iff (𝔊 h1) (𝔊 h2)
          (by linarith : 2 ^ ((p.1 : ℕ) + 1) + 2 ^ ((p.2 : ℕ) + 1) =
            2 ^ ((p0.2 : ℕ) + 1) + 2 ^ ((p0.1 : ℕ) + 1))
        have hpeq : p = (p0.2, p0.1) := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        simp [hpeq]
      · have ⟨ha, hb⟩ := two_pow_add_eq_iff (𝔊 h1) (𝔊 h2)
          (by linarith : 2 ^ ((p.2 : ℕ) + 1) + 2 ^ ((p.1 : ℕ) + 1) =
            2 ^ ((p0.1 : ℕ) + 1) + 2 ^ ((p0.2 : ℕ) + 1))
        have hpeq : p = (p0.2, p0.1) := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
        simp [hpeq]
      · have ⟨ha, hb⟩ := two_pow_add_eq_iff (𝔊 h1) (𝔊 h2)
          (by linarith : 2 ^ ((p.2 : ℕ) + 1) + 2 ^ ((p.1 : ℕ) + 1) =
            2 ^ ((p0.2 : ℕ) + 1) + 2 ^ ((p0.1 : ℕ) + 1))
        have hpeq : p = p0 := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        simp [hpeq]
    calc S.card ≤ ({p0, (p0.2, p0.1)} : Finset (Fin L × Fin L)).card := 𝓻 hsub
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
theorem rkk_zero_le {k L : ℕ} (hk : 2 ≤ k) : rkk k L 0 ≤ 2 * L ^ (2 * k - 2) := by
  unfold rkk
  set S := (𝓂 : Finset ((Fin k → Fin L) × (Fin k → Fin L))).filter
    (fun p => (tupleSum p.1 : ℤ) - (tupleSum p.2 : ℤ) = 0)
  let i0 : Fin k := ⟨0, by omega⟩
  let i1 : Fin k := ⟨1, by omega⟩
  let rest : Finset (Fin k) := 𝓂.filter (fun i => i ≠ i0 ∧ i ≠ i1)
  let proj : ((Fin k → Fin L) × (Fin k → Fin L)) → ((Fin k → Fin L) × (Fin (k - 2) → Fin L)) :=
    fun p => (p.1, fun j => p.2 ⟨(j : ℕ) + 2, by omega⟩)
  have hfib : ∀ q : (Fin k → Fin L) × (Fin (k - 2) → Fin L),
      (S.filter (fun p => proj p = q)).card ≤ 2 := by
    intro q
    set restSum : ℕ := ∑ j : Fin (k - 2), 2 ^ ((q.2 j : ℕ) + 1)
    by_cases hle : restSum ≤ tupleSum q.1
    · set target : ℕ := tupleSum q.1 - restSum
      have hinj : (S.filter (fun p => proj p = q)).card ≤
          ((𝓂 : Finset (Fin L × Fin L)).filter
            (fun ab => 2 ^ ((ab.1 : ℕ) + 1) + 2 ^ ((ab.2 : ℕ) + 1) = target)).card := by
        refine 𝕈 (fun p => (p.2 i0, p.2 i1)) ?_ ?_
        · intro p hp
          obtain ⟨hpS, hpq⟩ := 𝒜.mp hp
          have hts : tupleSum p.1 = tupleSum p.2 := by
            have := (𝒜.mp hpS).2; omega
          have hp1 : p.1 = q.1 := congrArg Prod.fst hpq
          have hp2 : ∀ j : Fin (k - 2), p.2 ⟨(j : ℕ) + 2, by omega⟩ = q.2 j := fun j =>
            congrFun (congrArg Prod.snd hpq) j
          have hsplit : tupleSum p.2 =
              2 ^ ((p.2 i0 : ℕ) + 1) + 2 ^ ((p.2 i1 : ℕ) + 1) + restSum := by
            unfold tupleSum
            have hi01 : i0 ≠ i1 := by
              intro h; have hval := congrArg Fin.val h; dsimp [i0, i1] at hval; omega
            rw [← 𝓸 _ _ (𝓍 i0)]
            have hi1m : i1 ∈ (𝓂 : Finset (Fin k)).erase i0 :=
              𝔗.mpr ⟨hi01.symm, 𝓍 i1⟩
            rw [← 𝓸 _ _ hi1m]
            have hrest_eq : ∑ i ∈ (𝓂.erase i0).erase i1, 2 ^ ((p.2 i : ℕ) + 1) = restSum := by
              dsimp [restSum]
              symm
              refine 𝖛 (fun j (_ : j ∈ 𝓂) => (⟨(j : ℕ) + 2, by omega⟩ : Fin k))
                ?_ ?_ ?_ ?_
              · intro j _
                refine 𝔗.mpr ⟨?_, 𝔗.mpr ⟨?_, 𝓍 _⟩⟩
                · intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
                · intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega
              · intro j1 _ j2 _ h
                exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
              · intro i hi
                have hne1 := 𝔃 hi
                have hne0 := 𝔃 (𝔙 hi)
                have h0 : (i : ℕ) ≠ 0 := fun h => hne0 (Fin.ext h)
                have h1 : (i : ℕ) ≠ 1 := fun h => hne1 (Fin.ext h)
                exact ⟨⟨(i : ℕ) - 2, by have := i.isLt; omega⟩, 𝓍 _, Fin.ext (by dsimp; omega)⟩
              · intro j _; rw [hp2 j]
            rw [hrest_eq]; ring
          refine 𝒜.mpr ⟨𝓍 _, ?_⟩
          dsimp only [target]
          rw [← hp1] at hle ⊢; omega
        · intro p1 hp1 p2 hp2 hab
          obtain ⟨_, hq1⟩ := 𝒜.mp (𝒳.mp hp1)
          obtain ⟨_, hq2⟩ := 𝒜.mp (𝒳.mp hp2)
          simp only [Prod.mk.injEq] at hab
          have hf1 : p1.1 = p2.1 := (congrArg Prod.fst hq1).trans (congrArg Prod.fst hq2).symm
          have hf2 : p1.2 = p2.2 := by
            funext i
            by_cases h0 : (i : ℕ) = 0
            · have : i = i0 := Fin.ext h0; rw [this, hab.1]
            by_cases h1 : (i : ℕ) = 1
            · have : i = i1 := Fin.ext h1; rw [this, hab.2]
            have hge2 : 2 ≤ (i : ℕ) := by omega
            let j : Fin (k - 2) := ⟨(i : ℕ) - 2, by omega⟩
            have hi_eq : i = ⟨(j : ℕ) + 2, by omega⟩ := Fin.ext (by dsimp [j]; omega)
            rw [hi_eq]
            exact (congrFun (congrArg Prod.snd hq1) j).trans
              (congrFun (congrArg Prod.snd hq2) j).symm
          exact Prod.ext hf1 hf2
      exact hinj.trans (card_two_pow_pair_eq_le L target)
    · have hempty : S.filter (fun p => proj p = q) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p hpS hpq
        have hts : tupleSum p.1 = tupleSum p.2 := by
          have := (𝒜.mp hpS).2; omega
        have hp1 : p.1 = q.1 := congrArg Prod.fst hpq
        have hp2 : ∀ j : Fin (k - 2), p.2 ⟨(j : ℕ) + 2, by omega⟩ = q.2 j := fun j =>
          congrFun (congrArg Prod.snd hpq) j
        have hge : restSum ≤ tupleSum p.2 := by
          dsimp [restSum]; unfold tupleSum
          calc ∑ j : Fin (k - 2), 2 ^ ((q.2 j : ℕ) + 1)
              = ∑ j : Fin (k - 2), 2 ^ ((p.2 ⟨(j : ℕ) + 2, by omega⟩ : ℕ) + 1) := 𝒢 rfl fun j _ => by rw [hp2 j]
            _ = ∑ i ∈ (𝓂 : Finset (Fin (k - 2))).image
                  (fun j : Fin (k - 2) => (⟨(j : ℕ) + 2, by have := j.isLt; omega⟩ : Fin k)),
                    2 ^ ((p.2 i : ℕ) + 1) := by
                rw [𝓛 (f := fun i : Fin k => 2 ^ ((p.2 i : ℕ) + 1))]
                intro a _ b _ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
            _ ≤ ∑ i : Fin k, 2 ^ ((p.2 i : ℕ) + 1) := 𝒣 (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
        rw [← hp1] at hle; omega
      rw [hempty]; simp
  calc S.card
      = ∑ q : (Fin k → Fin L) × (Fin (k - 2) → Fin L), (S.filter (fun p => proj p = q)).card := by
        rw [← 𝔳 (f := proj) (t := 𝓂)
          (fun _ _ => 𝓍 _)]
    _ ≤ ∑ _q : (Fin k → Fin L) × (Fin (k - 2) → Fin L), 2 := 𝒩 fun q _ => hfib q
    _ = Fintype.card ((Fin k → Fin L) × (Fin (k - 2) → Fin L)) * 2 := by simp
    _ = 2 * L ^ (2 * k - 2) := by
        simp only [į, Ļ, ļ]
        rw [← pow_add, show k + (k - 2) = 2 * k - 2 by omega, mul_comm]
theorem rkk_dvd_sum_le {k L q : ℕ} (hk : 1 ≤ k) (hq : Odd q) :
    ∑ n ∈ (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => (q : ℤ) ∣ n),
      rkk k L n ≤ L ^ (2 * k - 1) * (L / ord2 q + 1) := by
  have hq0 : q ≠ 0 := by obtain ⟨m, rfl⟩ := hq; omega
  have : NeZero q := ⟨hq0⟩
  set e : ℕ := ord2 q with he_def
  have hepos : 0 < e := ord2_pos_of_odd hq
  set Pairs := (𝓂 : Finset ((Fin k → Fin L) × (Fin k → Fin L))).filter
    (fun p => (tupleSum p.1 : ZMod q) = (tupleSum p.2 : ZMod q))
  have hlhs_eq : ∑ n ∈ (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => (q : ℤ) ∣ n),
      rkk k L n = Pairs.card := by
    have hmaps : ∀ p ∈ Pairs,
        (tupleSum p.1 : ℤ) - (tupleSum p.2 : ℤ) ∈
          (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => (q : ℤ) ∣ n) := by
      intro p hp
      have hmod := (𝒜.mp hp).2
      refine 𝒜.mpr ⟨?_, ?_⟩
      · have h1 : (tupleSum p.1 : ℤ) ≤ (k * 2 ^ L : ℤ) := by exact_mod_cast tupleSum_le p.1
        have h2 : (tupleSum p.2 : ℤ) ≤ (k * 2 ^ L : ℤ) := by exact_mod_cast tupleSum_le p.2
        have h10 : (0 : ℤ) ≤ tupleSum p.1 := 𝒰 _
        have h20 : (0 : ℤ) ≤ tupleSum p.2 := 𝒰 _
        exact 𝒨.mpr ⟨by omega, by omega⟩
      · rw [← 𝖋]
        push_cast
        exact sub_eq_zero.mpr hmod
    rw [𝔳 hmaps]
    refine 𝒢 rfl fun n hn => ?_
    have hqdvd : (q : ℤ) ∣ n := (𝒜.mp hn).2
    unfold rkk
    congr 1
    ext p
    simp only [Pairs, 𝒜, 𝓍, true_and]
    refine ⟨fun heq => ⟨?_, heq⟩, fun h => h.2⟩
    have h0 : ((n : ℤ) : ZMod q) = 0 := (𝖋 n q).mpr hqdvd
    rw [← heq] at h0
    push_cast at h0
    exact sub_eq_zero.mp h0
  rw [hlhs_eq]
  let i0 : Fin k := ⟨0, by omega⟩
  let proj : ((Fin k → Fin L) × (Fin k → Fin L)) → ((Fin k → Fin L) × (Fin (k - 1) → Fin L)) :=
    fun p => (p.1, fun j => p.2 ⟨(j : ℕ) + 1, by omega⟩)
  have hcong : ∀ c : ZMod q,
      ((𝓂 : Finset (Fin L)).filter (fun r : Fin L => (2 : ZMod q) ^ ((r : ℕ) + 1) = c)).card ≤
        L / e + 1 := by
    intro c
    set A : Finset (Fin L) := (𝓂 : Finset (Fin L)).filter
      (fun r : Fin L => (2 : ZMod q) ^ ((r : ℕ) + 1) = c)
    have hle : A.card ≤ (𝒥 (L / e + 1)).card := by
      refine 𝕈 (fun r : Fin L => (r : ℕ) / e) ?_ ?_
      · intro r _
        exact 𝒳.mpr (𝒻.mpr (Nat.lt_succ_of_le (ĺ r.isLt.le)))
      · intro r1 hr1 r2 hr2 hdiv
        dsimp only at hdiv
        have h1 : (2 : ZMod q) ^ ((r1 : ℕ) + 1) = c := (𝒜.mp (𝒳.mp hr1)).2
        have h2 : (2 : ZMod q) ^ ((r2 : ℕ) + 1) = c := (𝒜.mp (𝒳.mp hr2)).2
        have hcop : 𝒧 2 q := 𝕊.mpr hq
        have hu : IsUnit (2 : ZMod q) := (𝓈 2 q).mpr hcop
        have heq_mod : ∀ a b : ℕ, a ≤ b → a / e = b / e →
            (2 : ZMod q) ^ (a + 1) = (2 : ZMod q) ^ (b + 1) → a = b := by
          intro a b hab hqab hpow
          have hdiff : b - a < e := by
            have ha := 𝔢 a e
            have hb := 𝔢 b e
            have hmb := 𝕖 b hepos
            rw [hqab] at ha
            omega
          have hpow' : (2 : ZMod q) ^ (a + 1) * (2 : ZMod q) ^ (b - a) = (2 : ZMod q) ^ (a + 1) * 1 := by
            rw [← pow_add, show a + 1 + (b - a) = b + 1 by omega, mul_one, hpow]
          have h1pow : (2 : ZMod q) ^ (b - a) = 1 :=
            (hu.pow (a + 1)).mul_left_cancel hpow'
          have hdvd : e ∣ b - a := orderOf_dvd_iff_pow_eq_one.mpr h1pow
          have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hdiff
          omega
        rcases le_total (r1 : ℕ) (r2 : ℕ) with hle | hle
        · exact Fin.ext (heq_mod r1 r2 hle hdiv (h1.trans h2.symm))
        · exact Fin.ext (heq_mod r2 r1 hle hdiv.symm (h2.trans h1.symm)).symm
    simpa only [𝔸] using hle
  have hfib : ∀ y : (Fin k → Fin L) × (Fin (k - 1) → Fin L),
      (Pairs.filter (fun p => proj p = y)).card ≤ L / e + 1 := by
    intro y
    set c : ZMod q := (tupleSum y.1 : ZMod q) - ∑ j : Fin (k - 1), (2 : ZMod q) ^ ((y.2 j : ℕ) + 1)
    have hcard_le : (Pairs.filter (fun p => proj p = y)).card ≤
        ((𝓂 : Finset (Fin L)).filter (fun r : Fin L => (2 : ZMod q) ^ ((r : ℕ) + 1) = c)).card := by
      refine 𝕈 (fun p : (Fin k → Fin L) × (Fin k → Fin L) => p.2 i0) ?_ ?_
      · intro p hp
        obtain ⟨hpP, hpy⟩ := 𝒜.mp hp
        have hmod := (𝒜.mp hpP).2
        have hp1 : p.1 = y.1 := congrArg Prod.fst hpy
        have hp2 : ∀ j : Fin (k - 1), p.2 ⟨(j : ℕ) + 1, by omega⟩ = y.2 j := fun j =>
          congrFun (congrArg Prod.snd hpy) j
        refine 𝒳.mpr (𝒜.mpr ⟨𝓍 _, ?_⟩)
        have hsplit : (tupleSum p.2 : ZMod q) =
            (2 : ZMod q) ^ ((p.2 i0 : ℕ) + 1) +
              ∑ j : Fin (k - 1), (2 : ZMod q) ^ ((y.2 j : ℕ) + 1) := by
          unfold tupleSum
          push_cast
          rw [← 𝓸 _ _ (𝓍 i0)]
          congr 1
          symm
          refine 𝖛 (fun j (_ : j ∈ 𝓂) => (⟨(j : ℕ) + 1, by omega⟩ : Fin k))
            ?_ ?_ ?_ ?_
          · intro j _
            exact 𝔗.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [i0] at this; omega, 𝓍 _⟩
          · intro j1 _ j2 _ h
            exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
          · intro i hi
            have hne := 𝔃 hi
            have h0 : (i : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
            exact ⟨⟨(i : ℕ) - 1, by have := i.isLt; omega⟩, 𝓍 _, Fin.ext (by dsimp; omega)⟩
          · intro j _; rw [hp2 j]
        rw [hp1, hsplit] at hmod
        dsimp [c]
        exact eq_sub_of_add_eq hmod.symm
      · intro p1 hp1 p2 hp2 h0
        dsimp only at h0
        obtain ⟨_, hy1⟩ := 𝒜.mp (𝒳.mp hp1)
        obtain ⟨_, hy2⟩ := 𝒜.mp (𝒳.mp hp2)
        refine Prod.ext ((congrArg Prod.fst hy1).trans (congrArg Prod.fst hy2).symm) ?_
        funext i
        by_cases hi0 : (i : ℕ) = 0
        · exact (Fin.ext hi0 : i = i0) ▸ h0
        · let j : Fin (k - 1) := ⟨(i : ℕ) - 1, by have := i.isLt; omega⟩
          have hi_eq : i = ⟨(j : ℕ) + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
          rw [hi_eq]
          exact (congrFun (congrArg Prod.snd hy1) j).trans
            (congrFun (congrArg Prod.snd hy2) j).symm
    exact hcard_le.trans (hcong c)
  calc Pairs.card
      = ∑ y : (Fin k → Fin L) × (Fin (k - 1) → Fin L), (Pairs.filter (fun p => proj p = y)).card := by
        rw [← 𝔳 (f := proj) (t := 𝓂)
          (fun _ _ => 𝓍 _)]
    _ ≤ ∑ _y : (Fin k → Fin L) × (Fin (k - 1) → Fin L), (L / e + 1) := 𝒩 fun y _ => hfib y
    _ = Fintype.card ((Fin k → Fin L) × (Fin (k - 1) → Fin L)) * (L / e + 1) := by simp
    _ = L ^ (2 * k - 1) * (L / e + 1) := by
        simp only [į, Ļ, ļ]
        rw [← pow_add, show k + (k - 1) = 2 * k - 1 by omega]
lemma prod_one_add_inv_sq_le_exp_two (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, (1 + (2 * (p : ℝ) - 1) / ((p : ℝ) * (((p : ℝ) - 1) ^ 2))) ≤ 𝒠 8 := by
  have h1 : ∀ p ∈ S,
      (2 * (p : ℝ) - 1) / ((p : ℝ) * (((p : ℝ) - 1) ^ 2)) ≤ 4 / (((p : ℝ) - 1) ^ 2) := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ (mul_pos hp0 (pow_pos hp1 2)) (pow_pos hp1 2)]
    nlinarith [pow_pos hp1 2]
  calc ∏ p ∈ S, (1 + (2 * (p : ℝ) - 1) / ((p : ℝ) * (((p : ℝ) - 1) ^ 2)))
      ≤ ∏ p ∈ S, 𝒠 (4 / (((p : ℝ) - 1) ^ 2)) := by
        refine 𝔖 (fun p hp => by
          have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hS p hp).two_le
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have hnum : (0 : ℝ) < 2 * (p : ℝ) - 1 := by linarith
          positivity) fun p hp => (add_le_add le_rfl (h1 p hp)).trans
            (by linarith [𝓎 (4 / (((p : ℝ) - 1) ^ 2))])
    _ = 𝒠 (∑ p ∈ S, 4 / (((p : ℝ) - 1) ^ 2)) := (𝖍 _ _).symm
    _ ≤ 𝒠 8 := by
        apply 𝔏.mpr
        set M : ℕ := S.sup id + 1
        have hsum_img : ∑ p ∈ S, (4 : ℝ) / (((p : ℝ) - 1) ^ 2) =
            4 * ∑ k ∈ S.image (fun p : ℕ => p - 1), (1 : ℝ) / ((k : ℝ) ^ 2) := by
          rw [𝓛 (f := fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2)), 𝒭]
          · refine 𝒢 rfl fun p hp => ?_
            have h1p : 1 ≤ p := (hS p hp).one_lt.le
            rw [𝔆 h1p, 𝓿]; ring
          · intro a ha b hb hab
            dsimp only at hab
            have ha2 := (hS a (𝒳.mp ha)).two_le
            have hb2 := (hS b (𝒳.mp hb)).two_le
            omega
        rw [hsum_img]
        have hsub : S.image (fun p : ℕ => p - 1) ⊆ 𝒞 1 M := by
          intro k hk
          obtain ⟨p, hp, rfl⟩ := 𝔅.mp hk
          have h2 := (hS p hp).two_le
          have hle : p ≤ S.sup id := Ć (f := id) hp
          exact 𝒨.mpr ⟨by omega, by omega⟩
        have hle2 := (𝒣 hsub
          (fun _ _ _ => by positivity)).trans (sum_inv_sq_le_two M)
        linarith
lemma sum_sqfree_q_div_totient_sq_le (P : ℕ) (hP : 1 ≤ P) :
    ∑ q ∈ (𝒞 1 P).filter Squarefree, ((q : ℝ) / ((q.totient : ℝ) ^ 2)) ≤ 𝒠 8 * (𝒝 (P : ℝ) + 1) := by
  let f : ℕ → ℝ := fun d =>
    ∏ p ∈ d.primeFactors, ((2 * (p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2))
  have hf_nn : ∀ d, 0 ≤ f d := fun d => 𝓽 fun p hp => by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒡 hp).two_le
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hnum : (0 : ℝ) < 2 * (p : ℝ) - 1 := by linarith
    positivity
  have hident : ∀ q ∈ (𝒞 1 P).filter Squarefree,
      ((q : ℝ) / ((q.totient : ℝ) ^ 2)) = (1 / (q : ℝ)) * ∑ d ∈ q.divisors, f d := by
    intro q hq
    obtain ⟨hqI, hsq⟩ := 𝒜.mp hq
    have hq0 : q ≠ 0 := by have := (𝒨.mp hqI).1; omega
    have hqpos : (0 : ℝ) < q := by exact_mod_cast 𝓀 hq0
    have htot : (q.totient : ℝ) = ∏ p ∈ q.primeFactors, ((p : ℝ) - 1) := by
      have h1 : q.totient = ∏ p ∈ q.primeFactors, (p - 1) := by
        conv_lhs => rw [← 𝒼 hsq]
        have hgen : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) →
            (∏ p ∈ T, p).totient = ∏ p ∈ T, (p - 1) := by
          intro T hT
          induction T using 𝓲 with
          | empty => simp
          | insert a s ha ih =>
            have ha_pr := hT a (𝓖 a s)
            have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hT p (𝓘 hp)
            have hcop : 𝒧 a (∏ p ∈ s, p) := 𝕛 fun p hp =>
                (𝔴 ha_pr (hs_pr p hp)).mpr fun h => ha (h ▸ hp)
            rw [𝓗 ha, 𝕌 hcop, 𝖒 ha_pr,
              ih hs_pr, 𝓗 ha]
        exact hgen q.primeFactors (fun p hp => 𝒡 hp)
      rw [h1]; push_cast
      refine 𝓒 rfl fun p hp => by
        rw [𝔆 (𝒡 hp).one_lt.le, 𝓿]
    have hqprod : (q : ℝ) = ∏ p ∈ q.primeFactors, (p : ℝ) := by
      conv_lhs => rw [← 𝒼 hsq]
      push_cast; rfl
    have hsum_f : ∑ d ∈ q.divisors, f d =
        ∏ p ∈ q.primeFactors, (1 + (2 * (p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2)) := by
      rw [𝔕]
      refine 𝔧 (fun d => d.primeFactors) (fun T => ∏ p ∈ T, p) ?_ ?_ ?_ ?_ ?_
      · intro d hd
        exact 𝒲.mpr (𝔤 (𝒪 hd) hq0)
      · intro T hT
        have hsub := 𝒲.mp hT
        exact 𝒸.mpr ⟨𝓧 q
          (fun p hp => (𝒡 (hsub hp)).prime)
          (fun p hp => 𝒹 (hsub hp)), hq0⟩
      · intro d hd
        exact 𝒼 (hsq.squarefree_of_dvd (𝒪 hd))
      · intro T hT
        exact primeFactors_prod_of_prime (fun p hp => 𝒡 (𝒲.mp hT hp))
      · intro d _; rfl
    rw [hsum_f]
    have hprod_eq : ∏ p ∈ q.primeFactors, (1 + (2 * (p : ℝ) - 1) / (((p : ℝ) - 1) ^ 2)) =
        ((q : ℝ) ^ 2) / ((q.totient : ℝ) ^ 2) := by
      rw [hqprod, htot, ← 𝕤, ← 𝕤, ← 𝕟]
      refine 𝓒 rfl fun p hp => ?_
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒡 hp).two_le
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hp1]; ring
    rw [hprod_eq]
    field_simp [hqpos.ne']
  rw [𝒢 rfl hident]
  have hswap : ∑ q ∈ (𝒞 1 P).filter Squarefree, (1 / (q : ℝ)) * ∑ d ∈ q.divisors, f d ≤
      (∑ d ∈ (𝒞 1 P).filter Squarefree, f d / (d : ℝ)) * (𝒝 (P : ℝ) + 1) := by
    have h1 : ∀ q ∈ (𝒞 1 P).filter Squarefree,
        (1 / (q : ℝ)) * ∑ d ∈ q.divisors, f d =
          ∑ d ∈ (𝒞 1 P).filter Squarefree, if d ∣ q then f d / (q : ℝ) else 0 := by
      intro q hq
      obtain ⟨hqI, hsq⟩ := 𝒜.mp hq
      have hq0 : q ≠ 0 := by have := (𝒨.mp hqI).1; omega
      have hqP := (𝒨.mp hqI).2
      rw [𝒭, ← 𝓉]
      have hset : ((𝒞 1 P).filter Squarefree).filter (fun d => d ∣ q) = q.divisors := by
        ext d
        simp only [𝒜, 𝒨, 𝒸]
        constructor
        · rintro ⟨⟨_, _⟩, hd⟩; exact ⟨hd, hq0⟩
        · rintro ⟨hd, _⟩
          have hdpos : 0 < d := 𝔌 hd (𝓀 hq0)
          exact ⟨⟨⟨hdpos, (𝓌 (𝓀 hq0) hd).trans hqP⟩,
            hsq.squarefree_of_dvd hd⟩, hd⟩
      rw [hset]
      refine 𝒢 rfl fun d _ => by ring
    rw [𝒢 rfl h1, 𝓚, 𝓇]
    refine 𝒩 fun d hd => ?_
    obtain ⟨hdI, _⟩ := 𝒜.mp hd
    have hd1 := (𝒨.mp hdI).1
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd1
    rw [← 𝓉]
    have hinner : ∑ q ∈ ((𝒞 1 P).filter Squarefree).filter (fun q => d ∣ q),
        f d / (q : ℝ) ≤ (f d / (d : ℝ)) * ∑ m ∈ 𝒞 1 P, (1 : ℝ) / (m : ℝ) := by
      have hmaps : ∀ q ∈ ((𝒞 1 P).filter Squarefree).filter (fun q => d ∣ q),
          q / d ∈ 𝒞 1 P := by
        intro q hq
        have hqI := (𝒜.mp (𝒜.mp hq).1).1
        have hqd := (𝒜.mp hq).2
        have hq1 := (𝒨.mp hqI).1
        have hqP := (𝒨.mp hqI).2
        have hdle : d ≤ q := 𝓌 (by omega) hqd
        exact 𝒨.mpr ⟨𝕶 hdle (by omega), (Ā q d).trans hqP⟩
      have hinj : 𝔪 (fun q => q / d)
          ↑(((𝒞 1 P).filter Squarefree).filter (fun q => d ∣ q)) := by
        intro q1 h1 q2 h2 hdiv
        dsimp only at hdiv
        have hd1' := (𝒜.mp (𝒳.mp h1)).2
        have hd2' := (𝒜.mp (𝒳.mp h2)).2
        rw [← 𝓵 hd1', ← 𝓵 hd2', hdiv]
      calc ∑ q ∈ ((𝒞 1 P).filter Squarefree).filter (fun q => d ∣ q), f d / (q : ℝ)
          = ∑ q ∈ ((𝒞 1 P).filter Squarefree).filter (fun q => d ∣ q),
              (f d / (d : ℝ)) * (1 / ((q / d : ℕ) : ℝ)) := by
            refine 𝒢 rfl fun q hq => ?_
            have hqd := (𝒜.mp hq).2
            have heq : (q : ℝ) = (d : ℝ) * ((q / d : ℕ) : ℝ) := by
              exact_mod_cast (𝓵 hqd).symm
            rw [heq]; ring
        _ = (f d / (d : ℝ)) *
            ∑ m ∈ (((𝒞 1 P).filter Squarefree).filter (fun q => d ∣ q)).image (fun q : ℕ => q / d),
              (1 : ℝ) / (m : ℝ) := by
            rw [← 𝒭, 𝓛 (f := fun m : ℕ => (1 : ℝ) / (m : ℝ)) hinj]
        _ ≤ (f d / (d : ℝ)) * ∑ m ∈ 𝒞 1 P, (1 : ℝ) / (m : ℝ) :=
            mul_le_mul_of_nonneg_left
              (𝒣 (𝓮.mpr hmaps)
                (fun _ _ _ => by positivity)) (div_nonneg (hf_nn d) hdpos.le)
    exact hinner.trans (mul_le_mul_of_nonneg_left (harmonic_le_log_add_one P hP)
      (div_nonneg (hf_nn d) hdpos.le))
  refine hswap.trans ?_
  have hf_sum : ∑ d ∈ (𝒞 1 P).filter Squarefree, f d / (d : ℝ) ≤ 𝒠 8 := by
    have hprod : ∑ d ∈ (𝒞 1 P).filter Squarefree, f d / (d : ℝ) ≤
        ∏ p ∈ 𝓭 P, (1 + (2 * (p : ℝ) - 1) / ((p : ℝ) * (((p : ℝ) - 1) ^ 2))) := by
      rw [𝔕]
      have hmaps : ∀ d ∈ (𝒞 1 P).filter Squarefree, d.primeFactors ∈ (𝓭 P).powerset := by
        intro d hd
        obtain ⟨hdI, _⟩ := 𝒜.mp hd
        have hd1 := (𝒨.mp hdI).1
        have hdP := (𝒨.mp hdI).2
        refine 𝒲.mpr fun p hp => 𝔚.mpr
          ⟨(𝓌 (by omega) (𝒹 hp)).trans hdP, 𝒡 hp⟩
      have hinj : 𝔪 (fun d : ℕ => d.primeFactors) ↑((𝒞 1 P).filter Squarefree) := by
        intro d1 h1 d2 h2 heq
        dsimp only at heq
        have hsq1 := (𝒜.mp (𝒳.mp h1)).2
        have hsq2 := (𝒜.mp (𝒳.mp h2)).2
        rw [← 𝒼 hsq1, ← 𝒼 hsq2, heq]
      have hterm : ∀ d ∈ (𝒞 1 P).filter Squarefree,
          f d / (d : ℝ) = ∏ p ∈ d.primeFactors,
            ((2 * (p : ℝ) - 1) / ((p : ℝ) * (((p : ℝ) - 1) ^ 2))) := by
        intro d hd
        have hsq := (𝒜.mp hd).2
        have hd_prod : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
          conv_lhs => rw [← 𝒼 hsq]
          push_cast; rfl
        dsimp [f]
        rw [hd_prod, ← 𝕟]
        refine 𝓒 rfl fun p _ => ?_
        rw [div_div, mul_comm (((p : ℝ) - 1) ^ 2) (p : ℝ)]
      rw [𝒢 rfl hterm]
      have hsum_img := (𝓛 (f := fun T : Finset ℕ =>
        ∏ p ∈ T, ((2 * (p : ℝ) - 1) / ((p : ℝ) * (((p : ℝ) - 1) ^ 2)))) hinj).symm
      rw [hsum_img]
      refine 𝒣 (𝓮.mpr hmaps) fun T hT _ => 𝓽 fun p hp => by
          have h2 : (2 : ℝ) ≤ p := by
            exact_mod_cast (𝔫 (𝒲.mp hT hp)).two_le
          have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          have hnum : (0 : ℝ) < 2 * (p : ℝ) - 1 := by linarith
          positivity
    exact hprod.trans (prod_one_add_inv_sq_le_exp_two (𝓭 P)
      (fun p hp => 𝔫 hp))
  exact mul_le_mul_of_nonneg_right hf_sum (by
    have := 𝒴 (show (1 : ℝ) ≤ P by exact_mod_cast hP); linarith)
lemma sum_ord2_rpow_tail_le {E : ℕ} {α : ℝ} (hE : 1 ≤ E) (hα : 1 / 2 ≤ α)
    (S : Finset ℕ) (hS : ∀ q ∈ S, Odd q ∧ Squarefree q ∧ E < ord2 q) :
    ∑ q ∈ S, ((q : ℝ) / (((q.totient : ℝ) ^ 2) * ((ord2 q : ℝ) ^ α))) ≤ 𝒠 22 * (2 : ℝ) ^ 60 * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 / ((E : ℝ) ^ α) := by
  set K : ℕ := Nat.log 2 (S.sup ord2 + 1) + 1
  have hcover : S ⊆ (𝒥 K).biUnion
      (fun m => S.filter (fun q => 2 ^ m * E < ord2 q ∧ ord2 q ≤ 2 ^ (m + 1) * E)) := by
    intro q hq
    have hgt := (hS q hq).2.2
    set r : ℕ := (ord2 q - 1) / E
    have hr1 : 1 ≤ r := 𝕶 (by omega) (by omega)
    set m : ℕ := Nat.log 2 r
    have hm_lt : m < K := by
      have hr_le : r ≤ S.sup ord2 := (Ā _ E).trans
        (le_trans (𝖈 _ 1) (Ć (f := ord2) hq))
      have : Nat.log 2 r ≤ Nat.log 2 (S.sup ord2 + 1) := 𝕙 (by omega)
      omega
    refine 𝕽.mpr ⟨m, 𝒻.mpr hm_lt, 𝒜.mpr ⟨hq, ?_, ?_⟩⟩
    · have h1 : 2 ^ m ≤ r := 𝔄 2 (by omega)
      have h2 : r * E ≤ ord2 q - 1 := 𝔭 _ E
      have h3 : 2 ^ m * E ≤ r * E := 𝔁 E h1
      omega
    · have h1 : r < 2 ^ (m + 1) := 𝔮 (by norm_num) r
      have h2 : ord2 q - 1 < (r + 1) * E := by
        have hdiv : E * r + (ord2 q - 1) % E = ord2 q - 1 := 𝔢 (ord2 q - 1) E
        have hmod := 𝕖 (ord2 q - 1) (show 0 < E by omega)
        nlinarith
      have h3 : (r + 1) * E ≤ 2 ^ (m + 1) * E := 𝔁 E h1
      omega
  have hsum_dyadic : ∑ q ∈ S, ((q : ℝ) / (((q.totient : ℝ) ^ 2) * ((ord2 q : ℝ) ^ α))) ≤
      ∑ m ∈ 𝒥 K,
        (𝒠 22 * (𝒝 (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) + 2) ^ 8) /
          (((2 ^ m * E : ℕ) : ℝ) ^ α) := by
    calc _ ≤ ∑ q ∈ (𝒥 K).biUnion
            (fun m => S.filter (fun q => 2 ^ m * E < ord2 q ∧ ord2 q ≤ 2 ^ (m + 1) * E)),
              ((q : ℝ) / (((q.totient : ℝ) ^ 2) * ((ord2 q : ℝ) ^ α))) := 𝒣 hcover (fun _ _ _ => by positivity)
      _ ≤ ∑ m ∈ 𝒥 K,
            ∑ q ∈ S.filter (fun q => 2 ^ m * E < ord2 q ∧ ord2 q ≤ 2 ^ (m + 1) * E),
              ((q : ℝ) / (((q.totient : ℝ) ^ 2) * ((ord2 q : ℝ) ^ α))) :=
          sum_biUnion_le_of_nonneg (fun _ => by positivity)
      _ ≤ ∑ m ∈ 𝒥 K,
            (𝒠 22 * (𝒝 (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) + 2) ^ 8) /
              (((2 ^ m * E : ℕ) : ℝ) ^ α) := by
          refine 𝒩 fun m _ => ?_
          set Sm := S.filter (fun q => 2 ^ m * E < ord2 q ∧ ord2 q ≤ 2 ^ (m + 1) * E)
          have hlow : ∀ q ∈ Sm,
              ((q : ℝ) / (((q.totient : ℝ) ^ 2) * ((ord2 q : ℝ) ^ α))) ≤
                ((q : ℝ) / ((q.totient : ℝ) ^ 2)) / (((2 ^ m * E : ℕ) : ℝ) ^ α) := by
            intro q hq
            have hlo := (𝒜.mp hq).2.1
            rw [div_div]
            apply div_le_div_of_nonneg_left (𝒰 _)
            · have hpos : (0 : ℝ) < (q.totient : ℝ) := by
                have hodd := (hS q (𝒜.mp hq).1).1
                have hqpos : 0 < q := by obtain ⟨t, rfl⟩ := hodd; omega
                exact_mod_cast 𝓫.mpr hqpos
              have hmpos : (0 : ℝ) < (2 ^ m * E : ℕ) := by positivity
              positivity
            · apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
              exact 𝓣 (by positivity) (by exact_mod_cast hlo.le) (by linarith)
          refine (𝒩 hlow).trans ?_
          rw [← 𝔶]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact erdos_ord2_sum (x := 2 ^ (m + 1) * E)
            (Nat.mul_pos (pow_pos (by norm_num) _) hE) Sm fun q hq => by
            obtain ⟨hqS, _, hhi⟩ := 𝒜.mp hq
            exact ⟨(hS q hqS).1, (hS q hqS).2.1, hhi⟩
  refine hsum_dyadic.trans ?_
  have hlog_step : ∀ m : ℕ, 𝒝 (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) + 2 ≤
        2 * ((m : ℝ) + 2) * (𝒝 ((E : ℝ) + 2) + 2) := by
    intro m
    have hEpos : (1 : ℝ) ≤ E := by exact_mod_cast hE
    have hlogE : 0 ≤ 𝒝 ((E : ℝ) + 2) := 𝒴 (by linarith)
    have h1 : (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) ≤ (2 : ℝ) ^ (2 * m + 2) * ((E : ℝ) + 2) ^ 2 := by
      push_cast
      have : (2 : ℝ) ^ (2 * m + 2) = ((2 : ℝ) ^ (m + 1)) ^ 2 := by rw [← pow_mul]; congr 1; omega
      rw [this, mul_pow]
      have h2ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (m + 1)) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      nlinarith
    have hlog1 : 𝒝 (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) ≤
        (2 * (m : ℝ) + 2) * 𝒝 2 + 2 * 𝒝 ((E : ℝ) + 2) := by
      calc 𝒝 (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2)
          ≤ 𝒝 ((2 : ℝ) ^ (2 * m + 2) * ((E : ℝ) + 2) ^ 2) := 𝒯 (by positivity) h1
        _ = 𝒝 ((2 : ℝ) ^ (2 * m + 2)) + 𝒝 (((E : ℝ) + 2) ^ 2) := 𝕐 (by positivity) (by positivity)
        _ = ((2 * m + 2 : ℕ) : ℝ) * 𝒝 2 + (2 : ℕ) * 𝒝 ((E : ℝ) + 2) := by
            rw [𝓩, 𝓩]
        _ = (2 * (m : ℝ) + 2) * 𝒝 2 + 2 * 𝒝 ((E : ℝ) + 2) := by push_cast; ring
    have hlog2 : 𝒝 2 ≤ 1 := by linarith [𝔟]
    nlinarith
  have hpoly_exp : ∀ m : ℕ, (((m : ℝ) + 2) ^ 8) / ((2 : ℝ) ^ ((m : ℝ) * α)) ≤
      (32 : ℝ) ^ 8 * ((15 / 16 : ℝ) ^ m) := by
    intro m
    have hm_le : (m : ℝ) + 2 ≤ 32 * ((33 / 32 : ℝ) ^ m) := by
      have hbern : 1 + (m : ℝ) * (1 / 32 : ℝ) ≤ (1 + (1 / 32 : ℝ)) ^ m :=
        one_add_mul_le_pow (by norm_num) m
      rw [show (1 : ℝ) + 1 / 32 = 33 / 32 by norm_num] at hbern
      linarith
    have hpow8 : ((m : ℝ) + 2) ^ 8 ≤ (32 : ℝ) ^ 8 * (((33 / 32 : ℝ) ^ 8) ^ m) := by
      calc ((m : ℝ) + 2) ^ 8 ≤ (32 * ((33 / 32 : ℝ) ^ m)) ^ 8 :=
            pow_le_pow_left₀ (by positivity) hm_le 8
        _ = (32 : ℝ) ^ 8 * (((33 / 32 : ℝ) ^ 8) ^ m) := by rw [mul_pow, pow_right_comm]
    have hden : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ m ≤ (2 : ℝ) ^ ((m : ℝ) * α) := by
      rw [← 𝓓 ((2 : ℝ) ^ (1 / 2 : ℝ)) m, ← 𝓬 (by norm_num)]
      apply 𝔒 (by norm_num)
      nlinarith [𝒰 (α := ℝ) m]
    have hratio : ((33 / 32 : ℝ) ^ 8) / ((2 : ℝ) ^ (1 / 2 : ℝ)) ≤ 15 / 16 := by
      rw [div_le_iff₀ (by positivity)]
      have hsq : (((33 / 32 : ℝ) ^ 8)) ^ 2 ≤ ((15 / 16 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [mul_pow, ← 𝓓 ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← 𝓬 (by norm_num)]
        norm_num
      nlinarith [sq_nonneg (((33 / 32 : ℝ) ^ 8) - (15 / 16 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ)),
        show (0 : ℝ) ≤ (33 / 32 : ℝ) ^ 8 by positivity,
        show (0 : ℝ) ≤ (15 / 16 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) by positivity]
    calc (((m : ℝ) + 2) ^ 8) / ((2 : ℝ) ^ ((m : ℝ) * α))
        ≤ ((32 : ℝ) ^ 8 * (((33 / 32 : ℝ) ^ 8) ^ m)) / (((2 : ℝ) ^ (1 / 2 : ℝ)) ^ m) :=
          div_le_div₀ (by positivity) hpow8 (by positivity) hden
      _ = (32 : ℝ) ^ 8 * (((33 / 32 : ℝ) ^ 8) / ((2 : ℝ) ^ (1 / 2 : ℝ))) ^ m := by
          rw [mul_div_assoc, ← div_pow]
      _ ≤ (32 : ℝ) ^ 8 * ((15 / 16 : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio m) (by positivity)
  have hEpos : (0 : ℝ) < E := by exact_mod_cast hE
  have hlogE_nn : 0 ≤ 𝒝 ((E : ℝ) + 2) := 𝒴 (by linarith)
  have hterm : ∀ m ∈ 𝒥 K,
      (𝒠 22 * (𝒝 (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) + 2) ^ 8) /
          (((2 ^ m * E : ℕ) : ℝ) ^ α) ≤
        (𝒠 22 * (2 : ℝ) ^ 8 * (32 : ℝ) ^ 8 * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 /
          ((E : ℝ) ^ α)) * ((15 / 16 : ℝ) ^ m) := by
    intro m _
    have hden : (((2 ^ m * E : ℕ) : ℝ) ^ α) = (2 : ℝ) ^ ((m : ℝ) * α) * ((E : ℝ) ^ α) := by
      push_cast
      rw [Ď (by positivity) hEpos.le, ← 𝓓 (2 : ℝ) m,
        ← 𝓬 (by norm_num)]
    have hnum : (𝒝 (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) + 2) ^ 8 ≤
        (2 : ℝ) ^ 8 * (((m : ℝ) + 2) ^ 8) * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 := by
      have hnn : 0 ≤ 𝒝 (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) + 2 := by
        have hge1 : (1 : ℝ) ≤ (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) := by
          nlinarith [sq_nonneg (((2 ^ (m + 1) * E : ℕ) : ℝ))]
        linarith [𝒴 hge1]
      calc (𝒝 (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) + 2) ^ 8
          ≤ (2 * ((m : ℝ) + 2) * (𝒝 ((E : ℝ) + 2) + 2)) ^ 8 :=
            pow_le_pow_left₀ hnn (hlog_step m) 8
        _ = (2 : ℝ) ^ 8 * (((m : ℝ) + 2) ^ 8) * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 := by ring
    rw [hden]
    calc (𝒠 22 * (𝒝 (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) + 2) ^ 8) /
          ((2 : ℝ) ^ ((m : ℝ) * α) * (E : ℝ) ^ α)
        ≤ (𝒠 22 * ((2 : ℝ) ^ 8 * (((m : ℝ) + 2) ^ 8) * (𝒝 ((E : ℝ) + 2) + 2) ^ 8)) /
            ((2 : ℝ) ^ ((m : ℝ) * α) * (E : ℝ) ^ α) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left hnum (𝓊 22).le
      _ = (𝒠 22 * (2 : ℝ) ^ 8 * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 / ((E : ℝ) ^ α)) *
            ((((m : ℝ) + 2) ^ 8) / ((2 : ℝ) ^ ((m : ℝ) * α))) := by ring
      _ ≤ (𝒠 22 * (2 : ℝ) ^ 8 * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 / ((E : ℝ) ^ α)) *
            ((32 : ℝ) ^ 8 * ((15 / 16 : ℝ) ^ m)) :=
          mul_le_mul_of_nonneg_left (hpoly_exp m) (by positivity)
      _ = (𝒠 22 * (2 : ℝ) ^ 8 * (32 : ℝ) ^ 8 * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 /
            ((E : ℝ) ^ α)) * ((15 / 16 : ℝ) ^ m) := by ring
  have hgeom : ∑ m ∈ 𝒥 K, (15 / 16 : ℝ) ^ m ≤ 16 := by
    rw [geom_sum_eq (by norm_num : (15 / 16 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (15 / 16 : ℝ) ^ K := by positivity
    have halg : ((15 / 16 : ℝ) ^ K - 1) / (15 / 16 - 1) = 16 * (1 - (15 / 16 : ℝ) ^ K) := by ring
    linarith
  calc ∑ m ∈ 𝒥 K,
        (𝒠 22 * (𝒝 (((2 ^ (m + 1) * E : ℕ) : ℝ) ^ 2 + 2) + 2) ^ 8) /
          (((2 ^ m * E : ℕ) : ℝ) ^ α)
      ≤ ∑ m ∈ 𝒥 K,
          (𝒠 22 * (2 : ℝ) ^ 8 * (32 : ℝ) ^ 8 * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 /
            ((E : ℝ) ^ α)) * ((15 / 16 : ℝ) ^ m) := 𝒩 hterm
    _ = (𝒠 22 * (2 : ℝ) ^ 8 * (32 : ℝ) ^ 8 * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 /
          ((E : ℝ) ^ α)) * ∑ m ∈ 𝒥 K, (15 / 16 : ℝ) ^ m := by
        rw [← 𝒭]
    _ ≤ (𝒠 22 * (2 : ℝ) ^ 8 * (32 : ℝ) ^ 8 * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 /
          ((E : ℝ) ^ α)) * 16 :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ 𝒠 22 * (2 : ℝ) ^ 60 * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 / ((E : ℝ) ^ α) := by
        have hconst : (2 : ℝ) ^ 8 * (32 : ℝ) ^ 8 * 16 ≤ (2 : ℝ) ^ 60 := by norm_num
        have hfac : 0 ≤ 𝒠 22 * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 / ((E : ℝ) ^ α) := by
          positivity
        calc (𝒠 22 * (2 : ℝ) ^ 8 * (32 : ℝ) ^ 8 * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 /
              ((E : ℝ) ^ α)) * 16
            = (𝒠 22 * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 / ((E : ℝ) ^ α)) *
                ((2 : ℝ) ^ 8 * (32 : ℝ) ^ 8 * 16) := by ring
          _ ≤ (𝒠 22 * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 / ((E : ℝ) ^ α)) * (2 : ℝ) ^ 60 :=
              mul_le_mul_of_nonneg_left hconst hfac
          _ = 𝒠 22 * (2 : ℝ) ^ 60 * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 / ((E : ℝ) ^ α) := by
              ring
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex
namespace Gallagher
lemma eC_sum_range {q : ℕ} (hq : 1 ≤ q) (n : ℤ) :
    ∑ a ∈ 𝒥 q, eC ((n : ℝ) * (a : ℝ) / (q : ℝ)) =
      if (q : ℤ) ∣ n then (q : ℂ) else 0 := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  by_cases hdvd : (q : ℤ) ∣ n
  · rw [if_pos hdvd]
    obtain ⟨t, rfl⟩ := hdvd
    have h1 : ∀ a ∈ 𝒥 q, eC ((((q : ℤ) * t : ℤ) : ℝ) * (a : ℝ) / (q : ℝ)) = 1 := by
      intro a _
      have heq : (((q : ℤ) * t : ℤ) : ℝ) * (a : ℝ) / (q : ℝ) = ((t * (a : ℤ) : ℤ) : ℝ) := by
        push_cast; field_simp [hqpos.ne']
      rw [heq, eC_int]
    rw [𝒢 rfl h1, 𝒿, 𝔸, nsmul_eq_mul, mul_one]
  · rw [if_neg hdvd]
    set ζ : ℂ := eC ((n : ℝ) / (q : ℝ))
    have hpow : ∀ a : ℕ, eC ((n : ℝ) * (a : ℝ) / (q : ℝ)) = ζ ^ a := by
      intro a
      induction a with
      | zero => simp [eC_zero]
      | succ m ih =>
        rw [pow_succ, ← ih, ← eC_add]
        congr 1; push_cast; ring
    have hζne : ζ ≠ 1 := by
      intro h1
      dsimp [ζ, eC] at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi : (2 * Real.pi * 𝓆 : ℂ) ≠ 0 := by
        have hpi : (Real.pi : ℂ) ≠ 0 := 𝕡.mpr 𝓴.ne'
        exact mul_ne_zero (mul_ne_zero (by norm_num) hpi) Ĳ
      have hdiv_c : (((n : ℝ) / (q : ℝ) : ℝ) : ℂ) = ((k : ℝ) : ℂ) := by
        have : (2 * Real.pi * 𝓆 : ℂ) * (((n : ℝ) / (q : ℝ) : ℝ) : ℂ) =
            (2 * Real.pi * 𝓆 : ℂ) * ((k : ℝ) : ℂ) := by
          calc (2 * Real.pi * 𝓆 : ℂ) * (((n : ℝ) / (q : ℝ) : ℝ) : ℂ)
              = (k : ℂ) * (2 * Real.pi * 𝓆) := hk
            _ = (2 * Real.pi * 𝓆 : ℂ) * ((k : ℝ) : ℂ) := by push_cast; ring
        exact mul_left_cancel₀ h2pi this
      have hdiv_r : (n : ℝ) / (q : ℝ) = (k : ℝ) := ą hdiv_c
      have hmul_r : (n : ℝ) = (q : ℝ) * (k : ℝ) := by
        have := (div_eq_iff hqpos.ne').mp hdiv_r; linarith
      have hmul_z : n = (q : ℤ) * k := by exact_mod_cast hmul_r
      exact hdvd ⟨k, hmul_z⟩
    have hζq : ζ ^ q = 1 := by
      rw [← hpow q]
      have heq : (n : ℝ) * (q : ℝ) / (q : ℝ) = (n : ℝ) := by field_simp [hqpos.ne']
      rw [heq, eC_int]
    calc ∑ a ∈ 𝒥 q, eC ((n : ℝ) * (a : ℝ) / (q : ℝ))
        = ∑ a ∈ 𝒥 q, ζ ^ a := 𝒢 rfl fun a _ => hpow a
      _ = (ζ ^ q - 1) / (ζ - 1) := geom_sum_eq hζne q
      _ = 0 := by rw [hζq, sub_self, zero_div]
lemma totient_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).totient = ∏ p ∈ T, (p - 1) := by
  induction T using 𝓲 with
  | empty => simp
  | insert a s ha ih =>
    have ha_pr := hT a (𝓖 a s)
    have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hT p (𝓘 hp)
    have hcop : 𝒧 a (∏ p ∈ s, p) := 𝕛 fun p hp =>
        (𝔴 ha_pr (hs_pr p hp)).mpr fun h => ha (h ▸ hp)
    rw [𝓗 ha, 𝕌 hcop, 𝖒 ha_pr,
      ih hs_pr, 𝓗 ha]
lemma sum_norm_Gsum_pow_le_rkk_dvd {k L q : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L) (hq : Odd q) :
    ∑ a ∈ (𝒥 q).filter (fun a => 𝒧 a q),
      ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k) ≤
      (q : ℝ) * ((L : ℝ) ^ (2 * k) / (ord2 q : ℝ) + (L : ℝ) ^ (2 * k - 1)) := by
  have hq1 : 1 ≤ q := by obtain ⟨m, rfl⟩ := hq; omega
  have hsub : ∑ a ∈ (𝒥 q).filter (fun a => 𝒧 a q),
      ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k) ≤
      ∑ a ∈ 𝒥 q, ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k) := 𝒣 (𝔎 _ _) (fun _ _ _ => by positivity)
  have hfull_c : ∑ a ∈ 𝒥 q, ((‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k) : ℝ) : ℂ) =
      (q : ℂ) * ∑ n ∈ (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => (q : ℤ) ∣ n),
        (rkk k L n : ℂ) := by
    simp_rw [norm_Gsum_pow_sq_eq_rkk]
    rw [𝓚]
    have hinner : ∀ n ∈ 𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L),
        ∑ a ∈ 𝒥 q, (rkk k L n : ℂ) * eC ((n : ℝ) * ((a : ℝ) / (q : ℝ))) =
          if (q : ℤ) ∣ n then (q : ℂ) * (rkk k L n : ℂ) else 0 := by
      intro n _
      rw [← 𝒭]
      have harg : ∑ a ∈ 𝒥 q, eC ((n : ℝ) * ((a : ℝ) / (q : ℝ))) =
          ∑ a ∈ 𝒥 q, eC ((n : ℝ) * (a : ℝ) / (q : ℝ)) := 𝒢 rfl fun a _ => by congr 1; ring
      rw [harg, eC_sum_range hq1 n]
      split_ifs <;> ring
    rw [𝒢 rfl hinner, ← 𝓉, 𝒭]
  have hfull_r : ∑ a ∈ 𝒥 q, ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k) =
      (q : ℝ) * ∑ n ∈ (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => (q : ℤ) ∣ n),
        (rkk k L n : ℝ) := by
    have hre := congrArg Complex.re hfull_c
    simp only [𝖘, 𝖅, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, zero_mul, sub_zero] at hre
    exact hre
  refine hsub.trans ?_
  rw [hfull_r]
  have hdvd : (∑ n ∈ (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => (q : ℤ) ∣ n),
      (rkk k L n : ℝ)) ≤ (L : ℝ) ^ (2 * k - 1) * (((L / ord2 q : ℕ) : ℝ) + 1) := by
    exact_mod_cast rkk_dvd_sum_le hk hq
  have hdiv_le : ((L / ord2 q : ℕ) : ℝ) ≤ (L : ℝ) / (ord2 q : ℝ) := by
    have hepos : (0 : ℝ) < ord2 q := by exact_mod_cast ord2_pos_of_odd hq
    rw [le_div_iff₀ hepos]
    exact_mod_cast 𝔭 L (ord2 q)
  have hLpow : (L : ℝ) ^ (2 * k - 1) * (L : ℝ) = (L : ℝ) ^ (2 * k) := by
    rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
  have hstep : (L : ℝ) ^ (2 * k - 1) * (((L / ord2 q : ℕ) : ℝ) + 1) ≤
      (L : ℝ) ^ (2 * k) / (ord2 q : ℝ) + (L : ℝ) ^ (2 * k - 1) := by
    calc (L : ℝ) ^ (2 * k - 1) * (((L / ord2 q : ℕ) : ℝ) + 1)
        ≤ (L : ℝ) ^ (2 * k - 1) * ((L : ℝ) / (ord2 q : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ((L : ℝ) ^ (2 * k - 1) * (L : ℝ)) / (ord2 q : ℝ) + (L : ℝ) ^ (2 * k - 1) := by ring
      _ = (L : ℝ) ^ (2 * k) / (ord2 q : ℝ) + (L : ℝ) ^ (2 * k - 1) := by rw [hLpow]
  exact mul_le_mul_of_nonneg_left (hdvd.trans hstep) (𝒰 _)
theorem truncated_singular_series_odd_tail {k L P : ℕ} (hk : 4 ≤ k) (hL : 𝒽 k ≤ L) (hP : 1 ≤ P) :
    ∑ q ∈ (𝒞 2 P).filter (fun q => Odd q ∧ Squarefree q),
      (1 / ((q.totient : ℝ) ^ 2)) *
        ∑ a ∈ (𝒥 q).filter (fun a => 𝒧 a q),
          ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k) ≤
      (𝒠 22 * (𝒝 (((𝒽 k : ℝ) ^ 2) + 2) + 2) ^ 8 * 𝒠 (-(k : ℝ) / (8 * (𝒽 k : ℝ))) + 𝒠 22 * (2 : ℝ) ^ 60 * (𝒝 ((𝒽 k : ℝ) + 2) + 2) ^ 8 / (𝒽 k : ℝ) + 𝒠 8 * (𝒝 (P : ℝ) + 1) / (L : ℝ)) * (L : ℝ) ^ (2 * k) := by
  set E : ℕ := 𝒽 k with hE_def
  have hE2 : 2 ≤ E := by
    have : 2 * 2 ≤ k := by omega
    exact ĵ.mpr this
  have hE1 : 1 ≤ E := by omega
  have hL1 : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hEpos : (0 : ℝ) < E := by exact_mod_cast hE1
  set All := (𝒞 2 P).filter (fun q => Odd q ∧ Squarefree q)
  rw [← 𝒱 All (fun q => ord2 q ≤ E)]
  have hpart1 : ∑ q ∈ All.filter (fun q => ord2 q ≤ E),
      (1 / ((q.totient : ℝ) ^ 2)) *
        ∑ a ∈ (𝒥 q).filter (fun a => 𝒧 a q),
          ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k) ≤
      (𝒠 22 * (𝒝 (((E : ℝ) ^ 2) + 2) + 2) ^ 8 * 𝒠 (-(k : ℝ) / (8 * (E : ℝ)))) * (L : ℝ) ^ (2 * k) := by
    have hterm : ∀ q ∈ All.filter (fun q => ord2 q ≤ E),
        (1 / ((q.totient : ℝ) ^ 2)) *
          ∑ a ∈ (𝒥 q).filter (fun a => 𝒧 a q),
            ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k) ≤
          ((q : ℝ) / ((q.totient : ℝ) ^ 2)) *
            (𝒠 (-(k : ℝ) / (8 * (E : ℝ))) * (L : ℝ) ^ (2 * k)) := by
      intro q hq
      obtain ⟨hqAll, hord⟩ := 𝒜.mp hq
      obtain ⟨hqI, hodd, _⟩ := 𝒜.mp hqAll
      have hq1 : 1 < q := by have := (𝒨.mp hqI).1; omega
      have heL : ord2 q ≤ L := hord.trans hL
      have hepos : (0 : ℝ) < ord2 q := by exact_mod_cast ord2_pos_of_odd hodd
      have heE : (ord2 q : ℝ) ≤ E := by exact_mod_cast hord
      have hsingle : ∀ a ∈ (𝒥 q).filter (fun a => 𝒧 a q),
          ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k) ≤ 𝒠 (-(k : ℝ) / (8 * (E : ℝ))) * (L : ℝ) ^ (2 * k) := by
        intro a ha
        have hcop := (𝒜.mp ha).2
        have hG := norm_Gsum_rat_le hodd hq1 hcop heL
        have hbase : 1 - 1 / (16 * (ord2 q : ℝ)) ≤ 𝒠 (-1 / (16 * (E : ℝ))) := by
          have h1 : 1 / (16 * (E : ℝ)) ≤ 1 / (16 * (ord2 q : ℝ)) :=
            one_div_le_one_div_of_le (by positivity) (by nlinarith)
          have h2 : 1 - 1 / (16 * (E : ℝ)) ≤ 𝒠 (-1 / (16 * (E : ℝ))) := by
            have heq : 1 - 1 / (16 * (E : ℝ)) = (-1 / (16 * (E : ℝ))) + 1 := by ring
            linarith [𝓎 (-1 / (16 * (E : ℝ)))]
          linarith
        have hG' : ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ≤ 𝒠 (-1 / (16 * (E : ℝ))) * (L : ℝ) :=
          hG.trans (mul_le_mul_of_nonneg_right hbase hLpos.le)
        calc ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k)
            ≤ (𝒠 (-1 / (16 * (E : ℝ))) * (L : ℝ)) ^ (2 * k) :=
              pow_le_pow_left₀ (norm_nonneg _) hG' (2 * k)
          _ = (𝒠 (-1 / (16 * (E : ℝ)))) ^ (2 * k) * (L : ℝ) ^ (2 * k) := mul_pow _ _ _
          _ = 𝒠 (((2 * k : ℕ) : ℝ) * (-1 / (16 * (E : ℝ)))) * (L : ℝ) ^ (2 * k) := by
              rw [← 𝓠]
          _ = 𝒠 (-(k : ℝ) / (8 * (E : ℝ))) * (L : ℝ) ^ (2 * k) := by
              congr 2; push_cast; ring
      have hcard : ((𝒥 q).filter (fun a => 𝒧 a q)).card = q.totient := by
        rw [ć]; congr 1; ext a; simp [𝕅]
      have hsum_a : ∑ a ∈ (𝒥 q).filter (fun a => 𝒧 a q),
            ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k) ≤
          (q.totient : ℝ) * (𝒠 (-(k : ℝ) / (8 * (E : ℝ))) * (L : ℝ) ^ (2 * k)) := by
        calc _ ≤ ∑ _a ∈ (𝒥 q).filter (fun a => 𝒧 a q),
              (𝒠 (-(k : ℝ) / (8 * (E : ℝ))) * (L : ℝ) ^ (2 * k)) := 𝒩 hsingle
          _ = (q.totient : ℝ) * (𝒠 (-(k : ℝ) / (8 * (E : ℝ))) * (L : ℝ) ^ (2 * k)) := by
              rw [𝒿, hcard, nsmul_eq_mul]
      have hφ_le_q : (q.totient : ℝ) ≤ (q : ℝ) := by exact_mod_cast Ĉ q
      calc (1 / ((q.totient : ℝ) ^ 2)) *
            ∑ a ∈ (𝒥 q).filter (fun a => 𝒧 a q),
              ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k)
          ≤ (1 / ((q.totient : ℝ) ^ 2)) *
              ((q.totient : ℝ) * (𝒠 (-(k : ℝ) / (8 * (E : ℝ))) * (L : ℝ) ^ (2 * k))) :=
            mul_le_mul_of_nonneg_left hsum_a (by positivity)
        _ ≤ (1 / ((q.totient : ℝ) ^ 2)) *
              ((q : ℝ) * (𝒠 (-(k : ℝ) / (8 * (E : ℝ))) * (L : ℝ) ^ (2 * k))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hφ_le_q (by positivity)) (by positivity)
        _ = ((q : ℝ) / ((q.totient : ℝ) ^ 2)) *
              (𝒠 (-(k : ℝ) / (8 * (E : ℝ))) * (L : ℝ) ^ (2 * k)) := by ring
    calc ∑ q ∈ All.filter (fun q => ord2 q ≤ E),
          (1 / ((q.totient : ℝ) ^ 2)) *
            ∑ a ∈ (𝒥 q).filter (fun a => 𝒧 a q),
              ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k)
        ≤ ∑ q ∈ All.filter (fun q => ord2 q ≤ E),
            ((q : ℝ) / ((q.totient : ℝ) ^ 2)) *
              (𝒠 (-(k : ℝ) / (8 * (E : ℝ))) * (L : ℝ) ^ (2 * k)) := 𝒩 hterm
      _ = (∑ q ∈ All.filter (fun q => ord2 q ≤ E), ((q : ℝ) / ((q.totient : ℝ) ^ 2))) *
            (𝒠 (-(k : ℝ) / (8 * (E : ℝ))) * (L : ℝ) ^ (2 * k)) := by
          rw [← 𝓇]
      _ ≤ (𝒠 22 * (𝒝 (((E : ℝ) ^ 2) + 2) + 2) ^ 8) *
            (𝒠 (-(k : ℝ) / (8 * (E : ℝ))) * (L : ℝ) ^ (2 * k)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact erdos_ord2_sum hE1 (All.filter (fun q => ord2 q ≤ E)) fun q hq => by
            obtain ⟨hqAll, hord⟩ := 𝒜.mp hq
            obtain ⟨_, hodd, hsq⟩ := 𝒜.mp hqAll
            exact ⟨hodd, hsq, hord⟩
      _ = (𝒠 22 * (𝒝 (((E : ℝ) ^ 2) + 2) + 2) ^ 8 * 𝒠 (-(k : ℝ) / (8 * (E : ℝ)))) * (L : ℝ) ^ (2 * k) := by ring
  have hpart2 : ∑ q ∈ All.filter (fun q => ¬ ord2 q ≤ E),
      (1 / ((q.totient : ℝ) ^ 2)) *
        ∑ a ∈ (𝒥 q).filter (fun a => 𝒧 a q),
          ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k) ≤
      (𝒠 22 * (2 : ℝ) ^ 60 * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 / (E : ℝ) + 𝒠 8 * (𝒝 (P : ℝ) + 1) / (L : ℝ)) * (L : ℝ) ^ (2 * k) := by
    set S2 := All.filter (fun q => ¬ ord2 q ≤ E)
    have hterm : ∀ q ∈ S2,
        (1 / ((q.totient : ℝ) ^ 2)) *
          ∑ a ∈ (𝒥 q).filter (fun a => 𝒧 a q),
            ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k) ≤
          ((q : ℝ) / (((q.totient : ℝ) ^ 2) * ((ord2 q : ℝ) ^ (1 : ℝ)))) * (L : ℝ) ^ (2 * k) +
          ((q : ℝ) / ((q.totient : ℝ) ^ 2)) * (L : ℝ) ^ (2 * k - 1) := by
      intro q hq
      have hodd := (𝒜.mp (𝒜.mp hq).1).2.1
      have h5 := sum_norm_Gsum_pow_le_rkk_dvd (by omega : 1 ≤ k) hL1 hodd
      calc (1 / ((q.totient : ℝ) ^ 2)) *
            ∑ a ∈ (𝒥 q).filter (fun a => 𝒧 a q),
              ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k)
          ≤ (1 / ((q.totient : ℝ) ^ 2)) *
              ((q : ℝ) * ((L : ℝ) ^ (2 * k) / (ord2 q : ℝ) + (L : ℝ) ^ (2 * k - 1))) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = ((q : ℝ) / (((q.totient : ℝ) ^ 2) * ((ord2 q : ℝ) ^ (1 : ℝ)))) * (L : ℝ) ^ (2 * k) +
              ((q : ℝ) / ((q.totient : ℝ) ^ 2)) * (L : ℝ) ^ (2 * k - 1) := by
            rw [𝖁]; ring
    have hsum1 : ∑ q ∈ S2, ((q : ℝ) / (((q.totient : ℝ) ^ 2) * ((ord2 q : ℝ) ^ (1 : ℝ)))) ≤ 𝒠 22 * (2 : ℝ) ^ 60 * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 / (E : ℝ) := by
      have h := sum_ord2_rpow_tail_le (α := 1) hE1 (by norm_num) S2 fun q hq => by
        obtain ⟨hqAll, hgt⟩ := 𝒜.mp hq
        obtain ⟨_, hodd, hsq⟩ := 𝒜.mp hqAll
        exact ⟨hodd, hsq, by omega⟩
      rwa [𝖁] at h
    have hsum2 : ∑ q ∈ S2, ((q : ℝ) / ((q.totient : ℝ) ^ 2)) ≤ 𝒠 8 * (𝒝 (P : ℝ) + 1) := by
      have hsub : S2 ⊆ (𝒞 1 P).filter Squarefree := by
        intro q hq
        obtain ⟨hqI, _, hsq⟩ := 𝒜.mp (𝒜.mp hq).1
        have hI := 𝒨.mp hqI
        exact 𝒜.mpr ⟨𝒨.mpr ⟨by omega, hI.2⟩, hsq⟩
      exact (𝒣 hsub (fun _ _ _ => by positivity)).trans
        (sum_sqfree_q_div_totient_sq_le P hP)
    have hLdiv : (L : ℝ) ^ (2 * k - 1) = (L : ℝ) ^ (2 * k) / (L : ℝ) := by
      rw [eq_div_iff hLpos.ne', ← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
    calc ∑ q ∈ S2, (1 / ((q.totient : ℝ) ^ 2)) *
            ∑ a ∈ (𝒥 q).filter (fun a => 𝒧 a q),
              ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k)
        ≤ ∑ q ∈ S2, (((q : ℝ) / (((q.totient : ℝ) ^ 2) * ((ord2 q : ℝ) ^ (1 : ℝ)))) * (L : ℝ) ^ (2 * k) +
            ((q : ℝ) / ((q.totient : ℝ) ^ 2)) * (L : ℝ) ^ (2 * k - 1)) := 𝒩 hterm
      _ = (∑ q ∈ S2, ((q : ℝ) / (((q.totient : ℝ) ^ 2) * ((ord2 q : ℝ) ^ (1 : ℝ))))) * (L : ℝ) ^ (2 * k) +
          (∑ q ∈ S2, ((q : ℝ) / ((q.totient : ℝ) ^ 2))) * (L : ℝ) ^ (2 * k - 1) := by
          rw [𝓑, ← 𝓇, ← 𝓇]
      _ ≤ (𝒠 22 * (2 : ℝ) ^ 60 * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 / (E : ℝ)) * (L : ℝ) ^ (2 * k) +
          (𝒠 8 * (𝒝 (P : ℝ) + 1)) * ((L : ℝ) ^ (2 * k) / (L : ℝ)) := by
          rw [hLdiv]
          exact add_le_add (mul_le_mul_of_nonneg_right hsum1 (by positivity))
            (mul_le_mul_of_nonneg_right hsum2 (by positivity))
      _ = (𝒠 22 * (2 : ℝ) ^ 60 * (𝒝 ((E : ℝ) + 2) + 2) ^ 8 / (E : ℝ) + 𝒠 8 * (𝒝 (P : ℝ) + 1) / (L : ℝ)) * (L : ℝ) ^ (2 * k) := by ring
  linarith
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real
namespace Gallagher
lemma sum_log_div_prime_dyadic (j : ℕ) (_hj : 1 ≤ j) :
    ∑ p ∈ (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁, 𝒝 (p : ℝ) / (p : ℝ) ≤ 4 * 𝒝 2 := by
  have h1 : ∀ p ∈ (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁, 𝒝 (p : ℝ) / (p : ℝ) ≤ 𝒝 (p : ℝ) / (2 ^ j : ℝ) := by
    intro p hp
    obtain ⟨hpI, hpr⟩ := 𝒜.mp hp
    have hlo : (2 : ℝ) ^ j < (p : ℝ) := by exact_mod_cast (𝔦.mp hpI).1
    have hlog_nn : 0 ≤ 𝒝 (p : ℝ) := 𝒴 (by exact_mod_cast hpr.one_lt.le)
    exact div_le_div_of_nonneg_left hlog_nn (by positivity) hlo.le
  calc ∑ p ∈ (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁, 𝒝 (p : ℝ) / (p : ℝ)
      ≤ ∑ p ∈ (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁, 𝒝 (p : ℝ) / (2 ^ j : ℝ) := 𝒩 h1
    _ = (∑ p ∈ (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁, 𝒝 (p : ℝ)) /
          (2 ^ j : ℝ) := by rw [← 𝔶]
    _ ≤ (Chebyshev.theta (2 ^ (j + 1) : ℕ)) / (2 ^ j : ℝ) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [Chebyshev.theta_eq_sum_primesLE_log]
        refine 𝒣 ?_ (fun p hp _ => 𝒴 (by exact_mod_cast (𝔫 hp).one_lt.le))
        intro p hp
        obtain ⟨hpI, hpr⟩ := 𝒜.mp hp
        exact 𝔚.mpr ⟨(𝔦.mp hpI).2, hpr⟩
    _ ≤ (𝒝 4 * ((2 ^ (j + 1) : ℕ) : ℝ)) / (2 ^ j : ℝ) :=
        div_le_div_of_nonneg_right (Chebyshev.theta_le_log4_mul_x (𝒰 _)) (by positivity)
    _ = 4 * 𝒝 2 := by
        have hlog4 : 𝒝 4 = 2 * 𝒝 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝓩]; norm_num
        rw [hlog4, 𝕒, 𝕗, pow_succ]
        have h2j : (2 : ℝ) ^ j ≠ 0 := by positivity
        field_simp [h2j]
        ring
lemma sum_log_div_prime_le {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ m.primeFactors, 𝒝 (p : ℝ) / (p : ℝ) ≤
      4 * 𝒝 (𝒝 (m : ℝ) + 2) + 2 := by
  have hm0 : m ≠ 0 := by omega
  have hlogm_nn : 0 ≤ 𝒝 (m : ℝ) := 𝒴 (by exact_mod_cast hm)
  set z : ℕ := max 2 ⌈𝒝 (m : ℝ)⌉₊
  have hz2 : 2 ≤ z := le_max_left _ _
  have hz_ge : 𝒝 (m : ℝ) ≤ (z : ℝ) :=
    (𝖙 _).trans (by exact_mod_cast le_max_right 2 ⌈𝒝 (m : ℝ)⌉₊)
  have hz_le : (z : ℝ) ≤ 𝒝 (m : ℝ) + 2 := by
    have hceil : (⌈𝒝 (m : ℝ)⌉₊ : ℝ) < 𝒝 (m : ℝ) + 1 := ŀ hlogm_nn
    have hmax : (z : ℝ) = max (2 : ℝ) (⌈𝒝 (m : ℝ)⌉₊ : ℝ) := by dsimp [z]; push_cast; rfl
    rw [hmax]
    exact max_le (by linarith) (by linarith)
  rw [← 𝒱 m.primeFactors (fun p => p ≤ z)]
  have hsmall : ∑ p ∈ m.primeFactors.filter (fun p => p ≤ z), 𝒝 (p : ℝ) / (p : ℝ) ≤
      4 * 𝒝 (𝒝 (m : ℝ) + 2) + 1 := by
    set K : ℕ := Nat.log 2 z
    have hK1 : 1 ≤ K := 𝔨 (by norm_num) (by simpa using hz2)
    have hsub1 : m.primeFactors.filter (fun p => p ≤ z) ⊆ 𝓭 z := by
      intro p hp
      obtain ⟨hpm, hpz⟩ := 𝒜.mp hp
      exact 𝔚.mpr ⟨hpz, 𝒡 hpm⟩
    have hsub2 : 𝓭 z ⊆
        ({2} : Finset ℕ) ∪ (𝒞 1 K).biUnion
          (fun j => (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁) := by
      intro p hp
      have ⟨hpz, hpr⟩ := 𝔚.mp hp
      rcases eq_or_lt_of_le hpr.two_le with rfl | hp2
      · exact Ė _ (ă 2)
      · refine Đ _ ?_
        refine 𝕽.mpr ⟨Nat.log 2 (p - 1), ?_, ?_⟩
        · exact 𝒨.mpr ⟨𝔨 (by norm_num) (by omega), 𝕙 (by omega)⟩
        · refine 𝒜.mpr ⟨𝔦.mpr ⟨?_, ?_⟩, hpr⟩
          · have := 𝔄 2 (by omega : p - 1 ≠ 0); omega
          · have := 𝔮 (by norm_num : 1 < 2) (p - 1); omega
    have hf_nn : ∀ p : ℕ, 0 ≤ 𝒝 (p : ℝ) / (p : ℝ) := fun p => by
      by_cases hp0 : p = 0
      · subst hp0; simp
      · exact div_nonneg (𝒴 (by exact_mod_cast 𝓀 hp0)) (𝒰 _)
    have hstep1 : ∑ p ∈ m.primeFactors.filter (fun p => p ≤ z), 𝒝 (p : ℝ) / (p : ℝ) ≤ 𝒝 2 / 2 + ∑ j ∈ 𝒞 1 K, (4 * 𝒝 2) := by
      calc _ ≤ ∑ p ∈ ({2} : Finset ℕ) ∪ (𝒞 1 K).biUnion
              (fun j => (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁), 𝒝 (p : ℝ) / (p : ℝ) := 𝒣 (hsub1.trans hsub2) (fun p _ _ => hf_nn p)
        _ ≤ (∑ p ∈ ({2} : Finset ℕ), 𝒝 (p : ℝ) / (p : ℝ)) +
            ∑ p ∈ (𝒞 1 K).biUnion
              (fun j => (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁), 𝒝 (p : ℝ) / (p : ℝ) := sum_union_le_of_nonneg hf_nn
        _ ≤ 𝒝 2 / 2 + ∑ j ∈ 𝒞 1 K,
              ∑ p ∈ (𝓦 (2 ^ j) (2 ^ (j + 1))).filter 𝓁, 𝒝 (p : ℝ) / (p : ℝ) := by
            simp only [𝕄, 𝕗]
            exact add_le_add le_rfl (sum_biUnion_le_of_nonneg hf_nn)
        _ ≤ 𝒝 2 / 2 + ∑ j ∈ 𝒞 1 K, (4 * 𝒝 2) :=
            add_le_add le_rfl (𝒩 fun j hj =>
              sum_log_div_prime_dyadic j (𝒨.mp hj).1)
    have hKlog : (K : ℝ) * 𝒝 2 ≤ 𝒝 (z : ℝ) := by
      have h2K : (2 : ℝ) ^ K ≤ (z : ℝ) := by exact_mod_cast 𝔄 2 (by omega : z ≠ 0)
      have h := 𝒯 (by positivity) h2K
      rwa [𝓩] at h
    have hsumK : ∑ _j ∈ 𝒞 1 K, (4 * 𝒝 2) = 4 * ((K : ℝ) * 𝒝 2) := by
      rw [𝒿, 𝓷, show K + 1 - 1 = K by omega, nsmul_eq_mul]; ring
    have hlogz : 𝒝 (z : ℝ) ≤ 𝒝 (𝒝 (m : ℝ) + 2) := 𝒯 (by exact_mod_cast (by omega : 0 < z)) hz_le
    have hlog2 : 𝒝 2 / 2 ≤ 1 := by linarith [𝔟]
    linarith
  have hlarge : ∑ p ∈ m.primeFactors.filter (fun p => ¬ p ≤ z), 𝒝 (p : ℝ) / (p : ℝ) ≤ 1 := by
    set Lset := m.primeFactors.filter (fun p => ¬ p ≤ z)
    have hzpos : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
    have hprod_le : (∏ p ∈ Lset, p) ≤ m := by
      have hdvd : (∏ p ∈ Lset, p) ∣ m := 𝓧 m
          (fun p hp => (𝒡 (𝒜.mp hp).1).prime)
          (fun p hp => 𝒹 (𝒜.mp hp).1)
      exact 𝓌 (by omega) hdvd
    have h1 : ∀ p ∈ Lset, 𝒝 (p : ℝ) / (p : ℝ) ≤ 𝒝 (p : ℝ) / (z : ℝ) := by
      intro p hp
      have hgt : z < p := by have := (𝒜.mp hp).2; omega
      have hlog_nn : 0 ≤ 𝒝 (p : ℝ) := 𝒴 (by exact_mod_cast (𝒡 (𝒜.mp hp).1).one_lt.le)
      exact div_le_div_of_nonneg_left hlog_nn hzpos (by exact_mod_cast hgt.le)
    have hsum_log : ∑ p ∈ Lset, 𝒝 (p : ℝ) = 𝒝 ((∏ p ∈ Lset, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact_mod_cast (𝒡 (𝒜.mp hp).1).ne_zero
    have hprod_pos : (0 : ℝ) < (∏ p ∈ Lset, p : ℕ) := by
      exact_mod_cast 𝖕 fun p hp =>
        (𝒡 (𝒜.mp hp).1).pos
    calc ∑ p ∈ Lset, 𝒝 (p : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ Lset, 𝒝 (p : ℝ) / (z : ℝ) := 𝒩 h1
      _ = (∑ p ∈ Lset, 𝒝 (p : ℝ)) / (z : ℝ) := by rw [← 𝔶]
      _ = 𝒝 ((∏ p ∈ Lset, p : ℕ) : ℝ) / (z : ℝ) := by rw [hsum_log]
      _ ≤ 𝒝 (m : ℝ) / (z : ℝ) :=
          div_le_div_of_nonneg_right (𝒯 hprod_pos (by exact_mod_cast hprod_le)) hzpos.le
      _ ≤ 1 := (div_le_one hzpos).mpr hz_ge
  linarith
lemma div_totient_eq_prod_primeFactors {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) / (m.totient : ℝ) = ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hcast : (m.totient : ℝ) = (m : ℝ) * ∏ p ∈ m.primeFactors, (1 - ((p : ℝ))⁻¹) := by
    have hq := 𝕂 m
    have hcast_q : ((m.totient : ℚ) : ℝ) =
        (((m : ℚ) * ∏ p ∈ m.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by exact_mod_cast hq
    simpa only [𝖗, Ģ, Ē, Ġ, ġ, ģ] using hcast_q
  rw [hcast, div_mul_eq_div_div, div_self hmpos.ne', one_div, ← 𝔂]
  refine 𝓒 rfl fun p hp => ?_
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒡 hp).two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hp0, hp1]
lemma sum_sqfree_divisors_inv_totient {m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors.filter Squarefree, (1 : ℝ) / (d.totient : ℝ) =
      (m : ℝ) / (m.totient : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  rw [div_totient_eq_prod_primeFactors hm]
  have hprod : ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) =
      ∏ p ∈ m.primeFactors, (1 + (1 : ℝ) / ((p : ℝ) - 1)) := by
    refine 𝓒 rfl fun p hp => ?_
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒡 hp).two_le
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hp1]; ring
  rw [hprod, 𝔕]
  symm
  refine 𝔧 (fun T : Finset ℕ => ∏ p ∈ T, p) (fun d => d.primeFactors)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have hsub := 𝒲.mp hT
    have hpr : ∀ p ∈ T, p.Prime := fun p hp => 𝒡 (hsub hp)
    refine 𝒜.mpr ⟨𝒸.mpr ⟨?_, hm0⟩, ?_⟩
    · exact 𝓧 m (fun p hp => (hpr p hp).prime)
        (fun p hp => 𝒹 (hsub hp))
    · exact 𝔉.mpr fun p hp hsq => by
        have hprod_ne : (∏ q ∈ T, q) ≠ 0 := 𝔯.mpr fun q hq => (hpr q hq).ne_zero
        rw [← sq] at hsq
        have hfac := (𝓯 hp hprod_ne).mp hsq
        rw [𝕭 (fun q hq => (hpr q hq).ne_zero), Finsupp.finsetSum_apply] at hfac
        have hsum_le : ∑ q ∈ T, (q.factorization p) ≤ 1 := by
          by_cases hpT : p ∈ T
          · rw [← 𝓸 _ _ hpT]
            have h1 : p.factorization p = 1 := hp.factorization_self
            have h2 : ∑ q ∈ T.erase p, q.factorization p = 0 := 𝓄 fun q hq => by
                have hqpr := hpr q (𝔙 hq)
                have hne : q ≠ p := 𝔃 hq
                exact 𝒾
                  (fun hd => hne (((𝓅 hp hqpr).mp hd).symm))
            omega
          · have h2 : ∑ q ∈ T, q.factorization p = 0 := 𝓄 fun q hq => by
                have hqpr := hpr q hq
                have hne : q ≠ p := fun h => hpT (h ▸ hq)
                exact 𝒾
                  (fun hd => hne (((𝓅 hp hqpr).mp hd).symm))
            omega
        omega
  · intro d hd
    exact 𝒲.mpr (𝔤 (𝒪 (𝒜.mp hd).1) hm0)
  · intro T hT
    exact primeFactors_prod_of_prime (fun p hp => 𝒡 (𝒲.mp hT hp))
  · intro d hd
    exact 𝒼 (𝒜.mp hd).2
  · intro T hT
    have hpr : ∀ p ∈ T, p.Prime := fun p hp => 𝒡 (𝒲.mp hT hp)
    rw [totient_prod_primes hpr]
    push_cast
    rw [one_div, ← 𝔂]
    refine 𝓒 rfl fun p hp => ?_
    rw [one_div, 𝔆 (hpr p hp).one_lt.le, 𝓿]
lemma sum_log_div_totient_sqfree {m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors.filter Squarefree, 𝒝 (d : ℝ) / (d.totient : ℝ) =
      ((m : ℝ) / (m.totient : ℝ)) * ∑ p ∈ m.primeFactors, 𝒝 (p : ℝ) / (p : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  have hbij : ∑ d ∈ m.divisors.filter Squarefree, 𝒝 (d : ℝ) / (d.totient : ℝ) =
      ∑ T ∈ m.primeFactors.powerset,
        (∑ p ∈ T, 𝒝 (p : ℝ)) * ∏ r ∈ T, ((1 : ℝ) / ((r : ℝ) - 1)) := by
    symm
    refine 𝔧 (fun T : Finset ℕ => ∏ p ∈ T, p) (fun d => d.primeFactors)
      ?_ ?_ ?_ ?_ ?_
    · intro T hT
      have hsub := 𝒲.mp hT
      have hpr : ∀ p ∈ T, p.Prime := fun p hp => 𝒡 (hsub hp)
      refine 𝒜.mpr ⟨𝒸.mpr ⟨?_, hm0⟩, ?_⟩
      · exact 𝓧 m (fun p hp => (hpr p hp).prime)
          (fun p hp => 𝒹 (hsub hp))
      · exact 𝔉.mpr fun p hp hsq => by
          have hprod_ne : (∏ q ∈ T, q) ≠ 0 := 𝔯.mpr fun q hq => (hpr q hq).ne_zero
          rw [← sq] at hsq
          have hfac := (𝓯 hp hprod_ne).mp hsq
          rw [𝕭 (fun q hq => (hpr q hq).ne_zero), Finsupp.finsetSum_apply] at hfac
          have hsum_le : ∑ q ∈ T, (q.factorization p) ≤ 1 := by
            by_cases hpT : p ∈ T
            · rw [← 𝓸 _ _ hpT]
              have h1 : p.factorization p = 1 := hp.factorization_self
              have h2 : ∑ q ∈ T.erase p, q.factorization p = 0 := 𝓄 fun q hq => by
                  have hqpr := hpr q (𝔙 hq)
                  have hne : q ≠ p := 𝔃 hq
                  exact 𝒾
                    (fun hd => hne (((𝓅 hp hqpr).mp hd).symm))
              omega
            · have h2 : ∑ q ∈ T, q.factorization p = 0 := 𝓄 fun q hq => by
                  have hqpr := hpr q hq
                  have hne : q ≠ p := fun h => hpT (h ▸ hq)
                  exact 𝒾
                    (fun hd => hne (((𝓅 hp hqpr).mp hd).symm))
              omega
          omega
    · intro d hd
      exact 𝒲.mpr (𝔤 (𝒪 (𝒜.mp hd).1) hm0)
    · intro T hT
      exact primeFactors_prod_of_prime (fun p hp => 𝒡 (𝒲.mp hT hp))
    · intro d hd
      exact 𝒼 (𝒜.mp hd).2
    · intro T hT
      have hpr : ∀ p ∈ T, p.Prime := fun p hp => 𝒡 (𝒲.mp hT hp)
      rw [totient_prod_primes hpr, Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (hpr p hp).ne_zero)]
      rw [div_eq_mul_inv]
      congr 1
      push_cast
      rw [← 𝔂]
      refine 𝓒 rfl fun p hp => ?_
      rw [one_div, 𝔆 (hpr p hp).one_lt.le, 𝓿]
  rw [hbij]
  have hswap : ∑ T ∈ m.primeFactors.powerset,
      (∑ p ∈ T, 𝒝 (p : ℝ)) * ∏ r ∈ T, ((1 : ℝ) / ((r : ℝ) - 1)) =
      ∑ p ∈ m.primeFactors, 𝒝 (p : ℝ) *
        ∑ T ∈ m.primeFactors.powerset.filter (fun T => p ∈ T),
          ∏ r ∈ T, ((1 : ℝ) / ((r : ℝ) - 1)) := by
    have h1 : ∀ T ∈ m.primeFactors.powerset,
        (∑ p ∈ T, 𝒝 (p : ℝ)) * ∏ r ∈ T, ((1 : ℝ) / ((r : ℝ) - 1)) =
          ∑ p ∈ m.primeFactors, if p ∈ T then
            𝒝 (p : ℝ) * ∏ r ∈ T, ((1 : ℝ) / ((r : ℝ) - 1)) else 0 := by
      intro T hT
      rw [← 𝓉, 𝓇]
      have hfilt : m.primeFactors.filter (fun p => p ∈ T) = T := by
        ext p; simp only [𝒜, and_iff_right_iff_imp]
        exact fun hp => 𝒲.mp hT hp
      rw [hfilt]
    rw [𝒢 rfl h1, 𝓚]
    refine 𝒢 rfl fun p _ => ?_
    rw [← 𝓉, 𝒭]
  rw [hswap, 𝒭]
  refine 𝒢 rfl fun p hp => ?_
  have hinner : ∑ T ∈ m.primeFactors.powerset.filter (fun T => p ∈ T),
      ∏ r ∈ T, ((1 : ℝ) / ((r : ℝ) - 1)) =
      ((1 : ℝ) / ((p : ℝ) - 1)) * ∏ r ∈ m.primeFactors.erase p, (1 + (1 : ℝ) / ((r : ℝ) - 1)) := by
    rw [𝔕, 𝒭]
    refine 𝔧 (fun T => T.erase p) (fun U => insert p U) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      obtain ⟨hsub, _⟩ := 𝒜.mp hT
      exact 𝒲.mpr (Finset.erase_subset_erase p (𝒲.mp hsub))
    · intro U hU
      have hsub := 𝒲.mp hU
      refine 𝒜.mpr ⟨𝒲.mpr ?_, 𝓖 p U⟩
      exact Finset.insert_subset hp (hsub.trans (Finset.erase_subset p m.primeFactors))
    · intro T hT
      exact Finset.insert_erase (𝒜.mp hT).2
    · intro U hU
      have hpU : p ∉ U := fun h => (𝔗.mp (𝒲.mp hU h)).1 rfl
      exact Finset.erase_insert hpU
    · intro T hT
      exact (ĕ T _ (𝒜.mp hT).2).symm
  rw [hinner, div_totient_eq_prod_primeFactors hm, ← ĕ m.primeFactors _ hp]
  have hprod_eq : ∏ r ∈ m.primeFactors.erase p, (1 + (1 : ℝ) / ((r : ℝ) - 1)) =
      ∏ r ∈ m.primeFactors.erase p, ((r : ℝ) / ((r : ℝ) - 1)) := by
    refine 𝓒 rfl fun r hr => ?_
    have h2 : (2 : ℝ) ≤ r := by
      exact_mod_cast (𝒡 (𝔙 hr)).two_le
    have hr1 : (r : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hr1]; ring
  rw [hprod_eq]
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒡 hp).two_le
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  field_simp [hp0, hp1]
theorem n_div_totient_trunc {m Λ : ℕ} (hm : 1 ≤ m) (hΛ : 2 ≤ Λ)
    (hlog : 2 * (4 * 𝒝 (𝒝 (m : ℝ) + 2) + 2) ≤ 𝒝 (Λ : ℝ)) :
    (m : ℝ) / (m.totient : ℝ) ≤
      4 * ∑ d ∈ m.divisors.filter (fun d => Odd d ∧ Squarefree d ∧ d ≤ Λ),
        (1 : ℝ) / (d.totient : ℝ) := by
  have hm0 : m ≠ 0 := by omega
  set a : ℕ := m.factorization 2
  set m0 : ℕ := m / 2 ^ a
  have h2a_dvd : 2 ^ a ∣ m := 𝔱 m 2
  have hm_eq : 2 ^ a * m0 = m := 𝓵 h2a_dvd
  have hm0_dvd : m0 ∣ m := ⟨2 ^ a, by linarith⟩
  have hm0_pos : 1 ≤ m0 := 𝓀 fun h0 => by rw [h0, mul_zero] at hm_eq; omega
  have hm0_le : m0 ≤ m := 𝓌 (by omega) hm0_dvd
  have hm0_odd : Odd m0 := by
    rw [𝕵]
    by_contra h
    have h2dvd : 2 ∣ m0 := by omega
    have h2a1 : 2 ^ (a + 1) ∣ m := by
      obtain ⟨t, ht⟩ := h2dvd
      refine ⟨t, ?_⟩
      rw [← hm_eq, ht, pow_succ]; ring
    have hle := (𝓯 𝔇 hm0).mp h2a1
    omega
  have hm_le_2m0 : (m : ℝ) / (m.totient : ℝ) ≤ 2 * ((m0 : ℝ) / (m0.totient : ℝ)) := by
    rw [div_totient_eq_prod_primeFactors hm, div_totient_eq_prod_primeFactors hm0_pos]
    have hsub : m.primeFactors ⊆ insert 2 m0.primeFactors := by
      intro p hp
      have hpr := 𝒡 hp
      have hpd := 𝒹 hp
      rw [← hm_eq] at hpd
      rcases hpr.dvd_mul.mp hpd with h2 | hm0d
      · have hp2 : p = 2 := (𝓅 hpr 𝔇).mp (hpr.dvd_of_dvd_pow h2)
        rw [hp2]; exact 𝓖 _ _
      · exact 𝓘 (𝓨.mpr ⟨hpr, hm0d, by omega⟩)
    have h2_nmem : 2 ∉ m0.primeFactors := by
      intro h2m
      have h2d := 𝒹 h2m
      obtain ⟨t, ht⟩ := hm0_odd; omega
    calc ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))
        ≤ ∏ p ∈ insert 2 m0.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
          rw [← ľ hsub]
          refine le_mul_of_one_le_left (𝓽 fun p hp => by
            have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒡 hp).two_le
            have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity) (İ fun p hp => by
            have hmem := (Finset.mem_sdiff.mp hp).1
            have h2 : (2 : ℝ) ≤ p := by
              rcases 𝕚.mp hmem with rfl | hpm
              · norm_num
              · exact_mod_cast (𝒡 hpm).two_le
            have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            rw [one_le_div hp1]; linarith)
      _ = 2 * ∏ p ∈ m0.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
          rw [𝓗 h2_nmem]; norm_num
  have hlogΛ_pos : 0 < 𝒝 (Λ : ℝ) := 𝔑 (by exact_mod_cast (by omega : 1 < Λ))
  have htail : ∑ d ∈ (m0.divisors.filter Squarefree).filter (fun d => ¬ d ≤ Λ),
      (1 : ℝ) / (d.totient : ℝ) ≤ (1 / 2 : ℝ) * ((m0 : ℝ) / (m0.totient : ℝ)) := by
    have hmarkov : ∀ d ∈ (m0.divisors.filter Squarefree).filter (fun d => ¬ d ≤ Λ),
        (1 : ℝ) / (d.totient : ℝ) ≤ (𝒝 (d : ℝ) / (d.totient : ℝ)) / 𝒝 (Λ : ℝ) := by
      intro d hd
      have hdΛ : (Λ : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by have := (𝒜.mp hd).2; omega : Λ ≤ d)
      have hlogd : 𝒝 (Λ : ℝ) ≤ 𝒝 (d : ℝ) := 𝒯 (by exact_mod_cast (by omega : 0 < Λ)) hdΛ
      have h1 : (1 : ℝ) ≤ 𝒝 (d : ℝ) / 𝒝 (Λ : ℝ) := (one_le_div hlogΛ_pos).mpr hlogd
      calc (1 : ℝ) / (d.totient : ℝ)
          = (1 : ℝ) * ((1 : ℝ) / (d.totient : ℝ)) := by ring
        _ ≤ (𝒝 (d : ℝ) / 𝒝 (Λ : ℝ)) * ((1 : ℝ) / (d.totient : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (𝒝 (d : ℝ) / (d.totient : ℝ)) / 𝒝 (Λ : ℝ) := by ring
    calc ∑ d ∈ (m0.divisors.filter Squarefree).filter (fun d => ¬ d ≤ Λ), (1 : ℝ) / (d.totient : ℝ)
        ≤ ∑ d ∈ (m0.divisors.filter Squarefree).filter (fun d => ¬ d ≤ Λ),
            (𝒝 (d : ℝ) / (d.totient : ℝ)) / 𝒝 (Λ : ℝ) := 𝒩 hmarkov
      _ = (∑ d ∈ (m0.divisors.filter Squarefree).filter (fun d => ¬ d ≤ Λ), 𝒝 (d : ℝ) / (d.totient : ℝ)) / 𝒝 (Λ : ℝ) := by rw [← 𝔶]
      _ ≤ (∑ d ∈ m0.divisors.filter Squarefree, 𝒝 (d : ℝ) / (d.totient : ℝ)) / 𝒝 (Λ : ℝ) := by
          apply div_le_div_of_nonneg_right _ hlogΛ_pos.le
          refine 𝒣 (𝔎 _ _) fun d hd _ => ?_
          have hdpos : 1 ≤ d := 𝔌 (𝒪 (𝒜.mp hd).1) (by omega)
          exact div_nonneg (𝒴 (by exact_mod_cast hdpos)) (𝒰 _)
      _ = (((m0 : ℝ) / (m0.totient : ℝ)) * ∑ p ∈ m0.primeFactors, 𝒝 (p : ℝ) / (p : ℝ)) / 𝒝 (Λ : ℝ) := by rw [sum_log_div_totient_sqfree hm0_pos]
      _ ≤ (((m0 : ℝ) / (m0.totient : ℝ)) * (𝒝 (Λ : ℝ) / 2)) / 𝒝 (Λ : ℝ) := by
          apply div_le_div_of_nonneg_right _ hlogΛ_pos.le
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hlog_mono : 𝒝 (𝒝 (m0 : ℝ) + 2) ≤ 𝒝 (𝒝 (m : ℝ) + 2) := by
            have h1 : 𝒝 (m0 : ℝ) ≤ 𝒝 (m : ℝ) := 𝒯 (by exact_mod_cast hm0_pos) (by exact_mod_cast hm0_le)
            have hnn : 0 ≤ 𝒝 (m0 : ℝ) := 𝒴 (by exact_mod_cast hm0_pos)
            exact 𝒯 (by linarith) (by linarith)
          linarith [sum_log_div_prime_le hm0_pos]
      _ = (1 / 2 : ℝ) * ((m0 : ℝ) / (m0.totient : ℝ)) := by field_simp [hlogΛ_pos.ne']
  have hsplit := 𝒱 (m0.divisors.filter Squarefree)
    (fun d => d ≤ Λ) (fun d => (1 : ℝ) / (d.totient : ℝ))
  rw [sum_sqfree_divisors_inv_totient hm0_pos] at hsplit
  have hm0_le2 : (m0 : ℝ) / (m0.totient : ℝ) ≤
      2 * ∑ d ∈ (m0.divisors.filter Squarefree).filter (fun d => d ≤ Λ),
        (1 : ℝ) / (d.totient : ℝ) := by linarith
  have hsub_div : (m0.divisors.filter Squarefree).filter (fun d => d ≤ Λ) ⊆
      m.divisors.filter (fun d => Odd d ∧ Squarefree d ∧ d ≤ Λ) := by
    intro d hd
    obtain ⟨hd1, hdΛ⟩ := 𝒜.mp hd
    obtain ⟨hdd, hdsq⟩ := 𝒜.mp hd1
    have hd_dvd_m0 := 𝒪 hdd
    have hd_odd : Odd d := by
      rw [𝕵]
      by_contra h
      have h2 : 2 ∣ d := by omega
      have h2m0 : 2 ∣ m0 := h2.trans hd_dvd_m0
      obtain ⟨t, ht⟩ := hm0_odd; omega
    exact 𝒜.mpr ⟨𝒸.mpr ⟨hd_dvd_m0.trans hm0_dvd, hm0⟩, hd_odd, hdsq, hdΛ⟩
  have hsum_mono : ∑ d ∈ (m0.divisors.filter Squarefree).filter (fun d => d ≤ Λ), (1 : ℝ) / (d.totient : ℝ) ≤
      ∑ d ∈ m.divisors.filter (fun d => Odd d ∧ Squarefree d ∧ d ≤ Λ), (1 : ℝ) / (d.totient : ℝ) := 𝒣 hsub_div (fun _ _ _ => by positivity)
  linarith
theorem rkk_totient_dvd_avg {k L f : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L) (hkL : k ≤ 2 ^ L)
    (hf_odd : Odd f) (hf_sq : Squarefree f) :
    ∑ n ∈ (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => n ≠ 0 ∧ (f : ℤ) ∣ n),
      (rkk k L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ)) ≤ 𝒠 22 * (2 : ℝ) ^ 80 * (L : ℝ) ^ (2 * k) *
        (1 / ((ord2 f : ℝ) ^ (1 / 2 : ℝ)) + (𝒝 ((L : ℝ) + 2) + 1) / (L : ℝ)) := by
  set Λ : ℕ := 100 * (2 * L + 2) ^ 10
  have hΛ2 : 2 ≤ Λ := by
    have : 1 ≤ (2 * L + 2) ^ 10 := one_le_pow₀ (by omega)
    dsimp [Λ]; omega
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  have hΛ_ok : ∀ m : ℕ, 1 ≤ m → m ≤ k * 2 ^ L →
      2 * (4 * 𝒝 (𝒝 (m : ℝ) + 2) + 2) ≤ 𝒝 (Λ : ℝ) := by
    intro m hm1 hmle
    have hm_le2 : (m : ℝ) ≤ (2 : ℝ) ^ (2 * L) := by
      have hnat : m ≤ 2 ^ (2 * L) := by
        calc m ≤ k * 2 ^ L := hmle
          _ ≤ 2 ^ L * 2 ^ L := 𝔁 _ hkL
          _ = 2 ^ (2 * L) := by rw [← pow_add, two_mul]
      exact_mod_cast hnat
    have hlogm : 𝒝 (m : ℝ) ≤ 2 * (L : ℝ) := by
      calc 𝒝 (m : ℝ) ≤ 𝒝 ((2 : ℝ) ^ (2 * L)) := 𝒯 (by exact_mod_cast hm1) hm_le2
        _ = ((2 * L : ℕ) : ℝ) * 𝒝 2 := 𝓩 2 (2 * L)
        _ ≤ 2 * (L : ℝ) := by
            push_cast; have := 𝔟; nlinarith
    have hlogm_nn : 0 ≤ 𝒝 (m : ℝ) := 𝒴 (by exact_mod_cast hm1)
    have hlog_mono : 𝒝 (𝒝 (m : ℝ) + 2) ≤ 𝒝 (2 * (L : ℝ) + 2) := 𝒯 (by linarith) (by linarith)
    have hlog100 : (4 : ℝ) ≤ 𝒝 100 := by
      have he4 : 𝒠 4 ≤ 100 := by
        have h1 : 𝒠 1 ≤ 3 := by linarith [𝔲]
        have h2 : 𝒠 4 = (𝒠 1) ^ 4 := by
          rw [← 𝓠]; norm_num
        rw [h2]
        calc (𝒠 1) ^ 4 ≤ 3 ^ 4 := pow_le_pow_left₀ (𝓊 1).le h1 4
          _ ≤ 100 := by norm_num
      calc (4 : ℝ) = 𝒝 (𝒠 4) := (𝕧 4).symm
        _ ≤ 𝒝 100 := 𝒯 (𝓊 4) he4
    have hlogΛ : 𝒝 (Λ : ℝ) = 𝒝 100 + 10 * 𝒝 (2 * (L : ℝ) + 2) := by
      dsimp [Λ]; push_cast
      rw [𝕐 (by norm_num) (by positivity), 𝓩]
      push_cast; ring
    have hlog2L_nn : 0 ≤ 𝒝 (2 * (L : ℝ) + 2) := 𝒴 (by linarith)
    linarith
  set Nset := (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => n ≠ 0 ∧ (f : ℤ) ∣ n)
  set Dset := (𝒞 1 Λ).filter (fun d => Odd d ∧ Squarefree d)
  have hswap : ∑ n ∈ Nset, (rkk k L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ)) ≤
      4 * ∑ d ∈ Dset, (1 / (d.totient : ℝ)) *
        ∑ n ∈ (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => ((Nat.lcm f d : ℕ) : ℤ) ∣ n),
          (rkk k L n : ℝ) := by
    have h1 : ∀ n ∈ Nset, (rkk k L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ)) ≤
        4 * ∑ d ∈ Dset, if (d : ℤ) ∣ n then (rkk k L n : ℝ) / (d.totient : ℝ) else 0 := by
      intro n hn
      obtain ⟨hnI, hne0, _⟩ := 𝒜.mp hn
      have hn1 : 1 ≤ n.natAbs := 𝓀 (𝖉.mpr hne0)
      have hnle : n.natAbs ≤ k * 2 ^ L := by
        have hI := 𝒨.mp hnI
        have hcast : ((k * 2 ^ L : ℕ) : ℤ) = (k : ℤ) * 2 ^ L := by push_cast; rfl
        omega
      have h7 := n_div_totient_trunc hn1 hΛ2 (hΛ_ok n.natAbs hn1 hnle)
      have hsub_d : n.natAbs.divisors.filter (fun d : ℕ => Odd d ∧ Squarefree d ∧ d ≤ Λ) ⊆
          Dset.filter (fun d : ℕ => (d : ℤ) ∣ n) := by
        intro d hd
        obtain ⟨hdd, hodd, hsq, hdΛ⟩ := 𝒜.mp hd
        have hd_dvd := 𝒪 hdd
        have hd1 : 1 ≤ d := 𝔌 hd_dvd hn1
        exact 𝒜.mpr ⟨𝒜.mpr ⟨𝒨.mpr ⟨hd1, hdΛ⟩, hodd, hsq⟩,
          𝕍.mpr hd_dvd⟩
      calc (rkk k L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ))
          ≤ (rkk k L n : ℝ) * (4 * ∑ d ∈ n.natAbs.divisors.filter (fun d : ℕ => Odd d ∧ Squarefree d ∧ d ≤ Λ),
              (1 : ℝ) / (d.totient : ℝ)) := mul_le_mul_of_nonneg_left h7 (𝒰 _)
        _ ≤ (rkk k L n : ℝ) * (4 * ∑ d ∈ Dset.filter (fun d : ℕ => (d : ℤ) ∣ n),
              (1 : ℝ) / (d.totient : ℝ)) := by
            apply mul_le_mul_of_nonneg_left _ (𝒰 _)
            exact mul_le_mul_of_nonneg_left
              (𝒣 hsub_d (fun _ _ _ => by positivity)) (by norm_num)
        _ = 4 * ∑ d ∈ Dset.filter (fun d : ℕ => (d : ℤ) ∣ n), (rkk k L n : ℝ) / (d.totient : ℝ) := by
            rw [mul_left_comm, 𝒭]
            exact congrArg (4 * ·) (𝒢 rfl fun d _ => by ring)
        _ = 4 * ∑ d ∈ Dset, if (d : ℤ) ∣ n then (rkk k L n : ℝ) / (d.totient : ℝ) else 0 := by
            rw [𝓉 (s := Dset)]
    calc ∑ n ∈ Nset, (rkk k L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ))
        ≤ ∑ n ∈ Nset, (4 * ∑ d ∈ Dset, if (d : ℤ) ∣ n then (rkk k L n : ℝ) / (d.totient : ℝ) else 0) := 𝒩 h1
      _ = 4 * ∑ d ∈ Dset, ∑ n ∈ Nset, if (d : ℤ) ∣ n then (rkk k L n : ℝ) / (d.totient : ℝ) else 0 := by
          rw [← 𝒭, 𝓚]
      _ ≤ 4 * ∑ d ∈ Dset, (1 / (d.totient : ℝ)) *
            ∑ n ∈ (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => ((Nat.lcm f d : ℕ) : ℤ) ∣ n),
              (rkk k L n : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine 𝒩 fun d _ => ?_
          rw [← 𝓉, 𝒭]
          have hsub_n : Nset.filter (fun n => (d : ℤ) ∣ n) ⊆
              (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => ((Nat.lcm f d : ℕ) : ℤ) ∣ n) := by
            intro n hn
            obtain ⟨hnN, hdn⟩ := 𝒜.mp hn
            obtain ⟨hnI, _, hfn⟩ := 𝒜.mp hnN
            refine 𝒜.mpr ⟨hnI, ?_⟩
            exact 𝕍.mpr (Ķ (𝕍.mp hfn) (𝕍.mp hdn))
          have hrew : ∑ n ∈ Nset.filter (fun n => (d : ℤ) ∣ n), (rkk k L n : ℝ) / (d.totient : ℝ) =
              ∑ n ∈ Nset.filter (fun n => (d : ℤ) ∣ n), (1 / (d.totient : ℝ)) * (rkk k L n : ℝ) := 𝒢 rfl fun _ _ => by ring
          rw [hrew]
          exact 𝒣 hsub_n (fun _ _ _ => by positivity)
  refine hswap.trans ?_
  have hodd_lcm : ∀ d ∈ Dset, Odd (Nat.lcm f d) := by
    intro d hd
    have hd_odd := (𝒜.mp hd).2.1
    rw [𝕵] at hd_odd hf_odd ⊢
    by_contra h
    have h2 : 2 ∣ Nat.lcm f d := by omega
    have h2' := (𝕦 𝔇
      (Nat.lcm_ne_zero (by omega) (by omega))).mp h2
    rw [ĭ (by omega) (by omega), Finsupp.sup_apply] at h2'
    have hf2 : f.factorization 2 = 0 := 𝒾 (by omega)
    have hd2 : d.factorization 2 = 0 := 𝒾 (by omega)
    simp [hf2, hd2] at h2'
  have hinner_le : ∀ d ∈ Dset,
      (1 / (d.totient : ℝ)) *
        ∑ n ∈ (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => ((Nat.lcm f d : ℕ) : ℤ) ∣ n),
          (rkk k L n : ℝ) ≤
        ((d : ℝ) / (((d.totient : ℝ) ^ 2) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ)))) *
          ((L : ℝ) ^ (2 * k) / ((ord2 f : ℝ) ^ (1 / 2 : ℝ))) +
        ((d : ℝ) / ((d.totient : ℝ) ^ 2)) * ((L : ℝ) ^ (2 * k) / (L : ℝ)) := by
    intro d hd
    have hd_odd := (𝒜.mp hd).2.1
    have hlab := hodd_lcm d hd
    have h5 : (∑ n ∈ (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => ((Nat.lcm f d : ℕ) : ℤ) ∣ n),
        (rkk k L n : ℝ)) ≤ (L : ℝ) ^ (2 * k) / (ord2 (Nat.lcm f d) : ℝ) + (L : ℝ) ^ (2 * k) / (L : ℝ) := by
      have hraw : (∑ n ∈ (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => ((Nat.lcm f d : ℕ) : ℤ) ∣ n),
          (rkk k L n : ℝ)) ≤ (L : ℝ) ^ (2 * k - 1) * (((L / ord2 (Nat.lcm f d) : ℕ) : ℝ) + 1) := by
        exact_mod_cast rkk_dvd_sum_le hk hlab
      have hdiv_le : ((L / ord2 (Nat.lcm f d) : ℕ) : ℝ) ≤ (L : ℝ) / (ord2 (Nat.lcm f d) : ℝ) := by
        have hepos : (0 : ℝ) < ord2 (Nat.lcm f d) := by exact_mod_cast ord2_pos_of_odd hlab
        rw [le_div_iff₀ hepos]; exact_mod_cast 𝔭 L (ord2 (Nat.lcm f d))
      have hLpow : (L : ℝ) ^ (2 * k - 1) * (L : ℝ) = (L : ℝ) ^ (2 * k) := by
        rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega]
      have hLdiv : (L : ℝ) ^ (2 * k - 1) = (L : ℝ) ^ (2 * k) / (L : ℝ) := by
        rw [eq_div_iff hLpos.ne', hLpow]
      calc _ ≤ (L : ℝ) ^ (2 * k - 1) * ((L : ℝ) / (ord2 (Nat.lcm f d) : ℝ) + 1) :=
            hraw.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
        _ = ((L : ℝ) ^ (2 * k - 1) * (L : ℝ)) / (ord2 (Nat.lcm f d) : ℝ) + (L : ℝ) ^ (2 * k - 1) := by ring
        _ = (L : ℝ) ^ (2 * k) / (ord2 (Nat.lcm f d) : ℝ) + (L : ℝ) ^ (2 * k) / (L : ℝ) := by
            rw [hLpow, hLdiv]
    have hord_ge : ((ord2 f : ℝ) ^ (1 / 2 : ℝ)) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ)) ≤
        (ord2 (Nat.lcm f d) : ℝ) := by
      have hf_le : (ord2 f : ℝ) ≤ ord2 (Nat.lcm f d) := by exact_mod_cast ord2_lcm_ge_left hf_odd hd_odd
      have hd_le : (ord2 d : ℝ) ≤ ord2 (Nat.lcm f d) := by
        rw [Nat.lcm_comm]; exact_mod_cast ord2_lcm_ge_left hd_odd hf_odd
      have hf_r : (ord2 f : ℝ) ^ (1 / 2 : ℝ) ≤ (ord2 (Nat.lcm f d) : ℝ) ^ (1 / 2 : ℝ) := 𝓣 (𝒰 _) hf_le (by norm_num)
      have hd_r : (ord2 d : ℝ) ^ (1 / 2 : ℝ) ≤ (ord2 (Nat.lcm f d) : ℝ) ^ (1 / 2 : ℝ) := 𝓣 (𝒰 _) hd_le (by norm_num)
      have hmul := mul_le_mul hf_r hd_r (by positivity) (by positivity)
      rw [← 𝕝 (by exact_mod_cast ord2_pos_of_odd hlab),
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, 𝖁] at hmul
      exact hmul
    have hinv_le : (1 : ℝ) / (d.totient : ℝ) ≤ (d : ℝ) / ((d.totient : ℝ) ^ 2) := by
      have hdpos : 0 < d := by obtain ⟨t, rfl⟩ := hd_odd; omega
      have hφpos : (0 : ℝ) < d.totient := by exact_mod_cast 𝓫.mpr hdpos
      have hφle : (d.totient : ℝ) ≤ d := by exact_mod_cast Ĉ d
      rw [div_le_div_iff₀ hφpos (pow_pos hφpos 2)]; nlinarith
    have hdiv_ord : (L : ℝ) ^ (2 * k) / (ord2 (Nat.lcm f d) : ℝ) ≤
        (L : ℝ) ^ (2 * k) / (((ord2 f : ℝ) ^ (1 / 2 : ℝ)) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity)
        (mul_pos (𝓏 (by exact_mod_cast ord2_pos_of_odd hf_odd) _)
          (𝓏 (by exact_mod_cast ord2_pos_of_odd hd_odd) _)) hord_ge
    calc (1 / (d.totient : ℝ)) *
          ∑ n ∈ (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => ((Nat.lcm f d : ℕ) : ℤ) ∣ n),
            (rkk k L n : ℝ)
        ≤ ((d : ℝ) / ((d.totient : ℝ) ^ 2)) *
            ((L : ℝ) ^ (2 * k) / (((ord2 f : ℝ) ^ (1 / 2 : ℝ)) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ))) +
              (L : ℝ) ^ (2 * k) / (L : ℝ)) :=
          mul_le_mul hinv_le (h5.trans (add_le_add hdiv_ord le_rfl))
            (𝒶 fun _ _ => 𝒰 _) (by positivity)
      _ = ((d : ℝ) / (((d.totient : ℝ) ^ 2) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ)))) *
            ((L : ℝ) ^ (2 * k) / ((ord2 f : ℝ) ^ (1 / 2 : ℝ))) +
          ((d : ℝ) / ((d.totient : ℝ) ^ 2)) * ((L : ℝ) ^ (2 * k) / (L : ℝ)) := by ring
  have hsum1 : ∑ d ∈ Dset, ((d : ℝ) / (((d.totient : ℝ) ^ 2) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ)))) ≤ 𝒠 22 * (2 : ℝ) ^ 77 := by
    rw [← 𝒱 Dset (fun d => d = 1)]
    have hd1 : ∑ d ∈ Dset.filter (fun d => d = 1),
        ((d : ℝ) / (((d.totient : ℝ) ^ 2) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ)))) ≤ 1 := by
      have hsub : Dset.filter (fun d => d = 1) ⊆ {1} := by
        intro d hd; exact ğ.mpr (𝒜.mp hd).2
      refine (𝒣 hsub (fun _ _ _ => by positivity)).trans ?_
      simp [ord2_one]
    have hdgt1 : ∑ d ∈ Dset.filter (fun d => ¬ d = 1),
        ((d : ℝ) / (((d.totient : ℝ) ^ 2) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ)))) ≤ 𝒠 22 * (2 : ℝ) ^ 60 * (𝒝 ((1 : ℝ) + 2) + 2) ^ 8 / ((1 : ℝ) ^ (1 / 2 : ℝ)) := by
      simpa only [𝓿] using
        sum_ord2_rpow_tail_le (E := 1) (α := 1 / 2) le_rfl le_rfl (Dset.filter (fun d => ¬ d = 1))
          fun d hd => by
            obtain ⟨hdD, hne1⟩ := 𝒜.mp hd
            obtain ⟨hdI, hodd, hsq⟩ := 𝒜.mp hdD
            have hd1' := (𝒨.mp hdI).1
            have hord2 := ord2_ge_two_of_odd_gt_one hodd (by omega)
            exact ⟨hodd, hsq, by omega⟩
    have hlog3 : 𝒝 ((1 : ℝ) + 2) + 2 ≤ 4 := by
      have h3le : 𝒝 3 ≤ 2 := by
        have h3 : (3 : ℝ) ≤ 𝒠 2 := by
          have : (2 : ℝ) ≤ 𝒠 1 := by linarith [𝓎 (1 : ℝ)]
          have h2 : 𝒠 2 = (𝒠 1) ^ 2 := by rw [← 𝓠]; norm_num
          rw [h2]; nlinarith
        calc 𝒝 3 ≤ 𝒝 (𝒠 2) := 𝒯 (by norm_num) h3
          _ = 2 := 𝕧 2
      have h12 : (1 : ℝ) + 2 = 3 := by norm_num
      rw [h12]; linarith
    have hpow4 : (𝒝 ((1 : ℝ) + 2) + 2) ^ 8 ≤ (2 : ℝ) ^ 16 := by
      have hnn : 0 ≤ 𝒝 ((1 : ℝ) + 2) + 2 := by
        have := 𝒴 (by norm_num : (1 : ℝ) ≤ 1 + 2); linarith
      calc (𝒝 ((1 : ℝ) + 2) + 2) ^ 8 ≤ 4 ^ 8 := pow_le_pow_left₀ hnn hlog3 8
        _ = (2 : ℝ) ^ 16 := by norm_num
    rw [Real.one_rpow, div_one] at hdgt1
    have he22 : (1 : ℝ) ≤ 𝒠 22 := 𝖚 (by norm_num)
    have hbd : 𝒠 22 * (2 : ℝ) ^ 60 * (𝒝 ((1 : ℝ) + 2) + 2) ^ 8 ≤ 𝒠 22 * (2 : ℝ) ^ 76 := by
      calc _ ≤ 𝒠 22 * (2 : ℝ) ^ 60 * (2 : ℝ) ^ 16 :=
            mul_le_mul_of_nonneg_left hpow4 (by positivity)
        _ = 𝒠 22 * (2 : ℝ) ^ 76 := by ring
    have h1_le : (1 : ℝ) ≤ 𝒠 22 * (2 : ℝ) ^ 76 := by
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ 𝒠 22 * (2 : ℝ) ^ 76 := mul_le_mul he22 (by norm_num) (by norm_num) (𝓊 22).le
    have h77 : 𝒠 22 * (2 : ℝ) ^ 76 + 𝒠 22 * (2 : ℝ) ^ 76 = 𝒠 22 * (2 : ℝ) ^ 77 := by ring
    exact (add_le_add hd1 (hdgt1.trans hbd)).trans (by linarith [h1_le, h77])
  have hsum2 : ∑ d ∈ Dset, ((d : ℝ) / ((d.totient : ℝ) ^ 2)) ≤ 𝒠 8 * 20 * (𝒝 ((L : ℝ) + 2) + 1) := by
    have hsub : Dset ⊆ (𝒞 1 Λ).filter Squarefree := fun d hd => by
      obtain ⟨hI, _, hsq⟩ := 𝒜.mp hd
      exact 𝒜.mpr ⟨hI, hsq⟩
    have h1 := (𝒣 hsub (fun _ _ _ => by positivity)).trans
      (sum_sqfree_q_div_totient_sq_le Λ (by omega))
    have hlogΛ : 𝒝 (Λ : ℝ) + 1 ≤ 20 * (𝒝 ((L : ℝ) + 2) + 1) := by
      have hlog100 : 𝒝 100 ≤ 5 := by
        have h : (100 : ℝ) ≤ 𝒠 5 := by
          have h1' : (27 / 10 : ℝ) ≤ 𝒠 1 := by linarith [𝕕]
          have h5 : 𝒠 5 = (𝒠 1) ^ 5 := by rw [← 𝓠]; norm_num
          rw [h5]
          calc (100 : ℝ) ≤ (27 / 10 : ℝ) ^ 5 := by norm_num
            _ ≤ (𝒠 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h1' 5
        calc 𝒝 100 ≤ 𝒝 (𝒠 5) := 𝒯 (by norm_num) h
          _ = 5 := 𝕧 5
      have hlog2L : 𝒝 (2 * (L : ℝ) + 2) ≤ 𝒝 2 + 𝒝 ((L : ℝ) + 2) := by
        have hle : 2 * (L : ℝ) + 2 ≤ 2 * ((L : ℝ) + 2) := by linarith
        calc 𝒝 (2 * (L : ℝ) + 2) ≤ 𝒝 (2 * ((L : ℝ) + 2)) := 𝒯 (by positivity) hle
          _ = 𝒝 2 + 𝒝 ((L : ℝ) + 2) := 𝕐 (by norm_num) (by positivity)
      have hlog_eq : 𝒝 (Λ : ℝ) = 𝒝 100 + 10 * 𝒝 (2 * (L : ℝ) + 2) := by
        dsimp [Λ]; push_cast
        rw [𝕐 (by norm_num) (by positivity), 𝓩]; push_cast; ring
      have hlog2 : 𝒝 2 ≤ 1 := by linarith [𝔟]
      have hlogL_nn : 0 ≤ 𝒝 ((L : ℝ) + 2) := 𝒴 (by linarith)
      linarith
    calc _ ≤ 𝒠 8 * (𝒝 (Λ : ℝ) + 1) := h1
      _ ≤ 𝒠 8 * (20 * (𝒝 ((L : ℝ) + 2) + 1)) :=
          mul_le_mul_of_nonneg_left hlogΛ (𝓊 8).le
      _ = 𝒠 8 * 20 * (𝒝 ((L : ℝ) + 2) + 1) := by ring
  have hc1 : 4 * (𝒠 22 * (2 : ℝ) ^ 77) ≤ 𝒠 22 * (2 : ℝ) ^ 80 := by
    calc 4 * (𝒠 22 * (2 : ℝ) ^ 77) = 𝒠 22 * (4 * (2 : ℝ) ^ 77) := by ring
      _ ≤ 𝒠 22 * (2 : ℝ) ^ 80 :=
          mul_le_mul_of_nonneg_left (by norm_num) (𝓊 22).le
  have hc2 : 4 * (𝒠 8 * 20) ≤ 𝒠 22 * (2 : ℝ) ^ 80 := by
    have he : 𝒠 8 ≤ 𝒠 22 := 𝔏.mpr (by norm_num)
    calc 4 * (𝒠 8 * 20) = 𝒠 8 * 80 := by ring
      _ ≤ 𝒠 22 * (2 : ℝ) ^ 80 :=
          mul_le_mul he (by norm_num) (by norm_num) (𝓊 22).le
  calc 4 * ∑ d ∈ Dset, (1 / (d.totient : ℝ)) *
        ∑ n ∈ (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => ((Nat.lcm f d : ℕ) : ℤ) ∣ n),
          (rkk k L n : ℝ)
      ≤ 4 * ∑ d ∈ Dset, (((d : ℝ) / (((d.totient : ℝ) ^ 2) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ)))) *
            ((L : ℝ) ^ (2 * k) / ((ord2 f : ℝ) ^ (1 / 2 : ℝ))) +
          ((d : ℝ) / ((d.totient : ℝ) ^ 2)) * ((L : ℝ) ^ (2 * k) / (L : ℝ))) :=
        mul_le_mul_of_nonneg_left (𝒩 hinner_le) (by norm_num)
    _ = (4 * ∑ d ∈ Dset, ((d : ℝ) / (((d.totient : ℝ) ^ 2) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ))))) *
          ((L : ℝ) ^ (2 * k) / ((ord2 f : ℝ) ^ (1 / 2 : ℝ))) +
        (4 * ∑ d ∈ Dset, ((d : ℝ) / ((d.totient : ℝ) ^ 2))) * ((L : ℝ) ^ (2 * k) / (L : ℝ)) := by
        rw [𝓑, ← 𝓇, ← 𝓇]; ring
    _ ≤ (𝒠 22 * (2 : ℝ) ^ 80) * ((L : ℝ) ^ (2 * k) / ((ord2 f : ℝ) ^ (1 / 2 : ℝ))) +
        (𝒠 22 * (2 : ℝ) ^ 80 * (𝒝 ((L : ℝ) + 2) + 1)) * ((L : ℝ) ^ (2 * k) / (L : ℝ)) := by
        have h1' : 4 * ∑ d ∈ Dset, ((d : ℝ) / (((d.totient : ℝ) ^ 2) * ((ord2 d : ℝ) ^ (1 / 2 : ℝ)))) ≤ 𝒠 22 * (2 : ℝ) ^ 80 := (mul_le_mul_of_nonneg_left hsum1 (by norm_num)).trans hc1
        have h2' : 4 * ∑ d ∈ Dset, ((d : ℝ) / ((d.totient : ℝ) ^ 2)) ≤ 𝒠 22 * (2 : ℝ) ^ 80 * (𝒝 ((L : ℝ) + 2) + 1) := by
          have hnn : 0 ≤ 𝒝 ((L : ℝ) + 2) + 1 := by
            have := 𝒴 (by linarith : (1 : ℝ) ≤ (L : ℝ) + 2); linarith
          calc 4 * ∑ d ∈ Dset, ((d : ℝ) / ((d.totient : ℝ) ^ 2))
              ≤ 4 * (𝒠 8 * 20 * (𝒝 ((L : ℝ) + 2) + 1)) :=
                mul_le_mul_of_nonneg_left hsum2 (by norm_num)
            _ = (4 * (𝒠 8 * 20)) * (𝒝 ((L : ℝ) + 2) + 1) := by ring
            _ ≤ (𝒠 22 * (2 : ℝ) ^ 80) * (𝒝 ((L : ℝ) + 2) + 1) :=
                mul_le_mul_of_nonneg_right hc2 hnn
        exact add_le_add (mul_le_mul_of_nonneg_right h1' (by positivity))
          (mul_le_mul_of_nonneg_right h2' (by positivity))
    _ = 𝒠 22 * (2 : ℝ) ^ 80 * (L : ℝ) ^ (2 * k) *
          (1 / ((ord2 f : ℝ) ^ (1 / 2 : ℝ)) + (𝒝 ((L : ℝ) + 2) + 1) / (L : ℝ)) := by ring
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real
namespace Gallagher
lemma zmod_one_add_nilp_pow {r : ℕ} (t u : ZMod r) (hu2 : u ^ 2 = 0) (n : ℕ) :
    (1 + t * u) ^ n = 1 + (n : ZMod r) * t * u := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih]
    have hkill : (m : ZMod r) * t * u * (t * u) = 0 := by
      calc (m : ZMod r) * t * u * (t * u)
          = (m : ZMod r) * t * t * u ^ 2 := by ring
        _ = 0 := by rw [hu2, mul_zero]
    push_cast
    calc (1 + (m : ZMod r) * t * u) * (1 + t * u)
        = 1 + ((m : ZMod r) + 1) * t * u + (m : ZMod r) * t * u * (t * u) := by ring
      _ = 1 + ((m : ZMod r) + 1) * t * u := by rw [hkill, add_zero]
lemma zmod_val_eq_one_add_mul_of_ker {r u : ℕ} [NeZero r] (hd : u ∣ r) (hu2 : 2 ≤ u)
    (x : (ZMod r)ˣ) (hx : x ∈ (ZMod.unitsMap hd).ker) :
    ∃ t : ℕ, (x : ZMod r) = 1 + (t : ZMod r) * (u : ZMod r) := by
  have hcast : ZMod.castHom hd (ZMod u) (x : ZMod r) = 1 := by
    have h1 : ZMod.unitsMap hd x = 1 := hx
    exact congrArg Units.val h1
  set k : ℕ := (x : ZMod r).val
  have hk_r : (k : ZMod r) = (x : ZMod r) := 𝕰 (x : ZMod r)
  have hk_u : (k : ZMod u) = 1 := by
    rw [← hcast, ← hk_r, map_natCast]
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, Nat.cast_zero] at hk_u
    have : Nontrivial (ZMod u) := ZMod.nontrivial_iff.mpr (by omega)
    exact zero_ne_one hk_u
  have hdvd : u ∣ k - 1 := by
    rw [← 𝔔, 𝔆 hk_pos, 𝓿, hk_u, sub_self]
  obtain ⟨t, ht⟩ := hdvd
  refine ⟨t, ?_⟩
  have hknat : k = 1 + t * u := by rw [mul_comm]; omega
  rw [← hk_r, hknat]
  push_cast; ring
theorem real_prim_conductor_form {r : ℕ} (hr : 1 < r) (χ : DirichletCharacter ℂ r)
    (hprim : χ.IsPrimitive) (hquad : χ ^ 2 = 1) :
    ∃ (a r0 : ℕ), a ≤ 3 ∧ Odd r0 ∧ Squarefree r0 ∧ r = 2 ^ a * r0 := by
  have hr0_ne : r ≠ 0 := by omega
  have : NeZero r := ⟨hr0_ne⟩
  have hquad_unit : ∀ y : (ZMod r)ˣ, (χ.toUnitHom y) ^ 2 = 1 := by
    intro y
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one, MulChar.coe_toUnitHom]
    have h1 : (χ (y : ZMod r)) ^ 2 = (χ ^ 2) (y : ZMod r) := by
      rw [sq, sq, MulChar.mul_apply]
    rw [h1, hquad, MulChar.one_apply y.isUnit]
  have hnot_p2 : ∀ p : ℕ, p.Prime → Odd p → ¬ (p ^ 2 ∣ r) := by
    intro p hp hodd hp2
    obtain ⟨s, hs⟩ := hp2
    have hs_pos : 1 ≤ s := 𝓀 fun hs0 => by rw [hs0, mul_zero] at hs; omega
    set u : ℕ := p * s
    have hru : r = p * u := by dsimp [u]; rw [hs, sq]; ring
    have hd : u ∣ r := ⟨p, by linarith⟩
    have hu_lt : u < r := by
      have hp2' := hp.two_le
      have hu_pos : 0 < u := Nat.mul_pos hp.pos hs_pos
      nlinarith
    have hu2 : 2 ≤ u := by have := hp.two_le; nlinarith
    have hu_sq_dvd : r ∣ u ^ 2 := ⟨s, by dsimp [u]; rw [hs, sq]; ring⟩
    have hu_sq_zero : (u : ZMod r) ^ 2 = 0 := by
      rw [← 𝕒]; exact (𝔔 (u ^ 2) r).mpr hu_sq_dvd
    have hpu_zero : (p : ZMod r) * (u : ZMod r) = 0 := by
      rw [← Nat.cast_mul, ← hru]; exact (𝔔 r r).mpr dvd_rfl
    have hfac : χ.FactorsThrough u := by
      rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
      intro x hx
      obtain ⟨t, hxt⟩ := zmod_val_eq_one_add_mul_of_ker hd hu2 x hx
      have hxp : x ^ p = 1 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, Units.val_one, hxt, zmod_one_add_nilp_pow _ _ hu_sq_zero p]
        calc 1 + (p : ZMod r) * (t : ZMod r) * (u : ZMod r)
            = 1 + (t : ZMod r) * ((p : ZMod r) * (u : ZMod r)) := by ring
          _ = 1 := by rw [hpu_zero, mul_zero, add_zero]
      have hχp : (χ.toUnitHom x) ^ p = 1 := by
        rw [← map_pow, hxp, map_one]
      obtain ⟨m, rfl⟩ := hodd
      rw [pow_succ, pow_mul, hquad_unit x, one_pow, one_mul] at hχp
      exact hχp
    have hcond_le : χ.conductor ≤ u :=
      Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ).mpr hfac)
    rw [DirichletCharacter.isPrimitive_def] at hprim
    omega
  have hnot_16 : ¬ (16 ∣ r) := by
    intro h16
    obtain ⟨s, hs⟩ := h16
    have hs_pos : 1 ≤ s := 𝓀 fun hs0 => by rw [hs0, mul_zero] at hs; omega
    set u : ℕ := 8 * s
    set v : ℕ := 4 * s
    have hd : u ∣ r := ⟨2, by dsimp [u]; omega⟩
    have hu_lt : u < r := by dsimp [u]; omega
    have hu2 : 2 ≤ u := by dsimp [u]; omega
    have hv_sq_zero : (v : ZMod r) ^ 2 = 0 := by
      rw [← 𝕒]
      exact (𝔔 (v ^ 2) r).mpr ⟨s, by dsimp [v]; rw [hs]; ring⟩
    have h2v : (2 : ZMod r) * (v : ZMod r) = (u : ZMod r) := by
      have hnat : 2 * v = u := by dsimp [u, v]; omega
      rw [← hnat]; push_cast; ring
    have hfac : χ.FactorsThrough u := by
      rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
      intro x hx
      obtain ⟨t, hxt⟩ := zmod_val_eq_one_add_mul_of_ker hd hu2 x hx
      let y : (ZMod r)ˣ :=
        { val := 1 + (t : ZMod r) * (v : ZMod r)
          inv := 1 - (t : ZMod r) * (v : ZMod r)
          val_inv := by
            calc (1 + (t : ZMod r) * (v : ZMod r)) * (1 - (t : ZMod r) * (v : ZMod r))
                = 1 - (t : ZMod r) ^ 2 * (v : ZMod r) ^ 2 := by ring
              _ = 1 := by rw [hv_sq_zero, mul_zero, sub_zero]
          inv_val := by
            calc (1 - (t : ZMod r) * (v : ZMod r)) * (1 + (t : ZMod r) * (v : ZMod r))
                = 1 - (t : ZMod r) ^ 2 * (v : ZMod r) ^ 2 := by ring
              _ = 1 := by rw [hv_sq_zero, mul_zero, sub_zero] }
      have hy2 : y ^ 2 = x := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, hxt]
        change (1 + (t : ZMod r) * (v : ZMod r)) ^ 2 = 1 + (t : ZMod r) * (u : ZMod r)
        calc (1 + (t : ZMod r) * (v : ZMod r)) ^ 2
            = 1 + (t : ZMod r) * ((2 : ZMod r) * (v : ZMod r)) + (t : ZMod r) ^ 2 * (v : ZMod r) ^ 2 := by ring
          _ = 1 + (t : ZMod r) * (u : ZMod r) := by rw [h2v, hv_sq_zero, mul_zero, add_zero]
      change χ.toUnitHom x = 1
      rw [← hy2, map_pow]
      exact hquad_unit y
    have hcond_le : χ.conductor ≤ u :=
      Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ).mpr hfac)
    rw [DirichletCharacter.isPrimitive_def] at hprim
    omega
  set a : ℕ := r.factorization 2
  set r0 : ℕ := r / 2 ^ a
  have h2a_dvd : 2 ^ a ∣ r := 𝔱 r 2
  have hr_eq : 2 ^ a * r0 = r := 𝓵 h2a_dvd
  have ha3 : a ≤ 3 := by
    by_contra h4
    have h16 : 16 ∣ r := by
      have hle : 2 ^ 4 ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
      exact (by norm_num : 16 = 2 ^ 4) ▸ hle.trans h2a_dvd
    exact hnot_16 h16
  have hr0_odd : Odd r0 := by
    rw [𝕵]
    by_contra h
    have h2 : 2 ∣ r0 := by omega
    have h2a1 : 2 ^ (a + 1) ∣ r := by
      obtain ⟨t, ht⟩ := h2; refine ⟨t, ?_⟩; rw [← hr_eq, ht, pow_succ]; ring
    have hle := (𝓯 𝔇 hr0_ne).mp h2a1
    omega
  have hr0_sq : Squarefree r0 := by
    refine 𝔉.mpr fun p hp hp2 => ?_
    have hp_odd : Odd p := by
      rcases hp.eq_two_or_odd' with rfl | hodd
      · have h2 : 2 ∣ r0 := (dvd_mul_right 2 2).trans hp2
        obtain ⟨t, ht⟩ := hr0_odd; omega
      · exact hodd
    have hp2_r : p ^ 2 ∣ r := by
      rw [sq]; exact hp2.trans ⟨2 ^ a, by linarith⟩
    exact hnot_p2 p hp hp_odd hp2_r
  exact ⟨a, r0, ha3, hr0_odd, hr0_sq, hr_eq.symm⟩
lemma log_le_64_rpow {x : ℝ} (hx : 1 ≤ x) : 𝒝 x ≤ 64 * x ^ (1 / 64 : ℝ) := by
  have hxpos : 0 < x := by linarith
  have h1 : 𝒝 (x ^ (1 / 64 : ℝ)) ≤ x ^ (1 / 64 : ℝ) - 1 := 𝓢 (𝓏 hxpos _)
  rw [𝔓 hxpos] at h1
  linarith
lemma log_le_2_sqrt {x : ℝ} (hx : 1 ≤ x) : 𝒝 x ≤ 2 * x ^ (1 / 2 : ℝ) := by
  have hxpos : 0 < x := by linarith
  have h1 : 𝒝 (x ^ (1 / 2 : ℝ)) ≤ x ^ (1 / 2 : ℝ) - 1 := 𝓢 (𝓏 hxpos _)
  rw [𝔓 hxpos] at h1
  linarith
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory ArithmeticFunction
namespace Gallagher
noncomputable def vonMangoldtSum (x : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ 𝒷 1 x, (vonMangoldt n : ℂ) * eC ((n : ℝ) * α)
noncomputable def geomArcSum (x : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ 𝒷 1 x, eC ((m : ℝ) * α)
def majorArc (q a : ℕ) (Q : ℝ) : Set ℝ :=
  {α : ℝ | distInt (α - (a : ℝ) / (q : ℝ)) ≤ 1 / ((q : ℝ) * Q)}
def majorArcs (P : ℕ) (Q : ℝ) : Set ℝ :=
  ⋃ q ∈ 𝒞 1 P, ⋃ a ∈ (𝒥 q).filter (fun a => 𝒧 a q), majorArc q a Q
lemma continuous_eC_mul (c : ℝ) : Continuous (fun α : ℝ => eC (c * α)) := by
  unfold eC
  refine č.comp ?_
  exact continuous_const.mul (𝕓.comp (continuous_const.mul continuous_id))
lemma integral_eC_Icc_zero_one (m : ℤ) :
    ∫ α in Set.Icc (0 : ℝ) 1, eC ((m : ℝ) * α) = if m = 0 then 1 else 0 := by
  rw [𝓐, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  by_cases hm : m = 0
  · subst hm
    simp [eC_zero]
  · rw [if_neg hm]
    set c : ℂ := 2 * Real.pi * 𝓆 * (m : ℂ)
    have hc : c ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := 𝕡.mpr 𝓴.ne'
      have hm_c : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Ĳ) hm_c
    have hfun : (fun α : ℝ => eC ((m : ℝ) * α)) = (fun α : ℝ => 𝓙 (c * (α : ℂ))) := by
      ext α; unfold eC; congr 1; dsimp [c]; push_cast; ring
    rw [hfun]
    have hderiv : ∀ α ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => 𝓙 (c * (t : ℂ)) / c) (𝓙 (c * (α : ℂ))) α := by
      intro α _
      have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c α := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := α)).const_mul c
      have h2 := (h1.cexp).div_const c
      simpa [mul_div_cancel_right₀ _ hc] using h2
    have hint : IntervalIntegrable (fun α : ℝ => 𝓙 (c * (α : ℂ))) volume 0 1 :=
      (č.comp (continuous_const.mul 𝕓)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hc1 : 𝓙 c = 1 := by
      have : c = (m : ℂ) * (2 * Real.pi * 𝓆) := by dsimp [c]; ring
      rw [this, 𝔵]
    simp [hc1]
lemma parseval_finset_sum (S : Finset ℕ) (c : ℕ → ℂ) :
    ∫ α in Set.Icc (0 : ℝ) 1, ‖∑ n ∈ S, c n * eC ((n : ℝ) * α)‖ ^ 2 = ∑ n ∈ S, ‖c n‖ ^ 2 := by
  have hcont_c : Continuous (fun α : ℝ => ∑ n ∈ S, c n * eC ((n : ℝ) * α)) :=
    continuous_finsetSum S fun n _ => continuous_const.mul (continuous_eC_mul (n : ℝ))
  have hreal_c : (∫ α in Set.Icc (0 : ℝ) 1, ((‖∑ n ∈ S, c n * eC ((n : ℝ) * α)‖ ^ 2 : ℝ) : ℂ)) =
      ∑ n ∈ S, ((‖c n‖ ^ 2 : ℝ) : ℂ) := by
    have hpt : ∀ α : ℝ, ((‖∑ n ∈ S, c n * eC ((n : ℝ) * α)‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ S, ∑ m ∈ S, c n * star (c m) * eC ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by
      intro α
      rw [𝖓, ← 𝕜, ← 𝖊, star_sum, 𝕻]
      refine 𝒢 rfl fun n _ => 𝒢 rfl fun m _ => ?_
      rw [star_mul', ← eC_neg]
      calc c n * eC ((n : ℝ) * α) * (star (c m) * eC (-((m : ℝ) * α)))
          = c n * star (c m) * (eC ((n : ℝ) * α) * eC (-((m : ℝ) * α))) := by ring
        _ = c n * star (c m) * eC ((n : ℝ) * α + -((m : ℝ) * α)) := by rw [eC_add]
        _ = c n * star (c m) * eC ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) := by congr 2; push_cast; ring
    simp_rw [hpt]
    have hint_pair : ∀ n ∈ S, ∀ m ∈ S,
        IntegrableOn (fun α : ℝ => c n * star (c m) * eC ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α))
          (Set.Icc 0 1) volume := fun n _ m _ =>
      (continuous_const.mul (continuous_eC_mul _)).continuousOn.integrableOn_Icc
    rw [𝕯 S (fun n hn =>
      integrable_finsetSum S fun m hm => hint_pair n hn m hm)]
    refine 𝒢 rfl fun n hn => ?_
    rw [𝕯 S (fun m hm => hint_pair n hn m hm)]
    have hterm : ∀ m ∈ S,
        ∫ α in Set.Icc (0 : ℝ) 1, c n * star (c m) * eC ((((n : ℤ) - (m : ℤ) : ℤ) : ℝ) * α) =
          if m = n then ((‖c n‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro m _
      rw [MeasureTheory.integral_const_mul, integral_eC_Icc_zero_one ((n : ℤ) - (m : ℤ))]
      by_cases hmn : m = n
      · subst hmn
        simp [𝖓, 𝕜]
      · have hne : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
        simp [hne, hmn]
    rw [𝒢 rfl hterm, 𝕼 S n, if_pos hn]
  have hint_c : IntegrableOn (fun α : ℝ => ((‖∑ n ∈ S, c n * eC ((n : ℝ) * α)‖ ^ 2 : ℝ) : ℂ))
      (Set.Icc (0 : ℝ) 1) volume :=
    (𝕓.comp (hcont_c.norm.pow 2)).continuousOn.integrableOn_Icc
  have hre := congrArg Complex.reCLM hreal_c
  rw [← Complex.reCLM.integral_comp_comm hint_c] at hre
  simp only [Complex.reCLM_apply, 𝖅, 𝖘] at hre
  exact hre
lemma continuous_distInt : Continuous distInt := by
  refine LipschitzWith.continuous (K := 1) fun x y => ?_
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  have h1 : distInt x - distInt y ≤ |x - y| := by
    have h := distInt_sub_le x y
    have hxy : distInt (x - y) ≤ |x - y| := by
      have := distInt_le_abs_sub_int (x - y) 0; simpa using this
    linarith [show distInt x ≤ distInt y + distInt (x - y) by
      have := distInt_add_le y (x - y); simpa [add_sub_cancel] using this]
  have h2 : distInt y - distInt x ≤ |x - y| := by
    have hxy : distInt (y - x) ≤ |y - x| := by
      have := distInt_le_abs_sub_int (y - x) 0; simpa using this
    rw [abs_sub_comm] at hxy
    linarith [show distInt y ≤ distInt x + distInt (y - x) by
      have := distInt_add_le x (y - x); simpa [add_sub_cancel] using this]
  exact ⟨by linarith, h1⟩
lemma measurableSet_majorArc (q a : ℕ) (Q : ℝ) : MeasurableSet (majorArc q a Q) := by
  unfold majorArc
  exact isClosed_le (continuous_distInt.comp (continuous_id.sub continuous_const)) continuous_const
    |>.measurableSet
lemma measurableSet_majorArcs (P : ℕ) (Q : ℝ) : MeasurableSet (majorArcs P Q) := by
  unfold majorArcs
  refine 𝖖 _ fun q _ => 𝖖 _ fun a _ =>
    measurableSet_majorArc q a Q
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory Filter
namespace Gallagher
def VaughanMinorArcStmt : Prop :=
  ∃ C_vau : ℝ, 0 < C_vau ∧ ∀ (x P : ℕ) (Q : ℝ) (α : ℝ),
    16 ≤ x → 1 ≤ P → (P : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) → Q = (x : ℝ) / (P : ℝ) →
    α ∉ majorArcs P Q →
    ‖vonMangoldtSum x α‖ ≤
      C_vau * (x : ℝ) * (𝒝 (x : ℝ)) ^ 4 *
        ((P : ℝ) ^ (-(1 / 2 : ℝ)) + (x : ℝ) ^ (-(1 / 5 : ℝ)))
def MajorArcsMeanSquareStmt : Prop :=
  ∃ (C_maj c_maj θ₀ : ℝ), 0 < C_maj ∧ 0 < c_maj ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
    ∀ (k : ℕ) (θ : ℝ), 4 ≤ k → 0 < θ → θ ≤ θ₀ →
      ∀ᶠ x : ℕ in atTop,
        ∀ L : ℕ, 𝒽 k ≤ L → k ≤ 2 ^ L →
          k * 2 ^ L ≤ x / (Nat.log 2 x + 2) ^ 10 →
          𝒝 (x : ℝ) / (2 * 𝒝 2) ≤ (L : ℝ) →
          let P : ℕ := ⌊(x : ℝ) ^ θ⌋₊
          let Q : ℝ := (x : ℝ) / (P : ℝ)
          ∫ α in Set.Icc (0 : ℝ) 1 ∩ majorArcs P Q,
            ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2 ≤
            (2 + C_maj * (𝒠 (-c_maj / θ) +
              (𝒝 ((𝒽 k : ℝ) + 2) + 2) ^ 8 / (𝒽 k : ℝ) + 𝒠 (-(k : ℝ) / (8 * (𝒽 k : ℝ))) *
                (𝒝 (((𝒽 k : ℝ) ^ 2) + 2) + 2) ^ 8 +
              θ)) * (x : ℝ) * (L : ℝ) ^ (2 * k)
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
namespace Gallagher
lemma norm_Gsum_le (L : ℕ) (α : ℝ) : ‖Gsum L α‖ ≤ (L : ℝ) := by
  unfold Gsum
  calc ‖∑ ν ∈ 𝒞 1 L, eC (((2 ^ ν : ℕ) : ℝ) * α)‖
      ≤ ∑ ν ∈ 𝒞 1 L, ‖eC (((2 ^ ν : ℕ) : ℝ) * α)‖ := norm_sum_le _ _
    _ = ∑ _ν ∈ 𝒞 1 L, (1 : ℝ) := 𝒢 rfl fun _ _ => norm_eC _
    _ = (L : ℝ) := by rw [𝒿, 𝓷, show L + 1 - 1 = L by omega, nsmul_eq_mul, mul_one]
end Gallagher
end
section
open scoped BigOperators Classical ArithmeticFunction.Moebius
open Finset Nat ArithmeticFunction BoundingSieve
namespace Gallagher
noncomputable def selbergDenom (s : BoundingSieve) (z : ℕ) : ℝ :=
  ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms l
lemma selbergDenom_pos (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    0 < selbergDenom s z := by
  unfold selbergDenom
  have h1mem : 1 ∈ s.prodPrimes.divisors.filter (· ≤ z) :=
    𝒜.mpr ⟨𝒸.mpr ⟨one_dvd _, s.prodPrimes_ne_zero⟩, hz⟩
  have h1pos : 0 < s.selbergTerms 1 := s.selbergTerms_pos (one_dvd _)
  have hle : s.selbergTerms 1 ≤ ∑ l ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms l := 𝔍 (fun l hl => (s.selbergTerms_pos (𝒪 (𝒜.mp hl).1)).le) h1mem
  linarith
noncomputable def selbergW (s : BoundingSieve) (z : ℕ) (d : ℕ) : ℝ :=
  if d ∣ s.prodPrimes ∧ d ≤ z then
    ((μ d : ℝ) / (selbergDenom s z * s.nu d)) *
      ∑ m ∈ s.prodPrimes.divisors.filter (fun m => d ∣ m ∧ m ≤ z), s.selbergTerms m
  else 0
lemma selbergW_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    selbergW s z 1 = 1 := by
  unfold selbergW
  rw [if_pos ⟨one_dvd _, hz⟩, ArithmeticFunction.moebius_apply_one, Int.cast_one, s.nu_mult.map_one, mul_one]
  have hfilt : s.prodPrimes.divisors.filter (fun m => 1 ∣ m ∧ m ≤ z) =
      s.prodPrimes.divisors.filter (· ≤ z) := by
    ext m; simp
  rw [hfilt]
  exact inv_mul_cancel₀ (selbergDenom_pos s hz).ne' |> fun h => by
    rw [one_div]; exact h
lemma selbergW_eq_zero_of_not_dvd (s : BoundingSieve) (z d : ℕ) (h : ¬ (d ∣ s.prodPrimes ∧ d ≤ z)) :
    selbergW s z d = 0 := by
  unfold selbergW; rw [if_neg h]
lemma sum_nu_mul_selbergW (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) {l : ℕ} (hl : l ∣ s.prodPrimes) :
    (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergW s z d else 0) =
      if l ≤ z then ((μ l : ℝ) * s.selbergTerms l) / selbergDenom s z else 0 := by
  have hSpos : 0 < selbergDenom s z := selbergDenom_pos s hz
  have hterm : ∀ d ∈ s.prodPrimes.divisors,
      (if l ∣ d then s.nu d * selbergW s z d else 0) =
        ∑ m ∈ s.prodPrimes.divisors.filter (· ≤ z),
          if l ∣ d ∧ d ∣ m then ((μ d : ℝ) * s.selbergTerms m) / selbergDenom s z else 0 := by
    intro d hd
    have hdP : d ∣ s.prodPrimes := 𝒪 hd
    have hnu0 : s.nu d ≠ 0 := s.nu_ne_zero hdP
    by_cases hld : l ∣ d
    · rw [if_pos hld]
      by_cases hdz : d ≤ z
      · unfold selbergW
        rw [if_pos ⟨hdP, hdz⟩]
        have hfilt : s.prodPrimes.divisors.filter (fun m => d ∣ m ∧ m ≤ z) =
            (s.prodPrimes.divisors.filter (· ≤ z)).filter (fun m => d ∣ m) := by
          ext m; simp only [𝒜]; tauto
        rw [hfilt, ← mul_assoc, 𝒭, 𝓉 (s := s.prodPrimes.divisors.filter (· ≤ z))]
        refine 𝒢 rfl fun m _ => ?_
        by_cases hdm : d ∣ m
        · rw [if_pos hdm, if_pos ⟨hld, hdm⟩]
          field_simp [hSpos.ne', hnu0]
        · rw [if_neg hdm, if_neg (fun h => hdm h.2)]
      · unfold selbergW
        rw [if_neg (fun h => hdz h.2), mul_zero]
        symm
        refine 𝓄 fun m hm => ?_
        have hmz : m ≤ z := (𝒜.mp hm).2
        have hmpos : 0 < m := 𝓀 (ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero
          (𝒪 (𝒜.mp hm).1))
        rw [if_neg fun h => hdz ((𝓌 hmpos h.2).trans hmz)]
    · rw [if_neg hld]
      symm
      exact 𝓄 fun m _ => if_neg (fun h => hld h.1)
  rw [𝒢 rfl hterm, 𝓚]
  have hinner : ∀ m ∈ s.prodPrimes.divisors.filter (· ≤ z),
      (∑ d ∈ s.prodPrimes.divisors,
        if l ∣ d ∧ d ∣ m then ((μ d : ℝ) * s.selbergTerms m) / selbergDenom s z else 0) =
        if m = l then ((μ l : ℝ) * s.selbergTerms l) / selbergDenom s z else 0 := by
    intro m hm
    have hmP : m ∣ s.prodPrimes := 𝒪 (𝒜.mp hm).1
    have hm_sq : Squarefree m := s.squarefree_of_dvd_prodPrimes hmP
    have hfactor : ∀ d ∈ s.prodPrimes.divisors,
        (if l ∣ d ∧ d ∣ m then ((μ d : ℝ) * s.selbergTerms m) / selbergDenom s z else 0) =
          (if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) * (s.selbergTerms m / selbergDenom s z) := by
      intro d _; split_ifs <;> ring
    rw [𝒢 rfl hfactor, ← 𝓇]
    by_cases hlm : l ∣ m
    · obtain ⟨k, rfl⟩ := hlm
      have hcop : 𝒧 l k := (𝕬.mp hm_sq).1
      have hk0 : k ≠ 0 := fun h => s.prodPrimes_ne_zero (by rw [h, mul_zero] at hmP; exact zero_dvd_iff.mp hmP)
      have hl0 : l ≠ 0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero hl
      have hmu_sum : (∑ d ∈ s.prodPrimes.divisors, if l ∣ d ∧ d ∣ l * k then (μ d : ℝ) else 0) =
          (μ l : ℝ) * ∑ e ∈ k.divisors, (μ e : ℝ) := by
        rw [← 𝓉, 𝒭]
        symm
        refine 𝖔 (fun e => l * e) ?_ ?_ ?_ ?_
        · intro e he
          have hek : e ∣ k := 𝒪 he
          refine 𝒜.mpr ⟨𝒸.mpr ⟨(mul_dvd_mul_left l hek).trans hmP,
            s.prodPrimes_ne_zero⟩, dvd_mul_right l e, mul_dvd_mul_left l hek⟩
        · intro e1 _ e2 _ h
          exact 𝓳 (𝓀 hl0) h
        · intro d hd
          obtain ⟨_, ⟨e, rfl⟩, hdlk⟩ := 𝒜.mp (𝒳.mp hd)
          have hek : e ∣ k := (mul_dvd_mul_iff_left hl0).mp hdlk
          exact ⟨e, 𝒳.mpr (𝒸.mpr ⟨hek, hk0⟩), rfl⟩
        · intro e he
          have hek : e ∣ k := 𝒪 he
          have hcop_le : 𝒧 l e := hcop.coprime_dvd_right hek
          rw [𝕇.map_mul_of_coprime hcop_le, Int.cast_mul]
      rw [hmu_sum]
      have hzeta : (∑ e ∈ k.divisors, (μ e : ℝ)) = if k = 1 then 1 else 0 := by
        have hz_int : (∑ e ∈ k.divisors, μ e) = if k = 1 then 1 else 0 := by
          have h := congrArg (fun f : ArithmeticFunction ℤ => f k) 𝕎
          rw [ArithmeticFunction.mul_apply, 𝕪,
            Nat.sum_divisorsAntidiagonal (f := fun d e => μ d * (↑(𝕹 : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) e)] at h
          have hsum : ∑ d ∈ k.divisors, μ d * (↑(𝕹 : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) (k / d) =
              ∑ d ∈ k.divisors, μ d := by
            refine 𝒢 rfl fun d hd => ?_
            have hd_le : d ≤ k := 𝓌 (𝓀 hk0) (𝒪 hd)
            have hd_pos : 0 < d := 𝔌 (𝒪 hd) (𝓀 hk0)
            have hne0 : k / d ≠ 0 := (𝕶 hd_le hd_pos).ne'
            simp [ArithmeticFunction.zeta_apply, hne0]
          rwa [hsum] at h
        have hcast := congrArg (fun z : ℤ => (z : ℝ)) hz_int
        push_cast at hcast
        simpa [apply_ite] using hcast
      rw [hzeta]
      by_cases hk1 : k = 1
      · subst hk1; rw [mul_one, if_pos rfl, if_pos rfl]; ring
      · have hne : l * k ≠ l := by
          intro heq
          have : l * k = l * 1 := by simpa using heq
          exact hk1 (𝓳 (𝓀 hl0) this)
        rw [if_neg hk1, if_neg hne, mul_zero, zero_mul]
    · have hne : m ≠ l := fun h => hlm (h ▸ dvd_rfl)
      rw [if_neg hne]
      have hzero : (∑ d ∈ s.prodPrimes.divisors, if l ∣ d ∧ d ∣ m then (μ d : ℝ) else 0) = 0 := 𝓄 fun d _ => if_neg (fun h => hlm (h.1.trans h.2))
      rw [hzero, zero_mul]
  rw [𝒢 rfl hinner, 𝕼 (s.prodPrimes.divisors.filter (· ≤ z)) l]
  by_cases hlz : l ≤ z
  · have hmem : l ∈ s.prodPrimes.divisors.filter (· ≤ z) :=
      𝒜.mpr ⟨𝒸.mpr ⟨hl, s.prodPrimes_ne_zero⟩, hlz⟩
    rw [if_pos hmem, if_pos hlz]
  · have hnmem : l ∉ s.prodPrimes.divisors.filter (· ≤ z) := fun h => hlz (𝒜.mp h).2
    rw [if_neg hnmem, if_neg hlz]
lemma mainSum_selbergW (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.mainSum (lambdaSquared (selbergW s z)) = (selbergDenom s z)⁻¹ := by
  have hSpos : 0 < selbergDenom s z := selbergDenom_pos s hz
  rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq]
  have hterm : ∀ l ∈ s.prodPrimes.divisors,
      (s.selbergTerms l)⁻¹ * (∑ d ∈ s.prodPrimes.divisors, if l ∣ d then s.nu d * selbergW s z d else 0) ^ 2 =
        if l ≤ z then s.selbergTerms l / (selbergDenom s z) ^ 2 else 0 := by
    intro l hl
    have hlP : l ∣ s.prodPrimes := 𝒪 hl
    rw [sum_nu_mul_selbergW s hz hlP]
    by_cases hlz : l ≤ z
    · rw [if_pos hlz, if_pos hlz]
      have hsq : Squarefree l := s.squarefree_of_dvd_prodPrimes hlP
      have hmu_sq : ((μ l : ℝ)) ^ 2 = 1 := by
        have : (μ l) ^ 2 = 1 := by
          rw [𝕁 hsq, ← pow_mul, mul_comm, pow_mul]
          norm_num
        exact_mod_cast this
      have hgpos : 0 < s.selbergTerms l := s.selbergTerms_pos hlP
      rw [div_pow, mul_pow, hmu_sq, one_mul]
      field_simp [hgpos.ne', hSpos.ne']
    · rw [if_neg hlz, if_neg hlz]; simp
  rw [𝒢 rfl hterm, ← 𝓉, ← 𝔶]
  change selbergDenom s z / (selbergDenom s z) ^ 2 = (selbergDenom s z)⁻¹
  field_simp [hSpos.ne']
lemma abs_selbergW_le_one (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) (d : ℕ) :
    |selbergW s z d| ≤ 1 := by
  by_cases hd : d ∣ s.prodPrimes ∧ d ≤ z
  · obtain ⟨hdP, hdz⟩ := hd
    have hSpos : 0 < selbergDenom s z := selbergDenom_pos s hz
    have hnu_pos : 0 < s.nu d := s.nu_pos_of_dvd_prodPrimes hdP
    have hd_sq : Squarefree d := s.squarefree_of_dvd_prodPrimes hdP
    have hd0 : d ≠ 0 := hd_sq.ne_zero
    unfold selbergW
    rw [if_pos ⟨hdP, hdz⟩, abs_mul, abs_div, abs_of_pos (mul_pos hSpos hnu_pos)]
    have hmu1 : |(μ d : ℝ)| = 1 := by
      rw [𝕁 hd_sq]
      push_cast; rw [abs_pow, abs_neg, abs_one, one_pow]
    rw [hmu1]
    set T := s.prodPrimes.divisors.filter (fun m => d ∣ m ∧ m ≤ z)
    have hT_nn : 0 ≤ ∑ m ∈ T, s.selbergTerms m := 𝒶 fun m hm => (s.selbergTerms_pos (𝒪 (𝒜.mp hm).1)).le
    rw [abs_of_nonneg hT_nn, one_div_mul_eq_div, div_le_one (mul_pos hSpos hnu_pos)]
    set E := s.prodPrimes.divisors.filter (fun e => 𝒧 d e ∧ d * e ≤ z)
    have hT_eq : ∑ m ∈ T, s.selbergTerms m = s.selbergTerms d * ∑ e ∈ E, s.selbergTerms e := by
      rw [𝒭]
      symm
      refine 𝖔 (fun e => d * e) ?_ ?_ ?_ ?_
      · intro e he
        obtain ⟨heP, hcop, hde⟩ := 𝒜.mp he
        have he_dvd := 𝒪 heP
        have hdeP : d * e ∣ s.prodPrimes := hcop.mul_dvd_of_dvd_of_dvd hdP he_dvd
        exact 𝒜.mpr ⟨𝒸.mpr ⟨hdeP, s.prodPrimes_ne_zero⟩, dvd_mul_right d e, hde⟩
      · intro e1 _ e2 _ h
        exact 𝓳 (𝓀 hd0) h
      · intro m hm
        obtain ⟨hmP, ⟨e, rfl⟩, hde⟩ := 𝒜.mp (𝒳.mp hm)
        have hdeP := 𝒪 hmP
        have hcop : 𝒧 d e := (𝕬.mp (s.squarefree_of_dvd_prodPrimes hdeP)).1
        exact ⟨e, 𝒳.mpr (𝒜.mpr
          ⟨𝒸.mpr ⟨(dvd_mul_left e d).trans hdeP, s.prodPrimes_ne_zero⟩, hcop, hde⟩), rfl⟩
      · intro e he
        have hcop := (𝒜.mp he).2.1
        exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop).symm
    have hS_ge : (s.selbergTerms d * (s.nu d)⁻¹) * (∑ e ∈ E, s.selbergTerms e) ≤ selbergDenom s z := by
      have hdiv_d : (∑ a ∈ d.divisors, s.selbergTerms a) = s.selbergTerms d * (s.nu d)⁻¹ := by
        have h := s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP
        rw [← 𝓉, Nat.divisors_filter_dvd_of_dvd s.prodPrimes_ne_zero hdP] at h
        exact h
      rw [← hdiv_d, 𝕻, ← 𝕴]
      have hmaps : ∀ p ∈ d.divisors ×ˢ E, p.1 * p.2 ∈ s.prodPrimes.divisors.filter (· ≤ z) := by
        intro p hp
        obtain ⟨ha, he⟩ := 𝓶.mp hp
        have had : p.1 ∣ d := 𝒪 ha
        obtain ⟨heP, hcop, hde⟩ := 𝒜.mp he
        have hcop_ae : 𝒧 p.1 p.2 := hcop.coprime_dvd_left had
        have haeP : p.1 * p.2 ∣ s.prodPrimes := hcop_ae.mul_dvd_of_dvd_of_dvd (had.trans hdP) (𝒪 heP)
        have ha_le : p.1 ≤ d := 𝓌 (𝓀 hd0) had
        exact 𝒜.mpr ⟨𝒸.mpr ⟨haeP, s.prodPrimes_ne_zero⟩,
          (𝔁 p.2 ha_le).trans hde⟩
      have hinj : 𝔪 (fun p : ℕ × ℕ => p.1 * p.2) ↑(d.divisors ×ˢ E) := by
        intro p1 hp1 p2 hp2 heq
        dsimp only at heq
        obtain ⟨ha1, he1⟩ := 𝓶.mp (𝒳.mp hp1)
        obtain ⟨ha2, he2⟩ := 𝓶.mp (𝒳.mp hp2)
        have hd1 : p1.1 ∣ d := 𝒪 ha1
        have hd2 : p2.1 ∣ d := 𝒪 ha2
        have hcop1 : 𝒧 d p1.2 := (𝒜.mp he1).2.1
        have hcop2 : 𝒧 d p2.2 := (𝒜.mp he2).2.1
        have h1dvd2 : p1.1 ∣ p2.1 := (hcop2.coprime_dvd_left hd1).dvd_of_dvd_mul_right ⟨p1.2, heq.symm⟩
        have h2dvd1 : p2.1 ∣ p1.1 := (hcop1.coprime_dvd_left hd2).dvd_of_dvd_mul_right ⟨p2.2, heq⟩
        have ha_eq : p1.1 = p2.1 := Nat.dvd_antisymm h1dvd2 h2dvd1
        have ha_pos : 0 < p1.1 := 𝔌 hd1 (𝓀 hd0)
        rw [ha_eq] at heq
        exact Prod.ext ha_eq (𝓳 (ha_eq ▸ ha_pos) heq)
      have hrew : ∑ p ∈ d.divisors ×ˢ E, s.selbergTerms p.1 * s.selbergTerms p.2 =
          ∑ m ∈ (d.divisors ×ˢ E).image (fun p : ℕ × ℕ => p.1 * p.2), s.selbergTerms m := by
        rw [𝓛 (f := fun m => s.selbergTerms m) hinj]
        refine 𝒢 rfl fun p hp => ?_
        obtain ⟨ha, he⟩ := 𝓶.mp hp
        have hcop_ae : 𝒧 p.1 p.2 := (𝒜.mp he).2.1.coprime_dvd_left (𝒪 ha)
        exact (s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop_ae).symm
      rw [hrew]
      exact 𝒣 (𝓮.mpr hmaps) fun m hm _ =>
        (s.selbergTerms_pos (𝒪 (𝒜.mp hm).1)).le
    rw [hT_eq]
    have hmul := mul_le_mul_of_nonneg_right hS_ge hnu_pos.le
    calc s.selbergTerms d * ∑ e ∈ E, s.selbergTerms e
        = (s.selbergTerms d * (s.nu d)⁻¹) * (∑ e ∈ E, s.selbergTerms e) * s.nu d := by
          field_simp [hnu_pos.ne']
      _ ≤ selbergDenom s z * s.nu d := hmul
  · rw [selbergW_eq_zero_of_not_dvd s z d hd, abs_zero]; norm_num
theorem siftedSum_le_selberg (s : BoundingSieve) {z : ℕ} (hz : 1 ≤ z) :
    s.siftedSum ≤
      s.totalMass / selbergDenom s z +
        ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
          ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z), |s.rem (Nat.lcm d1 d2)| := by
  have hmain := s.siftedSum_le_mainSum_errSum_of_upperMoebius (lambdaSquared (selbergW s z))
    (upperMoebius_lambdaSquared (selbergW s z) (selbergW_one s hz))
  rw [mainSum_selbergW s hz, ← div_eq_mul_inv] at hmain
  refine hmain.trans (add_le_add le_rfl ?_)
  unfold BoundingSieve.errSum
  set D := s.prodPrimes.divisors.filter (· ≤ z)
  have herr_each : ∀ d ∈ s.prodPrimes.divisors,
      |lambdaSquared (selbergW s z) d| * |s.rem d| ≤
        ∑ d1 ∈ D, ∑ d2 ∈ D, if d = Nat.lcm d1 d2 then |s.rem (Nat.lcm d1 d2)| else 0 := by
    intro d hd
    have hdP := 𝒪 hd
    unfold lambdaSquared
    have h1 : |∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
          if d = Nat.lcm d1 d2 then selbergW s z d1 * selbergW s z d2 else 0| ≤
        ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
          if d = Nat.lcm d1 d2 then |selbergW s z d1 * selbergW s z d2| else 0 := by
      calc _ ≤ ∑ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors,
              if d = Nat.lcm d1 d2 then selbergW s z d1 * selbergW s z d2 else 0| := Ą _ _
        _ ≤ ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
              |if d = Nat.lcm d1 d2 then selbergW s z d1 * selbergW s z d2 else 0| := 𝒩 fun _ _ => Ą _ _
        _ = _ := 𝒢 rfl fun _ _ => 𝒢 rfl fun _ _ => by split_ifs <;> simp
    have h2 : ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors,
          (if d = Nat.lcm d1 d2 then |selbergW s z d1 * selbergW s z d2| else 0) ≤
        ∑ d1 ∈ D, ∑ d2 ∈ D, if d = Nat.lcm d1 d2 then (1 : ℝ) else 0 := by
      have hsub : d.divisors ⊆ s.prodPrimes.divisors :=
        Nat.divisors_subset_of_dvd s.prodPrimes_ne_zero hdP
      calc _ ≤ ∑ d1 ∈ s.prodPrimes.divisors, ∑ d2 ∈ s.prodPrimes.divisors,
            if d = Nat.lcm d1 d2 then |selbergW s z d1 * selbergW s z d2| else 0 := 𝒣 hsub (fun _ _ _ => 𝒶 fun _ _ => by positivity)
          |>.trans (𝒩 fun _ _ => 𝒣 hsub fun _ _ _ => by positivity)
        _ = ∑ d1 ∈ D, ∑ d2 ∈ D,
            if d = Nat.lcm d1 d2 then |selbergW s z d1 * selbergW s z d2| else 0 := by
          have hzero1 : ∀ d1 ∈ s.prodPrimes.divisors, d1 ∉ D →
              (∑ d2 ∈ s.prodPrimes.divisors,
                if d = Nat.lcm d1 d2 then |selbergW s z d1 * selbergW s z d2| else 0) = 0 := by
            intro d1 hd1 hnd1
            have hnot : ¬ (d1 ∣ s.prodPrimes ∧ d1 ≤ z) := fun h =>
              hnd1 (𝒜.mpr ⟨hd1, h.2⟩)
            refine 𝓄 fun d2 _ => ?_
            rw [selbergW_eq_zero_of_not_dvd s z d1 hnot, zero_mul, abs_zero, ite_self]
          rw [← Ľ (𝔎 _ _) hzero1]
          refine 𝒢 rfl fun d1 _ => ?_
          have hzero2 : ∀ d2 ∈ s.prodPrimes.divisors, d2 ∉ D →
              (if d = Nat.lcm d1 d2 then |selbergW s z d1 * selbergW s z d2| else 0) = 0 := by
            intro d2 hd2 hnd2
            have hnot : ¬ (d2 ∣ s.prodPrimes ∧ d2 ≤ z) := fun h =>
              hnd2 (𝒜.mpr ⟨hd2, h.2⟩)
            rw [selbergW_eq_zero_of_not_dvd s z d2 hnot, mul_zero, abs_zero, ite_self]
          exact (Ľ (𝔎 _ _) hzero2).symm
        _ ≤ ∑ d1 ∈ D, ∑ d2 ∈ D, if d = Nat.lcm d1 d2 then (1 : ℝ) else 0 := by
          refine 𝒩 fun d1 _ => 𝒩 fun d2 _ => ?_
          split_ifs
          · rw [abs_mul]
            exact mul_le_one₀ (abs_selbergW_le_one s hz d1) (abs_nonneg _) (abs_selbergW_le_one s hz d2)
          · exact le_rfl
    calc |lambdaSquared (selbergW s z) d| * |s.rem d|
        ≤ (∑ d1 ∈ D, ∑ d2 ∈ D, if d = Nat.lcm d1 d2 then (1 : ℝ) else 0) * |s.rem d| :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (abs_nonneg _)
      _ = ∑ d1 ∈ D, ∑ d2 ∈ D, if d = Nat.lcm d1 d2 then |s.rem (Nat.lcm d1 d2)| else 0 := by
          rw [𝓇]
          refine 𝒢 rfl fun d1 _ => ?_
          rw [𝓇]
          refine 𝒢 rfl fun d2 _ => ?_
          split_ifs with h
          · rw [← h, one_mul]
          · simp
  calc ∑ d ∈ s.prodPrimes.divisors, |lambdaSquared (selbergW s z) d| * |s.rem d|
      ≤ ∑ d ∈ s.prodPrimes.divisors, ∑ d1 ∈ D, ∑ d2 ∈ D,
          if d = Nat.lcm d1 d2 then |s.rem (Nat.lcm d1 d2)| else 0 := 𝒩 herr_each
    _ = ∑ d1 ∈ D, ∑ d2 ∈ D, ∑ d ∈ s.prodPrimes.divisors,
          if d = Nat.lcm d1 d2 then |s.rem (Nat.lcm d1 d2)| else 0 := by
        rw [𝓚]
        refine 𝒢 rfl fun d1 _ => 𝓚
    _ = ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (Nat.lcm d1 d2)| := by
        refine 𝒢 rfl fun d1 hd1 => 𝒢 rfl fun d2 hd2 => ?_
        have hlcmP : Nat.lcm d1 d2 ∈ s.prodPrimes.divisors :=
          𝒸.mpr ⟨Ķ (𝒪 (𝒜.mp hd1).1)
            (𝒪 (𝒜.mp hd2).1), s.prodPrimes_ne_zero⟩
        rw [𝕼 s.prodPrimes.divisors (Nat.lcm d1 d2), if_pos hlcmP]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Nat Real
namespace Gallagher
lemma prime_dvd_finset_prod {ι : Type*} {s : Finset ι} {f : ι → ℕ} {q : ℕ} (hq : q.Prime)
    (hdvd : q ∣ ∏ i ∈ s, f i) : ∃ i ∈ s, q ∣ f i := by
  induction s using 𝓲 with
  | empty => simp only [𝖇] at hdvd; exact absurd hdvd hq.not_dvd_one
  | @insert a s has ih =>
    rw [𝓗 has] at hdvd
    rcases hq.dvd_mul.mp hdvd with ha | hs
    · exact ⟨a, 𝓖 a s, ha⟩
    · obtain ⟨i, hi, hqi⟩ := ih hs
      exact ⟨i, 𝓘 hi, hqi⟩
lemma sum_inv_ge_log_succ (m : ℕ) :
    𝒝 ((m : ℝ) + 1) ≤ ∑ n ∈ 𝒞 1 m, (1 : ℝ) / (n : ℝ) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [𝔘 (by omega : 1 ≤ m + 1)]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hstep : 𝒝 ((m : ℝ) + 2) - 𝒝 ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
      have hdiv : ((m : ℝ) + 2) / ((m : ℝ) + 1) = 1 + 1 / ((m : ℝ) + 1) := by
        field_simp [hm1.ne']; ring
      rw [← Real.log_div (by positivity) hm1.ne', hdiv]
      have h := 𝓢 (by positivity : (0 : ℝ) < 1 + 1 / ((m : ℝ) + 1))
      linarith only [h]
    push_cast
    rw [show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
    linarith only [ih, hstep]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex Nat
namespace Gallagher
noncomputable abbrev vExp (x : ℝ) : ℂ := 𝓙 (2 * Real.pi * 𝓆 * (x : ℂ))
noncomputable abbrev vDist (x : ℝ) : ℝ := |x - (round x : ℝ)|
noncomputable def expMin (M β : ℝ) : ℝ :=
  if vDist β = 0 then M else min M (1 / (2 * vDist β))
lemma expMin_le_inv {M β c : ℝ} (hc : 0 < c) (hβ : c ≤ vDist β) :
    expMin M β ≤ 1 / (2 * c) := by
  have hne : vDist β ≠ 0 := by linarith only [hc, hβ]
  unfold expMin
  rw [if_neg hne]
  exact (min_le_right _ _).trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hβ]))
lemma norm_vExp (x : ℝ) : ‖vExp x‖ = 1 := by
  unfold vExp
  have h : (2 * Real.pi * 𝓆 * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * 𝓆 := by
    push_cast; ring
  rw [h, 𝕃]
lemma vExp_add (x y : ℝ) : vExp (x + y) = vExp x * vExp y := by
  unfold vExp; rw [← 𝕆]; congr 1; push_cast; ring
lemma vExp_int (k : ℤ) : vExp (k : ℝ) = 1 := by
  unfold vExp
  have h : (2 * Real.pi * 𝓆 * ((k : ℝ) : ℂ)) = (k : ℂ) * (2 * Real.pi * 𝓆) := by
    push_cast; ring
  rw [h, 𝔵]
lemma four_mul_vDist_le_norm_vExp_sub_one (β : ℝ) :
    4 * vDist β ≤ ‖vExp β - 1‖ := by
  set u : ℝ := β - (round β : ℝ)
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round β
  have hvexp_eq : vExp β = vExp u := by
    have hβ : β = u + (round β : ℝ) := by dsimp [u]; ring
    rw [hβ, vExp_add, vExp_int, mul_one]
  rw [hvexp_eq]
  have hfac : vExp u - 1 = 𝓙 ((Real.pi * u : ℝ) * 𝓆) *
        ((2 * 𝕢 (Real.pi * u) : ℝ) * 𝓆) := by
    set θ : ℂ := ((Real.pi * u : ℝ) : ℂ)
    have hθ : vExp u = 𝓙 (θ * 𝓆) * 𝓙 (θ * 𝓆) := by
      unfold vExp; rw [← 𝕆]; congr 1; simp only [θ]; push_cast; ring
    have hinv : 𝓙 (θ * 𝓆) * 𝓙 (-θ * 𝓆) = 1 := by
      rw [← 𝕆, show θ * 𝓆 + -θ * 𝓆 = 0 by ring, Ŀ]
    have e1 := ı θ
    have e2 := ı (-θ)
    rw [Complex.cos_neg, Complex.sin_neg] at e2
    have hs : (((2 * 𝕢 (Real.pi * u)) : ℝ) : ℂ) = 2 * Complex.sin θ := by
      simp only [θ]; push_cast; ring
    rw [hθ, hs]
    linear_combination hinv + 𝓙 (θ * 𝓆) * e1 - 𝓙 (θ * 𝓆) * e2
  rw [hfac, norm_mul, 𝕃, one_mul, norm_mul, Complex.norm_I, mul_one, 𝓱, 𝓜, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hθ_nn : 0 ≤ Real.pi * |u| := mul_nonneg 𝓴.le (abs_nonneg _)
  have hθ_le : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith only [hu_le, 𝓴]
  have hsin_eq : |𝕢 (Real.pi * u)| = 𝕢 (Real.pi * |u|) := by
    have hsin_nn : 0 ≤ 𝕢 (Real.pi * |u|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hθ_nn (by linarith only [hθ_le, 𝓴])
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0] at hsin_nn ⊢
      exact abs_of_nonneg hsin_nn
    · rw [abs_of_neg hu0, mul_neg, Real.sin_neg] at hsin_nn ⊢
      rw [← abs_neg, abs_of_nonneg hsin_nn]
  rw [hsin_eq]
  have hjordan := Real.mul_le_sin hθ_nn hθ_le
  have hsimp : 2 * (2 / Real.pi * (Real.pi * |u|)) = 4 * |u| := by
    field_simp [𝓴.ne']; ring
  linarith only [hjordan, hsimp]
lemma norm_sum_Icc_vExp_le (a b : ℕ) (β : ℝ) :
    ‖∑ m ∈ 𝒞 a b, vExp ((m : ℝ) * β)‖ ≤ expMin (((b + 1 - a : ℕ) : ℝ)) β := by
  have htriv : ‖∑ m ∈ 𝒞 a b, vExp ((m : ℝ) * β)‖ ≤ ((b + 1 - a : ℕ) : ℝ) := by
    calc ‖∑ m ∈ 𝒞 a b, vExp ((m : ℝ) * β)‖
        ≤ ∑ m ∈ 𝒞 a b, ‖vExp ((m : ℝ) * β)‖ := norm_sum_le _ _
      _ = ∑ _m ∈ 𝒞 a b, (1 : ℝ) := 𝒢 rfl fun _ _ => norm_vExp _
      _ = ((b + 1 - a : ℕ) : ℝ) := by rw [𝒿, 𝓷, nsmul_eq_mul, mul_one]
  unfold expMin
  split_ifs with h0
  · exact htriv
  · refine le_min htriv ?_
    clear htriv
    have hd_pos : 0 < vDist β := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    by_cases hab : a ≤ b
    · have htelesc : (vExp β - 1) * ∑ m ∈ 𝒞 a b, vExp ((m : ℝ) * β) =
          vExp (((b + 1 : ℕ) : ℝ) * β) - vExp ((a : ℝ) * β) := by
        induction b, hab using Nat.le_induction with
        | base =>
          simp only [Finset.Icc_self, 𝕄]
          rw [sub_mul, one_mul, ← vExp_add]
          congr 2; push_cast; ring
        | succ k hak ih =>
          rw [𝔘 (by omega : a ≤ k + 1), mul_add, ih]
          have hstep : (vExp β - 1) * vExp (((k + 1 : ℕ) : ℝ) * β) =
              vExp (((k + 1 + 1 : ℕ) : ℝ) * β) - vExp (((k + 1 : ℕ) : ℝ) * β) := by
            rw [sub_mul, one_mul, ← vExp_add]
            congr 2; push_cast; ring
          rw [hstep]; ring
      have hnorm_rhs : ‖(vExp β - 1) * ∑ m ∈ 𝒞 a b, vExp ((m : ℝ) * β)‖ ≤ 2 := by
        rw [htelesc]
        calc ‖vExp (((b + 1 : ℕ) : ℝ) * β) - vExp ((a : ℝ) * β)‖
            ≤ ‖vExp (((b + 1 : ℕ) : ℝ) * β)‖ + ‖vExp ((a : ℝ) * β)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_vExp, norm_vExp]; norm_num
      rw [norm_mul] at hnorm_rhs
      have h4 := four_mul_vDist_le_norm_vExp_sub_one β
      have hmul : (4 * vDist β) * ‖∑ m ∈ 𝒞 a b, vExp ((m : ℝ) * β)‖ ≤ 2 :=
        (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans hnorm_rhs
      rw [le_div_iff₀ (by positivity)]
      linarith only [hmul]
    · have hemp : 𝒞 a b = ∅ := ĩ hab
      rw [hemp, ł, norm_zero]
      positivity
end Gallagher
end
section
open Finset
open scoped BigOperators
namespace Gallagher
lemma log_nat_nonneg (n : ℕ) : 0 ≤ 𝒝 (n : ℝ) := 𝓡 n
end Gallagher
end
section
open Finset
open scoped BigOperators
namespace Gallagher
lemma log_two_ge_half : (1 / 2 : ℝ) ≤ 𝒝 2 := by
  have h1 : (1 / 2 : ℝ) ≤ 𝒠 (-(1 / 2)) := by
    have := 𝓎 (-(1 / 2) : ℝ); linarith only [this]
  have h2 : 𝒝 (1 / 2) ≤ -(1 / 2) := (𝔿 (by norm_num)).mpr h1
  have h3 : 𝒝 (1 / 2) = -𝒝 2 := by rw [one_div, Real.log_inv]
  linarith only [h2, h3]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory Filter
namespace Gallagher
noncomputable def majorMain (x P : ℕ) (Q : ℝ) (α : ℝ) : ℂ :=
  ∑ q ∈ 𝒞 1 P, ∑ a ∈ (𝒥 q).filter (fun a => 𝒧 a q),
    (majorArc q a Q).indicator
      (fun β => ((((𝒬 q : ℤ) : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
        geomArcSum x (β - (a : ℝ) / (q : ℝ))) α
noncomputable def kErr (k : ℕ) : ℝ :=
  (𝒝 ((𝒽 k : ℝ) + 2) + 2) ^ 8 / (𝒽 k : ℝ) + 𝒠 (-(k : ℝ) / (8 * (𝒽 k : ℝ))) *
      (𝒝 (((𝒽 k : ℝ) ^ 2) + 2) + 2) ^ 8
def MajorMainTermStmt : Prop :=
  ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ (k : ℕ) (θ : ℝ), 4 ≤ k → 0 < θ → θ ≤ 1 / 100 →
      ∀ᶠ x : ℕ in atTop,
        ∀ L : ℕ, 𝒽 k ≤ L → k ≤ 2 ^ L →
          k * 2 ^ L ≤ x / (Nat.log 2 x + 2) ^ 10 →
          𝒝 (x : ℝ) / (2 * 𝒝 2) ≤ (L : ℝ) →
          let P : ℕ := ⌊(x : ℝ) ^ θ⌋₊
          let Q : ℝ := (x : ℝ) / (P : ℝ)
          ∫ α in Set.Icc (0 : ℝ) 1 ∩ majorArcs P Q,
            ‖majorMain x P Q α * (Gsum L α) ^ k‖ ^ 2 ≤
            (2 + C₁ * (kErr k + θ)) * (x : ℝ) * (L : ℝ) ^ (2 * k)
def MajorErrorStmt : Prop :=
  ∃ (C₂ c θ₀ : ℝ), 0 < C₂ ∧ 0 < c ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
    ∀ (k : ℕ) (θ : ℝ), 4 ≤ k → 0 < θ → θ ≤ θ₀ →
      ∀ᶠ x : ℕ in atTop,
        ∀ L : ℕ, 𝒽 k ≤ L → k ≤ 2 ^ L →
          k * 2 ^ L ≤ x / (Nat.log 2 x + 2) ^ 10 →
          𝒝 (x : ℝ) / (2 * 𝒝 2) ≤ (L : ℝ) →
          let P : ℕ := ⌊(x : ℝ) ^ θ⌋₊
          let Q : ℝ := (x : ℝ) / (P : ℝ)
          ∫ α in Set.Icc (0 : ℝ) 1 ∩ majorArcs P Q,
            ‖(vonMangoldtSum x α - majorMain x P Q α) * (Gsum L α) ^ k‖ ^ 2 ≤
            (C₂ * (𝒠 (-c / θ) + θ)) ^ 2 * (x : ℝ) * (L : ℝ) ^ (2 * k)
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory Filter
namespace Gallagher
lemma norm_add_sq_le_weighted (a b : ℂ) {l : ℝ} (hl : 0 < l) :
    ‖a + b‖ ^ 2 ≤ (1 + l) * ‖a‖ ^ 2 + (1 + 1 / l) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
  have h2 : (‖a‖ + ‖b‖) ^ 2 ≤ (1 + l) * ‖a‖ ^ 2 + (1 + 1 / l) * ‖b‖ ^ 2 := by
    have key : 0 ≤ (l * ‖a‖ - ‖b‖) ^ 2 / l := div_nonneg (sq_nonneg _) hl.le
    have e : (1 + l) * ‖a‖ ^ 2 + (1 + 1 / l) * ‖b‖ ^ 2 - (‖a‖ + ‖b‖) ^ 2 =
        (l * ‖a‖ - ‖b‖) ^ 2 / l := by field_simp; ring
    linarith only [key, e]
  exact h1.trans h2
lemma continuous_geomArcSum (x : ℕ) : Continuous (fun β : ℝ => geomArcSum x β) := by
  unfold geomArcSum
  exact continuous_finsetSum _ (fun m _ => continuous_eC_mul (m : ℝ))
lemma continuous_vonMangoldtSum (x : ℕ) : Continuous (fun α : ℝ => vonMangoldtSum x α) := by
  unfold vonMangoldtSum
  exact continuous_finsetSum _ (fun n _ => continuous_const.mul (continuous_eC_mul (n : ℝ)))
lemma continuous_Gsum (L : ℕ) : Continuous (fun α : ℝ => Gsum L α) := by
  unfold Gsum
  exact continuous_finsetSum _ (fun ν _ => continuous_eC_mul _)
lemma measurable_majorMain (x P : ℕ) (Q : ℝ) : Measurable (majorMain x P Q) := by
  unfold majorMain
  refine ė _ (fun q _ => ė _ (fun a _ => ?_))
  refine Measurable.indicator ?_ (measurableSet_majorArc q a Q)
  exact (continuous_const.mul ((continuous_geomArcSum x).comp
    (continuous_id.sub continuous_const))).measurable
lemma norm_geomArcSum_le (x : ℕ) (β : ℝ) : ‖geomArcSum x β‖ ≤ (x : ℝ) := by
  unfold geomArcSum
  calc ‖∑ m ∈ 𝒷 1 x, eC ((m : ℝ) * β)‖ ≤ ∑ m ∈ 𝒷 1 x, ‖eC ((m : ℝ) * β)‖ :=
        norm_sum_le _ _
    _ = ((𝒷 1 x).card : ℝ) := by simp [norm_eC]
    _ ≤ (x : ℝ) := by rw [Ħ]; exact_mod_cast 𝖈 x 1
lemma norm_vonMangoldtSum_le (x : ℕ) (α : ℝ) : ‖vonMangoldtSum x α‖ ≤ (x : ℝ) * 𝒝 (x : ℝ) := by
  unfold vonMangoldtSum
  calc ‖∑ n ∈ 𝒷 1 x, (𝒦 n : ℂ) * eC ((n : ℝ) * α)‖
      ≤ ∑ n ∈ 𝒷 1 x, ‖(𝒦 n : ℂ) * eC ((n : ℝ) * α)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _n ∈ 𝒷 1 x, 𝒝 (x : ℝ) := by
        refine 𝒩 fun n hn => ?_
        rw [norm_mul, norm_eC, mul_one, 𝓱, 𝓜,
          abs_of_nonneg 𝒺]
        have hn' := 𝓪.mp hn
        refine ArithmeticFunction.vonMangoldt_le_log.trans
          (𝒯 (by exact_mod_cast hn'.1) (by exact_mod_cast hn'.2.le))
    _ = ((𝒷 1 x).card : ℝ) * 𝒝 (x : ℝ) := by rw [𝒿, nsmul_eq_mul]
    _ ≤ (x : ℝ) * 𝒝 (x : ℝ) := by
        have hlog : 0 ≤ 𝒝 (x : ℝ) := 𝓡 x
        apply mul_le_mul_of_nonneg_right _ hlog
        rw [Ħ]; exact_mod_cast 𝖈 x 1
lemma norm_majorMain_le (x P : ℕ) (Q : ℝ) (α : ℝ) :
    ‖majorMain x P Q α‖ ≤ (P : ℝ) ^ 2 * (x : ℝ) := by
  unfold majorMain
  have hterm : ∀ q ∈ 𝒞 1 P, ∀ a : ℕ,
      ‖(majorArc q a Q).indicator
        (fun β => ((((𝒬 q : ℤ) : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
          geomArcSum x (β - (a : ℝ) / (q : ℝ))) α‖ ≤ (x : ℝ) := by
    intro q hq a
    by_cases hα : α ∈ majorArc q a Q
    · rw [𝓋 hα, norm_mul, 𝓱, 𝓜]
      have hq1 : 1 ≤ q := (𝒨.mp hq).1
      have hφ : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast 𝓫.mpr hq1
      have hμ0 : |((𝒬 q : ℤ) : ℝ)| ≤ 1 := by
        rw [← ħ]; exact_mod_cast 𝕔
      have hφpos : (0 : ℝ) < (q.totient : ℝ) := by linarith only [hφ]
      have hμ : |(((𝒬 q : ℤ) : ℝ) / (q.totient : ℝ))| ≤ 1 := by
        rw [abs_div, abs_of_pos hφpos, div_le_one hφpos]
        exact hμ0.trans hφ
      calc _ ≤ 1 * (x : ℝ) := mul_le_mul hμ (norm_geomArcSum_le x _) (norm_nonneg _) zero_le_one
        _ = (x : ℝ) := one_mul _
    · rw [𝓃 hα, norm_zero]; positivity
  calc _ ≤ ∑ q ∈ 𝒞 1 P, ∑ a ∈ (𝒥 q).filter (fun a => 𝒧 a q),
        ‖(majorArc q a Q).indicator
          (fun β => ((((𝒬 q : ℤ) : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
            geomArcSum x (β - (a : ℝ) / (q : ℝ))) α‖ :=
        (norm_sum_le _ _).trans (𝒩 fun q _ => norm_sum_le _ _)
    _ ≤ ∑ _q ∈ 𝒞 1 P, (P : ℝ) * (x : ℝ) := by
        refine 𝒩 fun q hq => ?_
        calc _ ≤ ∑ _a ∈ (𝒥 q).filter (fun a => 𝒧 a q), (x : ℝ) := 𝒩 fun a _ => hterm q hq a
          _ = (((𝒥 q).filter (fun a => 𝒧 a q)).card : ℝ) * (x : ℝ) := by
              rw [𝒿, nsmul_eq_mul]
          _ ≤ (P : ℝ) * (x : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ (𝒰 x)
              have h1 := Finset.card_filter_le (𝒥 q) (fun a => 𝒧 a q)
              rw [𝔸] at h1
              exact_mod_cast h1.trans (𝒨.mp hq).2
    _ = (P : ℝ) ^ 2 * (x : ℝ) := by rw [𝒿, 𝓷, ņ, nsmul_eq_mul]; ring
lemma integrableOn_of_bound_subset {f : ℝ → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ α, |f α| ≤ B)
    {s : Set ℝ} (hs : s ⊆ Set.Icc (0 : ℝ) 1) : IntegrableOn f s volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp [Real.volume_Icc])
  have h : IntegrableOn f (Set.Icc (0 : ℝ) 1) volume :=
    Integrable.of_bound hf.aestronglyMeasurable B (ae_of_all _ fun α => by simpa using hB α)
  exact h.mono_set hs
theorem majorArcs_of_main_error (hM : MajorMainTermStmt) (hE : MajorErrorStmt) :
    MajorArcsMeanSquareStmt := by
  obtain ⟨C₁, hC₁, hmain⟩ := hM
  obtain ⟨C₂, c, θ₀, hC₂, hc, hθ₀, hθ₀le, herr⟩ := hE
  refine ⟨C₁ * (1 + 2 * C₂) + C₂ * (3 + 2 * C₂), c, θ₀, by positivity, hc, hθ₀, hθ₀le, ?_⟩
  intro k θ hk hθ hθle
  filter_upwards [hmain k θ hk hθ (hθle.trans hθ₀le), herr k θ hk hθ hθle] with x hxm hxe
  intro L h1 h2 h3 h4
  have hm := hxm L h1 h2 h3 h4
  have he := hxe L h1 h2 h3 h4
  dsimp only at hm he ⊢
  set P : ℕ := ⌊(x : ℝ) ^ θ⌋₊ with hP
  set Q : ℝ := (x : ℝ) / (P : ℝ) with hQ
  set s : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ majorArcs P Q with hs
  have hsI : s ⊆ Set.Icc (0 : ℝ) 1 := 𝔋
  have hsm : MeasurableSet s := measurableSet_Icc.inter (measurableSet_majorArcs P Q)
  set E : ℝ := 𝒠 (-c / θ) with hEdef
  have hE0 : 0 < E := 𝓊 _
  have hE1 : E ≤ 1 := by
    rw [hEdef, ĸ, neg_div]; exact neg_nonpos.mpr (div_pos hc hθ).le
  set l : ℝ := C₂ * (E + θ) with hl
  have hl0 : 0 < l := by positivity
  have hl2 : l ≤ 2 * C₂ := by
    have : E + θ ≤ 2 := by linarith only [hE1, hθle, hθ₀le]
    nlinarith only [this, hC₂]
  set f : ℝ → ℝ := fun α => ‖vonMangoldtSum x α * (Gsum L α) ^ k‖ ^ 2 with hf
  set f1 : ℝ → ℝ := fun α => ‖majorMain x P Q α * (Gsum L α) ^ k‖ ^ 2 with hf1
  set f2 : ℝ → ℝ := fun α => ‖(vonMangoldtSum x α - majorMain x P Q α) * (Gsum L α) ^ k‖ ^ 2 with hf2
  have hG : ∀ α, ‖(Gsum L α) ^ k‖ ≤ (L : ℝ) ^ k := fun α => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_Gsum_le L α) k
  have hmeasG : Measurable (fun α : ℝ => (Gsum L α) ^ k) := ((continuous_Gsum L).pow k).measurable
  have hmeasS : Measurable (fun α : ℝ => vonMangoldtSum x α) := (continuous_vonMangoldtSum x).measurable
  have hint1 : IntegrableOn f1 s volume := by
    refine integrableOn_of_bound_subset (B := ((P : ℝ) ^ 2 * (x : ℝ) * (L : ℝ) ^ k) ^ 2) ?_ ?_ hsI
    · exact (((measurable_majorMain x P Q).mul hmeasG).norm.pow_const 2)
    · intro α
      simp only [hf1]
      rw [abs_of_nonneg (sq_nonneg _), norm_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul (norm_majorMain_le x P Q α) (hG α) (norm_nonneg _) (by positivity)) 2
  have hint2 : IntegrableOn f2 s volume := by
    refine integrableOn_of_bound_subset
      (B := (((x : ℝ) * 𝒝 (x : ℝ) + (P : ℝ) ^ 2 * (x : ℝ)) * (L : ℝ) ^ k) ^ 2) ?_ ?_ hsI
    · exact (((hmeasS.sub (measurable_majorMain x P Q)).mul hmeasG).norm.pow_const 2)
    · intro α
      simp only [hf2]
      rw [abs_of_nonneg (sq_nonneg _), norm_mul]
      have hsub : ‖vonMangoldtSum x α - majorMain x P Q α‖ ≤
          (x : ℝ) * 𝒝 (x : ℝ) + (P : ℝ) ^ 2 * (x : ℝ) :=
        (norm_sub_le _ _).trans (add_le_add (norm_vonMangoldtSum_le x α) (norm_majorMain_le x P Q α))
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul hsub (hG α) (norm_nonneg _) (by
        have := 𝓡 x; positivity)) 2
  have hint : IntegrableOn f s volume := by
    refine integrableOn_of_bound_subset (B := ((x : ℝ) * 𝒝 (x : ℝ) * (L : ℝ) ^ k) ^ 2) ?_ ?_ hsI
    · exact ((hmeasS.mul hmeasG).norm.pow_const 2)
    · intro α
      simp only [hf]
      rw [abs_of_nonneg (sq_nonneg _), norm_mul]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul (norm_vonMangoldtSum_le x α) (hG α)
        (norm_nonneg _) (by have := 𝓡 x; positivity)) 2
  have hpt : ∀ α ∈ s, f α ≤ (1 + l) * f1 α + (1 + 1 / l) * f2 α := by
    intro α _
    have hsplit : vonMangoldtSum x α * (Gsum L α) ^ k =
        majorMain x P Q α * (Gsum L α) ^ k +
          (vonMangoldtSum x α - majorMain x P Q α) * (Gsum L α) ^ k := by ring
    simp only [hf, hf1, hf2]
    rw [hsplit]
    exact norm_add_sq_le_weighted _ _ hl0
  have hint12 : IntegrableOn (fun α => (1 + l) * f1 α + (1 + 1 / l) * f2 α) s volume :=
    (hint1.const_mul _).add (hint2.const_mul _)
  have hmono := setIntegral_mono_on hint hint12 hsm hpt
  rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
    integral_const_mul] at hmono
  set X : ℝ := (x : ℝ) * (L : ℝ) ^ (2 * k) with hX
  have hX0 : 0 ≤ X := by positivity
  have hm' : ∫ α in s, f1 α ≤ (2 + C₁ * (kErr k + θ)) * X := by
    have := hm; simp only [hX]; rw [← mul_assoc]; exact this
  have he' : ∫ α in s, f2 α ≤ l ^ 2 * X := by
    have := he; simp only [hX, hl]; rw [← mul_assoc]; exact this
  have hK0 : 0 ≤ kErr k := by unfold kErr; positivity
  have hcomb : (1 + l) * (∫ α in s, f1 α) + (1 + 1 / l) * (∫ α in s, f2 α) ≤
      ((1 + l) * (2 + C₁ * (kErr k + θ)) + (l ^ 2 + l)) * X := by
    have e2 : (1 + 1 / l) * (l ^ 2 * X) = (l ^ 2 + l) * X := by field_simp
    have t1 := mul_le_mul_of_nonneg_left hm' (by linarith only [hl0] : 0 ≤ 1 + l)
    have t2 := mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 1 + 1 / l)
    nlinarith only [t1, t2, e2]
  have halg : (1 + l) * (2 + C₁ * (kErr k + θ)) + (l ^ 2 + l) ≤
      2 + (C₁ * (1 + 2 * C₂) + C₂ * (3 + 2 * C₂)) * (E + kErr k + θ) := by
    have hKθ : 0 ≤ kErr k + θ := by linarith only [hK0, hθ]
    have a1 : l * (C₁ * (kErr k + θ)) ≤ 2 * C₂ * (C₁ * (kErr k + θ)) :=
      mul_le_mul_of_nonneg_right hl2 (by positivity)
    have a2 : l ^ 2 + 3 * l ≤ C₂ * (3 + 2 * C₂) * (E + θ) := by
      have : l * (l + 3) ≤ l * (2 * C₂ + 3) := mul_le_mul_of_nonneg_left (by linarith only [hl2]) hl0.le
      simp only [hl] at this ⊢; nlinarith only [this]
    have b1 : 0 ≤ C₁ * (1 + 2 * C₂) * E := by positivity
    have b2 : 0 ≤ C₂ * (3 + 2 * C₂) * kErr k := by positivity
    have eL : (1 + l) * (2 + C₁ * (kErr k + θ)) + (l ^ 2 + l) =
        2 + C₁ * (kErr k + θ) + l * (C₁ * (kErr k + θ)) + (l ^ 2 + 3 * l) := by ring
    have eR : 2 + (C₁ * (1 + 2 * C₂) + C₂ * (3 + 2 * C₂)) * (E + kErr k + θ) =
        2 + C₁ * (kErr k + θ) + 2 * C₂ * (C₁ * (kErr k + θ)) + C₂ * (3 + 2 * C₂) * (E + θ) +
          C₁ * (1 + 2 * C₂) * E + C₂ * (3 + 2 * C₂) * kErr k := by ring
    linarith only [a1, a2, b1, b2, eL, eR]
  have hfinal := hmono.trans hcomb
  have hX' : ((1 + l) * (2 + C₁ * (kErr k + θ)) + (l ^ 2 + l)) * X ≤
      (2 + (C₁ * (1 + 2 * C₂) + C₂ * (3 + 2 * C₂)) * (E + kErr k + θ)) * X :=
    mul_le_mul_of_nonneg_right halg hX0
  have hgoal := hfinal.trans hX'
  simp only [hX, kErr] at hgoal
  calc _ ≤ _ := hgoal
    _ = _ := by ring
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory Filter intervalIntegral
namespace Gallagher
lemma distInt_eq_abs_of_le_half {t : ℝ} (ht : |t| ≤ 1 / 2) : distInt t = |t| := by
  apply le_antisymm
  · simpa using distInt_le_abs_sub_int t 0
  · unfold distInt
    by_cases hm : round t = 0
    · simp [hm]
    · have h1 : (1 : ℝ) ≤ |((round t : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hm
      have h2 := abs_sub_abs_le_abs_sub ((round t : ℤ) : ℝ) t
      rw [abs_sub_comm] at h2
      linarith only [h1, h2, ht]
lemma eC_periodic_nat (m : ℕ) : 𝔡 (fun α : ℝ => eC ((m : ℝ) * α)) 1 := by
  intro α
  simp only
  rw [show (m : ℝ) * (α + 1) = (m : ℝ) * α + ((m : ℤ) : ℝ) by push_cast; ring, eC_add_int]
lemma geomArcSum_add_one (x : ℕ) (β : ℝ) : geomArcSum x (β + 1) = geomArcSum x β := by
  unfold geomArcSum
  exact 𝒢 rfl fun m _ => eC_periodic_nat m β
lemma Gsum_add_one (L : ℕ) (α : ℝ) : Gsum L (α + 1) = Gsum L α := by
  unfold Gsum
  exact 𝒢 rfl fun ν _ => eC_periodic_nat (2 ^ ν) α
lemma norm_eC_sub_one_le (t : ℝ) : ‖eC t - 1‖ ≤ 2 * Real.pi * |t| := by
  unfold eC
  have h : (2 * Real.pi * 𝓆 * (t : ℂ)) = 𝓆 * ((2 * Real.pi * t : ℝ) : ℂ) := by
    push_cast; ring
  rw [h]
  refine norm_exp_I_mul_ofReal_sub_one_le.trans (le_of_eq ?_)
  rw [𝓜, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
    abs_of_pos 𝓴]
lemma norm_Gsum_sub_le (L : ℕ) (c β : ℝ) :
    ‖Gsum L (c + β) - Gsum L c‖ ≤ 2 * Real.pi * (2 : ℝ) ^ (L + 1) * |β| := by
  unfold Gsum
  rw [← 𝔝]
  calc ‖∑ ν ∈ 𝒞 1 L, (eC (((2 ^ ν : ℕ) : ℝ) * (c + β)) - eC (((2 ^ ν : ℕ) : ℝ) * c))‖
      ≤ ∑ ν ∈ 𝒞 1 L, ‖eC (((2 ^ ν : ℕ) : ℝ) * (c + β)) - eC (((2 ^ ν : ℕ) : ℝ) * c)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ ν ∈ 𝒞 1 L, 2 * Real.pi * ((2 : ℝ) ^ ν * |β|) := by
        refine 𝒩 fun ν _ => ?_
        have e : eC (((2 ^ ν : ℕ) : ℝ) * (c + β)) - eC (((2 ^ ν : ℕ) : ℝ) * c) =
            eC (((2 ^ ν : ℕ) : ℝ) * c) * (eC (((2 ^ ν : ℕ) : ℝ) * β) - 1) := by
          rw [mul_sub, mul_one, ← eC_add]; congr 2; ring
        rw [e, norm_mul, norm_eC, one_mul]
        refine (norm_eC_sub_one_le _).trans (le_of_eq ?_)
        rw [abs_mul]; push_cast; rw [abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ν)]
    _ = 2 * Real.pi * |β| * ∑ ν ∈ 𝒞 1 L, (2 : ℝ) ^ ν := by
        rw [𝒭]; exact 𝒢 rfl fun ν _ => by ring
    _ ≤ 2 * Real.pi * |β| * (2 : ℝ) ^ (L + 1) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h : ∑ ν ∈ 𝒞 1 L, (2 : ℝ) ^ ν ≤ ∑ ν ∈ 𝒥 (L + 1), (2 : ℝ) ^ ν := 𝒣 (fun ν hν => by
            simp only [𝒨] at hν; simp only [𝒻]; omega)
            fun _ _ _ => by positivity
        have hgeom : ∑ ν ∈ 𝒥 (L + 1), (2 : ℝ) ^ ν = (2 : ℝ) ^ (L + 1) - 1 := by
          rw [geom_sum_eq (by norm_num)]; ring
        linarith only [h, hgeom]
    _ = 2 * Real.pi * (2 : ℝ) ^ (L + 1) * |β| := by ring
lemma norm_geomArcSum_le_inv {x : ℕ} {β : ℝ} (hβ0 : 0 < |β|) (hβ : |β| ≤ 1 / 2) :
    ‖geomArcSum x β‖ ≤ 1 / (2 * |β|) := by
  have hT : geomArcSum x β = ∑ m ∈ 𝒞 1 (x - 1), vExp ((m : ℝ) * β) := by
    unfold geomArcSum
    rcases 𝓹 x with rfl | hx
    · simp
    · have : 𝒷 1 x = 𝒞 1 (x - 1) := by
        ext n; simp only [𝓪, 𝒨]; omega
      rw [this]; rfl
  rw [hT]
  refine (norm_sum_Icc_vExp_le 1 (x - 1) β).trans ?_
  have hd : vDist β = |β| := distInt_eq_abs_of_le_half hβ
  exact expMin_le_inv hβ0 (le_of_eq hd.symm)
lemma integral_norm_geomArcSum_sq_le (x : ℕ) :
    ∫ α in (0 : ℝ)..1, ‖geomArcSum x α‖ ^ 2 ≤ (x : ℝ) := by
  have hpars := parseval_finset_sum (𝒷 1 x) (fun _ => (1 : ℂ))
  simp only [one_mul, norm_one, one_pow, 𝒿, nsmul_eq_mul, mul_one] at hpars
  rw [intervalIntegral.integral_of_le zero_le_one, ← 𝓐]
  have : (∫ α in Set.Icc (0 : ℝ) 1, ‖geomArcSum x α‖ ^ 2) =
      ∫ α in Set.Icc (0 : ℝ) 1, ‖∑ n ∈ 𝒷 1 x, eC ((n : ℝ) * α)‖ ^ 2 := rfl
  rw [this, hpars, Ħ]
  exact_mod_cast 𝖈 x 1
lemma integral_inv_sq_tail_le {x K : ℝ} (hK : 0 < K) (hKx : 2 * K ≤ x) :
    ∫ β in K / x..(1 / 2 : ℝ), 1 / (4 * β ^ 2) ≤ x / (4 * K) := by
  have hx0 : 0 < x := by linarith only [hK, hKx]
  have hKx' : K / x ≤ 1 / 2 := by rw [div_le_iff₀ hx0]; linarith only [hKx]
  have hpos : 0 < K / x := div_pos hK hx0
  have hnot : (0 : ℝ) ∉ Set.uIcc (K / x) (1 / 2) := by
    rw [Set.uIcc_of_le hKx']; intro h; linarith only [h.1, hpos]
  have hrw : ∀ β ∈ Set.uIcc (K / x) (1 / 2 : ℝ), 1 / (4 * β ^ 2) = (1 / 4) * β ^ (-2 : ℝ) := by
    intro β hβ
    rw [Set.uIcc_of_le hKx'] at hβ
    have hβ0 : 0 < β := lt_of_lt_of_le hpos hβ.1
    rw [𝖂 hβ0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, 𝓓]
    field_simp
  rw [intervalIntegral.integral_congr hrw, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inr ⟨by norm_num, hnot⟩)]
  have h1 : (1 / 2 : ℝ) ^ ((-2 : ℝ) + 1) = 2 := by
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Ń]; norm_num
  have h2 : (K / x) ^ ((-2 : ℝ) + 1) = x / K := by
    rw [show (-2 : ℝ) + 1 = -1 by norm_num, Ń, inv_div]
  rw [h1, h2]
  have : 0 < x / K := div_pos hx0 hK
  rw [show (-2 : ℝ) + 1 = -1 by norm_num]
  have e : 1 / 4 * ((2 - x / K) / (-1)) = x / (4 * K) - 1 / 2 := by field_simp; ring
  rw [e]; linarith
theorem arc_integral_le {x L k : ℕ} {c K : ℝ} (hK : 1 ≤ K) (hKx : 2 * K ≤ (x : ℝ)) :
    ∫ α in Set.Icc (0 : ℝ) 1, ‖geomArcSum x (α - c)‖ ^ 2 * ‖Gsum L α‖ ^ (2 * k) ≤
      (‖Gsum L c‖ + 2 * Real.pi * ((2 : ℝ) ^ (L + 1) * K / (x : ℝ))) ^ (2 * k) * (x : ℝ) +
        (L : ℝ) ^ (2 * k) * (x : ℝ) / (2 * K) := by
  set H : ℝ → ℝ := fun α => ‖geomArcSum x (α - c)‖ ^ 2 * ‖Gsum L α‖ ^ (2 * k) with hH
  have hx0 : (0 : ℝ) < x := by linarith only [hK, hKx]
  set r : ℝ := K / (x : ℝ) with hr
  have hr0 : 0 < r := div_pos (by linarith only [hK]) hx0
  have hr2 : r ≤ 1 / 2 := by rw [hr, div_le_iff₀ hx0]; linarith only [hKx]
  set M : ℝ := ‖Gsum L c‖ + 2 * Real.pi * ((2 : ℝ) ^ (L + 1) * K / (x : ℝ)) with hM
  have hcontT : Continuous (fun α : ℝ => geomArcSum x (α - c)) :=
    (continuous_geomArcSum x).comp (continuous_id.sub continuous_const)
  have hcontH : Continuous H := (hcontT.norm.pow 2).mul ((continuous_Gsum L).norm.pow _)
  have hperH : 𝔡 H 1 := by
    intro α
    simp only [hH]
    rw [show α + 1 - c = (α - c) + 1 by ring, geomArcSum_add_one x (α - c), Gsum_add_one L α]
  rw [𝓐, ← intervalIntegral.integral_of_le zero_le_one]
  have hshift : ∫ α in (0 : ℝ)..1, H α = ∫ α in (c - 1 / 2)..(c + 1 / 2), H α := by
    have := hperH.intervalIntegral_add_eq 0 (c - 1 / 2)
    rw [zero_add] at this; rw [this, show c - 1 / 2 + 1 = c + 1 / 2 by ring]
  rw [hshift]
  have hii : ∀ a b : ℝ, IntervalIntegrable H volume a b := fun a b => hcontH.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii _ (c - r)) (hii (c - r) _),
    ← intervalIntegral.integral_add_adjacent_intervals (hii (c - r) (c + r)) (hii (c + r) _)]
  have hLk : ∀ α, ‖Gsum L α‖ ^ (2 * k) ≤ (L : ℝ) ^ (2 * k) := fun α =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_Gsum_le L α) _
  have houter : ∀ α, r ≤ |α - c| → |α - c| ≤ 1 / 2 →
      H α ≤ (L : ℝ) ^ (2 * k) * (1 / (4 * (α - c) ^ 2)) := by
    intro α h1 h2
    have hT := norm_geomArcSum_le_inv (x := x) (lt_of_lt_of_le hr0 h1) h2
    have hT2 : ‖geomArcSum x (α - c)‖ ^ 2 ≤ 1 / (4 * (α - c) ^ 2) := by
      have := pow_le_pow_left₀ (norm_nonneg _) hT 2
      rw [div_pow, one_pow, mul_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] at this
      exact this
    calc H α = ‖geomArcSum x (α - c)‖ ^ 2 * ‖Gsum L α‖ ^ (2 * k) := rfl
      _ ≤ (1 / (4 * (α - c) ^ 2)) * (L : ℝ) ^ (2 * k) :=
          mul_le_mul hT2 (hLk α) (by positivity) (by positivity)
      _ = _ := by ring
  have htail := integral_inv_sq_tail_le (by linarith only [hK] : 0 < K) hKx
  have hright : ∫ α in (c + r)..(c + 1 / 2), H α ≤ (L : ℝ) ^ (2 * k) * ((x : ℝ) / (4 * K)) := by
    have hle : c + r ≤ c + 1 / 2 := by linarith only [hr2]
    calc ∫ α in (c + r)..(c + 1 / 2), H α
        ≤ ∫ α in (c + r)..(c + 1 / 2), (L : ℝ) ^ (2 * k) * (1 / (4 * (α - c) ^ 2)) := by
          refine intervalIntegral.integral_mono_on hle (hii _ _) ?_ fun α hα => ?_
          · refine ContinuousOn.intervalIntegrable_of_Icc hle (ContinuousOn.mul continuousOn_const ?_)
            refine ContinuousOn.div continuousOn_const (by fun_prop) fun α hα => ?_
            have : 0 < α - c := by linarith only [hα.1, hr0]
            exact mul_ne_zero (by norm_num) (pow_ne_zero 2 this.ne')
          · have h1 : r ≤ |α - c| := by rw [abs_of_nonneg (by linarith only [hα.1, hr0])]; linarith only [hα.1]
            have h2 : |α - c| ≤ 1 / 2 := by rw [abs_of_nonneg (by linarith only [hα.1, hr0])]; linarith only [hα.2]
            exact houter α h1 h2
      _ = (L : ℝ) ^ (2 * k) * ∫ β in r..(1 / 2 : ℝ), 1 / (4 * β ^ 2) := by
          rw [intervalIntegral.integral_const_mul]
          congr 1
          rw [intervalIntegral.integral_comp_sub_right (fun β => 1 / (4 * β ^ 2)) c]
          congr 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa [hr] using htail) (by positivity)
  have hleft : ∫ α in (c - 1 / 2)..(c - r), H α ≤ (L : ℝ) ^ (2 * k) * ((x : ℝ) / (4 * K)) := by
    have hle : c - 1 / 2 ≤ c - r := by linarith only [hr2]
    calc ∫ α in (c - 1 / 2)..(c - r), H α
        ≤ ∫ α in (c - 1 / 2)..(c - r), (L : ℝ) ^ (2 * k) * (1 / (4 * (α - c) ^ 2)) := by
          refine intervalIntegral.integral_mono_on hle (hii _ _) ?_ fun α hα => ?_
          · refine ContinuousOn.intervalIntegrable_of_Icc hle (ContinuousOn.mul continuousOn_const ?_)
            refine ContinuousOn.div continuousOn_const (by fun_prop) fun α hα => ?_
            have : α - c < 0 := by linarith only [hα.2, hr0]
            exact mul_ne_zero (by norm_num) (pow_ne_zero 2 this.ne)
          · have hneg : α - c < 0 := by linarith only [hα.2, hr0]
            have h1 : r ≤ |α - c| := by rw [abs_of_neg hneg]; linarith only [hα.2]
            have h2 : |α - c| ≤ 1 / 2 := by rw [abs_of_neg hneg]; linarith only [hα.1]
            exact houter α h1 h2
      _ = (L : ℝ) ^ (2 * k) * ∫ β in r..(1 / 2 : ℝ), 1 / (4 * β ^ 2) := by
          rw [intervalIntegral.integral_const_mul]
          congr 1
          have e1 := intervalIntegral.integral_comp_sub_right (fun β => 1 / (4 * β ^ 2)) c
            (a := c - 1 / 2) (b := c - r)
          rw [e1, show c - 1 / 2 - c = -(1 / 2) by ring, show c - r - c = -r by ring]
          have e2 := intervalIntegral.integral_comp_neg (fun β : ℝ => 1 / (4 * β ^ 2)) (a := r) (b := 1 / 2)
          simp only [neg_sq] at e2
          rw [← e2]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by simpa [hr] using htail) (by positivity)
  have hmid : ∫ α in (c - r)..(c + r), H α ≤ M ^ (2 * k) * (x : ℝ) := by
    have hle : c - r ≤ c + r := by linarith only [hr0]
    have hM0 : 0 ≤ M := by positivity
    calc ∫ α in (c - r)..(c + r), H α
        ≤ ∫ α in (c - r)..(c + r), ‖geomArcSum x (α - c)‖ ^ 2 * M ^ (2 * k) := by
          have hc2 : Continuous (fun α => ‖geomArcSum x (α - c)‖ ^ 2 * M ^ (2 * k)) :=
            (hcontT.norm.pow 2).mul continuous_const
          refine intervalIntegral.integral_mono_on hle (hii _ _) (hc2.intervalIntegrable _ _) fun α hα => ?_
          have hβ : |α - c| ≤ r := abs_le.mpr ⟨by linarith only [hα.1], by linarith only [hα.2]⟩
          have hG : ‖Gsum L α‖ ≤ M := by
            have h1 := norm_Gsum_sub_le L c (α - c)
            rw [show c + (α - c) = α by ring] at h1
            have h2 : ‖Gsum L α‖ ≤ ‖Gsum L c‖ + ‖Gsum L α - Gsum L c‖ := by
              have := norm_add_le (Gsum L c) (Gsum L α - Gsum L c)
              rwa [add_sub_cancel] at this
            have h3 : 2 * Real.pi * (2 : ℝ) ^ (L + 1) * |α - c| ≤
                2 * Real.pi * ((2 : ℝ) ^ (L + 1) * K / (x : ℝ)) := by
              have : 2 * Real.pi * (2 : ℝ) ^ (L + 1) * |α - c| ≤ 2 * Real.pi * (2 : ℝ) ^ (L + 1) * r :=
                mul_le_mul_of_nonneg_left hβ (by positivity)
              simp only [hr] at this; linarith only [this, show 2 * Real.pi * (2 : ℝ) ^ (L + 1) * (K / x) =
                2 * Real.pi * ((2 : ℝ) ^ (L + 1) * K / (x : ℝ)) by ring]
            simp only [hM]; linarith only [h1, h2, h3]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hG _) (by positivity)
      _ = M ^ (2 * k) * ∫ α in (c - r)..(c + r), ‖geomArcSum x (α - c)‖ ^ 2 := by
          rw [intervalIntegral.integral_mul_const]; ring
      _ ≤ M ^ (2 * k) * (x : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have hsub : ∫ α in (c - r)..(c + r), ‖geomArcSum x (α - c)‖ ^ 2 ≤
              ∫ α in (c - 1 / 2)..(c + 1 / 2), ‖geomArcSum x (α - c)‖ ^ 2 :=
            intervalIntegral.integral_mono_interval (by linarith only [hr2]) hle
              (by linarith only [hr2]) (ae_of_all _ fun α => by positivity)
              ((show Continuous (fun α => ‖geomArcSum x (α - c)‖ ^ 2) from
                hcontT.norm.pow 2).intervalIntegrable _ _)
          have hper : ∫ α in (c - 1 / 2)..(c + 1 / 2), ‖geomArcSum x (α - c)‖ ^ 2 =
              ∫ α in (0 : ℝ)..1, ‖geomArcSum x α‖ ^ 2 := by
            rw [intervalIntegral.integral_comp_sub_right (fun α => ‖geomArcSum x α‖ ^ 2) c]
            have hperT : 𝔡 (fun α => ‖geomArcSum x α‖ ^ 2) 1 := by
              intro α; simp only; rw [geomArcSum_add_one x α]
            have := hperT.intervalIntegral_add_eq (c - 1 / 2 - c) 0
            rw [zero_add] at this
            rw [show c + 1 / 2 - c = c - 1 / 2 - c + 1 by ring, this]
          linarith only [hsub, hper, integral_norm_geomArcSum_sq_le x]
  have hK0 : 0 < K := by linarith only [hK]
  have e : (L : ℝ) ^ (2 * k) * ((x : ℝ) / (4 * K)) + (L : ℝ) ^ (2 * k) * ((x : ℝ) / (4 * K)) =
      (L : ℝ) ^ (2 * k) * (x : ℝ) / (2 * K) := by field_simp; ring
  linarith only [hleft, hmid, hright, e]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex
namespace Gallagher
def unitsBelow (q : ℕ) : Finset ℕ := (𝒥 q).filter (fun a => 𝒧 a q)
noncomputable def seriesWeight (k L q : ℕ) : ℝ :=
  (((𝒬 q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2) *
    ∑ a ∈ unitsBelow q, ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k)
lemma seriesWeight_nonneg (k L q : ℕ) : 0 ≤ seriesWeight k L q := by
  unfold seriesWeight; positivity
lemma sum_comp_le_of_injOn' {s t : Finset ℕ} (φ : ℕ → ℕ) (hφ : 𝔪 φ s)
    (hmap : ∀ x ∈ s, φ x ∈ t) (g : ℕ → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s, g (φ x) ≤ ∑ x ∈ t, g x := by
  rw [← 𝓛 hφ]
  exact 𝒣 (𝓮.mpr hmap) fun _ _ _ => hg _
lemma Gsum_zero (L : ℕ) : Gsum L 0 = (L : ℂ) := by
  unfold Gsum; simp [eC_zero]
lemma seriesWeight_one (k L : ℕ) : seriesWeight k L 1 = (L : ℝ) ^ (2 * k) := by
  unfold seriesWeight unitsBelow
  have h : (𝒥 1).filter (fun a => 𝒧 a 1) = {0} := by decide
  rw [h, 𝕄]
  simp [Gsum_zero]
lemma Gsum_half (L q' a : ℕ) (hq : Odd q') :
    Gsum L ((a : ℝ) / ((2 * q' : ℕ) : ℝ)) =
      Gsum L ((((q' + 1) / 2 * a) % q' : ℕ) / (q' : ℝ)) := by
  have hq0 : 0 < q' := hq.pos
  set h : ℕ := (q' + 1) / 2 with hh
  have h2h : 2 * h = q' + 1 := by obtain ⟨t, rfl⟩ := hq; simp only [hh]; omega
  set b : ℕ := (h * a) % q' with hb
  have hdm := Nat.mod_add_div (h * a) q'
  set m : ℤ := 2 * (((h * a) / q' : ℕ) : ℤ) - (a : ℤ) with hm
  have hkey : (a : ℤ) - 2 * (b : ℤ) = (q' : ℤ) * m := by
    have h1 : ((b : ℕ) : ℤ) + (q' : ℤ) * (((h * a) / q' : ℕ) : ℤ) = (h : ℤ) * (a : ℤ) := by
      exact_mod_cast hdm
    have h2 : 2 * (h : ℤ) = (q' : ℤ) + 1 := by exact_mod_cast h2h
    simp only [hm]
    linear_combination (-2) * h1 - (a : ℤ) * h2
  unfold Gsum
  apply 𝒢 rfl
  intro ν hν
  have hν1 : 1 ≤ ν := (𝒨.mp hν).1
  have hqR : (q' : ℝ) ≠ 0 := by exact_mod_cast hq0.ne'
  have hreal : (((2 ^ ν : ℕ) : ℝ)) * ((a : ℝ) / ((2 * q' : ℕ) : ℝ)) =
      (((2 ^ ν : ℕ) : ℝ)) * ((b : ℝ) / (q' : ℝ)) + (((2 ^ (ν - 1) : ℕ) * m : ℤ) : ℝ) := by
    have hkeyR : (a : ℝ) - 2 * (b : ℝ) = (q' : ℝ) * (m : ℝ) := by exact_mod_cast hkey
    have hkeyR' : (a : ℝ) = 2 * (b : ℝ) + (q' : ℝ) * (m : ℝ) := by linarith only [hkeyR]
    have hpow : ((2 ^ ν : ℕ) : ℝ) = 2 * (2 : ℝ) ^ (ν - 1) := by
      push_cast
      rw [← pow_succ']; congr 1; omega
    rw [hpow, hkeyR']
    push_cast
    field_simp
  rw [hreal, eC_add_int]
lemma unitsBelow_half_maps {q' a : ℕ} (hq : Odd q') (ha : a ∈ unitsBelow (2 * q')) :
    ((q' + 1) / 2 * a) % q' ∈ unitsBelow q' := by
  have hq0 : 0 < q' := hq.pos
  obtain ⟨_, hcop⟩ := 𝒜.mp ha
  have hcopq : 𝒧 a q' := 𝕮 hcop
  have h2h : 2 * ((q' + 1) / 2) = q' + 1 := by obtain ⟨t, rfl⟩ := hq; omega
  have hhcop : 𝒧 ((q' + 1) / 2) q' := by
    have hc1 : 𝒧 (q' + 1) q' := by
      rw [add_comm]; exact Nat.coprime_add_self_left.mpr (Nat.coprime_one_left q')
    exact 𝕀 (Dvd.intro_left 2 h2h) hc1
  refine 𝒜.mpr ⟨𝒻.mpr (𝕖 _ hq0), ?_⟩
  have hprod : 𝒧 ((q' + 1) / 2 * a) q' := Ă hhcop hcopq
  unfold 𝒧 at hprod ⊢
  rw [← Nat.gcd_rec q' _, Nat.gcd_comm]
  exact hprod
lemma unitsBelow_half_injOn {q' : ℕ} (hq : Odd q') :
    𝔪 (fun a => ((q' + 1) / 2 * a) % q') (unitsBelow (2 * q') : Set ℕ) := by
  intro a1 ha1 a2 ha2 heq
  have hq0 : 0 < q' := hq.pos
  obtain ⟨hr1, hc1⟩ := 𝒜.mp (𝒳.mp ha1)
  obtain ⟨hr2, hc2⟩ := 𝒜.mp (𝒳.mp ha2)
  have h2h : 2 * ((q' + 1) / 2) = q' + 1 := by obtain ⟨t, rfl⟩ := hq; omega
  have hmod : (q' + 1) / 2 * a1 ≡ (q' + 1) / 2 * a2 [MOD q'] := heq
  have hmod2 : 2 * ((q' + 1) / 2) * a1 ≡ 2 * ((q' + 1) / 2) * a2 [MOD q'] := by
    rw [mul_assoc, mul_assoc]; exact hmod.mul_left 2
  rw [h2h] at hmod2
  have hq1 : ∀ a : ℕ, (q' + 1) * a ≡ a [MOD q'] := fun a => by
    unfold Nat.ModEq; rw [add_mul, one_mul, Nat.mul_add_mod]
  have hmodq : a1 ≡ a2 [MOD q'] := ((hq1 a1).symm.trans hmod2).trans (hq1 a2)
  have hodd1 : a1 % 2 = 1 := by
    have : 𝒧 a1 2 := 𝕩 hc1
    rcases ċ a1 with h | h
    · exfalso
      have h2 : 2 ∣ a1 := Ĩ h
      have := 𝕀 h2 this
      norm_num at this
    · exact h
  have hodd2 : a2 % 2 = 1 := by
    have : 𝒧 a2 2 := 𝕩 hc2
    rcases ċ a2 with h | h
    · exfalso
      have h2 : 2 ∣ a2 := Ĩ h
      have := 𝕀 h2 this
      norm_num at this
    · exact h
  have hmod2' : a1 ≡ a2 [MOD 2] := by unfold Nat.ModEq; rw [hodd1, hodd2]
  have hcop2 : 𝒧 2 q' := (𝕊).mpr hq
  have hall : a1 ≡ a2 [MOD 2 * q'] := (Nat.modEq_and_modEq_iff_modEq_mul hcop2).mp ⟨hmod2', hmodq⟩
  have h1 : a1 < 2 * q' := 𝒻.mp hr1
  have h2 : a2 < 2 * q' := 𝒻.mp hr2
  unfold Nat.ModEq at hall
  rwa [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hall
lemma seriesWeight_two_mul_le (k L q' : ℕ) (hq : Odd q') :
    seriesWeight k L (2 * q') ≤ seriesWeight k L q' := by
  have hcop2 : 𝒧 2 q' := (𝕊).mpr hq
  have hmu : ((𝒬 (2 * q') : ℤ) : ℝ) ^ 2 =
      ((𝒬 q' : ℤ) : ℝ) ^ 2 := by
    rw [𝕇.map_mul_of_coprime hcop2,
      ArithmeticFunction.moebius_apply_prime 𝔇]
    push_cast; ring
  have hphi : ((2 * q').totient : ℝ) = (q'.totient : ℝ) := by
    rw [𝕌 hcop2, Nat.totient_two, one_mul]
  unfold seriesWeight
  rw [hmu, hphi]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (sq_nonneg _) (sq_nonneg _))
  have hrw : ∀ a ∈ unitsBelow (2 * q'), ‖Gsum L ((a : ℝ) / ((2 * q' : ℕ) : ℝ))‖ ^ (2 * k) =
      (fun b : ℕ => ‖Gsum L ((b : ℝ) / (q' : ℝ))‖ ^ (2 * k)) (((q' + 1) / 2 * a) % q') := by
    intro a _
    simp only
    rw [Gsum_half L q' a hq]
  rw [𝒢 rfl hrw]
  exact sum_comp_le_of_injOn' _ (unitsBelow_half_injOn hq) (fun a ha => unitsBelow_half_maps hq ha)
    _ (fun b => pow_nonneg (norm_nonneg (Gsum L ((b : ℝ) / (q' : ℝ)))) _)
noncomputable def oddTailBound (k L P : ℕ) : ℝ := 𝒠 22 * (𝒝 (((𝒽 k : ℝ) ^ 2) + 2) + 2) ^ 8 * 𝒠 (-(k : ℝ) / (8 * (𝒽 k : ℝ))) + 𝒠 22 * (2 : ℝ) ^ 60 * (𝒝 ((𝒽 k : ℝ) + 2) + 2) ^ 8 / (𝒽 k : ℝ) + 𝒠 8 * (𝒝 (P : ℝ) + 1) / (L : ℝ)
theorem major_series_le {k L P : ℕ} (hk : 4 ≤ k) (hL : 𝒽 k ≤ L) (hP : 1 ≤ P) :
    ∑ q ∈ 𝒞 1 P, seriesWeight k L q ≤ (2 + 2 * oddTailBound k L P) * (L : ℝ) ^ (2 * k) := by
  have hw0 := seriesWeight_nonneg k L
  rw [← 𝒱 (𝒞 1 P) Odd]
  set O := (𝒞 1 P).filter Odd with hO
  have heven : ∑ q ∈ (𝒞 1 P).filter (fun q => ¬ Odd q), seriesWeight k L q ≤
      ∑ q' ∈ O, seriesWeight k L (2 * q') := by
    rw [← 𝒱 ((𝒞 1 P).filter (fun q => ¬ Odd q))
      (fun q => seriesWeight k L q = 0)]
    have hz : ∑ q ∈ ((𝒞 1 P).filter (fun q => ¬ Odd q)).filter
        (fun q => seriesWeight k L q = 0), seriesWeight k L q = 0 := 𝓄 fun q hq => (𝒜.mp hq).2
    rw [hz, zero_add]
    have hrw : ∀ q ∈ ((𝒞 1 P).filter (fun q => ¬ Odd q)).filter
        (fun q => ¬ seriesWeight k L q = 0),
        seriesWeight k L q = (fun q' => seriesWeight k L (2 * q')) (q / 2) := by
      intro q hq
      have hev : ¬ Odd q := (𝒜.mp (𝒜.mp hq).1).2
      simp only
      congr 1
      rw [𝕉] at hev
      obtain ⟨t, ht⟩ := hev; omega
    rw [𝒢 rfl hrw]
    refine sum_comp_le_of_injOn' (· / 2) ?_ ?_ _ (fun q' => hw0 _)
    · intro a ha b hb hab
      have ha' : ¬ Odd a := (𝒜.mp (𝒜.mp (𝒳.mp ha)).1).2
      have hb' : ¬ Odd b := (𝒜.mp (𝒜.mp (𝒳.mp hb)).1).2
      rw [𝕉] at ha' hb'
      obtain ⟨s, hs⟩ := ha'; obtain ⟨t, ht⟩ := hb'
      simp only at hab; omega
    · intro q hq
      obtain ⟨hq1, hnz⟩ := 𝒜.mp hq
      obtain ⟨hqI, hev⟩ := 𝒜.mp hq1
      rw [𝕉] at hev
      obtain ⟨t, ht⟩ := hev
      have hqP := 𝒨.mp hqI
      refine 𝒜.mpr ⟨𝒨.mpr ⟨by omega, by omega⟩, ?_⟩
      by_contra hnodd
      rw [𝕉] at hnodd
      obtain ⟨s, hs⟩ := hnodd
      apply hnz
      have hnsq : ¬ Squarefree q := by
        intro hsq
        have h4 : 2 * 2 ∣ q := ⟨s, by omega⟩
        have := hsq 2 h4
        norm_num at this
      unfold seriesWeight
      rw [𝓥 hnsq]
      simp
  have hodd : ∑ q' ∈ O, seriesWeight k L (2 * q') ≤ ∑ q' ∈ O, seriesWeight k L q' := 𝒩 fun q' hq' => seriesWeight_two_mul_le k L q' (𝒜.mp hq').2
  have h1O : 1 ∈ O := 𝒜.mpr ⟨𝒨.mpr ⟨le_rfl, hP⟩, odd_one⟩
  have hOsplit : ∑ q' ∈ O, seriesWeight k L q' =
      seriesWeight k L 1 + ∑ q' ∈ O.erase 1, seriesWeight k L q' := (𝓸 _ _ h1O).symm
  have htail : ∑ q' ∈ O.erase 1, seriesWeight k L q' ≤ oddTailBound k L P * (L : ℝ) ^ (2 * k) := by
    have hlem := truncated_singular_series_odd_tail hk hL hP
    have hsub' : ∑ q ∈ (O.erase 1).filter Squarefree, seriesWeight k L q =
        ∑ q ∈ (O.erase 1).filter Squarefree,
          (1 / ((q.totient : ℝ) ^ 2)) * ∑ a ∈ (𝒥 q).filter (fun a => 𝒧 a q),
            ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k) := by
      apply 𝒢 rfl
      intro q hq
      unfold seriesWeight unitsBelow
      have h1 : ((𝒬 q : ℤ) : ℝ) ^ 2 = 1 := by
        exact_mod_cast 𝔹 (𝒜.mp hq).2
      rw [h1]
    have hsub : ∑ q' ∈ O.erase 1, seriesWeight k L q' ≤
        ∑ q ∈ (𝒞 2 P).filter (fun q => Odd q ∧ Squarefree q),
          (1 / ((q.totient : ℝ) ^ 2)) * ∑ a ∈ (𝒥 q).filter (fun a => 𝒧 a q),
            ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k) := by
      rw [← 𝒱 (O.erase 1) Squarefree]
      have hz : ∑ q ∈ (O.erase 1).filter (fun q => ¬ Squarefree q), seriesWeight k L q = 0 := by
        apply 𝓄
        intro q hq
        unfold seriesWeight
        rw [𝓥 (𝒜.mp hq).2]
        simp
      rw [hz, add_zero, hsub']
      apply 𝒣
      · intro q hq
        obtain ⟨hq1, hsq⟩ := 𝒜.mp hq
        obtain ⟨hne, hqO⟩ := 𝔗.mp hq1
        obtain ⟨hqI, hodd⟩ := 𝒜.mp hqO
        exact 𝒜.mpr ⟨𝒨.mpr ⟨by have := (𝒨.mp hqI).1; omega,
          (𝒨.mp hqI).2⟩, hodd, hsq⟩
      · intro q _ _; positivity
    unfold oddTailBound
    linarith only [hsub, hlem, hsub']
  rw [hOsplit, seriesWeight_one] at hodd
  have : ∑ q ∈ O, seriesWeight k L q = (L : ℝ) ^ (2 * k) + ∑ q' ∈ O.erase 1, seriesWeight k L q' := by
    rw [hOsplit, seriesWeight_one]
  rw [this]
  nlinarith only [heven, hodd, htail]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory Filter
namespace Gallagher
lemma one_div_le_distInt_int_div {N : ℕ} (hN : 1 ≤ N) {n : ℤ} (hn : ¬ (N : ℤ) ∣ n) :
    1 / (N : ℝ) ≤ distInt ((n : ℝ) / (N : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  unfold distInt
  set r : ℤ := round ((n : ℝ) / (N : ℝ))
  have hne : n - r * (N : ℤ) ≠ 0 := by
    intro h; apply hn; exact ⟨r, by linarith⟩
  have h1 : (1 : ℝ) ≤ |((n - r * (N : ℤ) : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have h2 : (n : ℝ) / (N : ℝ) - (r : ℝ) = ((n - r * (N : ℤ) : ℤ) : ℝ) / (N : ℝ) := by
    push_cast; field_simp
  rw [h2, abs_div, abs_of_pos hN0]
  exact div_le_div_of_nonneg_right h1 hN0.le
lemma majorArc_unique {P : ℕ} {Q : ℝ} (hQ : 2 * (P : ℝ) < Q) {q a q' a' : ℕ}
    (hq : q ∈ 𝒞 1 P) (ha : a ∈ unitsBelow q) (hq' : q' ∈ 𝒞 1 P)
    (ha' : a' ∈ unitsBelow q') {α : ℝ} (h1 : α ∈ majorArc q a Q) (h2 : α ∈ majorArc q' a' Q) :
    q = q' ∧ a = a' := by
  obtain ⟨hq1, hqP⟩ := 𝒨.mp hq
  obtain ⟨hq1', hqP'⟩ := 𝒨.mp hq'
  obtain ⟨har, hac⟩ := 𝒜.mp ha
  obtain ⟨har', hac'⟩ := 𝒜.mp ha'
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  have hqR' : (0 : ℝ) < q' := by exact_mod_cast hq1'
  have hQ0 : 0 < Q := by have : (0 : ℝ) ≤ P := 𝒰 P; linarith only [hQ, this]
  have hd : distInt ((a : ℝ) / q - (a' : ℝ) / q') ≤ 1 / ((q : ℝ) * Q) + 1 / ((q' : ℝ) * Q) := by
    have e : (a : ℝ) / q - (a' : ℝ) / q' = (α - (a' : ℝ) / q') - (α - (a : ℝ) / q) := by ring
    rw [e]
    have := distInt_sub_le (α - (a' : ℝ) / q') (α - (a : ℝ) / q)
    unfold majorArc at h1 h2
    simp only [ň] at h1 h2
    linarith only [this, h1, h2]
  have hsmall : 1 / ((q : ℝ) * Q) + 1 / ((q' : ℝ) * Q) < 1 / ((q * q' : ℕ) : ℝ) := by
    have hPq : (q : ℝ) + q' ≤ 2 * P := by
      have : (q : ℝ) ≤ P := by exact_mod_cast hqP
      have : (q' : ℝ) ≤ P := by exact_mod_cast hqP'
      linarith
    have e : 1 / ((q : ℝ) * Q) + 1 / ((q' : ℝ) * Q) = ((q : ℝ) + q') / ((q : ℝ) * q' * Q) := by
      field_simp; ring
    rw [e]; push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hPq, hQ, mul_pos hqR hqR']
  set n : ℤ := (a : ℤ) * q' - (a' : ℤ) * q with hn
  have hcentre : (a : ℝ) / q - (a' : ℝ) / q' = (n : ℝ) / ((q * q' : ℕ) : ℝ) := by
    simp only [hn]; push_cast; field_simp
  rw [hcentre] at hd
  have hdvd : ((q * q' : ℕ) : ℤ) ∣ n := by
    by_contra hnd
    have := one_div_le_distInt_int_div (Nat.mul_le_mul hq1 hq1') hnd
    linarith only [this, hd, hsmall]
  have hcast : ((q * q' : ℕ) : ℤ) = (q : ℤ) * (q' : ℤ) := by push_cast; ring
  rw [hcast] at hdvd
  have hqn : (q : ℤ) ∣ n := dvd_trans (dvd_mul_right _ _) hdvd
  have hq'n : (q' : ℤ) ∣ n := dvd_trans (dvd_mul_left _ _) hdvd
  have hcopZ : IsCoprime (q : ℤ) (a : ℤ) := 𝔬.mpr (𝕅.mp hac)
  have hcopZ' : IsCoprime (q' : ℤ) (a' : ℤ) := 𝔬.mpr (𝕅.mp hac')
  have h1d : (q : ℤ) ∣ (a : ℤ) * q' := by
    have : (a : ℤ) * q' = n + (a' : ℤ) * q := by simp only [hn]; ring
    rw [this]; exact dvd_add hqn (dvd_mul_left _ _)
  have h2d : (q' : ℤ) ∣ (a' : ℤ) * q := by
    have : (a' : ℤ) * q = (a : ℤ) * q' - n := by simp only [hn]; ring
    rw [this]; exact dvd_sub (dvd_mul_left _ _) hq'n
  have hqq' : q ∣ q' := 𝔜.mp (hcopZ.dvd_of_dvd_mul_left h1d)
  have hq'q : q' ∣ q := 𝔜.mp (hcopZ'.dvd_of_dvd_mul_left h2d)
  have heq : q = q' := Nat.dvd_antisymm hqq' hq'q
  subst heq
  refine ⟨rfl, ?_⟩
  have hn' : n = ((a : ℤ) - a') * q := by simp only [hn]; ring
  rw [hn'] at hdvd
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  have hdd : (q : ℤ) ∣ (a : ℤ) - a' := by
    obtain ⟨c, hc⟩ := hdvd
    exact ⟨c, by
      have : ((a : ℤ) - a') * q = (q * c) * q := by rw [hc]; ring
      exact mul_right_cancel₀ hqZ this⟩
  obtain ⟨c, hc⟩ := hdd
  have hal : (a : ℤ) < q := by exact_mod_cast 𝒻.mp har
  have hal' : (a' : ℤ) < q := by exact_mod_cast 𝒻.mp har'
  have ha0 : (0 : ℤ) ≤ a := Ň a
  have ha0' : (0 : ℤ) ≤ a' := Ň a'
  have hq0Z : (0 : ℤ) < q := by exact_mod_cast (show 0 < q by omega)
  have hc0 : c = 0 := by
    rcases lt_trichotomy c 0 with h | h | h
    · nlinarith
    · exact h
    · nlinarith
  rw [hc0, mul_zero] at hc
  omega
lemma norm_sq_sum_sum_le_of_unique {s : Finset ℕ} {t : ℕ → Finset ℕ} (f : ℕ → ℕ → ℂ)
    (h : ∀ q ∈ s, ∀ a ∈ t q, ∀ q' ∈ s, ∀ a' ∈ t q', f q a ≠ 0 → f q' a' ≠ 0 → q = q' ∧ a = a') :
    ‖∑ q ∈ s, ∑ a ∈ t q, f q a‖ ^ 2 ≤ ∑ q ∈ s, ∑ a ∈ t q, ‖f q a‖ ^ 2 := by
  by_cases hex : ∃ q ∈ s, ∃ a ∈ t q, f q a ≠ 0
  · obtain ⟨q₀, hq₀, a₀, ha₀, hne⟩ := hex
    have hsum : ∑ q ∈ s, ∑ a ∈ t q, f q a = f q₀ a₀ := by
      rw [𝓾 q₀ (fun q hq hqne => 𝓄 fun a ha => by
          by_contra hc; exact hqne (h q hq a ha q₀ hq₀ a₀ ha₀ hc hne).1) (fun hn => absurd hq₀ hn)]
      exact 𝓾 a₀ (fun a ha hane => by
          by_contra hc; exact hane (h q₀ hq₀ a ha q₀ hq₀ a₀ ha₀ hc hne).2) (fun hn => absurd ha₀ hn)
    rw [hsum]
    calc ‖f q₀ a₀‖ ^ 2 ≤ ∑ a ∈ t q₀, ‖f q₀ a‖ ^ 2 := 𝔍 (f := fun a => ‖f q₀ a‖ ^ 2) (fun _ _ => by positivity) ha₀
      _ ≤ ∑ q ∈ s, ∑ a ∈ t q, ‖f q a‖ ^ 2 := 𝔍 (f := fun q => ∑ a ∈ t q, ‖f q a‖ ^ 2)
            (fun _ _ => 𝒶 fun _ _ => by positivity) hq₀
  · push Not at hex
    have hz : ∑ q ∈ s, ∑ a ∈ t q, f q a = 0 := 𝓄 fun q hq => 𝓄 fun a ha => hex q hq a ha
    rw [hz, norm_zero]
    have : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [this]
    exact 𝒶 fun _ _ => 𝒶 fun _ _ => by positivity
noncomputable def mainCoeff (q : ℕ) : ℝ :=
  ((𝒬 q : ℤ) : ℝ) ^ 2 / (q.totient : ℝ) ^ 2
lemma mainCoeff_nonneg (q : ℕ) : 0 ≤ mainCoeff q := by unfold mainCoeff; positivity
lemma norm_majorMain_sq_le {x P : ℕ} {Q : ℝ} (hQ : 2 * (P : ℝ) < Q) (α : ℝ) :
    ‖majorMain x P Q α‖ ^ 2 ≤ ∑ q ∈ 𝒞 1 P, ∑ a ∈ unitsBelow q,
      (majorArc q a Q).indicator (fun β => mainCoeff q * ‖geomArcSum x (β - (a : ℝ) / (q : ℝ))‖ ^ 2) α := by
  unfold majorMain
  set f : ℕ → ℕ → ℂ := fun q a => (majorArc q a Q).indicator
    (fun β => ((((𝒬 q : ℤ) : ℝ) / (q.totient : ℝ) : ℝ) : ℂ) *
      geomArcSum x (β - (a : ℝ) / (q : ℝ))) α with hf
  have hle := norm_sq_sum_sum_le_of_unique (s := 𝒞 1 P) (t := unitsBelow) f (by
    intro q hq a ha q' hq' a' ha' h1 h2
    have m1 : α ∈ majorArc q a Q := by
      by_contra hc; apply h1; simp only [hf]; rw [𝓃 hc]
    have m2 : α ∈ majorArc q' a' Q := by
      by_contra hc; apply h2; simp only [hf]; rw [𝓃 hc]
    exact majorArc_unique hQ hq ha hq' ha' m1 m2)
  refine hle.trans (le_of_eq (𝒢 rfl fun q _ => 𝒢 rfl fun a _ => ?_))
  simp only [hf]
  by_cases hα : α ∈ majorArc q a Q
  · rw [𝓋 hα, 𝓋 hα, norm_mul, 𝓱, 𝓜, mul_pow, sq_abs]
    unfold mainCoeff; rw [div_pow]
  · rw [𝓃 hα, 𝓃 hα, norm_zero]; norm_num
theorem main_integral_le_sum {x P L k : ℕ} {Q : ℝ} (hQ : 2 * (P : ℝ) < Q) :
    ∫ α in Set.Icc (0 : ℝ) 1 ∩ majorArcs P Q, ‖majorMain x P Q α * (Gsum L α) ^ k‖ ^ 2 ≤
      ∑ q ∈ 𝒞 1 P, ∑ a ∈ unitsBelow q, mainCoeff q *
        ∫ α in Set.Icc (0 : ℝ) 1, ‖geomArcSum x (α - (a : ℝ) / (q : ℝ))‖ ^ 2 * ‖Gsum L α‖ ^ (2 * k) := by
  have hmeasG : Measurable (fun α : ℝ => (Gsum L α) ^ k) := ((continuous_Gsum L).pow k).measurable
  have hG : ∀ α, ‖(Gsum L α) ^ k‖ ≤ (L : ℝ) ^ k := fun α => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_Gsum_le L α) k
  have hintF : IntegrableOn (fun α => ‖majorMain x P Q α * (Gsum L α) ^ k‖ ^ 2) (Set.Icc (0 : ℝ) 1) volume := by
    refine integrableOn_of_bound_subset (f := fun α => ‖majorMain x P Q α * (Gsum L α) ^ k‖ ^ 2)
      (B := ((P : ℝ) ^ 2 * (x : ℝ) * (L : ℝ) ^ k) ^ 2)
      (((measurable_majorMain x P Q).mul hmeasG).norm.pow_const 2) (fun α => ?_) subset_rfl
    rw [abs_of_nonneg (sq_nonneg _), norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (norm_majorMain_le x P Q α) (hG α) (norm_nonneg _) (by positivity)) 2
  have hcontH : ∀ q a : ℕ, Continuous (fun α : ℝ =>
      mainCoeff q * (‖geomArcSum x (α - (a : ℝ) / (q : ℝ))‖ ^ 2 * ‖Gsum L α‖ ^ (2 * k))) := fun q a =>
    continuous_const.mul ((((continuous_geomArcSum x).comp (continuous_id.sub continuous_const)).norm.pow 2).mul
      ((continuous_Gsum L).norm.pow _))
  have hintg : ∀ q a : ℕ, IntegrableOn ((majorArc q a Q).indicator (fun α =>
      mainCoeff q * (‖geomArcSum x (α - (a : ℝ) / (q : ℝ))‖ ^ 2 * ‖Gsum L α‖ ^ (2 * k))))
      (Set.Icc (0 : ℝ) 1) volume := fun q a =>
    ((hcontH q a).integrableOn_Icc).indicator (measurableSet_majorArc q a Q)
  have hnonneg : ∀ α, 0 ≤ ‖majorMain x P Q α * (Gsum L α) ^ k‖ ^ 2 := fun α => sq_nonneg _
  calc ∫ α in Set.Icc (0 : ℝ) 1 ∩ majorArcs P Q, ‖majorMain x P Q α * (Gsum L α) ^ k‖ ^ 2
      ≤ ∫ α in Set.Icc (0 : ℝ) 1, ‖majorMain x P Q α * (Gsum L α) ^ k‖ ^ 2 :=
        setIntegral_mono_set hintF (ae_of_all _ fun α => hnonneg α)
          (ae_of_all _ 𝔋)
    _ ≤ ∫ α in Set.Icc (0 : ℝ) 1, ∑ q ∈ 𝒞 1 P, ∑ a ∈ unitsBelow q,
          (majorArc q a Q).indicator (fun α =>
            mainCoeff q * (‖geomArcSum x (α - (a : ℝ) / (q : ℝ))‖ ^ 2 * ‖Gsum L α‖ ^ (2 * k))) α := by
        refine setIntegral_mono_on hintF ?_ measurableSet_Icc fun α _ => ?_
        · exact integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun a _ => hintg q a
        · rw [norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm k 2]
          have hp := norm_majorMain_sq_le (x := x) hQ α
          have hGk : 0 ≤ ‖Gsum L α‖ ^ (2 * k) := by positivity
          calc ‖majorMain x P Q α‖ ^ 2 * ‖Gsum L α‖ ^ (2 * k)
              ≤ (∑ q ∈ 𝒞 1 P, ∑ a ∈ unitsBelow q, (majorArc q a Q).indicator
                  (fun β => mainCoeff q * ‖geomArcSum x (β - (a : ℝ) / (q : ℝ))‖ ^ 2) α) *
                  ‖Gsum L α‖ ^ (2 * k) := mul_le_mul_of_nonneg_right hp hGk
            _ = _ := by
                rw [𝓇]
                refine 𝒢 rfl fun q _ => ?_
                rw [𝓇]
                refine 𝒢 rfl fun a _ => ?_
                by_cases hα : α ∈ majorArc q a Q
                · rw [𝓋 hα, 𝓋 hα]; ring
                · rw [𝓃 hα, 𝓃 hα, zero_mul]
    _ = ∑ q ∈ 𝒞 1 P, ∑ a ∈ unitsBelow q, ∫ α in Set.Icc (0 : ℝ) 1,
          (majorArc q a Q).indicator (fun α =>
            mainCoeff q * (‖geomArcSum x (α - (a : ℝ) / (q : ℝ))‖ ^ 2 * ‖Gsum L α‖ ^ (2 * k))) α := by
        rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun a _ => hintg q a]
        exact 𝒢 rfl fun q _ => integral_finsetSum _ fun a _ => hintg q a
    _ ≤ _ := by
        refine 𝒩 fun q _ => 𝒩 fun a _ => ?_
        rw [← integral_const_mul]
        refine setIntegral_mono_on (hintg q a) ((hcontH q a).integrableOn_Icc) measurableSet_Icc fun α _ => ?_
        have h0 : 0 ≤ mainCoeff q * (‖geomArcSum x (α - (a : ℝ) / (q : ℝ))‖ ^ 2 * ‖Gsum L α‖ ^ (2 * k)) :=
          mul_nonneg (mainCoeff_nonneg q) (by positivity)
        by_cases hα : α ∈ majorArc q a Q
        · rw [𝓋 hα]
        · rw [𝓃 hα]; exact h0
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory Filter
namespace Gallagher
lemma add_pow_le_pow_add {u δ : ℝ} (hu : 0 ≤ u) (hδ : 0 ≤ δ) (n : ℕ) :
    (u + δ) ^ n ≤ u ^ n + n * δ * (u + δ) ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hud : u ^ n ≤ (u + δ) ^ n := pow_le_pow_left₀ hu (by linarith) n
    rcases 𝓹 n with rfl | hn
    · simp
    · have e : (u + δ) ^ (n - 1) * (u + δ) = (u + δ) ^ n := by
        rw [← pow_succ]; congr 1; omega
      calc (u + δ) ^ (n + 1) = (u + δ) ^ n * (u + δ) := pow_succ _ _
        _ ≤ (u ^ n + n * δ * (u + δ) ^ (n - 1)) * (u + δ) :=
            mul_le_mul_of_nonneg_right ih (by linarith)
        _ = u ^ (n + 1) + δ * u ^ n + n * δ * ((u + δ) ^ (n - 1) * (u + δ)) := by ring
        _ ≤ u ^ (n + 1) + δ * (u + δ) ^ n + n * δ * (u + δ) ^ n := by
            rw [e]; nlinarith only [mul_le_mul_of_nonneg_left hud hδ]
        _ = u ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * δ * (u + δ) ^ (n + 1 - 1) := by
            simp only [ņ]; push_cast; ring
lemma card_unitsBelow (q : ℕ) : ((unitsBelow q).card : ℝ) = (q.totient : ℝ) := by
  rw [ć]
  congr 2
  unfold unitsBelow
  exact Finset.filter_congr fun a _ => 𝕅
lemma sum_mainCoeff_le {P : ℕ} (hP : 1 ≤ P) :
    ∑ q ∈ 𝒞 1 P, ∑ _a ∈ unitsBelow q, mainCoeff q ≤ 𝒠 8 * (𝒝 (P : ℝ) + 1) := by
  refine le_trans ?_ (sum_sqfree_q_div_totient_sq_le P hP)
  have hrw : ∀ q ∈ 𝒞 1 P, ∑ _a ∈ unitsBelow q, mainCoeff q =
      (if Squarefree q then (q : ℝ) / (q.totient : ℝ) ^ 2 else 0) -
        (if Squarefree q then (q : ℝ) / (q.totient : ℝ) ^ 2 - 1 / (q.totient : ℝ) else 0) := by
    intro q hq
    have hq1 : 1 ≤ q := (𝒨.mp hq).1
    have hφ : (0 : ℝ) < q.totient := by exact_mod_cast 𝓫.mpr hq1
    rw [𝒿, nsmul_eq_mul, card_unitsBelow]
    unfold mainCoeff
    split_ifs with hsq
    · have h1 : ((𝒬 q : ℤ) : ℝ) ^ 2 = 1 := by
        exact_mod_cast 𝔹 hsq
      rw [h1]; field_simp; ring
    · rw [𝓥 hsq]; simp
  rw [𝒢 rfl hrw, 𝔝, ← 𝓉]
  have hnn : 0 ≤ ∑ q ∈ 𝒞 1 P,
      (if Squarefree q then (q : ℝ) / (q.totient : ℝ) ^ 2 - 1 / (q.totient : ℝ) else 0) := by
    refine 𝒶 fun q hq => ?_
    split_ifs
    · have hq1 : 1 ≤ q := (𝒨.mp hq).1
      have hφ : (0 : ℝ) < q.totient := by exact_mod_cast 𝓫.mpr hq1
      have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Ĉ q
      rw [sub_nonneg, div_le_div_iff₀ hφ (by positivity)]
      nlinarith only [hφq, hφ]
    · exact le_rfl
  linarith only [hnn]
lemma natLog_le_two_log {x : ℕ} (hx : 1 ≤ x) : (Nat.log 2 x : ℝ) ≤ 2 * 𝒝 (x : ℝ) := by
  have hpow : 2 ^ Nat.log 2 x ≤ x := 𝔄 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 x ≤ (x : ℝ) := by exact_mod_cast hpow
  have hlog : (Nat.log 2 x : ℝ) * 𝒝 2 ≤ 𝒝 (x : ℝ) := by
    have := 𝒯 (by positivity) hpowR
    rwa [𝓩] at this
  have h2 := log_two_ge_half
  have hk0 : (0 : ℝ) ≤ Nat.log 2 x := 𝒰 _
  nlinarith only [hlog, h2, hk0]
lemma log_le_natLog_add_one (x : ℕ) : 𝒝 (x : ℝ) ≤ (Nat.log 2 x : ℝ) + 1 := by
  rcases 𝓹 x with rfl | hx
  · simp
  have hlt : x < 2 ^ (Nat.log 2 x + 1) := 𝔮 (by norm_num) x
  have hltR : (x : ℝ) < (2 : ℝ) ^ (Nat.log 2 x + 1) := by exact_mod_cast hlt
  have hlog : 𝒝 (x : ℝ) < ((Nat.log 2 x + 1 : ℕ) : ℝ) * 𝒝 2 := by
    have := Real.log_lt_log (by exact_mod_cast hx) hltR
    rwa [𝓩] at this
  have hl2 : 𝒝 2 < 1 := by
    have := 𝕺 (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [𝕨 (by norm_num)]; linarith only [this]
  have hl20 : 0 < 𝒝 2 := 𝔑 (by norm_num)
  push_cast at hlog
  have : ((Nat.log 2 x : ℝ) + 1) * 𝒝 2 ≤ (Nat.log 2 x : ℝ) + 1 := by
    have h0 : (0 : ℝ) ≤ (Nat.log 2 x : ℝ) + 1 := by positivity
    nlinarith only [h0, hl2]
  linarith only [hlog, this]
theorem major_main_term : MajorMainTermStmt := by
  refine ⟨2 * 𝒠 22 * 2 ^ 60 + 8 * 𝒠 8 + 1, by positivity, ?_⟩
  intro k θ hk hθ hθle
  set T : ℝ := max (max 1500000 (200 * 𝒠 8 / θ)) (max (4 * (k : ℝ)) (1 / θ)) with hT
  have hev : ∀ᶠ x : ℕ in atTop, T ≤ 𝒝 (x : ℝ) := by
    filter_upwards [eventually_ge_atTop (⌈𝒠 T⌉₊ + 1)] with x hx
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    rw [Ě hxpos]
    exact (𝖙 _).trans (by exact_mod_cast (show ⌈𝒠 T⌉₊ ≤ x by omega))
  filter_upwards [hev] with x hTx
  intro L h1 h2 h3 h4
  dsimp only
  set X : ℝ := (x : ℝ) with hX
  set lx : ℝ := 𝒝 X with hlx
  have hT1 : (1500000 : ℝ) ≤ lx := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTx
  have hT2 : 200 * 𝒠 8 / θ ≤ lx := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTx
  have hT3 : 4 * (k : ℝ) ≤ lx := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hTx
  have hT4 : 1 / θ ≤ lx := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hTx
  have hlx1 : 1 ≤ lx := by linarith only [hT1]
  have hX0 : 0 < X := by
    rcases 𝓹 x with h | h
    · exfalso; simp [hlx, hX, h] at hT1; linarith only [hT1]
    · rw [hX]; exact_mod_cast h
  have hx1 : 1 ≤ x := by
    have : 0 < x := by rw [hX] at hX0; exact_mod_cast hX0
    omega
  have hXexp : X = 𝒠 lx := (Ę hX0).symm
  set P : ℕ := ⌊X ^ θ⌋₊ with hP
  set Q : ℝ := X / (P : ℝ) with hQ
  have hX1 : 1 ≤ X := by rw [hX]; exact_mod_cast hx1
  have hXθ1 : 1 ≤ X ^ θ := 𝔩 hX1 hθ.le
  have hP1 : 1 ≤ P := 𝖑 (by rw [𝓿]; exact hXθ1)
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have hPle : (P : ℝ) ≤ X ^ θ := 𝕫 (by positivity)
  have hlogP : 𝒝 (P : ℝ) ≤ θ * lx := by
    have := 𝒯 (by positivity) hPle
    rwa [𝔓 hX0] at this
  have hQ2P : 2 * (P : ℝ) < Q := by
    rw [hQ, lt_div_iff₀ (by positivity)]
    have hP2 : (P : ℝ) * P ≤ X ^ (1 / 2 : ℝ) := by
      calc (P : ℝ) * P ≤ X ^ θ * X ^ θ := mul_le_mul hPle hPle (by positivity) (by positivity)
        _ = X ^ (2 * θ) := by rw [← 𝕝 hX0]; ring_nf
        _ ≤ X ^ (1 / 2 : ℝ) := 𝔒 hX1 (by linarith only [hθle])
    have hsq : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
      rw [← 𝕝 hX0]; norm_num
    have hs2 : 2 < X ^ (1 / 2 : ℝ) := by
      have h4 : (4 : ℝ) < X := by
        rw [hXexp]
        have := 𝓎 lx
        linarith only [this, hT1]
      by_contra hc; push Not at hc
      have : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) ≤ 2 * 2 :=
        mul_le_mul hc hc (by positivity) (by norm_num)
      linarith only [this, hsq, h4]
    nlinarith only [hP2, hsq, hs2]
  set K : ℝ := ((Nat.log 2 x + 2 : ℕ) : ℝ) ^ 5 with hK
  have hNl : lx ≤ ((Nat.log 2 x + 2 : ℕ) : ℝ) := by
    have := log_le_natLog_add_one x
    push_cast; linarith only [this]
  have hNu : ((Nat.log 2 x + 2 : ℕ) : ℝ) ≤ 4 * lx := by
    have := natLog_le_two_log hx1
    push_cast; linarith only [this, hlx1]
  have hK5 : lx ^ 5 ≤ K := pow_le_pow_left₀ (by linarith only [hlx1]) hNl 5
  have hK1 : 1 ≤ K := le_trans (one_le_pow₀ hlx1) hK5
  have hK4 : 4 ≤ K := by
    have := le_self_pow₀ hlx1 (by norm_num : (5 : ℕ) ≠ 0)
    linarith only [this, hK5, hT1]
  have hKx : 2 * K ≤ X := by
    have hKu : K ≤ (4 * lx) ^ 5 := pow_le_pow_left₀ (by positivity) hNu 5
    have hexp := Real.pow_div_factorial_le_exp (x := lx) (le_trans zero_le_one hlx1) 6
    rw [← hXexp] at hexp
    have h6 : (Nat.factorial 6 : ℝ) = 720 := by norm_num [Nat.factorial]
    rw [h6] at hexp
    have hpow : 2 * (4 * lx) ^ 5 ≤ lx ^ 6 / 720 := by
      rw [le_div_iff₀ (by norm_num)]
      have : lx ^ 6 = lx * lx ^ 5 := by ring
      have h5 : 0 ≤ lx ^ 5 := by positivity
      nlinarith only [this, h5, hT1]
    linarith only [hKu, hpow, hexp]
  have h3' : (k : ℝ) * (2 : ℝ) ^ L * K ^ 2 ≤ X := by
    have hnat : k * 2 ^ L * (Nat.log 2 x + 2) ^ 10 ≤ x :=
      le_trans (𝔁 _ h3) (𝔭 _ _)
    have hK2 : K ^ 2 = ((Nat.log 2 x + 2 : ℕ) : ℝ) ^ 10 := by rw [hK, ← pow_mul]
    rw [hK2, hX]; exact_mod_cast hnat
  set δ : ℝ := 2 * Real.pi * ((2 : ℝ) ^ (L + 1) * K / X) with hδ
  have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hδk : 2 * (k : ℝ) * δ ≤ 8 * Real.pi / K := by
    have hK0 : 0 < K := by linarith only [hK1]
    have : (2 : ℝ) ^ (L + 1) * K / X ≤ 2 / ((k : ℝ) * K) := by
      rw [div_le_div_iff₀ hX0 (by positivity), pow_succ]
      nlinarith only [h3', hK0]
    simp only [hδ]
    calc 2 * (k : ℝ) * (2 * Real.pi * ((2 : ℝ) ^ (L + 1) * K / X))
        ≤ 2 * (k : ℝ) * (2 * Real.pi * (2 / ((k : ℝ) * K))) := by gcongr
      _ = 8 * Real.pi / K := by field_simp; ring
  have hδ0 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 1 := by
    have hpi : Real.pi ≤ 4 := by linarith only [Real.pi_lt_four]
    have h1' : 8 * Real.pi / K ≤ 8 := by
      rw [div_le_iff₀ (by linarith only [hK1])]; nlinarith only [hpi, hK4]
    nlinarith only [hδk, h1', hk4, hδ0]
  have hL2 : lx / 2 ≤ (L : ℝ) := by
    have := log_two_ge_half
    have hl2 : 𝒝 2 ≤ 1 := by
      have := 𝕺 (one_ne_zero : (1 : ℝ) ≠ 0)
      rw [𝔿 (by norm_num)]; linarith only [this]
    have hpos : 0 < 𝒝 2 := 𝔑 (by norm_num)
    have : lx / (2 * 𝒝 2) ≥ lx / 2 := by
      apply div_le_div_of_nonneg_left (by linarith only [hlx1]) (by positivity)
      linarith only [hl2]
    linarith only [h4, this]
  have hL1 : (1 : ℝ) ≤ L := by linarith only [hL2, hT1]
  have hLk : 2 * (k : ℝ) ≤ L := by linarith only [hL2, hT3]
  have hLpow : ((L : ℝ) + 1) ^ (2 * k - 1) ≤ 𝒠 1 * (L : ℝ) ^ (2 * k) := by
    have hL0 : 0 < (L : ℝ) := by linarith only [hL1]
    calc ((L : ℝ) + 1) ^ (2 * k - 1) ≤ ((L : ℝ) + 1) ^ (2 * k) :=
          pow_le_pow_right₀ (by linarith only [hL1]) (by omega)
      _ = (L : ℝ) ^ (2 * k) * (1 + 1 / (L : ℝ)) ^ (2 * k) := by
          rw [← mul_pow]; congr 1; field_simp
      _ ≤ (L : ℝ) ^ (2 * k) * 𝒠 1 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc (1 + 1 / (L : ℝ)) ^ (2 * k) ≤ (𝒠 (1 / (L : ℝ))) ^ (2 * k) :=
                pow_le_pow_left₀ (by positivity) (by linarith only [𝓎 (1 / (L : ℝ))]) _
            _ = 𝒠 ((2 * k : ℕ) * (1 / (L : ℝ))) := by rw [← 𝓠]
            _ ≤ 𝒠 1 := by
                apply 𝔏.mpr
                rw [mul_one_div, div_le_one hL0]; push_cast; exact hLk
      _ = _ := by ring
  have hmain := main_integral_le_sum (x := x) (L := L) (k := k) hQ2P
  have harc : ∀ q ∈ 𝒞 1 P, ∀ a ∈ unitsBelow q,
      mainCoeff q * ∫ α in Set.Icc (0 : ℝ) 1,
        ‖geomArcSum x (α - (a : ℝ) / (q : ℝ))‖ ^ 2 * ‖Gsum L α‖ ^ (2 * k) ≤
      mainCoeff q * (‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k) * X) +
        mainCoeff q * ((8 * Real.pi / K * 𝒠 1 + 1 / (2 * K)) * ((L : ℝ) ^ (2 * k) * X)) := by
    intro q _ a _
    have hc := mainCoeff_nonneg q
    have hb := arc_integral_le (x := x) (L := L) (k := k) (c := (a : ℝ) / (q : ℝ)) hK1 hKx
    have hu0 : 0 ≤ ‖Gsum L ((a : ℝ) / (q : ℝ))‖ := norm_nonneg _
    have huL : ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ≤ L := norm_Gsum_le L _
    have hpw := add_pow_le_pow_add hu0 hδ0 (2 * k)
    have hpw2 : (‖Gsum L ((a : ℝ) / (q : ℝ))‖ + δ) ^ (2 * k - 1) ≤ ((L : ℝ) + 1) ^ (2 * k - 1) :=
      pow_le_pow_left₀ (by positivity) (by linarith only [huL, hδ1]) _
    have hterm : (‖Gsum L ((a : ℝ) / (q : ℝ))‖ + δ) ^ (2 * k) ≤
        ‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k) + 8 * Real.pi / K * 𝒠 1 * (L : ℝ) ^ (2 * k) := by
      have e1 : ((2 * k : ℕ) : ℝ) * δ * (‖Gsum L ((a : ℝ) / (q : ℝ))‖ + δ) ^ (2 * k - 1) ≤
          (8 * Real.pi / K) * (𝒠 1 * (L : ℝ) ^ (2 * k)) := by
        push_cast
        exact mul_le_mul hδk (hpw2.trans hLpow) (by positivity) (by positivity)
      linarith only [hpw, e1]
    have hXL : 0 ≤ (L : ℝ) ^ (2 * k) * X := by positivity
    calc mainCoeff q * _ ≤ mainCoeff q * ((‖Gsum L ((a : ℝ) / (q : ℝ))‖ + δ) ^ (2 * k) * X +
          (L : ℝ) ^ (2 * k) * X / (2 * K)) := mul_le_mul_of_nonneg_left hb hc
      _ ≤ mainCoeff q * ((‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k) +
            8 * Real.pi / K * 𝒠 1 * (L : ℝ) ^ (2 * k)) * X + (L : ℝ) ^ (2 * k) * X / (2 * K)) := by
          gcongr
      _ = _ := by ring
  have hsum1 := 𝒩 fun q hq => 𝒩 fun a ha => harc q hq a ha
  have hseries := major_series_le hk h1 hP1
  have hcoef := sum_mainCoeff_le hP1
  set E : ℝ := 8 * Real.pi / K * 𝒠 1 + 1 / (2 * K) with hE
  have hE0 : 0 ≤ E := by positivity
  have hsplit : ∑ q ∈ 𝒞 1 P, ∑ a ∈ unitsBelow q,
      (mainCoeff q * (‖Gsum L ((a : ℝ) / (q : ℝ))‖ ^ (2 * k) * X) +
        mainCoeff q * (E * ((L : ℝ) ^ (2 * k) * X))) =
      X * ∑ q ∈ 𝒞 1 P, seriesWeight k L q +
        E * ((L : ℝ) ^ (2 * k) * X) * ∑ q ∈ 𝒞 1 P, ∑ _a ∈ unitsBelow q, mainCoeff q := by
    rw [𝒭, 𝒭, ← 𝓑]
    refine 𝒢 rfl fun q _ => ?_
    rw [𝓑]
    unfold seriesWeight
    simp only [𝒭]
    congr 1
    · refine 𝒢 rfl fun a _ => ?_; unfold mainCoeff; ring
    · refine 𝒢 rfl fun a _ => ?_; ring
  rw [hsplit] at hsum1
  have hXL : 0 ≤ (L : ℝ) ^ (2 * k) * X := by positivity
  have htail : oddTailBound k L P ≤ 𝒠 22 * 2 ^ 60 * kErr k + 8 * 𝒠 8 * θ / 2 := by
    unfold oddTailBound kErr
    have hA : 𝒠 22 * (𝒝 (((𝒽 k : ℝ) ^ 2) + 2) + 2) ^ 8 * 𝒠 (-(k : ℝ) / (8 * (𝒽 k : ℝ))) ≤ 𝒠 22 * 2 ^ 60 * (𝒠 (-(k : ℝ) / (8 * (𝒽 k : ℝ))) *
          (𝒝 (((𝒽 k : ℝ) ^ 2) + 2) + 2) ^ 8) := by
      have h0 : 0 ≤ 𝒠 (-(k : ℝ) / (8 * (𝒽 k : ℝ))) *
          (𝒝 (((𝒽 k : ℝ) ^ 2) + 2) + 2) ^ 8 := by positivity
      have h60 : (1 : ℝ) ≤ 2 ^ 60 := one_le_pow₀ (by norm_num)
      nlinarith only [h0, h60, 𝓊 22]
    have hB : 𝒠 8 * (𝒝 (P : ℝ) + 1) / (L : ℝ) ≤ 8 * 𝒠 8 * θ / 2 := by
      have hθlx : 1 ≤ θ * lx := by
        have := hT4; rw [div_le_iff₀ hθ] at this; linarith only [this]
      rw [div_le_iff₀ (by linarith only [hL1])]
      have : 𝒝 (P : ℝ) + 1 ≤ 2 * θ * lx := by linarith only [hlogP, hθlx]
      have hθL : 2 * θ * lx ≤ 4 * θ * (L : ℝ) := by nlinarith only [hL2, hθ]
      nlinarith only [this, hθL, 𝓊 8]
    have e : 𝒠 22 * 2 ^ 60 * ((𝒝 ((𝒽 k : ℝ) + 2) + 2) ^ 8 / (𝒽 k : ℝ) + 𝒠 (-(k : ℝ) / (8 * (𝒽 k : ℝ))) * (𝒝 (((𝒽 k : ℝ) ^ 2) + 2) + 2) ^ 8) = 𝒠 22 * (2 : ℝ) ^ 60 * (𝒝 ((𝒽 k : ℝ) + 2) + 2) ^ 8 / (𝒽 k : ℝ) + 𝒠 22 * 2 ^ 60 * (𝒠 (-(k : ℝ) / (8 * (𝒽 k : ℝ))) *
          (𝒝 (((𝒽 k : ℝ) ^ 2) + 2) + 2) ^ 8) := by ring
    linarith only [hA, hB, e]
  have hEbound : E * (𝒠 8 * (𝒝 (P : ℝ) + 1)) ≤ θ := by
    have hK0 : 0 < K := by linarith only [hK1]
    have hpi : Real.pi ≤ 4 := by linarith only [Real.pi_lt_four]
    have he1 : 𝒠 1 ≤ 3 := by
      have := 𝔲; linarith only [this]
    have hE' : E ≤ 100 / K := by
      simp only [hE]
      have a1 : 8 * Real.pi / K * 𝒠 1 ≤ 96 / K := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hK0]
        nlinarith only [hpi, he1, 𝓴, 𝓊 1]
      have a2 : 1 / (2 * K) ≤ 4 / K := by
        rw [div_le_div_iff₀ (by positivity) hK0]; nlinarith only [hK0]
      have a3 : 96 / K + 4 / K = 100 / K := by ring
      linarith only [a1, a2, a3]
    have hlogP' : 𝒝 (P : ℝ) + 1 ≤ 2 * lx := by
      have : θ * lx ≤ lx := by nlinarith only [hθle, hlx1, hθ]
      linarith only [hlogP, this, hlx1]
    have hl4 : lx ≤ lx ^ 4 := by
      calc lx = lx ^ 1 := (pow_one lx).symm
        _ ≤ lx ^ 4 := pow_le_pow_right₀ hlx1 (by norm_num)
    calc E * (𝒠 8 * (𝒝 (P : ℝ) + 1)) ≤ (100 / K) * (𝒠 8 * (2 * lx)) := by
          apply mul_le_mul hE' (mul_le_mul_of_nonneg_left hlogP' (𝓊 8).le)
            (by have := log_nat_nonneg P; positivity) (by positivity)
      _ ≤ (100 / lx ^ 5) * (𝒠 8 * (2 * lx)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hK5
      _ = 200 * 𝒠 8 / lx ^ 4 := by field_simp; ring
      _ ≤ 200 * 𝒠 8 / lx := div_le_div_of_nonneg_left (by positivity) (by linarith only [hlx1]) hl4
      _ ≤ θ := by
          rw [div_le_iff₀ (by linarith only [hlx1])]
          have := hT2; rw [div_le_iff₀ hθ] at this; linarith only [this]
  have hfin : X * ((2 + 2 * oddTailBound k L P) * (L : ℝ) ^ (2 * k)) +
      E * ((L : ℝ) ^ (2 * k) * X) * (𝒠 8 * (𝒝 (P : ℝ) + 1)) ≤
      (2 + (2 * 𝒠 22 * 2 ^ 60 + 8 * 𝒠 8 + 1) * (kErr k + θ)) * X * (L : ℝ) ^ (2 * k) := by
    have hK0 : 0 ≤ kErr k := by unfold kErr; positivity
    have e1 : X * ((2 + 2 * oddTailBound k L P) * (L : ℝ) ^ (2 * k)) =
        (2 + 2 * oddTailBound k L P) * ((L : ℝ) ^ (2 * k) * X) := by ring
    have e2 : E * ((L : ℝ) ^ (2 * k) * X) * (𝒠 8 * (𝒝 (P : ℝ) + 1)) =
        (E * (𝒠 8 * (𝒝 (P : ℝ) + 1))) * ((L : ℝ) ^ (2 * k) * X) := by ring
    have e3 : (2 + (2 * 𝒠 22 * 2 ^ 60 + 8 * 𝒠 8 + 1) * (kErr k + θ)) * X * (L : ℝ) ^ (2 * k) =
        (2 + (2 * 𝒠 22 * 2 ^ 60 + 8 * 𝒠 8 + 1) * (kErr k + θ)) * ((L : ℝ) ^ (2 * k) * X) := by ring
    rw [e1, e2, e3, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ hXL
    have h22 : 0 ≤ 𝒠 22 * 2 ^ 60 * θ := by positivity
    nlinarith only [htail, hEbound, hK0, hθ, h22, 𝓊 8]
  have hstep : X * ∑ q ∈ 𝒞 1 P, seriesWeight k L q +
      E * ((L : ℝ) ^ (2 * k) * X) * ∑ q ∈ 𝒞 1 P, ∑ _a ∈ unitsBelow q, mainCoeff q ≤
      X * ((2 + 2 * oddTailBound k L P) * (L : ℝ) ^ (2 * k)) +
        E * ((L : ℝ) ^ (2 * k) * X) * (𝒠 8 * (𝒝 (P : ℝ) + 1)) := by
    gcongr
  exact hmain.trans (hsum1.trans (hstep.trans hfin))
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory Filter
namespace Gallagher
noncomputable def mainC (q : ℕ) : ℂ := ((((𝒬 q : ℤ) : ℝ) / (q.totient : ℝ) : ℝ) : ℂ)
lemma majorMain_eq_on_arc {x P : ℕ} {Q : ℝ} (hQ : 2 * (P : ℝ) < Q) {q a : ℕ}
    (hq : q ∈ 𝒞 1 P) (ha : a ∈ unitsBelow q) {α : ℝ} (hα : α ∈ majorArc q a Q) :
    majorMain x P Q α = mainC q * geomArcSum x (α - (a : ℝ) / (q : ℝ)) := by
  unfold majorMain
  rw [𝓾 q]
  · rw [𝓾 a]
    · rw [𝓋 hα]; rfl
    · intro a' ha' hne
      rw [𝓃]
      intro hα'
      exact hne (majorArc_unique hQ hq ha' hq ha hα' hα).2
    · intro h; exact absurd ha h
  · intro q' hq' hne
    refine 𝓄 fun a' ha' => ?_
    rw [𝓃]
    intro hα'
    exact hne (majorArc_unique hQ hq' ha' hq ha hα' hα).1
  · intro h; exact absurd hq h
lemma mem_majorArcs_iff {P : ℕ} {Q : ℝ} {α : ℝ} :
    α ∈ majorArcs P Q ↔ ∃ q ∈ 𝒞 1 P, ∃ a ∈ unitsBelow q, α ∈ majorArc q a Q := by
  unfold majorArcs unitsBelow
  simp only [Set.mem_iUnion, exists_prop]
noncomputable def arcIntegrand (x L k q a : ℕ) (α : ℝ) : ℝ :=
  ‖vonMangoldtSum x α - mainC q * geomArcSum x (α - (a : ℝ) / (q : ℝ))‖ ^ 2 * ‖Gsum L α‖ ^ (2 * k)
lemma continuous_arcIntegrand (x L k q a : ℕ) : Continuous (arcIntegrand x L k q a) := by
  unfold arcIntegrand
  refine (((continuous_vonMangoldtSum x).sub (continuous_const.mul ((continuous_geomArcSum x).comp
    (continuous_id.sub continuous_const)))).norm.pow 2).mul ((continuous_Gsum L).norm.pow _)
lemma arcIntegrand_nonneg (x L k q a : ℕ) (α : ℝ) : 0 ≤ arcIntegrand x L k q a α := by
  unfold arcIntegrand; positivity
lemma vonMangoldtSum_add_one (x : ℕ) (α : ℝ) : vonMangoldtSum x (α + 1) = vonMangoldtSum x α := by
  unfold vonMangoldtSum
  exact 𝒢 rfl fun n _ => by
    rw [show eC ((n : ℝ) * (α + 1)) = eC ((n : ℝ) * α) from eC_periodic_nat n α]
lemma arcIntegrand_periodic (x L k q a : ℕ) : 𝔡 (arcIntegrand x L k q a) 1 := by
  intro α
  unfold arcIntegrand
  rw [vonMangoldtSum_add_one, show α + 1 - (a : ℝ) / q = (α - (a : ℝ) / q) + 1 by ring,
    geomArcSum_add_one, Gsum_add_one]
lemma majorArc_periodic (q a : ℕ) (Q : ℝ) (α : ℝ) : α + 1 ∈ majorArc q a Q ↔ α ∈ majorArc q a Q := by
  unfold majorArc
  simp only [ň]
  rw [show α + 1 - (a : ℝ) / q = (α - (a : ℝ) / q) + ((1 : ℤ) : ℝ) by push_cast; ring, distInt_add_int]
lemma arc_piece_le (x L k q a : ℕ) {Q : ℝ} (hΔ0 : 0 ≤ 1 / ((q : ℝ) * Q)) :
    ∫ α in Set.Icc (0 : ℝ) 1, (majorArc q a Q).indicator (arcIntegrand x L k q a) α ≤
      ∫ β in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)), arcIntegrand x L k q a ((a : ℝ) / q + β) := by
  set c : ℝ := (a : ℝ) / q
  set Δ : ℝ := 1 / ((q : ℝ) * Q) with hΔdef
  set F := arcIntegrand x L k q a
  have hF := continuous_arcIntegrand x L k q a
  have hF0 := arcIntegrand_nonneg x L k q a
  set g : ℝ → ℝ := (majorArc q a Q).indicator F with hg
  have hgper : 𝔡 g 1 := by
    intro α
    simp only [hg]
    by_cases h : α ∈ majorArc q a Q
    · rw [𝓋 ((majorArc_periodic q a Q α).mpr h), 𝓋 h]
      exact arcIntegrand_periodic x L k q a α
    · rw [𝓃 (fun h' => h ((majorArc_periodic q a Q α).mp h')), 𝓃 h]
  have hgint : ∀ s t : ℝ, IntervalIntegrable g volume s t := fun s t => by
    apply IntervalIntegrable.mono_fun (hF.intervalIntegrable s t)
    · exact (hF.measurable.indicator (measurableSet_majorArc q a Q)).aestronglyMeasurable
    · refine ae_of_all _ fun α => ?_
      simp only [hg, 𝓜]
      by_cases h : α ∈ majorArc q a Q
      · rw [𝓋 h]
      · rw [𝓃 h, abs_zero]; exact abs_nonneg _
  rw [𝓐, ← intervalIntegral.integral_of_le zero_le_one]
  have hshift : ∫ α in (0 : ℝ)..1, g α = ∫ α in (c - 1 / 2)..(c + 1 / 2), g α := by
    have := hgper.intervalIntegral_add_eq 0 (c - 1 / 2)
    rw [zero_add] at this; rw [this, show c - 1 / 2 + 1 = c + 1 / 2 by ring]
  rw [hshift]
  have hle : ∀ α ∈ Set.Icc (c - 1 / 2) (c + 1 / 2), g α ≤ (Set.Icc (c - Δ) (c + Δ)).indicator F α := by
    intro α hα
    simp only [hg]
    by_cases h : α ∈ majorArc q a Q
    · rw [𝓋 h]
      have hd : distInt (α - c) ≤ Δ := h
      have habs : |α - c| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hα.1], by linarith only [hα.2]⟩
      rw [distInt_eq_abs_of_le_half habs] at hd
      rw [𝓋 (Set.mem_Icc.mpr ⟨by linarith only [(abs_le.mp hd).1],
        by linarith only [(abs_le.mp hd).2]⟩)]
    · rw [𝓃 h]
      exact 𝕷 (fun α _ => hF0 α) α
  have hindint : ∀ s t : ℝ, IntervalIntegrable ((Set.Icc (c - Δ) (c + Δ)).indicator F) volume s t :=
    fun s t => by
      apply IntervalIntegrable.mono_fun (hF.intervalIntegrable s t)
      · exact (hF.measurable.indicator measurableSet_Icc).aestronglyMeasurable
      · refine ae_of_all _ fun α => ?_
        simp only [𝓜]
        by_cases h : α ∈ Set.Icc (c - Δ) (c + Δ)
        · rw [𝓋 h]
        · rw [𝓃 h, abs_zero]; exact abs_nonneg _
  have h1 := intervalIntegral.integral_mono_on (by linarith : c - 1 / 2 ≤ c + 1 / 2) (hgint _ _)
    (hindint _ _) hle
  refine h1.trans ?_
  rw [intervalIntegral.integral_of_le (by linarith), MeasureTheory.integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc]
  calc ∫ α in Set.Icc (c - Δ) (c + Δ) ∩ Set.Ioc (c - 1 / 2) (c + 1 / 2), F α
      ≤ ∫ α in Set.Icc (c - Δ) (c + Δ), F α :=
        setIntegral_mono_set hF.integrableOn_Icc (ae_of_all _ fun α => hF0 α)
          (ae_of_all _ 𝔋)
    _ = ∫ α in (c - Δ)..(c + Δ), F α := by
        rw [intervalIntegral.integral_of_le (by linarith), 𝓐]
    _ = _ := by
        rw [intervalIntegral.integral_comp_add_left (fun β => F β) c]
        congr 1
theorem err_integral_le_arcs {x P L k : ℕ} {Q : ℝ} (hQ : 2 * (P : ℝ) < Q) :
    ∫ α in Set.Icc (0 : ℝ) 1 ∩ majorArcs P Q,
        ‖(vonMangoldtSum x α - majorMain x P Q α) * (Gsum L α) ^ k‖ ^ 2 ≤
      ∑ q ∈ 𝒞 1 P, ∑ a ∈ unitsBelow q,
        ∫ β in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)), arcIntegrand x L k q a ((a : ℝ) / q + β) := by
  have hQ0 : 0 < Q := by have : (0 : ℝ) ≤ P := 𝒰 P; linarith
  have hpt : ∀ α ∈ Set.Icc (0 : ℝ) 1 ∩ majorArcs P Q,
      ‖(vonMangoldtSum x α - majorMain x P Q α) * (Gsum L α) ^ k‖ ^ 2 ≤
        ∑ q ∈ 𝒞 1 P, ∑ a ∈ unitsBelow q, (majorArc q a Q).indicator (arcIntegrand x L k q a) α := by
    intro α hα
    obtain ⟨q₀, hq₀, a₀, ha₀, hα₀⟩ := mem_majorArcs_iff.mp hα.2
    have hval : ‖(vonMangoldtSum x α - majorMain x P Q α) * (Gsum L α) ^ k‖ ^ 2 =
        (majorArc q₀ a₀ Q).indicator (arcIntegrand x L k q₀ a₀) α := by
      rw [𝓋 hα₀, majorMain_eq_on_arc hQ hq₀ ha₀ hα₀]
      unfold arcIntegrand
      rw [norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm k 2]
    rw [hval]
    have hnn : ∀ q ∈ 𝒞 1 P, ∀ a ∈ unitsBelow q,
        0 ≤ (majorArc q a Q).indicator (arcIntegrand x L k q a) α := fun q _ a _ => 𝕷 (fun β _ => arcIntegrand_nonneg x L k q a β) α
    calc (majorArc q₀ a₀ Q).indicator (arcIntegrand x L k q₀ a₀) α
        ≤ ∑ a ∈ unitsBelow q₀, (majorArc q₀ a Q).indicator (arcIntegrand x L k q₀ a) α := 𝔍 (f := fun a => (majorArc q₀ a Q).indicator (arcIntegrand x L k q₀ a) α)
            (fun a ha => hnn q₀ hq₀ a ha) ha₀
      _ ≤ _ := 𝔍 (f := fun q => ∑ a ∈ unitsBelow q,
            (majorArc q a Q).indicator (arcIntegrand x L k q a) α)
            (fun q hq => 𝒶 fun a ha => hnn q hq a ha) hq₀
  have hint_g : ∀ q a : ℕ, IntegrableOn ((majorArc q a Q).indicator (arcIntegrand x L k q a))
      (Set.Icc (0 : ℝ) 1) volume := fun q a =>
    ((continuous_arcIntegrand x L k q a).integrableOn_Icc).indicator (measurableSet_majorArc q a Q)
  have hmeasG : Measurable (fun α : ℝ => (Gsum L α) ^ k) := ((continuous_Gsum L).pow k).measurable
  have hintL : IntegrableOn (fun α => ‖(vonMangoldtSum x α - majorMain x P Q α) * (Gsum L α) ^ k‖ ^ 2)
      (Set.Icc (0 : ℝ) 1 ∩ majorArcs P Q) volume := by
    have hG : ∀ α, ‖(Gsum L α) ^ k‖ ≤ (L : ℝ) ^ k := fun α => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_Gsum_le L α) k
    refine integrableOn_of_bound_subset
      (f := fun α => ‖(vonMangoldtSum x α - majorMain x P Q α) * (Gsum L α) ^ k‖ ^ 2)
      (B := (((x : ℝ) * 𝒝 (x : ℝ) + (P : ℝ) ^ 2 * (x : ℝ)) * (L : ℝ) ^ k) ^ 2)
      ((((continuous_vonMangoldtSum x).measurable.sub (measurable_majorMain x P Q)).mul hmeasG).norm.pow_const 2)
      (fun α => ?_) 𝔋
    rw [abs_of_nonneg (sq_nonneg _), norm_mul]
    have hsub : ‖vonMangoldtSum x α - majorMain x P Q α‖ ≤
        (x : ℝ) * 𝒝 (x : ℝ) + (P : ℝ) ^ 2 * (x : ℝ) :=
      (norm_sub_le _ _).trans (add_le_add (norm_vonMangoldtSum_le x α) (norm_majorMain_le x P Q α))
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul hsub (hG α) (norm_nonneg _) (by
      have := 𝓡 x; positivity)) 2
  calc _ ≤ ∫ α in Set.Icc (0 : ℝ) 1 ∩ majorArcs P Q, ∑ q ∈ 𝒞 1 P, ∑ a ∈ unitsBelow q,
          (majorArc q a Q).indicator (arcIntegrand x L k q a) α :=
        setIntegral_mono_on hintL
          (integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun a _ => (hint_g q a).mono_set
            𝔋)
          (measurableSet_Icc.inter (measurableSet_majorArcs P Q)) hpt
    _ ≤ ∫ α in Set.Icc (0 : ℝ) 1, ∑ q ∈ 𝒞 1 P, ∑ a ∈ unitsBelow q,
          (majorArc q a Q).indicator (arcIntegrand x L k q a) α :=
        setIntegral_mono_set (integrable_finsetSum _ fun q _ => integrable_finsetSum _ fun a _ => hint_g q a)
          (ae_of_all _ fun α => 𝒶 fun q _ => 𝒶 fun a _ => 𝕷 (fun β _ => arcIntegrand_nonneg x L k q a β) α)
          (ae_of_all _ 𝔋)
    _ = ∑ q ∈ 𝒞 1 P, ∑ a ∈ unitsBelow q,
          ∫ α in Set.Icc (0 : ℝ) 1, (majorArc q a Q).indicator (arcIntegrand x L k q a) α := by
        rw [integral_finsetSum _ fun q _ => integrable_finsetSum _ fun a _ => hint_g q a]
        exact 𝒢 rfl fun q _ => integral_finsetSum _ fun a _ => hint_g q a
    _ ≤ _ := by
        refine 𝒩 fun q hq => 𝒩 fun a _ => ?_
        have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (𝒨.mp hq).1
        have hqP : (q : ℝ) ≤ P := by exact_mod_cast (𝒨.mp hq).2
        exact arc_piece_le x L k q a (by positivity)
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex
namespace Gallagher
noncomputable def gaussQ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℂ :=
  gaussSum χ 𝒵
lemma zmod_inv_mul {q : ℕ} {u v : ZMod q} (hu : IsUnit u) (hv : IsUnit v) :
    (u * v)⁻¹ = u⁻¹ * v⁻¹ := by
  obtain ⟨U, rfl⟩ := hu
  obtain ⟨V, rfl⟩ := hv
  rw [← Units.val_mul, 𝔺, 𝔺, 𝔺, mul_inv, Units.val_mul]
lemma eC_natDiv_eq_stdAddChar (q : ℕ) [NeZero q] (j : ℕ) :
    eC ((j : ℝ) / (q : ℝ)) = 𝒵 (j : ZMod q) := by
  have h := ZMod.stdAddChar_coe (N := q) (j : ℤ)
  push_cast at h
  rw [h]
  unfold eC
  congr 1
  push_cast
  ring
theorem stdAddChar_eq_sum_chars (q : ℕ) [NeZero q] {b : ZMod q} (hb : IsUnit b) :
    𝒵 b = (1 / (q.totient : ℂ)) *
      ∑ χ : DirichletCharacter ℂ q, χ b⁻¹ * gaussQ χ := by
  have hφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (𝓫.mpr (NeZero.pos q)).ne'
  have hsum : ∑ χ : DirichletCharacter ℂ q, χ b⁻¹ * gaussQ χ = (q.totient : ℂ) * 𝒵 b := by
    unfold gaussQ gaussSum
    simp_rw [𝒭]
    rw [𝓚]
    have hc : ∀ c : ZMod q, ∑ χ : DirichletCharacter ℂ q, χ b⁻¹ * (χ c * 𝒵 c) =
        (if b = c then (q.totient : ℂ) else 0) * 𝒵 c := by
      intro c
      rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb c, 𝓇]
      exact 𝒢 rfl fun χ _ => by ring
    rw [𝒢 rfl fun c _ => hc c]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, 𝓍, if_true]
  rw [hsum]; field_simp
theorem arc_char_decomp {q a : ℕ} [NeZero q] (ha : 𝒧 a q) (x : ℕ) (c : ℕ → ℂ) (β : ℝ) :
    ∑ n ∈ 𝒷 1 x, c n * eC (((a * n : ℕ) : ℝ) / (q : ℝ)) * eC ((n : ℝ) * β) =
      (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
          χ ((a : ZMod q)⁻¹) * gaussQ χ *
            ∑ n ∈ (𝒷 1 x).filter (fun n => 𝒧 n q),
              c n * χ ((n : ZMod q)⁻¹) * eC ((n : ℝ) * β) +
        ∑ n ∈ (𝒷 1 x).filter (fun n => ¬ 𝒧 n q),
          c n * eC (((a * n : ℕ) : ℝ) / (q : ℝ)) * eC ((n : ℝ) * β) := by
  rw [← 𝒱 (𝒷 1 x) (fun n => 𝒧 n q)]
  congr 1
  have hterm : ∀ n ∈ (𝒷 1 x).filter (fun n => 𝒧 n q),
      c n * eC (((a * n : ℕ) : ℝ) / (q : ℝ)) * eC ((n : ℝ) * β) =
        (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
          χ ((a : ZMod q)⁻¹) * gaussQ χ * (c n * χ ((n : ZMod q)⁻¹) * eC ((n : ℝ) * β)) := by
    intro n hn
    have hn' : 𝒧 n q := (𝒜.mp hn).2
    have hu : IsUnit ((a * n : ℕ) : ZMod q) :=
      (𝓈 _ q).mpr (Ă ha hn')
    rw [eC_natDiv_eq_stdAddChar q (a * n), stdAddChar_eq_sum_chars q hu]
    have hinv : ((a * n : ℕ) : ZMod q)⁻¹ = (a : ZMod q)⁻¹ * (n : ZMod q)⁻¹ := by
      push_cast
      exact zmod_inv_mul ((𝓈 a q).mpr ha) ((𝓈 n q).mpr hn')
    rw [hinv]
    simp only [𝒭, 𝓇]
    refine 𝒢 rfl fun χ _ => ?_
    rw [map_mul]; ring
  rw [𝒢 rfl hterm, ← 𝒭, 𝓚]
  congr 1
  refine 𝒢 rfl fun χ _ => ?_
  rw [𝒭]
end Gallagher
end
section
open Finset
open scoped BigOperators
namespace Gallagher
theorem star_stdAddChar_apply {q : ℕ} [NeZero q] (x : ZMod q) :
    star (𝒵 x) = 𝒵 (-x) := by
  have hq : 0 < ringChar (ZMod q) := by
    rw [ZMod.ringChar_zmod_n]
    exact 𝓀 (NeZero.ne q)
  simpa only [RCLike.star_def, AddChar.inv_apply] using
    (AddChar.starComp_apply hq (φ := 𝒵) x)
theorem stdAddCharOrthogonality {q : ℕ} [NeZero q] (x y : ZMod q) :
    (∑ a : ZMod q, star (𝒵 (x * a)) * 𝒵 (y * a)) =
      if x = y then (q : ℂ) else 0 := by
  have rearrange (a : ZMod q) : -(x * a) + y * a = a * (y - x) := by ring
  simp_rw [star_stdAddChar_apply, ← AddChar.map_add_eq_mul, rearrange]
  simpa [sub_eq_zero, eq_comm] using
    (AddChar.sum_mulShift (R := ZMod q) (R' := ℂ) (y - x) (ZMod.isPrimitive_stdAddChar q))
noncomputable def additiveTransform {q : ℕ} [NeZero q] (f : ZMod q → ℂ) (a : ZMod q) : ℂ :=
  ∑ x, f x * 𝒵 (x * a)
theorem additiveParseval {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ a : ZMod q, star (additiveTransform f a) * additiveTransform f a) =
      (q : ℂ) * ∑ x, star (f x) * f x := by
  classical
  unfold additiveTransform
  simp_rw [star_sum, star_mul, Fintype.sum_mul_sum]
  rw [𝓚]
  conv_lhs =>
    enter [2, x]
    rw [𝓚]
  have rearrange (a x y : ZMod q) :
      star (𝒵 (x * a)) * star (f x) * (f y * 𝒵 (y * a)) =
        (star (f x) * f y) * (star (𝒵 (x * a)) * 𝒵 (y * a)) := by
    ring
  simp_rw [rearrange]
  simp_rw [← 𝒭]
  simp_rw [stdAddCharOrthogonality]
  simp [mul_ite]
  rw [← 𝓇]
  ring
theorem dirichletCharacterEnergy {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) :
    (∑ x : ZMod q, star (chi x) * chi x) = (q.totient : ℂ) := by
  calc
    _ = ∑ x : ZMod q, (star chi * chi) x := by simp only [MulChar.star_apply, MulChar.mul_apply]
    _ = ∑ x : ZMod q, (1 : DirichletCharacter ℂ q) x := by rw [MulChar.star_eq_inv]; simp
    _ = _ := by
      rw [MulChar.sum_one_eq_card_units]
      norm_cast
      exact ZMod.card_units_eq_totient q
theorem gaussSumShiftParseval {q : ℕ} [NeZero q] (chi : DirichletCharacter ℂ q) :
    (∑ a : ZMod q, star (gaussSum chi ((𝒵).mulShift a)) *
        gaussSum chi ((𝒵).mulShift a)) = (q : ℂ) * (q.totient : ℂ) := by
  calc
    _ = ∑ a : ZMod q, star (additiveTransform (fun x => chi x) a) *
          additiveTransform (fun x => chi x) a := by
      simp only [additiveTransform, gaussSum, AddChar.mulShift_apply, mul_comm]
    _ = (q : ℂ) * ∑ x : ZMod q, star (chi x) * chi x := additiveParseval (fun x => chi x)
    _ = _ := by rw [dirichletCharacterEnergy]
theorem gaussSumShiftEnergy_of_isPrimitive {q : ℕ} [NeZero q]
    {chi : DirichletCharacter ℂ q} (hchi : DirichletCharacter.IsPrimitive chi) :
    (∑ a : ZMod q, star (gaussSum chi ((𝒵).mulShift a)) *
        gaussSum chi ((𝒵).mulShift a)) =
      (q.totient : ℂ) * (star (gaussSum chi 𝒵) * gaussSum chi 𝒵) := by
  simp_rw [gaussSum_mulShift_of_isPrimitive 𝒵 hchi]
  simp_rw [star_mul]
  have rearrange (a : ZMod q) :
      star (gaussSum chi 𝒵) * star (chi⁻¹ a) * (chi⁻¹ a * gaussSum chi 𝒵) =
        (star (chi⁻¹ a) * chi⁻¹ a) * (star (gaussSum chi 𝒵) * gaussSum chi 𝒵) := by
    ring
  simp_rw [rearrange]
  rw [← 𝓇]
  rw [dirichletCharacterEnergy (chi := chi⁻¹)]
theorem gaussSum_star_mul_self_of_isPrimitive {q : ℕ} [NeZero q]
    {chi : DirichletCharacter ℂ q} (hchi : DirichletCharacter.IsPrimitive chi) :
    star (gaussSum chi 𝒵) * gaussSum chi 𝒵 = (q : ℂ) := by
  have htotient : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (𝓫.mpr (NeZero.pos q)).ne'
  apply mul_left_cancel₀ htotient
  calc
    (q.totient : ℂ) * (star (gaussSum chi 𝒵) * gaussSum chi 𝒵) =
      ∑ a : ZMod q, star (gaussSum chi ((𝒵).mulShift a)) *
        gaussSum chi ((𝒵).mulShift a) := (gaussSumShiftEnergy_of_isPrimitive hchi).symm
    _ = (q : ℂ) * (q.totient : ℂ) := gaussSumShiftParseval chi
    _ = (q.totient : ℂ) * (q : ℂ) := by ring
theorem norm_gaussSum_stdAddChar_sq {q : ℕ} [NeZero q]
    {chi : DirichletCharacter ℂ q} (hchi : DirichletCharacter.IsPrimitive chi) :
    ‖gaussSum chi 𝒵‖ ^ 2 = (q : ℝ) := by
  rw [← 𝖟]
  apply ą
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  simpa only [RCLike.star_def] using gaussSum_star_mul_self_of_isPrimitive hchi
theorem norm_gaussSum_stdAddChar {q : ℕ} [NeZero q]
    {chi : DirichletCharacter ℂ q} (hchi : DirichletCharacter.IsPrimitive chi) :
    ‖gaussSum chi 𝒵‖ = 𝒤 (q : ℝ) := by
  rw [← norm_gaussSum_stdAddChar_sq hchi, 𝕏 (norm_nonneg _)]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex
namespace Gallagher
lemma sum_zmod_eq_sum_range (q : ℕ) [NeZero q] (f : ZMod q → ℂ) :
    ∑ a : ZMod q, f a = ∑ a ∈ 𝒥 q, f (a : ZMod q) := by
  refine 𝕣 (fun a _ => a.val) (fun n _ => (n : ZMod q)) (fun a _ => ?_)
    (fun n _ => 𝓍 _) (fun a _ => ?_) (fun n hn => ?_) (fun a _ => ?_)
  · exact 𝒻.mpr (ZMod.val_lt a)
  · exact 𝕰 a
  · exact ZMod.val_cast_of_lt (𝒻.mp hn)
  · rw [𝕰]
lemma gaussQ_eq_sum_range {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    gaussQ χ = ∑ a ∈ 𝒥 q, χ (a : ZMod q) * eC ((a : ℝ) / (q : ℝ)) := by
  unfold gaussQ gaussSum
  rw [sum_zmod_eq_sum_range]
  exact 𝒢 rfl fun a _ => by rw [eC_natDiv_eq_stdAddChar]
lemma sum_moebius_divisors_eq (n : ℕ) :
    ∑ d ∈ n.divisors, ((𝒬 d : ℤ) : ℂ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) 𝕎
  simp only [ArithmeticFunction.coe_mul_zeta_apply, 𝕪] at h
  rw [← Int.cast_sum, h]
  split_ifs <;> simp
lemma sum_range_mul_split (f : ℕ → ℂ) (r t : ℕ) :
    ∑ b ∈ 𝒥 (r * t), f b = ∑ j ∈ 𝒥 t, ∑ b ∈ 𝒥 r, f (r * j + b) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Ĕ]
lemma inner_gauss_sum {r t : ℕ} [NeZero r] (ht : 1 ≤ t) (ξ : DirichletCharacter ℂ r) :
    ∑ b ∈ 𝒥 (r * t), ξ (b : ZMod r) * eC ((b : ℝ) / ((r * t : ℕ) : ℝ)) =
      if t = 1 then gaussQ ξ else 0 := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast NeZero.pos r
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  rw [sum_range_mul_split, 𝓚]
  have hterm : ∀ b ∈ 𝒥 r, ∑ j ∈ 𝒥 t,
      ξ ((r * j + b : ℕ) : ZMod r) * eC (((r * j + b : ℕ) : ℝ) / ((r * t : ℕ) : ℝ)) =
      ξ (b : ZMod r) * eC ((b : ℝ) / ((r * t : ℕ) : ℝ)) * (if t = 1 then 1 else 0) := by
    intro b _
    have hξ : ∀ j : ℕ, ξ ((r * j + b : ℕ) : ZMod r) = ξ (b : ZMod r) := fun j => by
      congr 1; push_cast; simp
    simp_rw [hξ]
    have he : ∀ j : ℕ, eC (((r * j + b : ℕ) : ℝ) / ((r * t : ℕ) : ℝ)) =
        eC ((b : ℝ) / ((r * t : ℕ) : ℝ)) * eC (((1 : ℤ) : ℝ) * (j : ℝ) / (t : ℝ)) := fun j => by
      rw [← eC_add]; congr 1; push_cast; field_simp; ring
    simp_rw [he, ← 𝒭]
    rw [eC_sum_range ht 1]
    have : ((t : ℤ) ∣ 1) ↔ t = 1 := by
      constructor
      · intro h; have := Į (by positivity) h; exact_mod_cast this
      · rintro rfl; simp
    by_cases h1 : t = 1
    · rw [if_pos (this.mpr h1), if_pos h1, h1]; push_cast; ring
    · rw [if_neg (fun h => h1 (this.mp h)), if_neg h1]; ring
  rw [𝒢 rfl hterm, ← 𝓇]
  by_cases h1 : t = 1
  · subst h1
    rw [if_pos rfl, if_pos rfl, mul_one, gaussQ_eq_sum_range]
    exact 𝒢 rfl fun b _ => by push_cast; rw [mul_one]
  · rw [if_neg h1, if_neg h1, mul_zero]
theorem gaussQ_changeLevel {r s : ℕ} [NeZero r] [NeZero s] (ξ : DirichletCharacter ℂ r) :
    have : NeZero (r * s) := ⟨Nat.mul_ne_zero (NeZero.ne r) (NeZero.ne s)⟩
    gaussQ (DirichletCharacter.changeLevel (Dvd.intro s rfl) ξ) =
      ((𝒬 s : ℤ) : ℂ) * ξ (s : ZMod r) * gaussQ ξ := by
  intro _inst
  set χ := DirichletCharacter.changeLevel (Dvd.intro s rfl) ξ with hχ
  have hs1 : 1 ≤ s := NeZero.pos s
  have hr1 : 1 ≤ r := NeZero.pos r
  have hχa : ∀ a : ℕ, χ (a : ZMod (r * s)) =
      ξ (a : ZMod r) * ∑ d ∈ (Nat.gcd a s).divisors, ((𝒬 d : ℤ) : ℂ) := by
    intro a
    rw [sum_moebius_divisors_eq]
    by_cases hcop : 𝒧 a (r * s)
    · have hcopZ : IsCoprime (a : ℤ) ((r * s : ℕ) : ℤ) := 𝔬.mpr hcop
      have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd' ξ (Dvd.intro s rfl) hcopZ
      push_cast at h1
      rw [hχ, h1, if_pos (𝕮 hcop), mul_one]
    · rw [MulChar.map_nonunit _ (by rwa [𝓈])]
      by_cases hs : Nat.gcd a s = 1
      · rw [if_pos hs, mul_one]
        have hnr : ¬ 𝒧 a r := fun h => hcop (𝒧.mul_right h hs)
        rw [MulChar.map_nonunit _ (by rwa [𝓈])]
      · rw [if_neg hs, mul_zero]
  rw [gaussQ_eq_sum_range]
  simp_rw [hχa, 𝒭, 𝓇]
  have hswap : ∑ a ∈ 𝒥 (r * s), ∑ d ∈ (Nat.gcd a s).divisors,
      ξ (a : ZMod r) * ((𝒬 d : ℤ) : ℂ) * eC ((a : ℝ) / ((r * s : ℕ) : ℝ)) =
      ∑ d ∈ s.divisors, ((𝒬 d : ℤ) : ℂ) *
        ∑ a ∈ (𝒥 (r * s)).filter (fun a => d ∣ a),
          ξ (a : ZMod r) * eC ((a : ℝ) / ((r * s : ℕ) : ℝ)) := by
    rw [𝔀]
    simp_rw [𝒭]
    rw [𝔀]
    refine 𝕣 (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [𝓔, 𝒻, 𝒸, 𝒜] at hp ⊢
      obtain ⟨ha, hd, hg⟩ := hp
      exact ⟨⟨(hd.trans (Nat.gcd_dvd_right _ _)), by omega⟩, ha, hd.trans (Nat.gcd_dvd_left _ _)⟩
    · intro p hp
      simp only [𝓔, 𝒻, 𝒸, 𝒜] at hp ⊢
      obtain ⟨⟨hds, hs0⟩, ha, hda⟩ := hp
      exact ⟨ha, ķ hda hds, by
        have := ē p.2 (show 0 < s by omega); omega⟩
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; simp only; ring
  rw [hswap]
  have hd_term : ∀ d ∈ s.divisors,
      ∑ a ∈ (𝒥 (r * s)).filter (fun a => d ∣ a),
        ξ (a : ZMod r) * eC ((a : ℝ) / ((r * s : ℕ) : ℝ)) =
      ξ (d : ZMod r) * (if s / d = 1 then gaussQ ξ else 0) := by
    intro d hd
    have hd0 : 0 < d := 𝔛 hd
    obtain ⟨t, ht⟩ := (𝒸.mp hd).1
    have ht1 : 1 ≤ t := by
      rcases 𝓹 t with h | h
      · rw [h, mul_zero] at ht; omega
      · exact h
    have : NeZero t := ⟨by omega⟩
    have hset : (𝒥 (r * s)).filter (fun a => d ∣ a) =
        (𝒥 (r * t)).image (fun b => d * b) := by
      ext a
      simp only [𝒜, 𝒻, 𝔅]
      constructor
      · rintro ⟨ha, b, rfl⟩
        refine ⟨b, ?_, rfl⟩
        have : d * b < d * (r * t) := by rw [ht] at ha; linarith [ha]
        exact ď this
      · rintro ⟨b, hb, rfl⟩
        refine ⟨?_, dvd_mul_right d b⟩
        rw [ht]
        calc d * b < d * (r * t) := Ċ hb hd0
          _ = r * (d * t) := by ring
    rw [hset, 𝓛 (fun b1 _ b2 _ h => 𝓳 hd0 h)]
    have hterm : ∀ b ∈ 𝒥 (r * t),
        ξ ((d * b : ℕ) : ZMod r) * eC (((d * b : ℕ) : ℝ) / ((r * s : ℕ) : ℝ)) =
          ξ (d : ZMod r) * (ξ (b : ZMod r) * eC ((b : ℝ) / ((r * t : ℕ) : ℝ))) := by
      intro b _
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      have hrR : (r : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne r)
      have htR : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
      rw [show ((d * b : ℕ) : ZMod r) = (d : ZMod r) * (b : ZMod r) by push_cast; ring, map_mul]
      have : ((d * b : ℕ) : ℝ) / ((r * s : ℕ) : ℝ) = (b : ℝ) / ((r * t : ℕ) : ℝ) := by
        rw [ht]; push_cast; field_simp
      rw [this]; ring
    rw [𝒢 rfl hterm, ← 𝒭, inner_gauss_sum ht1 ξ]
    have hsd : s / d = t := by rw [ht]; exact 𝓺 t hd0
    rw [hsd]
  rw [𝒢 rfl fun d hd => by rw [hd_term d hd]]
  rw [𝓾 s]
  · rw [Nat.div_self (by omega), if_pos rfl]; ring
  · intro d hd hne
    have hd0 : 0 < d := 𝔛 hd
    have hdvd := (𝒸.mp hd).1
    have : s / d ≠ 1 := by
      intro h
      apply hne
      have := ń hdvd
      rw [h, one_mul] at this
      exact this
    rw [if_neg this]; ring
  · intro h; exact absurd (ī s (by omega)) h
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex
namespace Gallagher
theorem gaussQ_one (q : ℕ) [NeZero q] :
    gaussQ (1 : DirichletCharacter ℂ q) = ((𝒬 q : ℤ) : ℂ) := by
  have hq1 : 1 ≤ q := NeZero.pos q
  rw [gaussQ_eq_sum_range]
  have h1 : ∀ a ∈ 𝒥 q, (1 : DirichletCharacter ℂ q) (a : ZMod q) * eC ((a : ℝ) / (q : ℝ)) =
      ∑ d ∈ (Nat.gcd a q).divisors, ((𝒬 d : ℤ) : ℂ) * eC ((a : ℝ) / (q : ℝ)) := by
    intro a _
    rw [← 𝓇, sum_moebius_divisors_eq]
    by_cases hcop : 𝒧 a q
    · have hu : IsUnit (a : ZMod q) := (𝓈 a q).mpr hcop
      rw [MulChar.one_apply hu, if_pos hcop]
    · rw [MulChar.map_nonunit _ (by rwa [𝓈]), if_neg hcop]
  rw [𝒢 rfl h1]
  have hswap : ∑ a ∈ 𝒥 q, ∑ d ∈ (Nat.gcd a q).divisors,
      ((𝒬 d : ℤ) : ℂ) * eC ((a : ℝ) / (q : ℝ)) =
      ∑ d ∈ q.divisors, ((𝒬 d : ℤ) : ℂ) *
        ∑ a ∈ (𝒥 q).filter (fun a => d ∣ a), eC ((a : ℝ) / (q : ℝ)) := by
    rw [𝔀]
    simp_rw [𝒭]
    rw [𝔀]
    refine 𝕣 (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      simp only [𝓔, 𝒻, 𝒸, 𝒜] at hp ⊢
      obtain ⟨ha, hd, hg⟩ := hp
      exact ⟨⟨hd.trans (Nat.gcd_dvd_right _ _), by omega⟩, ha, hd.trans (Nat.gcd_dvd_left _ _)⟩
    · intro p hp
      simp only [𝓔, 𝒻, 𝒸, 𝒜] at hp ⊢
      obtain ⟨⟨hds, hs0⟩, ha, hda⟩ := hp
      exact ⟨ha, ķ hda hds, by
        have := ē p.2 (show 0 < q by omega); omega⟩
    · intro p _; rfl
    · intro p _; rfl
    · intro p _; rfl
  rw [hswap]
  have hd_term : ∀ d ∈ q.divisors,
      ∑ a ∈ (𝒥 q).filter (fun a => d ∣ a), eC ((a : ℝ) / (q : ℝ)) =
        if q / d = 1 then 1 else 0 := by
    intro d hd
    have hd0 : 0 < d := 𝔛 hd
    obtain ⟨t, ht⟩ := (𝒸.mp hd).1
    have ht1 : 1 ≤ t := by
      rcases 𝓹 t with h | h
      · rw [h, mul_zero] at ht; omega
      · exact h
    have hset : (𝒥 q).filter (fun a => d ∣ a) = (𝒥 t).image (fun b => d * b) := by
      ext a
      simp only [𝒜, 𝒻, 𝔅]
      constructor
      · rintro ⟨ha, b, rfl⟩
        exact ⟨b, ď (by rw [ht] at ha; exact ha), rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨by rw [ht]; exact Ċ hb hd0, dvd_mul_right d b⟩
    rw [hset, 𝓛 (fun b1 _ b2 _ h => 𝓳 hd0 h)]
    have he : ∀ b ∈ 𝒥 t, eC (((d * b : ℕ) : ℝ) / (q : ℝ)) =
        eC (((1 : ℤ) : ℝ) * (b : ℝ) / (t : ℝ)) := by
      intro b _
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0.ne'
      have htR : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
      congr 1; rw [ht]; push_cast; field_simp
    rw [𝒢 rfl he, eC_sum_range ht1 1]
    have hqd : q / d = t := by rw [ht]; exact 𝓺 t hd0
    rw [hqd]
    by_cases h1 : t = 1
    · rw [if_pos (by rw [h1]; simp), if_pos h1, h1]; simp
    · rw [if_neg, if_neg h1]
      intro hdvd
      have := Į (by positivity) hdvd
      exact h1 (by exact_mod_cast this)
  rw [𝒢 rfl fun d hd => by rw [hd_term d hd]]
  rw [𝓾 q]
  · rw [Nat.div_self (by omega), if_pos rfl, mul_one]
  · intro d hd hne
    have hdvd := (𝒸.mp hd).1
    have : q / d ≠ 1 := by
      intro h; apply hne
      have := ń hdvd
      rw [h, one_mul] at this; exact this
    rw [if_neg this, mul_zero]
  · intro h; exact absurd (ī q (by omega)) h
noncomputable def Uchar (x q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (β : ℝ) : ℂ :=
  ∑ n ∈ (𝒷 1 x).filter (fun n => 𝒧 n q),
      (𝒦 n : ℂ) * χ ((n : ZMod q)⁻¹) * eC ((n : ℝ) * β) -
    (if χ = 1 then geomArcSum x β else 0)
noncomputable def E0max (x q : ℕ) : ℝ :=
  ∑ n ∈ (𝒷 1 x).filter (fun n => ¬ 𝒧 n q), 𝒦 n
noncomputable def errRt (x q : ℕ) [NeZero q] (β : ℝ) : ℝ :=
  (1 / (q.totient : ℝ)) * ∑ χ : DirichletCharacter ℂ q, ‖gaussQ χ‖ * ‖Uchar x q χ β‖ + E0max x q
noncomputable def Wq (k L q : ℕ) : ℝ :=
  ∑ n ∈ (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => (q : ℤ) ∣ n), (rkk k L n : ℝ)
lemma vonMangoldtSum_arc (x q a : ℕ) (β : ℝ) :
    vonMangoldtSum x ((a : ℝ) / (q : ℝ) + β) =
      ∑ n ∈ 𝒷 1 x, (𝒦 n : ℂ) *
        eC (((a * n : ℕ) : ℝ) / (q : ℝ)) * eC ((n : ℝ) * β) := by
  unfold vonMangoldtSum
  refine 𝒢 rfl fun n _ => ?_
  rw [mul_assoc, ← eC_add]
  congr 2; push_cast; ring
theorem arc_err_decomp {x q a : ℕ} [NeZero q] (ha : 𝒧 a q) (β : ℝ) :
    vonMangoldtSum x ((a : ℝ) / (q : ℝ) + β) - mainC q * geomArcSum x β =
      (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q,
          χ ((a : ZMod q)⁻¹) * gaussQ χ * Uchar x q χ β +
        ∑ n ∈ (𝒷 1 x).filter (fun n => ¬ 𝒧 n q),
          (𝒦 n : ℂ) * eC (((a * n : ℕ) : ℝ) / (q : ℝ)) * eC ((n : ℝ) * β) := by
  rw [vonMangoldtSum_arc, arc_char_decomp ha x (fun n => (𝒦 n : ℂ)) β]
  have hφ : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (𝓫.mpr (NeZero.pos q)).ne'
  have hmain : mainC q * geomArcSum x β =
      (1 / (q.totient : ℂ)) * ((1 : DirichletCharacter ℂ q) ((a : ZMod q)⁻¹) *
        gaussQ (1 : DirichletCharacter ℂ q) * geomArcSum x β) := by
    have hu : IsUnit ((a : ZMod q)⁻¹) := by
      obtain ⟨u, hu⟩ := (𝓈 a q).mpr ha
      rw [← hu, 𝔺]; exact Units.isUnit _
    rw [MulChar.one_apply hu, gaussQ_one, one_mul]
    unfold mainC; push_cast; field_simp
  have hsplit : ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * gaussQ χ * Uchar x q χ β =
      ∑ χ : DirichletCharacter ℂ q, χ ((a : ZMod q)⁻¹) * gaussQ χ *
        ∑ n ∈ (𝒷 1 x).filter (fun n => 𝒧 n q),
          (𝒦 n : ℂ) * χ ((n : ZMod q)⁻¹) * eC ((n : ℝ) * β) -
      (1 : DirichletCharacter ℂ q) ((a : ZMod q)⁻¹) * gaussQ (1 : DirichletCharacter ℂ q) * geomArcSum x β := by
    unfold Uchar
    simp_rw [mul_sub, 𝔝]
    congr 1
    rw [𝓾 (1 : DirichletCharacter ℂ q)]
    · rw [if_pos rfl]
    · intro χ _ hχ; rw [if_neg hχ, mul_zero]
    · intro h; exact absurd (𝓍 _) h
  rw [hsplit, hmain]
  ring
lemma norm_arc_err_le {x q a : ℕ} [NeZero q] (ha : 𝒧 a q) (β : ℝ) :
    ‖vonMangoldtSum x ((a : ℝ) / (q : ℝ) + β) - mainC q * geomArcSum x β‖ ≤ errRt x q β := by
  rw [arc_err_decomp ha β]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    have h1 : ‖(1 / (q.totient : ℂ))‖ = 1 / (q.totient : ℝ) := by
      rw [norm_div, norm_one, 𝔥]
    rw [h1]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (norm_sum_le _ _).trans (𝒩 fun χ _ => ?_)
    rw [norm_mul, norm_mul]
    have hχ : ‖χ ((a : ZMod q)⁻¹)‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    calc ‖χ ((a : ZMod q)⁻¹)‖ * ‖gaussQ χ‖ * ‖Uchar x q χ β‖ ≤ 1 * ‖gaussQ χ‖ * ‖Uchar x q χ β‖ := by
          gcongr
      _ = _ := by ring
  · unfold E0max
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    push_cast
    refine 𝒢 rfl fun n _ => ?_
    rw [norm_mul, norm_mul, norm_eC, norm_eC, mul_one, mul_one, 𝓱, 𝓜,
      abs_of_nonneg 𝒺]
lemma sum_Gsum_pow_range_le (k L q : ℕ) (hq : 1 ≤ q) (β : ℝ) :
    ∑ a ∈ 𝒥 q, ‖Gsum L ((a : ℝ) / (q : ℝ) + β)‖ ^ (2 * k) ≤ (q : ℝ) * Wq k L q := by
  have hc : ((∑ a ∈ 𝒥 q, ‖Gsum L ((a : ℝ) / (q : ℝ) + β)‖ ^ (2 * k) : ℝ) : ℂ) =
      ∑ n ∈ 𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L), (rkk k L n : ℂ) * eC ((n : ℝ) * β) *
        (if (q : ℤ) ∣ n then (q : ℂ) else 0) := by
    rw [Complex.ofReal_sum]
    simp_rw [norm_Gsum_pow_sq_eq_rkk]
    rw [𝓚]
    refine 𝒢 rfl fun n _ => ?_
    rw [← eC_sum_range hq n, 𝒭]
    refine 𝒢 rfl fun a _ => ?_
    rw [mul_assoc, ← eC_add]
    congr 2; ring
  have hnn : 0 ≤ ∑ a ∈ 𝒥 q, ‖Gsum L ((a : ℝ) / (q : ℝ) + β)‖ ^ (2 * k) := 𝒶 fun _ _ => by positivity
  have h1 := congrArg norm hc
  rw [𝓱, 𝓜, abs_of_nonneg hnn] at h1
  rw [h1]
  unfold Wq
  rw [𝒭, ← 𝒱
    (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)) (fun n => (q : ℤ) ∣ n)]
  refine (norm_add_le _ _).trans ?_
  have hz : ‖∑ n ∈ (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => ¬ (q : ℤ) ∣ n),
      (rkk k L n : ℂ) * eC ((n : ℝ) * β) * (if (q : ℤ) ∣ n then (q : ℂ) else 0)‖ = 0 := by
    rw [𝓄 fun n hn => by rw [if_neg (𝒜.mp hn).2, mul_zero], norm_zero]
  rw [hz, add_zero]
  refine (norm_sum_le _ _).trans (le_of_eq (𝒢 rfl fun n hn => ?_))
  rw [if_pos (𝒜.mp hn).2, norm_mul, norm_mul, norm_eC, mul_one, 𝔥, 𝔥]
  ring
theorem sum_arcIntegrand_le {x L k q : ℕ} [NeZero q] (β : ℝ) :
    ∑ a ∈ unitsBelow q, arcIntegrand x L k q a ((a : ℝ) / (q : ℝ) + β) ≤
      errRt x q β ^ 2 * ((q : ℝ) * Wq k L q) := by
  have hq1 : 1 ≤ q := NeZero.pos q
  have hR0 : 0 ≤ errRt x q β := by
    unfold errRt E0max
    have : 0 ≤ ∑ n ∈ (𝒷 1 x).filter (fun n => ¬ 𝒧 n q), 𝒦 n := 𝒶 fun _ _ => 𝒺
    positivity
  calc ∑ a ∈ unitsBelow q, arcIntegrand x L k q a ((a : ℝ) / (q : ℝ) + β)
      ≤ ∑ a ∈ unitsBelow q, errRt x q β ^ 2 * ‖Gsum L ((a : ℝ) / (q : ℝ) + β)‖ ^ (2 * k) := by
        refine 𝒩 fun a ha => ?_
        unfold arcIntegrand
        have hcop : 𝒧 a q := (𝒜.mp ha).2
        rw [show (a : ℝ) / q + β - (a : ℝ) / q = β by ring]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (norm_arc_err_le hcop β) 2) (by positivity)
    _ = errRt x q β ^ 2 * ∑ a ∈ unitsBelow q, ‖Gsum L ((a : ℝ) / (q : ℝ) + β)‖ ^ (2 * k) := by
        rw [𝒭]
    _ ≤ errRt x q β ^ 2 * ∑ a ∈ 𝒥 q, ‖Gsum L ((a : ℝ) / (q : ℝ) + β)‖ ^ (2 * k) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact 𝒣 (𝔎 _ _) fun _ _ _ => by positivity
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_Gsum_pow_range_le k L q hq1 β) (by positivity)
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex
namespace Gallagher
noncomputable def primChars (q : ℕ) : Finset (DirichletCharacter ℂ q) :=
  𝓂.filter DirichletCharacter.IsPrimitive
theorem primitive_sigma_eq_of_lift_eq {d e N : ℕ} [NeZero N] (hd : d ∣ N) (he : e ∣ N)
    (chi : DirichletCharacter ℂ d) (psi : DirichletCharacter ℂ e)
    (hchi : chi.IsPrimitive) (hpsi : psi.IsPrimitive)
    (h : DirichletCharacter.changeLevel hd chi = DirichletCharacter.changeLevel he psi) :
    (Sigma.mk d chi : Σ q : ℕ, DirichletCharacter ℂ q) = Sigma.mk e psi := by
  have hConductor := congrArg (fun eta : DirichletCharacter ℂ N => eta.conductor) h
  rw [DirichletCharacter.conductor_changeLevel, DirichletCharacter.conductor_changeLevel] at hConductor
  rw [(DirichletCharacter.isPrimitive_def chi).mp hchi,
    (DirichletCharacter.isPrimitive_def psi).mp hpsi] at hConductor
  subst e
  have hChar := DirichletCharacter.changeLevel_injective hd h
  cases hChar
  rfl
theorem primitiveCharacter_sigma_changeLevel_eq {d N : ℕ} [NeZero N] (hd : d ∣ N)
    (chi : DirichletCharacter ℂ d) (hchi : chi.IsPrimitive) :
    (Sigma.mk (DirichletCharacter.changeLevel hd chi).conductor
      (DirichletCharacter.changeLevel hd chi).primitiveCharacter : Σ q : ℕ, DirichletCharacter ℂ q) =
        Sigma.mk d chi :=
  primitive_sigma_eq_of_lift_eq
    (DirichletCharacter.changeLevel hd chi).conductor_dvd_level hd
    (DirichletCharacter.changeLevel hd chi).primitiveCharacter chi
    (DirichletCharacter.changeLevel hd chi).primitiveCharacter_isPrimitive hchi
    (DirichletCharacter.changeLevel hd chi).changeLevel_primitiveCharacter
theorem sum_chars_eq_sum_primitive {N : ℕ} [NeZero N] (F : (q : ℕ) → DirichletCharacter ℂ q → ℝ) :
    ∑ chi : DirichletCharacter ℂ N, F chi.conductor chi.primitiveCharacter =
      ∑ q ∈ N.divisors, ∑ ξ ∈ primChars q, F q ξ := by
  symm
  rw [𝔀]
  refine 𝖛
    (fun p hp => DirichletCharacter.changeLevel (𝒪 (𝓔.mp hp).1) p.2)
    (fun _ _ => 𝓍 _) ?inj ?surj ?weight
  case inj =>
    intro p hp q hq h
    exact primitive_sigma_eq_of_lift_eq _ _ p.2 q.2
      (𝒜.mp (𝓔.mp hp).2).2
      (𝒜.mp (𝓔.mp hq).2).2 h
  case surj =>
    intro chi _
    exact ⟨Sigma.mk chi.conductor chi.primitiveCharacter,
      𝓔.mpr ⟨𝒸.mpr ⟨chi.conductor_dvd_level, NeZero.ne N⟩,
        𝒜.mpr ⟨𝓍 _, chi.primitiveCharacter_isPrimitive⟩⟩,
      chi.changeLevel_primitiveCharacter⟩
  case weight =>
    intro p hp
    exact (congrArg (fun z : Σ q : ℕ, DirichletCharacter ℂ q => F z.1 z.2)
      (primitiveCharacter_sigma_changeLevel_eq (𝒪 (𝓔.mp hp).1) p.2
        (𝒜.mp (𝓔.mp hp).2).2)).symm
theorem gaussQ_changeLevel' {r q : ℕ} [NeZero r] [NeZero q] (h : r ∣ q) (ξ : DirichletCharacter ℂ r) :
    gaussQ (DirichletCharacter.changeLevel h ξ) =
      ((𝒬 (q / r) : ℤ) : ℂ) * ξ ((q / r : ℕ) : ZMod r) * gaussQ ξ := by
  obtain ⟨s, rfl⟩ := h
  have hs : NeZero s := ⟨fun hs0 => NeZero.ne (r * s) (by rw [hs0, mul_zero])⟩
  have hrs : r * s / r = s := 𝓺 s (NeZero.pos r)
  rw [hrs]
  exact gaussQ_changeLevel ξ
theorem norm_gaussQ_le_primitive {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    haveI : NeZero χ.conductor := ⟨fun h => NeZero.ne q (𝕥 (h ▸ χ.conductor_dvd_level))⟩
    ‖gaussQ χ‖ ≤ |((𝒬 (q / χ.conductor) : ℤ) : ℝ)| *
      ‖χ.primitiveCharacter ((q / χ.conductor : ℕ) : ZMod χ.conductor)‖ * 𝒤 (χ.conductor : ℝ) := by
  have : NeZero χ.conductor :=
    ⟨fun h => NeZero.ne q (𝕥 (h ▸ χ.conductor_dvd_level))⟩
  conv_lhs => rw [← χ.changeLevel_primitiveCharacter]
  rw [gaussQ_changeLevel', norm_mul, norm_mul]
  have h1 : ‖((𝒬 (q / χ.conductor) : ℤ) : ℂ)‖ =
      |((𝒬 (q / χ.conductor) : ℤ) : ℝ)| := by
    rw [← Complex.ofReal_intCast, 𝓱, 𝓜]
  have h2 : ‖gaussQ χ.primitiveCharacter‖ = 𝒤 (χ.conductor : ℝ) :=
    norm_gaussSum_stdAddChar χ.primitiveCharacter_isPrimitive
  rw [h1, h2]
lemma norm_gaussQ_le_sqrt {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ‖gaussQ χ‖ ≤ 𝒤 (q : ℝ) := by
  refine (norm_gaussQ_le_primitive χ).trans ?_
  have hμ : |((𝒬 (q / χ.conductor) : ℤ) : ℝ)| ≤ 1 := by
    rw [← ħ]; exact_mod_cast 𝕔
  have hξ := DirichletCharacter.norm_le_one χ.primitiveCharacter ((q / χ.conductor : ℕ) : ZMod χ.conductor)
  have hr : 𝒤 (χ.conductor : ℝ) ≤ 𝒤 (q : ℝ) := 𝔣 (by exact_mod_cast 𝓌 (NeZero.pos q) χ.conductor_dvd_level)
  calc _ ≤ 1 * 1 * 𝒤 (q : ℝ) := by gcongr
    _ = _ := by ring
lemma char_inv_eq_conj {q : ℕ} (χ : DirichletCharacter ℂ q) {u : ZMod q} (hu : IsUnit u) :
    χ u⁻¹ = (starRingEnd ℂ) (χ u) := by
  obtain ⟨U, rfl⟩ := hu
  rw [𝔺]
  have h1 : χ (↑U⁻¹ : ZMod q) * χ (U : ZMod q) = 1 := by
    rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
  have hn : ‖χ (U : ZMod q)‖ = 1 := DirichletCharacter.unit_norm_eq_one χ U
  have hne : χ (U : ZMod q) ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
  have h2 : (starRingEnd ℂ) (χ (U : ZMod q)) * χ (U : ZMod q) = 1 := by
    rw [mul_comm, 𝕜, 𝖟, hn]; norm_num
  exact mul_right_cancel₀ hne (h1.trans h2.symm)
lemma changeLevel_inv_apply {r q : ℕ} [NeZero r] [NeZero q] (h : r ∣ q) (ξ : DirichletCharacter ℂ r)
    {n : ℕ} (hn : 𝒧 n q) :
    DirichletCharacter.changeLevel h ξ ((n : ZMod q)⁻¹) = ξ ((n : ZMod r)⁻¹) := by
  have hnq : IsUnit (n : ZMod q) := (𝓈 n q).mpr hn
  have hnr : IsUnit (n : ZMod r) :=
    (𝓈 n r).mpr (𝕾 h hn)
  rw [char_inv_eq_conj _ hnq, char_inv_eq_conj _ hnr]
  congr 1
  have hcop : IsCoprime (n : ℤ) ((q : ℕ) : ℤ) := 𝔬.mpr hn
  have := DirichletCharacter.changeLevel_eq_cast_of_dvd' ξ h hcop
  push_cast at this
  exact this
theorem norm_Uchar_changeLevel_sub_le {r q : ℕ} [NeZero r] [NeZero q] (h : r ∣ q)
    (ξ : DirichletCharacter ℂ r) (x : ℕ) (β : ℝ) :
    ‖Uchar x q (DirichletCharacter.changeLevel h ξ) β - Uchar x r ξ β‖ ≤ E0max x q := by
  unfold Uchar
  have hone : (DirichletCharacter.changeLevel h ξ = 1) ↔ (ξ = 1) :=
    DirichletCharacter.changeLevel_eq_one_iff h
  have hsplit : ∑ n ∈ (𝒷 1 x).filter (fun n => 𝒧 n r),
      (𝒦 n : ℂ) * ξ ((n : ZMod r)⁻¹) * eC ((n : ℝ) * β) =
      ∑ n ∈ (𝒷 1 x).filter (fun n => 𝒧 n q),
        (𝒦 n : ℂ) * ξ ((n : ZMod r)⁻¹) * eC ((n : ℝ) * β) +
      ∑ n ∈ ((𝒷 1 x).filter (fun n => 𝒧 n r)).filter (fun n => ¬ 𝒧 n q),
        (𝒦 n : ℂ) * ξ ((n : ZMod r)⁻¹) * eC ((n : ℝ) * β) := by
    rw [← 𝒱 ((𝒷 1 x).filter (fun n => 𝒧 n r))
      (fun n => 𝒧 n q)]
    congr 1
    rw [𝕱]
    exact 𝒢 (by
      ext n; simp only [𝒜]
      constructor
      · rintro ⟨hn, -, hq⟩; exact ⟨hn, hq⟩
      · rintro ⟨hn, hq⟩; exact ⟨hn, 𝕾 h hq, hq⟩) fun _ _ => rfl
  rw [hsplit]
  have hsame : ∑ n ∈ (𝒷 1 x).filter (fun n => 𝒧 n q),
      (𝒦 n : ℂ) * DirichletCharacter.changeLevel h ξ ((n : ZMod q)⁻¹) *
        eC ((n : ℝ) * β) =
      ∑ n ∈ (𝒷 1 x).filter (fun n => 𝒧 n q),
        (𝒦 n : ℂ) * ξ ((n : ZMod r)⁻¹) * eC ((n : ℝ) * β) := 𝒢 rfl fun n hn => by rw [changeLevel_inv_apply h ξ (𝒜.mp hn).2]
  rw [hsame]
  have hT : (if DirichletCharacter.changeLevel h ξ = 1 then geomArcSum x β else 0) =
      (if ξ = 1 then geomArcSum x β else 0) := by
    by_cases hξ : ξ = 1
    · rw [if_pos (hone.mpr hξ), if_pos hξ]
    · rw [if_neg (fun h' => hξ (hone.mp h')), if_neg hξ]
  rw [hT]
  have e : ∀ A B C : ℂ, A - C - (A + B - C) = -B := fun A B C => by ring
  rw [e, norm_neg]
  unfold E0max
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ ((𝒷 1 x).filter (fun n => 𝒧 n r)).filter (fun n => ¬ 𝒧 n q),
        ‖(𝒦 n : ℂ) * ξ ((n : ZMod r)⁻¹) * eC ((n : ℝ) * β)‖
      ≤ ∑ n ∈ ((𝒷 1 x).filter (fun n => 𝒧 n r)).filter (fun n => ¬ 𝒧 n q), 𝒦 n := by
        refine 𝒩 fun n _ => ?_
        rw [norm_mul, norm_mul, norm_eC, mul_one, 𝓱, 𝓜,
          abs_of_nonneg 𝒺]
        have := DirichletCharacter.norm_le_one ξ ((n : ZMod r)⁻¹)
        nlinarith only [this, 𝒺 (n := n)]
    _ ≤ ∑ n ∈ (𝒷 1 x).filter (fun n => ¬ 𝒧 n q), 𝒦 n := by
        apply 𝒣
        · intro n hn
          simp only [𝒜] at hn ⊢
          exact ⟨hn.1.1, hn.2⟩
        · intro _ _ _; exact 𝒺
lemma E0max_nonneg (x q : ℕ) : 0 ≤ E0max x q := 𝒶 fun _ _ => 𝒺
lemma card_chars (q : ℕ) [NeZero q] :
    ((𝓂 : Finset (DirichletCharacter ℂ q)).card : ℝ) = (q.totient : ℝ) := by
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q]
noncomputable def primWeight (q r : ℕ) (ξ : DirichletCharacter ℂ r) : ℝ :=
  |((𝒬 (q / r) : ℤ) : ℝ)| * ‖ξ ((q / r : ℕ) : ZMod r)‖ * 𝒤 (r : ℝ)
theorem errRt_le_primitive (x q : ℕ) [NeZero q] (β : ℝ) :
    errRt x q β ≤ (1 / (q.totient : ℝ)) * ∑ r ∈ q.divisors, ∑ ξ ∈ primChars r,
        primWeight q r ξ * (if h : r = 0 then 0 else
          haveI : NeZero r := ⟨h⟩; ‖Uchar x r ξ β‖) +
      (𝒤 (q : ℝ) + 1) * E0max x q := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast 𝓫.mpr (NeZero.pos q)
  have hE := E0max_nonneg x q
  have hcond : ∀ χ : DirichletCharacter ℂ q, χ.conductor ≠ 0 := fun χ h =>
    NeZero.ne q (𝕥 (h ▸ χ.conductor_dvd_level))
  have hchar : ∀ χ : DirichletCharacter ℂ q, ‖gaussQ χ‖ * ‖Uchar x q χ β‖ ≤
      primWeight q χ.conductor χ.primitiveCharacter *
        (if h : χ.conductor = 0 then 0 else
          haveI : NeZero χ.conductor := ⟨h⟩; ‖Uchar x χ.conductor χ.primitiveCharacter β‖) + 𝒤 (q : ℝ) * E0max x q := by
    intro χ
    have : NeZero χ.conductor := ⟨hcond χ⟩
    rw [dif_neg (hcond χ)]
    have hτ := norm_gaussQ_le_primitive χ
    have hτq := norm_gaussQ_le_sqrt χ
    have hU : ‖Uchar x q χ β‖ ≤ ‖Uchar x χ.conductor χ.primitiveCharacter β‖ + E0max x q := by
      have hd := norm_Uchar_changeLevel_sub_le χ.conductor_dvd_level χ.primitiveCharacter x β
      rw [χ.changeLevel_primitiveCharacter] at hd
      have := norm_sub_norm_le (Uchar x q χ β) (Uchar x χ.conductor χ.primitiveCharacter β)
      linarith only [hd, this]
    calc ‖gaussQ χ‖ * ‖Uchar x q χ β‖
        ≤ ‖gaussQ χ‖ * (‖Uchar x χ.conductor χ.primitiveCharacter β‖ + E0max x q) :=
          mul_le_mul_of_nonneg_left hU (norm_nonneg _)
      _ = ‖gaussQ χ‖ * ‖Uchar x χ.conductor χ.primitiveCharacter β‖ + ‖gaussQ χ‖ * E0max x q := by ring
      _ ≤ primWeight q χ.conductor χ.primitiveCharacter * ‖Uchar x χ.conductor χ.primitiveCharacter β‖ + 𝒤 (q : ℝ) * E0max x q := by
          unfold primWeight
          exact add_le_add (mul_le_mul_of_nonneg_right hτ (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hτq hE)
  unfold errRt
  have hsum := 𝒩 fun χ (_ : χ ∈ (𝓂 : Finset (DirichletCharacter ℂ q))) => hchar χ
  rw [𝓑, 𝒿, nsmul_eq_mul, card_chars] at hsum
  have hprim := sum_chars_eq_sum_primitive (N := q) (fun r ξ => primWeight q r ξ *
    (if h : r = 0 then 0 else haveI : NeZero r := ⟨h⟩; ‖Uchar x r ξ β‖))
  rw [hprim] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (q.totient : ℝ))
  have e : 1 / (q.totient : ℝ) * ((q.totient : ℝ) * (𝒤 (q : ℝ) * E0max x q)) = 𝒤 (q : ℝ) * E0max x q := by field_simp
  rw [mul_add, e] at hmul
  linarith only [hmul, hE]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory intervalIntegral
namespace Gallagher
noncomputable def shortSum (a : ℕ → ℂ) (x H m : ℕ) : ℂ :=
  ∑ n ∈ 𝒷 1 x, if m < n + H ∧ n ≤ m then a n else 0
noncomputable def dirKernel (H : ℕ) (β : ℝ) : ℂ := ∑ j ∈ 𝒥 H, eC ((j : ℝ) * β)
lemma shortSum_generating (a : ℕ → ℂ) (x H : ℕ) (β : ℝ) :
    ∑ m ∈ 𝒥 (x + H), shortSum a x H m * eC ((m : ℝ) * β) =
      (∑ n ∈ 𝒷 1 x, a n * eC ((n : ℝ) * β)) * dirKernel H β := by
  unfold shortSum dirKernel
  simp_rw [𝓇]
  rw [𝓚]
  refine 𝒢 rfl fun n hn => ?_
  have hnx : n < x := (𝓪.mp hn).2
  simp_rw [ite_mul, zero_mul]
  rw [← 𝓉]
  have hset : (𝒥 (x + H)).filter (fun m => m < n + H ∧ n ≤ m) = 𝒷 n (n + H) := by
    ext m; simp only [𝒜, 𝒻, 𝓪]; omega
  rw [hset, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, 𝒭]
  refine 𝒢 rfl fun j _ => ?_
  rw [mul_assoc, ← eC_add]
  congr 2; push_cast; ring
lemma eC_sub_one_mul_dirKernel (H : ℕ) (β : ℝ) :
    (eC β - 1) * dirKernel H β = eC ((H : ℝ) * β) - 1 := by
  unfold dirKernel
  induction H with
  | zero => simp [eC_zero]
  | succ m ih =>
    rw [Ĕ, mul_add, ih, sub_mul, one_mul, ← eC_add]
    push_cast
    rw [show β + (m : ℝ) * β = ((m : ℝ) + 1) * β by ring]
    ring
lemma norm_dirKernel_ge {H : ℕ} (hH : 1 ≤ H) {β : ℝ} (hβ : |β| ≤ 1 / (2 * H)) :
    2 * (H : ℝ) / Real.pi ≤ ‖dirKernel H β‖ := by
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  rcases eq_or_ne β 0 with rfl | hβ0
  · unfold dirKernel
    simp only [mul_zero, eC_zero, 𝒿, 𝔸, nsmul_eq_mul, mul_one, 𝔥]
    rw [div_le_iff₀ 𝓴]
    nlinarith only [Real.pi_gt_three, hHR]
  have hpos : 0 < |β| := abs_pos.mpr hβ0
  have htel : (eC β - 1) * dirKernel H β = eC ((H : ℝ) * β) - 1 := eC_sub_one_mul_dirKernel H β
  have hHβ : |(H : ℝ) * β| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < H)]
    calc (H : ℝ) * |β| ≤ (H : ℝ) * (1 / (2 * H)) := mul_le_mul_of_nonneg_left hβ (by positivity)
      _ = 1 / 2 := by field_simp
  have hlow : 4 * ((H : ℝ) * |β|) ≤ ‖eC ((H : ℝ) * β) - 1‖ := by
    have h := four_mul_vDist_le_norm_vExp_sub_one ((H : ℝ) * β)
    have hd : vDist ((H : ℝ) * β) = |(H : ℝ) * β| := distInt_eq_abs_of_le_half hHβ
    rw [hd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < H)] at h
    exact h
  have hup : ‖eC β - 1‖ ≤ 2 * Real.pi * |β| := norm_eC_sub_one_le β
  have hD := congrArg norm htel
  rw [norm_mul] at hD
  have hDnn : 0 ≤ ‖dirKernel H β‖ := norm_nonneg _
  have key : 4 * ((H : ℝ) * |β|) ≤ 2 * Real.pi * |β| * ‖dirKernel H β‖ := by
    calc 4 * ((H : ℝ) * |β|) ≤ ‖eC ((H : ℝ) * β) - 1‖ := hlow
      _ = ‖eC β - 1‖ * ‖dirKernel H β‖ := hD.symm
      _ ≤ 2 * Real.pi * |β| * ‖dirKernel H β‖ := mul_le_mul_of_nonneg_right hup hDnn
  rw [div_le_iff₀ 𝓴]
  have : 0 < 2 * |β| := by positivity
  nlinarith only [key, this, hpos]
theorem gallagher_L2 (a : ℕ → ℂ) (x H : ℕ) (hH : 1 ≤ H) :
    ∫ β in (-(1 / (2 * (H : ℝ))))..(1 / (2 * (H : ℝ))), ‖∑ n ∈ 𝒷 1 x, a n * eC ((n : ℝ) * β)‖ ^ 2 ≤
      (Real.pi / (2 * H)) ^ 2 * ∑ m ∈ 𝒥 (x + H), ‖shortSum a x H m‖ ^ 2 := by
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  set F : ℝ → ℂ := fun β => ∑ n ∈ 𝒷 1 x, a n * eC ((n : ℝ) * β) with hF
  set B : ℝ → ℂ := fun β => ∑ m ∈ 𝒥 (x + H), shortSum a x H m * eC ((m : ℝ) * β) with hB
  set w : ℝ := 1 / (2 * (H : ℝ)) with hw
  have hw0 : 0 < w := by positivity
  have hw2 : w ≤ 1 / 2 := by
    rw [hw]; apply one_div_le_one_div_of_le (by norm_num); linarith only [hHR]
  have hcontF : Continuous F :=
    continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_eC_mul (n : ℝ))
  have hcontB : Continuous B :=
    continuous_finsetSum _ fun m _ => continuous_const.mul (continuous_eC_mul (m : ℝ))
  have hpt : ∀ β ∈ Set.Icc (-w) w, ‖F β‖ ^ 2 ≤ (Real.pi / (2 * H)) ^ 2 * ‖B β‖ ^ 2 := by
    intro β hβ
    have hβ' : |β| ≤ w := abs_le.mpr ⟨hβ.1, hβ.2⟩
    have hD := norm_dirKernel_ge hH hβ'
    have hBFD : B β = F β * dirKernel H β := shortSum_generating a x H β
    rw [hBFD, norm_mul, mul_pow]
    have hc : 0 < 2 * (H : ℝ) / Real.pi := by positivity
    have hsq : (2 * (H : ℝ) / Real.pi) ^ 2 ≤ ‖dirKernel H β‖ ^ 2 := pow_le_pow_left₀ hc.le hD 2
    have e : (Real.pi / (2 * H)) ^ 2 * (2 * (H : ℝ) / Real.pi) ^ 2 = 1 := by
      field_simp
    have hF2 : 0 ≤ ‖F β‖ ^ 2 := sq_nonneg _
    calc ‖F β‖ ^ 2 = (Real.pi / (2 * H)) ^ 2 * (2 * (H : ℝ) / Real.pi) ^ 2 * ‖F β‖ ^ 2 := by rw [e, one_mul]
      _ ≤ (Real.pi / (2 * H)) ^ 2 * ‖dirKernel H β‖ ^ 2 * ‖F β‖ ^ 2 := by gcongr
      _ = _ := by ring
  have hstep1 : ∫ β in (-w)..w, ‖F β‖ ^ 2 ≤ ∫ β in (-w)..w, (Real.pi / (2 * H)) ^ 2 * ‖B β‖ ^ 2 :=
    intervalIntegral.integral_mono_on (by linarith only [hw0])
      ((hcontF.norm.pow 2).intervalIntegrable _ _)
      ((continuous_const.mul (hcontB.norm.pow 2)).intervalIntegrable _ _) hpt
  rw [intervalIntegral.integral_const_mul] at hstep1
  have hstep2 : ∫ β in (-w)..w, ‖B β‖ ^ 2 ≤ ∫ β in (-(1 / 2 : ℝ))..(1 / 2), ‖B β‖ ^ 2 :=
    intervalIntegral.integral_mono_interval (by linarith only [hw2]) (by linarith only [hw0])
      (by linarith only [hw2]) (ae_of_all _ fun β => by positivity)
      ((hcontB.norm.pow 2).intervalIntegrable _ _)
  have hper : 𝔡 (fun β => ‖B β‖ ^ 2) 1 := by
    intro β
    simp only [hB]
    congr 2
    exact 𝒢 rfl fun m _ => by
      rw [show eC ((m : ℝ) * (β + 1)) = eC ((m : ℝ) * β) from eC_periodic_nat m β]
  have hstep3 : ∫ β in (-(1 / 2 : ℝ))..(1 / 2), ‖B β‖ ^ 2 = ∫ β in (0 : ℝ)..1, ‖B β‖ ^ 2 := by
    have := hper.intervalIntegral_add_eq (-(1 / 2)) 0
    rw [zero_add, show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring] at this
    exact this
  have hpars : ∫ β in (0 : ℝ)..1, ‖B β‖ ^ 2 = ∑ m ∈ 𝒥 (x + H), ‖shortSum a x H m‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← 𝓐]
    exact parseval_finset_sum (𝒥 (x + H)) (shortSum a x H)
  have hc0 : 0 ≤ (Real.pi / (2 * H)) ^ 2 := sq_nonneg _
  calc ∫ β in (-w)..w, ‖F β‖ ^ 2 ≤ (Real.pi / (2 * H)) ^ 2 * ∫ β in (-w)..w, ‖B β‖ ^ 2 := hstep1
    _ ≤ (Real.pi / (2 * H)) ^ 2 * ∫ β in (-(1 / 2 : ℝ))..(1 / 2), ‖B β‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hstep2 hc0
    _ = _ := by rw [hstep3, hpars]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex Filter
namespace Gallagher
noncomputable def shortErr (x H r : ℕ) (χ : DirichletCharacter ℂ r) : ℝ :=
  (1 / (H : ℝ)) * (𝒥 (x + H + 1)).sup' (by simp)
    (fun m => ‖shortSum (fun n => (𝒦 n : ℂ) * χ (n : ZMod r) -
      (if r = 1 then 1 else 0)) x H m‖)
noncomputable def shortLen (x P r : ℕ) : ℕ := ⌊((r : ℝ) * (x : ℝ)) / (2 * (P : ℝ))⌋₊
def ShortIntervalUpperStmt : Prop :=
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ᶠ x : ℕ in atTop, ∀ H m : ℕ, (x : ℝ) ^ (1 / 2 : ℝ) ≤ H →
    ∑ n ∈ 𝒷 1 x, (if m < n + H ∧ n ≤ m then 𝒦 n else 0) ≤
      C₀ * (H : ℝ)
end Gallagher
end
section
open scoped BigOperators
open Finset MeasureTheory intervalIntegral
namespace Gallagher
lemma sq_sum_le_weighted {ι : Type*} (s : Finset ι) (u w : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) :
    (∑ i ∈ s, u i) ^ 2 ≤ (∑ i ∈ s, w i) * ∑ i ∈ s, u i ^ 2 / w i := by
  have h2 : (∑ i ∈ s, 𝒤 (w i) * (u i / 𝒤 (w i))) = ∑ i ∈ s, u i := 𝒢 rfl fun i hi => by
      have : 0 < 𝒤 (w i) := 𝕿.mpr (hw i hi)
      field_simp
  have hcs := 𝖏 s (fun i => 𝒤 (w i)) (fun i => u i / 𝒤 (w i))
  rw [h2] at hcs
  refine hcs.trans (le_of_eq ?_)
  congr 1
  · exact 𝒢 rfl fun i hi => 𝔐 (hw i hi).le
  · exact 𝒢 rfl fun i hi => by
      rw [div_pow, 𝔐 (hw i hi).le]
theorem integral_sq_sum_le {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ) (hg : ∀ i ∈ s, Continuous (g i))
    {a b : ℝ} (hab : a ≤ b) :
    ∫ β in a..b, (∑ i ∈ s, g i β) ^ 2 ≤ (∑ i ∈ s, 𝒤 (∫ β in a..b, (g i β) ^ 2)) ^ 2 := by
  set B : ι → ℝ := fun i => 𝒤 (∫ β in a..b, (g i β) ^ 2) with hB
  have hB0 : ∀ i, 0 ≤ B i := fun i => 𝔈 _
  have hI0 : ∀ i ∈ s, 0 ≤ ∫ β in a..b, (g i β) ^ 2 := fun i _ =>
    intervalIntegral.integral_nonneg hab fun β _ => sq_nonneg _
  have hcont : Continuous (fun β => (∑ i ∈ s, g i β) ^ 2) :=
    (continuous_finsetSum _ fun i hi => hg i hi).pow 2
  have key : ∀ ε : ℝ, 0 < ε → ∫ β in a..b, (∑ i ∈ s, g i β) ^ 2 ≤
      (∑ i ∈ s, (B i + ε)) * ∑ i ∈ s, B i := by
    intro ε hε
    have hw : ∀ i ∈ s, 0 < B i + ε := fun i _ => by linarith [hB0 i]
    have hpt : ∀ β ∈ Set.Icc a b, (∑ i ∈ s, g i β) ^ 2 ≤
        (∑ i ∈ s, (B i + ε)) * ∑ i ∈ s, (g i β) ^ 2 / (B i + ε) := fun β _ =>
      sq_sum_le_weighted s (fun i => g i β) (fun i => B i + ε) hw
    have hint2 : IntervalIntegrable (fun β => (∑ i ∈ s, (B i + ε)) *
        ∑ i ∈ s, (g i β) ^ 2 / (B i + ε)) volume a b := by
      apply Continuous.intervalIntegrable
      exact continuous_const.mul (continuous_finsetSum _ fun i hi =>
        ((hg i hi).pow 2).div_const _)
    refine (intervalIntegral.integral_mono_on hab (hcont.intervalIntegrable _ _) hint2 hpt).trans ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      (fun i hi => (show Continuous (fun β => (g i β) ^ 2 / (B i + ε)) from
        ((hg i hi).pow 2).div_const _).intervalIntegrable _ _)]
    apply mul_le_mul_of_nonneg_left _ (𝒶 fun i hi => (hw i hi).le)
    refine 𝒩 fun i hi => ?_
    rw [intervalIntegral.integral_div]
    have hsq : ∫ β in a..b, (g i β) ^ 2 = B i ^ 2 := by
      simp only [hB]; rw [𝔐 (hI0 i hi)]
    rw [hsq, div_le_iff₀ (hw i hi)]
    nlinarith [hB0 i, hε]
  have hS0 : 0 ≤ ∑ i ∈ s, B i := 𝒶 fun i _ => hB0 i
  apply le_of_forall_pos_le_add
  intro δ hδ
  set n : ℝ := (s.card : ℝ) + 1 with hn
  have hn0 : 0 < n := by positivity
  set ε : ℝ := δ / (n * (∑ i ∈ s, B i + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hk := key ε hε0
  have hsum : ∑ i ∈ s, (B i + ε) = ∑ i ∈ s, B i + (s.card : ℝ) * ε := by
    rw [𝓑, 𝒿, nsmul_eq_mul]
  rw [hsum] at hk
  have hcard : (s.card : ℝ) * ε * ∑ i ∈ s, B i ≤ δ := by
    have h1 : (s.card : ℝ) * ε * ∑ i ∈ s, B i ≤ n * ε * (∑ i ∈ s, B i + 1) := by
      have : (s.card : ℝ) ≤ n := by simp only [hn]; linarith
      apply mul_le_mul (mul_le_mul_of_nonneg_right this hε0.le) (by linarith) hS0 (by positivity)
    have h2 : n * ε * (∑ i ∈ s, B i + 1) = δ := by
      simp only [hε]; field_simp
    linarith
  nlinarith [hk, hcard]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex
namespace Gallagher
lemma primitive_eq_one_iff {r : ℕ} [NeZero r] {ξ : DirichletCharacter ℂ r} (hξ : ξ.IsPrimitive) :
    ξ = 1 ↔ r = 1 := by
  constructor
  · intro h
    have hc := (DirichletCharacter.isPrimitive_def ξ).mp hξ
    rw [h, DirichletCharacter.conductor_one] at hc
    exact hc.symm
  · rintro rfl
    exact Subsingleton.elim _ _
noncomputable def uCoef (r : ℕ) (ξ : DirichletCharacter ℂ r) (n : ℕ) : ℂ :=
  (if 𝒧 n r then (𝒦 n : ℂ) * ξ ((n : ZMod r)⁻¹) else 0) -
    (if ξ = 1 then 1 else 0)
lemma Uchar_eq_sum (x r : ℕ) [NeZero r] (ξ : DirichletCharacter ℂ r) (β : ℝ) :
    Uchar x r ξ β = ∑ n ∈ 𝒷 1 x, uCoef r ξ n * eC ((n : ℝ) * β) := by
  unfold Uchar uCoef geomArcSum
  simp_rw [sub_mul, 𝔝, ite_mul, zero_mul, one_mul]
  rw [← 𝓉]
  congr 1
  by_cases h : ξ = 1
  · simp [h]
  · simp [h]
lemma uCoef_eq_conj {r : ℕ} [NeZero r] {ξ : DirichletCharacter ℂ r} (hξ : ξ.IsPrimitive) (n : ℕ) :
    uCoef r ξ n = (starRingEnd ℂ) ((𝒦 n : ℂ) * ξ (n : ZMod r) -
      (if r = 1 then 1 else 0)) := by
  unfold uCoef
  have hiff := primitive_eq_one_iff hξ
  by_cases hc : 𝒧 n r
  · rw [if_pos hc, char_inv_eq_conj ξ ((𝓈 n r).mpr hc)]
    by_cases hr : r = 1
    · rw [if_pos (hiff.mpr hr), if_pos hr, map_sub, map_mul, 𝕳, map_one]
    · rw [if_neg (fun h => hr (hiff.mp h)), if_neg hr, map_sub, map_mul, 𝕳, map_zero]
  · have hr : r ≠ 1 := by rintro rfl; exact hc (Nat.coprime_one_right n)
    rw [if_neg hc, if_neg (fun h => hr (hiff.mp h)), if_neg hr,
      MulChar.map_nonunit _ (by rwa [𝓈])]
    simp
lemma norm_shortSum_uCoef {r : ℕ} [NeZero r] {ξ : DirichletCharacter ℂ r} (hξ : ξ.IsPrimitive)
    (x H m : ℕ) :
    ‖shortSum (uCoef r ξ) x H m‖ = ‖shortSum (fun n => (𝒦 n : ℂ) *
      ξ (n : ZMod r) - (if r = 1 then 1 else 0)) x H m‖ := by
  have h : shortSum (uCoef r ξ) x H m = (starRingEnd ℂ) (shortSum (fun n =>
      (𝒦 n : ℂ) * ξ (n : ZMod r) - (if r = 1 then 1 else 0)) x H m) := by
    unfold shortSum
    rw [map_sum]
    refine 𝒢 rfl fun n _ => ?_
    by_cases h : m < n + H ∧ n ≤ m
    · rw [if_pos h, if_pos h]; exact uCoef_eq_conj hξ n
    · rw [if_neg h, if_neg h, map_zero]
  rw [h, Complex.norm_conj]
theorem sqrt_integral_Uchar_le {x r H : ℕ} [NeZero r] {ξ : DirichletCharacter ℂ r} (hξ : ξ.IsPrimitive)
    (hH : 1 ≤ H) {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 1 / (2 * (H : ℝ))) :
    𝒤 (∫ β in (-Δ)..Δ, ‖Uchar x r ξ β‖ ^ 2) ≤
      (Real.pi / 2) * 𝒤 ((x : ℝ) + H) * shortErr x H r ξ := by
  have hHR : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  set M : ℝ := (𝒥 (x + H + 1)).sup' (by simp)
    (fun m => ‖shortSum (fun n => (𝒦 n : ℂ) * ξ (n : ZMod r) -
      (if r = 1 then 1 else 0)) x H m‖) with hM
  have hErr : shortErr x H r ξ = (1 / (H : ℝ)) * M := rfl
  have hM0 : 0 ≤ M := by
    refine le_trans (norm_nonneg _) (𝖜 (fun m => ‖shortSum (fun n =>
      (𝒦 n : ℂ) * ξ (n : ZMod r) - (if r = 1 then 1 else 0)) x H m‖)
      (𝒻.mpr (Ĥ (x + H))))
  have hcont : Continuous (fun β => ‖Uchar x r ξ β‖ ^ 2) := by
    have : (fun β => ‖Uchar x r ξ β‖ ^ 2) =
        fun β => ‖∑ n ∈ 𝒷 1 x, uCoef r ξ n * eC ((n : ℝ) * β)‖ ^ 2 :=
      funext fun β => by rw [Uchar_eq_sum x r ξ β]
    rw [this]
    exact (show Continuous (fun β => ∑ n ∈ 𝒷 1 x, uCoef r ξ n * eC ((n : ℝ) * β)) from
      continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_eC_mul (n : ℝ))).norm.pow 2
  have hmono : ∫ β in (-Δ)..Δ, ‖Uchar x r ξ β‖ ^ 2 ≤
      ∫ β in (-(1 / (2 * (H : ℝ))))..(1 / (2 * (H : ℝ))), ‖Uchar x r ξ β‖ ^ 2 :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) hΔ
      (Filter.Eventually.of_forall fun β => by positivity) (hcont.intervalIntegrable _ _)
  have hgal := gallagher_L2 (uCoef r ξ) x H hH
  simp_rw [← Uchar_eq_sum x r ξ] at hgal
  have hsum : ∑ m ∈ 𝒥 (x + H), ‖shortSum (uCoef r ξ) x H m‖ ^ 2 ≤ ((x : ℝ) + H) * M ^ 2 := by
    calc ∑ m ∈ 𝒥 (x + H), ‖shortSum (uCoef r ξ) x H m‖ ^ 2
        ≤ ∑ _m ∈ 𝒥 (x + H), M ^ 2 := by
          refine 𝒩 fun m hm => ?_
          rw [norm_shortSum_uCoef hξ]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          exact 𝖜 (fun m => ‖shortSum (fun n => (𝒦 n : ℂ) *
            ξ (n : ZMod r) - (if r = 1 then 1 else 0)) x H m‖)
            (𝒻.mpr (by have := 𝒻.mp hm; omega))
      _ = ((x : ℝ) + H) * M ^ 2 := by rw [𝒿, 𝔸, nsmul_eq_mul]; push_cast; ring
  have hbound : ∫ β in (-Δ)..Δ, ‖Uchar x r ξ β‖ ^ 2 ≤
      ((Real.pi / 2) * 𝒤 ((x : ℝ) + H) * shortErr x H r ξ) ^ 2 := by
    refine hmono.trans (hgal.trans ?_)
    rw [hErr]
    have e : ((Real.pi / 2) * 𝒤 ((x : ℝ) + H) * ((1 / (H : ℝ)) * M)) ^ 2 =
        (Real.pi / (2 * H)) ^ 2 * (((x : ℝ) + H) * M ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, 𝔐 (by positivity)]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  have hrhs : 0 ≤ (Real.pi / 2) * 𝒤 ((x : ℝ) + H) * shortErr x H r ξ := by
    rw [hErr]; positivity
  calc 𝒤 (∫ β in (-Δ)..Δ, ‖Uchar x r ξ β‖ ^ 2)
      ≤ 𝒤 (((Real.pi / 2) * 𝒤 ((x : ℝ) + H) * shortErr x H r ξ) ^ 2) := 𝔣 hbound
    _ = _ := 𝕏 hrhs
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real
namespace Gallagher
theorem exists_primeFactor_pow_with_log_bound {N n x : ℕ} (hN : N ≠ 0) (hn : n ≤ x)
    (hBad : ¬ 𝒧 n N) (hPrimePow : IsPrimePow n) :
    ∃ p k : ℕ, p ∈ N.primeFactors ∧ 0 < k ∧ k ≤ Nat.log 2 x ∧ n = p ^ k := by
  have hWitness := (isPrimePow_nat_iff_bounded_log n).mp hPrimePow
  obtain ⟨k, hkBound, hkPos, p, _, hPower, hPrime⟩ := hWitness
  have hDiv : p ∣ N := by
    by_contra h
    have hCoprime : 𝒧 p N := hPrime.coprime_iff_not_dvd.mpr h
    exact hBad (hPower ▸ hCoprime.pow_left k)
  exact ⟨p, k, 𝓨.mpr ⟨hPrime, hDiv, hN⟩, hkPos,
    hkBound.trans (𝕙 hn), hPower⟩
theorem badPrimePower_dvd_level_pow_log {N n x : ℕ} (hN : N ≠ 0) (hn : n ≤ x)
    (hBad : ¬ 𝒧 n N) (hPrimePow : IsPrimePow n) : n ∣ N ^ Nat.log 2 x := by
  obtain ⟨p, k, hp, _, hk, rfl⟩ := exists_primeFactor_pow_with_log_bound hN hn hBad hPrimePow
  exact pow_dvd_pow_of_dvd_of_le (𝓨.mp hp).2.1 hk
theorem E0max_le {q : ℕ} (hq : q ≠ 0) (x : ℕ) : E0max x q ≤ (Nat.log 2 x : ℝ) * 𝒝 q := by
  unfold E0max
  set s : Finset ℕ := (𝒷 1 x).filter (fun n => ¬ 𝒧 n q)
  have hPowerNe : q ^ Nat.log 2 x ≠ 0 := pow_ne_zero _ hq
  have hCover : s.filter (fun m => 𝒦 m ≠ 0) ⊆ (q ^ Nat.log 2 x).divisors := by
    intro n hn
    obtain ⟨hs, hne⟩ := 𝒜.mp hn
    obtain ⟨hI, hbad⟩ := 𝒜.mp hs
    have hnx : n ≤ x := (𝓪.mp hI).2.le
    exact 𝒸.mpr ⟨badPrimePower_dvd_level_pow_log hq hnx hbad
      (ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne), hPowerNe⟩
  calc ∑ n ∈ s, 𝒦 n
      = ∑ n ∈ s.filter (fun m => 𝒦 m ≠ 0), 𝒦 n :=
        (Finset.sum_filter_ne_zero s).symm
    _ ≤ ∑ n ∈ (q ^ Nat.log 2 x).divisors, 𝒦 n := 𝒣 hCover fun _ _ _ => 𝒺
    _ = 𝒝 ((q ^ Nat.log 2 x : ℕ) : ℝ) := ArithmeticFunction.vonMangoldt_sum
    _ = (Nat.log 2 x : ℝ) * 𝒝 q := by rw [𝕒, 𝓩]
theorem qsum_cs (P : ℕ) (B : ℕ → ℝ) (hB : ∀ r, 0 ≤ B r) (c : ℕ → ℝ) (hc : ∀ q, 0 ≤ c q)
    (w : ℕ → ℕ → ℝ) :
    ∑ q ∈ 𝒞 1 P, c q * (∑ r ∈ q.divisors, w q r * B r) ^ 2 ≤
      (∑ r ∈ 𝒞 1 P, B r) *
        ∑ r ∈ 𝒞 1 P, B r * ∑ q ∈ (𝒞 1 P).filter (fun q => r ∣ q), c q * w q r ^ 2 := by
  have hS0 : 0 ≤ ∑ r ∈ 𝒞 1 P, B r := 𝒶 fun r _ => hB r
  have hdivsub : ∀ q ∈ 𝒞 1 P, q.divisors ⊆ 𝒞 1 P := fun q hq r hr => by
    have hq1 := 𝒨.mp hq
    have hr' := 𝒸.mp hr
    exact 𝒨.mpr ⟨𝔌 hr'.1 (by omega), (𝓌 (by omega) hr'.1).trans hq1.2⟩
  have hper : ∀ q ∈ 𝒞 1 P, (∑ r ∈ q.divisors, w q r * B r) ^ 2 ≤
      (∑ r ∈ 𝒞 1 P, B r) * ∑ r ∈ q.divisors, w q r ^ 2 * B r := by
    intro q hq
    have hcs := 𝖏 q.divisors (fun r => 𝒤 (B r))
      (fun r => w q r * 𝒤 (B r))
    have e1 : ∑ r ∈ q.divisors, 𝒤 (B r) * (w q r * 𝒤 (B r)) = ∑ r ∈ q.divisors, w q r * B r := 𝒢 rfl fun r _ => by
        rw [show 𝒤 (B r) * (w q r * 𝒤 (B r)) = w q r * (𝒤 (B r) * 𝒤 (B r)) by ring, 𝔞 (hB r)]
    have e2 : ∑ r ∈ q.divisors, 𝒤 (B r) ^ 2 = ∑ r ∈ q.divisors, B r := 𝒢 rfl fun r _ => 𝔐 (hB r)
    have e3 : ∑ r ∈ q.divisors, (w q r * 𝒤 (B r)) ^ 2 = ∑ r ∈ q.divisors, w q r ^ 2 * B r := 𝒢 rfl fun r _ => by rw [mul_pow, 𝔐 (hB r)]
    rw [e1, e2, e3] at hcs
    have hsub : ∑ r ∈ q.divisors, B r ≤ ∑ r ∈ 𝒞 1 P, B r := 𝒣 (hdivsub q hq) fun r _ _ => hB r
    exact hcs.trans (mul_le_mul_of_nonneg_right hsub
      (𝒶 fun r _ => mul_nonneg (sq_nonneg _) (hB r)))
  calc ∑ q ∈ 𝒞 1 P, c q * (∑ r ∈ q.divisors, w q r * B r) ^ 2
      ≤ ∑ q ∈ 𝒞 1 P, c q * ((∑ r ∈ 𝒞 1 P, B r) * ∑ r ∈ q.divisors, w q r ^ 2 * B r) := 𝒩 fun q hq => mul_le_mul_of_nonneg_left (hper q hq) (hc q)
    _ = (∑ r ∈ 𝒞 1 P, B r) * ∑ q ∈ 𝒞 1 P, ∑ r ∈ q.divisors, c q * w q r ^ 2 * B r := by
        rw [𝒭]
        refine 𝒢 rfl fun q _ => ?_
        rw [𝒭, 𝒭, 𝒭]
        exact 𝒢 rfl fun r _ => by ring
    _ = (∑ r ∈ 𝒞 1 P, B r) *
          ∑ r ∈ 𝒞 1 P, B r * ∑ q ∈ (𝒞 1 P).filter (fun q => r ∣ q), c q * w q r ^ 2 := by
        congr 1
        rw [𝔀]
        simp_rw [𝒭]
        rw [𝔀]
        refine 𝕣 (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
        · intro p hp
          simp only [𝓔, 𝒜] at hp ⊢
          exact ⟨hdivsub p.1 hp.1 hp.2, hp.1, 𝒪 hp.2⟩
        · intro p hp
          simp only [𝓔, 𝒜] at hp ⊢
          obtain ⟨hr, hq, hdvd⟩ := hp
          exact ⟨hq, 𝒸.mpr ⟨hdvd, by have := 𝒨.mp hq; omega⟩⟩
        · intro p _; rfl
        · intro p _; rfl
        · intro p _; simp only; ring
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real
namespace Gallagher
lemma sum_sqfree_divisors_div_totient_sq {m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors.filter Squarefree, (d : ℝ) / (d.totient : ℝ) ^ 2 =
      ∏ p ∈ m.primeFactors, (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2) := by
  have hm0 : m ≠ 0 := by omega
  rw [𝔕]
  symm
  refine 𝔧 (fun T : Finset ℕ => ∏ p ∈ T, p) (fun d => d.primeFactors)
    ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have hsub := 𝒲.mp hT
    have hpr : ∀ p ∈ T, p.Prime := fun p hp => 𝒡 (hsub hp)
    refine 𝒜.mpr ⟨𝒸.mpr ⟨?_, hm0⟩, ?_⟩
    · exact 𝓧 m (fun p hp => (hpr p hp).prime)
        (fun p hp => 𝒹 (hsub hp))
    · exact 𝕠 (fun p hp q hq hpq =>
        Č.mp ((𝔴 (hpr p hp) (hpr q hq)).mpr hpq))
        (fun p hp => (hpr p hp).prime.squarefree)
  · intro d hd
    exact 𝒲.mpr (𝔤 (𝒪 (𝒜.mp hd).1) hm0)
  · intro T hT
    exact primeFactors_prod_of_prime (fun p hp => 𝒡 (𝒲.mp hT hp))
  · intro d hd
    exact 𝒼 (𝒜.mp hd).2
  · intro T hT
    have hpr : ∀ p ∈ T, p.Prime := fun p hp => 𝒡 (𝒲.mp hT hp)
    rw [totient_prod_primes hpr]
    push_cast
    rw [div_eq_mul_inv, ← 𝕤, ← 𝔂, ← 𝔰]
    refine 𝓒 rfl fun p hp => ?_
    rw [𝔆 (hpr p hp).one_lt.le, 𝓿, div_eq_mul_inv]
lemma sum_inv_mul_pred_le (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 := by
  set N : ℕ := S.sup id with hN
  have hsub : S ⊆ 𝒞 2 N := fun p hp =>
    𝒨.mpr ⟨hS p hp, Ć (f := id) hp⟩
  have h1 : ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ p ∈ 𝒞 2 N, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := 𝒣 hsub fun p hp _ => by
      have : (2 : ℝ) ≤ p := by exact_mod_cast (𝒨.mp hp).1
      have h1 : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      positivity
  refine h1.trans ?_
  have htel : ∀ M : ℕ, ∑ p ∈ 𝒞 2 (M + 1), (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) =
      1 - 1 / ((M : ℝ) + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [𝔘 (by omega), ih]
      push_cast
      have h1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
      field_simp
      ring
  rcases ĥ N 2 with hN2 | hN2
  · rw [ĩ (by omega), ł]; norm_num
  · obtain ⟨M, hM⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [hM, htel M]
    have : 0 ≤ 1 / ((M : ℝ) + 1) := by positivity
    linarith
theorem sum_sqfree_divisors_div_totient_sq_le {m : ℕ} (hm : 1 ≤ m) :
    ∑ d ∈ m.divisors.filter Squarefree, (d : ℝ) / (d.totient : ℝ) ^ 2 ≤ 3 * ((m : ℝ) / (m.totient : ℝ)) := by
  rw [sum_sqfree_divisors_div_totient_sq hm, div_totient_eq_prod_primeFactors hm]
  have hfac : ∀ p ∈ m.primeFactors, (1 + (p : ℝ) / ((p : ℝ) - 1) ^ 2) =
      ((p : ℝ) / ((p : ℝ) - 1)) * (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒡 hp).two_le
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [𝓒 rfl hfac, 𝔰]
  have hpos : 0 ≤ ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := 𝓽 fun p hp => by
      have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒡 hp).two_le
      exact div_nonneg (by linarith) (by linarith)
  rw [mul_comm 3]
  apply mul_le_mul_of_nonneg_left _ hpos
  have hexp : ∏ p ∈ m.primeFactors, (1 + 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 𝒠 (∑ p ∈ m.primeFactors, 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [𝖍]
    refine 𝔖 (fun p hp => ?_) (fun p hp => ?_)
    · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (𝒡 hp).two_le
      have : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      positivity
    · have := 𝓎 (1 / ((p : ℝ) * ((p : ℝ) - 1))); linarith
  have hsum := sum_inv_mul_pred_le m.primeFactors fun p hp => (𝒡 hp).two_le
  have he : 𝒠 (∑ p ∈ m.primeFactors, 1 / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 𝒠 1 :=
    𝔏.mpr hsum
  have he3 : 𝒠 1 ≤ 3 := by have := 𝔲; linarith
  linarith
noncomputable def qWeight (r q : ℕ) : ℝ :=
  |((𝒬 (q / r) : ℤ) : ℝ)| * (if 𝒧 (q / r) r then 1 else 0) * 𝒤 (r : ℝ)
noncomputable def Vr (k L P r : ℕ) : ℝ :=
  ∑ q ∈ (𝒞 1 P).filter (fun q => r ∣ q),
    ((q : ℝ) / (q.totient : ℝ) ^ 2 * Wq k L q) * qWeight r q ^ 2
theorem V_le {k L P r : ℕ} (hr : 1 ≤ r) (hP : 1 ≤ P) :
    Vr k L P r ≤ ((r : ℝ) / (r.totient : ℝ)) ^ 2 *
      ((rkk k L 0 : ℝ) * (𝒠 8 * (𝒝 (P : ℝ) + 1)) +
        3 * ∑ n ∈ (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => n ≠ 0 ∧ (r : ℤ) ∣ n),
          (rkk k L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ))) := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hφr : (0 : ℝ) < r.totient := by exact_mod_cast 𝓫.mpr hr
  set K : ℤ := k * 2 ^ L
  set g : ℕ → ℝ := fun s => if Squarefree s then (s : ℝ) / (s.totient : ℝ) ^ 2 else 0 with hg
  have hg0 : ∀ s, 0 ≤ g s := fun s => by simp only [hg]; split_ifs <;> positivity
  have hterm : ∀ q ∈ (𝒞 1 P).filter (fun q => r ∣ q),
      ((q : ℝ) / (q.totient : ℝ) ^ 2 * Wq k L q) * qWeight r q ^ 2 ≤
        ((r : ℝ) / (r.totient : ℝ)) ^ 2 * (g (q / r) * Wq k L q) := by
    intro q hq
    obtain ⟨hqI, hrq⟩ := 𝒜.mp hq
    have hq1 : 1 ≤ q := (𝒨.mp hqI).1
    obtain ⟨s, rfl⟩ := hrq
    have hs1 : 1 ≤ s := by
      rcases 𝓹 s with h | h
      · rw [h, mul_zero] at hq1; omega
      · exact h
    have hsr : r * s / r = s := 𝓺 s (by omega)
    have hW0 : 0 ≤ Wq k L (r * s) := 𝒶 fun _ _ => 𝒰 _
    unfold qWeight
    rw [hsr]
    by_cases hc : 𝒧 s r ∧ Squarefree s
    · obtain ⟨hcop, hsq⟩ := hc
      have hμ : |((𝒬 s : ℤ) : ℝ)| = 1 := by
        rw [← ħ, ArithmeticFunction.abs_moebius_eq_one_of_squarefree hsq]; simp
      rw [if_pos hcop, hμ]
      simp only [hg, if_pos hsq]
      have hφs : (0 : ℝ) < s.totient := by exact_mod_cast 𝓫.mpr hs1
      have hφ : ((r * s).totient : ℝ) = (r.totient : ℝ) * (s.totient : ℝ) := by
        rw [𝕌 (𝕅.mp hcop)]; push_cast; ring
      rw [hφ]; simp only [one_mul]; rw [𝔐 hrR.le]
      push_cast
      apply le_of_eq
      field_simp
    · have hz : |((𝒬 s : ℤ) : ℝ)| * (if 𝒧 s r then 1 else 0) = 0 := by
        by_cases hcop : 𝒧 s r
        · have hsq : ¬ Squarefree s := fun h => hc ⟨hcop, h⟩
          rw [𝓥 hsq]; simp
        · rw [if_neg hcop, mul_zero]
      rw [hz, zero_mul, zero_pow (by norm_num), mul_zero]
      exact mul_nonneg (sq_nonneg _) (mul_nonneg (hg0 _) hW0)
  unfold Vr
  refine (𝒩 hterm).trans ?_
  rw [← 𝒭]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hW : ∀ q, Wq k L q = (rkk k L 0 : ℝ) +
      ∑ n ∈ (𝒞 (-K) K).filter (fun n => n ≠ 0 ∧ (q : ℤ) ∣ n), (rkk k L n : ℝ) := by
    intro q
    unfold Wq
    have h0 : (0 : ℤ) ∈ (𝒞 (-K) K).filter (fun n => (q : ℤ) ∣ n) :=
      𝒜.mpr ⟨𝒨.mpr ⟨by simp [K], by simp [K]⟩, dvd_zero _⟩
    rw [← 𝓸 _ _ h0]
    congr 1
    refine 𝒢 ?_ fun _ _ => rfl
    ext n; simp only [𝔗, 𝒜]; tauto
  have hsplitq : ∑ q ∈ (𝒞 1 P).filter (fun q => r ∣ q), g (q / r) * Wq k L q =
      (rkk k L 0 : ℝ) * ∑ q ∈ (𝒞 1 P).filter (fun q => r ∣ q), g (q / r) +
      ∑ q ∈ (𝒞 1 P).filter (fun q => r ∣ q), ∑ n ∈ (𝒞 (-K) K).filter
        (fun n => n ≠ 0 ∧ (q : ℤ) ∣ n), g (q / r) * (rkk k L n : ℝ) := by
    rw [𝒭, ← 𝓑]
    refine 𝒢 rfl fun q _ => ?_
    rw [hW q, mul_add, 𝒭, mul_comm (g (q / r)) (rkk k L 0 : ℝ)]
  rw [hsplitq]
  have hinj0 : 𝔪 (fun q => q / r) ((𝒞 1 P).filter (fun q => r ∣ q) : Set ℕ) := by
    intro a ha b hb hab
    obtain ⟨_, ⟨s, rfl⟩⟩ := 𝒜.mp (𝒳.mp ha)
    obtain ⟨_, ⟨t, rfl⟩⟩ := 𝒜.mp (𝒳.mp hb)
    simp only [𝓺 _ (show 0 < r by omega)] at hab
    rw [hab]
  have hA : ∑ q ∈ (𝒞 1 P).filter (fun q => r ∣ q), g (q / r) ≤ 𝒠 8 * (𝒝 (P : ℝ) + 1) := by
    rw [← 𝓛 hinj0]
    refine le_trans ?_ (sum_sqfree_q_div_totient_sq_le P hP)
    rw [← 𝒱 _ Squarefree]
    have hz : ∑ s ∈ (((𝒞 1 P).filter (fun q => r ∣ q)).image (fun q => q / r)).filter
        (fun s => ¬ Squarefree s), g s = 0 := 𝓄 fun s hs => by simp only [hg, if_neg (𝒜.mp hs).2]
    rw [hz, add_zero]
    rw [𝒢 rfl fun s hs => (show g s = (s : ℝ) / (s.totient : ℝ) ^ 2 by
      simp only [hg, if_pos (𝒜.mp hs).2])]
    refine 𝒣 ?_ fun s _ _ => by positivity
    intro s hs
    obtain ⟨hs1, hsq⟩ := 𝒜.mp hs
    obtain ⟨q, hq, rfl⟩ := 𝔅.mp hs1
    obtain ⟨hqI, ⟨t, rfl⟩⟩ := 𝒜.mp hq
    rw [𝓺 _ (show 0 < r by omega)] at hsq ⊢
    have hq1 := 𝒨.mp hqI
    refine 𝒜.mpr ⟨𝒨.mpr ⟨?_, ?_⟩, hsq⟩
    · rcases 𝓹 t with h | h
      · rw [h, mul_zero] at hq1; omega
      · exact h
    · exact (Nat.le_mul_of_pos_left t (by omega)).trans hq1.2
  have hswap : ∑ q ∈ (𝒞 1 P).filter (fun q => r ∣ q), ∑ n ∈ (𝒞 (-K) K).filter
        (fun n => n ≠ 0 ∧ (q : ℤ) ∣ n), g (q / r) * (rkk k L n : ℝ) =
      ∑ n ∈ (𝒞 (-K) K).filter (fun n => n ≠ 0 ∧ (r : ℤ) ∣ n),
        ∑ q ∈ ((𝒞 1 P).filter (fun q => r ∣ q)).filter (fun q : ℕ => ((q : ℕ) : ℤ) ∣ n),
          g (q / r) * (rkk k L n : ℝ) := by
    apply Finset.sum_comm'
    intro q n
    simp only [𝒜, 𝒨]
    constructor
    · rintro ⟨⟨hq, hrq⟩, hnI, hn0, hqn⟩
      exact ⟨⟨⟨hq, hrq⟩, hqn⟩, hnI, hn0, dvd_trans (𝔜.mpr hrq) hqn⟩
    · rintro ⟨⟨⟨hq, hrq⟩, hqn⟩, hnI, hn0, hrn⟩
      exact ⟨⟨hq, hrq⟩, hnI, hn0, hqn⟩
  have hB : ∑ q ∈ (𝒞 1 P).filter (fun q => r ∣ q), ∑ n ∈ (𝒞 (-K) K).filter
        (fun n => n ≠ 0 ∧ (q : ℤ) ∣ n), g (q / r) * (rkk k L n : ℝ) ≤
      3 * ∑ n ∈ (𝒞 (-K) K).filter (fun n => n ≠ 0 ∧ (r : ℤ) ∣ n),
        (rkk k L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ)) := by
    rw [hswap, 𝒭]
    refine 𝒩 fun n hn => ?_
    obtain ⟨hnI, hn0, hrn⟩ := 𝒜.mp hn
    have hm1 : 1 ≤ n.natAbs := Nat.one_le_iff_ne_zero.mpr (𝖉.mpr hn0)
    have hbound := sum_sqfree_divisors_div_totient_sq_le hm1
    rw [← 𝓇]
    rw [show 3 * ((rkk k L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ))) =
      (3 * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ))) * (rkk k L n : ℝ) by ring]
    apply mul_le_mul_of_nonneg_right _ (𝒰 _)
    refine le_trans ?_ hbound
    have hinj : 𝔪 (fun q => q / r)
        ((((𝒞 1 P).filter (fun q => r ∣ q)).filter (fun q : ℕ => ((q : ℕ) : ℤ) ∣ n)) : Set ℕ) :=
      hinj0.mono (fun q hq => 𝒳.mpr (𝒜.mp (𝒳.mp hq)).1)
    rw [← 𝓛 hinj, ← 𝒱 _ Squarefree]
    have hz : ∑ s ∈ ((((𝒞 1 P).filter (fun q => r ∣ q)).filter
        (fun q : ℕ => ((q : ℕ) : ℤ) ∣ n)).image (fun q => q / r)).filter (fun s => ¬ Squarefree s), g s = 0 := 𝓄 fun s hs => by simp only [hg, if_neg (𝒜.mp hs).2]
    rw [hz, add_zero]
    rw [𝒢 rfl fun s hs => (show g s = (s : ℝ) / (s.totient : ℝ) ^ 2 by
      simp only [hg, if_pos (𝒜.mp hs).2])]
    refine 𝒣 ?_ fun s _ _ => by positivity
    intro s hs
    obtain ⟨hs1, hsq⟩ := 𝒜.mp hs
    obtain ⟨q, hq, rfl⟩ := 𝔅.mp hs1
    obtain ⟨hq', hqn⟩ := 𝒜.mp hq
    obtain ⟨_, ⟨t, rfl⟩⟩ := 𝒜.mp hq'
    rw [𝓺 _ (show 0 < r by omega)] at hsq ⊢
    refine 𝒜.mpr ⟨𝒸.mpr ⟨?_, 𝖉.mpr hn0⟩, hsq⟩
    have h2 : (t : ℤ) ∣ n := dvd_trans ⟨r, by push_cast; ring⟩ hqn
    exact 𝕍.mp h2
  have hrkk0 : (0 : ℝ) ≤ (rkk k L 0 : ℝ) := 𝒰 _
  nlinarith [mul_le_mul_of_nonneg_left hA hrkk0, hB]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real
namespace Gallagher
def oddRad (r : ℕ) : ℕ := ∏ p ∈ r.primeFactors.filter (· ≠ 2), p
lemma oddRad_primes (r : ℕ) : ∀ p ∈ r.primeFactors.filter (· ≠ 2), p.Prime := fun p hp => 𝒡 (𝒜.mp hp).1
lemma oddRad_odd (r : ℕ) : Odd (oddRad r) := by
  unfold oddRad
  refine Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one fun p hp => ?_
  obtain ⟨hp1, hp2⟩ := 𝒜.mp hp
  exact (𝒡 hp1).odd_of_ne_two hp2
lemma oddRad_squarefree (r : ℕ) : Squarefree (oddRad r) := by
  unfold oddRad
  exact 𝕠 (fun p hp q hq hpq =>
    Č.mp ((𝔴 (oddRad_primes r p hp) (oddRad_primes r q hq)).mpr hpq))
    (fun p hp => (oddRad_primes r p hp).prime.squarefree)
lemma oddRad_dvd (r : ℕ) : oddRad r ∣ r := 𝓧 r (fun p hp => (oddRad_primes r p hp).prime)
    (fun p hp => 𝒹 (𝒜.mp hp).1)
lemma oddRad_pos (r : ℕ) : 0 < oddRad r := (oddRad_odd r).pos
lemma div_totient_le_two_oddRad {r : ℕ} (hr : 1 ≤ r) :
    (r : ℝ) / (r.totient : ℝ) ≤ 2 * ((oddRad r : ℝ) / ((oddRad r).totient : ℝ)) := by
  rw [div_totient_eq_prod_primeFactors hr, div_totient_eq_prod_primeFactors (oddRad_pos r),
    oddRad, primeFactors_prod_of_prime (oddRad_primes r)]
  rw [← 𝕲 r.primeFactors (fun p => p ≠ 2)]
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_right _ (𝓽 fun p hp => by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (oddRad_primes r p hp).two_le
    exact div_nonneg (by linarith) (by linarith))
  have hsub : r.primeFactors.filter (fun p => ¬ p ≠ 2) ⊆ {2} := fun p hp => by
    have := (𝒜.mp hp).2; simp only [ne_eq, not_not] at this; simp [this]
  rcases Finset.subset_singleton_iff.mp hsub with h | h
  · rw [h, 𝖇]; norm_num
  · rw [h, Finset.prod_singleton]; norm_num
lemma one_lt_log_three : 1 < 𝒝 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := 𝔲; linarith
lemma ord2_ge_log {f : ℕ} (hf : Odd f) (hf1 : 1 < f) : 𝒝 (f : ℝ) ≤ (ord2 f : ℝ) := by
  have hlt := lt_two_pow_ord2 hf hf1
  have hltR : (f : ℝ) < (2 : ℝ) ^ ord2 f := by exact_mod_cast hlt
  have hlog := Real.log_lt_log (by positivity) hltR
  rw [𝓩] at hlog
  have hl2 : 𝒝 2 < 1 := by
    rw [𝕨 (by norm_num)]; have := 𝕕; linarith
  have hk0 : (0 : ℝ) ≤ ord2 f := 𝒰 _
  nlinarith [𝔑 (show (1 : ℝ) < 2 by norm_num)]
noncomputable def Kdecay : ℝ := 2 * 𝒠 40 * 66 ^ 16
lemma Kdecay_pos : 0 < Kdecay := by unfold Kdecay; positivity
theorem ratio_ord_le_decay {f : ℕ} (hf : Odd f) (hf3 : 3 ≤ f) :
    ((f : ℝ) / (f.totient : ℝ)) ^ 2 / 𝒤 (ord2 f : ℝ) ≤ Kdecay * 𝒝 (f : ℝ) ^ (-(1 / 4 : ℝ)) := by
  set t : ℝ := 𝒝 (f : ℝ) with ht
  have ht1 : 1 ≤ t := by
    have := one_lt_log_three
    have h3 : 𝒝 3 ≤ t := 𝒯 (by norm_num) (by exact_mod_cast hf3)
    linarith
  have ht0 : 0 < t := by linarith
  have hratio := prod_prime_ratio_le hf3
  have hr0 : 0 ≤ (f : ℝ) / (f.totient : ℝ) := by positivity
  have hsq : ((f : ℝ) / (f.totient : ℝ)) ^ 2 ≤ 𝒠 40 * (𝒝 (t + 2) + 2) ^ 16 := by
    calc ((f : ℝ) / (f.totient : ℝ)) ^ 2 ≤ (𝒠 20 * (𝒝 (t + 2) + 2) ^ 8) ^ 2 :=
          pow_le_pow_left₀ hr0 hratio 2
      _ = 𝒠 40 * (𝒝 (t + 2) + 2) ^ 16 := by
          rw [mul_pow, ← 𝓠, ← pow_mul]; norm_num
  have hu1 : 1 ≤ (t + 2) ^ (1 / 64 : ℝ) := 𝔩 (by linarith) (by norm_num)
  have hlog : 𝒝 (t + 2) + 2 ≤ 66 * (t + 2) ^ (1 / 64 : ℝ) := by
    have := log_le_64_rpow (show (1 : ℝ) ≤ t + 2 by linarith); linarith
  have hlog0 : 0 ≤ 𝒝 (t + 2) + 2 := by
    have := 𝒴 (show (1 : ℝ) ≤ t + 2 by linarith); linarith
  have h16 : (𝒝 (t + 2) + 2) ^ 16 ≤ 66 ^ 16 * (t + 2) ^ (1 / 4 : ℝ) := by
    calc (𝒝 (t + 2) + 2) ^ 16 ≤ (66 * (t + 2) ^ (1 / 64 : ℝ)) ^ 16 := pow_le_pow_left₀ hlog0 hlog 16
      _ = 66 ^ 16 * (t + 2) ^ (1 / 4 : ℝ) := by
          rw [mul_pow, ← 𝓓 ((t + 2) ^ (1 / 64 : ℝ)), ← 𝓬 (by linarith)]
          norm_num
  have h3t : (t + 2) ^ (1 / 4 : ℝ) ≤ 2 * t ^ (1 / 4 : ℝ) := by
    have h1 : (t + 2) ^ (1 / 4 : ℝ) ≤ (3 * t) ^ (1 / 4 : ℝ) := 𝓣 (by linarith) (by linarith) (by norm_num)
    rw [Ď (by norm_num) ht0.le] at h1
    have h3 : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      rw [show (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) by
        rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← 𝓬 (by norm_num)]; norm_num]
      exact 𝓣 (by norm_num) (by norm_num) (by norm_num)
    have : 0 ≤ t ^ (1 / 4 : ℝ) := Real.rpow_nonneg ht0.le _
    nlinarith
  have hord := ord2_ge_log hf (by omega)
  have hsq_ord : 𝒤 t ≤ 𝒤 (ord2 f : ℝ) := 𝔣 hord
  have hst : 0 < 𝒤 t := 𝕿.mpr ht0
  have hnum : ((f : ℝ) / (f.totient : ℝ)) ^ 2 ≤ Kdecay * t ^ (1 / 4 : ℝ) := by
    unfold Kdecay
    have := mul_le_mul_of_nonneg_left (h16.trans (mul_le_mul_of_nonneg_left h3t (by positivity)))
      (𝓊 40).le
    nlinarith [hsq, this]
  calc ((f : ℝ) / (f.totient : ℝ)) ^ 2 / 𝒤 (ord2 f : ℝ)
      ≤ ((f : ℝ) / (f.totient : ℝ)) ^ 2 / 𝒤 t := div_le_div_of_nonneg_left (by positivity) hst hsq_ord
    _ ≤ Kdecay * t ^ (1 / 4 : ℝ) / 𝒤 t := div_le_div_of_nonneg_right hnum hst.le
    _ = Kdecay * t ^ (-(1 / 4 : ℝ)) := by
        rw [𝔾, mul_div_assoc, ← Real.rpow_sub ht0]; norm_num
theorem ratio_ord_le_const {f : ℕ} (hf : Odd f) :
    ((f : ℝ) / (f.totient : ℝ)) ^ 2 / 𝒤 (ord2 f : ℝ) ≤ Kdecay := by
  rcases ĥ f 3 with h | h
  · have hf1 : f = 1 := by obtain ⟨m, rfl⟩ := hf; omega
    subst hf1
    rw [ord2_one]; simp
    have := Kdecay_pos
    unfold Kdecay; nlinarith [𝓎 40, show (1 : ℝ) ≤ 66 ^ 16 from one_le_pow₀ (by norm_num)]
  · refine (ratio_ord_le_decay hf h).trans ?_
    have ht1 : 1 ≤ 𝒝 (f : ℝ) := by
      have := one_lt_log_three
      have h3 : 𝒝 3 ≤ 𝒝 (f : ℝ) := 𝒯 (by norm_num) (by exact_mod_cast h)
      linarith
    have : 𝒝 (f : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
    nlinarith [Kdecay_pos]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
namespace Gallagher
lemma continuous_Uchar (x r : ℕ) [NeZero r] (ξ : DirichletCharacter ℂ r) :
    Continuous (fun β => Uchar x r ξ β) := by
  have : (fun β => Uchar x r ξ β) = fun β => ∑ n ∈ 𝒷 1 x, uCoef r ξ n * eC ((n : ℝ) * β) :=
    funext fun β => Uchar_eq_sum x r ξ β
  rw [this]
  exact continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_eC_mul (n : ℝ))
noncomputable def normU (x r : ℕ) (ξ : DirichletCharacter ℂ r) (β : ℝ) : ℝ :=
  if h : r = 0 then 0 else haveI : NeZero r := ⟨h⟩; ‖Uchar x r ξ β‖
lemma continuous_normU (x r : ℕ) (ξ : DirichletCharacter ℂ r) : Continuous (normU x r ξ) := by
  unfold normU
  by_cases h : r = 0
  · simp only [dif_pos h]; exact continuous_const
  · have : NeZero r := ⟨h⟩
    simp only [dif_neg h]
    exact (continuous_Uchar x r ξ).norm
lemma continuous_errRt (x q : ℕ) [NeZero q] : Continuous (fun β => errRt x q β) := by
  unfold errRt
  exact (continuous_const.mul (continuous_finsetSum _ fun χ _ =>
    continuous_const.mul (continuous_Uchar x q χ).norm)).add continuous_const
lemma errRt_nonneg (x q : ℕ) [NeZero q] (β : ℝ) : 0 ≤ errRt x q β := by
  unfold errRt
  have := E0max_nonneg x q
  positivity
lemma primWeight_le_qWeight (q r : ℕ) [NeZero r] (ξ : DirichletCharacter ℂ r) :
    primWeight q r ξ ≤ qWeight r q := by
  unfold primWeight qWeight
  apply mul_le_mul_of_nonneg_right _ (𝔈 _)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  by_cases hc : 𝒧 (q / r) r
  · rw [if_pos hc]; exact DirichletCharacter.norm_le_one ξ _
  · rw [if_neg hc, MulChar.map_nonunit _ (by rwa [𝓈]), norm_zero]
noncomputable def Bconductor (x r : ℕ) (H : ℕ) : ℝ :=
  ∑ ξ ∈ primChars r, (Real.pi / 2) * 𝒤 ((x : ℝ) + H) * shortErr x H r ξ
lemma shortErr_nonneg (x H r : ℕ) (χ : DirichletCharacter ℂ r) : 0 ≤ shortErr x H r χ := by
  unfold shortErr
  apply mul_nonneg (by positivity)
  exact le_trans (norm_nonneg _) (𝖜 (fun m => ‖shortSum (fun n =>
    (𝒦 n : ℂ) * χ (n : ZMod r) - (if r = 1 then 1 else 0)) x H m‖)
    (𝒻.mpr (Ĥ (x + H))))
lemma Bconductor_nonneg (x r H : ℕ) : 0 ≤ Bconductor x r H := 𝒶 fun ξ _ => mul_nonneg (by positivity) (shortErr_nonneg x H r ξ)
theorem arcs_of_q_le {x L k q : ℕ} [NeZero q] {Δ : ℝ} (hΔ0 : 0 ≤ Δ) (H : ℕ → ℕ)
    (hH : ∀ r ∈ q.divisors, 1 ≤ H r ∧ Δ ≤ 1 / (2 * (H r : ℝ))) :
    ∑ a ∈ unitsBelow q, ∫ β in (-Δ)..Δ, arcIntegrand x L k q a ((a : ℝ) / q + β) ≤
      ((q : ℝ) * Wq k L q) * (2 * ((1 / (q.totient : ℝ)) * ∑ r ∈ q.divisors, qWeight r q * Bconductor x r (H r)) ^ 2 +
        4 * Δ * ((𝒤 (q : ℝ) + 1) * E0max x q) ^ 2) := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast 𝓫.mpr (NeZero.pos q)
  have hW0 : 0 ≤ Wq k L q := 𝒶 fun _ _ => 𝒰 _
  have hqW : 0 ≤ (q : ℝ) * Wq k L q := mul_nonneg (𝒰 q) hW0
  set c : ℝ := (𝒤 (q : ℝ) + 1) * E0max x q with hc
  have hc0 : 0 ≤ c := mul_nonneg (by positivity) (E0max_nonneg x q)
  set I := q.divisors.sigma (fun r => primChars r) with hI
  set g : (Σ r : ℕ, DirichletCharacter ℂ r) → ℝ → ℝ := fun i β =>
    (1 / (q.totient : ℝ)) * primWeight q i.1 i.2 * normU x i.1 i.2 β with hg
  have hgcont : ∀ i ∈ I, Continuous (g i) := fun i _ =>
    continuous_const.mul (continuous_normU x i.1 i.2)
  have hR : ∀ β, errRt x q β ≤ (∑ i ∈ I, g i β) + c := by
    intro β
    have h := errRt_le_primitive x q β
    have e : (1 / (q.totient : ℝ)) * ∑ r ∈ q.divisors, ∑ ξ ∈ primChars r,
        primWeight q r ξ * (if h : r = 0 then 0 else haveI : NeZero r := ⟨h⟩; ‖Uchar x r ξ β‖) =
        ∑ i ∈ I, g i β := by
      rw [Ł, 𝒭]
      refine 𝒢 rfl fun r _ => ?_
      rw [𝒭]
      refine 𝒢 rfl fun ξ _ => ?_
      simp only [hg, normU]; ring
    rw [e] at h; exact h
  set J : Finset (Option (Σ r : ℕ, DirichletCharacter ℂ r)) := insert none (I.map 𝕸)
    with hJ
  set g' : Option (Σ r : ℕ, DirichletCharacter ℂ r) → ℝ → ℝ := fun j β => j.elim c (fun i => g i β) with hg'
  have hnone : none ∉ I.map 𝕸 := by simp
  have hsumJ : ∀ β, ∑ j ∈ J, g' j β = c + ∑ i ∈ I, g i β := by
    intro β
    rw [hJ, 𝔷 hnone, Finset.sum_map]
    rfl
  have hg'cont : ∀ j ∈ J, Continuous (g' j) := by
    intro j hj
    cases j with
    | none => exact continuous_const
    | some i =>
      have hi : i ∈ I := by
        rcases 𝕚.mp hj with h | h
        · exact absurd h (by simp)
        · simpa using h
      exact hgcont i hi
  have hsqJ : ∀ β, errRt x q β ^ 2 ≤ (∑ j ∈ J, g' j β) ^ 2 := by
    intro β
    rw [hsumJ]
    have h1 := hR β
    have h0 := errRt_nonneg x q β
    exact pow_le_pow_left₀ h0 (by linarith) 2
  have hceJ : Continuous (fun β => (∑ j ∈ J, g' j β) ^ 2) :=
    (continuous_finsetSum _ fun j hj => hg'cont j hj).pow 2
  have hce : Continuous (fun β => errRt x q β ^ 2) := (continuous_errRt x q).pow 2
  have h1 : ∫ β in (-Δ)..Δ, errRt x q β ^ 2 ≤ ∫ β in (-Δ)..Δ, (∑ j ∈ J, g' j β) ^ 2 :=
    intervalIntegral.integral_mono_on (by linarith) (hce.intervalIntegrable _ _)
      (hceJ.intervalIntegrable _ _) fun β _ => hsqJ β
  have h2 := integral_sq_sum_le J g' hg'cont (show -Δ ≤ Δ by linarith)
  have hsplitJ : ∑ j ∈ J, 𝒤 (∫ β in (-Δ)..Δ, (g' j β) ^ 2) = 𝒤 (∫ β in (-Δ)..Δ, c ^ 2) + ∑ i ∈ I, 𝒤 (∫ β in (-Δ)..Δ, (g i β) ^ 2) := by
    rw [hJ, 𝔷 hnone, Finset.sum_map]
    rfl
  have hconst : 𝒤 (∫ β in (-Δ)..Δ, c ^ 2) = c * 𝒤 (2 * Δ) := by
    rw [intervalIntegral.integral_const, smul_eq_mul, show Δ - -Δ = 2 * Δ by ring, mul_comm, 𝖀 (sq_nonneg c), 𝕏 hc0]
  rw [hsplitJ, hconst] at h2
  have hsq2Δ : 𝒤 (2 * Δ) ^ 2 = 2 * Δ := 𝔐 (by linarith)
  have hgi : ∀ i ∈ I, 𝒤 (∫ β in (-Δ)..Δ, (g i β) ^ 2) ≤
      (1 / (q.totient : ℝ)) * qWeight i.1 q * ((Real.pi / 2) * 𝒤 ((x : ℝ) + H i.1) *
        shortErr x (H i.1) i.1 i.2) := by
    intro i hi
    obtain ⟨hr, hξ⟩ := 𝓔.mp hi
    have hr0 : i.1 ≠ 0 := Nat.ne_of_gt (𝔛 hr)
    have : NeZero i.1 := ⟨hr0⟩
    have hprim : i.2.IsPrimitive := (𝒜.mp hξ).2
    obtain ⟨hH1, hΔH⟩ := hH i.1 hr
    have hA := sqrt_integral_Uchar_le (x := x) hprim hH1 hΔ0 hΔH
    have hw0 : 0 ≤ (1 / (q.totient : ℝ)) * primWeight q i.1 i.2 := by
      unfold primWeight; positivity
    have hgform : (fun β => (g i β) ^ 2) = fun β => ((1 / (q.totient : ℝ)) * primWeight q i.1 i.2) ^ 2 *
        ‖Uchar x i.1 i.2 β‖ ^ 2 := by
      funext β; simp only [hg, normU, dif_neg hr0]; ring
    rw [hgform, intervalIntegral.integral_const_mul, 𝖀 (sq_nonneg _), 𝕏 hw0]
    calc (1 / (q.totient : ℝ)) * primWeight q i.1 i.2 * 𝒤 (∫ β in (-Δ)..Δ, ‖Uchar x i.1 i.2 β‖ ^ 2)
        ≤ (1 / (q.totient : ℝ)) * primWeight q i.1 i.2 *
            ((Real.pi / 2) * 𝒤 ((x : ℝ) + H i.1) * shortErr x (H i.1) i.1 i.2) :=
          mul_le_mul_of_nonneg_left hA hw0
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg (by positivity) (shortErr_nonneg _ _ _ _))
          exact mul_le_mul_of_nonneg_left (primWeight_le_qWeight q i.1 i.2) (by positivity)
  have hsumB : ∑ i ∈ I, 𝒤 (∫ β in (-Δ)..Δ, (g i β) ^ 2) ≤
      (1 / (q.totient : ℝ)) * ∑ r ∈ q.divisors, qWeight r q * Bconductor x r (H r) := by
    refine (𝒩 hgi).trans (le_of_eq ?_)
    rw [Ł, 𝒭]
    refine 𝒢 rfl fun r _ => ?_
    unfold Bconductor
    rw [𝒭, 𝒭]
    exact 𝒢 rfl fun ξ _ => by ring
  have hS0 : 0 ≤ ∑ i ∈ I, 𝒤 (∫ β in (-Δ)..Δ, (g i β) ^ 2) := 𝒶 fun _ _ => 𝔈 _
  have hint : ∫ β in (-Δ)..Δ, errRt x q β ^ 2 ≤
      2 * ((1 / (q.totient : ℝ)) * ∑ r ∈ q.divisors, qWeight r q * Bconductor x r (H r)) ^ 2 + 4 * Δ * c ^ 2 := by
    set T := (1 / (q.totient : ℝ)) * ∑ r ∈ q.divisors, qWeight r q * Bconductor x r (H r)
    have hT : c * 𝒤 (2 * Δ) + ∑ i ∈ I, 𝒤 (∫ β in (-Δ)..Δ, (g i β) ^ 2) ≤
        c * 𝒤 (2 * Δ) + T := by linarith [hsumB]
    have hpos : 0 ≤ c * 𝒤 (2 * Δ) + ∑ i ∈ I, 𝒤 (∫ β in (-Δ)..Δ, (g i β) ^ 2) :=
      add_nonneg (mul_nonneg hc0 (𝔈 _)) hS0
    have h3 := pow_le_pow_left₀ hpos hT 2
    have h4 : (c * 𝒤 (2 * Δ) + T) ^ 2 ≤ 2 * T ^ 2 + 2 * (c * 𝒤 (2 * Δ)) ^ 2 := by
      nlinarith [sq_nonneg (c * 𝒤 (2 * Δ) - T)]
    have h5 : (c * 𝒤 (2 * Δ)) ^ 2 = 2 * Δ * c ^ 2 := by rw [mul_pow, hsq2Δ]; ring
    linarith [h1, h2, h3, h4, h5]
  have hcont_a : ∀ a ∈ unitsBelow q, IntervalIntegrable (fun β => arcIntegrand x L k q a ((a : ℝ) / q + β))
      volume (-Δ) Δ := fun a _ =>
    ((continuous_arcIntegrand x L k q a).comp (continuous_const.add continuous_id)).intervalIntegrable _ _
  rw [← intervalIntegral.integral_finsetSum hcont_a]
  calc ∫ β in (-Δ)..Δ, ∑ a ∈ unitsBelow q, arcIntegrand x L k q a ((a : ℝ) / q + β)
      ≤ ∫ β in (-Δ)..Δ, errRt x q β ^ 2 * ((q : ℝ) * Wq k L q) := by
        have hcs : Continuous (fun β => ∑ a ∈ unitsBelow q, arcIntegrand x L k q a ((a : ℝ) / q + β)) :=
          continuous_finsetSum _ fun a _ =>
            (continuous_arcIntegrand x L k q a).comp (continuous_const.add continuous_id)
        have hce2 : Continuous (fun β => errRt x q β ^ 2 * ((q : ℝ) * Wq k L q)) :=
          ((continuous_errRt x q).pow 2).mul continuous_const
        exact intervalIntegral.integral_mono_on (by linarith) (hcs.intervalIntegrable _ _)
          (hce2.intervalIntegrable _ _) fun β _ => sum_arcIntegrand_le β
    _ = ((q : ℝ) * Wq k L q) * ∫ β in (-Δ)..Δ, errRt x q β ^ 2 := by
        rw [intervalIntegral.integral_mul_const]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hint hqW
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real
namespace Gallagher
lemma sum_rkk_eq (k L : ℕ) :
    ∑ n ∈ 𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L), (rkk k L n : ℝ) = (L : ℝ) ^ (2 * k) := by
  have h := norm_Gsum_pow_sq_eq_rkk k L 0
  simp only [mul_zero, eC_zero, mul_one] at h
  rw [Gsum_zero, 𝔥] at h
  exact_mod_cast h.symm
lemma Wq_le (k L q : ℕ) : Wq k L q ≤ (L : ℝ) ^ (2 * k) := by
  rw [← sum_rkk_eq k L]
  exact 𝒣 (𝔎 _ _) fun _ _ _ => 𝒰 _
noncomputable def Dord (f : ℕ) : ℝ := ((f : ℝ) / (f.totient : ℝ)) ^ 2 / 𝒤 (ord2 f : ℝ)
theorem V_le_D {k L P r : ℕ} (hk : 1 ≤ k) (hL : 1 ≤ L) (hkL : k ≤ 2 ^ L) (hr : 1 ≤ r) (hP : 1 ≤ P) :
    Vr k L P r ≤ 12 * (𝒠 22 * 2 ^ 80) * (L : ℝ) ^ (2 * k) * Dord (oddRad r) +
      4 * ((oddRad r : ℝ) / ((oddRad r).totient : ℝ)) ^ 2 *
        ((rkk k L 0 : ℝ) * (𝒠 8 * (𝒝 (P : ℝ) + 1)) +
          3 * (𝒠 22 * 2 ^ 80) * (L : ℝ) ^ (2 * k) * ((𝒝 ((L : ℝ) + 2) + 1) / (L : ℝ))) := by
  set f := oddRad r with hf
  set E : ℝ := 𝒠 22 * 2 ^ 80 with hE
  set R : ℝ := ((f : ℝ) / (f.totient : ℝ)) ^ 2 with hR
  set ℓ : ℝ := (𝒝 ((L : ℝ) + 2) + 1) / (L : ℝ) with hℓ
  have hV := V_le (k := k) (L := L) hr hP
  have hSig : ∑ n ∈ (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => n ≠ 0 ∧ (r : ℤ) ∣ n),
      (rkk k L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ)) ≤
      E * (L : ℝ) ^ (2 * k) * (1 / 𝒤 (ord2 f : ℝ) + ℓ) := by
    have h1 := rkk_totient_dvd_avg hk hL hkL (oddRad_odd r) (oddRad_squarefree r)
    rw [← hf, ← 𝔾] at h1
    refine le_trans (𝒣 ?_ fun n _ _ => ?_) h1
    · intro n hn
      obtain ⟨hI, hn0, hrn⟩ := 𝒜.mp hn
      exact 𝒜.mpr ⟨hI, hn0, dvd_trans (𝔜.mpr (oddRad_dvd r)) hrn⟩
    · exact mul_nonneg (𝒰 _) (by positivity)
  have hratio : ((r : ℝ) / (r.totient : ℝ)) ^ 2 ≤ 4 * R := by
    have h := div_totient_le_two_oddRad hr
    have h0 : 0 ≤ (r : ℝ) / (r.totient : ℝ) := by positivity
    calc ((r : ℝ) / (r.totient : ℝ)) ^ 2 ≤ (2 * ((f : ℝ) / (f.totient : ℝ))) ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = 4 * R := by rw [mul_pow, hR]; norm_num
  have hA0 : 0 ≤ (rkk k L 0 : ℝ) * (𝒠 8 * (𝒝 (P : ℝ) + 1)) := by
    have := 𝓡 P; positivity
  have hSig0 : 0 ≤ ∑ n ∈ (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => n ≠ 0 ∧ (r : ℤ) ∣ n),
      (rkk k L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ)) := 𝒶 fun n _ => mul_nonneg (𝒰 _) (by positivity)
  have hsq0 : 0 ≤ 𝒤 (ord2 f : ℝ) := 𝔈 _
  have hR0 : 0 ≤ R := sq_nonneg _
  have hD : R * (1 / 𝒤 (ord2 f : ℝ)) = Dord f := by
    unfold Dord; rw [← hR]; ring
  calc Vr k L P r ≤ ((r : ℝ) / (r.totient : ℝ)) ^ 2 * ((rkk k L 0 : ℝ) * (𝒠 8 * (𝒝 (P : ℝ) + 1)) +
        3 * ∑ n ∈ (𝒞 (-(k * 2 ^ L : ℤ)) (k * 2 ^ L)).filter (fun n => n ≠ 0 ∧ (r : ℤ) ∣ n),
          (rkk k L n : ℝ) * ((n.natAbs : ℝ) / (n.natAbs.totient : ℝ))) := hV
    _ ≤ (4 * R) * ((rkk k L 0 : ℝ) * (𝒠 8 * (𝒝 (P : ℝ) + 1)) +
        3 * (E * (L : ℝ) ^ (2 * k) * (1 / 𝒤 (ord2 f : ℝ) + ℓ))) := by
        apply mul_le_mul hratio _ (by linarith) (by linarith)
        linarith
    _ = 12 * E * (L : ℝ) ^ (2 * k) * (R * (1 / 𝒤 (ord2 f : ℝ))) +
        4 * R * ((rkk k L 0 : ℝ) * (𝒠 8 * (𝒝 (P : ℝ) + 1)) + 3 * E * (L : ℝ) ^ (2 * k) * ℓ) := by
        ring
    _ = _ := by rw [hD]
lemma ratio_sq_le_Phi {f : ℕ} {X : ℝ} (hf : 1 ≤ f) (hfX : (f : ℝ) ≤ X) (hX : 3 ≤ X) :
    ((f : ℝ) / (f.totient : ℝ)) ^ 2 ≤ 𝒠 40 * (𝒝 (𝒝 X + 2) + 2) ^ 16 := by
  have hlogX : 0 ≤ 𝒝 X := 𝒴 (by linarith)
  have hbase : 2 ≤ 𝒝 (𝒝 X + 2) + 2 := by
    have := 𝒴 (show (1 : ℝ) ≤ 𝒝 X + 2 by linarith); linarith
  rcases ĥ f 3 with h | h
  ·
    have hle : (f : ℝ) / (f.totient : ℝ) ≤ 2 := by
      interval_cases f <;> norm_num [Nat.totient_two]
    have h0 : 0 ≤ (f : ℝ) / (f.totient : ℝ) := by positivity
    have h4 : ((f : ℝ) / (f.totient : ℝ)) ^ 2 ≤ 4 := by nlinarith
    have hbig : (4 : ℝ) ≤ 𝒠 40 * (𝒝 (𝒝 X + 2) + 2) ^ 16 := by
      have h1 : (1 : ℝ) ≤ 𝒠 40 := by have := 𝓎 40; linarith
      have h2 : (4 : ℝ) ≤ (𝒝 (𝒝 X + 2) + 2) ^ 16 := by
        calc (4 : ℝ) ≤ 2 ^ 16 := by norm_num
          _ ≤ _ := pow_le_pow_left₀ (by norm_num) hbase 16
      nlinarith
    linarith
  · have h1 := prod_prime_ratio_le h
    have h0 : 0 ≤ (f : ℝ) / (f.totient : ℝ) := by positivity
    have hmono : 𝒝 (𝒝 (f : ℝ) + 2) + 2 ≤ 𝒝 (𝒝 X + 2) + 2 := by
      have hf0 : (0 : ℝ) < f := by exact_mod_cast (show 0 < f by omega)
      have hl : 𝒝 (f : ℝ) ≤ 𝒝 X := 𝒯 hf0 hfX
      have hpos : 0 < 𝒝 (f : ℝ) + 2 := by
        have := 𝓡 f; linarith
      have := 𝒯 hpos (by linarith : 𝒝 (f : ℝ) + 2 ≤ 𝒝 X + 2)
      linarith
    have hb0 : 0 ≤ 𝒝 (𝒝 (f : ℝ) + 2) + 2 := by
      have := 𝒴 (show (1 : ℝ) ≤ 𝒝 (f : ℝ) + 2 by
        have := 𝓡 f; linarith); linarith
    calc ((f : ℝ) / (f.totient : ℝ)) ^ 2 ≤ (𝒠 20 * (𝒝 (𝒝 (f : ℝ) + 2) + 2) ^ 8) ^ 2 :=
          pow_le_pow_left₀ h0 h1 2
      _ = 𝒠 40 * (𝒝 (𝒝 (f : ℝ) + 2) + 2) ^ 16 := by
          rw [mul_pow, ← 𝓠, ← pow_mul]; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hmono 16) (𝓊 40).le
lemma oddRad_ge_of_real_prim {r : ℕ} (hr : 1 < r) (χ : DirichletCharacter ℂ r) (hprim : χ.IsPrimitive)
    (hquad : χ ^ 2 = 1) : r ≤ 8 * oddRad r := by
  obtain ⟨a, r0, ha, hodd, hsq, hrr⟩ := real_prim_conductor_form hr χ hprim hquad
  have hr0 : r0 ∣ oddRad r := by
    rw [← 𝒼 hsq]
    unfold oddRad
    apply 𝖐
    intro p hp
    have hp2 : p ≠ 2 := by
      rintro rfl
      have := 𝒹 hp
      rw [← even_iff_two_dvd] at this
      exact (Nat.not_even_iff_odd.mpr hodd) this
    refine 𝒜.mpr ⟨?_, hp2⟩
    rw [hrr]
    exact 𝓨.mpr ⟨𝒡 hp,
      dvd_mul_of_dvd_right (𝒹 hp) _, by omega⟩
  have hle : r0 ≤ oddRad r := 𝓌 (oddRad_pos r) hr0
  have h2a : 2 ^ a ≤ 8 := by
    calc 2 ^ a ≤ 2 ^ 3 := 𝓰 (by norm_num) ha
      _ = 8 := by norm_num
  calc r = 2 ^ a * r0 := hrr
    _ ≤ 8 * r0 := 𝔁 _ h2a
    _ ≤ 8 * oddRad r := 𝖄 _ hle
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Nat Real ArithmeticFunction BoundingSieve Filter
namespace Gallagher
private noncomputable def invNu : ArithmeticFunction ℝ where
  toFun := fun n => if n = 0 then 0 else (1 : ℝ) / (n : ℝ)
  map_zero' := by simp
private lemma invNu_isMultiplicative : invNu.IsMultiplicative := by
  refine ⟨by simp [invNu], fun {a b} _ => ?_⟩
  by_cases ha : a = 0
  · subst ha; simp [invNu]
  by_cases hb : b = 0
  · subst hb; simp [invNu]
  change (if a * b = 0 then 0 else (1 : ℝ) / ((a * b : ℕ) : ℝ)) =
    (if a = 0 then 0 else (1 : ℝ) / (a : ℝ)) * (if b = 0 then 0 else (1 : ℝ) / (b : ℝ))
  rw [if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb, Nat.cast_mul, one_div_mul_one_div]
private def allPrimesProd (z : ℕ) : ℕ :=
  ∏ p ∈ (𝒞 1 z).filter 𝓁, p
private lemma squarefree_allPrimesProd (z : ℕ) : Squarefree (allPrimesProd z) := by
  have hgen : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → Squarefree (∏ p ∈ S, p) := by
    intro S hS
    induction S using 𝓲 with
    | empty => simp
    | @insert p S hpS ih =>
      have hp := hS p (𝓖 p S)
      have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (𝓘 hq)
      rw [𝓗 hpS, 𝕬]
      refine ⟨?_, hp.squarefree, ih hS'⟩
      refine Ņ fun q hq hqp hqprod => ?_
      have hqeq : q = p := (𝓅 hq hp).mp hqp
      obtain ⟨r, hrS, hqr⟩ := prime_dvd_finset_prod hq hqprod
      have hreq : q = r := (𝓅 hq (hS' r hrS)).mp hqr
      exact hpS (hqeq ▸ hreq ▸ hrS)
  exact hgen _ fun _ hp => (𝒜.mp hp).2
private lemma prime_dvd_allPrimesProd {p z : ℕ} (hp : p.Prime) (hdvd : p ∣ allPrimesProd z) :
    p ≤ z := by
  unfold allPrimesProd at hdvd
  obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hdvd
  obtain ⟨hqI, hqpr⟩ := 𝒜.mp hq
  have heq : p = q := (𝓅 hp hqpr).mp hpq
  exact heq ▸ (𝒨.mp hqI).2
private noncomputable def intervalSieve (a H z : ℕ) : BoundingSieve where
  support := 𝒞 (a + 1) (a + H)
  prodPrimes := allPrimesProd z
  prodPrimes_squarefree := squarefree_allPrimesProd z
  weights := fun _ => 1
  weights_nonneg := fun _ => zero_le_one
  totalMass := (H : ℝ)
  nu := invNu
  nu_mult := invNu_isMultiplicative
  nu_pos_of_prime := fun p hp _ => by
    change (if p = 0 then 0 else (1 : ℝ) / (p : ℝ)) > 0
    rw [if_neg hp.ne_zero]
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    positivity
  nu_lt_one_of_prime := fun p hp _ => by
    change (if p = 0 then 0 else (1 : ℝ) / (p : ℝ)) < 1
    rw [if_neg hp.ne_zero]
    have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    rw [div_lt_one (by linarith only [h2])]; linarith only [h2]
private lemma abs_intervalSieve_rem_le (a H z : ℕ) {d : ℕ} (hd : d ∣ allPrimesProd z) :
    |(intervalSieve a H z).rem d| ≤ 1 := by
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero (intervalSieve a H z).prodPrimes_ne_zero hd
  have hd_pos : 0 < d := 𝓀 hd0
  have hd_r : (0 : ℝ) < d := by exact_mod_cast hd_pos
  have hfilt : (𝒞 (a + 1) (a + H)).filter (fun n : ℕ => d ∣ n) =
      (𝒞 (a / d + 1) ((a + H) / d)).image (fun k : ℕ => d * k) := by
    ext n
    simp only [𝒜, 𝒨, 𝔅]
    constructor
    · rintro ⟨⟨hn1, hn2⟩, k, rfl⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · have h1 : a / d < k := by
          by_contra hle
          have : d * k ≤ d * (a / d) := 𝖄 d (by omega)
          have h2 : d * (a / d) ≤ a := ĉ a d
          omega
        omega
      · exact (Ĭ hd_pos).mpr (by rw [mul_comm]; exact hn2)
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨k, rfl⟩⟩
      · have hdm := 𝔢 a d
        have hml := 𝕖 a hd_pos
        have h1 : d * (a / d + 1) ≤ d * k := 𝖄 d hk1
        rw [Ĵ, mul_one] at h1; omega
      · exact (mul_comm k d ▸ (Ĭ hd_pos).mp hk2)
  have hmult : (intervalSieve a H z).multSum d = (((a + H) / d - a / d : ℕ) : ℝ) := by
    simp only [BoundingSieve.multSum, intervalSieve]
    rw [← 𝓉, hfilt, 𝒿,
      Finset.card_image_of_injective _ (fun k1 k2 h => 𝓳 hd_pos h), 𝓷, nsmul_eq_mul, mul_one, Nat.succ_sub_succ]
  have ha_le : (d : ℝ) * ((a / d : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast ĉ a d
  have ha_lt : (a : ℝ) < (d : ℝ) * (((a / d : ℕ) : ℝ) + 1) := by
    have hdm := 𝔢 a d
    have hml := 𝕖 a hd_pos
    have : a < d * (a / d + 1) := by rw [Ĵ, mul_one]; omega
    exact_mod_cast this
  have haH_le : (d : ℝ) * (((a + H) / d : ℕ) : ℝ) ≤ (a : ℝ) + (H : ℝ) := by
    have : d * ((a + H) / d) ≤ a + H := ĉ (a + H) d
    exact_mod_cast this
  have haH_lt : (a : ℝ) + (H : ℝ) < (d : ℝ) * ((((a + H) / d : ℕ) : ℝ) + 1) := by
    have hdm := 𝔢 (a + H) d
    have hml := 𝕖 (a + H) hd_pos
    have : a + H < d * ((a + H) / d + 1) := by rw [Ĵ, mul_one]; omega
    exact_mod_cast this
  have hmono : a / d ≤ (a + H) / d := ĺ (by omega)
  have hsub_cast : (((a + H) / d - a / d : ℕ) : ℝ) = (((a + H) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) := 𝔆 hmono
  have hnu : (intervalSieve a H z).nu d * (intervalSieve a H z).totalMass = (H : ℝ) / (d : ℝ) := by
    change (if d = 0 then 0 else (1 : ℝ) / (d : ℝ)) * (H : ℝ) = _
    rw [if_neg hd0]; ring
  rw [BoundingSieve.rem, hmult, hsub_cast, hnu, abs_le]
  have h1 : (d : ℝ) * ((((a + H) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ)) ≤ (H : ℝ) + (d : ℝ) := by
    nlinarith only [haH_le, ha_lt]
  have h2 : (H : ℝ) - (d : ℝ) ≤ (d : ℝ) * ((((a + H) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ)) := by
    nlinarith only [ha_le, haH_lt]
  constructor
  · have h2' : (H : ℝ) / (d : ℝ) - 1 ≤ (((a + H) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hd_r]
      have halg : ((((a + H) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) + 1) * (d : ℝ) =
          (d : ℝ) * ((((a + H) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ)) + (d : ℝ) := by ring
      linarith only [h2, halg]
    linarith only [h2']
  · have h1' : (((a + H) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) ≤ (H : ℝ) / (d : ℝ) + 1 := by
      have hmul : ((((a + H) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ)) * (d : ℝ) ≤ (H : ℝ) + (d : ℝ) := by
        linarith only [h1]
      have hdiv : (((a + H) / d : ℕ) : ℝ) - ((a / d : ℕ) : ℝ) ≤ ((H : ℝ) + (d : ℝ)) / (d : ℝ) :=
        (le_div_iff₀ hd_r).mpr hmul
      have hsplit : ((H : ℝ) + (d : ℝ)) / (d : ℝ) = (H : ℝ) / (d : ℝ) + 1 := by
        field_simp [hd_r.ne']
      linarith only [hdiv, hsplit]
    linarith only [h1']
private lemma sum_inv_primeFactors_eq_le (z : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∑ n ∈ (𝒞 1 z).filter (fun n : ℕ => n.primeFactors = S), (1 : ℝ) / (n : ℝ) ≤
      ∏ p ∈ S, (1 : ℝ) / ((p : ℝ) - 1) := by
  induction S using 𝓲 with
  | empty =>
    rw [𝖇]
    have hsub : (𝒞 1 z).filter (fun n : ℕ => n.primeFactors = ∅) ⊆ {1} := by
      intro n hn
      obtain ⟨hI, hpf⟩ := 𝒜.mp hn
      have hn1 : 1 ≤ n := (𝒨.mp hI).1
      have heq1 : n = 1 := by
        by_contra hne
        obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd hne
        have : q ∈ n.primeFactors := 𝓨.mpr ⟨hq, hqn, by omega⟩
        rw [hpf] at this; exact Finset.notMem_empty q this
      exact ğ.mpr heq1
    calc _ ≤ ∑ n ∈ ({1} : Finset ℕ), (1 : ℝ) / (n : ℝ) := 𝒣 hsub fun _ _ _ => by positivity
      _ = 1 := by simp
  | @insert p S hpS ih =>
    have hp := hS p (𝓖 p S)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (𝓘 hq)
    rw [𝓗 hpS]
    let FS := (𝒞 1 z).filter (fun n : ℕ => n.primeFactors = S)
    let FpS := (𝒞 1 z).filter (fun n : ℕ => n.primeFactors = insert p S)
    let fmap : ℕ → ℕ × ℕ := fun n => (n.factorization p, n / p ^ (n.factorization p))
    have hmaps : ∀ n ∈ FpS, fmap n ∈ 𝒞 1 z ×ˢ FS := by
      intro n hn
      obtain ⟨hI, hpf⟩ := 𝒜.mp hn
      obtain ⟨hn1, hnz⟩ := 𝒨.mp hI
      have hpmem : p ∈ n.primeFactors := by rw [hpf]; exact 𝓖 p S
      have hpdvd : p ∣ n := 𝒹 hpmem
      have he1 : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd (by omega) hpdvd
      have hdvd : p ^ (n.factorization p) ∣ n := 𝔱 n p
      have he_le : n.factorization p ≤ z := by
        have h1 : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) := 𝖃 hp.two_le _
        have h2 : p ^ (n.factorization p) ≤ n := 𝓌 hn1 hdvd
        have h3 : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_two_pow_self
        omega
      have hv1 : 1 ≤ n / p ^ (n.factorization p) := 𝕶 (𝓌 hn1 hdvd) (pow_pos hp.pos _)
      have hv_pf : (n / p ^ (n.factorization p)).primeFactors = S := by
        have hmul : p ^ (n.factorization p) * (n / p ^ (n.factorization p)) = n := 𝓵 hdvd
        have hndvd : ¬ p ∣ (n / p ^ (n.factorization p)) := by
          intro hdv
          have hpow : p ^ (n.factorization p + 1) ∣ n := by
            rw [pow_succ]; conv_rhs => rw [← hmul]
            exact mul_dvd_mul_left _ hdv
          have := (hp.pow_dvd_iff_le_factorization (by omega)).mp hpow
          omega
        ext q
        simp only [𝓨, ne_eq]
        constructor
        · rintro ⟨hq, hqv, _⟩
          have hqu : q ∣ n := hqv.trans (Nat.div_dvd_of_dvd hdvd)
          have hqp : q ≠ p := fun h => hndvd (h ▸ hqv)
          have hqmem : q ∈ insert p S := by rw [← hpf]; exact 𝓨.mpr ⟨hq, hqu, by omega⟩
          rcases 𝕚.mp hqmem with rfl | hqS
          · exact absurd rfl hqp
          · exact hqS
        · intro hqS
          have hqp : q ≠ p := fun h => hpS (h ▸ hqS)
          have hqmem : q ∈ n.primeFactors := by rw [hpf]; exact 𝓘 hqS
          obtain ⟨hq, hqn, _⟩ := 𝓨.mp hqmem
          refine ⟨hq, ?_, by omega⟩
          rw [← hmul] at hqn
          rcases hq.dvd_mul.mp hqn with hqpow | hqv
          · exact absurd ((𝓅 hq hp).mp (hq.dvd_of_dvd_pow hqpow)) hqp
          · exact hqv
      dsimp only [fmap]
      exact 𝓶.mpr ⟨𝒨.mpr ⟨he1, he_le⟩,
        𝒜.mpr ⟨𝒨.mpr ⟨hv1, (Ā _ _).trans hnz⟩, hv_pf⟩⟩
    have hinj : 𝔪 fmap ↑FpS := by
      intro n1 _ n2 _ heq
      have h1 := 𝓵 (𝔱 n1 p)
      have h2 := 𝓵 (𝔱 n2 p)
      have hfst : n1.factorization p = n2.factorization p := congrArg Prod.fst heq
      have hsnd : n1 / p ^ (n1.factorization p) = n2 / p ^ (n2.factorization p) := congrArg Prod.snd heq
      rw [← h1, ← h2, hsnd, hfst]
    have hgeom : ∑ e ∈ 𝒞 1 z, ((1 : ℝ) / (p : ℝ)) ^ e ≤ (1 : ℝ) / ((p : ℝ) - 1) := by
      have hp0 : (p : ℝ) ≠ 0 := by linarith only [hp2]
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith only [hp2]
      have hr_lt : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith only [hp2])]; linarith only [hp2]
      have hsplit : ∑ e ∈ 𝒥 (z + 1), ((1 : ℝ) / (p : ℝ)) ^ e =
          1 + ∑ e ∈ 𝒞 1 z, ((1 : ℝ) / (p : ℝ)) ^ e := by
        rw [show 𝒥 (z + 1) = insert 0 (𝒞 1 z) by
          ext k; simp only [𝒻, 𝕚, 𝒨]; omega]
        rw [𝔷 (by simp), pow_zero]
      have hsum : ∑ e ∈ 𝒥 (z + 1), ((1 : ℝ) / (p : ℝ)) ^ e ≤ (p : ℝ) / ((p : ℝ) - 1) := by
        rw [geom_sum_eq hr_lt.ne]
        have hden_pos : 0 < 1 - (1 : ℝ) / (p : ℝ) := by linarith only [hr_lt]
        have hnum_le : 1 - ((1 : ℝ) / (p : ℝ)) ^ (z + 1) ≤ 1 := by
          have : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (z + 1) := by positivity
          linarith only [this]
        have heq : (((1 : ℝ) / (p : ℝ)) ^ (z + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
            (1 - ((1 : ℝ) / (p : ℝ)) ^ (z + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
          rw [← neg_div_neg_eq]; ring
        rw [heq]
        refine (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans_eq ?_
        field_simp [hp0, hp1]
      have hident : (p : ℝ) / ((p : ℝ) - 1) - 1 = 1 / ((p : ℝ) - 1) := by field_simp [hp1]; ring
      linarith only [hsplit, hsum, hident]
    calc ∑ n ∈ FpS, (1 : ℝ) / (n : ℝ)
        = ∑ n ∈ FpS, ((1 : ℝ) / (p : ℝ)) ^ (fmap n).1 * ((1 : ℝ) / ((fmap n).2 : ℝ)) := by
          refine 𝒢 rfl fun n _ => ?_
          have hr : (n : ℝ) = (p : ℝ) ^ (n.factorization p) * ((n / p ^ (n.factorization p) : ℕ) : ℝ) := by
            exact_mod_cast (𝓵 (𝔱 n p)).symm
          dsimp only [fmap]; rw [hr, one_div_pow, one_div_mul_one_div]
      _ = ∑ x ∈ FpS.image fmap, ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) :=
          (𝓛 (f := fun x : ℕ × ℕ => ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ))) hinj).symm
      _ ≤ ∑ x ∈ 𝒞 1 z ×ˢ FS, ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) := 𝒣 (𝓮.mpr hmaps) fun _ _ _ => by positivity
      _ = (∑ e ∈ 𝒞 1 z, ((1 : ℝ) / (p : ℝ)) ^ e) * (∑ v ∈ FS, (1 : ℝ) / (v : ℝ)) := by
          rw [Finset.sum_product, 𝓇]
          refine 𝒢 rfl fun e _ => by dsimp only; exact (𝒭 _ _ _).symm
      _ ≤ ((1 : ℝ) / ((p : ℝ) - 1)) * ∏ q ∈ S, (1 : ℝ) / ((q : ℝ) - 1) :=
          mul_le_mul hgeom (ih hS') (𝒶 fun _ _ => by positivity)
            (div_nonneg zero_le_one (by linarith only [hp2]))
private lemma selbergDenom_intervalSieve_ge (a H z : ℕ) :
    𝒝 ((z : ℝ) + 1) ≤ selbergDenom (intervalSieve a H z) z := by
  let D := (allPrimesProd z).divisors.filter (· ≤ z)
  let rad : ℕ → ℕ := fun n => ∏ p ∈ n.primeFactors, p
  have hmaps : ∀ n ∈ 𝒞 1 z, rad n ∈ D := by
    intro n hn
    obtain ⟨hn1, hnz⟩ := 𝒨.mp hn
    have hrad_dvd_n : rad n ∣ n := 𝓧 _
      (fun p hp => (𝒡 hp).prime) (fun p hp => 𝒹 hp)
    have hsub : n.primeFactors ⊆ (𝒞 1 z).filter 𝓁 := fun p hp => by
      have hpr := 𝒡 hp
      exact 𝒜.mpr ⟨𝒨.mpr ⟨hpr.pos, (𝓌 hn1 (𝒹 hp)).trans hnz⟩, hpr⟩
    exact 𝒜.mpr ⟨𝒸.mpr
      ⟨𝖐 _ _ _ hsub, (intervalSieve a H z).prodPrimes_ne_zero⟩,
      (𝓌 hn1 hrad_dvd_n).trans hnz⟩
  refine (sum_inv_ge_log_succ z).trans ?_
  rw [← 𝖌 hmaps]
  unfold selbergDenom
  refine 𝒩 fun l hl => ?_
  have hlP : l ∣ allPrimesProd z := 𝒪 (𝒜.mp hl).1
  have hl_sq : Squarefree l := (intervalSieve a H z).squarefree_of_dvd_prodPrimes hlP
  have hfilt : (𝒞 1 z).filter (fun n : ℕ => rad n = l) =
      (𝒞 1 z).filter (fun n : ℕ => n.primeFactors = l.primeFactors) := by
    ext n; simp only [𝒜]
    refine and_congr_right fun _ => ?_
    constructor
    · intro hrad; rw [← hrad]; dsimp only [rad]
      ext p
      have hprod0 : ∏ q ∈ n.primeFactors, q ≠ 0 :=
        (𝖕 fun q hq => (𝒡 hq).pos).ne'
      constructor
      · intro hp; exact 𝓨.mpr ⟨𝒡 hp, đ _ hp, hprod0⟩
      · intro hp
        obtain ⟨hpr, hpd, _⟩ := 𝓨.mp hp
        obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hpr hpd
        exact (𝓅 hpr (𝒡 hq)).mp hpq ▸ hq
    · intro hpf; dsimp only [rad]; rw [hpf]; exact 𝒼 hl_sq
  have hsel_eq : (intervalSieve a H z).selbergTerms l = ∏ p ∈ l.primeFactors, (1 : ℝ) / ((p : ℝ) - 1) := by
    rw [BoundingSieve.selbergTerms_apply, ← (intervalSieve a H z).prod_primeFactors_nu hlP, ← 𝔰]
    refine 𝓒 rfl fun p hp => ?_
    have hpr := 𝒡 hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    change invNu p * (1 - invNu p)⁻¹ = _
    have hnu_p : invNu p = (1 : ℝ) / (p : ℝ) := by
      change (if p = 0 then 0 else (1 : ℝ) / (p : ℝ)) = _; rw [if_neg hpr.ne_zero]
    rw [hnu_p]
    have hp0 : (p : ℝ) ≠ 0 := by linarith only [hp2]
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith only [hp2]
    field_simp [hp0, hp1]
  rw [hfilt, hsel_eq]
  exact sum_inv_primeFactors_eq_le z l.primeFactors fun p hp => 𝒡 hp
private lemma card_primes_interval_le {x H a : ℕ} (hx : 4096 ≤ x) (hH : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ)) :
    (((𝒞 (a + 1) (a + H)).filter 𝓁).card : ℝ) ≤ 16 * (H : ℝ) / 𝒝 (x : ℝ) := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hlogx_pos : 0 < 𝒝 (x : ℝ) := 𝔑 (by exact_mod_cast (by omega : 1 < x))
  have hH64 : (64 : ℝ) ≤ (H : ℝ) := by
    have h64 : (64 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
      have h4096 : (64 : ℝ) ^ 2 ≤ (x : ℝ) := by norm_num; exact_mod_cast hx
      calc (64 : ℝ) = ((64 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by rw [← 𝓬 (by norm_num)]; norm_num
        _ ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, 𝓓]
            exact 𝓣 (by positivity) h4096 (by norm_num)
    linarith only [h64, hH]
  have hHpos : (0 : ℝ) < H := by linarith only [hH64]
  set z : ℕ := ⌊(H : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hz2 : 2 ≤ z := by
    have h16 : (2 : ℝ) ^ 4 ≤ (H : ℝ) := by linarith only [hH64]
    have hge2 : (2 : ℝ) ≤ (H : ℝ) ^ (1 / 4 : ℝ) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by rw [← 𝓬 (by norm_num)]; norm_num
        _ ≤ (H : ℝ) ^ (1 / 4 : ℝ) := by
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, 𝓓]
            exact 𝓣 (by positivity) h16 (by norm_num)
    exact 𝖑 hge2
  set s := intervalSieve a H z
  have hcard_le : (((𝒞 (a + 1) (a + H)).filter 𝓁).card : ℝ) ≤ (z : ℝ) + s.siftedSum := by
    let P_all := (𝒞 (a + 1) (a + H)).filter 𝓁
    let P_sm := P_all.filter (· ≤ z)
    let P_bg := P_all.filter (fun p : ℕ => ¬ p ≤ z)
    have hsp : P_all.card = P_sm.card + P_bg.card :=
      (Finset.card_filter_add_card_filter_not (s := P_all) (· ≤ z)).symm
    have hsm : P_sm.card ≤ z := by
      have hsub : P_sm ⊆ 𝒞 1 z := fun p hp =>
        𝒨.mpr ⟨(𝒜.mp (𝒜.mp hp).1).2.pos, (𝒜.mp hp).2⟩
      exact (𝓻 hsub).trans (by rw [𝓷]; omega)
    have hbg : (P_bg.card : ℝ) ≤ s.siftedSum := by
      have hsub : P_bg ⊆ s.support.filter (fun n : ℕ => 𝒧 s.prodPrimes n) := by
        intro p hp
        obtain ⟨hpA, hp_gt⟩ := 𝒜.mp hp
        obtain ⟨hpI, hpr⟩ := 𝒜.mp hpA
        refine 𝒜.mpr ⟨hpI, Ņ fun q hq hqP hqp => ?_⟩
        have hqz := prime_dvd_allPrimesProd hq hqP
        have hqe := (𝓅 hq hpr).mp hqp
        omega
      have hsift : s.siftedSum = ((s.support.filter (fun n : ℕ => 𝒧 s.prodPrimes n)).card : ℝ) := by
        unfold BoundingSieve.siftedSum
        rw [← 𝓉]; simp only [s, intervalSieve, 𝒿, nsmul_eq_mul, mul_one]
      rw [hsift]; exact_mod_cast 𝓻 hsub
    have hcast : (P_all.card : ℝ) = (P_sm.card : ℝ) + (P_bg.card : ℝ) := by exact_mod_cast hsp
    have hsm_r : (P_sm.card : ℝ) ≤ (z : ℝ) := by exact_mod_cast hsm
    linarith only [hcast, hsm_r, hbg]
  have hsel := siftedSum_le_selberg s (by omega : 1 ≤ z)
  have hlogz_ge : 𝒝 (x : ℝ) / 8 ≤ 𝒝 ((z : ℝ) + 1) := by
    have h1 : 𝒝 (x : ℝ) / 2 ≤ 𝒝 (H : ℝ) := by
      have h := 𝒯 (𝓏 hxpos _) hH
      rw [𝔓 hxpos] at h; linarith only [h]
    have h2 : 𝒝 (H : ℝ) / 4 ≤ 𝒝 ((z : ℝ) + 1) := by
      have hlt : (H : ℝ) ^ (1 / 4 : ℝ) < (z : ℝ) + 1 := Ĺ _
      have h := 𝒯 (𝓏 hHpos _) hlt.le
      rw [𝔓 hHpos] at h; linarith only [h]
    linarith only [h1, h2]
  have hmain : s.totalMass / selbergDenom s z ≤ 8 * (H : ℝ) / 𝒝 (x : ℝ) := by
    have hden := hlogz_ge.trans (selbergDenom_intervalSieve_ge a H z)
    calc (H : ℝ) / selbergDenom s z
        ≤ (H : ℝ) / (𝒝 (x : ℝ) / 8) := div_le_div_of_nonneg_left hHpos.le (by positivity) hden
      _ = 8 * (H : ℝ) / 𝒝 (x : ℝ) := by ring
  have herr : ∑ d1 ∈ s.prodPrimes.divisors.filter (· ≤ z),
      ∑ d2 ∈ s.prodPrimes.divisors.filter (· ≤ z), |s.rem (Nat.lcm d1 d2)| ≤ (z : ℝ) ^ 2 := by
    set D := s.prodPrimes.divisors.filter (· ≤ z)
    have hcardD : (D.card : ℝ) ≤ (z : ℝ) := by
      have hsub : D ⊆ 𝒞 1 z := fun d hd => by
        have hd0 := ne_zero_of_dvd_ne_zero s.prodPrimes_ne_zero (𝒪 (𝒜.mp hd).1)
        exact 𝒨.mpr ⟨𝓀 hd0, (𝒜.mp hd).2⟩
      exact_mod_cast (𝓻 hsub).trans (by rw [𝓷]; omega)
    calc ∑ d1 ∈ D, ∑ d2 ∈ D, |s.rem (Nat.lcm d1 d2)|
        ≤ ∑ _d1 ∈ D, ∑ _d2 ∈ D, (1 : ℝ) := 𝒩 fun d1 hd1 => 𝒩 fun d2 hd2 =>
          abs_intervalSieve_rem_le a H z (Ķ (𝒪 (𝒜.mp hd1).1)
            (𝒪 (𝒜.mp hd2).1))
      _ = (D.card : ℝ) ^ 2 := by simp only [𝒿, nsmul_eq_mul, mul_one, sq]
      _ ≤ (z : ℝ) ^ 2 := pow_le_pow_left₀ (𝒰 _) hcardD 2
  have hz2_le : (z : ℝ) ^ 2 ≤ 4 * (H : ℝ) / 𝒝 (x : ℝ) := by
    have hz_le : (z : ℝ) ≤ (H : ℝ) ^ (1 / 4 : ℝ) := 𝕫 (by positivity)
    have hz2_H : (z : ℝ) ^ 2 ≤ (H : ℝ) ^ (1 / 2 : ℝ) := by
      calc (z : ℝ) ^ 2 ≤ ((H : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (𝒰 _) hz_le 2
        _ = (H : ℝ) ^ (1 / 2 : ℝ) := by
            rw [← 𝓓 ((H : ℝ) ^ (1 / 4 : ℝ)) 2, ← 𝓬 hHpos.le]; norm_num
    have hlog_H : 𝒝 (x : ℝ) ≤ 4 * (H : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : 𝒝 (x : ℝ) ≤ 2 * 𝒝 (H : ℝ) := by
        have h := 𝒯 (𝓏 hxpos _) hH
        rw [𝔓 hxpos] at h; linarith only [h]
      have h2 : 𝒝 (H : ℝ) ≤ 2 * (H : ℝ) ^ (1 / 2 : ℝ) := by
        have h := 𝓢 (𝓏 hHpos (1 / 2 : ℝ))
        rw [𝔓 hHpos] at h; linarith only [h]
      linarith only [h1, h2]
    rw [le_div_iff₀ hlogx_pos]
    calc (z : ℝ) ^ 2 * 𝒝 (x : ℝ)
        ≤ (H : ℝ) ^ (1 / 2 : ℝ) * (4 * (H : ℝ) ^ (1 / 2 : ℝ)) :=
          mul_le_mul hz2_H hlog_H hlogx_pos.le (by positivity)
      _ = 4 * ((H : ℝ) ^ (1 / 2 : ℝ) * (H : ℝ) ^ (1 / 2 : ℝ)) := by ring
      _ = 4 * (H : ℝ) := by rw [← 𝕝 hHpos]; norm_num
  have hz_le_z2 : (z : ℝ) ≤ (z : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast (by omega : 1 ≤ z)
    nlinarith only [h1]
  have hsum16 : 8 * (H : ℝ) / 𝒝 (x : ℝ) + 4 * (H : ℝ) / 𝒝 (x : ℝ) + 4 * (H : ℝ) / 𝒝 (x : ℝ) =
      16 * (H : ℝ) / 𝒝 (x : ℝ) := by ring
  linarith only [hcard_le, hsel, hmain, herr, hz2_le, hz_le_z2, hsum16]
private lemma sum_vonMangoldt_not_prime_interval_le {x H a : ℕ} (hx : 4096 ≤ x)
    (hH : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ)) :
    ∑ n ∈ ((𝒷 1 x).filter (fun n : ℕ => a + 1 ≤ n ∧ n ≤ a + H)).filter (fun n : ℕ => ¬ n.Prime),
      vonMangoldt n ≤ 300 * (H : ℝ) := by
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hlogx_pos : 0 < 𝒝 (x : ℝ) := 𝔑 (by exact_mod_cast (by omega : 1 < x))
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le (𝓏 hxpos _) hH
  let Cset := ((𝒷 1 x).filter (fun n : ℕ => a + 1 ≤ n ∧ n ≤ a + H)).filter (fun n : ℕ => ¬ n.Prime)
  let Sqset := Cset.filter (fun n : ℕ => ∃ p : ℕ, p.Prime ∧ n = p ^ 2)
  let Highset := Cset.filter (fun n : ℕ => ¬ ∃ p : ℕ, p.Prime ∧ n = p ^ 2)
  rw [← 𝒱 Cset (fun n : ℕ => ∃ p : ℕ, p.Prime ∧ n = p ^ 2)]
  have hsq_le : ∑ n ∈ Sqset, vonMangoldt n ≤ 12 * (H : ℝ) := by
    by_cases haH : a ≤ H
    ·
      have hcard : (Sqset.card : ℝ) ≤ 𝒤 (2 * (H : ℝ)) := by
        have hmaps : ∀ n ∈ Sqset, 𝒽 n ∈ 𝒞 1 (𝒽 (2 * H)) := by
          intro n hn
          obtain ⟨hnC, p, hpr, rfl⟩ := 𝒜.mp hn
          have hle : p ^ 2 ≤ a + H := (𝒜.mp (𝒜.mp hnC).1).2.2
          rw [𝕑 p]
          exact 𝒨.mpr ⟨hpr.pos, ĵ.mpr (by rw [← sq]; omega)⟩
        have hinj : 𝔪 𝒽 ↑Sqset := by
          intro n1 hn1 n2 hn2 heq
          obtain ⟨_, p1, _, rfl⟩ := 𝒜.mp (𝒳.mp hn1)
          obtain ⟨_, p2, _, rfl⟩ := 𝒜.mp (𝒳.mp hn2)
          rw [𝕑 p1, 𝕑 p2] at heq; rw [heq]
        have hnat : Sqset.card ≤ 𝒽 (2 * H) := by
          rw [← 𝖝 hinj]
          exact (𝓻 (𝓮.mpr hmaps)).trans (by rw [𝓷]; omega)
        have h1 : (𝒽 (2 * H) : ℝ) ≤ 𝒤 (2 * (H : ℝ)) := by
          rw [Real.le_sqrt (𝒰 _) (by positivity)]
          exact_mod_cast (by rw [sq]; exact ĳ (2 * H))
        exact (by exact_mod_cast hnat : (Sqset.card : ℝ) ≤ _).trans h1
      have hterm : ∀ n ∈ Sqset, vonMangoldt n ≤ 𝒝 (2 * (H : ℝ)) := by
        intro n hn
        obtain ⟨hnC, p, hpr, rfl⟩ := 𝒜.mp hn
        have hle : p ^ 2 ≤ a + H := (𝒜.mp (𝒜.mp hnC).1).2.2
        have h1 : vonMangoldt (p ^ 2) = 𝒝 (p : ℝ) := vonMangoldt_apply_pow (by norm_num) |> fun h =>
          h.trans (vonMangoldt_apply_prime hpr)
        rw [h1]
        have hp_le : (p : ℝ) ≤ 2 * (H : ℝ) := by
          have : p ≤ p ^ 2 := by rw [sq]; exact Nat.le_mul_self p
          exact_mod_cast (this.trans (by omega : p ^ 2 ≤ 2 * H))
        exact 𝒯 (by exact_mod_cast hpr.pos) hp_le
      have hlog_sqrt : 𝒤 (2 * (H : ℝ)) * 𝒝 (2 * (H : ℝ)) ≤ 4 * (H : ℝ) := by
        have h2H : (0 : ℝ) < 2 * (H : ℝ) := by positivity
        have hl : 𝒝 (2 * (H : ℝ)) ≤ 2 * 𝒤 (2 * (H : ℝ)) := by
          have h := 𝓢 (𝕿.mpr h2H)
          rw [Real.log_sqrt h2H.le] at h; linarith only [h]
        calc 𝒤 (2 * (H : ℝ)) * 𝒝 (2 * (H : ℝ))
            ≤ 𝒤 (2 * (H : ℝ)) * (2 * 𝒤 (2 * (H : ℝ))) :=
              mul_le_mul_of_nonneg_left hl (𝔈 _)
          _ = 2 * (𝒤 (2 * (H : ℝ)) * 𝒤 (2 * (H : ℝ))) := by ring
          _ = 4 * (H : ℝ) := by rw [𝔞 h2H.le]; ring
      have hH1 : (1 : ℝ) ≤ (H : ℝ) :=
        (𝔩 (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)).trans hH
      calc ∑ n ∈ Sqset, vonMangoldt n
          ≤ ∑ _n ∈ Sqset, 𝒝 (2 * (H : ℝ)) := 𝒩 hterm
        _ = (Sqset.card : ℝ) * 𝒝 (2 * (H : ℝ)) := by rw [𝒿, nsmul_eq_mul]
        _ ≤ 𝒤 (2 * (H : ℝ)) * 𝒝 (2 * (H : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard (𝒴 (by linarith only [hH1]))
        _ ≤ 12 * (H : ℝ) := by linarith only [hlog_sqrt, hHpos]
    ·
      have hH_lt_a : H < a := by omega
      have hcard : (Sqset.card : ℝ) ≤ (H : ℝ) / (2 * (x : ℝ) ^ (1 / 4 : ℝ)) + 1 := by
        have hmaps : ∀ n ∈ Sqset, 𝒽 n ∈ 𝒞 (𝒽 a + 1) (𝒽 (a + H)) := by
          intro n hn
          obtain ⟨hnC, p, _, rfl⟩ := 𝒜.mp hn
          obtain ⟨h1, h2⟩ := (𝒜.mp (𝒜.mp hnC).1).2
          rw [𝕑 p]
          refine 𝒨.mpr ⟨?_, ĵ.mpr (by rw [← sq]; exact h2)⟩
          have : 𝒽 a < p := by
            by_contra hle
            have hpp : p ^ 2 ≤ (𝒽 a) ^ 2 := 𝖃 (by omega) 2
            have hsq := ĳ a
            rw [sq] at h1; rw [sq, sq] at hpp; omega
          omega
        have hinj : 𝔪 𝒽 ↑Sqset := by
          intro n1 hn1 n2 hn2 heq
          obtain ⟨_, p1, _, rfl⟩ := 𝒜.mp (𝒳.mp hn1)
          obtain ⟨_, p2, _, rfl⟩ := 𝒜.mp (𝒳.mp hn2)
          rw [𝕑 p1, 𝕑 p2] at heq; rw [heq]
        have hnat : Sqset.card ≤ 𝒽 (a + H) - 𝒽 a := by
          rw [← 𝖝 hinj]
          exact (𝓻 (𝓮.mpr hmaps)).trans (by rw [𝓷]; omega)
        have hdiff_r : ((𝒽 (a + H) - 𝒽 a : ℕ) : ℝ) ≤
            (H : ℝ) / (2 * (x : ℝ) ^ (1 / 4 : ℝ)) + 1 := by
          have h1 : (𝒽 (a + H) : ℝ) ≤ 𝒤 ((a : ℝ) + (H : ℝ)) := by
            rw [Real.le_sqrt (𝒰 _) (by positivity)]
            exact_mod_cast (by rw [sq]; exact ĳ (a + H))
          have h2 : 𝒤 (a : ℝ) - 1 ≤ (𝒽 a : ℝ) := by
            have hlt : (a : ℝ) < ((𝒽 a : ℝ) + 1) ^ 2 := by
              exact_mod_cast (by rw [sq]; exact Nat.lt_succ_sqrt a : a < (𝒽 a + 1) ^ 2)
            have hsq : 𝒤 (a : ℝ) ≤ (𝒽 a : ℝ) + 1 := by
              rw [𝖎 (by positivity)]; exact hlt.le
            linarith only [hsq]
          have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
          have hsqrt_diff : 𝒤 ((a : ℝ) + (H : ℝ)) - 𝒤 (a : ℝ) ≤
              (H : ℝ) / (2 * 𝒤 (a : ℝ)) := by
            have hden : 0 < 𝒤 ((a : ℝ) + (H : ℝ)) + 𝒤 (a : ℝ) := by positivity
            have hident : (𝒤 ((a : ℝ) + (H : ℝ)) - 𝒤 (a : ℝ)) *
                (𝒤 ((a : ℝ) + (H : ℝ)) + 𝒤 (a : ℝ)) = (H : ℝ) := by
              nlinarith only [𝔞 (by positivity : (0 : ℝ) ≤ (a : ℝ) + (H : ℝ)), 𝔞 ha_pos.le]
            have hge2 : 2 * 𝒤 (a : ℝ) ≤ 𝒤 ((a : ℝ) + (H : ℝ)) + 𝒤 (a : ℝ) := by
              have := 𝔣 (show (a : ℝ) ≤ (a : ℝ) + (H : ℝ) by linarith only [hHpos])
              linarith only [this]
            calc 𝒤 ((a : ℝ) + (H : ℝ)) - 𝒤 (a : ℝ)
                = (H : ℝ) / (𝒤 ((a : ℝ) + (H : ℝ)) + 𝒤 (a : ℝ)) := by
                  rw [eq_div_iff hden.ne']; exact hident
              _ ≤ (H : ℝ) / (2 * 𝒤 (a : ℝ)) :=
                  div_le_div_of_nonneg_left hHpos.le (by positivity) hge2
          have hsqrta_ge : (x : ℝ) ^ (1 / 4 : ℝ) ≤ 𝒤 (a : ℝ) := by
            have hHa : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (a : ℝ) :=
              hH.trans (by exact_mod_cast hH_lt_a.le)
            rw [𝔾]
            calc (x : ℝ) ^ (1 / 4 : ℝ) = ((x : ℝ) ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) := by
                  rw [← 𝓬 hxpos.le]; norm_num
              _ ≤ (a : ℝ) ^ (1 / 2 : ℝ) := 𝓣 (by positivity) hHa (by norm_num)
          have hdiv_le : (H : ℝ) / (2 * 𝒤 (a : ℝ)) ≤ (H : ℝ) / (2 * (x : ℝ) ^ (1 / 4 : ℝ)) :=
            div_le_div_of_nonneg_left hHpos.le (by positivity) (by linarith only [hsqrta_ge])
          have hmono : 𝒽 a ≤ 𝒽 (a + H) := Nat.sqrt_le_sqrt (by omega)
          rw [𝔆 hmono]
          linarith only [h1, h2, hsqrt_diff, hdiv_le]
        exact (by exact_mod_cast hnat : (Sqset.card : ℝ) ≤ _).trans hdiff_r
      have hlogx4 : 𝒝 (x : ℝ) ≤ 4 * (x : ℝ) ^ (1 / 4 : ℝ) := by
        have h := 𝓢 (𝓏 hxpos (1 / 4 : ℝ))
        rw [𝔓 hxpos] at h; linarith only [h]
      have hx14_le_H : (x : ℝ) ^ (1 / 4 : ℝ) ≤ (H : ℝ) :=
        (𝔒 (by exact_mod_cast (by omega : 1 ≤ x)) (by norm_num)).trans hH
      calc ∑ n ∈ Sqset, vonMangoldt n
          ≤ ∑ _n ∈ Sqset, 𝒝 (x : ℝ) := 𝒩 fun n hn => by
            have hnx := (𝓪.mp (𝒜.mp (𝒜.mp (𝒜.mp hn).1).1).1).2
            have hn1 := (𝓪.mp (𝒜.mp (𝒜.mp (𝒜.mp hn).1).1).1).1
            exact vonMangoldt_le_log.trans (𝒯 (by exact_mod_cast hn1) (by exact_mod_cast hnx.le))
        _ = (Sqset.card : ℝ) * 𝒝 (x : ℝ) := by rw [𝒿, nsmul_eq_mul]
        _ ≤ ((H : ℝ) / (2 * (x : ℝ) ^ (1 / 4 : ℝ)) + 1) * (4 * (x : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul hcard hlogx4 hlogx_pos.le (by positivity)
        _ = 2 * (H : ℝ) + 4 * (x : ℝ) ^ (1 / 4 : ℝ) := by
            field_simp [(𝓏 hxpos (1 / 4 : ℝ)).ne']; ring
        _ ≤ 12 * (H : ℝ) := by linarith only [hx14_le_H, hHpos]
  have hhigh_le : ∑ n ∈ Highset, vonMangoldt n ≤ 288 * (H : ℝ) := by
    let P3 := (𝒥 (⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊ + 1)).filter 𝓁
    let Eset := 𝒞 3 (Nat.log 2 x + 1)
    let HighSupp := (P3 ×ˢ Eset).image (fun pe : ℕ × ℕ => pe.1 ^ pe.2)
    have hsub : Highset.filter (fun n : ℕ => vonMangoldt n ≠ 0) ⊆ HighSupp := by
      intro n hn
      obtain ⟨hnH, hvnz⟩ := 𝒜.mp hn
      obtain ⟨hnC, hnsq⟩ := 𝒜.mp hnH
      obtain ⟨hnI, hnp⟩ := 𝒜.mp hnC
      have hnx := (𝓪.mp (𝒜.mp hnI).1).2
      have hpp : IsPrimePow n := by
        by_contra hnot
        exact hvnz (vonMangoldt_eq_zero_iff.mpr hnot)
      obtain ⟨p, e, hpr0, he_pos, rfl⟩ := hpp
      have hpr : p.Prime := Nat.prime_iff.mpr hpr0
      have he3 : 3 ≤ e := by
        by_contra hlt
        have : e = 1 ∨ e = 2 := by omega
        rcases this with rfl | rfl
        · rw [pow_one] at hnp; exact hnp hpr
        · exact hnsq ⟨p, hpr, rfl⟩
      have hp3 : p ^ 3 ≤ x := (𝓰 hpr.pos he3).trans hnx.le
      have hp_le : p ≤ ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊ := by
        refine 𝖑 ?_
        have hpr3 : (p : ℝ) ^ 3 ≤ (x : ℝ) := by exact_mod_cast hp3
        calc (p : ℝ) = ((p : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
              rw [← 𝓬 (𝒰 p)]; norm_num
          _ ≤ (x : ℝ) ^ (1 / 3 : ℝ) := by
              rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, 𝓓]
              exact 𝓣 (by positivity) hpr3 (by norm_num)
      have he_le : e ≤ Nat.log 2 x + 1 := by
        have h2e : 2 ^ e ≤ x := (𝖃 hpr.two_le e).trans hnx.le
        have := 𝔨 (by norm_num : 1 < 2) h2e
        omega
      exact 𝔅.mpr ⟨(p, e), 𝓶.mpr
        ⟨𝒜.mpr ⟨𝒻.mpr (by omega), hpr⟩, 𝒨.mpr ⟨he3, he_le⟩⟩, rfl⟩
    have hcard_high : (HighSupp.card : ℝ) ≤ 2 * (x : ℝ) ^ (1 / 3 : ℝ) * 𝒝 (x : ℝ) := by
      have hP3 : (P3.card : ℝ) ≤ (x : ℝ) ^ (1 / 3 : ℝ) := by
        have hsubP : P3 ⊆ 𝒞 1 ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊ := fun p hp => by
          obtain ⟨hpr_r, hpr⟩ := 𝒜.mp hp
          exact 𝒨.mpr ⟨hpr.pos, Nat.lt_succ_iff.mp (𝒻.mp hpr_r)⟩
        have h1 : P3.card ≤ ⌊(x : ℝ) ^ (1 / 3 : ℝ)⌋₊ :=
          (𝓻 hsubP).trans (by rw [𝓷]; omega)
        exact (by exact_mod_cast h1 : (P3.card : ℝ) ≤ _).trans (𝕫 (by positivity))
      have hE : (Eset.card : ℝ) ≤ 2 * 𝒝 (x : ℝ) := by
        have h1 : Eset.card ≤ Nat.log 2 x := by dsimp [Eset]; rw [𝓷]; omega
        have h2 : (2 : ℝ) ^ (Nat.log 2 x) ≤ (x : ℝ) := by
          exact_mod_cast 𝔄 2 (by omega : x ≠ 0)
        have h3 := 𝒯 (by positivity) h2
        rw [𝓩] at h3
        have hlog2 : (1 / 2 : ℝ) ≤ 𝒝 2 := by linarith only [𝖆]
        have h4 : (Nat.log 2 x : ℝ) ≤ 2 * 𝒝 (x : ℝ) := by
          have := mul_le_mul_of_nonneg_left hlog2 (𝒰 (α := ℝ) (Nat.log 2 x))
          linarith only [h3, this]
        exact (by exact_mod_cast h1 : (Eset.card : ℝ) ≤ _).trans h4
      have hc : HighSupp.card ≤ P3.card * Eset.card :=
        Finset.card_image_le.trans (by rw [Finset.card_product])
      calc (HighSupp.card : ℝ) ≤ (P3.card : ℝ) * (Eset.card : ℝ) := by exact_mod_cast hc
        _ ≤ (x : ℝ) ^ (1 / 3 : ℝ) * (2 * 𝒝 (x : ℝ)) :=
            mul_le_mul hP3 hE (𝒰 _) (by positivity)
        _ = 2 * (x : ℝ) ^ (1 / 3 : ℝ) * 𝒝 (x : ℝ) := by ring
    have hlog2 : (𝒝 (x : ℝ)) ^ 2 ≤ 144 * (x : ℝ) ^ (1 / 6 : ℝ) := by
      have h1 : 𝒝 (x : ℝ) ≤ 12 * (x : ℝ) ^ (1 / 12 : ℝ) := by
        have h := 𝓢 (𝓏 hxpos (1 / 12 : ℝ))
        rw [𝔓 hxpos] at h; linarith only [h]
      calc (𝒝 (x : ℝ)) ^ 2 ≤ (12 * (x : ℝ) ^ (1 / 12 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hlogx_pos.le h1 2
        _ = 144 * ((x : ℝ) ^ (1 / 12 : ℝ)) ^ 2 := by rw [mul_pow]; norm_num
        _ = 144 * (x : ℝ) ^ (1 / 6 : ℝ) := by
            rw [← 𝓓 ((x : ℝ) ^ (1 / 12 : ℝ)) 2, ← 𝓬 hxpos.le]; norm_num
    calc ∑ n ∈ Highset, vonMangoldt n
        = ∑ n ∈ Highset.filter (fun n : ℕ => vonMangoldt n ≠ 0), vonMangoldt n := by
          rw [𝓉 (s := Highset)]
          exact 𝒢 rfl fun n _ => by by_cases h : vonMangoldt n = 0 <;> simp [h]
      _ ≤ ∑ _n ∈ Highset.filter (fun n : ℕ => vonMangoldt n ≠ 0), 𝒝 (x : ℝ) := 𝒩 fun n hn => by
            have hnI := (𝒜.mp (𝒜.mp (𝒜.mp hn).1).1).1
            exact vonMangoldt_le_log.trans (𝒯
              (by exact_mod_cast (𝓪.mp (𝒜.mp hnI).1).1)
              (by exact_mod_cast (𝓪.mp (𝒜.mp hnI).1).2.le))
      _ ≤ ∑ _n ∈ HighSupp, 𝒝 (x : ℝ) := 𝒣 hsub fun _ _ _ => hlogx_pos.le
      _ = (HighSupp.card : ℝ) * 𝒝 (x : ℝ) := by rw [𝒿, nsmul_eq_mul]
      _ ≤ (2 * (x : ℝ) ^ (1 / 3 : ℝ) * 𝒝 (x : ℝ)) * 𝒝 (x : ℝ) :=
          mul_le_mul_of_nonneg_right hcard_high hlogx_pos.le
      _ = 2 * (x : ℝ) ^ (1 / 3 : ℝ) * (𝒝 (x : ℝ)) ^ 2 := by ring
      _ ≤ 2 * (x : ℝ) ^ (1 / 3 : ℝ) * (144 * (x : ℝ) ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog2 (by positivity)
      _ = 288 * ((x : ℝ) ^ (1 / 3 : ℝ) * (x : ℝ) ^ (1 / 6 : ℝ)) := by ring
      _ = 288 * (x : ℝ) ^ (1 / 2 : ℝ) := by rw [← 𝕝 hxpos]; norm_num
      _ ≤ 288 * (H : ℝ) := mul_le_mul_of_nonneg_left hH (by norm_num)
  linarith only [hsq_le, hhigh_le]
theorem short_interval_upper : ShortIntervalUpperStmt := by
  refine ⟨316, by norm_num, Filter.eventually_atTop.mpr ⟨4096, fun x hx H m hH => ?_⟩⟩
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hlogx_pos : 0 < 𝒝 (x : ℝ) := 𝔑 (by exact_mod_cast (by omega : 1 < x))
  set a : ℕ := m - H
  let I := (𝒷 1 x).filter (fun n : ℕ => m < n + H ∧ n ≤ m)
  let I_box := (𝒷 1 x).filter (fun n : ℕ => a + 1 ≤ n ∧ n ≤ a + H)
  have hsub_box : I ⊆ I_box := by
    intro n hn
    obtain ⟨hnI, hm1, hm2⟩ := 𝒜.mp hn
    have hn1 := (𝓪.mp hnI).1
    exact 𝒜.mpr ⟨hnI, by dsimp [a]; omega, by dsimp [a]; omega⟩
  rw [← 𝓉]
  refine (𝒣 hsub_box fun _ _ _ => vonMangoldt_nonneg).trans ?_
  rw [← 𝒱 I_box 𝓁]
  have hprimes : ∑ n ∈ I_box.filter 𝓁, vonMangoldt n ≤ 16 * (H : ℝ) := by
    have hsub_p : I_box.filter 𝓁 ⊆ (𝒞 (a + 1) (a + H)).filter 𝓁 := fun n hn => by
      obtain ⟨hnB, hpr⟩ := 𝒜.mp hn
      obtain ⟨_, ha1, ha2⟩ := 𝒜.mp hnB
      exact 𝒜.mpr ⟨𝒨.mpr ⟨ha1, ha2⟩, hpr⟩
    calc ∑ n ∈ I_box.filter 𝓁, vonMangoldt n
        ≤ ∑ _n ∈ I_box.filter 𝓁, 𝒝 (x : ℝ) := 𝒩 fun n hn => by
          have hnI := (𝒜.mp (𝒜.mp hn).1).1
          exact vonMangoldt_le_log.trans (𝒯
            (by exact_mod_cast (𝓪.mp hnI).1) (by exact_mod_cast (𝓪.mp hnI).2.le))
      _ ≤ ∑ _n ∈ (𝒞 (a + 1) (a + H)).filter 𝓁, 𝒝 (x : ℝ) := 𝒣 hsub_p fun _ _ _ => hlogx_pos.le
      _ = (((𝒞 (a + 1) (a + H)).filter 𝓁).card : ℝ) * 𝒝 (x : ℝ) := by
          rw [𝒿, nsmul_eq_mul]
      _ ≤ (16 * (H : ℝ) / 𝒝 (x : ℝ)) * 𝒝 (x : ℝ) :=
          mul_le_mul_of_nonneg_right (card_primes_interval_le hx hH) hlogx_pos.le
      _ = 16 * (H : ℝ) := div_mul_cancel₀ _ hlogx_pos.ne'
  have hnotp := sum_vonMangoldt_not_prime_interval_le (a := a) hx hH
  linarith only [hprimes, hnotp]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real
namespace Gallagher
theorem shortErr_le_of_upper {x H r : ℕ} {C₀ : ℝ} (χ : DirichletCharacter ℂ r) (hH : 1 ≤ H)
    (hU : ∀ m : ℕ, ∑ n ∈ 𝒷 1 x,
      (if m < n + H ∧ n ≤ m then 𝒦 n else 0) ≤ C₀ * (H : ℝ)) :
    shortErr x H r χ ≤ C₀ + 1 := by
  have hHR : (0 : ℝ) < H := by exact_mod_cast hH
  unfold shortErr
  rw [one_div, inv_mul_le_iff₀ hHR]
  apply Finset.sup'_le
  intro m _
  unfold shortSum
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ 𝒷 1 x, ‖(if m < n + H ∧ n ≤ m then
      ((𝒦 n : ℂ) * χ (n : ZMod r) - (if r = 1 then 1 else 0)) else 0)‖ ≤
      (if m < n + H ∧ n ≤ m then 𝒦 n else 0) +
        (if m < n + H ∧ n ≤ m then 1 else 0) := by
    intro n _
    split_ifs with h hr
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, 𝓱, 𝓜, abs_of_nonneg 𝒺,
        norm_one]
      have := DirichletCharacter.norm_le_one χ (n : ZMod r)
      nlinarith [𝒺 (n := n)]
    · refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, 𝓱, 𝓜, abs_of_nonneg 𝒺,
        norm_zero]
      have := DirichletCharacter.norm_le_one χ (n : ZMod r)
      nlinarith [𝒺 (n := n)]
    · simp
  refine (𝒩 hterm).trans ?_
  rw [𝓑]
  have hcount : ∑ n ∈ 𝒷 1 x, (if m < n + H ∧ n ≤ m then (1 : ℝ) else 0) ≤ (H : ℝ) := by
    rw [← 𝓉, 𝒿, nsmul_eq_mul, mul_one]
    have hsub : (𝒷 1 x).filter (fun n => m < n + H ∧ n ≤ m) ⊆ 𝓦 (m - H) m := by
      intro n hn
      obtain ⟨hI, h1, h2⟩ := 𝒜.mp hn
      have hn1 := (𝓪.mp hI).1
      exact 𝔦.mpr ⟨by omega, h2⟩
    have := 𝓻 hsub
    rw [Nat.card_Ioc] at this
    exact_mod_cast this.trans (by omega)
  have h1 := hU m
  nlinarith
theorem logpow16_le {t : ℝ} (ht : 1 ≤ t) :
    (𝒝 (t + 2) + 2) ^ 16 ≤ 2 * 66 ^ 16 * t ^ (1 / 4 : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hu1 : 1 ≤ (t + 2) ^ (1 / 64 : ℝ) := 𝔩 (by linarith) (by norm_num)
  have hlog : 𝒝 (t + 2) + 2 ≤ 66 * (t + 2) ^ (1 / 64 : ℝ) := by
    have := log_le_64_rpow (show (1 : ℝ) ≤ t + 2 by linarith); linarith
  have hlog0 : 0 ≤ 𝒝 (t + 2) + 2 := by
    have := 𝒴 (show (1 : ℝ) ≤ t + 2 by linarith); linarith
  have h16 : (𝒝 (t + 2) + 2) ^ 16 ≤ 66 ^ 16 * (t + 2) ^ (1 / 4 : ℝ) := by
    calc (𝒝 (t + 2) + 2) ^ 16 ≤ (66 * (t + 2) ^ (1 / 64 : ℝ)) ^ 16 := pow_le_pow_left₀ hlog0 hlog 16
      _ = 66 ^ 16 * (t + 2) ^ (1 / 4 : ℝ) := by
          rw [mul_pow, ← 𝓓 ((t + 2) ^ (1 / 64 : ℝ)), ← 𝓬 (by linarith)]
          norm_num
  have h3t : (t + 2) ^ (1 / 4 : ℝ) ≤ 2 * t ^ (1 / 4 : ℝ) := by
    have h1 : (t + 2) ^ (1 / 4 : ℝ) ≤ (3 * t) ^ (1 / 4 : ℝ) := 𝓣 (by linarith) (by linarith) (by norm_num)
    rw [Ď (by norm_num) ht0.le] at h1
    have h3 : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      rw [show (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) by
        rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← 𝓬 (by norm_num)]; norm_num]
      exact 𝓣 (by norm_num) (by norm_num) (by norm_num)
    have : 0 ≤ t ^ (1 / 4 : ℝ) := Real.rpow_nonneg ht0.le _
    nlinarith
  have : 0 ≤ (66 : ℝ) ^ 16 := by positivity
  nlinarith
noncomputable def Keta : ℝ := 8 * 𝒠 40 * 66 ^ 16 * (16 * 𝒠 8 + 30 * (𝒠 22 * 2 ^ 80))
theorem eta_le {lx L P : ℝ} (hlx : 1 ≤ lx) (hL1 : 1 ≤ L) (hLlx : lx / 2 ≤ L)
    (hP : 0 ≤ 𝒝 P) (hPlx : 𝒝 P ≤ lx) {rk0 : ℝ} (hrk0 : 0 ≤ rk0) (hrk : rk0 ≤ 2 / L ^ 2) :
    4 * (𝒠 40 * (𝒝 (lx + 2) + 2) ^ 16) *
        (rk0 * (𝒠 8 * (𝒝 P + 1)) + 3 * (𝒠 22 * 2 ^ 80) * ((𝒝 (L + 2) + 1) / L)) ≤
      Keta * lx ^ (-(1 / 4 : ℝ)) := by
  have hlx0 : 0 < lx := by linarith
  have hL0 : 0 < L := by linarith
  set E : ℝ := 𝒠 22 * 2 ^ 80 with hE
  have hE0 : 0 < E := by positivity
  have hsl : 0 < 𝒤 lx := 𝕿.mpr hlx0
  have h1 : rk0 * (𝒠 8 * (𝒝 P + 1)) ≤ 16 * 𝒠 8 / 𝒤 lx := by
    have hL2 : lx ^ 2 / 4 ≤ L ^ 2 := by nlinarith
    have hbase : (𝒝 P + 1) / L ^ 2 ≤ 8 / lx := by
      rw [div_le_div_iff₀ (by positivity) hlx0]
      nlinarith
    have hlxs : 8 / lx ≤ 8 / 𝒤 lx := by
      apply div_le_div_of_nonneg_left (by norm_num) hsl
      rw [𝖎 hlx0.le]; nlinarith
    have hmul : rk0 * (𝒠 8 * (𝒝 P + 1)) ≤ (2 / L ^ 2) * (𝒠 8 * (𝒝 P + 1)) :=
      mul_le_mul_of_nonneg_right hrk (by have := 𝓊 8; positivity)
    calc rk0 * (𝒠 8 * (𝒝 P + 1)) ≤ (2 / L ^ 2) * (𝒠 8 * (𝒝 P + 1)) := hmul
      _ = 2 * 𝒠 8 * ((𝒝 P + 1) / L ^ 2) := by ring
      _ ≤ 2 * 𝒠 8 * (8 / 𝒤 lx) := by
          apply mul_le_mul_of_nonneg_left (hbase.trans hlxs) (by positivity)
      _ = 16 * 𝒠 8 / 𝒤 lx := by ring
  have h2 : (𝒝 (L + 2) + 1) / L ≤ 10 / 𝒤 lx := by
    have hl := log_le_2_sqrt (show (1 : ℝ) ≤ L + 2 by linarith)
    rw [← 𝔾] at hl
    have hs3 : 𝒤 (L + 2) ≤ 2 * 𝒤 L := by
      rw [show 2 * 𝒤 L = 𝒤 (4 * L) by
        rw [𝖀 (by norm_num), show 𝒤 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝕏 (by norm_num)]]]
      exact 𝔣 (by linarith)
    have hsL : 1 ≤ 𝒤 L := by rw [Real.one_le_sqrt]; exact hL1
    have hnum : 𝒝 (L + 2) + 1 ≤ 5 * 𝒤 L := by linarith
    have hsqL : 𝒤 L * 𝒤 L = L := 𝔞 hL0.le
    have hLs : 𝒤 lx ≤ 2 * 𝒤 L := by
      rw [show 2 * 𝒤 L = 𝒤 (4 * L) by
        rw [𝖀 (by norm_num), show 𝒤 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, 𝕏 (by norm_num)]]]
      exact 𝔣 (by linarith)
    rw [div_le_div_iff₀ hL0 hsl]
    have hprod : (𝒝 (L + 2) + 1) * 𝒤 lx ≤ (5 * 𝒤 L) * (2 * 𝒤 L) :=
      mul_le_mul hnum hLs (𝔈 _) (by positivity)
    nlinarith
  have hΦ := logpow16_le hlx
  have hpow : lx ^ (1 / 4 : ℝ) / 𝒤 lx = lx ^ (-(1 / 4 : ℝ)) := by
    rw [𝔾, ← Real.rpow_sub hlx0]; norm_num
  have hinner : rk0 * (𝒠 8 * (𝒝 P + 1)) + 3 * E * ((𝒝 (L + 2) + 1) / L) ≤
      (16 * 𝒠 8 + 30 * E) / 𝒤 lx := by
    have : 3 * E * ((𝒝 (L + 2) + 1) / L) ≤ 3 * E * (10 / 𝒤 lx) := by gcongr
    have e : (16 * 𝒠 8 + 30 * E) / 𝒤 lx = 16 * 𝒠 8 / 𝒤 lx +
        3 * E * (10 / 𝒤 lx) := by ring
    linarith
  have hinner0 : 0 ≤ rk0 * (𝒠 8 * (𝒝 P + 1)) + 3 * E * ((𝒝 (L + 2) + 1) / L) := by
    have : 0 ≤ (𝒝 (L + 2) + 1) / L := by
      have := 𝒴 (show (1 : ℝ) ≤ L + 2 by linarith); positivity
    have := 𝓊 8
    positivity
  have hΦ0 : 0 ≤ 𝒠 40 * (𝒝 (lx + 2) + 2) ^ 16 := by positivity
  calc 4 * (𝒠 40 * (𝒝 (lx + 2) + 2) ^ 16) *
        (rk0 * (𝒠 8 * (𝒝 P + 1)) + 3 * E * ((𝒝 (L + 2) + 1) / L))
      ≤ 4 * (𝒠 40 * (2 * 66 ^ 16 * lx ^ (1 / 4 : ℝ))) * ((16 * 𝒠 8 + 30 * E) / 𝒤 lx) := by
        apply mul_le_mul _ hinner hinner0 (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΦ (𝓊 40).le) (by norm_num)
    _ = Keta * (lx ^ (1 / 4 : ℝ) / 𝒤 lx) := by unfold Keta; rw [← hE]; ring
    _ = Keta * lx ^ (-(1 / 4 : ℝ)) := by rw [hpow]
theorem exc_decay_le {θ lf : ℝ} (hθ : 0 < θ) (hlf : (1 / θ) ^ 8 / 2 ≤ lf) :
    lf ^ (-(1 / 4 : ℝ)) ≤ 2 * θ ^ 2 := by
  have hy : 0 < (1 / θ) ^ 8 / 2 := by positivity
  have h1 : lf ^ (-(1 / 4 : ℝ)) ≤ ((1 / θ) ^ 8 / 2) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hy hlf (by norm_num)
  have e1 : ((1 / θ) ^ 8) ^ (-(1 / 4 : ℝ)) = θ ^ 2 := by
    rw [← 𝓓, ← 𝓬 (by positivity)]
    rw [show ((8 : ℕ) : ℝ) * -(1 / 4 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, 𝖂 (by positivity), 𝓓]
    field_simp
  have e2 : (2 : ℝ) ^ (-(1 / 4 : ℝ)) = ((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ := 𝖂 (by norm_num) _
  have heq : ((1 / θ) ^ 8 / 2) ^ (-(1 / 4 : ℝ)) = (2 : ℝ) ^ (1 / 4 : ℝ) * θ ^ 2 := by
    rw [Real.div_rpow (by positivity) (by norm_num), e1, e2, div_inv_eq_mul, mul_comm]
  rw [heq] at h1
  have h3 : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) := 𝔒 (by norm_num) (by norm_num)
      _ = 2 := 𝖁 2
  nlinarith [sq_nonneg θ]
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory
namespace Gallagher
noncomputable def V0c : ℝ := 12 * (𝒠 22 * 2 ^ 80) * Kdecay + 1
noncomputable def Vec : ℝ := 24 * (𝒠 22 * 2 ^ 80) * Kdecay + 1
lemma V0c_pos : 0 < V0c := by unfold V0c; have := Kdecay_pos; positivity
lemma Vec_pos : 0 < Vec := by unfold Vec; have := Kdecay_pos; positivity
lemma Vr_le_theta {x k L P r : ℕ} {θ : ℝ} (hk : 4 ≤ k) (hL : 1 ≤ L) (hkL : k ≤ 2 ^ L) (hr : 1 ≤ r)
    (hrx : r ≤ x) (hP : 1 ≤ P) (hPx : P ≤ x) (hx : 3 ≤ x) (hLlx : 𝒝 x / 2 ≤ L)
    (heta : Keta * 𝒝 x ^ (-(1 / 4 : ℝ)) ≤ θ ^ 2) :
    Vr k L P r ≤ (L : ℝ) ^ (2 * k) * (12 * (𝒠 22 * 2 ^ 80) * Dord (oddRad r) + θ ^ 2) := by
  have hV := V_le_D (k := k) (L := L) (P := P) (by omega) hL hkL hr hP
  set E : ℝ := 𝒠 22 * 2 ^ 80
  set lx : ℝ := 𝒝 x
  have hxR : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have hlx1 : 1 ≤ lx := by
    have := one_lt_log_three
    have h3 : 𝒝 3 ≤ lx := 𝒯 (by norm_num) hxR
    linarith
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hLk : (0 : ℝ) < (L : ℝ) ^ (2 * k) := by positivity
  set f := oddRad r
  have hf1 : 1 ≤ f := oddRad_pos r
  have hfx : (f : ℝ) ≤ x := by
    have : f ≤ r := 𝓌 (by omega) (oddRad_dvd r)
    exact_mod_cast this.trans hrx
  have hR := ratio_sq_le_Phi hf1 hfx hxR
  have hR0 : 0 ≤ ((f : ℝ) / (f.totient : ℝ)) ^ 2 := sq_nonneg _
  have hrk0 : (rkk k L 0 : ℝ) ≤ 2 * (L : ℝ) ^ (2 * k) / (L : ℝ) ^ 2 := by
    have h := rkk_zero_le (k := k) (L := L) (by omega)
    have h' : (rkk k L 0 : ℝ) ≤ 2 * (L : ℝ) ^ (2 * k - 2) := by exact_mod_cast h
    have e : (L : ℝ) ^ (2 * k) = (L : ℝ) ^ (2 * k - 2) * (L : ℝ) ^ 2 := by
      rw [← pow_add]; congr 1; omega
    rw [e, mul_div_assoc, mul_div_cancel_right₀ _ (by positivity)]
    exact h'
  set rk0 : ℝ := (rkk k L 0 : ℝ) / (L : ℝ) ^ (2 * k)
  have hrk0' : rk0 ≤ 2 / (L : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ hLk (by positivity)]
    have := hrk0
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hrk00 : 0 ≤ rk0 := by positivity
  have hP0 : 0 ≤ 𝒝 (P : ℝ) := 𝓡 P
  have hPlx : 𝒝 (P : ℝ) ≤ lx := 𝒯 (by exact_mod_cast hP) (by exact_mod_cast hPx)
  have heta' := eta_le hlx1 hLR hLlx hP0 hPlx hrk00 hrk0'
  have hleft : 4 * ((f : ℝ) / (f.totient : ℝ)) ^ 2 *
      ((rkk k L 0 : ℝ) * (𝒠 8 * (𝒝 (P : ℝ) + 1)) +
        3 * E * (L : ℝ) ^ (2 * k) * ((𝒝 ((L : ℝ) + 2) + 1) / (L : ℝ))) ≤
      (L : ℝ) ^ (2 * k) * θ ^ 2 := by
    have hℓ0 : 0 ≤ (𝒝 ((L : ℝ) + 2) + 1) / (L : ℝ) := by
      have := 𝒴 (show (1 : ℝ) ≤ (L : ℝ) + 2 by linarith); positivity
    have hin0 : 0 ≤ rk0 * (𝒠 8 * (𝒝 (P : ℝ) + 1)) + 3 * E * ((𝒝 ((L : ℝ) + 2) + 1) / (L : ℝ)) := by
      have := 𝓊 8; positivity
    have e : (rkk k L 0 : ℝ) * (𝒠 8 * (𝒝 (P : ℝ) + 1)) +
        3 * E * (L : ℝ) ^ (2 * k) * ((𝒝 ((L : ℝ) + 2) + 1) / (L : ℝ)) =
        (L : ℝ) ^ (2 * k) * (rk0 * (𝒠 8 * (𝒝 (P : ℝ) + 1)) +
          3 * E * ((𝒝 ((L : ℝ) + 2) + 1) / (L : ℝ))) := by
      simp only [rk0]; field_simp
    rw [e]
    calc 4 * ((f : ℝ) / (f.totient : ℝ)) ^ 2 * ((L : ℝ) ^ (2 * k) * (rk0 * (𝒠 8 * (𝒝 (P : ℝ) + 1)) +
          3 * E * ((𝒝 ((L : ℝ) + 2) + 1) / (L : ℝ))))
        = (L : ℝ) ^ (2 * k) * (4 * ((f : ℝ) / (f.totient : ℝ)) ^ 2 * (rk0 * (𝒠 8 * (𝒝 (P : ℝ) + 1)) +
          3 * E * ((𝒝 ((L : ℝ) + 2) + 1) / (L : ℝ)))) := by ring
      _ ≤ (L : ℝ) ^ (2 * k) * (4 * (𝒠 40 * (𝒝 (lx + 2) + 2) ^ 16) *
            (rk0 * (𝒠 8 * (𝒝 (P : ℝ) + 1)) + 3 * E * ((𝒝 ((L : ℝ) + 2) + 1) / (L : ℝ)))) := by
          apply mul_le_mul_of_nonneg_left _ hLk.le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num)) hin0
      _ ≤ (L : ℝ) ^ (2 * k) * (Keta * lx ^ (-(1 / 4 : ℝ))) := mul_le_mul_of_nonneg_left heta' hLk.le
      _ ≤ (L : ℝ) ^ (2 * k) * θ ^ 2 := mul_le_mul_of_nonneg_left heta hLk.le
  calc Vr k L P r ≤ 12 * E * (L : ℝ) ^ (2 * k) * Dord f + 4 * ((f : ℝ) / (f.totient : ℝ)) ^ 2 *
        ((rkk k L 0 : ℝ) * (𝒠 8 * (𝒝 (P : ℝ) + 1)) +
          3 * E * (L : ℝ) ^ (2 * k) * ((𝒝 ((L : ℝ) + 2) + 1) / (L : ℝ))) := hV
    _ ≤ 12 * E * (L : ℝ) ^ (2 * k) * Dord f + (L : ℝ) ^ (2 * k) * θ ^ 2 := by linarith
    _ = _ := by ring
lemma Dord_le_Kdecay (r : ℕ) : Dord (oddRad r) ≤ Kdecay := ratio_ord_le_const (oddRad_odd r)
lemma Vr_le_V0 {x k L P r : ℕ} {θ : ℝ} (hk : 4 ≤ k) (hL : 1 ≤ L) (hkL : k ≤ 2 ^ L) (hr : 1 ≤ r)
    (hrx : r ≤ x) (hP : 1 ≤ P) (hPx : P ≤ x) (hx : 3 ≤ x) (hLlx : 𝒝 x / 2 ≤ L)
    (heta : Keta * 𝒝 x ^ (-(1 / 4 : ℝ)) ≤ θ ^ 2) (hθ1 : θ ^ 2 ≤ 1) :
    Vr k L P r ≤ (L : ℝ) ^ (2 * k) * V0c := by
  have h := Vr_le_theta hk hL hkL hr hrx hP hPx hx hLlx heta
  have hD := Dord_le_Kdecay r
  have hLk : (0 : ℝ) ≤ (L : ℝ) ^ (2 * k) := by positivity
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hLk)
  unfold V0c
  have hE : 0 < 𝒠 22 * 2 ^ 80 := by positivity
  nlinarith
lemma Vr_le_exc {x k L P r : ℕ} {θ : ℝ} (hk : 4 ≤ k) (hL : 1 ≤ L) (hkL : k ≤ 2 ^ L) (hr : 1 < r)
    (hrx : r ≤ x) (hP : 1 ≤ P) (hPx : P ≤ x) (hx : 3 ≤ x) (hLlx : 𝒝 x / 2 ≤ L)
    (heta : Keta * 𝒝 x ^ (-(1 / 4 : ℝ)) ≤ θ ^ 2) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 100)
    (χ : DirichletCharacter ℂ r) (hprim : χ.IsPrimitive) (hquad : χ ^ 2 = 1)
    (hlog : (1 / θ) ^ 8 ≤ 𝒝 (r : ℝ)) :
    Vr k L P r ≤ (L : ℝ) ^ (2 * k) * (θ ^ 2 * Vec) := by
  have h := Vr_le_theta hk hL hkL hr.le hrx hP hPx hx hLlx heta
  have hr8 := oddRad_ge_of_real_prim hr χ hprim hquad
  set f := oddRad r
  have hθinv : (100 : ℝ) ≤ 1 / θ := by rw [le_div_iff₀ hθ]; linarith
  have hθ8 : (100 : ℝ) ^ 8 ≤ (1 / θ) ^ 8 := pow_le_pow_left₀ (by norm_num) hθinv 8
  have hl8 : 𝒝 8 ≤ 3 := by
    rw [𝔿 (by norm_num)]
    have := 𝓎 1
    have h3 : 𝒠 3 = 𝒠 1 ^ 3 := by rw [← 𝓠]; norm_num
    have he2 : (2 : ℝ) ≤ 𝒠 1 := by linarith [𝕕]
    rw [h3]
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 𝒠 1 ^ 3 := pow_le_pow_left₀ (by norm_num) he2 3
  have hrR : (r : ℝ) ≤ 8 * (f : ℝ) := by exact_mod_cast hr8
  have hf0 : (0 : ℝ) < f := by exact_mod_cast oddRad_pos r
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hlogf : 𝒝 (r : ℝ) - 3 ≤ 𝒝 (f : ℝ) := by
    have h1 : 𝒝 (r : ℝ) ≤ 𝒝 (8 * (f : ℝ)) := 𝒯 hr0 hrR
    rw [𝕐 (by norm_num) hf0.ne'] at h1
    linarith
  have hlf : (1 / θ) ^ 8 / 2 ≤ 𝒝 (f : ℝ) := by linarith
  have hf3 : 3 ≤ f := by
    by_contra hc
    push Not at hc
    have : (f : ℝ) ≤ 2 := by exact_mod_cast (show f ≤ 2 by omega)
    have h2 : 𝒝 (f : ℝ) ≤ 𝒝 2 := 𝒯 hf0 this
    have : 𝒝 2 < 1 := by
      rw [𝕨 (by norm_num)]; have := 𝕕; linarith
    linarith
  have hdec := ratio_ord_le_decay (oddRad_odd r) hf3
  have hexc := exc_decay_le hθ hlf
  have hD : Dord f ≤ Kdecay * (2 * θ ^ 2) :=
    hdec.trans (mul_le_mul_of_nonneg_left hexc Kdecay_pos.le)
  have hLk : (0 : ℝ) ≤ (L : ℝ) ^ (2 * k) := by positivity
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hLk)
  unfold Vec
  have hE : 0 < 𝒠 22 * 2 ^ 80 := by positivity
  nlinarith
lemma small_terms_le {x P L k : ℕ} {θ : ℝ} (hP : 1 ≤ P) (hx : 1 ≤ x)
    (hsmall : 16 * (P : ℝ) ^ 3 * (Nat.log 2 x : ℝ) ^ 2 * 𝒝 (P : ℝ) ^ 2 ≤ θ ^ 2 * (x : ℝ) ^ 2) :
    ∑ q ∈ 𝒞 1 P, ((q : ℝ) * Wq k L q) *
        (4 * (1 / ((q : ℝ) * ((x : ℝ) / (P : ℝ)))) * ((𝒤 (q : ℝ) + 1) * E0max x q) ^ 2) ≤
      θ ^ 2 * (x : ℝ) * (L : ℝ) ^ (2 * k) := by
  have hxR : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP
  set N : ℝ := (Nat.log 2 x : ℝ)
  have hN : 0 ≤ N := 𝒰 _
  have hlP : 0 ≤ 𝒝 (P : ℝ) := 𝒴 hPR
  have hLk : (0 : ℝ) ≤ (L : ℝ) ^ (2 * k) := by positivity
  have hterm : ∀ q ∈ 𝒞 1 P, ((q : ℝ) * Wq k L q) *
      (4 * (1 / ((q : ℝ) * ((x : ℝ) / (P : ℝ)))) * ((𝒤 (q : ℝ) + 1) * E0max x q) ^ 2) ≤
      16 * (P : ℝ) ^ 2 * N ^ 2 * 𝒝 (P : ℝ) ^ 2 * (L : ℝ) ^ (2 * k) / (x : ℝ) := by
    intro q hq
    obtain ⟨hq1, hqP⟩ := 𝒨.mp hq
    have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
    have hqP' : (q : ℝ) ≤ P := by exact_mod_cast hqP
    have hW := Wq_le k L q
    have hW0 : 0 ≤ Wq k L q := by
      unfold Wq; exact 𝒶 fun _ _ => 𝒰 _
    have hE0 := E0max_le (show q ≠ 0 by omega) x
    have hE00 := E0max_nonneg x q
    have hlq : 𝒝 (q : ℝ) ≤ 𝒝 (P : ℝ) := 𝒯 (by linarith) hqP'
    have hlq0 : 0 ≤ 𝒝 (q : ℝ) := 𝒴 hqR
    have hE0' : E0max x q ≤ N * 𝒝 (P : ℝ) :=
      hE0.trans (mul_le_mul_of_nonneg_left hlq hN)
    have hsq : (𝒤 (q : ℝ) + 1) ^ 2 ≤ 4 * (P : ℝ) := by
      have h1 : 1 ≤ 𝒤 (q : ℝ) := by rw [Real.one_le_sqrt]; exact hqR
      have h2 := 𝔐 (show (0 : ℝ) ≤ q by linarith)
      nlinarith
    have e : ((q : ℝ) * Wq k L q) *
        (4 * (1 / ((q : ℝ) * ((x : ℝ) / (P : ℝ)))) * ((𝒤 (q : ℝ) + 1) * E0max x q) ^ 2) =
        4 * (P : ℝ) * Wq k L q * (𝒤 (q : ℝ) + 1) ^ 2 * E0max x q ^ 2 / (x : ℝ) := by
      field_simp
    rw [e, div_le_div_iff_of_pos_right hxR]
    have hE2 : E0max x q ^ 2 ≤ (N * 𝒝 (P : ℝ)) ^ 2 := pow_le_pow_left₀ hE00 hE0' 2
    have hs0 : 0 ≤ (𝒤 (q : ℝ) + 1) ^ 2 := sq_nonneg _
    calc 4 * (P : ℝ) * Wq k L q * (𝒤 (q : ℝ) + 1) ^ 2 * E0max x q ^ 2
        ≤ 4 * (P : ℝ) * (L : ℝ) ^ (2 * k) * (4 * (P : ℝ)) * (N * 𝒝 (P : ℝ)) ^ 2 := by
          gcongr
      _ = 16 * (P : ℝ) ^ 2 * N ^ 2 * 𝒝 (P : ℝ) ^ 2 * (L : ℝ) ^ (2 * k) := by ring
  calc _ ≤ ∑ q ∈ 𝒞 1 P,
        16 * (P : ℝ) ^ 2 * N ^ 2 * 𝒝 (P : ℝ) ^ 2 * (L : ℝ) ^ (2 * k) / (x : ℝ) := 𝒩 hterm
    _ = (P : ℝ) * (16 * (P : ℝ) ^ 2 * N ^ 2 * 𝒝 (P : ℝ) ^ 2 * (L : ℝ) ^ (2 * k) / (x : ℝ)) := by
        rw [𝒿, 𝓷, nsmul_eq_mul]; push_cast; ring_nf
    _ = 16 * (P : ℝ) ^ 3 * N ^ 2 * 𝒝 (P : ℝ) ^ 2 * (L : ℝ) ^ (2 * k) / (x : ℝ) := by ring
    _ ≤ θ ^ 2 * (x : ℝ) ^ 2 * (L : ℝ) ^ (2 * k) / (x : ℝ) := by
        apply div_le_div_of_nonneg_right _ hxR.le
        exact mul_le_mul_of_nonneg_right hsmall hLk
    _ = θ ^ 2 * (x : ℝ) * (L : ℝ) ^ (2 * k) := by field_simp
lemma sum_exc_le_sum_E (P : ℕ) (E : Finset (Σ r : ℕ, DirichletCharacter ℂ r))
    (g : (Σ r : ℕ, DirichletCharacter ℂ r) → ℝ) (hg : ∀ e, 0 ≤ g e) :
    ∑ r ∈ 𝒞 1 P, ∑ ξ ∈ 𝓂.filter (fun χ : DirichletCharacter ℂ r =>
        χ.IsPrimitive ∧ (⟨r, χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∈ E), g ⟨r, ξ⟩ ≤
      ∑ e ∈ E, g e := by
  rw [𝔀]
  apply 𝒣
  · intro e he
    rw [𝓔] at he
    exact (𝒜.mp he.2).2.2
  · intro e _ _; exact hg e
lemma sum_card_le_K {ι : Type*} (E : Finset ι) {K : ℕ} (hE : E.card ≤ K) (g : ι → ℝ) {b : ℝ}
    (hb : 0 ≤ b) (hg : ∀ e ∈ E, g e ≤ b) : ∑ e ∈ E, g e ≤ (K : ℝ) * b := by
  calc ∑ e ∈ E, g e ≤ E.card • b := Finset.sum_le_card_nsmul _ _ _ hg
    _ = (E.card : ℝ) * b := nsmul_eq_mul _ _
    _ ≤ (K : ℝ) * b := mul_le_mul_of_nonneg_right (by exact_mod_cast hE) hb
lemma Bconductor_split (x r H : ℕ) (E : Finset (Σ r : ℕ, DirichletCharacter ℂ r)) :
    Bconductor x r H =
      ∑ ξ ∈ 𝓂.filter (fun χ : DirichletCharacter ℂ r =>
        χ.IsPrimitive ∧ (⟨r, χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∉ E),
          (Real.pi / 2) * 𝒤 ((x : ℝ) + H) * shortErr x H r ξ +
      ∑ ξ ∈ 𝓂.filter (fun χ : DirichletCharacter ℂ r =>
        χ.IsPrimitive ∧ (⟨r, χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∈ E),
          (Real.pi / 2) * 𝒤 ((x : ℝ) + H) * shortErr x H r ξ := by
  unfold Bconductor primChars
  rw [← 𝒱 (𝓂.filter DirichletCharacter.IsPrimitive)
    (fun χ : DirichletCharacter ℂ r => (⟨r, χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∈ E), 𝕱, 𝕱, add_comm]
lemma Wq_nonneg (k L q : ℕ) : 0 ≤ Wq k L q := by
  unfold Wq; exact 𝒶 fun _ _ => 𝒰 _
lemma Vr_nonneg (k L P r : ℕ) : 0 ≤ Vr k L P r := by
  unfold Vr
  exact 𝒶 fun q _ =>
    mul_nonneg (mul_nonneg (by positivity) (Wq_nonneg k L q)) (sq_nonneg _)
noncomputable def Aone (Cs D : ℝ) : ℝ :=
  2 * V0c * (Real.pi * Cs) ^ 2 + 2 * (Vec + V0c) * (Real.pi * Cs) * (Real.pi * D)
noncomputable def Atwo (D : ℝ) : ℝ := 2 * Vec * (Real.pi * D) ^ 2 + 1
lemma Aone_nonneg {Cs D : ℝ} (hCs : 0 ≤ Cs) (hD : 0 ≤ D) : 0 ≤ Aone Cs D := by
  unfold Aone; have := V0c_pos; have := Vec_pos; have := 𝓴; positivity
lemma Atwo_pos (D : ℝ) : 0 < Atwo D := by
  unfold Atwo; have := Vec_pos; positivity
lemma core_algebra {s σ β ε θ V₀ Ve Λ2 SB SV : ℝ} (hs : 0 ≤ s) (hσ : 0 ≤ σ) (hβ : 0 ≤ β)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hθ1 : θ ^ 2 ≤ 1) (hV₀ : 0 ≤ V₀) (hVe : 0 ≤ Ve) (hΛ : 0 ≤ Λ2)
    (hSB0 : 0 ≤ SB) (hSB : SB ≤ s * (σ * ε + β)) (hSV : SV ≤ Λ2 * s * (V₀ * σ * ε + θ ^ 2 * Ve * β)) :
    2 * (SB * SV) ≤ (2 * V₀ * σ ^ 2 + 2 * (Ve + V₀) * σ * β) * ε * (s * s) * Λ2 +
      2 * Ve * β ^ 2 * θ ^ 2 * (s * s) * Λ2 := by
  have hθ0 : 0 ≤ θ ^ 2 := sq_nonneg θ
  have hSVb0 : 0 ≤ Λ2 * s * (V₀ * σ * ε + θ ^ 2 * Ve * β) := by positivity
  have h1 : SB * SV ≤ (s * (σ * ε + β)) * (Λ2 * s * (V₀ * σ * ε + θ ^ 2 * Ve * β)) := by
    rcases le_total 0 SV with h | h
    · exact mul_le_mul hSB hSV h (by positivity)
    · have : SB * SV ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hSB0 h
      linarith [mul_nonneg (show 0 ≤ s * (σ * ε + β) by positivity) hSVb0]
  have hεε : ε * ε ≤ ε := by nlinarith
  have hθε : θ ^ 2 * ε ≤ ε := by nlinarith
  have hk : 0 ≤ s * s * Λ2 := by positivity
  have e : (s * (σ * ε + β)) * (Λ2 * s * (V₀ * σ * ε + θ ^ 2 * Ve * β)) =
      (s * s * Λ2) * (V₀ * σ ^ 2 * (ε * ε) + σ * Ve * β * (θ ^ 2 * ε) + β * V₀ * σ * ε +
        Ve * β ^ 2 * θ ^ 2) := by ring
  have h2 : V₀ * σ ^ 2 * (ε * ε) + σ * Ve * β * (θ ^ 2 * ε) + β * V₀ * σ * ε + Ve * β ^ 2 * θ ^ 2 ≤
      (V₀ * σ ^ 2 + (Ve + V₀) * σ * β) * ε + Ve * β ^ 2 * θ ^ 2 := by
    have a1 := mul_le_mul_of_nonneg_left hεε (show 0 ≤ V₀ * σ ^ 2 by positivity)
    have a2 := mul_le_mul_of_nonneg_left hθε (show 0 ≤ σ * Ve * β by positivity)
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 hk
  rw [e] at h1
  nlinarith
theorem err_core {x P L k : ℕ} {θ Cs cs C₀ : ℝ} (hk : 4 ≤ k) (hL : 1 ≤ L) (hkL : k ≤ 2 ^ L)
    (hx : 3 ≤ x) (hLlx : 𝒝 x / 2 ≤ L) (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 100) (hcs : 0 ≤ cs)
    (hCs : 0 ≤ Cs) (hC₀ : 0 ≤ C₀) (hP : 1 ≤ P) (hPx : P ≤ x)
    (hQ : 2 * (P : ℝ) < (x : ℝ) / (P : ℝ))
    (hH : ∀ r ∈ 𝒞 1 P, (x : ℝ) ^ (1 / 2 : ℝ) ≤ (shortLen x P r : ℝ))
    (heta : Keta * 𝒝 x ^ (-(1 / 4 : ℝ)) ≤ θ ^ 2)
    (hsmall : 16 * (P : ℝ) ^ 3 * (Nat.log 2 x : ℝ) ^ 2 * 𝒝 (P : ℝ) ^ 2 ≤ θ ^ 2 * (x : ℝ) ^ 2)
    (E : Finset (Σ r : ℕ, DirichletCharacter ℂ r)) {K : ℕ} (hE : E.card ≤ K)
    (hEp : ∀ e ∈ E, 1 < e.1 ∧ e.1 ≤ P ∧ e.2.IsPrimitive ∧ e.2 ^ 2 = 1 ∧
      (1 / θ) ^ 8 ≤ 𝒝 (e.1 : ℝ))
    (hS : ∑ r ∈ 𝒞 1 P, ∑ χ ∈ (𝓂.filter (fun χ : DirichletCharacter ℂ r =>
        χ.IsPrimitive ∧ (⟨r, χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∉ E)),
          shortErr x (shortLen x P r) r χ ≤ Cs * 𝒠 (-cs / θ))
    (hU : ∀ H m : ℕ, (x : ℝ) ^ (1 / 2 : ℝ) ≤ H → ∑ n ∈ 𝒷 1 x,
      (if m < n + H ∧ n ≤ m then 𝒦 n else 0) ≤ C₀ * (H : ℝ)) :
    ∫ α in Set.Icc (0 : ℝ) 1 ∩ majorArcs P ((x : ℝ) / (P : ℝ)),
        ‖(vonMangoldtSum x α - majorMain x P ((x : ℝ) / (P : ℝ)) α) * (Gsum L α) ^ k‖ ^ 2 ≤
      (Aone Cs ((C₀ + 1) * K) * 𝒠 (-cs / θ) + Atwo ((C₀ + 1) * K) * θ ^ 2) * (x : ℝ) *
        (L : ℝ) ^ (2 * k) := by
  set Q : ℝ := (x : ℝ) / (P : ℝ) with hQdef
  set ε : ℝ := 𝒠 (-cs / θ) with hε
  set Λ2 : ℝ := (L : ℝ) ^ (2 * k) with hΛ2
  set s : ℝ := 𝒤 (x : ℝ) with hs
  have hxR : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hQ0 : 0 < Q := by positivity
  have hε0 : 0 ≤ ε := (𝓊 _).le
  have hε1 : ε ≤ 1 := by
    rw [hε, ĸ]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hθ.le
  have hθsq : θ ^ 2 ≤ 1 := by nlinarith
  have hΛ0 : 0 ≤ Λ2 := by positivity
  have hs0 : 0 ≤ s := 𝔈 _
  have hss : s * s = (x : ℝ) := 𝔞 hx0.le
  have hpi := 𝓴
  have hsq1 : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) := 𝔩 (by linarith) (by norm_num)
  have hH1 : ∀ r ∈ 𝒞 1 P, 1 ≤ shortLen x P r := fun r hr => by
    have := hsq1.trans (hH r hr); exact_mod_cast this
  have hHle : ∀ r ∈ 𝒞 1 P, (shortLen x P r : ℝ) ≤ (r : ℝ) * Q / 2 := fun r hr => by
    have h := 𝕫 (show (0 : ℝ) ≤ ((r : ℝ) * (x : ℝ)) / (2 * (P : ℝ)) by positivity)
    unfold shortLen
    calc _ ≤ ((r : ℝ) * (x : ℝ)) / (2 * (P : ℝ)) := h
      _ = (r : ℝ) * Q / 2 := by rw [hQdef]; field_simp
  have hHx : ∀ r ∈ 𝒞 1 P, (shortLen x P r : ℝ) ≤ x := fun r hr => by
    obtain ⟨_, hrP⟩ := 𝒨.mp hr
    have hrP' : (r : ℝ) ≤ P := by exact_mod_cast hrP
    have h := hHle r hr
    have : (r : ℝ) * Q ≤ (x : ℝ) := by
      rw [hQdef, mul_div_assoc']
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hfac : ∀ r ∈ 𝒞 1 P, (Real.pi / 2) * 𝒤 ((x : ℝ) + (shortLen x P r : ℝ)) ≤
      Real.pi * s := fun r hr => by
    have h1 : 𝒤 ((x : ℝ) + (shortLen x P r : ℝ)) ≤ 2 * s := by
      rw [𝖎 (by positivity)]
      have := hHx r hr
      nlinarith [𝔐 hx0.le]
    nlinarith
  have hseU : ∀ r ∈ 𝒞 1 P, ∀ χ : DirichletCharacter ℂ r,
      shortErr x (shortLen x P r) r χ ≤ C₀ + 1 := fun r hr χ =>
    shortErr_le_of_upper χ (hH1 r hr) (fun m => hU _ m (hH r hr))
  set neR : ℕ → ℝ := fun r => ∑ ξ ∈ 𝓂.filter (fun χ : DirichletCharacter ℂ r =>
      χ.IsPrimitive ∧ (⟨r, χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∉ E),
        (Real.pi / 2) * 𝒤 ((x : ℝ) + (shortLen x P r : ℝ)) * shortErr x (shortLen x P r) r ξ
    with hneR
  set g : (Σ r : ℕ, DirichletCharacter ℂ r) → ℝ := fun e =>
    (Real.pi / 2) * 𝒤 ((x : ℝ) + (shortLen x P e.1 : ℝ)) * shortErr x (shortLen x P e.1) e.1 e.2
    with hg
  set exR : ℕ → ℝ := fun r => ∑ ξ ∈ 𝓂.filter (fun χ : DirichletCharacter ℂ r =>
      χ.IsPrimitive ∧ (⟨r, χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∈ E), g ⟨r, ξ⟩ with hexR
  have hsplit : ∀ r, Bconductor x r (shortLen x P r) = neR r + exR r := fun r =>
    Bconductor_split x r _ E
  have hg0 : ∀ e, 0 ≤ g e := fun e => mul_nonneg (by positivity) (shortErr_nonneg _ _ _ _)
  have hneR0 : ∀ r, 0 ≤ neR r := fun r => 𝒶 fun ξ _ => mul_nonneg (by positivity) (shortErr_nonneg _ _ _ _)
  have hexR0 : ∀ r, 0 ≤ exR r := fun r => 𝒶 fun ξ _ => hg0 _
  have hne : ∑ r ∈ 𝒞 1 P, neR r ≤ s * (Real.pi * Cs * ε) := by
    calc ∑ r ∈ 𝒞 1 P, neR r ≤ ∑ r ∈ 𝒞 1 P,
          ∑ ξ ∈ 𝓂.filter (fun χ : DirichletCharacter ℂ r =>
            χ.IsPrimitive ∧ (⟨r, χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∉ E),
            Real.pi * s * shortErr x (shortLen x P r) r ξ := by
          apply 𝒩; intro r hr
          apply 𝒩; intro ξ _
          exact mul_le_mul_of_nonneg_right (hfac r hr) (shortErr_nonneg _ _ _ _)
      _ = Real.pi * s * ∑ r ∈ 𝒞 1 P,
          ∑ ξ ∈ 𝓂.filter (fun χ : DirichletCharacter ℂ r =>
            χ.IsPrimitive ∧ (⟨r, χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∉ E),
            shortErr x (shortLen x P r) r ξ := by
          rw [𝒭]; simp_rw [𝒭]
      _ ≤ Real.pi * s * (Cs * ε) := mul_le_mul_of_nonneg_left hS (by positivity)
      _ = s * (Real.pi * Cs * ε) := by ring
  have hgE : ∀ e ∈ E, g e ≤ s * (Real.pi * (C₀ + 1)) := fun e he => by
    obtain ⟨h1, h2, -, -, -⟩ := hEp e he
    have hr : e.1 ∈ 𝒞 1 P := 𝒨.mpr ⟨h1.le, h2⟩
    calc g e ≤ Real.pi * s * (C₀ + 1) :=
          mul_le_mul (hfac _ hr) (hseU _ hr _) (shortErr_nonneg _ _ _ _) (by positivity)
      _ = _ := by ring
  have hex : ∑ r ∈ 𝒞 1 P, exR r ≤ s * (Real.pi * ((C₀ + 1) * K)) :=
    (sum_exc_le_sum_E P E g hg0).trans ((sum_card_le_K E hE g (by positivity) hgE).trans
      (le_of_eq (by ring)))
  have hSB : ∑ r ∈ 𝒞 1 P, Bconductor x r (shortLen x P r) ≤
      s * (Real.pi * Cs * ε + Real.pi * ((C₀ + 1) * K)) := by
    simp_rw [hsplit]; rw [𝓑]; nlinarith
  have hVr : ∀ r ∈ 𝒞 1 P, Vr k L P r ≤ Λ2 * V0c := fun r hr => by
    obtain ⟨hr1, hrP⟩ := 𝒨.mp hr
    exact Vr_le_V0 hk hL hkL hr1 (hrP.trans hPx) hP hPx hx hLlx heta hθsq
  have hneV : ∑ r ∈ 𝒞 1 P, neR r * Vr k L P r ≤ Λ2 * V0c * (s * (Real.pi * Cs * ε)) := by
    calc ∑ r ∈ 𝒞 1 P, neR r * Vr k L P r ≤ ∑ r ∈ 𝒞 1 P, neR r * (Λ2 * V0c) := 𝒩 fun r hr => mul_le_mul_of_nonneg_left (hVr r hr) (hneR0 r)
      _ = Λ2 * V0c * ∑ r ∈ 𝒞 1 P, neR r := by rw [𝒭]; simp_rw [mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hne (by have := V0c_pos; positivity)
  set g' : (Σ r : ℕ, DirichletCharacter ℂ r) → ℝ := fun e => Vr k L P e.1 * g e with hg'
  have hg'0 : ∀ e, 0 ≤ g' e := fun e => mul_nonneg (Vr_nonneg _ _ _ _) (hg0 e)
  have hg'E : ∀ e ∈ E, g' e ≤ (Λ2 * (θ ^ 2 * Vec)) * (s * (Real.pi * (C₀ + 1))) := fun e he => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hEp e he
    have hV := Vr_le_exc (P := P) hk hL hkL h1 (h2.trans hPx) hP hPx hx hLlx heta hθ hθ1 e.2 h3 h4 h5
    exact mul_le_mul hV (hgE e he) (hg0 e) (by have := Vec_pos; positivity)
  have hexV : ∑ r ∈ 𝒞 1 P, exR r * Vr k L P r ≤
      (Λ2 * (θ ^ 2 * Vec)) * (s * (Real.pi * ((C₀ + 1) * K))) := by
    have e1 : ∑ r ∈ 𝒞 1 P, exR r * Vr k L P r = ∑ r ∈ 𝒞 1 P,
        ∑ ξ ∈ 𝓂.filter (fun χ : DirichletCharacter ℂ r =>
          χ.IsPrimitive ∧ (⟨r, χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∈ E), g' ⟨r, ξ⟩ := by
      refine 𝒢 rfl fun r _ => ?_
      rw [hexR, 𝓇]
      refine 𝒢 rfl fun ξ _ => ?_
      rw [hg']; ring
    rw [e1]
    exact (sum_exc_le_sum_E P E g' hg'0).trans ((sum_card_le_K E hE g'
      (by have := Vec_pos; positivity) hg'E).trans (le_of_eq (by ring)))
  have hSV : ∑ r ∈ 𝒞 1 P, Bconductor x r (shortLen x P r) * Vr k L P r ≤
      Λ2 * s * (V0c * (Real.pi * Cs) * ε + θ ^ 2 * Vec * (Real.pi * ((C₀ + 1) * K))) := by
    simp_rw [hsplit, add_mul]; rw [𝓑]
    have := add_le_add hneV hexV
    refine this.trans (le_of_eq ?_); ring
  have hSB0 : 0 ≤ ∑ r ∈ 𝒞 1 P, Bconductor x r (shortLen x P r) := 𝒶 fun r _ => Bconductor_nonneg _ _ _
  have hfin := core_algebra hs0 (by positivity : 0 ≤ Real.pi * Cs) (by positivity : 0 ≤ Real.pi * ((C₀ + 1) * K))
    hε0 hε1 hθsq V0c_pos.le Vec_pos.le hΛ0 hSB0 (by linarith [hSB]) hSV
  have hcq : ∀ q : ℕ, 0 ≤ (q : ℝ) / (q.totient : ℝ) ^ 2 * Wq k L q := fun q =>
    mul_nonneg (by positivity) (Wq_nonneg k L q)
  have hqs := qsum_cs P (fun r => Bconductor x r (shortLen x P r)) (fun r => Bconductor_nonneg _ _ _)
    (fun q => (q : ℝ) / (q.totient : ℝ) ^ 2 * Wq k L q) hcq (fun q r => qWeight r q)
  have hsm := small_terms_le (k := k) (L := L) hP (by omega) hsmall
  calc ∫ α in Set.Icc (0 : ℝ) 1 ∩ majorArcs P Q,
        ‖(vonMangoldtSum x α - majorMain x P Q α) * (Gsum L α) ^ k‖ ^ 2
      ≤ ∑ q ∈ 𝒞 1 P, ∑ a ∈ unitsBelow q,
        ∫ β in (-(1 / ((q : ℝ) * Q)))..(1 / ((q : ℝ) * Q)), arcIntegrand x L k q a ((a : ℝ) / q + β) :=
        err_integral_le_arcs hQ
    _ ≤ ∑ q ∈ 𝒞 1 P, ((q : ℝ) * Wq k L q) *
          (2 * ((1 / (q.totient : ℝ)) * ∑ r ∈ q.divisors, qWeight r q * Bconductor x r (shortLen x P r)) ^ 2 +
            4 * (1 / ((q : ℝ) * Q)) * ((𝒤 (q : ℝ) + 1) * E0max x q) ^ 2) := by
        apply 𝒩; intro q hq
        obtain ⟨hq1, hqP⟩ := 𝒨.mp hq
        have : NeZero q := ⟨by omega⟩
        refine arcs_of_q_le (by positivity) (shortLen x P) ?_
        intro r hr
        have hrq : r ≤ q := Nat.divisor_le hr
        have hr1 : 1 ≤ r := 𝔛 hr
        have hrI : r ∈ 𝒞 1 P := 𝒨.mpr ⟨hr1, hrq.trans hqP⟩
        refine ⟨hH1 r hrI, ?_⟩
        have hHpos : (1 : ℝ) ≤ (shortLen x P r : ℝ) := by exact_mod_cast hH1 r hrI
        apply one_div_le_one_div_of_le (by positivity)
        have h := hHle r hrI
        have hrq' : (r : ℝ) ≤ q := by exact_mod_cast hrq
        have h2 : (r : ℝ) * Q ≤ (q : ℝ) * Q := mul_le_mul_of_nonneg_right hrq' hQ0.le
        linarith only [h, h2]
    _ = 2 * ∑ q ∈ 𝒞 1 P, (q : ℝ) / (q.totient : ℝ) ^ 2 * Wq k L q *
          (∑ r ∈ q.divisors, qWeight r q * Bconductor x r (shortLen x P r)) ^ 2 +
        ∑ q ∈ 𝒞 1 P, ((q : ℝ) * Wq k L q) *
          (4 * (1 / ((q : ℝ) * ((x : ℝ) / (P : ℝ)))) * ((𝒤 (q : ℝ) + 1) * E0max x q) ^ 2) := by
        rw [𝒭, ← 𝓑]
        refine 𝒢 rfl fun q _ => ?_
        ring
    _ ≤ 2 * ((∑ r ∈ 𝒞 1 P, Bconductor x r (shortLen x P r)) *
          ∑ r ∈ 𝒞 1 P, Bconductor x r (shortLen x P r) * Vr k L P r) +
        θ ^ 2 * (x : ℝ) * Λ2 := by
        gcongr
        exact hqs
    _ ≤ (2 * V0c * (Real.pi * Cs) ^ 2 + 2 * (Vec + V0c) * (Real.pi * Cs) * (Real.pi * ((C₀ + 1) * K))) * ε *
          (s * s) * Λ2 + 2 * Vec * (Real.pi * ((C₀ + 1) * K)) ^ 2 * θ ^ 2 * (s * s) * Λ2 +
        θ ^ 2 * (x : ℝ) * Λ2 := by
        gcongr
    _ = (Aone Cs ((C₀ + 1) * K) * ε + Atwo ((C₀ + 1) * K) * θ ^ 2) * (x : ℝ) * Λ2 := by
        rw [hss]; unfold Aone Atwo; ring
end Gallagher
end
section
open scoped BigOperators Classical
open Finset Real Complex MeasureTheory Filter
namespace Gallagher
lemma poly_aux {u : ℝ} (hu : 4 ≤ u) : (u ^ 2 + 1) * (2 * u) ≤ u ^ 4 := by
  have hu0 : 0 ≤ u := by linarith
  have a : 4 * u ^ 3 ≤ u ^ 4 := by
    have := mul_le_mul_of_nonneg_right hu (pow_nonneg hu0 3)
    calc 4 * u ^ 3 ≤ u * u ^ 3 := this
      _ = u ^ 4 := by ring
  have b : u ≤ u ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  calc (u ^ 2 + 1) * (2 * u) = 2 * u ^ 3 + 2 * u := by ring
    _ ≤ 2 * u ^ 3 + 2 * u ^ 3 := by linarith only [b]
    _ = 4 * u ^ 3 := by ring
    _ ≤ u ^ 4 := a
lemma eta_threshold {lx θ : ℝ} (hθ : 0 < θ) (hT2 : (Keta / θ ^ 2) ^ 4 ≤ lx) :
    Keta * lx ^ (-(1 / 4 : ℝ)) ≤ θ ^ 2 := by
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hK0 : 0 < Keta := by unfold Keta; positivity
  have ha : 0 < Keta / θ ^ 2 := by positivity
  have hlx0 : 0 < lx := lt_of_lt_of_le (by positivity) hT2
  have h := 𝓣 (by positivity) hT2 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
  have e : ((Keta / θ ^ 2) ^ 4) ^ (1 / 4 : ℝ) = Keta / θ ^ 2 := by
    rw [← 𝓓 (Keta / θ ^ 2) 4, ← 𝓬 ha.le]
    norm_num
  rw [e] at h
  have hl4 : 0 < lx ^ (1 / 4 : ℝ) := 𝓏 hlx0 _
  rw [𝖂 hlx0.le, ← div_eq_mul_inv, div_le_iff₀ hl4]
  rw [div_le_iff₀ hθ2] at h
  linarith only [h]
lemma small_threshold {u lx θ P N : ℝ} (hu : 0 ≤ u) (hP0 : 0 ≤ P) (hPu : P ≤ u)
    (hN0 : 0 ≤ N) (hN : N ≤ 2 * lx) (hlP0 : 0 ≤ 𝒝 P) (hlPu : 𝒝 P ≤ lx)
    (hlx4 : lx ≤ 4 * u) (hθu : 16384 ≤ θ ^ 2 * u) :
    16 * P ^ 3 * N ^ 2 * 𝒝 P ^ 2 ≤ θ ^ 2 * (u ^ 4) ^ 2 := by
  have hlx0 : 0 ≤ lx := le_trans hlP0 hlPu
  calc 16 * P ^ 3 * N ^ 2 * 𝒝 P ^ 2
      ≤ 16 * u ^ 3 * (2 * lx) ^ 2 * lx ^ 2 := by gcongr
    _ = 64 * u ^ 3 * lx ^ 4 := by ring
    _ ≤ 64 * u ^ 3 * (4 * u) ^ 4 := by gcongr
    _ = 16384 * u ^ 7 := by ring
    _ ≤ (θ ^ 2 * u) * u ^ 7 := mul_le_mul_of_nonneg_right hθu (by positivity)
    _ = θ ^ 2 * (u ^ 4) ^ 2 := by ring
lemma err_sizes {x P : ℕ} {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1 / 100) (hPdef : P = ⌊(x : ℝ) ^ θ⌋₊)
    (hT : max (max 6 ((Keta / θ ^ 2) ^ 4)) (65536 / θ ^ 2) ≤ 𝒝 (x : ℝ)) :
    3 ≤ x ∧ 1 ≤ P ∧ P ≤ x ∧ 2 * (P : ℝ) < (x : ℝ) / (P : ℝ) ∧
    (∀ r ∈ 𝒞 1 P, (x : ℝ) ^ (1 / 2 : ℝ) ≤ (shortLen x P r : ℝ)) ∧
    Keta * 𝒝 x ^ (-(1 / 4 : ℝ)) ≤ θ ^ 2 ∧
    16 * (P : ℝ) ^ 3 * (Nat.log 2 x : ℝ) ^ 2 * 𝒝 (P : ℝ) ^ 2 ≤ θ ^ 2 * (x : ℝ) ^ 2 := by
  set lx := 𝒝 (x : ℝ) with hlx
  have hT1 : 6 ≤ lx := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : (Keta / θ ^ 2) ^ 4 ≤ lx := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : 65536 / θ ^ 2 ≤ lx := le_trans (le_max_right _ _) hT
  have hθ2 : 0 < θ ^ 2 := by positivity
  have hθ21 : θ ^ 2 ≤ 1 := by nlinarith
  have hX0 : (0 : ℝ) < x := by
    rcases 𝓹 x with h | h
    · exfalso
      have : lx = 0 := by rw [hlx, h]; simp
      linarith
    · exact_mod_cast h
  have hx1 : 1 ≤ x := by
    have : 0 < x := by exact_mod_cast hX0
    omega
  have hXexp : (x : ℝ) = 𝒠 lx := (Ę hX0).symm
  set u : ℝ := 𝒠 (lx / 4) with hu
  have hu4 : (x : ℝ) = u ^ 4 := by
    rw [hXexp, hu, ← 𝓠]; congr 1; push_cast; ring
  have hsqrt : (x : ℝ) ^ (1 / 2 : ℝ) = u ^ 2 := by
    rw [Ī hX0, hu, ← 𝓠]; congr 1; push_cast; ring
  have hlu : lx / 4 + 1 ≤ u := 𝓎 _
  have hT3' : 65536 ≤ lx := by
    have : (65536 : ℝ) ≤ 65536 / θ ^ 2 := by rw [le_div_iff₀ hθ2]; linarith only [hθ21]
    linarith only [this, hT3]
  have hu4' : 4 ≤ u := by linarith only [hlu, hT3']
  have hu0 : 0 < u := by linarith only [hu4']
  have huu : 16 ≤ u * u := by
    have := mul_le_mul hu4' hu4' (by norm_num) hu0.le
    linarith only [this]
  have hu4e : u ^ 4 = (u * u) * (u * u) := by ring
  have hu4u : u ≤ u ^ 4 := le_self_pow₀ (by linarith only [hu4']) (by norm_num)
  have hXθ1 : 1 ≤ (x : ℝ) ^ θ := 𝔩 (by exact_mod_cast hx1) hθ.le
  have hP1 : 1 ≤ P := by rw [hPdef]; exact 𝖑 (by rw [𝓿]; exact hXθ1)
  have hPR : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have hPu : (P : ℝ) ≤ u := by
    have h1 : (P : ℝ) ≤ (x : ℝ) ^ θ := by rw [hPdef]; exact 𝕫 (by positivity)
    refine h1.trans ?_
    rw [Ī hX0, hu]
    apply 𝔏.mpr
    rw [← hlx]
    have := mul_le_mul_of_nonneg_left (show θ ≤ 1 / 4 by linarith only [hθ1])
      (show 0 ≤ lx by linarith only [hT1])
    linarith only [this]
  have hx3 : 3 ≤ x := by
    have : (3 : ℝ) ≤ x := by rw [hu4]; linarith only [hu4u, hu4']
    exact_mod_cast this
  have hPx : P ≤ x := by
    have : (P : ℝ) ≤ x := by rw [hu4]; linarith only [hu4u, hPu]
    exact_mod_cast this
  have hQ : 2 * (P : ℝ) < (x : ℝ) / (P : ℝ) := by
    rw [lt_div_iff₀ (by linarith only [hPR]), hu4, hu4e]
    have hPP : (P : ℝ) * P ≤ u * u := mul_le_mul hPu hPu (by linarith only [hPR]) hu0.le
    have h3 : 2 * (u * u) < (u * u) * (u * u) :=
      mul_lt_mul_of_pos_right (by linarith only [huu]) (by linarith only [huu])
    linarith only [hPP, h3]
  have hH : ∀ r ∈ 𝒞 1 P, (x : ℝ) ^ (1 / 2 : ℝ) ≤ (shortLen x P r : ℝ) := by
    intro r hr
    obtain ⟨hr1, -⟩ := 𝒨.mp hr
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    have hfl := Ĺ (((r : ℝ) * (x : ℝ)) / (2 * (P : ℝ)))
    have hbig : u ^ 2 + 1 ≤ ((r : ℝ) * (x : ℝ)) / (2 * (P : ℝ)) := by
      rw [le_div_iff₀ (by linarith only [hPR])]
      have h1 : (u ^ 2 + 1) * (2 * (P : ℝ)) ≤ (u ^ 2 + 1) * (2 * u) :=
        mul_le_mul_of_nonneg_left (by linarith only [hPu]) (by positivity)
      have h2 := poly_aux hu4'
      have h3 : u ^ 4 ≤ (r : ℝ) * (x : ℝ) := by
        rw [hu4]; exact le_mul_of_one_le_left (by positivity) hrR
      linarith only [h1, h2, h3]
    rw [hsqrt]; unfold shortLen; linarith only [hfl, hbig]
  have heta := eta_threshold hθ hT2
  have hsmall : 16 * (P : ℝ) ^ 3 * (Nat.log 2 x : ℝ) ^ 2 * 𝒝 (P : ℝ) ^ 2 ≤
      θ ^ 2 * (x : ℝ) ^ 2 := by
    have hlPu : 𝒝 (P : ℝ) ≤ lx := by
      have h1 : 𝒝 (P : ℝ) ≤ 𝒝 u := 𝒯 (by linarith only [hPR]) hPu
      rw [hu, 𝕧] at h1
      linarith only [h1, hT1]
    have hθu : 16384 ≤ θ ^ 2 * u := by
      have h1 : 16384 / θ ^ 2 ≤ u := by
        have : 16384 / θ ^ 2 = (65536 / θ ^ 2) / 4 := by ring
        linarith only [this, hT3, hlu]
      rw [div_le_iff₀ hθ2] at h1; linarith only [h1]
    rw [hu4]
    exact small_threshold hu0.le (by linarith only [hPR]) hPu (𝒰 _)
      (natLog_le_two_log hx1) (𝒴 hPR) hlPu (by linarith only [hlu]) hθu
  exact ⟨hx3, hP1, hPx, hQ, hH, heta, hsmall⟩
lemma final_const_le {A1 A2 cs θ : ℝ} (hA1 : 0 ≤ A1) (hA2 : 0 ≤ A2) (hθ : 0 < θ) :
    A1 * 𝒠 (-cs / θ) + A2 * θ ^ 2 ≤
      ((A1 + A2 + 1) * (𝒠 (-(cs / 2) / θ) + θ)) ^ 2 := by
  set a := 𝒠 (-(cs / 2) / θ) with ha
  have ha0 : 0 < a := 𝓊 _
  have hsq : 𝒠 (-cs / θ) = a ^ 2 := by
    rw [ha, ← 𝓠]; congr 1; push_cast; ring
  rw [hsq]
  set C := A1 + A2 + 1
  have hC1 : 1 ≤ C := by linarith
  have hCC : C ≤ C ^ 2 := by nlinarith
  have h1 : a ^ 2 + θ ^ 2 ≤ (a + θ) ^ 2 := by nlinarith
  have h2 : A1 * a ^ 2 + A2 * θ ^ 2 ≤ C * (a ^ 2 + θ ^ 2) := by
    have : 0 ≤ a ^ 2 := sq_nonneg a
    have : 0 ≤ θ ^ 2 := sq_nonneg θ
    nlinarith
  have h3 : C * (a ^ 2 + θ ^ 2) ≤ C ^ 2 * (a + θ) ^ 2 := by
    have h0 : 0 ≤ a ^ 2 + θ ^ 2 := by positivity
    calc C * (a ^ 2 + θ ^ 2) ≤ C ^ 2 * (a ^ 2 + θ ^ 2) := mul_le_mul_of_nonneg_right hCC h0
      _ ≤ C ^ 2 * (a + θ) ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
  calc A1 * a ^ 2 + A2 * θ ^ 2 ≤ C ^ 2 * (a + θ) ^ 2 := h2.trans h3
    _ = (C * (a + θ)) ^ 2 := by ring
def ShortIntervalCharStmtK : Prop :=
  ∃ (C c θ₀ : ℝ) (K : ℕ), 0 < C ∧ 0 < c ∧ 0 < θ₀ ∧ θ₀ ≤ 1 / 100 ∧
    ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ →
      ∀ᶠ x : ℕ in atTop,
        let P : ℕ := ⌊(x : ℝ) ^ θ⌋₊
        ∃ E : Finset (Σ r : ℕ, DirichletCharacter ℂ r), E.card ≤ K ∧
          (∀ e ∈ E, 1 < e.1 ∧ e.1 ≤ P ∧ e.2.IsPrimitive ∧ e.2 ^ 2 = 1 ∧
            (1 / θ) ^ 8 ≤ 𝒝 (e.1 : ℝ)) ∧
          ∑ r ∈ 𝒞 1 P,
            ∑ χ ∈ (𝓂.filter (fun χ : DirichletCharacter ℂ r =>
                χ.IsPrimitive ∧ (⟨r, χ⟩ : Σ r : ℕ, DirichletCharacter ℂ r) ∉ E)),
              shortErr x (shortLen x P r) r χ ≤ C * 𝒠 (-c / θ)
theorem major_error_of_short_interval_K (h : ShortIntervalCharStmtK) : MajorErrorStmt := by
  obtain ⟨Cs, cs, θ₀, K, hCs, hcs, hθ₀, hθ₀1, hSI⟩ := h
  obtain ⟨C₀, hC₀, hU⟩ := short_interval_upper
  have hD : 0 ≤ (C₀ + 1) * (K : ℝ) := by positivity
  have hA1 := Aone_nonneg hCs.le hD
  have hA2 := Atwo_pos ((C₀ + 1) * (K : ℝ))
  refine ⟨Aone Cs ((C₀ + 1) * K) + Atwo ((C₀ + 1) * K) + 1, cs / 2, θ₀, by linarith, by positivity,
    hθ₀, hθ₀1, ?_⟩
  intro k θ hk hθ hθle
  have hθ1 : θ ≤ 1 / 100 := hθle.trans hθ₀1
  set T : ℝ := max (max 6 ((Keta / θ ^ 2) ^ 4)) (65536 / θ ^ 2) with hT
  have hev : ∀ᶠ x : ℕ in atTop, T ≤ 𝒝 (x : ℝ) := by
    filter_upwards [eventually_ge_atTop (⌈𝒠 T⌉₊ + 1)] with x hx
    have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
    rw [Ě hxpos]
    exact (𝖙 _).trans (by exact_mod_cast (show ⌈𝒠 T⌉₊ ≤ x by omega))
  filter_upwards [hSI θ hθ hθle, hU, hev] with x hEx hUx hTx
  intro L _ h2 _ h4
  dsimp only at hEx ⊢
  obtain ⟨hx3, hP1, hPx, hQ, hH, heta, hsmall⟩ := err_sizes (P := ⌊(x : ℝ) ^ θ⌋₊) hθ hθ1 rfl hTx
  obtain ⟨E, hEc, hEp, hS⟩ := hEx
  have hT1 : 6 ≤ 𝒝 (x : ℝ) := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTx
  have hLlx : 𝒝 (x : ℝ) / 2 ≤ (L : ℝ) := by
    have hl2 : 𝒝 2 ≤ 1 := by
      have := 𝕺 (one_ne_zero : (1 : ℝ) ≠ 0)
      rw [𝔿 (by norm_num)]; linarith only [this]
    have hpos : 0 < 𝒝 2 := 𝔑 (by norm_num)
    have : 𝒝 (x : ℝ) / (2 * 𝒝 2) ≥ 𝒝 (x : ℝ) / 2 := by
      apply div_le_div_of_nonneg_left (by linarith only [hT1]) (by positivity)
      linarith only [hl2]
    linarith only [h4, this]
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ L := by linarith only [hLlx, hT1]
    exact_mod_cast this
  have hcore := err_core hk hL1 h2 hx3 hLlx hθ hθ1 hcs.le hCs.le hC₀.le hP1 hPx hQ hH heta hsmall
    E hEc hEp hS hUx
  refine hcore.trans ?_
  have hfin := final_const_le (cs := cs) hA1 hA2.le hθ
  have hxL : (0 : ℝ) ≤ (x : ℝ) * (L : ℝ) ^ (2 * k) := by positivity
  calc (Aone Cs ((C₀ + 1) * K) * 𝒠 (-cs / θ) + Atwo ((C₀ + 1) * K) * θ ^ 2) * (x : ℝ) *
        (L : ℝ) ^ (2 * k)
      = (Aone Cs ((C₀ + 1) * K) * 𝒠 (-cs / θ) + Atwo ((C₀ + 1) * K) * θ ^ 2) *
          ((x : ℝ) * (L : ℝ) ^ (2 * k)) := by ring
    _ ≤ ((Aone Cs ((C₀ + 1) * K) + Atwo ((C₀ + 1) * K) + 1) * (𝒠 (-(cs / 2) / θ) + θ)) ^ 2 *
          ((x : ℝ) * (L : ℝ) ^ (2 * k)) := mul_le_mul_of_nonneg_right hfin hxL
    _ = _ := by ring
end Gallagher
end

theorem OMA.solution : OMA.R_Erdos10_erdos_10_variants_gallagher_R1_H2_R2.H3 :=
  fun h => Gallagher.majorArcs_of_main_error Gallagher.major_main_term
    (Gallagher.major_error_of_short_interval_K h)
