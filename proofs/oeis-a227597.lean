import OMAStatements.S_oeis_a227597
import Mathlib
open Bool renaming false_eq_true → 𝕗
open Complex renaming exp → 𝒞,continuous_ofReal → 𝓁,ofReal_zero → 𝓗,exp_ne_zero → 𝓣,exp_add → 𝓦,ofReal_sum → 𝓪,ofReal_sin → 𝓫,ofReal_cos → 𝓬,exp_mul_I → 𝓯,continuous_exp → 𝓰,ofReal_re → 𝓻,ofReal_natCast → 𝓿,continuous_re → 𝔂,log → 𝔃,norm_natCast → 𝔅,exp_nat_mul → 𝔊,norm_exp_ofReal_mul_I → 𝔘,re_ofReal_mul → 𝔧,ofReal_ofNat → 𝔫,ofReal_pow → 𝔸,ofReal_neg → 𝔹,ofReal_div → 𝔾,ofReal_im → 𝕆,exp_conj → 𝕒,sq_norm → 𝕕,exp_sum → 𝕖,I_re → 𝕢,I_im → 𝕣,re → 𝕥,slitPlane → 𝖀,re_sum → 𝖁,re_mul_ofReal → 𝖂,ofReal_sub → 𝖃,ofReal_one → 𝖄,ofReal_mul → 𝖅,ofReal_exp → 𝖆,norm_real → 𝖇,norm_ofNat → 𝖈,norm_I → 𝖉,normSq_apply → 𝖊,mul_re → 𝖋,mul_im → 𝖌,mul_conj → 𝖍,intCast_re → 𝖎,im_sum → 𝖏,hasDerivAt_log → 𝖐,exp_neg → 𝖑,exp_log → 𝖒,exp_int_mul_two_pi_mul_I → 𝖓,add_re → 𝖔,add_im → 𝖕,abs_re_le_norm → 𝖖,I_sq → 𝖗
open Finset renaming sum_congr → 𝒥,mem_univ → 𝒩,mul_sum → 𝒯,card_univ → 𝒱,range → 𝒲,prod_mul_distrib → 𝒳,sum_eq_single → 𝒴,prod_congr → 𝒵,sum_add_distrib → 𝒶,univ → 𝒷,sum_const → 𝒹,prod_const → 𝒿,sum_insert → 𝓂,sum_apply → 𝓃,mem_insert_of_mem → 𝓇,sum_neg_distrib → 𝓋,mem_erase → 𝓌,Ioi → 𝓍,sum_mul → 𝓎,sum_eq_zero → 𝓏,Ico → 𝓓,induction_on → 𝓘,prod_ne_zero_iff → 𝓙,prod_nonneg → 𝓛,prod_range_succ → 𝓜,prod_le_prod → 𝓥,card_erase_of_mem → 𝓧,sum_comm → 𝓨,prod_insert → 𝓭,sum_div → 𝓱,sum_nonneg → 𝓲,sum_sub_distrib → 𝓳,mem_insert_self → 𝓴,mul_prod_erase → 𝓵,mem_map → 𝓸,mem_coe → 𝓹,prod_pow_eq_pow_sum → 𝓺,mem_range → 𝓾,smul_sum → 𝔀,mem_Ioi → 𝔈,mem_Ico → 𝔉,prod_eq_zero → 𝔍,prod_filter → 𝔏,sum_le_sum → 𝔒,mem_sigma → 𝔗,set_biUnion_insert → 𝔣,prod_eq_single → 𝔩,mem_piAntidiag → 𝔪,subset_insert → 𝔯,add_sum_erase → 𝔰,sum_mul_sum → 𝕄,coe_subset → 𝕐,prod_comm → 𝕔,prod_pow → 𝕛,prod_pos → 𝕝,prod_map → 𝕞,sum_sigma → 𝖜,sum_range_succ → 𝖝,sum_range_add_sum_Ico → 𝖞,sum_pow_eq_sum_piAntidiag → 𝖟,sum_map → Ā,sum_lt_sum → ā,sum_empty → Ă,sum_const_zero → ă,single_le_sum → Ą,range_zero → ą,prod_univ_sum → Ć,prod_inv_distrib → ć,prod_erase_mul → Ĉ,prod_eq_one → ĉ,prod_empty → Ċ,prod_div_distrib → ċ,notMem_empty → Č,mem_insert → č,mem_filter → Ď,induction → ď,card_range → Đ,card_insert_of_notMem → đ
open Fintype renaming card_fin → 𝒰,card_perm → 𝕃,piFinset → 𝕏,mem_piFinset → 𝕽
open Function renaming update → 𝒬,update_of_ne → 𝓀,update_self → 𝓒
open Function.Embedding renaming coeFn_mk → 𝓮
open Int renaming units_eq_one_or → 𝓩,cast_one → 𝕩
open List renaming getLast?_eq_some_getLast → 𝓶,head?_append_of_ne_nil → 𝔢,isChain_singleton → 𝔮,getLast?_reverse → 𝔷,reverse_reverse → 𝕁,isChain_reverse → 𝕂,length_reverse → 𝕍,isChain_append → 𝕎,head?_reverse → 𝕓,mem_reverse → 𝕡,reverse_injective → ġ,reverse → Ģ,mem_append_left → ģ,mem_append → Ĥ,length_singleton → ĥ,length_pos_iff → Ħ,length_cons → ħ,length_append → Ĩ,length → ĩ,isChain_cons_cons → Ī,head?_cons → ī,getLast_mem → Ĭ,getLast?_singleton → ĭ,dropLast_append_getLast → Į
open Matrix renaming vandermonde → 𝒦,vandermonde_apply → 𝒻,det_apply → 𝓆,det_zero_of_column_eq → 𝔜,det_mul → 𝔞,det_vandermonde → 𝔦,diagonal_mul → 𝔵,det_diagonal → 𝔶,diagonal → 𝕚,mul_apply → 𝖙,det_of_isUpperTriangular → 𝖚,det → 𝖛
open MeasureTheory renaming integral_const_mul → 𝔇,tendsto_integral_of_dominated_convergence → 𝕪,integral_smul_measure → 𝕫,integral_pos_iff_support_of_nonneg → 𝕬,integral_map → 𝕭,integral_indicator → 𝕮,integral_congr_ae → 𝕯
open Nat renaming cast_ne_zero → 𝒸,factorial → 𝒽,succ_ne_zero → 𝒾,multinomial → 𝓉,cast_nonneg → 𝓊,add_sub_cancel → 𝓑,factorial_ne_zero → 𝓢,sub_add_cancel → 𝔔,factorial_succ → 𝔖,exists_eq_succ_of_ne_zero → 𝔟,cast_sum → 𝔱,cast_sub → 𝔲,cast_one → 𝔳,eq_zero_of_le_zero → 𝔴,lt_succ_of_le → 𝕠,mul_comm → 𝕨,zero_le → 𝕰
open Option.some renaming inj → 𝔑,injEq → 𝔥
open Polynomial renaming monic_X_sub_C → 𝔛,natDegree_X_sub_C → 𝕱,monic_one → 𝕲,leadingCoeff → 𝕳,eval_sub → 𝕴,eval_mul → 𝕵,eval_eq_sum_range' → 𝕶,eval_X → 𝕷,eval_C → 𝕸,coeff_eq_zero_of_natDegree_lt → 𝕹,X → 𝕺,C → 𝕻
open Real renaming sqrt → 𝒜,exp → 𝒪,sin → 𝓅,cos → 𝓐,sq_sqrt → 𝓔,sqrt_pos → 𝓖,tendsto_sqrt_atTop → 𝓚,exp_pos → 𝓠,pi_pos → 𝓼,exp_le_exp → 𝔄,norm_of_nonneg → 𝔎,sqrt_mul → 𝔐,sin_nonneg_of_nonneg_of_le_pi → 𝔓,norm_eq_abs → 𝔙,exp_nat_mul → 𝔚,sin_neg → 𝔬,sin_sq_add_cos_sq → 𝔭,sin_gt_sub_cube → 𝕀,continuous_exp → 𝕊,add_one_le_exp → 𝕌,cos_two_mul' → 𝕙,sin_lt → 𝕧,sqrt_nonneg → ē,sqrt_eq_rpow → Ĕ,rpow_mul_natCast → ĕ,pow_div_factorial_le_exp → Ė,mul_le_sin → ė,hasDerivAt_sin → Ę,exp_sum → ę,exp_neg → Ě,exp_le_one_iff → ě,exp_add → Ĝ,cos_sub → ĝ,cos_neg → Ğ,cos_le_one → ğ,abs_sin_le_abs → Ġ
open Set renaming ncard → 𝓈,indicator_of_mem → 𝓷,mem_ofPred_eq → 𝓽,indicator_of_notMem → 𝔁,ncard_image_of_injective → 𝔡,mem_iUnion → 𝔤,mem_image → 𝔨,ncard_union_eq → 𝕘,disjoint_left → 𝕟,indicator → 𝕦


/- Combined proof assembled from the merged child components. Credits to the original authors. -/


-- Credit: @minimumnz
/-!
The exact Weyl coefficient and a comparison of two explicit compact integrals
separate the combinatorial identification from the local limit calculation.
The rectangular factorial asymptotic, its transfer, and the numerical
prefactor are proved below. The desk notes give proofs of both hypotheses.
-/
namespace OMA.R_oeis_a227597_R1

open OMA.S_oeis_a227597 Filter Finset MeasureTheory
open scoped Topology
/-- Paired rectangular Weyl integrals for sorted paths and standard tableaux. -/
def H1 : Prop :=
  let angle (x : Fin 5 → ℝ) : Fin 6 → ℝ := Fin.cases 0 x
  let z (x : Fin 5 → ℝ) (i : Fin 6) : ℂ := 𝒞           (Complex.I * angle x i)
  let S (x : Fin 5 → ℝ) := ∑ i, z x i
  let Z (x : Fin 5 → ℝ) := ∏ i, z x i
  let B (x : Fin 5 → ℝ) := (S x/6)^6/Z x
  let Q (x : Fin 5 → ℝ) := (∏ i, (S x+z x i)/7)/Z x
  let W (x : Fin 5 → ℝ) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i-z x j‖
  let I (n : ℕ) (b : Bool) : ℝ :=
    (∫ x in {x : Fin 5 → ℝ | ∀ i, |x i| ≤ Real.pi},
        W x * (B x * (if b then Q x else B x)^(n-1)).re) /
        ((𝒽             6:ℝ)*(2*Real.pi)^5)
  ∀ n : ℕ, 0 < n →
    (a n:ℝ) = 6^6 * 7^(6*(n-1)) * I n true ∧
    (((6*n).factorial:ℝ) * (∏ j ∈ range 6, (j.factorial:ℝ)) /
      ∏ j ∈ range 6, ((n+j).factorial:ℝ)) = 6^(6*n) * I n false

/-- Gaussian comparison for the two explicit trigonometric integrals. -/
def H2 : Prop :=
  let angle (x : Fin 5 → ℝ) : Fin 6 → ℝ := Fin.cases 0 x
  let z (x : Fin 5 → ℝ) (i : Fin 6) : ℂ := 𝒞           (Complex.I * angle x i)
  let S (x : Fin 5 → ℝ) := ∑ i, z x i
  let Z (x : Fin 5 → ℝ) := ∏ i, z x i
  let B (x : Fin 5 → ℝ) := (S x/6)^6/Z x
  let Q (x : Fin 5 → ℝ) := (∏ i, (S x+z x i)/7)/Z x
  let W (x : Fin 5 → ℝ) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i-z x j‖
  let I (n : ℕ) (b : Bool) : ℝ :=
    (∫ x in {x : Fin 5 → ℝ | ∀ i, |x i| ≤ Real.pi},
        W x * (B x * (if b then Q x else B x)^(n-1)).re) /
        ((𝒽             6:ℝ)*(2*Real.pi)^5)
  Tendsto (fun n => I n true / I n false) atTop (𝓝 (1 / (𝒜         (48/49:ℝ))^35))

set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227597.main := by
  classical
  intro count gaussian
  let stir (n : ℕ) : ℝ := (n.factorial:ℝ)/(𝒜         n * ((n:ℝ)/𝒪        1)^n)
  let hook (k n : ℕ) : ℝ :=
    ((k*n).factorial:ℝ) * (∏ j ∈ range k, (j.factorial:ℝ)) / ∏ j ∈ range k, ((n+j).factorial:ℝ)
  let U (k : ℕ) : ℝ :=
    𝒜         k * (∏ j ∈ range k, (j.factorial:ℝ)) / (𝒜         (2*Real.pi))^(k-1)

  have stir_lim : Tendsto stir atTop (𝓝 (𝒜         (2*Real.pi))) := by
    have ht := Stirling.tendsto_stirlingSeq_sqrt_pi.const_mul (𝒜         2)
    rw [← 𝔐             (by norm_num)] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Stirling.stirlingSeq,stir,𝔐             (by norm_num : (0:ℝ)≤2)]
    field_simp

  have shift_ratio (j : ℕ) : Tendsto (fun n:ℕ => (n:ℝ)^j * (n.factorial:ℝ) / ((n+j).factorial:ℝ))
      atTop (𝓝 1) := by
    induction j with
    | zero => simp [𝓢                    ]
    | succ j ih =>
      have h := ih.mul (tendsto_natCast_div_add_atTop (𝕜:=ℝ) ((j:ℝ)+1))
      rw [one_mul] at h
      apply h.congr
      intro n
      rw [show n+j.succ=(n+j)+1 by omega, 𝔖                 ]
      push_cast
      rw [pow_succ]
      have hn : ((n+j:ℕ):ℝ)+1 ≠ 0 := by positivity
      push_cast at hn
      field_simp [𝓢                    ]
      <;> ring

  have triangle (d : ℕ) :
      (d+1)^2-1 = d + 2*(∑ j ∈ range (d+1), j) := by
    have h := sum_range_id_mul_two (d+1)
    simp only [𝓑                 ] at h
    have e : (d+1)^2 = (d+1)*d+d+1 := by ring
    omega

  have scaled_hook (d : ℕ) : Tendsto (fun n : ℕ =>
      hook (d+1) n * (𝒜         n)^((d+1)^2-1) / (d+1:ℝ)^((d+1)*n)) atTop (𝓝 (U (d+1))) := by
    let k := d+1
    have kpos : 0 < k := by dsimp [k]; omega
    have hkn : Tendsto (fun n : ℕ => k*n) atTop atTop :=
      tendsto_atTop.mpr (fun b => (eventually_ge_atTop b).mono (fun n hn =>
        hn.trans (by simpa using Nat.mul_le_mul_right n kpos)))
    have hs := (stir_lim.comp hkn).div (stir_lim.pow k) (by positivity)
    have ht := ((hs.const_mul (𝒜         k * (∏ j ∈ range k,(j.factorial:ℝ)))).mul
      (tendsto_finsetProd (range k) (fun j _ => shift_ratio j)))
    have hl : 𝒜         k * (∏ j ∈ range k,(j.factorial:ℝ)) *
        (𝒜         (2*Real.pi) / 𝒜         (2*Real.pi)^k) * (∏ _j ∈ range k,(1:ℝ)) = U k := by
      simp [U,k,pow_succ]
      field_simp
    rw [hl] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnP : (0:ℝ)<n := by exact_mod_cast hn
    have hkP : (0:ℝ)<k := by exact_mod_cast kpos
    have hm : ((k*n:ℕ):ℝ)/𝒪        1 = (k:ℝ)*((n:ℝ)/𝒪        1) := by push_cast; ring
    have hp : (((k*n:ℕ):ℝ)/𝒪        1)^(k*n) = (k:ℝ)^(k*n)*(((n:ℝ)/𝒪        1)^n)^k := by
      rw [hm, mul_pow, ← pow_mul]
      rw [𝕨            n k]
    have hex : (𝒜         n)^((d+1)^2-1) = (𝒜         n)^d * ∏ j ∈ range k, (n:ℝ)^j := by
      rw [triangle, pow_add, pow_mul, 𝓔            hnP.le, ← 𝓺                         ]
    rw [show (d:ℝ)+1 = (k:ℝ) from by simp [k]]
    change 𝒜         k * (∏ j ∈ range k,(j.factorial:ℝ)) * (stir (k*n)/(stir n)^k) *
      (∏ j ∈ range k, ((n:ℝ)^j*(n.factorial:ℝ)/((n+j).factorial:ℝ))) =
      hook k n * (𝒜         n)^((d+1)^2-1) / (k:ℝ)^(k*n)
    rw [hex]
    simp only [stir,hook,hp,Nat.cast_mul,𝔐             hkP.le,ċ                      ,
      𝒳                      ,𝒿                ,Đ                ,mul_pow,div_pow]
    have he : (𝒜         n)^k = (𝒜         n)^d * 𝒜         n := pow_succ _ _
    rw [he]
    field_simp
    <;> ring
  let angle (x : Fin 5 → ℝ) : Fin 6 → ℝ := Fin.cases 0 x
  let z (x : Fin 5 → ℝ) (i : Fin 6) : ℂ := 𝒞           (Complex.I * angle x i)
  let S (x : Fin 5 → ℝ) := ∑ i, z x i
  let Z (x : Fin 5 → ℝ) := ∏ i, z x i
  let B (x : Fin 5 → ℝ) := (S x/6)^6/Z x
  let Q (x : Fin 5 → ℝ) := (∏ i, (S x+z x i)/7)/Z x
  let W (x : Fin 5 → ℝ) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i-z x j‖
  let I (n : ℕ) (b : Bool) : ℝ :=
    (∫ x in {x : Fin 5 → ℝ | ∀ i, |x i| ≤ Real.pi},
        W x * (B x * (if b then Q x else B x)^(n-1)).re) /
        ((𝒽             6:ℝ)*(2*Real.pi)^5)
  have hexact : ∀ n : ℕ, 0 < n →
    (a n:ℝ) = 6^6 * 7^(6*(n-1)) * I n true ∧
    (((6*n).factorial:ℝ) * (∏ j ∈ range 6, (j.factorial:ℝ)) /
      ∏ j ∈ range 6, ((n+j).factorial:ℝ)) = 6^(6*n) * I n false := count
  have hg : Tendsto (fun n => I n true / I n false) atTop (𝓝 (1 / (𝒜         (48/49:ℝ))^35)) := gaussian
  let C : ℝ := (6/7:ℝ)^6 * (U 6 * (1 / (𝒜         (48/49:ℝ))^35))
  have hU : U 6 = 𝒜         6 * 34560 / (𝒜         (2*Real.pi))^5 := by
    norm_num [U, 𝓜                     , 𝒽            ]
  have hC : 0 < C := by dsimp only [C]; rw [hU]; positivity
  have hr : Tendsto (fun n : ℕ => hook 6 n * (𝒜         n)^35 / (6:ℝ)^(6*n))
      atTop (𝓝 (U 6)) := by
    have t := scaled_hook 5
    rw [show ((5:ℕ):ℝ)+1=6 by norm_num] at t
    exact t
  have comb := (hr.mul hg).const_mul ((6/7:ℝ)^6)
  have norm : Tendsto (fun n : ℕ => (a n:ℝ) * (𝒜         n)^35 / (7:ℝ)^(6*n))
      atTop (𝓝 C) := by
    apply comb.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨ha, hh⟩ := hexact n hn
    change hook 6 n = _ at hh
    have pos : 0 < hook 6 n := by dsimp [hook]; positivity
    have hi : I n false ≠ 0 := by
      intro h
      rw [hh,h,mul_zero] at pos
      exact (lt_irrefl _ pos)
    have hpow : (7:ℝ)^(6*n) = 7^(6*(n-1))*7^6 := by
      rw [← pow_add]
      congr 1
      omega
    try dsimp only
    rw [ha, hh, hpow]
    field_simp [hi]
    <;> ring
  have rootpow (x : ℝ) (hx : 0 ≤ x) (q : ℕ) :
      (𝒜         x ^ q)^2 = x^q := by
    rw [←pow_mul, 𝕨           , pow_mul, 𝓔            hx]
  have hp : (𝒜         Real.pi)^2=Real.pi := 𝓔            𝓼.le          
  have hconst : C = ((5:ℝ)*7^29/(2^58*3^8)) / (𝒜         Real.pi)^5 := by
    dsimp only [C]
    rw [hU, 𝔐             (by norm_num : (0:ℝ)≤2), mul_pow]
    have small : (6/7:ℝ)^6 * (𝒜         6 * 34560 / (𝒜         2)^5 * (1 / (𝒜         (48/49:ℝ))^35))
        = (5:ℝ)*7^29/(2^58*3^8) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      simp only [mul_pow, div_pow, one_pow, rootpow 2 (by norm_num) 5, rootpow (48/49:ℝ) (by norm_num) 35,
        𝓔            (by norm_num : (0:ℝ)≤6), 𝓔            (by norm_num : (0:ℝ)≤5)]
      norm_num
    linear_combination (norm := field_simp <;> ring) (1 / (𝒜         Real.pi)^5) * small
  have rr (x : ℝ) (hx : 0≤x) (q : ℕ) : x^((q:ℝ)/2)=(𝒜         x)^q := by
    rw [Ĕ                , ← ĕ                     hx]
    congr 1
    ring
  have target (n : ℕ) : 5 * (7 : ℝ) ^ (6 * n + 29) /
        ((2 : ℝ) ^ 58 * (3 : ℝ) ^ 8 * Real.pi ^ ((5 : ℝ) / 2) * (n : ℝ) ^ ((35 : ℝ) / 2)) =
      C * (7:ℝ)^(6*n) / (𝒜         n)^35 := by
    rw [hconst, pow_add]
    rw [← rr Real.pi 𝓼.le           5, ← rr (n:ℝ) (𝓊               n) 35]
    ring
  apply Asymptotics.isEquivalent_of_tendsto_one
  have ht := norm.div_const C
  rw [div_self hC.ne'] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  calc
    _ = (a n:ℝ) / (C*(7:ℝ)^(6*n)/(𝒜         n)^35) := by
      try dsimp only
      field_simp [hC.ne']
      <;> ring
    _ = _ := congrArg (fun x : ℝ => (a n:ℝ)/x) (target n).symm

end OMA.R_oeis_a227597_R1


namespace OMACombCase1


open Filter Finset MeasureTheory Set
open scoped Topology

section GenericWeylH1

/-! ### Part 1: Integral-to-Laurent-Coefficient Bridge -/

private theorem integral_char_h1 (k : ℤ) :
    (∫ x in Icc (-Real.pi) Real.pi, 𝒞           ((k : ℂ) * Complex.I * (x : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [𝓼          ])]
  by_cases hk : k = 0
  · subst k; simp; ring
  · rw [if_neg hk,
      integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero)]
    have he := 𝖓                                k
    have hr : (k : ℂ) * Complex.I * (Real.pi : ℂ) =
        (k : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) + k * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    conv_lhs => lhs; lhs; rw [hr, 𝓦              , he, mul_one]
    simp

private theorem cube_char_h1 {d : ℕ} (k : Fin d → ℤ) :
    (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
      ∏ i, 𝒞           ((k i : ℂ) * Complex.I * (x i : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) ^ d else 0 := by
  classical
  have box : {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} =
      (Set.univ : Set (Fin d)).pi (fun _ => Icc (-Real.pi) Real.pi) := by
    ext x; simp [abs_le, Pi.le_def, forall_and]
  rw [box, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun (i : Fin d) (x : ℝ) =>
      𝒞           ((k i : ℂ) * Complex.I * (x : ℂ)))]
  simp_rw [integral_char_h1]
  by_cases hk : k = 0
  · subst k; simp
  · rw [if_neg hk]
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by simpa [funext_iff] using hk
    exact 𝔍                   (𝒩               i) (if_neg hi)

private theorem finite_fourier_integral_h1 {d : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (k : ι → Fin d → ℤ) :
    (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
      ∑ j ∈ s, c j * ∏ i, 𝒞           ((k j i : ℂ) * Complex.I * (x i : ℂ))) =
      (∑ j ∈ s, if k j = 0 then c j else 0) * (2 * Real.pi : ℂ) ^ d := by
  classical
  have box : {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} =
      Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi) := by
    ext x; simp [abs_le, Pi.le_def, forall_and]
  rw [integral_finsetSum, 𝓎             ]
  · refine 𝒥                rfl fun j _ => ?_
    rw [integral_const_mul, cube_char_h1]
    split <;> simp_all
  · intro j _
    rw [box]
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    fun_prop

private theorem exists_chart_h1 (d : ℕ) :
    ∃ E : (Fin d → ℝ) → AddMonoidAlgebra ℂ (Fin d → ℤ) →ₐ[ℂ] ℂ,
    (∀ x i, E x (AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) 1) =
      𝒞           (Complex.I * (x i : ℂ))) ∧
    (∀ x i, E x (AddMonoidAlgebra.single (Pi.single i (-1 : ℤ)) 1) =
      star (𝒞           (Complex.I * (x i : ℂ)))) ∧
    ∀ p, (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi}, (E x p).re) =
      (p.coeff 0).re * (2 * Real.pi) ^ d := by
  classical
  let character (x : Fin d → ℝ) : Multiplicative (Fin d → ℤ) →* ℂ := {
    toFun k := ∏ i, 𝒞           (((Multiplicative.toAdd k i : ℤ) : ℂ) * Complex.I * (x i : ℂ))
    map_one' := by simp
    map_mul' k l := by
      change (∏ i, 𝒞           ((((k.toAdd i + l.toAdd i : ℤ) : ℂ)) * Complex.I * x i)) = _
      simp_rw [Int.cast_add, add_mul, 𝓦              ]
      rw [𝒳                      ] }
  let evaluate (x : Fin d → ℝ) : AddMonoidAlgebra ℂ (Fin d → ℤ) →ₐ[ℂ] ℂ :=
    AddMonoidAlgebra.lift ℂ ℂ _ (character x)
  have eval_single (x : Fin d → ℝ) (k : Fin d → ℤ) (c : ℂ) :
      evaluate x (AddMonoidAlgebra.single k c) =
        c * ∏ i, 𝒞           ((k i : ℂ) * Complex.I * x i) := by
    simp [evaluate, AddMonoidAlgebra.lift_apply, character]
  have integral_evaluate (p : AddMonoidAlgebra ℂ (Fin d → ℤ)) :
      (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi}, evaluate x p) =
        p.coeff 0 * (2 * Real.pi : ℂ) ^ d := by
    have he (x : Fin d → ℝ) : evaluate x p = ∑ j ∈ p.coeff.support,
        p.coeff j * ∏ i, 𝒞           ((j i : ℂ) * Complex.I * x i) := rfl
    simp_rw [he]
    rw [finite_fourier_integral_h1]
    by_cases hz : 0 ∈ p.coeff.support
    · simp [hz]
    · have hc : p.coeff 0 = 0 := Finsupp.notMem_support_iff.mp hz
      simp [hz, hc]
  refine ⟨evaluate, ?_, ?_, ?_⟩
  · intro x i
    rw [eval_single, one_mul, 𝔩                     i]
    · simp [mul_comm]
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · simp
  · intro x i
    rw [eval_single, one_mul, 𝔩                     i]
    · simp [← 𝕒               , mul_comm]
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · simp
  · intro p
    have hc : Continuous (fun x : Fin d → ℝ => evaluate x p) := by
      change Continuous (fun x : Fin d → ℝ => ∑ j ∈ p.coeff.support,
        p.coeff j * ∏ i, 𝒞           ((j i : ℂ) * Complex.I * x i))
      fun_prop
    have box : {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} =
        Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi) := by
      ext x; simp [abs_le, Pi.le_def, forall_and]
    have hi : IntegrableOn (fun x => evaluate x p) {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} := by
      rw [box]; exact hc.continuousOn.integrableOn_compact isCompact_Icc
    rw [show (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi}, (evaluate x p).re) =
        (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi}, evaluate x p).re from integral_re hi,
      integral_evaluate]
    rw [show (2 * (Real.pi : ℂ)) ^ d = (((2 * Real.pi) ^ d : ℝ) : ℂ) by push_cast; rfl]
    exact 𝖂                     _ _

private theorem orderedWeight_h1 {k : ℕ} (z : Fin k → ℂ) :
    (∏ i, ∏ j ∈ univ.erase i, ‖z i - z j‖) =
      ‖∏ i, ∏ j, (if i < j then z i - z j else 1)‖ ^ 2 := by
  classical
  have row (i : Fin k) : (∏ j ∈ univ.erase i, ‖z i - z j‖) =
      ∏ j, (‖(if i < j then z i - z j else 1)‖ * ‖(if j < i then z j - z i else 1)‖) := by
    rw [← Ĉ                     _ _ (𝒩               i)]
    simp only [lt_irrefl, if_false, norm_one, mul_one]
    refine 𝒵                 rfl fun j hj => ?_
    have hij := (𝓌.mp                hj).1
    rcases lt_or_gt_of_ne hij with h | h
    · simp [h, not_lt.mpr h.le, norm_sub_rev]
    · simp [h, not_lt.mpr h.le]
  simp_rw [row, 𝒳                      ]
  conv_lhs => rhs; rw [𝕔               ]
  simp [sq, norm_prod]

private abbrev Alg (d : ℕ) := AddMonoidAlgebra ℂ (Fin d → ℤ)

private def eVec (d : ℕ) : Fin (d + 1) → (Fin d → ℤ) :=
  Fin.cases 0 (fun i => Pi.single i (1 : ℤ))

private lemma eVec_eval (d : ℕ) (a : Fin (d + 1) → ℤ) (j : Fin d) :
    (∑ i : Fin (d + 1), a i • eVec d i) j = a j.succ := by
  rw [𝓃               , Fin.sum_univ_succ]
  simp only [eVec, Fin.cases_zero, Pi.zero_apply, Fin.cases_succ, Pi.smul_apply, smul_eq_mul]
  rw [𝒴                    j]
  · simp [Pi.single_eq_same]
  · intro k _ hkj; simp [Pi.single_eq_of_ne hkj.symm]
  · intro h; exact absurd (𝒩               j) h

private lemma sum_zsmul_eVec_eq_zero_iff (d : ℕ) (a : Fin (d + 1) → ℤ)
    (hsum : ∑ i : Fin (d + 1), a i = 0) :
    (∑ i : Fin (d + 1), a i • eVec d i = 0) ↔ ∀ i : Fin (d + 1), a i = 0 := by
  constructor
  · intro h
    have hsucc : ∀ j : Fin d, a j.succ = 0 := by
      intro j; rw [← eVec_eval d a j, h]; rfl
    have h0 : a 0 = 0 := by
      rw [Fin.sum_univ_succ] at hsum
      have hrest : ∑ j : Fin d, a j.succ = 0 := 𝓏                  (fun j _ => hsucc j)
      linarith
    intro i; refine Fin.cases h0 hsucc i
  · intro h; exact 𝓏                  (fun i _ => by simp [h i])

private lemma single_one_pow {R G : Type*} [CommRing R] [AddCommGroup G] (g : G) (k : ℕ) :
    (AddMonoidAlgebra.single g (1 : R)) ^ k = AddMonoidAlgebra.single ((k : ℤ) • g) 1 := by
  induction k with
  | zero => simp [AddMonoidAlgebra.one_def]
  | succ k ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1; push_cast; rw [add_smul, one_smul]

private lemma prod_single_one {R G ι : Type*} [CommRing R] [AddCommGroup G]
    (s : Finset ι) (g : ι → G) :
    (∏ i ∈ s, AddMonoidAlgebra.single (g i) (1 : R)) =
      AddMonoidAlgebra.single (∑ i ∈ s, g i) 1 := by
  classical
  induction s using 𝓘                   with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert a t ha ih =>
    rw [𝓭                  ha, ih, AddMonoidAlgebra.single_mul_single, one_mul, 𝓂                 ha]

private lemma coeff_zero_sum {R G ι : Type*} [CommRing R] [AddCommGroup G]
    (s : Finset ι) (f : ι → AddMonoidAlgebra R G) :
    (∑ i ∈ s, f i).coeff 0 = ∑ i ∈ s, (f i).coeff 0 := by
  classical
  induction s using 𝓘                   with
  | empty => simp
  | insert a t ha ih =>
    rw [𝓂                 ha, 𝓂                 ha, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih]

private lemma prod_lt_mul_prod_lt_eq_det_mul_det {A : Type*} [CommRing A] {k : ℕ}
    (u v : Fin k → A) :
    (∏ i : Fin k, ∏ j : Fin k, if i < j then u i - u j else 1) *
      (∏ i : Fin k, ∏ j : Fin k, if i < j then v i - v j else 1) =
      (𝒦                  u).det * (𝒦                  v).det := by
  have hsingle : ∀ w : Fin k → A,
      (∏ i : Fin k, ∏ j : Fin k, if i < j then w i - w j else 1) =
        (-1 : A) ^ (∑ i : Fin k, (𝓍          i).card) * (𝒦                  w).det := by
    intro w
    rw [𝔦                     ]
    have hinner : ∀ i : Fin k,
        (∏ j : Fin k, if i < j then w i - w j else 1) =
          (-1 : A) ^ (𝓍          i).card * ∏ j ∈ 𝓍          i, (w j - w i) := by
      intro i
      have hfilt : (∏ j : Fin k, if i < j then w i - w j else 1) =
          ∏ j ∈ 𝓍          i, (w i - w j) := by
        rw [← 𝔏                 ]; congr 1; ext j; simp [𝔈             ]
      rw [hfilt]
      have hneg : (∏ j ∈ 𝓍          i, (w i - w j)) =
          ∏ j ∈ 𝓍          i, ((-1 : A) * (w j - w i)) :=
        𝒵                 rfl fun _ _ => by ring
      rw [hneg, 𝒳                      , 𝒿                ]
    simp_rw [hinner]
    rw [𝒳                      , 𝓺                         ]
  rw [hsingle u, hsingle v]
  set C := ∑ i : Fin k, (𝓍          i).card
  have hsq : (-1 : A) ^ C * (-1 : A) ^ C = 1 := by
    rw [← mul_pow]; norm_num
  calc
    ((-1 : A) ^ C * (𝒦                  u).det) * ((-1 : A) ^ C * (𝒦                  v).det)
      = ((-1 : A) ^ C * (-1 : A) ^ C) * ((𝒦                  u).det * (𝒦                  v).det) := by ring
    _ = (𝒦                  u).det * (𝒦                  v).det := by rw [hsq, one_mul]

/-! ### Part 2: Rectangular SYT Hook-Length Formula (Generic `d`) -/

private lemma det_vandermonde_single_gen (d : ℕ) (f : Fin (d + 1) → (Fin d → ℤ)) :
    (𝒦                  (fun i => AddMonoidAlgebra.single (f i) (1 : ℂ))).det =
      ∑ σ : Equiv.Perm (Fin (d + 1)),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) •
          AddMonoidAlgebra.single (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • f i) 1 := by
  rw [𝓆               , ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin (d + 1))))]
  refine 𝒥                rfl fun σ _ => ?_
  change Equiv.Perm.sign σ⁻¹ •
      (∏ i : Fin (d + 1), 𝒦                  (fun k => AddMonoidAlgebra.single (f k) (1 : ℂ)) (σ⁻¹ i) i) =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) •
      AddMonoidAlgebra.single (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • f i) 1
  have hprod : (∏ i : Fin (d + 1), 𝒦                 
      (fun k => AddMonoidAlgebra.single (f k) (1 : ℂ)) (σ⁻¹ i) i) =
      AddMonoidAlgebra.single (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • f i) 1 := by
    simp_rw [𝒻                       , single_one_pow]
    rw [prod_single_one]
    congr 1
    rw [← Equiv.sum_comp σ (fun i => ((i : ℕ) : ℤ) • f (σ⁻¹ i))]
    refine 𝒥                rfl fun i _ => by simp
  have hinv : (Equiv.Perm.sign σ)⁻¹ = Equiv.Perm.sign σ := by
    rcases 𝓩                   (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hprod, map_inv, hinv, Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ]

private lemma multinomial_sum_single_gen (d m : ℕ) :
    (∑ i : Fin (d + 1), AddMonoidAlgebra.single (eVec d i) (1 : ℂ)) ^ m =
      ∑ k ∈ (𝒷           : Finset (Fin (d + 1))).piAntidiag m,
        (𝓉               𝒷           k : ℂ) •
          AddMonoidAlgebra.single (∑ i : Fin (d + 1), ((k i : ℕ) : ℤ) • eVec d i) 1 := by
  rw [𝖟                               ]
  refine 𝒥                rfl fun k _ => ?_
  have hprod : (∏ i : Fin (d + 1), AddMonoidAlgebra.single (eVec d i) (1 : ℂ) ^ k i) =
      AddMonoidAlgebra.single (∑ i : Fin (d + 1), ((k i : ℕ) : ℤ) • eVec d i) 1 := by
    simp_rw [single_one_pow]
    exact prod_single_one 𝒷           (fun i => ((k i : ℕ) : ℤ) • eVec d i)
  rw [hprod, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℂ]

private noncomputable def invFactMat (d n : ℕ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  fun i j => if (j : ℕ) ≤ n + (i : ℕ) then (((n + (i : ℕ) - (j : ℕ)).factorial : ℂ)⁻¹) else 0

private lemma inner_piAntidiag_sum_gen (d n : ℕ) (σ τ : Equiv.Perm (Fin (d + 1))) :
    (∑ k ∈ (𝒷           : Finset (Fin (d + 1))).piAntidiag ((d + 1) * n),
      if (∑ i : Fin (d + 1),
          (((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ) + ((k i : ℕ) : ℤ) - (n : ℤ)) • eVec d i) = 0
      then (𝓉               𝒷           k : ℂ)
      else 0) =
      (((d + 1) * n).factorial : ℂ) * ∏ i : Fin (d + 1), invFactMat d n (τ i) (σ i) := by
  have hperm_sum : (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ)) = ∑ i : Fin (d + 1), ((τ i : ℕ) : ℤ) := by
    rw [Equiv.sum_comp σ (fun x : Fin (d + 1) => ((x : ℕ) : ℤ)),
      Equiv.sum_comp τ (fun x : Fin (d + 1) => ((x : ℕ) : ℤ))]
  have hcond_iff : ∀ k ∈ (𝒷           : Finset (Fin (d + 1))).piAntidiag ((d + 1) * n),
      ((∑ i : Fin (d + 1),
          (((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ) + ((k i : ℕ) : ℤ) - (n : ℤ)) • eVec d i) = 0) ↔
        ∀ i : Fin (d + 1), ((k i : ℕ) : ℤ) = (n : ℤ) + ((τ i : ℕ) : ℤ) - ((σ i : ℕ) : ℤ) := by
    intro k hk
    have hk_sum : ∑ i : Fin (d + 1), k i = (d + 1) * n := (𝔪.mp                     hk).1
    have ha_sum : ∑ i : Fin (d + 1),
        (((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ) + ((k i : ℕ) : ℤ) - (n : ℤ)) = 0 := by
      simp only [𝓳                     , 𝒶                     , 𝒹               ,
        𝒱               , 𝒰               , nsmul_eq_mul]
      have hk_sum_z : (∑ i : Fin (d + 1), ((k i : ℕ) : ℤ)) = ((d + 1 : ℕ) : ℤ) * (n : ℤ) := by
        exact_mod_cast hk_sum
      linarith
    rw [sum_zsmul_eVec_eq_zero_iff d _ ha_sum]
    constructor <;> intro h i <;> linarith [h i]
  by_cases hle : ∀ i : Fin (d + 1), (σ i : ℕ) ≤ n + (τ i : ℕ)
  · let k₀ : Fin (d + 1) → ℕ := fun i => n + (τ i : ℕ) - (σ i : ℕ)
    have hk₀_z : ∀ i : Fin (d + 1),
        ((k₀ i : ℕ) : ℤ) = (n : ℤ) + ((τ i : ℕ) : ℤ) - ((σ i : ℕ) : ℤ) := by
      intro i; dsimp [k₀]; have hi := hle i; omega
    have hk₀_sum : ∑ i : Fin (d + 1), k₀ i = (d + 1) * n := by
      have hz : ((∑ i : Fin (d + 1), k₀ i : ℕ) : ℤ) = (((d + 1) * n : ℕ) : ℤ) := by
        push_cast
        rw [𝒥                rfl fun i _ => hk₀_z i]
        simp only [𝓳                     , 𝒶                     , 𝒹               ,
          𝒱               , 𝒰               , nsmul_eq_mul]
        push_cast
        linarith
      exact Int.ofNat.inj hz
    have hk₀_mem : k₀ ∈ (𝒷           : Finset (Fin (d + 1))).piAntidiag ((d + 1) * n) :=
      𝔪.mpr                     ⟨hk₀_sum, fun i _ => 𝒩               i⟩
    rw [𝒴                    k₀]
    · rw [if_pos ((hcond_iff k₀ hk₀_mem).mpr hk₀_z)]
      have hspec : (∏ i : Fin (d + 1), (k₀ i).factorial) * 𝓉               𝒷           k₀ =
          ((d + 1) * n).factorial := by
        rw [Nat.multinomial_spec, hk₀_sum]
      have hspec_c : (∏ i : Fin (d + 1), ((k₀ i).factorial : ℂ)) * (𝓉               𝒷           k₀ : ℂ) =
          (((d + 1) * n).factorial : ℂ) := by exact_mod_cast hspec
      have hprod_ne : (∏ i : Fin (d + 1), ((k₀ i).factorial : ℂ)) ≠ 0 := by
        refine 𝓙.mpr                       fun i _ => ?_
        exact_mod_cast 𝓢                     (k₀ i)
      have hmat : (∏ i : Fin (d + 1), invFactMat d n (τ i) (σ i)) =
          (∏ i : Fin (d + 1), ((k₀ i).factorial : ℂ))⁻¹ := by
        rw [← ć                      ]
        refine 𝒵                 rfl fun i _ => ?_
        simp [invFactMat, hle i, k₀]
      rw [hmat]
      apply mul_left_cancel₀ hprod_ne
      rw [hspec_c, mul_comm (((d + 1) * n).factorial : ℂ), ← mul_assoc, mul_inv_cancel₀ hprod_ne, one_mul]
    · intro k hk hne
      refine if_neg fun h => hne ?_
      have hkz := (hcond_iff k hk).mp h
      funext i; have hi := hkz i; have hi0 := hk₀_z i; omega
    · intro h; exact absurd hk₀_mem h
  · push Not at hle
    obtain ⟨i₀, hi₀⟩ := hle
    have hlhs : (∑ k ∈ (𝒷           : Finset (Fin (d + 1))).piAntidiag ((d + 1) * n),
        if (∑ i : Fin (d + 1),
            (((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ) + ((k i : ℕ) : ℤ) - (n : ℤ)) • eVec d i) = 0
        then (𝓉               𝒷           k : ℂ)
        else 0) = 0 := by
      refine 𝓏                  fun k hk => ?_
      refine if_neg fun h => ?_
      have hi := (hcond_iff k hk).mp h i₀; omega
    have hrhs : (∏ i : Fin (d + 1), invFactMat d n (τ i) (σ i)) = 0 := by
      refine 𝔍                   (𝒩               i₀) ?_
      simp [invFactMat, Nat.not_le.mpr hi₀]
    rw [hlhs, hrhs, mul_zero]

private lemma sum_perm_perm_eq_factorial_mul_det_gen (k : ℕ) (M : Matrix (Fin k) (Fin k) ℂ) :
    (∑ σ : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ i : Fin k, M (τ i) (σ i)) =
      (𝒽             k : ℂ) * M.det := by
  rw [𝓨              ]
  have hinner : ∀ τ : Equiv.Perm (Fin k),
      (∑ σ : Equiv.Perm (Fin k),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i : Fin k, M (τ i) (σ i)) = M.det := by
    intro τ
    rw [← Equiv.sum_comp ((Equiv.inv (Equiv.Perm (Fin k))).trans (Equiv.mulRight τ)),
      𝓆               ]
    refine 𝒥                rfl fun π _ => ?_
    change ((Equiv.Perm.sign (π⁻¹ * τ) : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        (∏ i : Fin k, M (τ i) ((π⁻¹ * τ) i)) =
      Equiv.Perm.sign π • ∏ i : Fin k, M (π i) i
    have hinv : (Equiv.Perm.sign π)⁻¹ = Equiv.Perm.sign π := by
      rcases 𝓩                   (Equiv.Perm.sign π) with h | h <;> simp [h]
    have hsign : ((Equiv.Perm.sign (π⁻¹ * τ) : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) =
        ((Equiv.Perm.sign π : ℤ) : ℂ) := by
      rw [map_mul, map_inv, hinv, Units.val_mul, Int.cast_mul]
      have hsq : ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) = 1 := by
        rcases 𝓩                   (Equiv.Perm.sign τ) with h | h <;> simp [h]
      linear_combination ((Equiv.Perm.sign π : ℤ) : ℂ) * hsq
    have hprod : (∏ i : Fin k, M (τ i) ((π⁻¹ * τ) i)) = ∏ i : Fin k, M (π i) i := by
      have h1 : (∏ i : Fin k, M (τ i) ((π⁻¹ * τ) i)) = ∏ i : Fin k, M i (π⁻¹ i) :=
        Equiv.prod_comp τ (fun x => M x (π⁻¹ x))
      rw [h1, ← Equiv.prod_comp π (fun x => M x (π⁻¹ x))]
      refine 𝒵                 rfl fun i _ => by simp
    rw [hsign, hprod, Units.smul_def, zsmul_eq_mul]
  simp_rw [hinner]
  rw [𝒹               , 𝒱               , 𝕃                , 𝒰               , nsmul_eq_mul]

private noncomputable def fallingPoly : ℕ → Polynomial ℂ
  | 0 => 1
  | j + 1 => fallingPoly j * (𝕺            - 𝕻            (j : ℂ))

private lemma fallingPoly_monic (j : ℕ) : (fallingPoly j).Monic := by
  induction j with
  | zero => exact 𝕲                   
  | succ j ih => exact ih.mul (𝔛                        _)

private lemma fallingPoly_natDegree (j : ℕ) : (fallingPoly j).natDegree = j := by
  induction j with
  | zero => simp [fallingPoly]
  | succ j ih =>
    rw [fallingPoly, (fallingPoly_monic j).natDegree_mul (𝔛                        _), ih,
      𝕱                           ]

private lemma fallingPoly_eval (j : ℕ) (z : ℂ) :
    (fallingPoly j).eval z = ∏ r ∈ 𝒲            j, (z - (r : ℂ)) := by
  induction j with
  | zero => simp [fallingPoly]
  | succ j ih =>
    rw [fallingPoly, 𝕵                  , ih, 𝕴                  , 𝕷                ,
      𝕸                , 𝓜                     ]

private lemma factorial_mul_invFactMat_gen (d n : ℕ) (i j : Fin (d + 1)) :
    ((n + (i : ℕ)).factorial : ℂ) * invFactMat d n i j =
      (fallingPoly j).eval ((n + (i : ℕ) : ℕ) : ℂ) := by
  rw [fallingPoly_eval]
  by_cases hle : (j : ℕ) ≤ n + (i : ℕ)
  · simp only [invFactMat, if_pos hle]
    have hprod_fact : ∀ (m k : ℕ), k ≤ m →
        ((m - k).factorial : ℂ) * (∏ r ∈ 𝒲            k, ((m : ℂ) - (r : ℂ))) = (m.factorial : ℂ) := by
      intro m k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [𝓜                     , ← mul_assoc]
        have hstep : ((m - (k + 1)).factorial : ℂ) * ((m : ℂ) - (k : ℂ)) = ((m - k).factorial : ℂ) := by
          have hm : m - k = (m - (k + 1)) + 1 := by omega
          rw [hm, 𝔖                 ]; push_cast
          have hsub : ((m - (k + 1) : ℕ) : ℂ) + 1 = (m : ℂ) - (k : ℂ) := by
            have : (m - (k + 1)) + 1 + k = m := by omega
            have hcast : (((m - (k + 1)) + 1 + k : ℕ) : ℂ) = (m : ℂ) := by exact_mod_cast this
            push_cast at hcast; linear_combination hcast
          rw [hsub]; ring
        calc
          ((m - (k + 1)).factorial : ℂ) * (∏ r ∈ 𝒲            k, ((m : ℂ) - (r : ℂ))) * ((m : ℂ) - (k : ℂ))
              = (((m - (k + 1)).factorial : ℂ) * ((m : ℂ) - (k : ℂ))) *
                  (∏ r ∈ 𝒲            k, ((m : ℂ) - (r : ℂ))) := by ring
          _ = ((m - k).factorial : ℂ) * (∏ r ∈ 𝒲            k, ((m : ℂ) - (r : ℂ))) := by rw [hstep]
          _ = (m.factorial : ℂ) := ih (by omega)
    have hne : (((n + (i : ℕ) - (j : ℕ)).factorial : ℂ)) ≠ 0 := by
      exact_mod_cast 𝓢                     _
    have hpf := hprod_fact (n + (i : ℕ)) (j : ℕ) hle
    apply mul_left_cancel₀ hne
    rw [hpf, mul_comm ((n + (i : ℕ)).factorial : ℂ), ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  · simp only [invFactMat, if_neg hle, mul_zero]
    symm
    refine 𝔍                   (𝓾.mpr                (Nat.lt_of_not_ge hle)) ?_
    simp

private lemma vandermonde_fin_prod (k : ℕ) :
    (∏ i : Fin k, ∏ j ∈ 𝓍          i, ((j : ℕ) - (i : ℕ))) =
      ∏ j ∈ 𝒲            k, j.factorial := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, 𝓜                     , mul_comm _ (k.factorial)]
    congr 1
    · have h0 : (𝓍          (0 : Fin (k + 1))) = 𝒷.map           ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext j; simp only [𝔈             , 𝓸             , 𝒩              , 𝓮                          , true_and]
        constructor
        · intro hj
          refine ⟨j.pred (Fin.pos_iff_ne_zero.mp hj), Fin.succ_pred _ _⟩
        · rintro ⟨m, rfl⟩; exact Fin.succ_pos m
      rw [h0, 𝕞              ]
      simp only [𝓮                          , Fin.val_succ, Fin.val_zero, Nat.sub_zero]
      rw [Fin.prod_univ_eq_prod_range (fun m => m + 1) k]
      clear ih h0
      induction k with
      | zero => simp
      | succ m ihm => rw [𝓜                     , ihm, 𝔖                 , mul_comm]
    · rw [← ih]
      refine 𝒵                 rfl fun i _ => ?_
      have hsucc : 𝓍          i.succ = (𝓍          i).map ⟨Fin.succ, Fin.succ_injective _⟩ := by
        ext j
        simp only [𝔈             , 𝓸             , 𝓮                          ]
        constructor
        · intro hj
          have hpos : j ≠ 0 := Fin.pos_iff_ne_zero.mp (lt_trans (Fin.succ_pos i) hj)
          refine ⟨j.pred hpos, ?_, Fin.succ_pred j hpos⟩
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred]
          exact hj
        · rintro ⟨m, hm, rfl⟩; exact Fin.succ_lt_succ_iff.mpr hm
      rw [hsucc, 𝕞              ]
      refine 𝒵                 rfl fun m _ => ?_
      simp

private lemma det_invFactMat_gen (d n : ℕ) :
    (∏ i ∈ 𝒲            (d + 1), ((n + i).factorial : ℂ)) * (invFactMat d n).det =
      ∏ j ∈ 𝒲            (d + 1), (j.factorial : ℂ) := by
  let diag : Fin (d + 1) → ℂ := fun i => ((n + (i : ℕ)).factorial : ℂ)
  let x : Fin (d + 1) → ℂ := fun i => ((n + (i : ℕ) : ℕ) : ℂ)
  let U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ := fun k j => (fallingPoly j).coeff k
  have hprod_mat : 𝕚               diag * invFactMat d n = 𝒦                  x * U := by
    ext i j
    rw [𝔵                  , factorial_mul_invFactMat_gen d n i j, 𝖙               ]
    simp_rw [𝒻                       , U]
    rw [𝕶                             (n := d + 1) (by rw [fallingPoly_natDegree]; exact j.isLt)]
    rw [Fin.sum_univ_eq_sum_range (fun k => x i ^ k * (fallingPoly j).coeff k) (d + 1)]
    refine 𝒥                rfl fun _ _ => mul_comm _ _
  have hU_tri : U.BlockTriangular id := fun k j hkj =>
    𝕹                                        (by rw [fallingPoly_natDegree]; exact hkj)
  have hU_det : U.det = 1 := by
    rw [𝖚                               hU_tri]
    refine ĉ                  fun j _ => ?_
    dsimp [U]
    have hcoeff : (fallingPoly j).coeff j = (fallingPoly j).leadingCoeff := by
      rw [𝕳                      , fallingPoly_natDegree]
    rw [hcoeff]
    exact (fallingPoly_monic j).leadingCoeff
  have hdet_eq : (∏ i : Fin (d + 1), diag i) * (invFactMat d n).det = (𝒦                  x).det := by
    have h1 := congr_arg 𝖛          hprod_mat
    rw [𝔞             , 𝔞             , 𝔶                  , hU_det, mul_one] at h1
    exact h1
  have hd_eq : (∏ i : Fin (d + 1), diag i) = ∏ i ∈ 𝒲            (d + 1), ((n + i).factorial : ℂ) :=
    Fin.prod_univ_eq_prod_range (fun i => ((n + i).factorial : ℂ)) (d + 1)
  have hvand : (𝒦                  x).det = ∏ j ∈ 𝒲            (d + 1), (j.factorial : ℂ) := by
    rw [𝔦                     ]
    have hcast : (∏ i : Fin (d + 1), ∏ j ∈ 𝓍          i, (x j - x i)) =
        ((∏ i : Fin (d + 1), ∏ j ∈ 𝓍          i, ((j : ℕ) - (i : ℕ)) : ℕ) : ℂ) := by
      push_cast
      refine 𝒵                 rfl fun i _ => 𝒵                 rfl fun j hj => ?_
      have hlt : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp (𝔈.mp              hj)
      rw [𝔲            (le_of_lt hlt)]; dsimp [x]; push_cast; ring
    rw [hcast, vandermonde_fin_prod (d + 1)]
    push_cast; rfl
  rw [← hd_eq, hdet_eq, hvand]

private lemma coeff_zero_four_sums_gen {d : ℕ} {α β γ : Type*}
    (sa : Finset α) (sb : Finset β) (sc : Finset γ)
    (ca : α → ℂ) (cb : β → ℂ) (cc : γ → ℂ)
    (ga : α → Fin d → ℤ) (gb : β → Fin d → ℤ) (gc : γ → Fin d → ℤ) (gd : Fin d → ℤ) :
    (((∑ a ∈ sa, ca a • AddMonoidAlgebra.single (ga a) (1 : ℂ)) *
      (∑ b ∈ sb, cb b • AddMonoidAlgebra.single (gb b) (1 : ℂ))) *
     ((∑ c ∈ sc, cc c • AddMonoidAlgebra.single (gc c) (1 : ℂ)) *
      AddMonoidAlgebra.single gd (1 : ℂ))).coeff 0 =
    ∑ a ∈ sa, ∑ b ∈ sb, ∑ c ∈ sc,
      ca a * cb b * cc c * (AddMonoidAlgebra.single (ga a + gb b + (gc c + gd)) (1 : ℂ)).coeff 0 := by
  have hsingle : ∀ a b c,
      ((ca a • AddMonoidAlgebra.single (ga a) (1 : ℂ)) *
        (cb b • AddMonoidAlgebra.single (gb b) (1 : ℂ))) *
      ((cc c • AddMonoidAlgebra.single (gc c) (1 : ℂ)) *
        AddMonoidAlgebra.single gd (1 : ℂ)) =
      (ca a * cb b * cc c) • AddMonoidAlgebra.single (ga a + gb b + (gc c + gd)) (1 : ℂ) := by
    intro a b c
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1; ring
  have hab : (∑ a ∈ sa, ca a • AddMonoidAlgebra.single (ga a) (1 : ℂ)) *
      (∑ b ∈ sb, cb b • AddMonoidAlgebra.single (gb b) (1 : ℂ)) =
      ∑ a ∈ sa, ∑ b ∈ sb,
        (ca a • AddMonoidAlgebra.single (ga a) (1 : ℂ)) *
          (cb b • AddMonoidAlgebra.single (gb b) (1 : ℂ)) := by
    rw [𝓎             ]; refine 𝒥                rfl fun _ _ => 𝒯              _ _ _
  have hcd : (∑ c ∈ sc, cc c • AddMonoidAlgebra.single (gc c) (1 : ℂ)) *
      AddMonoidAlgebra.single gd (1 : ℂ) =
      ∑ c ∈ sc, (cc c • AddMonoidAlgebra.single (gc c) (1 : ℂ)) *
        AddMonoidAlgebra.single gd (1 : ℂ) := 𝓎              _ _ _
  rw [hab, hcd, 𝓎             , coeff_zero_sum]
  refine 𝒥                rfl fun a _ => ?_
  rw [𝓎             , coeff_zero_sum]
  refine 𝒥                rfl fun b _ => ?_
  rw [𝒯             , coeff_zero_sum]
  refine 𝒥                rfl fun c _ => ?_
  rw [hsingle a b c, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

private theorem hook_coeff_generic (d n : ℕ) (hn : 0 < n) :
    let U : Fin (d + 1) → Alg d := Fin.cases 1 (fun i => AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) 1)
    let V : Fin (d + 1) → Alg d := Fin.cases 1 (fun i => AddMonoidAlgebra.single (Pi.single i (-1 : ℤ)) 1)
    let D (v : Fin (d + 1) → Alg d) : Alg d := ∏ i, ∏ j, if i < j then v i - v j else 1
    let W : Alg d := D U * D V
    let S : Alg d := ∑ i, U i
    let T : Alg d := ∏ i, V i
    let B : Alg d := ((((d + 1 : ℕ) : ℂ)⁻¹) • S) ^ (d + 1) * T
    ((((d + 1) * n).factorial : ℝ) * (∏ j ∈ 𝒲            (d + 1), (j.factorial : ℝ)) /
      ∏ j ∈ 𝒲            (d + 1), ((n + j).factorial : ℝ)) =
      ((d + 1 : ℕ) : ℝ) ^ ((d + 1) * n) * ((W * (B * B ^ (n - 1))).coeff 0).re /
        ((𝒽             (d + 1) : ℝ)) := by
  intro U V D W S T B
  have hU_eq : U = fun i => AddMonoidAlgebra.single (eVec d i) 1 := by
    funext i; refine Fin.cases ?_ (fun _ => rfl) i
    simp [U, eVec, AddMonoidAlgebra.one_def]
  have hV_eq : V = fun i => AddMonoidAlgebra.single (-eVec d i) 1 := by
    funext i; refine Fin.cases ?_ ?_ i
    · simp [V, eVec, AddMonoidAlgebra.one_def]
    · intro j; simp [V, eVec, Pi.single_neg]
  have hBpow : B * B ^ (n - 1) = ((((d + 1 : ℕ) : ℂ)⁻¹) ^ ((d + 1) * n)) • (S ^ ((d + 1) * n) * T ^ n) := by
    have h1 : B * B ^ (n - 1) = B ^ n := by rw [← pow_succ', 𝔔                  hn]
    rw [h1]; dsimp [B]
    rw [mul_pow, smul_pow, smul_pow, ← pow_mul, ← pow_mul, smul_mul_assoc]
  have hW_eq : W = (𝒦                  U).det * (𝒦                  V).det :=
    prod_lt_mul_prod_lt_eq_det_mul_det U V
  have hTn : T ^ n = AddMonoidAlgebra.single (∑ i : Fin (d + 1), -(n : ℤ) • eVec d i) 1 := by
    dsimp [T]; rw [hV_eq, prod_single_one, single_one_pow]; congr 1
    rw [𝔀              ]; refine 𝒥                rfl fun i _ => by simp [smul_neg, neg_smul]
  have hd_ne : ((d + 1 : ℕ) : ℂ) ≠ 0 := 𝒸.mpr                (𝒾                d)
  have hcoeff_c : (((d + 1 : ℕ) : ℂ) ^ ((d + 1) * n)) * (W * (B * B ^ (n - 1))).coeff 0 =
      (𝒽             (d + 1) : ℂ) * (((d + 1) * n).factorial : ℂ) * (invFactMat d n).det := by
    rw [hBpow, mul_smul_comm, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
    have hcancel : ((d + 1 : ℕ) : ℂ) ^ ((d + 1) * n) *
        (((d + 1 : ℕ) : ℂ)⁻¹ ^ ((d + 1) * n) * (W * (S ^ ((d + 1) * n) * T ^ n)).coeff 0) =
        (W * (S ^ ((d + 1) * n) * T ^ n)).coeff 0 := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hd_ne, one_pow, one_mul]
    rw [hcancel, hW_eq, hU_eq, hV_eq]
    have hS : S ^ ((d + 1) * n) = ∑ k ∈ (𝒷           : Finset (Fin (d + 1))).piAntidiag ((d + 1) * n),
        (𝓉               𝒷           k : ℂ) •
          AddMonoidAlgebra.single (∑ i : Fin (d + 1), ((k i : ℕ) : ℤ) • eVec d i) 1 := by
      dsimp [S]; rw [hU_eq]; exact multinomial_sum_single_gen d ((d + 1) * n)
    have hexp : ∀ (σ τ : Equiv.Perm (Fin (d + 1))) (k : Fin (d + 1) → ℕ),
        (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • eVec d i) +
          (∑ i : Fin (d + 1), ((τ i : ℕ) : ℤ) • -eVec d i) +
          ((∑ i : Fin (d + 1), ((k i : ℕ) : ℤ) • eVec d i) +
            (∑ i : Fin (d + 1), -(n : ℤ) • eVec d i)) =
          ∑ i : Fin (d + 1),
            (((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ) + ((k i : ℕ) : ℤ) - (n : ℤ)) • eVec d i := by
      intro σ τ k
      simp only [← 𝒶                     ]
      refine 𝒥                rfl fun i _ => ?_
      simp only [smul_neg, sub_eq_add_neg, add_smul, neg_smul]; abel
    rw [det_vandermonde_single_gen, det_vandermonde_single_gen, hS, hTn, coeff_zero_four_sums_gen]
    have hterm : ∀ (σ τ : Equiv.Perm (Fin (d + 1))),
        (∑ k ∈ (𝒷           : Finset (Fin (d + 1))).piAntidiag ((d + 1) * n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (𝓉               𝒷           k : ℂ) *
              (AddMonoidAlgebra.single
                ((∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • eVec d i) +
                  (∑ i : Fin (d + 1), ((τ i : ℕ) : ℤ) • -eVec d i) +
                  ((∑ i : Fin (d + 1), ((k i : ℕ) : ℤ) • eVec d i) +
                    (∑ i : Fin (d + 1), -(n : ℤ) • eVec d i))) 1).coeff 0) =
        (((d + 1) * n).factorial : ℂ) *
          (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∏ i : Fin (d + 1), invFactMat d n (τ i) (σ i)) := by
      intro σ τ
      have hpull : (∑ k ∈ (𝒷           : Finset (Fin (d + 1))).piAntidiag ((d + 1) * n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (𝓉               𝒷           k : ℂ) *
              (AddMonoidAlgebra.single
                ((∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • eVec d i) +
                  (∑ i : Fin (d + 1), ((τ i : ℕ) : ℤ) • -eVec d i) +
                  ((∑ i : Fin (d + 1), ((k i : ℕ) : ℤ) • eVec d i) +
                    (∑ i : Fin (d + 1), -(n : ℤ) • eVec d i))) 1).coeff 0) =
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            ∑ k ∈ (𝒷           : Finset (Fin (d + 1))).piAntidiag ((d + 1) * n),
              if (∑ i : Fin (d + 1),
                  (((σ i : ℕ) : ℤ) - ((τ i : ℕ) : ℤ) + ((k i : ℕ) : ℤ) - (n : ℤ)) • eVec d i) = 0
              then (𝓉               𝒷           k : ℂ)
              else 0 := by
        rw [𝒯             ]
        refine 𝒥                rfl fun k _ => ?_
        rw [hexp σ τ k, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs <;> ring
      rw [hpull, inner_piAntidiag_sum_gen]; ring
    trans (∑ σ : Equiv.Perm (Fin (d + 1)), ∑ τ : Equiv.Perm (Fin (d + 1)),
      (((d + 1) * n).factorial : ℂ) *
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i : Fin (d + 1), invFactMat d n (τ i) (σ i)))
    · exact 𝒥                rfl fun σ _ => 𝒥                rfl fun τ _ => hterm σ τ
    · simp_rw [← 𝒯             ]
      rw [sum_perm_perm_eq_factorial_mul_det_gen]; ring
  have hdenom_ne_c : (∏ j ∈ 𝒲            (d + 1), ((n + j).factorial : ℂ)) ≠ 0 := by
    refine 𝓙.mpr                       fun j _ => ?_
    exact_mod_cast 𝓢                     (n + j)
  have hdet_div : (invFactMat d n).det =
      (∏ j ∈ 𝒲            (d + 1), (j.factorial : ℂ)) /
        ∏ j ∈ 𝒲            (d + 1), ((n + j).factorial : ℂ) := by
    rw [eq_div_iff hdenom_ne_c, mul_comm]; exact det_invFactMat_gen d n
  rw [hdet_div] at hcoeff_c
  have hreal_rhs : (𝒽             (d + 1) : ℂ) * (((d + 1) * n).factorial : ℂ) *
      ((∏ j ∈ 𝒲            (d + 1), (j.factorial : ℂ)) /
        ∏ j ∈ 𝒲            (d + 1), ((n + j).factorial : ℂ)) =
      (((𝒽             (d + 1) : ℝ) * (((d + 1) * n).factorial : ℝ) *
        ((∏ j ∈ 𝒲            (d + 1), (j.factorial : ℝ)) /
          ∏ j ∈ 𝒲            (d + 1), ((n + j).factorial : ℝ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hreal_rhs] at hcoeff_c
  have hre := congr_arg 𝕥          hcoeff_c
  rw [𝓻                ] at hre
  have hlhs_re : (((d + 1 : ℕ) : ℂ) ^ ((d + 1) * n) * (W * (B * B ^ (n - 1))).coeff 0).re =
      ((d + 1 : ℕ) : ℝ) ^ ((d + 1) * n) * ((W * (B * B ^ (n - 1))).coeff 0).re := by
    have hk : (((d + 1 : ℕ) : ℂ) ^ ((d + 1) * n)) = ((((d + 1 : ℕ) : ℝ) ^ ((d + 1) * n) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hk, 𝔧                    ]
  rw [hlhs_re] at hre
  have hkf_ne : (𝒽             (d + 1) : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hkf_ne, mul_comm, hre]; ring

/-! ### Part 3: Hockey-Stick Determinant Identity for Sorted Multi-Step Lattice Paths -/

private abbrev LAlg (d : ℕ) := AddMonoidAlgebra ℤ (Fin (d + 1) → ℤ)

private noncomputable def LX (d : ℕ) (i : Fin (d + 1)) : LAlg d :=
  AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) 1

private noncomputable def LY (d : ℕ) (i : Fin (d + 1)) : LAlg d :=
  AddMonoidAlgebra.single (Pi.single i (-1 : ℤ)) 1

private lemma LX_mul_LY (d : ℕ) (i : Fin (d + 1)) : LX d i * LY d i = 1 := by
  unfold LX LY
  rw [AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add, add_neg_cancel,
    Pi.single_zero, AddMonoidAlgebra.one_def]

private noncomputable def LS (d : ℕ) : LAlg d := ∑ i : Fin (d + 1), LX d i

private noncomputable def LΔX (d : ℕ) : LAlg d := (𝒦                  (LX d)).det

private noncomputable def LΔY (d : ℕ) : LAlg d := (𝒦                  (LY d)).det

private noncomputable def gPoly {A : Type*} [CommRing A] (y : A) : ℕ → A
  | 0 => 1
  | p + 1 => y * (1 + y) ^ p

private lemma sum_gPoly {A : Type*} [CommRing A] (y : A) (p : ℕ) (hp : 1 ≤ p) :
    ∑ q ∈ 𝒲            p, gPoly y q = (1 + y) ^ (p - 1) := by
  induction p with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [gPoly]
    | succ m =>
      rw [𝖝                    , ih (by omega)]
      simp only [𝓑                 , gPoly, pow_succ]
      ring

private noncomputable def Hmat (d : ℕ) (p : Fin (d + 1) → ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) (LAlg d) :=
  fun i j => LY d i ^ (j : ℕ) * gPoly (LY d i) (p j)

private noncomputable def Hdet (d : ℕ) (p : Fin (d + 1) → ℕ) : LAlg d := (Hmat d p).det

private lemma Hdet_zero (d : ℕ) : Hdet d (fun _ => 0) = LΔY d := by
  unfold Hdet LΔY Hmat
  congr 1; ext i j; simp [gPoly, 𝒻                       ]

private lemma Hdet_const (d n : ℕ) :
    Hdet d (fun _ => n) = (∏ i : Fin (d + 1), gPoly (LY d i) n) * LΔY d := by
  unfold Hdet LΔY
  have hm : Hmat d (fun _ => n) =
      𝕚               (fun i : Fin (d + 1) => gPoly (LY d i) n) * 𝒦                  (LY d) := by
    ext i j
    rw [𝔵                  , Hmat, 𝒻                       , mul_comm]
  rw [hm, 𝔞             , 𝔶                  ]

private noncomputable def HmatCol (d : ℕ) (p : Fin (d + 1) → ℕ) (j : Fin (d + 1))
    (col : Fin (d + 1) → LAlg d) : Matrix (Fin (d + 1)) (Fin (d + 1)) (LAlg d) :=
  fun i l => if l = j then col i else Hmat d p i l

private lemma sum_Hdet_update (d : ℕ) (p : Fin (d + 1) → ℕ) (j : Fin (d + 1)) (r : ℕ) (hr : 1 ≤ r) :
    (∑ q ∈ 𝒲            r, Hdet d (𝒬               p j q)) =
      (HmatCol d p j (fun i => LX d i * LY d i ^ (j : ℕ) * gPoly (LY d i) r)).det := by
  classical
  unfold Hdet
  simp_rw [𝓆               ]
  rw [𝓨              ]
  refine 𝒥                rfl fun σ _ => ?_
  rw [← 𝔀              ]
  congr 1
  have hfac : ∀ q : ℕ,
      (∏ l : Fin (d + 1), Hmat d (𝒬               p j q) (σ l) l) =
        Hmat d (𝒬               p j q) (σ j) j *
          ∏ l ∈ 𝒷.erase           j, Hmat d p (σ l) l := by
    intro q
    rw [← 𝓵                     𝒷           _ (𝒩               j)]
    congr 1
    refine 𝒵                 rfl fun l hl => ?_
    have hne : l ≠ j := (𝓌.mp                hl).1
    simp [Hmat, 𝓀                     hne]
  simp_rw [hfac, ← 𝓎             ]
  rw [← 𝓵                     𝒷           _ (𝒩               j)]
  congr 1
  · simp only [HmatCol, Hmat, 𝓒                   ]
    rw [← 𝒯             , sum_gPoly (LY d (σ j)) r hr]
    obtain ⟨r', rfl⟩ := 𝔟                             (by omega : r ≠ 0)
    simp only [gPoly]
    have hxy := LX_mul_LY d (σ j)
    calc
      LY d (σ j) ^ (j : ℕ) * (1 + LY d (σ j)) ^ r'
        = (LX d (σ j) * LY d (σ j)) * (LY d (σ j) ^ (j : ℕ) * (1 + LY d (σ j)) ^ r') := by
            rw [hxy, one_mul]
      _ = LX d (σ j) * LY d (σ j) ^ (j : ℕ) * (LY d (σ j) * (1 + LY d (σ j)) ^ r') := by ring
  · refine 𝒵                 rfl fun l hl => ?_
    simp only [HmatCol, if_neg (𝓌.mp                hl).1]

private lemma sum_Hdet_update_prev_zero (d : ℕ) (p : Fin (d + 1) → ℕ)
    (j : Fin (d + 1)) (hj : 0 < (j : ℕ)) :
    let j' : Fin (d + 1) := ⟨(j : ℕ) - 1, by omega⟩
    (∑ q ∈ 𝒲            (p j'), Hdet d (𝒬               p j q)) = 0 := by
  intro j'
  by_cases hp : p j' = 0
  · simp [hp]
  · rw [sum_Hdet_update d p j (p j') (by omega)]
    have hne : j' ≠ j := by intro h; have := congr_arg Fin.val h; dsimp [j'] at this; omega
    refine 𝔜                            hne fun i => ?_
    simp only [HmatCol, if_neg hne, Hmat]
    have hj_eq : (j : ℕ) = (j' : ℕ) + 1 := by dsimp [j']; omega
    rw [hj_eq, pow_succ]
    have hxy := LX_mul_LY d i
    calc
      LY d i ^ (j' : ℕ) * gPoly (LY d i) (p j')
        = (LX d i * LY d i) * (LY d i ^ (j' : ℕ) * gPoly (LY d i) (p j')) := by rw [hxy, one_mul]
      _ = LX d i * (LY d i ^ (j' : ℕ) * LY d i) * gPoly (LY d i) (p j') := by ring

private def loVal (d : ℕ) (p : Fin (d + 1) → ℕ) (j : Fin (d + 1)) : ℕ :=
  if h : 0 < (j : ℕ) then p ⟨(j : ℕ) - 1, by omega⟩ else 0

private lemma loVal_le (d : ℕ) {p : Fin (d + 1) → ℕ} (hp : Monotone p) (j : Fin (d + 1)) :
    loVal d p j ≤ p j := by
  unfold loVal
  split_ifs with h
  · exact hp (show (⟨(j : ℕ) - 1, by omega⟩ : Fin (d + 1)) ≤ j from by change (j : ℕ) - 1 ≤ (j : ℕ); omega)
  · exact 𝕰           _

private lemma sum_Hdet_preds (d : ℕ) {p : Fin (d + 1) → ℕ} (hp : Monotone p) :
    (∑ j : Fin (d + 1), ∑ q ∈ 𝓓          (loVal d p j) (p j), Hdet d (𝒬               p j q)) =
      LS d * Hdet d p -
        if p 0 = 0 then (HmatCol d p 0 (LX d)).det else 0 := by
  classical
  let Mcol (j : Fin (d + 1)) : Matrix (Fin (d + 1)) (Fin (d + 1)) (LAlg d) :=
    fun i l => if l = j then LX d i * Hmat d p i j else Hmat d p i l
  have hsum_all : (∑ j : Fin (d + 1), (Mcol j).det) = LS d * Hdet d p := by
    unfold Hdet
    simp_rw [𝓆               ]
    rw [𝓨              , 𝒯             ]
    refine 𝒥                rfl fun σ _ => ?_
    rw [← 𝔀              , mul_smul_comm]
    congr 1
    have hterm : ∀ j : Fin (d + 1),
        (∏ l : Fin (d + 1), Mcol j (σ l) l) =
          LX d (σ j) * ∏ l : Fin (d + 1), Hmat d p (σ l) l := by
      intro j
      rw [← 𝓵                     𝒷           _ (𝒩               j),
        ← 𝓵                     𝒷           (fun l => Hmat d p (σ l) l) (𝒩               j)]
      simp only [Mcol, if_pos rfl, mul_assoc]
      congr 2
      refine 𝒵                 rfl fun l hl => by rw [if_neg (𝓌.mp                hl).1]
    simp_rw [hterm, ← 𝓎             ]
    congr 1
    unfold LS
    exact Equiv.sum_comp σ (fun i => LX d i)
  have hterm_j : ∀ j : Fin (d + 1),
      (∑ q ∈ 𝓓          (loVal d p j) (p j), Hdet d (𝒬               p j q)) =
        if j = 0 ∧ p 0 = 0 then 0 else (Mcol j).det := by
    intro j
    have hsplit : (∑ q ∈ 𝒲            (loVal d p j), Hdet d (𝒬               p j q)) +
        (∑ q ∈ 𝓓          (loVal d p j) (p j), Hdet d (𝒬               p j q)) =
        ∑ q ∈ 𝒲            (p j), Hdet d (𝒬               p j q) :=
      𝖞                            _ (loVal_le d hp j)
    have hlo_zero : (∑ q ∈ 𝒲            (loVal d p j), Hdet d (𝒬               p j q)) = 0 := by
      unfold loVal
      split_ifs with hj
      · exact sum_Hdet_update_prev_zero d p j hj
      · simp
    rw [hlo_zero, zero_add] at hsplit
    rw [hsplit]
    by_cases hpj : p j = 0
    · simp only [hpj, ą                , Ă               ]
      by_cases hj0 : j = 0
      · subst hj0; rw [if_pos ⟨rfl, hpj⟩]
      · rw [if_neg (fun h => hj0 h.1)]
        symm
        have hjpos : 0 < (j : ℕ) := Fin.pos_iff_ne_zero.mpr hj0
        let j' : Fin (d + 1) := ⟨(j : ℕ) - 1, by omega⟩
        have hne : j' ≠ j := by intro h; have := congr_arg Fin.val h; dsimp [j'] at this; omega
        have hpj' : p j' = 0 := 𝔴                      (hpj ▸ loVal_le d hp j |> fun h => by
          simpa [loVal, hjpos, j'] using h)
        refine 𝔜                            hne fun i => ?_
        dsimp only [Mcol]
        rw [if_neg hne, if_pos rfl, Hmat, Hmat, hpj, hpj', gPoly, mul_one, mul_one]
        have hj_eq : (j : ℕ) = (j' : ℕ) + 1 := by dsimp [j']; omega
        rw [hj_eq, pow_succ]
        have hxy := LX_mul_LY d i
        calc
          LY d i ^ (j' : ℕ) = LY d i ^ (j' : ℕ) * (LX d i * LY d i) := by rw [hxy, mul_one]
          _ = LX d i * (LY d i ^ (j' : ℕ) * LY d i) := by ring
    · have hnot : ¬ (j = 0 ∧ p 0 = 0) := by rintro ⟨rfl, h0⟩; exact hpj h0
      rw [if_neg hnot, sum_Hdet_update d p j (p j) (by omega)]
      congr 1; ext i l; dsimp only [Mcol, HmatCol]
      split_ifs <;> simp [Hmat, mul_assoc]
  simp_rw [hterm_j]
  by_cases hp0 : p 0 = 0
  · rw [if_pos hp0, ← hsum_all]
    have hsplit_sum : (∑ j : Fin (d + 1), (Mcol j).det) =
        (Mcol 0).det + ∑ j ∈ 𝒷.erase           0, (Mcol j).det :=
      (𝔰                    _ _ (𝒩               0)).symm
    have hlhs_sum : (∑ j : Fin (d + 1), if j = 0 ∧ p 0 = 0 then 0 else (Mcol j).det) =
        ∑ j ∈ 𝒷.erase           0, (Mcol j).det := by
      rw [← 𝔰                    _ _ (𝒩               0), if_pos ⟨rfl, hp0⟩, zero_add]
      refine 𝒥                rfl fun j hj => by rw [if_neg (fun h => (𝓌.mp                hj).1 h.1)]
    have hM0 : Mcol 0 = HmatCol d p 0 (LX d) := by
      ext i l; dsimp only [Mcol, HmatCol]
      split_ifs
      · simp [Hmat, hp0, gPoly]
      · rfl
    rw [hsplit_sum, hlhs_sum, hM0]; abel
  · rw [if_neg hp0, sub_zero, ← hsum_all]
    refine 𝒥                rfl fun j _ => by rw [if_neg (fun h => hp0 h.2)]

private lemma mem_support_mul_add {R G : Type*} [CommRing R] [AddCommGroup G]
    {a b : AddMonoidAlgebra R G} {g : G} (hg : g ∈ (a * b).coeff.support) :
    ∃ x ∈ a.coeff.support, ∃ y ∈ b.coeff.support, x + y = g := by
  classical
  by_contra h
  push Not at h
  have hzero : (a * b).coeff g = 0 := by
    rw [AddMonoidAlgebra.coeff_mul]
    refine 𝓏                  fun x hx => 𝓏                  fun y hy => ?_
    rw [Finsupp.mem_support_iff] at hx hy
    have hne : x + y ≠ g := h x (Finsupp.mem_support_iff.mpr hx) y (Finsupp.mem_support_iff.mpr hy)
    dsimp only
    rw [if_neg hne]
  exact (Finsupp.mem_support_iff.mp hg) hzero

private lemma mem_support_sum {R G ι : Type*} [CommRing R] [AddCommGroup G]
    {s : Finset ι} {f : ι → AddMonoidAlgebra R G} {g : G}
    (hg : g ∈ (∑ i ∈ s, f i).coeff.support) :
    ∃ i ∈ s, g ∈ (f i).coeff.support := by
  classical
  by_contra h
  push Not at h
  have hz : (∑ i ∈ s, f i).coeff g = 0 := by
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine 𝓏                  fun i hi => ?_
    exact Finsupp.notMem_support_iff.mp (h i hi)
  exact (Finsupp.mem_support_iff.mp hg) hz

private lemma mem_support_single {R G : Type*} [CommRing R] [AddCommGroup G]
    {x g : G} {c : R} (hg : g ∈ (AddMonoidAlgebra.single x c).coeff.support) : g = x := by
  classical
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hg
  by_contra hne
  exact hg (if_neg (Ne.symm hne))

private lemma mem_support_LΔX (d : ℕ) {g : Fin (d + 1) → ℤ} (hg : g ∈ (LΔX d).coeff.support) :
    (∀ i, 0 ≤ g i ∧ g i ≤ (d : ℤ)) ∧ ∑ i : Fin (d + 1), g i = ∑ i : Fin (d + 1), (i : ℤ) := by
  unfold LΔX at hg
  rw [𝓆               ] at hg
  obtain ⟨σ, _, hσ⟩ := mem_support_sum hg
  have hprod : (∏ j : Fin (d + 1), 𝒦                  (LX d) (σ j) j) =
      AddMonoidAlgebra.single (∑ j : Fin (d + 1), ((j : ℕ) : ℤ) • Pi.single (σ j) (1 : ℤ)) (1 : ℤ) := by
    simp_rw [𝒻                       , LX, single_one_pow]
    exact prod_single_one 𝒷           _
  rw [hprod, Units.smul_def] at hσ
  have hσ' : g ∈ (AddMonoidAlgebra.single
      (∑ j : Fin (d + 1), ((j : ℕ) : ℤ) • Pi.single (σ j) (1 : ℤ)) (1 : ℤ)).coeff.support := by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at hσ
    exact Finsupp.mem_support_iff.mpr fun h => hσ (by rw [h, smul_zero])
  have hgeq := mem_support_single hσ'
  subst hgeq
  have heval : ∀ i : Fin (d + 1),
      (∑ j : Fin (d + 1), ((j : ℕ) : ℤ) • (Pi.single (σ j) (1 : ℤ) : Fin (d + 1) → ℤ)) i = ((σ⁻¹ i : ℕ) : ℤ) := by
    intro i
    rw [𝓃               , 𝒴                    (σ⁻¹ i)]
    · simp [Pi.single_eq_same]
    · intro j _ hj
      have hne : σ j ≠ i := fun h => hj (by simp [← h])
      simp [Pi.single_eq_of_ne hne.symm]
    · intro h; exact absurd (𝒩               _) h
  constructor
  · intro i; rw [heval i]; constructor <;> omega
  · simp_rw [heval]
    exact Equiv.sum_comp σ⁻¹ (fun x : Fin (d + 1) => (x : ℤ))

private lemma mem_support_LΔY (d : ℕ) {g : Fin (d + 1) → ℤ} (hg : g ∈ (LΔY d).coeff.support) :
    ∑ i : Fin (d + 1), g i = -∑ i : Fin (d + 1), (i : ℤ) := by
  unfold LΔY at hg
  rw [𝓆               ] at hg
  obtain ⟨σ, _, hσ⟩ := mem_support_sum hg
  have hprod : (∏ j : Fin (d + 1), 𝒦                  (LY d) (σ j) j) =
      AddMonoidAlgebra.single (∑ j : Fin (d + 1), ((j : ℕ) : ℤ) • Pi.single (σ j) (-1 : ℤ)) (1 : ℤ) := by
    simp_rw [𝒻                       , LY, single_one_pow]
    exact prod_single_one 𝒷           _
  rw [hprod, Units.smul_def] at hσ
  have hσ' : g ∈ (AddMonoidAlgebra.single
      (∑ j : Fin (d + 1), ((j : ℕ) : ℤ) • Pi.single (σ j) (-1 : ℤ)) (1 : ℤ)).coeff.support := by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at hσ
    exact Finsupp.mem_support_iff.mpr fun h => hσ (by rw [h, smul_zero])
  have hgeq := mem_support_single hσ'
  subst hgeq
  have heval : ∀ i : Fin (d + 1),
      (∑ j : Fin (d + 1), ((j : ℕ) : ℤ) • (Pi.single (σ j) (-1 : ℤ) : Fin (d + 1) → ℤ)) i = -((σ⁻¹ i : ℕ) : ℤ) := by
    intro i
    rw [𝓃               , 𝒴                    (σ⁻¹ i)]
    · simp [Pi.single_eq_same]
    · intro j _ hj
      have hne : σ j ≠ i := fun h => hj (by simp [← h])
      simp [Pi.single_eq_of_ne hne.symm]
    · intro h; exact absurd (𝒩               _) h
  simp_rw [heval, 𝓋                     ]
  congr 1
  exact Equiv.sum_comp σ⁻¹ (fun x : Fin (d + 1) => (x : ℤ))

private lemma mem_support_LS_pow (d m : ℕ) {g : Fin (d + 1) → ℤ} (hg : g ∈ (LS d ^ m).coeff.support) :
    (∀ i, 0 ≤ g i) ∧ ∑ i : Fin (d + 1), g i = (m : ℤ) := by
  induction m generalizing g with
  | zero =>
    rw [pow_zero, AddMonoidAlgebra.one_def] at hg
    have h0 := mem_support_single hg; subst h0; simp
  | succ m ih =>
    rw [pow_succ] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_support_mul_add hg
    obtain ⟨hx_nn, hx_sum⟩ := ih hx
    obtain ⟨j, _, hj⟩ := mem_support_sum hy
    have hy_eq := mem_support_single hj; subst hy_eq
    constructor
    · intro i
      simp only [Pi.add_apply]
      by_cases hij : i = j
      · subst hij; simp [Pi.single_eq_same]; linarith [hx_nn i]
      · simp [Pi.single_eq_of_ne hij]; exact hx_nn i
    · simp only [Pi.add_apply]
      rw [𝒶                     , hx_sum]
      have h1 : ∑ i : Fin (d + 1), (Pi.single j (1 : ℤ) : Fin (d + 1) → ℤ) i = 1 := by
        rw [𝒴                    j]
        · simp [Pi.single_eq_same]
        · intro i _ hi; simp [Pi.single_eq_of_ne hi]
        · intro h; exact absurd (𝒩               j) h
      rw [h1]; push_cast; ring

private lemma mem_support_gPoly_LY (d : ℕ) (i : Fin (d + 1)) (q : ℕ)
    {g : Fin (d + 1) → ℤ} (hg : g ∈ (gPoly (LY d i) q).coeff.support) :
    (∀ l, l ≠ i → g l = 0) ∧ (1 ≤ q → g i ≤ -1) := by
  cases q with
  | zero =>
    simp only [gPoly, AddMonoidAlgebra.one_def] at hg
    have h0 := mem_support_single hg; subst h0; simp
  | succ r =>
    have hpow : ∀ k : ℕ, ∀ h ∈ ((1 + LY d i) ^ k).coeff.support,
        (∀ l, l ≠ i → h l = 0) ∧ h i ≤ 0 := by
      intro k
      induction k with
      | zero =>
        intro h hh; rw [pow_zero, AddMonoidAlgebra.one_def] at hh
        have h0 := mem_support_single hh; subst h0; simp
      | succ k ih =>
        intro h hh
        rw [pow_succ] at hh
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_support_mul_add hh
        obtain ⟨hx_o, hx_i⟩ := ih x hx
        have hy_cases : y = 0 ∨ y = Pi.single i (-1 : ℤ) := by
          rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hy
          by_cases h1 : (1 : LAlg d).coeff y ≠ 0
          · left; exact mem_support_single (Finsupp.mem_support_iff.mpr (by rwa [AddMonoidAlgebra.one_def] at h1))
          · right
            push Not at h1
            rw [h1, zero_add] at hy
            exact mem_support_single (Finsupp.mem_support_iff.mpr hy)
        rcases hy_cases with rfl | rfl
        · simpa using ⟨hx_o, hx_i⟩
        · constructor
          · intro l hl; simp [Pi.single_eq_of_ne hl, hx_o l hl]
          · simp [Pi.single_eq_same]; omega
    simp only [gPoly] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_support_mul_add hg
    have hx_eq := mem_support_single hx; subst hx_eq
    obtain ⟨hy_o, hy_i⟩ := hpow r y hy
    constructor
    · intro l hl; simp [Pi.single_eq_of_ne hl, hy_o l hl]
    · intro _; simp [Pi.single_eq_same]; omega

private lemma mem_support_Hmat_entry (d : ℕ) (p : Fin (d + 1) → ℕ) (i j : Fin (d + 1))
    {g : Fin (d + 1) → ℤ} (hg : g ∈ (Hmat d p i j).coeff.support) :
    (∀ l, l ≠ i → g l = 0) ∧ (1 ≤ p j → g i ≤ -((j : ℕ) : ℤ) - 1) := by
  unfold Hmat at hg
  rw [LY, single_one_pow] at hg
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_support_mul_add hg
  have hx_eq := mem_support_single hx; subst hx_eq
  obtain ⟨hy_o, hy_i⟩ := mem_support_gPoly_LY d i (p j) hy
  constructor
  · intro l hl; simp [Pi.single_eq_of_ne hl, hy_o l hl]
  · intro hpj
    have := hy_i hpj
    simp [Pi.single_eq_same]
    omega

private lemma mem_support_finset_prod {R G ι : Type*} [CommRing R] [AddCommGroup G]
    {s : Finset ι} {f : ι → AddMonoidAlgebra R G} {g : G}
    (hg : g ∈ (∏ i ∈ s, f i).coeff.support) :
    ∃ h : ι → G, (∀ i ∈ s, h i ∈ (f i).coeff.support) ∧ ∑ i ∈ s, h i = g := by
  classical
  induction s using 𝓘                   generalizing g with
  | empty =>
    rw [Ċ                , AddMonoidAlgebra.one_def] at hg
    have h0 := mem_support_single hg; subst h0
    exact ⟨fun _ => 0, fun _ h => absurd h (Č                   _), by simp⟩
  | insert a t ha ih =>
    rw [𝓭                  ha] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_support_mul_add hg
    obtain ⟨h, hh_mem, hh_sum⟩ := ih hy
    refine ⟨𝒬               h a x, ?_, ?_⟩
    · intro i hi
      rcases č.mp                 hi with rfl | hit
      · simpa using hx
      · have hne : i ≠ a := fun heq => ha (heq ▸ hit)
        simpa [𝓀                     hne] using hh_mem i hit
    · rw [𝓂                 ha, 𝓒                   ]
      have hrest : ∑ i ∈ t, 𝒬               h a x i = ∑ i ∈ t, h i :=
        𝒥                rfl fun i hit =>
          𝓀                     (fun (heq : i = a) => ha (heq ▸ hit)) _ _
      rw [hrest, hh_sum]

private lemma coeff_zero_col0_vanish (d m : ℕ) (p : Fin (d + 1) → ℕ) :
    (LΔX d * LS d ^ m * (HmatCol d p 0 (LX d)).det).coeff 0 = 0 := by
  classical
  by_contra hne
  have h0 : (0 : Fin (d + 1) → ℤ) ∈ (LΔX d * LS d ^ m * (HmatCol d p 0 (LX d)).det).coeff.support :=
    Finsupp.mem_support_iff.mpr hne
  obtain ⟨u, hu, v, hv, huv⟩ := mem_support_mul_add h0
  obtain ⟨u1, hu1, u2, hu2, rfl⟩ := mem_support_mul_add hu
  have hu1_nn := (mem_support_LΔX d hu1).1
  have hu2_nn := (mem_support_LS_pow d m hu2).1
  rw [𝓆               ] at hv
  obtain ⟨σ, _, hσ⟩ := mem_support_sum hv
  rw [Units.smul_def] at hσ
  have hσ' : v ∈ (∏ l : Fin (d + 1), HmatCol d p 0 (LX d) (σ l) l).coeff.support := by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at hσ
    exact Finsupp.mem_support_iff.mpr fun h => hσ (by rw [h, smul_zero])
  obtain ⟨h, hh_mem, hh_sum⟩ := mem_support_finset_prod hσ'
  have hv_eval : v (σ 0) = 1 := by
    rw [← hh_sum, 𝓃               , 𝒴                    (0 : Fin (d + 1))]
    · have h0m := hh_mem 0 (𝒩               0)
      simp only [HmatCol] at h0m
      have heq := mem_support_single h0m
      rw [heq]; simp [Pi.single_eq_same]
    · intro l _ hl
      have hlm := hh_mem l (𝒩               l)
      simp only [HmatCol, if_neg hl] at hlm
      exact (mem_support_Hmat_entry d p (σ l) l hlm).1 (σ 0) (fun heq => hl (σ.injective heq).symm)
    · intro hnot; exact absurd (𝒩               0) hnot
  have hsum0 := congr_fun huv (σ 0)
  simp only [Pi.add_apply, Pi.zero_apply, hv_eval] at hsum0
  have h1 := (hu1_nn (σ 0)).1
  have h2 := hu2_nn (σ 0)
  omega

private lemma coeff_zero_base_zero (d : ℕ) :
    (LΔX d * LΔY d).coeff 0 = ((d + 1).factorial : ℤ) := by
  have hdet : ∀ (f : Fin (d + 1) → (Fin (d + 1) → ℤ)),
      (𝒦                  (fun i => AddMonoidAlgebra.single (f i) (1 : ℤ))).det =
        ∑ σ : Equiv.Perm (Fin (d + 1)),
          (Equiv.Perm.sign σ : ℤ) •
            AddMonoidAlgebra.single (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • f i) (1 : ℤ) := by
    intro f
    rw [𝓆               , ← Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin (d + 1))))]
    refine 𝒥                rfl fun σ _ => ?_
    have hprod : (∏ i : Fin (d + 1), 𝒦                 
        (fun k => AddMonoidAlgebra.single (f k) (1 : ℤ)) (σ⁻¹ i) i) =
        AddMonoidAlgebra.single (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • f i) 1 := by
      simp_rw [𝒻                       , single_one_pow]
      rw [prod_single_one]; congr 1
      rw [← Equiv.sum_comp σ (fun i => ((i : ℕ) : ℤ) • f (σ⁻¹ i))]
      refine 𝒥                rfl fun i _ => by simp
    have hinv : (Equiv.Perm.sign σ)⁻¹ = Equiv.Perm.sign σ := by
      rcases 𝓩                   (Equiv.Perm.sign σ) with h | h <;> simp [h]
    change Equiv.Perm.sign σ⁻¹ •
        (∏ i : Fin (d + 1), 𝒦                  (fun k => AddMonoidAlgebra.single (f k) (1 : ℤ)) (σ⁻¹ i) i) = _
    rw [hprod, map_inv, hinv, Units.smul_def]
  unfold LΔX LΔY LX LY
  rw [hdet, hdet, 𝓎             , coeff_zero_sum]
  have hinner : ∀ σ : Equiv.Perm (Fin (d + 1)),
      (((Equiv.Perm.sign σ : ℤ) • AddMonoidAlgebra.single (∑ i, ((σ i : ℕ) : ℤ) • Pi.single i (1 : ℤ)) (1 : ℤ)) *
        ∑ τ : Equiv.Perm (Fin (d + 1)),
          (Equiv.Perm.sign τ : ℤ) • AddMonoidAlgebra.single (∑ i, ((τ i : ℕ) : ℤ) • Pi.single i (-1 : ℤ)) (1 : ℤ)).coeff 0 = 1 := by
    intro σ
    rw [𝒯             , coeff_zero_sum, 𝒴                    σ]
    · rw [smul_mul_assoc, mul_smul_comm, AddMonoidAlgebra.single_mul_single, one_mul,
        AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        Finsupp.smul_apply, zsmul_eq_mul, zsmul_eq_mul]
      have h0 : (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • Pi.single i (1 : ℤ)) +
          (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • Pi.single i (-1 : ℤ)) = 0 := by
        ext j; simp [𝓃               , Pi.single_apply]
      rw [h0, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, mul_one]
      rcases 𝓩                   (Equiv.Perm.sign σ) with h | h <;> simp [h]
    · intro τ _ hne
      rw [smul_mul_assoc, mul_smul_comm, AddMonoidAlgebra.single_mul_single, one_mul,
        AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
        Finsupp.smul_apply, zsmul_eq_mul, zsmul_eq_mul, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]
      have hvec_ne : (∑ i : Fin (d + 1), ((σ i : ℕ) : ℤ) • Pi.single i (1 : ℤ)) +
          (∑ i : Fin (d + 1), ((τ i : ℕ) : ℤ) • Pi.single i (-1 : ℤ)) ≠ 0 := by
        intro hz
        apply hne
        ext j
        have hj := congr_fun hz j
        simp only [Pi.add_apply, Pi.zero_apply, 𝓃               ] at hj
        have hs1 : (∑ i : Fin (d + 1), (((σ i : ℕ) : ℤ) • Pi.single i (1 : ℤ) : Fin (d + 1) → ℤ) j) =
            ((σ j : ℕ) : ℤ) := by
          rw [𝒴                    j]
          · simp [Pi.single_eq_same]
          · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
          · intro h; exact absurd (𝒩               j) h
        have hs2 : (∑ i : Fin (d + 1), (((τ i : ℕ) : ℤ) • Pi.single i (-1 : ℤ) : Fin (d + 1) → ℤ) j) =
            -((τ j : ℕ) : ℤ) := by
          rw [𝒴                    j]
          · simp [Pi.single_eq_same]
          · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
          · intro h; exact absurd (𝒩               j) h
        rw [hs1, hs2] at hj
        omega
      rw [if_neg hvec_ne, mul_zero, mul_zero]
    · intro h; exact absurd (𝒩               σ) h
  simp_rw [hinner]
  rw [𝒹               , 𝒱               , 𝕃                , 𝒰               , nsmul_eq_mul, mul_one]

private lemma coeff_zero_base_ne_zero (d : ℕ) {p : Fin (d + 1) → ℕ} (hp : Monotone p) (hne : p ≠ 0) :
    (LΔX d * Hdet d p).coeff 0 = 0 := by
  classical
  have hlast : 1 ≤ p (Fin.last d) := by
    by_contra hlt
    push Not at hlt
    have hz : p (Fin.last d) = 0 := by omega
    apply hne; ext i
    exact 𝔴                      (hz ▸ hp (Fin.le_last i))
  by_contra hnz
  have h0 : (0 : Fin (d + 1) → ℤ) ∈ (LΔX d * Hdet d p).coeff.support := Finsupp.mem_support_iff.mpr hnz
  obtain ⟨u, hu, v, hv, huv⟩ := mem_support_mul_add h0
  have hu_le := (mem_support_LΔX d hu).1
  unfold Hdet at hv
  rw [𝓆               ] at hv
  obtain ⟨σ, _, hσ⟩ := mem_support_sum hv
  rw [Units.smul_def] at hσ
  have hσ' : v ∈ (∏ l : Fin (d + 1), Hmat d p (σ l) l).coeff.support := by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply] at hσ
    exact Finsupp.mem_support_iff.mpr fun h => hσ (by rw [h, smul_zero])
  obtain ⟨h, hh_mem, hh_sum⟩ := mem_support_finset_prod hσ'
  have hv_le : v (σ (Fin.last d)) ≤ -((d : ℤ) + 1) := by
    rw [← hh_sum, 𝓃               , 𝒴                    (Fin.last d)]
    · have hm := (mem_support_Hmat_entry d p (σ (Fin.last d)) (Fin.last d)
        (hh_mem (Fin.last d) (𝒩               _))).2 hlast
      simp only [Fin.val_last] at hm; omega
    · intro l _ hl
      exact (mem_support_Hmat_entry d p (σ l) l (hh_mem l (𝒩               l))).1
        (σ (Fin.last d)) (fun heq => hl (σ.injective heq).symm)
    · intro hnot; exact absurd (𝒩               _) hnot
  have hsum0 := congr_fun huv (σ (Fin.last d))
  simp only [Pi.add_apply, Pi.zero_apply] at hsum0
  have hu_bd := (hu_le (σ (Fin.last d))).2
  omega

private lemma coeff_zero_p0_succ (d m : ℕ) :
    (LΔX d * LS d ^ (m + 1) * Hdet d (fun _ => 0)).coeff 0 = 0 := by
  rw [Hdet_zero]
  by_contra hnz
  have h0 : (0 : Fin (d + 1) → ℤ) ∈ (LΔX d * LS d ^ (m + 1) * LΔY d).coeff.support :=
    Finsupp.mem_support_iff.mpr hnz
  obtain ⟨u, hu, v, hv, huv⟩ := mem_support_mul_add h0
  obtain ⟨u1, hu1, u2, hu2, rfl⟩ := mem_support_mul_add hu
  have h1 := (mem_support_LΔX d hu1).2
  have h2 := (mem_support_LS_pow d (m + 1) hu2).2
  have h3 := mem_support_LΔY d hv
  have htot : ∑ i : Fin (d + 1), (u1 + u2 + v) i = 0 := by rw [huv]; simp
  simp only [Pi.add_apply, 𝒶                     ] at htot
  omega

private lemma coeff_zero_LΔX_LΔY_deg_mismatch (d m : ℕ) (r : Fin (d + 1) → ℕ)
    (hne : m ≠ ∑ i : Fin (d + 1), r i) :
    (LΔX d * LS d ^ m * ((∏ i : Fin (d + 1), LY d i ^ r i) * LΔY d)).coeff 0 = 0 := by
  by_contra hnz
  have h0 : (0 : Fin (d + 1) → ℤ) ∈
      (LΔX d * LS d ^ m * ((∏ i : Fin (d + 1), LY d i ^ r i) * LΔY d)).coeff.support :=
    Finsupp.mem_support_iff.mpr hnz
  obtain ⟨u, hu, v, hv, huv⟩ := mem_support_mul_add h0
  obtain ⟨u1, hu1, u2, hu2, rfl⟩ := mem_support_mul_add hu
  obtain ⟨v1, hv1, v2, hv2, rfl⟩ := mem_support_mul_add hv
  have hprod : (∏ i : Fin (d + 1), LY d i ^ r i) =
      AddMonoidAlgebra.single (∑ i : Fin (d + 1), ((r i : ℕ) : ℤ) • Pi.single i (-1 : ℤ)) (1 : ℤ) := by
    simp_rw [LY, single_one_pow]; exact prod_single_one 𝒷           _
  rw [hprod] at hv1
  have hv1_eq := mem_support_single hv1; subst hv1_eq
  have hv1_sum : ∑ j : Fin (d + 1), (∑ i : Fin (d + 1), ((r i : ℕ) : ℤ) • Pi.single i (-1 : ℤ)) j =
      -((∑ i : Fin (d + 1), r i : ℕ) : ℤ) := by
    push_cast
    rw [← 𝓋                     ]
    refine 𝒥                rfl fun j _ => ?_
    rw [𝓃               , 𝒴                    j]
    · simp [Pi.single_eq_same]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi.symm]
    · intro h; exact absurd (𝒩               j) h
  have h1 := (mem_support_LΔX d hu1).2
  have h2 := (mem_support_LS_pow d m hu2).2
  have h3 := mem_support_LΔY d hv2
  have htot : ∑ i : Fin (d + 1),
      (u1 + u2 + ((∑ i : Fin (d + 1), ((r i : ℕ) : ℤ) • Pi.single i (-1 : ℤ)) + v2)) i = 0 := by
    rw [huv]; simp
  simp only [Pi.add_apply, 𝒶                     ] at htot
  rw [h1, h2, hv1_sum, h3] at htot
  exact hne (by omega)

private lemma sum_m_Hdet_const (d n : ℕ) (hn : 1 ≤ n) :
    (∑ m ∈ 𝒲            ((d + 1) * n + 1), (LΔX d * LS d ^ m * Hdet d (fun _ => n)).coeff 0) =
      (LΔX d * LΔY d * (LS d ^ (d + 1) * (∏ i : Fin (d + 1), (LS d + LX d i) ^ (n - 1)) *
        (∏ i : Fin (d + 1), LY d i) ^ n)).coeff 0 := by
  classical
  obtain ⟨n', rfl⟩ := 𝔟                             (by omega : n ≠ 0)
  have hprod_expand : ∀ z : LAlg d,
      (∏ i : Fin (d + 1), (z * LY d i) * (1 + z * LY d i) ^ n') =
        ∑ c ∈ 𝕏                (fun _ : Fin (d + 1) => 𝒲            (n' + 1)),
          (∏ i : Fin (d + 1), (n'.choose (c i) : ℤ)) •
            (z ^ (∑ i : Fin (d + 1), (c i + 1)) * ∏ i : Fin (d + 1), LY d i ^ (c i + 1)) := by
    intro z
    have hfac : ∀ i : Fin (d + 1),
        (z * LY d i) * (1 + z * LY d i) ^ n' =
          ∑ k ∈ 𝒲            (n' + 1),
            ((n'.choose k : ℤ) • (z ^ (k + 1) * LY d i ^ (k + 1))) := by
      intro i
      rw [add_comm 1 _, add_pow]
      simp only [one_pow, mul_one, 𝒯             ]
      refine 𝒥                rfl fun k _ => ?_
      rw [mul_pow, zsmul_eq_mul, Int.cast_natCast, pow_succ, pow_succ]
      ring
    simp_rw [hfac]
    rw [Ć                   ]
    refine 𝒥                rfl fun c _ => ?_
    simp only [zsmul_eq_mul, 𝒳                      , 𝓺                         , Int.cast_prod]
  have hlhs_exp : Hdet d (fun _ => n' + 1) =
      (∑ c ∈ 𝕏                (fun _ : Fin (d + 1) => 𝒲            (n' + 1)),
        (∏ i : Fin (d + 1), (n'.choose (c i) : ℤ)) •
          (∏ i : Fin (d + 1), LY d i ^ (c i + 1))) * LΔY d := by
    rw [Hdet_const]
    congr 1
    have h1 := hprod_expand 1
    simpa [gPoly] using h1
  have hrhs_eq : LΔX d * LΔY d * (LS d ^ (d + 1) * (∏ i : Fin (d + 1), (LS d + LX d i) ^ n') *
      (∏ i : Fin (d + 1), LY d i) ^ (n' + 1)) =
      LΔX d * LΔY d * (∏ i : Fin (d + 1), (LS d * LY d i) * (1 + LS d * LY d i) ^ n') := by
    congr 1
    have hpow : (∏ i : Fin (d + 1), LY d i) ^ (n' + 1) =
        (∏ i : Fin (d + 1), LY d i) * (∏ i : Fin (d + 1), LY d i ^ n') := by
      rw [pow_succ', 𝕛              ]
    have hS : LS d ^ (d + 1) = ∏ _i : Fin (d + 1), LS d := by
      rw [𝒿                , 𝒱               , 𝒰               ]
    rw [hpow, hS]
    have h1 : (∏ _i : Fin (d + 1), LS d) * (∏ i : Fin (d + 1), (LS d + LX d i) ^ n') *
        ((∏ i : Fin (d + 1), LY d i) * (∏ i : Fin (d + 1), LY d i ^ n')) =
        (∏ i : Fin (d + 1), (LS d * LY d i)) *
          (∏ i : Fin (d + 1), ((LS d + LX d i) * LY d i) ^ n') := by
      simp_rw [mul_pow, 𝒳                      ]; ring
    rw [h1, ← 𝒳                      ]
    refine 𝒵                 rfl fun i _ => ?_
    rw [add_mul, LX_mul_LY, add_comm (LS d * LY d i) 1]
  simp only [Nat.succ_sub_one]
  rw [hrhs_eq, hprod_expand (LS d), 𝒯             , coeff_zero_sum]
  simp_rw [hlhs_exp, 𝓎             , 𝒯             , coeff_zero_sum]
  rw [𝓨              ]
  refine 𝒥                rfl fun c hc => ?_
  have hc_le : ∀ i : Fin (d + 1), c i ≤ n' := fun i =>
    Nat.lt_succ_iff.mp (𝓾.mp                ((𝕽.mp                    hc) i))
  have hsum_le : ∑ i : Fin (d + 1), (c i + 1) ≤ (d + 1) * (n' + 1) := by
    calc
      ∑ i : Fin (d + 1), (c i + 1) ≤ ∑ _i : Fin (d + 1), (n' + 1) :=
        𝔒                 fun i _ => Nat.add_le_add_right (hc_le i) 1
      _ = (d + 1) * (n' + 1) := by simp
  rw [𝒴                    (∑ i : Fin (d + 1), (c i + 1))]
  · congr 1
    simp only [zsmul_eq_mul]; ring
  · intro m _ hne
    have hpull : LΔX d * LS d ^ m *
        (((∏ i : Fin (d + 1), (n'.choose (c i) : ℤ)) •
          ∏ i : Fin (d + 1), LY d i ^ (c i + 1)) * LΔY d) =
        (∏ i : Fin (d + 1), (n'.choose (c i) : ℤ)) •
          (LΔX d * LS d ^ m * ((∏ i : Fin (d + 1), LY d i ^ (c i + 1)) * LΔY d)) := by
      simp only [smul_mul_assoc, mul_smul_comm]
    rw [hpull, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      coeff_zero_LΔX_LΔY_deg_mismatch d m (fun i => c i + 1) hne, smul_zero]
  · intro hnot
    exact absurd (𝓾.mpr                (𝕠                 hsum_le)) hnot

/-! ### Part 4: Quotient Map `LAlg d →+* Alg d` and Path Counting Bridge -/

private def projHom (d : ℕ) : (Fin (d + 1) → ℤ) →+ (Fin d → ℤ) where
  toFun a := ∑ i : Fin (d + 1), a i • eVec d i
  map_zero' := by simp
  map_add' a b := by simp [add_smul, 𝒶                     ]

private noncomputable def liftToAlg (d : ℕ) : LAlg d →+* Alg d :=
  (AddMonoidAlgebra.lift ℤ (Alg d) (Fin (d + 1) → ℤ) {
    toFun := fun a => AddMonoidAlgebra.single (projHom d (Multiplicative.toAdd a)) (1 : ℂ)
    map_one' := by simp [AddMonoidAlgebra.one_def]
    map_mul' := fun a b => by
      change AddMonoidAlgebra.single (projHom d (Multiplicative.toAdd a + Multiplicative.toAdd b)) (1 : ℂ) = _
      rw [map_add, AddMonoidAlgebra.single_mul_single, one_mul]
  }).toRingHom

private lemma liftToAlg_single (d : ℕ) (a : Fin (d + 1) → ℤ) (c : ℤ) :
    liftToAlg d (AddMonoidAlgebra.single a c) =
      AddMonoidAlgebra.single (projHom d a) (c : ℂ) := by
  change (AddMonoidAlgebra.lift ℤ (Alg d) (Fin (d + 1) → ℤ) _) (AddMonoidAlgebra.single a c) = _
  rw [AddMonoidAlgebra.lift_apply]
  change (AddMonoidAlgebra.single a c).coeff.sum
      (fun g r => r • AddMonoidAlgebra.single (projHom d g) (1 : ℂ)) = _
  rw [AddMonoidAlgebra.coeff_single,
    Finsupp.sum_single_index (by simp only [zero_smul])]
  ext x
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply, zsmul_eq_mul]
  split_ifs <;> simp

private lemma liftToAlg_LX (d : ℕ) (i : Fin (d + 1)) :
    liftToAlg d (LX d i) = AddMonoidAlgebra.single (eVec d i) (1 : ℂ) := by
  rw [LX, liftToAlg_single, 𝕩           ]
  congr 1
  change ∑ j : Fin (d + 1), (Pi.single i (1 : ℤ) : Fin (d + 1) → ℤ) j • eVec d j = eVec d i
  rw [𝒴                    i]
  · simp [Pi.single_eq_same]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (𝒩               i) h

private lemma liftToAlg_LY (d : ℕ) (i : Fin (d + 1)) :
    liftToAlg d (LY d i) = AddMonoidAlgebra.single (-eVec d i) (1 : ℂ) := by
  rw [LY, liftToAlg_single, 𝕩           ]
  congr 1
  change ∑ j : Fin (d + 1), (Pi.single i (-1 : ℤ) : Fin (d + 1) → ℤ) j • eVec d j = -eVec d i
  rw [𝒴                    i]
  · simp [Pi.single_eq_same]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact absurd (𝒩               i) h

private lemma liftToAlg_coeff_zero_of_deg_zero (d : ℕ) (P : LAlg d)
    (hdeg : ∀ a ∈ P.coeff.support, ∑ i : Fin (d + 1), a i = 0) :
    (liftToAlg d P).coeff 0 = (P.coeff 0 : ℂ) := by
  classical
  have hdecomp : P = ∑ a ∈ P.coeff.support, AddMonoidAlgebra.single a (P.coeff a) := by
    ext a
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, 𝒴                    a]
    · simp [AddMonoidAlgebra.coeff_single]
    · intro b _ hba; simp [AddMonoidAlgebra.coeff_single, hba]
    · intro hnot
      rw [Finsupp.mem_support_iff, not_not] at hnot
      simp [hnot]
  conv_lhs => rw [hdecomp]
  rw [map_sum, coeff_zero_sum]
  simp_rw [liftToAlg_single, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases h0 : (0 : Fin (d + 1) → ℤ) ∈ P.coeff.support
  · rw [𝒴                    0]
    · simp [projHom]
    · intro a ha hne
      have hproj_ne : projHom d a ≠ 0 := by
        intro hz
        have hall := (sum_zsmul_eVec_eq_zero_iff d a (hdeg a ha)).mp hz
        exact hne (funext hall)
      rw [if_neg hproj_ne]
    · intro hnot; exact absurd h0 hnot
  · have hP0 : P.coeff 0 = 0 := Finsupp.notMem_support_iff.mp h0
    rw [hP0, Int.cast_zero]
    refine 𝓏                  fun a ha => ?_
    have hne : a ≠ 0 := fun h => h0 (h ▸ ha)
    have hproj_ne : projHom d a ≠ 0 := by
      intro hz
      have hall := (sum_zsmul_eVec_eq_zero_iff d a (hdeg a ha)).mp hz
      exact hne (funext hall)
    rw [if_neg hproj_ne]

private def GenStep (d : ℕ) (p q : Fin (d + 1) → ℕ) : Prop :=
  ∃ i, q i < p i ∧ ∀ j, j ≠ i → q j = p j

private def GenIsPath (d n : ℕ) (L : List (Fin (d + 1) → ℕ)) : Prop :=
  L.head? = some (fun _ => n) ∧ L.getLast? = some (fun _ => 0) ∧ L.IsChain (GenStep d) ∧
    ∀ p ∈ L, Monotone p

private def RevPath (d m : ℕ) (p : Fin (d + 1) → ℕ) (L : List (Fin (d + 1) → ℕ)) : Prop :=
  L.length = m + 1 ∧ L.head? = some (fun _ => 0) ∧ L.getLast? = some p ∧
    L.IsChain (fun a b => GenStep d b a) ∧ ∀ q ∈ L, Monotone q

private lemma revPath_zero_set (d : ℕ) (p : Fin (d + 1) → ℕ) :
    {L | RevPath d 0 p L} = if p = 0 then {[fun _ => 0]} else ∅ := by
  ext L
  simp only [𝓽                ]
  split_ifs with hp
  · subst hp
    simp only [Set.mem_singleton_iff]
    constructor
    · rintro ⟨hlen, hhead, _, _, _⟩
      cases L with
      | nil => simp at hlen
      | cons a t =>
        cases t with
        | nil => simp at hhead; subst hhead; rfl
        | cons _ _ => simp at hlen
    · rintro rfl
      refine ⟨rfl, rfl, rfl, 𝔮                      _, fun q hq => ?_⟩
      simp at hq; subst hq; exact monotone_const
  · simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨hlen, hhead, hlast, _, _⟩
    cases L with
    | nil => simp at hlen
    | cons a t =>
      cases t with
      | nil =>
        simp at hhead hlast
        exact hp (by rw [← hlast, hhead]; rfl)
      | cons _ _ => simp at hlen

private lemma revPath_succ_equiv (d m : ℕ) {p : Fin (d + 1) → ℕ} (hp : Monotone p) :
    {L | RevPath d (m + 1) p L} =
      ⋃ j : Fin (d + 1), ⋃ q ∈ 𝓓          (loVal d p j) (p j),
        (fun L' => L' ++ [p]) '' {L' | RevPath d m (𝒬               p j q) L'} := by
  ext L
  simp only [𝓽                , 𝔤             , 𝔨            , 𝔉             ]
  constructor
  · rintro ⟨hlen, hhead, hlast, hchain, hmono⟩
    have hne : L ≠ [] := by intro h; subst h; simp at hlen
    have hsplit : L = L.dropLast ++ [L.getLast hne] := (Į                            hne).symm
    have hlast_val : L.getLast hne = p := by
      rw [𝓶                             hne] at hlast
      exact 𝔑               hlast
    rw [hlast_val] at hsplit
    set L' := L.dropLast
    have hL'_len : L'.length = m + 1 := by
      have := congr_arg ĩ           hsplit
      simp only [Ĩ                 , ĥ                    ] at this
      omega
    have hL'_ne : L' ≠ [] := by intro h; rw [h] at hL'_len; simp at hL'_len
    have hhead' : L'.head? = some (fun _ => 0) := by
      rw [hsplit, 𝔢                           _ hL'_ne] at hhead
      exact hhead
    rw [hsplit] at hchain hmono
    have hchain_app := 𝕎.mp                   hchain
    have hchain' : L'.IsChain (fun a b => GenStep d b a) := hchain_app.1
    have hstep_last : GenStep d p (L'.getLast hL'_ne) := by
      have := hchain_app.2.2 (L'.getLast hL'_ne) (𝓶                             hL'_ne) p rfl
      exact this
    obtain ⟨j, hj_lt, hj_eq⟩ := hstep_last
    have hlast_eq : L'.getLast hL'_ne = 𝒬               p j (L'.getLast hL'_ne j) := by
      ext l
      by_cases hlj : l = j
      · subst hlj; simp
      · rw [𝓀                     hlj, hj_eq l hlj]
    have hmono' : ∀ r ∈ L', Monotone r := fun r hr => hmono r (ģ                    _ hr)
    have hmono_last : Monotone (L'.getLast hL'_ne) := hmono' _ (Ĭ                hL'_ne)
    have hlo : loVal d p j ≤ L'.getLast hL'_ne j := by
      unfold loVal
      split_ifs with hjpos
      · let j' : Fin (d + 1) := ⟨(j : ℕ) - 1, by omega⟩
        have hne_jj' : j' ≠ j := by intro h; have := congr_arg Fin.val h; dsimp [j'] at this; omega
        have hle : j' ≤ j := by change (j : ℕ) - 1 ≤ (j : ℕ); omega
        have h1 := hmono_last hle
        rw [hj_eq j' hne_jj'] at h1
        exact h1
      · exact 𝕰           _
    refine ⟨j, L'.getLast hL'_ne j, ⟨hlo, hj_lt⟩, L', ?_, hsplit.symm⟩
    refine ⟨hL'_len, hhead', ?_, hchain', hmono'⟩
    conv_lhs => rw [𝓶                             hL'_ne, hlast_eq]
  · rintro ⟨j, q, ⟨hlo, hlt⟩, L', ⟨hlen', hhead', hlast', hchain', hmono'⟩, rfl⟩
    have hL'_ne : L' ≠ [] := by intro h; rw [h] at hlen'; simp at hlen'
    refine ⟨by simp [hlen'], ?_, by simp, ?_, ?_⟩
    · rw [𝔢                           _ hL'_ne]; exact hhead'
    · rw [𝕎                  ]
      refine ⟨hchain', 𝔮                      _, fun x hx y hy => ?_⟩
      rw [hlast'] at hx; have hx_eq := 𝔑               hx; subst hx_eq
      simp at hy; subst hy
      exact ⟨j, by simpa using hlt, fun l hl => 𝓀                     hl q p⟩
    · intro r hr
      rcases Ĥ.mp               hr with hr' | hr'
      · exact hmono' r hr'
      · simp at hr'; subst hr'; exact hp

private lemma revPath_finite_and_ncard (d m : ℕ) :
    ∀ p : Fin (d + 1) → ℕ, Monotone p →
      ({L | RevPath d m p L}).Finite ∧
      ((d + 1).factorial : ℤ) * (𝓈         {L | RevPath d m p L} : ℤ) =
        (LΔX d * LS d ^ m * Hdet d p).coeff 0 := by
  induction m with
  | zero =>
    intro p hp
    rw [revPath_zero_set, pow_zero, mul_one]
    by_cases hp0 : p = 0
    · subst hp0
      rw [if_pos rfl]
      refine ⟨Set.finite_singleton _, ?_⟩
      rw [Set.ncard_singleton, 𝔳           , mul_one]
      change ((d + 1).factorial : ℤ) = (LΔX d * Hdet d (fun _ => 0)).coeff 0
      rw [Hdet_zero, coeff_zero_base_zero]
    · rw [if_neg hp0]
      refine ⟨Set.finite_empty, ?_⟩
      rw [Set.ncard_empty, Nat.cast_zero, mul_zero, coeff_zero_base_ne_zero d hp hp0]
  | succ m ih =>
    intro p hp
    have hmono_upd : ∀ (j : Fin (d + 1)) (q : ℕ),
        loVal d p j ≤ q → q < p j → Monotone (𝒬               p j q) := by
      intro j q hlo hlt a b hab
      by_cases ha : a = j
      · subst ha
        by_cases hb : b = a
        · subst hb; exact le_rfl
        · rw [𝓒                   , 𝓀                     hb]
          exact le_trans (le_of_lt hlt) (hp hab)
      · rw [𝓀                     ha]
        by_cases hb : b = j
        · subst hb
          rw [𝓒                   ]
          have hlt_ab : (a : ℕ) < (b : ℕ) := lt_of_le_of_ne hab (fun h => ha (Fin.ext h))
          have hb_pos : 0 < (b : ℕ) := by omega
          let b' : Fin (d + 1) := ⟨(b : ℕ) - 1, by omega⟩
          have hab' : a ≤ b' := by change (a : ℕ) ≤ (b : ℕ) - 1; omega
          have hlo' : p b' ≤ q := by simpa [loVal, hb_pos, b'] using hlo
          exact le_trans (hp hab') hlo'
        · rw [𝓀                     hb]; exact hp hab
    let S_pair : Finset (Fin (d + 1) × ℕ) :=
      𝒷.sigma           (fun j => 𝓓          (loVal d p j) (p j)) |>.map
        ⟨fun x => (x.1, x.2), fun a b h => by
          rcases a with ⟨a1, a2⟩; rcases b with ⟨b1, b2⟩
          simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl⟩
    let piece (x : Fin (d + 1) × ℕ) : Set (List (Fin (d + 1) → ℕ)) :=
      (fun L' => L' ++ [p]) '' {L' | RevPath d m (𝒬               p x.1 x.2) L'}
    have hunion : {L | RevPath d (m + 1) p L} = ⋃ x ∈ S_pair, piece x := by
      rw [revPath_succ_equiv d m hp]
      ext L
      simp only [𝔤             , S_pair, 𝓸             , 𝔗               , 𝒩              ,
        true_and, piece]
      constructor
      · rintro ⟨j, q, hq, hL⟩
        exact ⟨(j, q), ⟨⟨j, q⟩, hq, rfl⟩, hL⟩
      · rintro ⟨⟨j, q⟩, ⟨⟨j', q'⟩, hq', heq⟩, hL⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨j', q', hq', hL⟩
    have hfin_piece : ∀ x ∈ S_pair, (piece x).Finite := by
      intro x hx
      simp only [S_pair, 𝓸             , 𝔗               , 𝒩              , true_and,
        𝔉             ] at hx
      obtain ⟨⟨j, q⟩, ⟨hlo, hlt⟩, rfl⟩ := hx
      exact ((ih _ (hmono_upd j q hlo hlt)).1).image _
    have hdisj : (S_pair : Set (Fin (d + 1) × ℕ)).PairwiseDisjoint piece := by
      intro x hx y hy hxy
      simp only [𝓹             , S_pair, 𝓸             , 𝔗               , 𝒩              ,
        true_and, 𝔉             ] at hx hy
      obtain ⟨⟨jx, qx⟩, ⟨_, hltx⟩, rfl⟩ := hx
      obtain ⟨⟨jy, qy⟩, ⟨_, hlty⟩, rfl⟩ := hy
      dsimp only at hltx hlty
      simp only [𝕟                , piece, 𝔨            , 𝓽                ]
      rintro L ⟨L1, h1, rfl⟩ ⟨L2, h2, hL⟩
      have hL12 : L1 = L2 := (by simpa using hL : L2 = L1).symm
      subst hL12
      have hlast : 𝒬               p jx qx = 𝒬               p jy qy :=
        𝔑               (h1.2.2.1.symm.trans h2.2.2.1)
      by_cases hj : jx = jy
      · subst hj
        have hq := congr_fun hlast jx
        simp only [𝓒                   ] at hq
        exact hxy (Prod.ext rfl hq)
      · have hq := congr_fun hlast jx
        simp only [𝓒                   , 𝓀                     hj] at hq
        omega
    have hfin : ({L | RevPath d (m + 1) p L}).Finite := by
      rw [hunion]
      exact S_pair.finite_toSet.biUnion hfin_piece
    refine ⟨hfin, ?_⟩
    have hcard_piece : ∀ x : Fin (d + 1) × ℕ,
        𝓈         (piece x) = 𝓈         {L' | RevPath d m (𝒬               p x.1 x.2) L'} := by
      intro x
      exact 𝔡                            _ (fun a b h => by simpa using h)
    have hncard_union : ∀ (s : Finset (Fin (d + 1) × ℕ)),
        (∀ x ∈ s, (piece x).Finite) → (s : Set (Fin (d + 1) × ℕ)).PairwiseDisjoint piece →
        𝓈         (⋃ x ∈ s, piece x) = ∑ x ∈ s, 𝓈         (piece x) := by
      intro s
      induction s using 𝓘                   with
      | empty => intro _ _; simp
      | insert a t hat ihs =>
        intro hf hd
        have hbt : (⋃ x ∈ t, piece x).Finite := t.finite_toSet.biUnion fun x hx => hf x (𝓇                        hx)
        have hda : Disjoint (piece a) (⋃ x ∈ t, piece x) := by
          rw [Set.disjoint_iUnion₂_right]
          intro x hx
          exact hd (𝓹.mpr              (𝓴                      a t))
            (𝓹.mpr              (𝓇                        hx)) (fun h => hat (h ▸ hx))
        rw [𝔣                        , 𝕘                  hda (hf a (𝓴                      a t)) hbt,
          ihs (fun x hx => hf x (𝓇                        hx))
            (hd.subset (𝕐.mpr                 (𝔯                    a t))),
          𝓂                 hat]
    rw [hunion, hncard_union S_pair hfin_piece hdisj]
    simp_rw [hcard_piece]
    have hsum_sigma : (∑ x ∈ S_pair, 𝓈         {L' | RevPath d m (𝒬               p x.1 x.2) L'}) =
        ∑ j : Fin (d + 1), ∑ q ∈ 𝓓          (loVal d p j) (p j),
          𝓈         {L' | RevPath d m (𝒬               p j q) L'} := by
      dsimp only [S_pair]
      rw [Ā             , 𝖜               ]
      rfl
    rw [hsum_sigma, 𝔱           , 𝒯             ]
    have hinner : ∀ j : Fin (d + 1),
        ((d + 1).factorial : ℤ) * (∑ q ∈ 𝓓          (loVal d p j) (p j),
          (𝓈         {L' | RevPath d m (𝒬               p j q) L'} : ℤ)) =
        ∑ q ∈ 𝓓          (loVal d p j) (p j), (LΔX d * LS d ^ m * Hdet d (𝒬               p j q)).coeff 0 := by
      intro j
      rw [𝒯             ]
      refine 𝒥                rfl fun q hq => ?_
      rw [𝔉             ] at hq
      exact (ih _ (hmono_upd j q hq.1 hq.2)).2
    have hcast_inner : ∀ j : Fin (d + 1),
        ((d + 1).factorial : ℤ) *
          ((∑ q ∈ 𝓓          (loVal d p j) (p j),
              𝓈         {L' | RevPath d m (𝒬               p j q) L'} : ℕ) : ℤ) =
        ∑ q ∈ 𝓓          (loVal d p j) (p j), (LΔX d * LS d ^ m * Hdet d (𝒬               p j q)).coeff 0 := by
      intro j; rw [𝔱           ]; exact hinner j
    simp_rw [hcast_inner]
    have hpull : (∑ j : Fin (d + 1), ∑ q ∈ 𝓓          (loVal d p j) (p j),
        (LΔX d * LS d ^ m * Hdet d (𝒬               p j q)).coeff 0) =
        (LΔX d * LS d ^ m * (∑ j : Fin (d + 1), ∑ q ∈ 𝓓          (loVal d p j) (p j),
          Hdet d (𝒬               p j q))).coeff 0 := by
      rw [𝒯             , coeff_zero_sum]
      refine 𝒥                rfl fun j _ => ?_
      rw [𝒯             , coeff_zero_sum]
    rw [hpull, sum_Hdet_preds d hp, mul_sub, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    have hsub0 : (LΔX d * LS d ^ m *
        (if p 0 = 0 then (HmatCol d p 0 (LX d)).det else 0)).coeff 0 = 0 := by
      split_ifs
      · exact coeff_zero_col0_vanish d m p
      · simp
    rw [hsub0, sub_zero]
    congr 1; rw [pow_succ]; ring

private lemma genIsPath_ncard (d n : ℕ) (hn : 0 < n) :
    ((d + 1).factorial : ℤ) * (𝓈         {L | GenIsPath d n L} : ℤ) =
      (LΔX d * LΔY d * (LS d ^ (d + 1) * (∏ i : Fin (d + 1), (LS d + LX d i) ^ (n - 1)) *
        (∏ i : Fin (d + 1), LY d i) ^ n)).coeff 0 := by
  have hstep_sum_lt : ∀ a b : Fin (d + 1) → ℕ, GenStep d b a →
      (∑ i : Fin (d + 1), a i) < ∑ i : Fin (d + 1), b i := by
    rintro a b ⟨i, hlt, heq⟩
    refine ā                 (fun j _ => ?_) ⟨i, 𝒩               i, hlt⟩
    by_cases hji : j = i
    · subst hji; exact le_of_lt hlt
    · rw [heq j hji]
  have hchain_len : ∀ (L : List (Fin (d + 1) → ℕ)) (a b : Fin (d + 1) → ℕ),
      L.head? = some a → L.getLast? = some b → L.IsChain (fun x y => GenStep d y x) →
      L.length - 1 + ∑ i : Fin (d + 1), a i ≤ ∑ i : Fin (d + 1), b i := by
    intro L
    induction L with
    | nil => intro a b h; simp at h
    | cons x t ih =>
      intro a b hhead hlast hchain
      simp only [ī              , 𝔥                ] at hhead
      subst hhead
      cases t with
      | nil =>
        simp only [ĭ                      , 𝔥                ] at hlast
        subst hlast; simp
      | cons y rest =>
        rw [Ī                     ] at hchain
        have hstep := hstep_sum_lt x y hchain.1
        have hlast' : (y :: rest).getLast? = some b := by simpa using hlast
        have hih := ih y b rfl hlast' hchain.2
        simp only [ħ               , 𝓑                 ] at hih ⊢
        omega
  have hrev_bij : {L | GenIsPath d n L} =
      Ģ            '' (⋃ m ∈ 𝒲            ((d + 1) * n + 1),
        {L | RevPath d m (fun _ => n) L}) := by
    ext L
    simp only [𝓽                , 𝔨            , 𝔤             , 𝓾               ]
    constructor
    · rintro ⟨hhead, hlast, hchain, hmono⟩
      refine ⟨L.reverse, ?_, 𝕁                    L⟩
      have hne : L ≠ [] := by intro h; subst h; simp at hhead
      have hlen_pos : 1 ≤ L.length := Ħ.mpr                   hne
      have hhead_r : L.reverse.head? = some (fun _ => 0) := by
        rw [𝕓                 ]; exact hlast
      have hlast_r : L.reverse.getLast? = some (fun _ => n) := by
        rw [𝔷                    ]; exact hhead
      have hchain_r : L.reverse.IsChain (fun a b => GenStep d b a) :=
        𝕂.mpr                    hchain
      have hle := hchain_len L.reverse (fun _ => 0) (fun _ => n) hhead_r hlast_r hchain_r
      simp only [ă                    , add_zero, 𝒹               , 𝒱               ,
        𝒰               , smul_eq_mul, 𝕍                  ] at hle
      refine ⟨L.length - 1, 𝕠                 hle, ?_, hhead_r, hlast_r, hchain_r, ?_⟩
      · rw [𝕍                  , 𝔔                  hlen_pos]
      · intro q hq; exact hmono q (𝕡.mp                hq)
    · rintro ⟨L', ⟨m, _, hlen', hhead', hlast', hchain', hmono'⟩, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [𝕓                 ]; exact hlast'
      · rw [𝔷                    ]; exact hhead'
      · exact 𝕂.mpr                    (by simpa [𝕁                   ] using hchain')
      · intro q hq; exact hmono' q (𝕡.mp                hq)
  rw [hrev_bij, 𝔡                            _ ġ                     ]
  have hfin_m : ∀ m ∈ 𝒲            ((d + 1) * n + 1), ({L | RevPath d m (fun _ => n) L}).Finite :=
    fun m _ => (revPath_finite_and_ncard d m (fun _ => n) monotone_const).1
  have hdisj : ((𝒲            ((d + 1) * n + 1) : Set ℕ)).PairwiseDisjoint
      (fun m => {L | RevPath d m (fun _ => n) L}) := by
    intro m1 _ m2 _ hne
    change Disjoint _ _
    rw [𝕟                ]
    intro L h1 h2
    have hlen1 := h1.1; have hlen2 := h2.1
    omega
  have hncard_range : ∀ (s : Finset ℕ),
      (∀ m ∈ s, ({L | RevPath d m (fun _ => n) L}).Finite) →
      (s : Set ℕ).PairwiseDisjoint (fun m => {L | RevPath d m (fun _ => n) L}) →
      𝓈         (⋃ m ∈ s, {L | RevPath d m (fun _ => n) L}) =
        ∑ m ∈ s, 𝓈         {L | RevPath d m (fun _ => n) L} := by
    intro s
    induction s using 𝓘                   with
    | empty => intro _ _; simp
    | insert a t hat ihs =>
      intro hf hd
      have hbt : (⋃ m ∈ t, {L | RevPath d m (fun _ => n) L}).Finite :=
        t.finite_toSet.biUnion fun m hm => hf m (𝓇                        hm)
      have hda : Disjoint {L | RevPath d a (fun _ => n) L} (⋃ m ∈ t, {L | RevPath d m (fun _ => n) L}) := by
        rw [Set.disjoint_iUnion₂_right]
        intro m hm
        exact hd (𝓹.mpr              (𝓴                      a t))
          (𝓹.mpr              (𝓇                        hm)) (fun h => hat (h ▸ hm))
      rw [𝔣                        , 𝕘                  hda (hf a (𝓴                      a t)) hbt,
        ihs (fun m hm => hf m (𝓇                        hm))
          (hd.subset (𝕐.mpr                 (𝔯                    a t))),
        𝓂                 hat]
  rw [hncard_range _ hfin_m hdisj, 𝔱           , 𝒯             ]
  have hterm : ∀ m ∈ 𝒲            ((d + 1) * n + 1),
      ((d + 1).factorial : ℤ) * (𝓈         {L | RevPath d m (fun _ => n) L} : ℤ) =
        (LΔX d * LS d ^ m * Hdet d (fun _ => n)).coeff 0 :=
    fun m _ => (revPath_finite_and_ncard d m (fun _ => n) monotone_const).2
  rw [𝒥                rfl hterm]
  exact sum_m_Hdet_const d n hn

private lemma paths_coeff_generic (d n : ℕ) (hn : 0 < n) :
    let U : Fin (d + 1) → Alg d := Fin.cases 1 (fun i => AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) 1)
    let V : Fin (d + 1) → Alg d := Fin.cases 1 (fun i => AddMonoidAlgebra.single (Pi.single i (-1 : ℤ)) 1)
    let D (v : Fin (d + 1) → Alg d) : Alg d := ∏ i, ∏ j, if i < j then v i - v j else 1
    let W : Alg d := D U * D V
    let S : Alg d := ∑ i, U i
    let T : Alg d := ∏ i, V i
    let B : Alg d := ((((d + 1 : ℕ) : ℂ)⁻¹) • S) ^ (d + 1) * T
    let Q : Alg d := (∏ i, ((((d + 2 : ℕ) : ℂ)⁻¹) • (S + U i))) * T
    (𝓈         {L | GenIsPath d n L} : ℝ) =
      ((d + 1 : ℕ) : ℝ) ^ (d + 1) * ((d + 2 : ℕ) : ℝ) ^ ((d + 1) * (n - 1)) *
        ((W * (B * Q ^ (n - 1))).coeff 0).re / ((𝒽             (d + 1) : ℝ)) := by
  intro U V D W S T B Q
  let P : LAlg d := LΔX d * LΔY d * (LS d ^ (d + 1) * (∏ i : Fin (d + 1), (LS d + LX d i) ^ (n - 1)) *
    (∏ i : Fin (d + 1), LY d i) ^ n)
  have hP_deg0 : ∀ a ∈ P.coeff.support, ∑ i : Fin (d + 1), a i = 0 := by
    have hsum_single : ∀ i : Fin (d + 1), ∀ v : ℤ,
        ∑ j : Fin (d + 1), (Pi.single i v : Fin (d + 1) → ℤ) j = v := by
      intro i v
      rw [𝒴                    i]
      · simp [Pi.single_eq_same]
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (𝒩               i) h
    have hLS_add_LX : ∀ (i : Fin (d + 1)) (k : ℕ) (a : Fin (d + 1) → ℤ),
        a ∈ ((LS d + LX d i) ^ k).coeff.support → ∑ j : Fin (d + 1), a j = (k : ℤ) := by
      intro i k
      induction k with
      | zero =>
        intro a ha; rw [pow_zero, AddMonoidAlgebra.one_def] at ha
        have h0 := mem_support_single ha; subst h0; simp
      | succ k ih =>
        intro a ha; rw [pow_succ] at ha
        obtain ⟨x, hx, y, hy, rfl⟩ := mem_support_mul_add ha
        have hx_sum := ih x hx
        have hy_sum : ∑ j : Fin (d + 1), y j = 1 := by
          rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hy
          by_cases h1 : (LS d).coeff y ≠ 0
          · obtain ⟨l, _, hl⟩ := mem_support_sum (Finsupp.mem_support_iff.mpr h1)
            have heq := mem_support_single hl; subst heq; exact hsum_single l 1
          · push Not at h1; rw [h1, zero_add] at hy
            have heq := mem_support_single (Finsupp.mem_support_iff.mpr hy); subst heq
            exact hsum_single i 1
        simp only [Pi.add_apply]
        rw [𝒶                     , hx_sum, hy_sum]; push_cast; ring
    have hprod_Q : ∀ a ∈ (∏ i : Fin (d + 1), (LS d + LX d i) ^ (n - 1)).coeff.support,
        ∑ j : Fin (d + 1), a j = ((d + 1 : ℕ) : ℤ) * ((n - 1 : ℕ) : ℤ) := by
      intro a ha
      obtain ⟨h, hh_mem, hh_sum⟩ := mem_support_finset_prod ha
      rw [← hh_sum]
      simp_rw [𝓃               ]
      rw [𝓨              ]
      have hinner : ∀ i : Fin (d + 1), ∑ j : Fin (d + 1), h i j = ((n - 1 : ℕ) : ℤ) :=
        fun i => hLS_add_LX i (n - 1) (h i) (hh_mem i (𝒩               i))
      simp_rw [hinner, 𝒹               , 𝒱               , 𝒰               , nsmul_eq_mul]
    have hprod_Y : (∏ i : Fin (d + 1), LY d i) ^ n =
        AddMonoidAlgebra.single (∑ i : Fin (d + 1), (n : ℤ) • Pi.single i (-1 : ℤ)) (1 : ℤ) := by
      simp_rw [LY]
      rw [prod_single_one, single_one_pow]
      congr 1; rw [𝔀              ]
    intro a ha
    dsimp only [P] at ha
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_support_mul_add ha
    obtain ⟨u1, hu1, u2, hu2, rfl⟩ := mem_support_mul_add hu
    obtain ⟨v1, hv1, v2, hv2, rfl⟩ := mem_support_mul_add hv
    obtain ⟨v1a, hv1a, v1b, hv1b, rfl⟩ := mem_support_mul_add hv1
    have h1 := (mem_support_LΔX d hu1).2
    have h2 := mem_support_LΔY d hu2
    have h3 := (mem_support_LS_pow d (d + 1) hv1a).2
    have h4 := hprod_Q v1b hv1b
    rw [hprod_Y] at hv2
    have hv2_eq := mem_support_single hv2; subst hv2_eq
    have h5 : ∑ j : Fin (d + 1), (∑ i : Fin (d + 1), (n : ℤ) • Pi.single i (-1 : ℤ)) j =
        -((d + 1 : ℕ) : ℤ) * (n : ℤ) := by
      simp_rw [𝓃               ]
      rw [𝓨              ]
      have hinner : ∀ i : Fin (d + 1),
          ∑ j : Fin (d + 1), ((n : ℤ) • Pi.single i (-1 : ℤ) : Fin (d + 1) → ℤ) j = -(n : ℤ) := by
        intro i
        rw [𝒴                    i]
        · simp [Pi.single_eq_same]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (𝒩               i) h
      simp_rw [hinner, 𝒹               , 𝒱               , 𝒰               , nsmul_eq_mul]
      ring
    simp only [Pi.add_apply, 𝒶                     ]
    rw [h1, h2, h3, h4, h5]
    have hsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    rw [hsub]; ring
  have hlift_P : liftToAlg d P =
      ((d + 1 : ℕ) : ℂ) ^ (d + 1) • (((d + 2 : ℕ) : ℂ) ^ ((d + 1) * (n - 1)) •
        (W * (B * Q ^ (n - 1)))) := by
    have hU_eq : U = fun i => AddMonoidAlgebra.single (eVec d i) 1 := by
      funext i; refine Fin.cases ?_ (fun _ => rfl) i
      simp [U, eVec, AddMonoidAlgebra.one_def]
    have hV_eq : V = fun i => AddMonoidAlgebra.single (-eVec d i) 1 := by
      funext i; refine Fin.cases ?_ ?_ i
      · simp [V, eVec, AddMonoidAlgebra.one_def]
      · intro j; simp [V, eVec, Pi.single_neg]
    have hW_eq : W = (𝒦                  U).det * (𝒦                  V).det :=
      prod_lt_mul_prod_lt_eq_det_mul_det U V
    have hlift_ΔX : liftToAlg d (LΔX d) = (𝒦                  U).det := by
      unfold LΔX
      rw [RingHom.map_det]
      congr 1; ext i j
      simp [𝒻                       , liftToAlg_LX, hU_eq]
    have hlift_ΔY : liftToAlg d (LΔY d) = (𝒦                  V).det := by
      unfold LΔY
      rw [RingHom.map_det]
      congr 1; ext i j
      simp [𝒻                       , liftToAlg_LY, hV_eq]
    have hlift_S : liftToAlg d (LS d) = S := by
      unfold LS; rw [map_sum]; dsimp [S]; rw [hU_eq]
      exact 𝒥                rfl fun i _ => liftToAlg_LX d i
    have hlift_T : liftToAlg d (∏ i : Fin (d + 1), LY d i) = T := by
      rw [map_prod]; dsimp [T]; rw [hV_eq]
      exact 𝒵                 rfl fun i _ => liftToAlg_LY d i
    have hB_eq : B = (((d + 1 : ℕ) : ℂ)⁻¹ ^ (d + 1)) • (S ^ (d + 1) * T) := by
      dsimp [B]; rw [smul_pow, smul_mul_assoc]
    have hQ_eq : Q = (((d + 2 : ℕ) : ℂ)⁻¹ ^ (d + 1)) • ((∏ i : Fin (d + 1), (S + U i)) * T) := by
      dsimp [Q]
      have hprod_smul : ∀ (s : Finset (Fin (d + 1))) (c : ℂ) (f : Fin (d + 1) → Alg d),
          (∏ i ∈ s, c • f i) = c ^ s.card • ∏ i ∈ s, f i := by
        intro s c f
        induction s using 𝓘                   with
        | empty => simp
        | insert a t hat ih =>
          rw [𝓭                  hat, ih, smul_mul_assoc, mul_smul_comm, smul_smul,
            đ                            hat, pow_succ', 𝓭                  hat]
      rw [hprod_smul, 𝒱               , 𝒰               , smul_mul_assoc]
    have hBQ : B * Q ^ (n - 1) =
        (((d + 1 : ℕ) : ℂ)⁻¹ ^ (d + 1)) • ((((d + 2 : ℕ) : ℂ)⁻¹ ^ ((d + 1) * (n - 1))) •
          (S ^ (d + 1) * (∏ i : Fin (d + 1), (S + U i) ^ (n - 1)) * T ^ n)) := by
      rw [hB_eq, hQ_eq, smul_pow, ← pow_mul, mul_pow, 𝕛              , smul_mul_assoc,
        mul_smul_comm]
      congr 2
      have hTn : T * T ^ (n - 1) = T ^ n := by rw [← pow_succ', 𝔔                  hn]
      rw [mul_assoc, ← mul_assoc T, mul_comm T ((∏ i : Fin (d + 1), (S + U i)) ^ (n - 1)),
        mul_assoc, hTn, ← mul_assoc]
    have hd1_ne : ((d + 1 : ℕ) : ℂ) ≠ 0 := 𝒸.mpr                (𝒾                d)
    have hd2_ne : ((d + 2 : ℕ) : ℂ) ≠ 0 := 𝒸.mpr                (𝒾                (d + 1))
    rw [hBQ, mul_smul_comm, mul_smul_comm, smul_smul, smul_smul, smul_smul]
    have hcancel : ((d + 1 : ℕ) : ℂ) ^ (d + 1) * ((d + 2 : ℕ) : ℂ) ^ ((d + 1) * (n - 1)) *
        ((d + 1 : ℕ) : ℂ)⁻¹ ^ (d + 1) * ((d + 2 : ℕ) : ℂ)⁻¹ ^ ((d + 1) * (n - 1)) = 1 := by
      have h1 : ((d + 1 : ℕ) : ℂ) ^ (d + 1) * ((d + 1 : ℕ) : ℂ)⁻¹ ^ (d + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hd1_ne, one_pow]
      have h2 : ((d + 2 : ℕ) : ℂ) ^ ((d + 1) * (n - 1)) *
          ((d + 2 : ℕ) : ℂ)⁻¹ ^ ((d + 1) * (n - 1)) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hd2_ne, one_pow]
      calc
        _ = (((d + 1 : ℕ) : ℂ) ^ (d + 1) * ((d + 1 : ℕ) : ℂ)⁻¹ ^ (d + 1)) *
              (((d + 2 : ℕ) : ℂ) ^ ((d + 1) * (n - 1)) * ((d + 2 : ℕ) : ℂ)⁻¹ ^ ((d + 1) * (n - 1))) := by ring
        _ = 1 := by rw [h1, h2, mul_one]
    rw [hcancel, one_smul, hW_eq]
    dsimp only [P]
    simp only [map_mul, map_pow, map_prod, map_add, hlift_ΔX, hlift_ΔY, hlift_S, hlift_T]
    congr 3
    refine 𝒵                 rfl fun i _ => ?_
    rw [liftToAlg_LX, hU_eq]
  have hcoeff := liftToAlg_coeff_zero_of_deg_zero d P hP_deg0
  rw [hlift_P, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul] at hcoeff
  have hncard := genIsPath_ncard d n hn
  change ((d + 1).factorial : ℤ) * (𝓈         {L | GenIsPath d n L} : ℤ) = P.coeff 0 at hncard
  have hre := congr_arg 𝕥          hcoeff
  rw [𝖎                 , ← hncard] at hre
  have hlhs_re : (((d + 1 : ℕ) : ℂ) ^ (d + 1) * (((d + 2 : ℕ) : ℂ) ^ ((d + 1) * (n - 1)) *
      (W * (B * Q ^ (n - 1))).coeff 0)).re =
      ((d + 1 : ℕ) : ℝ) ^ (d + 1) * ((d + 2 : ℕ) : ℝ) ^ ((d + 1) * (n - 1)) *
        ((W * (B * Q ^ (n - 1))).coeff 0).re := by
    have hc : (((d + 1 : ℕ) : ℂ) ^ (d + 1) * ((d + 2 : ℕ) : ℂ) ^ ((d + 1) * (n - 1))) =
        ((((d + 1 : ℕ) : ℝ) ^ (d + 1) * ((d + 2 : ℕ) : ℝ) ^ ((d + 1) * (n - 1)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [← mul_assoc, hc, 𝔧                    ]
  rw [hlhs_re] at hre
  have hkf_ne : (𝒽             (d + 1) : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hkf_ne, mul_comm, hre]
  push_cast; rfl

private theorem H1_generic (d : ℕ) :
    let angle (x : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cases 0 x
    let z (x : Fin d → ℝ) (i : Fin (d + 1)) : ℂ := 𝒞           (Complex.I * angle x i)
    let S (x : Fin d → ℝ) := ∑ i, z x i
    let Z (x : Fin d → ℝ) := ∏ i, z x i
    let B (x : Fin d → ℝ) := (S x / ((d + 1 : ℕ) : ℂ)) ^ (d + 1) / Z x
    let Q (x : Fin d → ℝ) := (∏ i, (S x + z x i) / ((d + 2 : ℕ) : ℂ)) / Z x
    let W (x : Fin d → ℝ) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i - z x j‖
    let I (n : ℕ) (b : Bool) : ℝ :=
      (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
        W x * (B x * (if b then Q x else B x) ^ (n - 1)).re) /
        ((𝒽             (d + 1) : ℝ) * (2 * Real.pi) ^ d)
    ∀ n : ℕ, 0 < n →
      (𝓈         {L | GenIsPath d n L} : ℝ) =
        ((d + 1 : ℕ) : ℝ) ^ (d + 1) * ((d + 2 : ℕ) : ℝ) ^ ((d + 1) * (n - 1)) * I n true ∧
      ((((d + 1) * n).factorial : ℝ) * (∏ j ∈ range (d + 1), (j.factorial : ℝ)) /
        ∏ j ∈ range (d + 1), ((n + j).factorial : ℝ)) =
        ((d + 1 : ℕ) : ℝ) ^ ((d + 1) * n) * I n false := by
  classical
  intro angle z s t b q w I n hn
  let U : Fin (d + 1) → Alg d := Fin.cases 1 (fun i => AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) 1)
  let V : Fin (d + 1) → Alg d := Fin.cases 1 (fun i => AddMonoidAlgebra.single (Pi.single i (-1 : ℤ)) 1)
  let D (v : Fin (d + 1) → Alg d) := ∏ i, ∏ j, if i < j then v i - v j else 1
  let W := D U * D V
  let S := ∑ i, U i
  let T := ∏ i, V i
  let B := ((((d + 1 : ℕ) : ℂ)⁻¹) • S) ^ (d + 1) * T
  let Q := (∏ i, ((((d + 2 : ℕ) : ℂ)⁻¹) • (S + U i))) * T
  obtain ⟨E, hpos, hneg, hint⟩ := exists_chart_h1 d
  have hu (x) (i : Fin (d + 1)) : E x (U i) = z x i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [U, z, angle]
    · simpa [U, z, angle] using hpos x j
  have hv (x) (i : Fin (d + 1)) : E x (V i) = star (z x i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [V, z, angle]
    · simpa [V, z, angle] using hneg x j
  have invz (x i) : star (z x i) = (z x i)⁻¹ := by
    simp [z, ← 𝕒               , ← 𝖑              ]
  have hs (x) : E x S = s x := by simp [S, s, hu]
  have ht (x) : E x T = (t x)⁻¹ := by simp [T, t, hv, invz]
  have hb (x) : E x B = b x := by simp [B, b, map_smul, hs, ht, div_eq_mul_inv, mul_comm]
  have hq (x) : E x Q = q x := by simp [Q, q, map_smul, hs, ht, hu, div_eq_mul_inv, mul_comm, mul_add]
  have hw (x) : E x W = (w x : ℂ) := by
    let u : ℂ := ∏ i, ∏ j, if i < j then z x i - z x j else 1
    have hw' : w x = ‖u‖ ^ 2 := orderedWeight_h1 (z x)
    have hdu : E x (D U) = u := by simp [D, u, apply_ite, hu]
    have hdv : E x (D V) = star u := by simp [D, u, apply_ite, hv, map_prod, star_prod, star_sub]
    rw [show W = D U * D V from rfl, map_mul, hdu, hdv, hw']
    change u * (starRingEnd ℂ) u = _
    rw [𝖍               , 𝕕              ]
  have area : (2 * Real.pi) ^ d ≠ 0 := by positivity
  have bridge (P : Alg d) (f : (Fin d → ℝ) → ℂ) (hp : ∀ x, E x P = f x) :
      (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi}, w x * (b x * (f x) ^ (n - 1)).re) =
        ((W * (B * P ^ (n - 1))).coeff 0).re * (2 * Real.pi) ^ d := by
    convert hint (W * (B * P ^ (n - 1))) using 1
    simp [map_mul, map_pow, hw, hb, hp]
  have hc := paths_coeff_generic d n hn
  have hh := hook_coeff_generic d n hn
  have hdiv : ∀ c y : ℝ, c * (y * (2 * Real.pi) ^ d / ((𝒽             (d + 1) : ℝ) * (2 * Real.pi) ^ d)) =
      c * y / (𝒽             (d + 1) : ℝ) := fun c y => by field_simp [area]
  constructor
  · change _ = ((d + 1 : ℕ) : ℝ) ^ (d + 1) * ((d + 2 : ℕ) : ℝ) ^ ((d + 1) * (n - 1)) *
      ((∫ x in _, w x * (b x * (q x) ^ (n - 1)).re) / ((𝒽             (d + 1) : ℝ) * (2 * Real.pi) ^ d))
    rw [bridge Q q hq, hdiv, hc]
  · change _ = ((d + 1 : ℕ) : ℝ) ^ ((d + 1) * n) *
      ((∫ x in _, w x * (b x * (b x) ^ (n - 1)).re) / ((𝒽             (d + 1) : ℝ) * (2 * Real.pi) ^ d))
    rw [bridge B b hb, hdiv, hh]

end GenericWeylH1

theorem oeis_a227597_case1Proof : OMA.R_oeis_a227597_R1.H1 := by
  intro n hn
  have h := H1_generic 5 n hn
  have hset : {L : List (Fin 6 → ℕ) | OMA.S_oeis_a227597.IsPath n L} =
      {L : List (Fin 6 → ℕ) | GenIsPath 5 n L} := by
    ext L
    exact Iff.rfl
  have ha : OMA.S_oeis_a227597.a n = 𝓈         {L | GenIsPath 5 n L} := by
    rw [OMA.S_oeis_a227597.a, hset]
  dsimp only [OMA.R_oeis_a227597_R1.H1]
  rw [ha]
  simpa using h

end OMACombCase1


namespace OMACombCase2


open Filter Finset MeasureTheory Set
open scoped Topology Pointwise

section GenericGaussian

private def ang (d : ℕ) (x : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cases 0 x

private noncomputable def zz (d : ℕ) (x : Fin d → ℝ) (i : Fin (d + 1)) : ℂ :=
  𝒞           (Complex.I * (ang d x i : ℂ))

private noncomputable def SS (d : ℕ) (x : Fin d → ℝ) : ℂ := ∑ i, zz d x i

private noncomputable def ZZ (d : ℕ) (x : Fin d → ℝ) : ℂ := ∏ i, zz d x i

private noncomputable def BB (d : ℕ) (x : Fin d → ℝ) : ℂ :=
  (SS d x / ((d + 1 : ℕ) : ℂ)) ^ (d + 1) / ZZ d x

private noncomputable def QQ (d : ℕ) (x : Fin d → ℝ) : ℂ :=
  (∏ i, (SS d x + zz d x i) / ((d + 2 : ℕ) : ℂ)) / ZZ d x

private noncomputable def WW (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ univ.erase i, ‖zz d x i - zz d x j‖

private noncomputable def W0 (d : ℕ) (u : Fin d → ℝ) : ℝ :=
  ∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, |ang d u i - ang d u j|

private noncomputable def mu (d : ℕ) (u : Fin d → ℝ) : ℝ :=
  (∑ i : Fin (d + 1), ang d u i) / ((d + 1 : ℕ) : ℝ)

private noncomputable def yy (d : ℕ) (u : Fin d → ℝ) (i : Fin (d + 1)) : ℝ :=
  ang d u i - mu d u

private noncomputable def VV (d : ℕ) (u : Fin d → ℝ) : ℝ :=
  (∑ i : Fin (d + 1), (yy d u i) ^ 2) / ((d + 1 : ℕ) : ℝ)

private lemma ang_smul (d : ℕ) (c : ℝ) (u : Fin d → ℝ) (i : Fin (d + 1)) :
    ang d (c • u) i = c * ang d u i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [ang]
  · simp [ang]

private lemma mu_smul (d : ℕ) (c : ℝ) (u : Fin d → ℝ) :
    mu d (c • u) = c * mu d u := by
  unfold mu
  simp_rw [ang_smul, ← 𝒯             , mul_div_assoc]

private lemma yy_smul (d : ℕ) (c : ℝ) (u : Fin d → ℝ) (i : Fin (d + 1)) :
    yy d (c • u) i = c * yy d u i := by
  unfold yy
  rw [ang_smul, mu_smul, mul_sub]

private lemma sum_yy (d : ℕ) (u : Fin d → ℝ) :
    ∑ i : Fin (d + 1), yy d u i = 0 := by
  unfold yy mu
  rw [𝓳                     , 𝒹               , 𝒱               , 𝒰               , nsmul_eq_mul]
  have hd : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hd]
  ring

private lemma VV_smul (d : ℕ) (c : ℝ) (u : Fin d → ℝ) :
    VV d (c • u) = c ^ 2 * VV d u := by
  unfold VV
  simp_rw [yy_smul, mul_pow, ← 𝒯             , mul_div_assoc]

private lemma VV_nonneg (d : ℕ) (u : Fin d → ℝ) : 0 ≤ VV d u := by
  unfold VV
  exact div_nonneg (𝓲                 fun _ _ => sq_nonneg _) (by positivity)

private lemma W0_nonneg (d : ℕ) (u : Fin d → ℝ) : 0 ≤ W0 d u := by
  unfold W0
  exact 𝓛                  fun _ _ => 𝓛                  fun _ _ => abs_nonneg _

private lemma W0_smul (d : ℕ) (c : ℝ) (u : Fin d → ℝ) :
    W0 d (c • u) = |c| ^ ((d + 1) * d) * W0 d u := by
  unfold W0
  have hterm : ∀ i : Fin (d + 1), ∀ j ∈ univ.erase i,
      |ang d (c • u) i - ang d (c • u) j| = |c| * |ang d u i - ang d u j| := by
    intro i j _
    rw [ang_smul, ang_smul, ← mul_sub, abs_mul]
  calc
    ∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, |ang d (c • u) i - ang d (c • u) j|
      = ∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, (|c| * |ang d u i - ang d u j|) := by
          refine 𝒵                 rfl fun i _ => 𝒵                 rfl fun j hj => hterm i j hj
    _ = ∏ i : Fin (d + 1), (|c| ^ d * ∏ j ∈ univ.erase i, |ang d u i - ang d u j|) := by
          refine 𝒵                 rfl fun i _ => ?_
          rw [𝒳                      , 𝒿                , 𝓧                        (mem_univ i),
            𝒱               , 𝒰               , 𝓑                 ]
    _ = |c| ^ ((d + 1) * d) * W0 d u := by
          rw [𝒳                      , 𝒿                , 𝒱               , 𝒰               ,
            ← pow_mul, mul_comm d (d + 1)]
          rfl

private lemma norm_exp_I_sub_exp_I (a b : ℝ) :
    ‖𝒞           (Complex.I * (a : ℂ)) - 𝒞           (Complex.I * (b : ℂ))‖ =
      2 * |𝓅        ((a - b) / 2)| := by
  have h1 : 𝒞           (Complex.I * (a : ℂ)) - 𝒞           (Complex.I * (b : ℂ)) =
      𝒞           (Complex.I * (((a + b) / 2 : ℝ) : ℂ)) *
        (𝒞           (Complex.I * (((a - b) / 2 : ℝ) : ℂ)) -
          𝒞           (-(Complex.I * (((a - b) / 2 : ℝ) : ℂ)))) := by
    rw [mul_sub, ← 𝓦              , ← 𝓦              ]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  have h2 : ∀ t : ℝ,
      𝒞           (Complex.I * (t : ℂ)) - 𝒞           (-(Complex.I * (t : ℂ))) =
        2 * Complex.I * (𝓅        t : ℂ) := by
    intro t
    have he1 : 𝒞           (Complex.I * (t : ℂ)) =
        (𝓐        t : ℂ) + (𝓅        t : ℂ) * Complex.I := by
      rw [mul_comm, 𝓯                ]; simp [𝓬                 , 𝓫                 ]
    have he2 : 𝒞           (-(Complex.I * (t : ℂ))) =
        (𝓐        t : ℂ) - (𝓅        t : ℂ) * Complex.I := by
      rw [show -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        𝓯                ]
      simp [𝓬                 , 𝓫                 , sub_eq_add_neg]
    rw [he1, he2]; ring
  rw [h1, h2, norm_mul, mul_comm Complex.I _, 𝔘                            , one_mul,
    norm_mul, norm_mul, 𝖈                 , 𝖉             , mul_one, 𝖇                ,
    𝔙               ]

private lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖𝒞           (Complex.I * (a : ℂ)) - 𝒞           (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  rw [norm_exp_I_sub_exp_I]
  have h := @Ġ                   ((a - b) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

private lemma WW_nonneg (d : ℕ) (x : Fin d → ℝ) : 0 ≤ WW d x := by
  unfold WW
  exact 𝓛                  fun _ _ => 𝓛                  fun _ _ => norm_nonneg _

private lemma WW_le_W0 (d : ℕ) (x : Fin d → ℝ) : WW d x ≤ W0 d x := by
  unfold WW W0
  refine 𝓥                   (fun _ _ => 𝓛                  fun _ _ => norm_nonneg _) fun i _ => ?_
  refine 𝓥                   (fun _ _ => norm_nonneg _) fun j _ => ?_
  exact norm_exp_I_sub_le (ang d x i) (ang d x j)

private lemma norm_zz (d : ℕ) (x : Fin d → ℝ) (i : Fin (d + 1)) : ‖zz d x i‖ = 1 := by
  unfold zz
  rw [mul_comm, 𝔘                            ]

private lemma norm_ZZ (d : ℕ) (x : Fin d → ℝ) : ‖ZZ d x‖ = 1 := by
  unfold ZZ
  rw [norm_prod]
  simp [norm_zz]

private lemma norm_SS_le (d : ℕ) (x : Fin d → ℝ) : ‖SS d x‖ ≤ ((d + 1 : ℕ) : ℝ) := by
  unfold SS
  calc
    ‖∑ i : Fin (d + 1), zz d x i‖ ≤ ∑ i : Fin (d + 1), ‖zz d x i‖ := norm_sum_le _ _
    _ = ((d + 1 : ℕ) : ℝ) := by simp [norm_zz]

private lemma norm_BB_le_one (d : ℕ) (x : Fin d → ℝ) : ‖BB d x‖ ≤ 1 := by
  unfold BB
  rw [norm_div, norm_ZZ, div_one, norm_pow, norm_div, 𝔅                   ]
  have h : ‖SS d x‖ / ((d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact norm_SS_le d x
  exact pow_le_one₀ (div_nonneg (norm_nonneg _) (by positivity)) h

private lemma one_sub_cos_ge (t : ℝ) (ht : |t| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * t ^ 2 ≤ 1 - 𝓐        t := by
  have hcos : 1 - 𝓐        t = 2 * (𝓅        (t / 2)) ^ 2 := by
    have := 𝕙                 (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    have hsq := 𝔭                      (t / 2)
    linarith
  rw [hcos]
  have habs : |t / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsin : 2 / Real.pi * |t / 2| ≤ 𝓅        |t / 2| :=
    ė               (abs_nonneg _) habs
  have hsin_eq : 𝓅        |t / 2| = |𝓅        (t / 2)| := by
    rcases le_or_gt 0 (t / 2) with h | h
    · have ht2 : t / 2 ≤ Real.pi / 2 := by rw [abs_of_nonneg h] at habs; exact habs
      rw [abs_of_nonneg h, abs_of_nonneg (𝔓                                  h (by linarith [𝓼          , ht2]))]
    · have ht2 : -(t / 2) ≤ Real.pi / 2 := by rw [abs_of_neg h] at habs; exact habs
      rw [abs_of_neg h, 𝔬           , abs_of_nonpos]
      have : 0 ≤ 𝓅        (-(t / 2)) :=
        𝔓                                  (by linarith) (by linarith [𝓼          , ht2])
      rw [𝔬           ] at this; linarith
  rw [hsin_eq] at hsin
  have hsq : (2 / Real.pi * |t / 2|) ^ 2 ≤ |𝓅        (t / 2)| ^ 2 :=
    pow_le_pow_left₀ (by positivity) hsin 2
  rw [sq_abs] at hsq
  have hlhs : (2 / Real.pi * |t / 2|) ^ 2 = (1 / Real.pi ^ 2) * t ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  rw [hlhs] at hsq
  have h2 : (2 / Real.pi ^ 2) * t ^ 2 = 2 * ((1 / Real.pi ^ 2) * t ^ 2) := by ring
  linarith

private lemma norm_SS_sq_eq (d : ℕ) (x : Fin d → ℝ) :
    ‖SS d x‖ ^ 2 = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), 𝓐        (ang d x i - ang d x j) := by
  have hre : (SS d x).re = ∑ i : Fin (d + 1), 𝓐        (ang d x i) := by
    unfold SS zz
    rw [𝖁             ]
    refine 𝒥                rfl fun i _ => ?_
    rw [mul_comm, 𝓯                , ← 𝓬                 , ← 𝓫                 ]
    simp only [𝖔             , 𝖋             , 𝓻                , 𝕆                , 𝕢           ,
      𝕣           , mul_zero, zero_mul, sub_zero, add_zero]
  have him : (SS d x).im = ∑ i : Fin (d + 1), 𝓅        (ang d x i) := by
    unfold SS zz
    rw [𝖏             ]
    refine 𝒥                rfl fun i _ => ?_
    rw [mul_comm, 𝓯                , ← 𝓬                 , ← 𝓫                 ]
    simp only [𝖕             , 𝖌             , 𝓻                , 𝕆                , 𝕢           ,
      𝕣           , mul_zero, mul_one, zero_add, add_zero]
  rw [𝕕              , 𝖊                   , ← sq, ← sq, hre, him, sq, sq,
    𝕄                 , 𝕄                 , ← 𝒶                     ]
  refine 𝒥                rfl fun i _ => ?_
  rw [← 𝒶                     ]
  refine 𝒥                rfl fun j _ => ?_
  rw [ĝ           ]

private lemma norm_BB_and_QQ_le_exp (d : ℕ) (x : Fin d → ℝ) (hx : ∀ i, |x i| ≤ Real.pi) :
    let c : ℝ := 1 / (((d + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)
    ‖BB d x‖ ≤ 𝒪        (-(c / 2) * ∑ m : Fin d, (x m) ^ 2) ∧
    ‖QQ d x‖ ≤ 𝒪        (-(c / 2) * ∑ m : Fin d, (x m) ^ 2) := by
  intro c
  have hc_pos : 0 < c := by unfold c; positivity
  set r : ℝ := ∑ m : Fin d, (x m) ^ 2
  have hr_nn : 0 ≤ r := 𝓲                 fun _ _ => sq_nonneg _
  have hSsq : ‖SS d x‖ ^ 2 ≤ ((d + 1 : ℕ) : ℝ) ^ 2 - (2 / Real.pi ^ 2) * r := by
    rw [norm_SS_sq_eq]
    have hdiff : ((d + 1 : ℕ) : ℝ) ^ 2 -
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), 𝓐        (ang d x i - ang d x j) =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (1 - 𝓐        (ang d x i - ang d x j)) := by
      simp_rw [𝓳                     , 𝒹               , 𝒱               , 𝒰               ,
        nsmul_eq_mul, mul_one]
      ring
    have hge : (2 / Real.pi ^ 2) * r ≤
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (1 - 𝓐        (ang d x i - ang d x j)) := by
      have h0 : ∑ j : Fin (d + 1), (1 - 𝓐        (ang d x 0 - ang d x j)) ≤
          ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (1 - 𝓐        (ang d x i - ang d x j)) :=
        Ą                   
          (f := fun i : Fin (d + 1) => ∑ j : Fin (d + 1), (1 - 𝓐        (ang d x i - ang d x j)))
          (fun i _ => 𝓲                 fun j _ => by linarith [ğ               (ang d x i - ang d x j)])
          (mem_univ (0 : Fin (d + 1)))
      have h0' : (2 / Real.pi ^ 2) * r ≤ ∑ j : Fin (d + 1), (1 - 𝓐        (ang d x 0 - ang d x j)) := by
        rw [Fin.sum_univ_succ]
        have hzero : 1 - 𝓐        (ang d x 0 - ang d x 0) = 0 := by simp
        rw [hzero, zero_add]
        dsimp only [r]
        rw [𝒯             ]
        refine 𝔒                 fun m _ => ?_
        have hang : ang d x 0 - ang d x m.succ = -x m := by simp [ang]
        rw [hang, Ğ           ]
        exact one_sub_cos_ge (x m) (hx m)
      exact le_trans h0' h0
    linarith
  set a : ℝ := ‖SS d x‖ / ((d + 1 : ℕ) : ℝ)
  have ha_nn : 0 ≤ a := div_nonneg (norm_nonneg _) (by positivity)
  have ha_sq : a ^ 2 ≤ 1 - 2 * c * r := by
    dsimp only [a, c]
    rw [div_pow]
    have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hd_pos]
    calc
      ‖SS d x‖ ^ 2 ≤ ((d + 1 : ℕ) : ℝ) ^ 2 - (2 / Real.pi ^ 2) * r := hSsq
      _ = (1 - 2 * (1 / (((d + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)) * r) * ((d + 1 : ℕ) : ℝ) ^ 2 := by
          field_simp [hd_pos.ne']
  have h1cr_nn : 0 ≤ 1 - c * r := by nlinarith [sq_nonneg a]
  have ha_le : a ≤ 1 - c * r := by
    have hsq : a ^ 2 ≤ (1 - c * r) ^ 2 := by nlinarith [sq_nonneg (c * r)]
    nlinarith [sq_nonneg (a - (1 - c * r))]
  constructor
  · unfold BB
    rw [norm_div, norm_ZZ, div_one, norm_pow, norm_div, 𝔅                   ]
    change a ^ (d + 1) ≤ 𝒪        (-(c / 2) * r)
    have hexp : a ≤ 𝒪        (-c * r) := by
      calc a ≤ 1 - c * r := ha_le
        _ = -c * r + 1 := by ring
        _ ≤ 𝒪        (-c * r) := 𝕌                   _
    calc
      a ^ (d + 1) ≤ (𝒪        (-c * r)) ^ (d + 1) := pow_le_pow_left₀ ha_nn hexp (d + 1)
      _ = 𝒪        (((d + 1 : ℕ) : ℝ) * (-c * r)) := by rw [← 𝔚               ]
      _ ≤ 𝒪        (-(c / 2) * r) := by
          apply 𝔄.mpr              
          have h1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
          nlinarith [mul_nonneg hc_pos.le hr_nn]
  · unfold QQ
    rw [norm_div, norm_ZZ, div_one, norm_prod]
    have hfac : ∀ i : Fin (d + 1),
        ‖(SS d x + zz d x i) / ((d + 2 : ℕ) : ℂ)‖ ≤
          𝒪        (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r) := by
      intro i
      rw [norm_div, 𝔅                   ]
      have htri : ‖SS d x + zz d x i‖ ≤ ((d + 1 : ℕ) : ℝ) * a + 1 := by
        calc
          ‖SS d x + zz d x i‖ ≤ ‖SS d x‖ + ‖zz d x i‖ := norm_add_le _ _
          _ = ((d + 1 : ℕ) : ℝ) * a + 1 := by
              rw [norm_zz]; dsimp only [a]
              have hd : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              rw [mul_div_cancel₀ _ hd]
      have h1 : ‖SS d x + zz d x i‖ / ((d + 2 : ℕ) : ℝ) ≤
          1 - (((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r := by
        have hd2 : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
        rw [div_le_iff₀ hd2]
        have hd1 : (0 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by positivity
        have hmul : ((d + 1 : ℕ) : ℝ) * a ≤ ((d + 1 : ℕ) : ℝ) * (1 - c * r) :=
          mul_le_mul_of_nonneg_left ha_le hd1
        have hrhs : (1 - (((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r) * ((d + 2 : ℕ) : ℝ) =
            ((d + 1 : ℕ) : ℝ) * (1 - c * r) + 1 := by
          field_simp [hd2.ne']
          push_cast
          ring
        linarith
      calc
        ‖SS d x + zz d x i‖ / ((d + 2 : ℕ) : ℝ)
          ≤ -(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r + 1 := by linarith
        _ ≤ 𝒪        (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r) := 𝕌                   _
    calc
      ∏ i : Fin (d + 1), ‖(SS d x + zz d x i) / ((d + 2 : ℕ) : ℂ)‖
        ≤ ∏ _i : Fin (d + 1), 𝒪        (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r) :=
            𝓥                   (fun _ _ => norm_nonneg _) (fun i _ => hfac i)
      _ = (𝒪        (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r)) ^ (d + 1) := by
            rw [𝒿                , 𝒱               , 𝒰               ]
      _ = 𝒪        (((d + 1 : ℕ) : ℝ) * (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r)) := by
            rw [← 𝔚               ]
      _ ≤ 𝒪        (-(c / 2) * r) := by
            apply 𝔄.mpr              
            have hcoef : (1 / 2 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) := by
              have hd2 : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
              rw [← mul_div_assoc, le_div_iff₀ hd2]
              have hd0 : (0 : ℝ) ≤ (d : ℝ) := 𝓊               d
              push_cast
              nlinarith
            nlinarith [mul_nonneg hc_pos.le hr_nn]

private lemma integrable_W0_exp_sum_sq (d : ℕ) (b : ℝ) (hb : 0 < b) :
    Integrable (fun u : Fin d → ℝ => W0 d u * 𝒪        (-b * ∑ m : Fin d, (u m) ^ 2)) volume := by
  have h1d : Integrable (fun t : ℝ => (1 + |t|) ^ (2 * d) * 𝒪        (-b * t ^ 2)) volume := by
    have hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
        (1 + |t|) ^ (2 * d) * 𝒪        (-b * t ^ 2) ≤ C * 𝒪        (-(b / 2) * t ^ 2) := by
      refine ⟨(2 : ℝ) ^ (2 * d) * (1 + ((d.factorial : ℝ) / (b / 2) ^ d)), by positivity, fun t => ?_⟩
      have hpow : (1 + |t|) ^ (2 * d) ≤ (2 : ℝ) ^ (2 * d) * (1 + (t ^ 2) ^ d) := by
        have hmax : 1 + |t| ≤ 2 * max 1 |t| := by
          rcases le_total 1 |t| with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
        have h1 : (1 + |t|) ^ (2 * d) ≤ (2 * max 1 |t|) ^ (2 * d) :=
          pow_le_pow_left₀ (by positivity) hmax (2 * d)
        rw [mul_pow] at h1
        have h2 : (max 1 |t|) ^ (2 * d) ≤ 1 + (t ^ 2) ^ d := by
          rcases le_total 1 |t| with h | h
          · rw [max_eq_right h, pow_mul, sq_abs]; linarith
          · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (sq_nonneg t) d]
        exact le_trans h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hexp_split : 𝒪        (-b * t ^ 2) =
          𝒪        (-(b / 2) * t ^ 2) * 𝒪        (-(b / 2) * t ^ 2) := by
        rw [← Ĝ           ]; congr 1; ring
      have hfac : (t ^ 2) ^ d * 𝒪        (-(b / 2) * t ^ 2) ≤ (d.factorial : ℝ) / (b / 2) ^ d := by
        have hle := Ė                             ((b / 2) * t ^ 2) (by positivity) d
        have hpos : 0 < 𝒪        ((b / 2) * t ^ 2) := 𝓠            _
        rw [mul_pow] at hle
        have hmul : (b / 2) ^ d * (t ^ 2) ^ d ≤ (d.factorial : ℝ) * 𝒪        ((b / 2) * t ^ 2) := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (d.factorial : ℝ))] at hle
          linarith
        rw [show -(b / 2) * t ^ 2 = -((b / 2) * t ^ 2) by ring, Ě           ,
          ← div_eq_mul_inv, div_le_div_iff₀ hpos (by positivity)]
        linarith
      have h1e : 1 * 𝒪        (-(b / 2) * t ^ 2) ≤ 1 := by
        rw [one_mul, ě                  ]; nlinarith [sq_nonneg t]
      rw [hexp_split]
      calc
        (1 + |t|) ^ (2 * d) * (𝒪        (-(b / 2) * t ^ 2) * 𝒪        (-(b / 2) * t ^ 2))
          ≤ ((2 : ℝ) ^ (2 * d) * (1 + (t ^ 2) ^ d)) *
              (𝒪        (-(b / 2) * t ^ 2) * 𝒪        (-(b / 2) * t ^ 2)) :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
        _ = (2 : ℝ) ^ (2 * d) * (1 * 𝒪        (-(b / 2) * t ^ 2) +
              (t ^ 2) ^ d * 𝒪        (-(b / 2) * t ^ 2)) * 𝒪        (-(b / 2) * t ^ 2) := by ring
        _ ≤ (2 : ℝ) ^ (2 * d) * (1 + (d.factorial : ℝ) / (b / 2) ^ d) *
              𝒪        (-(b / 2) * t ^ 2) := by
            apply mul_le_mul_of_nonneg_right _ (𝓠            _).le
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    obtain ⟨C, _, hC⟩ := hbd
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < b / 2)).const_mul C).mono' ?_ ?_
    · exact (by fun_prop : Continuous fun t : ℝ => (1 + |t|) ^ (2 * d) * 𝒪        (-b * t ^ 2)).aestronglyMeasurable
    · filter_upwards with t
      rw [𝔎                   (by positivity)]
      exact hC t
  have hprod : Integrable (fun u : Fin d → ℝ => ∏ m : Fin d, ((1 + |u m|) ^ (2 * d) * 𝒪        (-b * (u m) ^ 2)))
      volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod (fun _ => h1d)
  have hle_W0 : ∀ u : Fin d → ℝ, W0 d u ≤ ∏ m : Fin d, (1 + |u m|) ^ (2 * d) := by
    intro u
    have hab : ∀ x y : ℝ, |x - y| ≤ (1 + |x|) * (1 + |y|) := fun x y => by
      have htri : |x - y| ≤ |x| + |y| := by
        simpa [sub_eq_add_neg, abs_neg] using abs_add_le x (-y)
      nlinarith [abs_nonneg x, abs_nonneg y]
    calc
      W0 d u
        ≤ ∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, ((1 + |ang d u i|) * (1 + |ang d u j|)) := by
            unfold W0
            refine 𝓥                   (fun _ _ => 𝓛                  fun _ _ => abs_nonneg _) fun i _ => ?_
            refine 𝓥                   (fun _ _ => abs_nonneg _) fun j _ => hab _ _
      _ = (∏ i : Fin (d + 1), (1 + |ang d u i|) ^ d) *
            (∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, (1 + |ang d u j|)) := by
            simp_rw [𝒳                      , 𝒿                ,
              𝓧                        (mem_univ _), 𝒱               , 𝒰               ,
              𝓑                 ]
      _ = ∏ i : Fin (d + 1), (1 + |ang d u i|) ^ (2 * d) := by
            have hswap : (∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, (1 + |ang d u j|)) =
                ∏ j : Fin (d + 1), (1 + |ang d u j|) ^ d := by
              have h1 : ∀ i : Fin (d + 1),
                  (∏ j ∈ univ.erase i, (1 + |ang d u j|)) =
                  ∏ j : Fin (d + 1), if j ≠ i then (1 + |ang d u j|) else 1 := by
                intro i
                rw [← 𝔏                 ]
                congr 1; ext j; simp [𝓌               , Ď                ]
              simp_rw [h1]
              rw [𝕔               ]
              refine 𝒵                 rfl fun j _ => ?_
              rw [← 𝔏                 ]
              have hfilt : univ.filter (fun i : Fin (d + 1) => j ≠ i) = univ.erase j := by
                ext i; simp [𝓌               , ne_comm]
              rw [hfilt, 𝒿                , 𝓧                        (mem_univ j),
                𝒱               , 𝒰               , 𝓑                 ]
            rw [hswap, ← 𝒳                      ]
            refine 𝒵                 rfl fun i _ => ?_
            rw [← pow_add, two_mul]
      _ = ∏ m : Fin d, (1 + |u m|) ^ (2 * d) := by
            rw [Fin.prod_univ_succ]
            simp [ang]
  refine hprod.mono' ?_ ?_
  · have hcont : Continuous (fun u : Fin d → ℝ => W0 d u * 𝒪        (-b * ∑ m : Fin d, (u m) ^ 2)) := by
      unfold W0 ang
      refine Continuous.mul ?_ (by fun_prop)
      refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
      refine Continuous.abs (Continuous.sub ?_ ?_)
      · refine Fin.cases continuous_const (fun m => continuous_apply m) i
      · refine Fin.cases continuous_const (fun m => continuous_apply m) j
    exact hcont.aestronglyMeasurable
  · filter_upwards with u
    rw [𝔎                   (mul_nonneg (W0_nonneg d u) (𝓠            _).le)]
    rw [𝒳                      , ← ę           , ← 𝒯             ]
    exact mul_le_mul_of_nonneg_right (hle_W0 u) (𝓠            _).le

private lemma VV_ge_sum_sq (d : ℕ) (u : Fin d → ℝ) :
    (1 / (2 * ((d + 1 : ℕ) : ℝ) ^ 2)) * ∑ m : Fin d, (u m) ^ 2 ≤ VV d u := by
  have hsum : ∑ m : Fin d, (u m) ^ 2 ≤ 2 * ((d + 1 : ℕ) : ℝ) * ∑ i : Fin (d + 1), (yy d u i) ^ 2 := by
    have hterm : ∀ m : Fin d, (u m) ^ 2 ≤ 2 * (yy d u m.succ) ^ 2 + 2 * (yy d u 0) ^ 2 := by
      intro m
      have hu : u m = yy d u m.succ - yy d u 0 := by simp [yy, ang]
      rw [hu]; nlinarith [sq_nonneg (yy d u m.succ + yy d u 0)]
    calc
      ∑ m : Fin d, (u m) ^ 2
        ≤ ∑ m : Fin d, (2 * (yy d u m.succ) ^ 2 + 2 * (yy d u 0) ^ 2) :=
            𝔒                 fun m _ => hterm m
      _ = 2 * (∑ m : Fin d, (yy d u m.succ) ^ 2) + 2 * (d : ℝ) * (yy d u 0) ^ 2 := by
            rw [𝒶                     , ← 𝒯             , 𝒹               , 𝒱               ,
              𝒰               , nsmul_eq_mul]; ring
      _ ≤ 2 * ((d + 1 : ℕ) : ℝ) * ((yy d u 0) ^ 2 + ∑ m : Fin d, (yy d u m.succ) ^ 2) := by
            have hs_nn : 0 ≤ ∑ m : Fin d, (yy d u m.succ) ^ 2 :=
              𝓲                 fun _ _ => sq_nonneg _
            have hd_nn : (0 : ℝ) ≤ (d : ℝ) := 𝓊               d
            push_cast
            nlinarith [sq_nonneg (yy d u 0)]
      _ = 2 * ((d + 1 : ℕ) : ℝ) * ∑ i : Fin (d + 1), (yy d u i) ^ 2 := by
            rw [Fin.sum_univ_succ]
  unfold VV
  have hd_pos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
  rw [le_div_iff₀ hd_pos]
  have h1 : (1 / (2 * ((d + 1 : ℕ) : ℝ) ^ 2)) * (∑ m : Fin d, (u m) ^ 2) * ((d + 1 : ℕ) : ℝ) =
      (∑ m : Fin d, (u m) ^ 2) / (2 * ((d + 1 : ℕ) : ℝ)) := by
    field_simp [hd_pos.ne']
  rw [h1, div_le_iff₀ (by positivity)]
  linarith

private lemma integrable_W0_exp_VV (d : ℕ) (a : ℝ) (ha : 0 < a) :
    Integrable (fun u : Fin d → ℝ => W0 d u * 𝒪        (-a * VV d u)) volume := by
  let b : ℝ := a / (2 * ((d + 1 : ℕ) : ℝ) ^ 2)
  have hb : 0 < b := by positivity
  refine (integrable_W0_exp_sum_sq d b hb).mono' ?_ ?_
  · have hcont : Continuous (fun u : Fin d → ℝ => W0 d u * 𝒪        (-a * VV d u)) := by
      have hang : ∀ i : Fin (d + 1), Continuous (fun u : Fin d → ℝ => ang d u i) := fun i =>
        Fin.cases continuous_const (fun m => continuous_apply m) i
      have hW0 : Continuous (W0 d) := by
        unfold W0
        exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
          ((hang i).sub (hang j)).abs
      have hmu : Continuous (mu d) := by
        unfold mu
        exact (continuous_finsetSum _ fun i _ => hang i).div_const _
      have hVV : Continuous (VV d) := by
        unfold VV yy
        exact (continuous_finsetSum _ fun i _ => ((hang i).sub hmu).pow 2).div_const _
      exact hW0.mul (𝕊.comp                   (continuous_const.mul hVV))
    exact hcont.aestronglyMeasurable
  · filter_upwards with u
    rw [𝔎                   (mul_nonneg (W0_nonneg d u) (𝓠            _).le)]
    apply mul_le_mul_of_nonneg_left _ (W0_nonneg d u)
    apply 𝔄.mpr              
    have hV := VV_ge_sum_sq d u
    dsimp only [b]
    have hmul := mul_le_mul_of_nonneg_left hV ha.le
    have hrew : a * (1 / (2 * ((d + 1 : ℕ) : ℝ) ^ 2) * ∑ m : Fin d, (u m) ^ 2) =
        (a / (2 * ((d + 1 : ℕ) : ℝ) ^ 2)) * ∑ m : Fin d, (u m) ^ 2 := by ring
    linarith

private lemma integral_comp_smul_pi (d : ℕ) (c : ℝ) (hc : 0 < c) (f : (Fin d → ℝ) → ℝ)
    (hf : AEStronglyMeasurable f volume) :
    ∫ x : Fin d → ℝ, f x = c ^ d * ∫ u : Fin d → ℝ, f (c • u) := by
  have hmap : Measure.map (fun u : Fin d → ℝ => c • u) volume =
      ENNReal.ofReal (|c⁻¹| ^ d) • (volume : Measure (Fin d → ℝ)) := by
    ext s hs
    rw [Measure.map_apply (continuous_const_smul c).measurable hs, Measure.smul_apply, smul_eq_mul]
    have hpre : (fun u : Fin d → ℝ => c • u) ⁻¹' s = c⁻¹ • s := by
      ext u
      simp only [Set.mem_preimage, Set.mem_smul_set]
      constructor
      · intro h; exact ⟨c • u, h, by simp [smul_smul, hc.ne']⟩
      · rintro ⟨v, hv, rfl⟩; simpa [smul_smul, hc.ne'] using hv
    rw [hpre, Measure.addHaar_smul, Module.finrank_fin_fun]
    simp [abs_pow]
  have hint : ∫ u : Fin d → ℝ, f (c • u) =
      (|c⁻¹| ^ d) * ∫ x : Fin d → ℝ, f x := by
    have h1 := 𝕭                          (continuous_const_smul c).measurable.aemeasurable
      (by rw [hmap]; exact hf.smul_measure _)
    rw [hmap, 𝕫                                  , ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul] at h1
    exact h1.symm
  rw [hint, abs_of_pos (inv_pos.mpr hc), inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hc.ne'),
    one_mul]

private lemma integral_W0_exp_VV_pos (d : ℕ) (a : ℝ) (ha : 0 < a) :
    0 < ∫ u : Fin d → ℝ, W0 d u * 𝒪        (-a * VV d u) := by
  let f : (Fin d → ℝ) → ℝ := fun u => W0 d u * 𝒪        (-a * VV d u)
  have hf_nn : 0 ≤ f := fun u => mul_nonneg (W0_nonneg d u) (𝓠            _).le
  have hf_int : Integrable f volume := integrable_W0_exp_VV d a ha
  rw [𝕬                                                hf_nn hf_int]
  have hcont : Continuous f := by
    have hang : ∀ i : Fin (d + 1), Continuous (fun u : Fin d → ℝ => ang d u i) := fun i =>
      Fin.cases continuous_const (fun m => continuous_apply m) i
    have hW0 : Continuous (W0 d) := by
      unfold W0
      exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
        ((hang i).sub (hang j)).abs
    have hmu : Continuous (mu d) := by
      unfold mu
      exact (continuous_finsetSum _ fun i _ => hang i).div_const _
    have hVV : Continuous (VV d) := by
      unfold VV yy
      exact (continuous_finsetSum _ fun i _ => ((hang i).sub hmu).pow 2).div_const _
    exact hW0.mul (𝕊.comp                   (continuous_const.mul hVV))
  let u0 : Fin d → ℝ := fun m => ((m.1 + 1 : ℕ) : ℝ)
  have hu0 : 0 < f u0 := by
    apply mul_pos _ (𝓠            _)
    unfold W0
    refine 𝕝               fun i _ => 𝕝               fun j hj => ?_
    have hne : i ≠ j := (𝓌.mp                hj).1.symm
    have hang_val : ∀ k : Fin (d + 1), ang d u0 k = (k.1 : ℝ) := by
      intro k
      refine Fin.cases ?_ (fun m => ?_) k
      · simp [ang]
      · simp [ang, u0]
    rw [hang_val i, hang_val j, abs_pos, sub_ne_zero]
    exact_mod_cast Fin.val_ne_of_ne hne
  have hopen : IsOpen {u : Fin d → ℝ | 0 < f u} := isOpen_lt continuous_const hcont
  have hpos : 0 < volume {u : Fin d → ℝ | 0 < f u} := hopen.measure_pos volume ⟨u0, hu0⟩
  exact lt_of_lt_of_le hpos (measure_mono fun u hu => ne_of_gt hu)

private lemma tendsto_sqrt_mul_sin_div (t : ℝ) :
    Tendsto (fun n : ℕ => 𝒜         n * 𝓅        (t / (2 * 𝒜         n))) atTop (𝓝 (t / 2)) := by
  by_cases ht : t = 0
  · subst ht; simp
  · have hs : Tendsto (fun n : ℕ => t / (2 * 𝒜         n)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ => 𝒜         n) atTop atTop :=
        𝓚.comp                       tendsto_natCast_atTop_atTop
      have hmul : Tendsto (fun n : ℕ => 2 * 𝒜         n) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) hsq
      exact tendsto_const_nhds.div_atTop hmul
    have hderiv : HasDerivAt 𝓅        1 0 := by simpa using Ę                   0
    have hslope := hderiv.tendsto_slope_zero_right
    have hslope' : Tendsto (fun x : ℝ => 𝓅        x / x) (𝓝[≠] 0) (𝓝 1) := by
      have h0 := hderiv.tendsto_slope_zero
      refine h0.congr fun x => ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    have hne : ∀ᶠ n : ℕ in atTop, t / (2 * 𝒜         n) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hpos : 0 < 𝒜         n := 𝓖.mpr             (by exact_mod_cast hn)
      exact div_ne_zero ht (by positivity)
    have hcomp : Tendsto (fun n : ℕ => 𝓅        (t / (2 * 𝒜         n)) / (t / (2 * 𝒜         n)))
        atTop (𝓝 1) :=
      hslope'.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs hne)
    have hres := hcomp.const_mul (t / 2)
    rw [mul_one] at hres
    refine hres.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (𝒜         n : ℝ) ≠ 0 := (𝓖.mpr             (by exact_mod_cast hn)).ne'
    field_simp [ht, hpos]

private lemma abs_sin_sub_le_cube (x : ℝ) : |𝓅        x - x| ≤ |x| ^ 3 / 6 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    have h1 := 𝕀                    hpos
    have h2 := 𝕧           hpos
    rw [𝔬           ] at h1 h2
    rw [abs_of_neg hx, abs_of_nonneg (by linarith)]
    linarith [show (-x) ^ 3 = -(x ^ 3) by ring]
  · simp
  · have h1 := 𝕀                    hx
    have h2 := 𝕧           hx
    rw [abs_of_pos hx, abs_of_nonpos (by linarith)]
    linarith

private lemma tendsto_nat_mul_exp_I_rem (y : ℝ) :
    Tendsto (fun n : ℕ => (n : ℂ) * (𝒞           (Complex.I * ((y / 𝒜         n : ℝ) : ℂ)) - 1 -
      Complex.I * ((y / 𝒜         n : ℝ) : ℂ))) atTop (𝓝 ((-(y ^ 2 / 2) : ℝ) : ℂ)) := by
  have hre : Tendsto (fun n : ℕ => (n : ℝ) * (𝓐        (y / 𝒜         n) - 1)) atTop
      (𝓝 (-(y ^ 2 / 2))) := by
    have h := ((tendsto_sqrt_mul_sin_div y).pow 2).const_mul (-2 : ℝ)
    have hlim : (-2 : ℝ) * (y / 2) ^ 2 = -(y ^ 2 / 2) := by ring
    rw [hlim] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hcos : 𝓐        (y / 𝒜         n) - 1 = -2 * (𝓅        (y / (2 * 𝒜         n))) ^ 2 := by
      have := 𝕙                 (y / (2 * 𝒜         n))
      rw [show 2 * (y / (2 * 𝒜         n)) = y / 𝒜         n by ring] at this
      have hsq := 𝔭                      (y / (2 * 𝒜         n))
      linarith
    rw [hcos, mul_pow, 𝓔            (𝓊               n)]
    ring
  have him : Tendsto (fun n : ℕ => (n : ℝ) * (𝓅        (y / 𝒜         n) - y / 𝒜         n))
      atTop (𝓝 0) := by
    have hbd : Tendsto (fun n : ℕ => |y| ^ 3 / (6 * 𝒜         n)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ => 6 * 𝒜         n) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num)
          (𝓚.comp                       tendsto_natCast_atTop_atTop)
      exact tendsto_const_nhds.div_atTop hsq
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < 𝒜         n := 𝓖.mpr             (by exact_mod_cast hn)
    rw [𝔙               , abs_mul, abs_of_nonneg (𝓊               n)]
    calc
      (n : ℝ) * |𝓅        (y / 𝒜         n) - y / 𝒜         n|
        ≤ (n : ℝ) * (|y / 𝒜         n| ^ 3 / 6) :=
            mul_le_mul_of_nonneg_left (abs_sin_sub_le_cube _) (𝓊               n)
      _ = |y| ^ 3 / (6 * 𝒜         n) := by
            rw [abs_div, abs_of_pos hpos, div_pow]
            have hsq : 𝒜         n ^ 2 = (n : ℝ) := 𝓔            (𝓊               n)
            have h3 : 𝒜         n ^ 3 = (n : ℝ) * 𝒜         n := by rw [pow_succ', hsq, mul_comm]
            rw [h3]
            field_simp [hpos.ne', (show (n : ℝ) ≠ 0 by exact_mod_cast Nat.pos_of_ne_zero (by omega) |>.ne')]
  have hcomb : Tendsto (fun n : ℕ =>
      (((n : ℝ) * (𝓐        (y / 𝒜         n) - 1) : ℝ) : ℂ) +
        Complex.I * (((n : ℝ) * (𝓅        (y / 𝒜         n) - y / 𝒜         n) : ℝ) : ℂ))
      atTop (𝓝 (((-(y ^ 2 / 2) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ))) :=
    (𝓁.continuousAt.tendsto.comp                         hre).add
      (tendsto_const_nhds.mul (𝓁.continuousAt.tendsto.comp                         him))
  simp only [𝓗                  , mul_zero, add_zero] at hcomb
  refine hcomb.congr fun n => ?_
  rw [mul_comm Complex.I ((y / 𝒜         n : ℝ) : ℂ), 𝓯                ]
  simp only [← 𝓬                 , ← 𝓫                 , 𝖅                 , 𝖃                 ,
    𝖄                 , 𝓿                     ]
  ring

private lemma tendsto_inv_natCast_complex :
    Tendsto (fun n : ℕ => ((n : ℂ))⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc := 𝓁.continuousAt.tendsto.comp                         h
  rw [𝓗                  ] at hc
  exact hc.congr fun n => by simp

private lemma tendsto_pow_sub_one_exp {w : ℕ → ℂ} {L : ℂ}
    (hw : Tendsto (fun n : ℕ => (n : ℂ) * w n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (1 + w n) ^ (n - 1)) atTop (𝓝 (𝒞           L)) := by
  have hw0 : Tendsto w atTop (𝓝 0) := by
    have hmul := tendsto_inv_natCast_complex.mul hw
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := 𝒸.mpr                (by omega)
    rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  have hlog : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℂ) * 𝔃           (1 + w n)) atTop (𝓝 L) := by
    have hderiv : HasDerivAt 𝔃           1 1 := by
      simpa using 𝖐                      (show (1 : ℂ) ∈ 𝖀                 by left; norm_num)
    have hslope : Tendsto (fun z : ℂ => if z = 0 then (1 : ℂ) else 𝔃           (1 + z) / z)
        (𝓝 0) (𝓝 1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h0 := hderiv.tendsto_slope_zero
      rw [Metric.tendsto_nhds] at h0
      have hmem := eventually_nhdsWithin_iff.mp (h0 ε hε)
      filter_upwards [hmem] with z hz
      by_cases hz0 : z = 0
      · subst hz0; simp [hε]
      · rw [if_neg hz0]
        simpa [smul_eq_mul, div_eq_inv_mul, add_comm] using hz hz0
    have hq : Tendsto (fun n : ℕ => if w n = 0 then (1 : ℂ) else 𝔃           (1 + w n) / w n)
        atTop (𝓝 1) := hslope.comp hw0
    have hratio : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℂ) / (n : ℂ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℂ) - ((n : ℂ))⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_inv_natCast_complex
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℂ) ≠ 0 := 𝒸.mpr                (by omega)
      rw [𝔲            hn, 𝔳           , sub_div, div_self hn0, one_div]
    have hprod := (hratio.mul hw).mul hq
    rw [one_mul, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := 𝒸.mpr                (by omega)
    by_cases hwz : w n = 0
    · simp [hwz]
    · rw [if_neg hwz]
      field_simp [hn0, hwz]
  have hexp := (𝓰.continuousAt.tendsto                     ).comp hlog
  refine hexp.congr' ?_
  have hne : ∀ᶠ n : ℕ in atTop, 1 + w n ≠ 0 := by
    have h1 : Tendsto (fun n : ℕ => 1 + w n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hw0
    exact h1.eventually_ne one_ne_zero
  filter_upwards [hne] with n hn
  change 𝒞           (((n - 1 : ℕ) : ℂ) * 𝔃           (1 + w n)) = (1 + w n) ^ (n - 1)
  rw [𝔊                  , 𝖒               hn]

private lemma tendsto_finset_prod_expansion {ι : Type*} (s : Finset ι)
    (a L : ι → ℂ) (b : ι → ℕ → ℂ)
    (hb : ∀ i ∈ s, Tendsto (fun n : ℕ => (n : ℂ) * b i n) atTop (𝓝 (L i))) :
    Tendsto (fun n : ℕ => (n : ℂ) *
      ((∏ i ∈ s, (1 + a i / (𝒜         n : ℂ) + b i n)) - 1 -
        (∑ i ∈ s, a i) / (𝒜         n : ℂ)))
      atTop (𝓝 ((∑ i ∈ s, L i) + ((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, (a i) ^ 2) / 2)) := by
  classical
  induction s using ď                with
  | empty =>
    simp
  | @insert k s hk ih =>
    have hbk : Tendsto (fun n : ℕ => (n : ℂ) * b k n) atTop (𝓝 (L k)) :=
      hb k (mem_insert_self k s)
    have hbs : ∀ i ∈ s, Tendsto (fun n : ℕ => (n : ℂ) * b i n) atTop (𝓝 (L i)) :=
      fun i hi => hb i (mem_insert_of_mem hi)
    have hih := ih hbs
    set A : ℂ := ∑ i ∈ s, a i
    set R : ℕ → ℂ := fun n =>
      (∏ i ∈ s, (1 + a i / (𝒜         n : ℂ) + b i n)) - 1 - A / (𝒜         n : ℂ)
    set RL : ℂ := (∑ i ∈ s, L i) + (A ^ 2 - ∑ i ∈ s, (a i) ^ 2) / 2
    have hinv_sqrt : Tendsto (fun n : ℕ => ((𝒜         n : ℝ) : ℂ)⁻¹) atTop (𝓝 0) := by
      have h := tendsto_inv_atTop_zero.comp (𝓚.comp                       tendsto_natCast_atTop_atTop)
      have hc := 𝓁.continuousAt.tendsto.comp                         h
      rw [𝓗                  ] at hc
      exact hc.congr fun n => by simp
    have hR0 : Tendsto R atTop (𝓝 0) := by
      have hmul := tendsto_inv_natCast_complex.mul hih
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℂ) ≠ 0 := 𝒸.mpr                (by omega)
      dsimp only [R]
      rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
    have hcomb : Tendsto (fun n : ℕ =>
        (n : ℂ) * b k n + (n : ℂ) * R n + a k * A +
          a k * ((𝒜         n : ℝ) : ℂ)⁻¹ * ((n : ℂ) * R n) +
          ((n : ℂ) * b k n) * (A * ((𝒜         n : ℝ) : ℂ)⁻¹) +
          ((n : ℂ) * b k n) * R n)
        atTop (𝓝 (L k + RL + a k * A + a k * 0 * RL + L k * (A * 0) + L k * 0)) := by
      refine (((((hbk.add hih).add tendsto_const_nhds).add
        ((tendsto_const_nhds.mul hinv_sqrt).mul hih)).add
        (hbk.mul (tendsto_const_nhds.mul hinv_sqrt))).add
        (hbk.mul hR0))
    have hlim_eq : L k + RL + a k * A + a k * 0 * RL + L k * (A * 0) + L k * 0 =
        (∑ i ∈ insert k s, L i) +
          ((∑ i ∈ insert k s, a i) ^ 2 - ∑ i ∈ insert k s, (a i) ^ 2) / 2 := by
      rw [𝓂                 hk, 𝓂                 hk, 𝓂                 hk]
      dsimp only [RL, A]
      ring
    rw [hlim_eq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsq : ((𝒜         n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
      exact_mod_cast 𝓔            (𝓊               n)
    have hsq0 : ((𝒜         n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (𝓖.mpr             (by exact_mod_cast hn)).ne'
    rw [𝓭                  hk, 𝓂                 hk]
    have hP : ∏ i ∈ s, (1 + a i / ((𝒜         n : ℝ) : ℂ) + b i n) =
        1 + A / ((𝒜         n : ℝ) : ℂ) + R n := by
      dsimp only [R]; ring
    rw [hP]
    have hdiv : (n : ℂ) * (a k / ((𝒜         n : ℝ) : ℂ) * (A / ((𝒜         n : ℝ) : ℂ))) =
        a k * A := by
      have hn0 : (n : ℂ) ≠ 0 := 𝒸.mpr                (show n ≠ 0 by omega)
      rw [div_mul_div_comm, ← sq, hsq, mul_div_cancel₀ _ hn0]
    have h1 : (n : ℂ) * ((1 + a k / ((𝒜         n : ℝ) : ℂ) + b k n) *
          (1 + A / ((𝒜         n : ℝ) : ℂ) + R n) - 1 -
          (a k + A) / ((𝒜         n : ℝ) : ℂ)) =
        (n : ℂ) * b k n + (n : ℂ) * R n +
          (n : ℂ) * (a k / ((𝒜         n : ℝ) : ℂ) * (A / ((𝒜         n : ℝ) : ℂ))) +
          a k * ((𝒜         n : ℝ) : ℂ)⁻¹ * ((n : ℂ) * R n) +
          ((n : ℂ) * b k n) * (A * ((𝒜         n : ℝ) : ℂ)⁻¹) +
          ((n : ℂ) * b k n) * R n := by
      simp only [div_eq_mul_inv]
      ring
    rw [h1, hdiv]

private lemma BB_shift (d : ℕ) (x : Fin d → ℝ) :
    BB d x = ((∑ i : Fin (d + 1), 𝒞           (Complex.I * (yy d x i : ℂ))) /
      ((d + 1 : ℕ) : ℂ)) ^ (d + 1) := by
  unfold BB SS ZZ zz yy
  have hshift : ∀ i : Fin (d + 1),
      𝒞           (Complex.I * (ang d x i : ℂ)) =
        𝒞           (Complex.I * (mu d x : ℂ)) * 𝒞           (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ)) := by
    intro i; rw [← 𝓦              ]; congr 1; push_cast; ring
  have hsum : (∑ i : Fin (d + 1), 𝒞           (Complex.I * (ang d x i : ℂ))) =
      𝒞           (Complex.I * (mu d x : ℂ)) *
        ∑ i : Fin (d + 1), 𝒞           (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ)) := by
    rw [𝒯             ]; refine 𝒥                rfl fun i _ => hshift i
  have hprod : (∏ i : Fin (d + 1), 𝒞           (Complex.I * (ang d x i : ℂ))) =
      (𝒞           (Complex.I * (mu d x : ℂ))) ^ (d + 1) := by
    have h1 : (∏ i : Fin (d + 1), 𝒞           (Complex.I * (ang d x i : ℂ))) =
        𝒞           (∑ i : Fin (d + 1), Complex.I * (ang d x i : ℂ)) := by
      rw [𝕖              ]
    rw [h1, ← 𝒯             , ← 𝔊                  ]
    congr 1
    unfold mu
    have hd : ((d + 1 : ℕ) : ℂ) ≠ 0 := 𝒸.mpr                (𝒾                d)
    push_cast
    field_simp [hd]
  rw [hsum, hprod, mul_div_assoc, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ (𝓣                   _))]

private lemma QQ_shift (d : ℕ) (x : Fin d → ℝ) :
    QQ d x = ∏ i : Fin (d + 1),
      (((∑ j : Fin (d + 1), 𝒞           (Complex.I * (yy d x j : ℂ))) +
        𝒞           (Complex.I * (yy d x i : ℂ))) / ((d + 2 : ℕ) : ℂ)) := by
  unfold QQ SS ZZ zz yy
  have hshift : ∀ i : Fin (d + 1),
      𝒞           (Complex.I * (ang d x i : ℂ)) =
        𝒞           (Complex.I * (mu d x : ℂ)) * 𝒞           (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ)) := by
    intro i; rw [← 𝓦              ]; congr 1; push_cast; ring
  have hsum : (∑ j : Fin (d + 1), 𝒞           (Complex.I * (ang d x j : ℂ))) =
      𝒞           (Complex.I * (mu d x : ℂ)) *
        ∑ j : Fin (d + 1), 𝒞           (Complex.I * ((ang d x j - mu d x : ℝ) : ℂ)) := by
    rw [𝒯             ]; refine 𝒥                rfl fun j _ => hshift j
  have hprod : (∏ i : Fin (d + 1), 𝒞           (Complex.I * (ang d x i : ℂ))) =
      (𝒞           (Complex.I * (mu d x : ℂ))) ^ (d + 1) := by
    rw [← 𝕖              , ← 𝒯             , ← 𝔊                  ]
    congr 1
    unfold mu
    have hd : ((d + 1 : ℕ) : ℂ) ≠ 0 := 𝒸.mpr                (𝒾                d)
    push_cast
    field_simp [hd]
  rw [hprod]
  have hnum : (∏ i : Fin (d + 1),
      ((∑ j : Fin (d + 1), 𝒞           (Complex.I * (ang d x j : ℂ))) +
        𝒞           (Complex.I * (ang d x i : ℂ))) / ((d + 2 : ℕ) : ℂ)) =
      (𝒞           (Complex.I * (mu d x : ℂ))) ^ (d + 1) *
        ∏ i : Fin (d + 1),
          (((∑ j : Fin (d + 1), 𝒞           (Complex.I * ((ang d x j - mu d x : ℝ) : ℂ))) +
            𝒞           (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ))) / ((d + 2 : ℕ) : ℂ)) := by
    have hfac : ∀ i : Fin (d + 1),
        ((∑ j : Fin (d + 1), 𝒞           (Complex.I * (ang d x j : ℂ))) +
          𝒞           (Complex.I * (ang d x i : ℂ))) / ((d + 2 : ℕ) : ℂ) =
        𝒞           (Complex.I * (mu d x : ℂ)) *
          (((∑ j : Fin (d + 1), 𝒞           (Complex.I * ((ang d x j - mu d x : ℝ) : ℂ))) +
            𝒞           (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ))) / ((d + 2 : ℕ) : ℂ)) := by
      intro i; rw [hsum, hshift i, ← mul_add, mul_div_assoc]
    calc
      _ = ∏ i : Fin (d + 1), (𝒞           (Complex.I * (mu d x : ℂ)) *
            (((∑ j : Fin (d + 1), 𝒞           (Complex.I * ((ang d x j - mu d x : ℝ) : ℂ))) +
              𝒞           (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ))) / ((d + 2 : ℕ) : ℂ))) :=
          𝒵                 rfl fun i _ => hfac i
      _ = _ := by rw [𝒳                      , 𝒿                , 𝒱               , 𝒰               ]
  rw [hnum, mul_div_cancel_left₀ _ (pow_ne_zero _ (𝓣                   _))]

private lemma tendsto_BB_scaled (d : ℕ) (u : Fin d → ℝ) :
    Tendsto (fun n : ℕ => BB d ((𝒜         n)⁻¹ • u) ^ (n - 1)) atTop
      (𝓝 (𝒞           (-(((d + 1 : ℕ) : ℂ) / 2) * (VV d u : ℂ)))) := by
  let r : Fin (d + 1) → ℕ → ℂ := fun i n =>
    𝒞           (Complex.I * ((yy d u i / 𝒜         n : ℝ) : ℂ)) - 1 -
      Complex.I * ((yy d u i / 𝒜         n : ℝ) : ℂ)
  have hr : ∀ i : Fin (d + 1), Tendsto (fun n : ℕ => (n : ℂ) * r i n) atTop
      (𝓝 ((-(yy d u i ^ 2 / 2) : ℝ) : ℂ)) := fun i => tendsto_nat_mul_exp_I_rem (yy d u i)
  let s : ℕ → ℂ := fun n => (∑ i : Fin (d + 1), r i n) / ((d + 1 : ℕ) : ℂ)
  have hs : Tendsto (fun n : ℕ => (n : ℂ) * s n) atTop (𝓝 (-(VV d u : ℂ) / 2)) := by
    have hsum := tendsto_finsetSum univ (fun i _ => hr i)
    have hdiv := hsum.div_const ((d + 1 : ℕ) : ℂ)
    have hlim : (∑ i : Fin (d + 1), ((-(yy d u i ^ 2 / 2) : ℝ) : ℂ)) / ((d + 1 : ℕ) : ℂ) =
        -(VV d u : ℂ) / 2 := by
      unfold VV
      simp only [𝔹                 , 𝔾                 , 𝔸                 , 𝔫                   ,
        𝓪                 , 𝓿                     , 𝓋                     , ← 𝓱             ]
      ring
    rw [hlim] at hdiv
    refine hdiv.congr fun n => ?_
    dsimp only [s]
    rw [← 𝒯             , mul_div_assoc]
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have hmul := tendsto_inv_natCast_complex.mul hs
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← mul_assoc, inv_mul_cancel₀ (𝒸.mpr                (by omega)), one_mul]
  let w : ℕ → ℂ := fun n => (1 + s n) ^ (d + 1) - 1
  have hw : Tendsto (fun n : ℕ => (n : ℂ) * w n) atTop
      (𝓝 (-(((d + 1 : ℕ) : ℂ) / 2) * (VV d u : ℂ))) := by
    have hgeom : ∀ n : ℕ, (n : ℂ) * w n =
        ((n : ℂ) * s n) * ∑ j ∈ range (d + 1), (1 + s n) ^ j := by
      intro n
      dsimp only [w]
      have h := geom_sum_mul (1 + s n) (d + 1)
      have h1 : (1 + s n) - 1 = s n := by ring
      rw [h1] at h
      calc
        (n : ℂ) * ((1 + s n) ^ (d + 1) - 1) = (n : ℂ) * ((∑ j ∈ range (d + 1), (1 + s n) ^ j) * s n) := by
            rw [h]
        _ = ((n : ℂ) * s n) * ∑ j ∈ range (d + 1), (1 + s n) ^ j := by ring
    simp_rw [hgeom]
    have hsum1 : Tendsto (fun n : ℕ => ∑ j ∈ range (d + 1), (1 + s n) ^ j) atTop
        (𝓝 ((d + 1 : ℕ) : ℂ)) := by
      have h := tendsto_finsetSum (range (d + 1)) fun j _ =>
        ((tendsto_const_nhds (x := (1 : ℂ))).add hs0).pow j
      simpa using h
    have hmul := hs.mul hsum1
    have hlim : (-(VV d u : ℂ) / 2) * ((d + 1 : ℕ) : ℂ) =
        -(((d + 1 : ℕ) : ℂ) / 2) * (VV d u : ℂ) := by ring
    rwa [hlim] at hmul
  have hpow := tendsto_pow_sub_one_exp hw
  refine hpow.congr fun n => ?_
  have hBB : BB d ((𝒜         n)⁻¹ • u) = 1 + w n := by
    rw [BB_shift]
    dsimp only [w]
    rw [add_sub_cancel]
    congr 1
    have hsum_y : ∑ i : Fin (d + 1), Complex.I * ((yy d u i / 𝒜         n : ℝ) : ℂ) = 0 := by
      have : ∀ i : Fin (d + 1),
          Complex.I * ((yy d u i / 𝒜         n : ℝ) : ℂ) =
            (Complex.I / (𝒜         n : ℂ)) * (yy d u i : ℂ) := by
        intro i; push_cast; ring
      simp_rw [this, ← 𝒯             , ← 𝓪                 , sum_yy, 𝓗                  , mul_zero]
    have hsum_e : (∑ i : Fin (d + 1), 𝒞           (Complex.I * (yy d ((𝒜         n)⁻¹ • u) i : ℂ))) =
        ((d + 1 : ℕ) : ℂ) + ∑ i : Fin (d + 1), r i n := by
      have he : ∀ i : Fin (d + 1),
          𝒞           (Complex.I * (yy d ((𝒜         n)⁻¹ • u) i : ℂ)) =
            1 + Complex.I * ((yy d u i / 𝒜         n : ℝ) : ℂ) + r i n := by
        intro i
        rw [yy_smul, inv_mul_eq_div]
        dsimp only [r]; ring
      simp_rw [he, 𝒶                     , 𝒹               , 𝒱               , 𝒰               ,
        nsmul_eq_mul, mul_one, hsum_y, add_zero]
    rw [hsum_e, add_div, div_self (𝒸.mpr                (𝒾                d))]
  rw [hBB]

private lemma tendsto_QQ_scaled (d : ℕ) (u : Fin d → ℝ) :
    Tendsto (fun n : ℕ => QQ d ((𝒜         n)⁻¹ • u) ^ (n - 1)) atTop
      (𝓝 (𝒞           (-(((d + 1 : ℕ) : ℂ) / 2) *
        ((((d + 1 : ℕ) * (d + 3 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (VV d u : ℂ)))) := by
  let r : Fin (d + 1) → ℕ → ℂ := fun i n =>
    𝒞           (Complex.I * ((yy d u i / 𝒜         n : ℝ) : ℂ)) - 1 -
      Complex.I * ((yy d u i / 𝒜         n : ℝ) : ℂ)
  have hr : ∀ i : Fin (d + 1), Tendsto (fun n : ℕ => (n : ℂ) * r i n) atTop
      (𝓝 ((-(yy d u i ^ 2 / 2) : ℝ) : ℂ)) := fun i => tendsto_nat_mul_exp_I_rem (yy d u i)
  let a : Fin (d + 1) → ℂ := fun i => Complex.I * (yy d u i : ℂ) / ((d + 2 : ℕ) : ℂ)
  let b : Fin (d + 1) → ℕ → ℂ := fun i n =>
    ((∑ j : Fin (d + 1), r j n) + r i n) / ((d + 2 : ℕ) : ℂ)
  let L : Fin (d + 1) → ℂ := fun i =>
    (-(((d + 1 : ℕ) : ℂ) * (VV d u : ℂ) + (yy d u i : ℂ) ^ 2)) / (2 * ((d + 2 : ℕ) : ℂ))
  have hb : ∀ i ∈ (univ : Finset (Fin (d + 1))),
      Tendsto (fun n : ℕ => (n : ℂ) * b i n) atTop (𝓝 (L i)) := by
    intro i _
    have hsum := (tendsto_finsetSum univ (fun j _ => hr j)).add (hr i)
    have hdiv := hsum.div_const ((d + 2 : ℕ) : ℂ)
    have hlim : ((∑ j : Fin (d + 1), ((-(yy d u j ^ 2 / 2) : ℝ) : ℂ)) +
        ((-(yy d u i ^ 2 / 2) : ℝ) : ℂ)) / ((d + 2 : ℕ) : ℂ) = L i := by
      dsimp only [L]
      unfold VV
      have hd1 : ((d + 1 : ℕ) : ℂ) ≠ 0 := 𝒸.mpr                (𝒾                d)
      have hd2 : ((d + 2 : ℕ) : ℂ) ≠ 0 := 𝒸.mpr                (𝒾                (d + 1))
      simp only [𝔹                 , 𝔾                 , 𝔸                 , 𝔫                   ,
        𝓪                 , 𝓿                     , 𝓋                     , ← 𝓱             ]
      field_simp [hd1, hd2]
      ring
    rw [hlim] at hdiv
    refine hdiv.congr fun n => ?_
    dsimp only [b]
    rw [← 𝒯             , ← mul_add, mul_div_assoc]
  have hexp_prod := tendsto_finset_prod_expansion (univ : Finset (Fin (d + 1))) a L b hb
  have hsum_a : ∑ i : Fin (d + 1), a i = 0 := by
    dsimp only [a]
    simp_rw [← 𝓱             , ← 𝒯             , ← 𝓪                 , sum_yy,
      𝓗                  , mul_zero, zero_div]
  simp only [hsum_a, zero_div, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_sub] at hexp_prod
  have hlim_eq : (∑ i : Fin (d + 1), L i) + (-(∑ i : Fin (d + 1), (a i) ^ 2)) / 2 =
      -(((d + 1 : ℕ) : ℂ) / 2) *
        ((((d + 1 : ℕ) * (d + 3 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (VV d u : ℂ) := by
    have hsum_yy2 : ∑ i : Fin (d + 1), (yy d u i : ℂ) ^ 2 = ((d + 1 : ℕ) : ℂ) * (VV d u : ℂ) := by
      unfold VV
      have hd1 : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast 𝒾                d
      push_cast
      rw [mul_div_cancel₀ _ hd1]
    have hsumL : ∑ i : Fin (d + 1), L i = -(((d + 1 : ℕ) : ℂ) / 2) * (VV d u : ℂ) := by
      dsimp only [L]
      rw [← 𝓱             , 𝓋                     , 𝒶                     , 𝒹               ,
        𝒱               , 𝒰               , nsmul_eq_mul, hsum_yy2]
      have hd2 : ((d : ℂ) + 2) ≠ 0 := by exact_mod_cast 𝒾                (d + 1)
      push_cast
      field_simp [hd2]
      ring
    have hsuma2 : ∑ i : Fin (d + 1), (a i) ^ 2 =
        -(((d + 1 : ℕ) : ℂ) * (VV d u : ℂ)) / ((d + 2 : ℕ) : ℂ) ^ 2 := by
      dsimp only [a]
      have hterm : ∀ i : Fin (d + 1),
          (Complex.I * (yy d u i : ℂ) / ((d + 2 : ℕ) : ℂ)) ^ 2 =
            -((yy d u i : ℂ) ^ 2) / ((d + 2 : ℕ) : ℂ) ^ 2 := by
        intro i; rw [div_pow, mul_pow, 𝖗           ]; ring
      simp_rw [hterm, ← 𝓱             , 𝓋                     , hsum_yy2]
    rw [hsumL, hsuma2]
    have hd2 : ((d : ℂ) + 2) ≠ 0 := by exact_mod_cast 𝒾                (d + 1)
    push_cast
    field_simp [hd2]
    ring
  rw [hlim_eq] at hexp_prod
  have hpow := tendsto_pow_sub_one_exp hexp_prod
  refine hpow.congr fun n => ?_
  congr 1
  rw [add_sub_cancel, QQ_shift]
  refine 𝒵                 rfl fun i _ => ?_
  have hsum_y : ∑ j : Fin (d + 1), Complex.I * ((yy d u j / 𝒜         n : ℝ) : ℂ) = 0 := by
    have : ∀ j : Fin (d + 1),
        Complex.I * ((yy d u j / 𝒜         n : ℝ) : ℂ) =
          (Complex.I / (𝒜         n : ℂ)) * (yy d u j : ℂ) := by
      intro j; push_cast; ring
    simp_rw [this, ← 𝒯             , ← 𝓪                 , sum_yy, 𝓗                  , mul_zero]
  have he : ∀ j : Fin (d + 1),
      𝒞           (Complex.I * (yy d ((𝒜         n)⁻¹ • u) j : ℂ)) =
        1 + Complex.I * ((yy d u j / 𝒜         n : ℝ) : ℂ) + r j n := by
    intro j
    rw [yy_smul, inv_mul_eq_div]
    dsimp only [r]; ring
  rw [he i]
  have hsum_e : (∑ j : Fin (d + 1), 𝒞           (Complex.I * (yy d ((𝒜         n)⁻¹ • u) j : ℂ))) =
      ((d + 1 : ℕ) : ℂ) + ∑ j : Fin (d + 1), r j n := by
    simp_rw [he, 𝒶                     , 𝒹               , 𝒱               , 𝒰               ,
      nsmul_eq_mul, mul_one, hsum_y, add_zero]
  rw [hsum_e]
  dsimp only [a, b]
  have hd2 : ((d : ℂ) + 2) ≠ 0 := by exact_mod_cast 𝒾                (d + 1)
  have hterm_a : Complex.I * (yy d u i : ℂ) / ((d + 2 : ℕ) : ℂ) / (𝒜         n : ℂ) =
      Complex.I * ((yy d u i / 𝒜         n : ℝ) : ℂ) / ((d : ℂ) + 2) := by
    push_cast; ring
  rw [hterm_a]
  push_cast
  field_simp [hd2]
  ring

private lemma tendsto_WW_scaled (d : ℕ) (u : Fin d → ℝ) :
    Tendsto (fun n : ℕ => (𝒜         n) ^ ((d + 1) * d) * WW d ((𝒜         n)⁻¹ • u))
      atTop (𝓝 (W0 d u)) := by
  have hfac : ∀ i : Fin (d + 1), ∀ j ∈ univ.erase i,
      Tendsto (fun n : ℕ => 𝒜         n * ‖zz d ((𝒜         n)⁻¹ • u) i -
        zz d ((𝒜         n)⁻¹ • u) j‖) atTop (𝓝 |ang d u i - ang d u j|) := by
    intro i j _
    have h := ((tendsto_sqrt_mul_sin_div (ang d u i - ang d u j)).abs).const_mul (2 : ℝ)
    have hlim : 2 * |(ang d u i - ang d u j) / 2| = |ang d u i - ang d u j| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
    rw [hlim] at h
    refine h.congr fun n => ?_
    unfold zz
    rw [norm_exp_I_sub_exp_I, ang_smul, ang_smul, ← mul_sub, inv_mul_eq_div, div_div, mul_comm (𝒜         n) 2,
      abs_mul, abs_of_nonneg (ē                n)]
    ring
  have hprod : Tendsto (fun n : ℕ => ∏ i : Fin (d + 1), ∏ j ∈ univ.erase i,
      (𝒜         n * ‖zz d ((𝒜         n)⁻¹ • u) i - zz d ((𝒜         n)⁻¹ • u) j‖))
      atTop (𝓝 (W0 d u)) := by
    unfold W0
    exact tendsto_finsetProd univ fun i _ => tendsto_finsetProd (univ.erase i) fun j hj => hfac i j hj
  refine hprod.congr fun n => ?_
  unfold WW
  have h1 : ∀ i : Fin (d + 1),
      (∏ j ∈ univ.erase i, (𝒜         n * ‖zz d ((𝒜         n)⁻¹ • u) i - zz d ((𝒜         n)⁻¹ • u) j‖)) =
      (𝒜         n) ^ d * ∏ j ∈ univ.erase i, ‖zz d ((𝒜         n)⁻¹ • u) i - zz d ((𝒜         n)⁻¹ • u) j‖ := by
    intro i
    rw [𝒳                      , 𝒿                , 𝓧                        (mem_univ i),
      𝒱               , 𝒰               , 𝓑                 ]
  simp_rw [h1]
  rw [𝒳                      , 𝒿                , 𝒱               , 𝒰               ,
    ← pow_mul, mul_comm d (d + 1)]

private lemma tendsto_BB_zero (d : ℕ) (u : Fin d → ℝ) :
    Tendsto (fun n : ℕ => BB d ((𝒜         n)⁻¹ • u)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => (𝒜         n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (𝓚.comp                       tendsto_natCast_atTop_atTop)
  have hsmul : Tendsto (fun n : ℕ => (𝒜         n)⁻¹ • u) atTop (𝓝 (0 : Fin d → ℝ)) := by
    simpa using hinv.smul_const u
  have hcont : Continuous (BB d) := by
    have hang : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => ang d x i) := fun i =>
      Fin.cases continuous_const (fun m => continuous_apply m) i
    have hzz : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => zz d x i) := fun i =>
      𝓰.comp                      (continuous_const.mul (𝓁.comp                         (hang i)))
    unfold BB SS ZZ
    refine Continuous.div ?_ (continuous_finsetProd _ fun i _ => hzz i) ?_
    · exact (((continuous_finsetSum _ fun i _ => hzz i).div_const _).pow (d + 1))
    · intro x
      exact 𝓙.mpr                       fun i _ => 𝓣                   _
  have hBB0 : BB d 0 = 1 := by
    unfold BB SS ZZ zz ang
    have h0 : ∀ i : Fin (d + 1), 𝒞           (Complex.I * ((Fin.cases (0 : ℝ) (0 : Fin d → ℝ) i : ℝ) : ℂ)) = 1 := by
      intro i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp
    have hd1 : ((d + 1 : ℕ) : ℂ) ≠ 0 := 𝒸.mpr                (𝒾                d)
    simp only [h0, 𝒹               , 𝒱               , 𝒰               , nsmul_eq_mul, mul_one,
      div_self hd1, one_pow, 𝒿                , div_one]
  rw [← hBB0]
  exact hcont.continuousAt.tendsto.comp hsmul

private lemma tendsto_scaled_Jint (d : ℕ) (b : Bool) :
    let α : ℝ := if b then ((d + 1 : ℕ) * (d + 3 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) ^ 2 else 1
    Tendsto (fun n : ℕ =>
      (𝒜         n) ^ (d * (d + 2)) *
        ∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
          WW d x * (BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re)
      atTop (𝓝 (∫ u : Fin d → ℝ, W0 d u * 𝒪        (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u))) := by
  intro α
  let c : ℝ := 1 / (((d + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)
  have hc_pos : 0 < c := by positivity
  let bound : (Fin d → ℝ) → ℝ := fun u => W0 d u * 𝒪        (-(c / 4) * ∑ m : Fin d, (u m) ^ 2)
  have hbound_int : Integrable bound volume := integrable_W0_exp_sum_sq d (c / 4) (by positivity)
  let F : ℕ → (Fin d → ℝ) → ℝ := fun n u =>
    if n < 2 then 0 else
      𝕦             {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * 𝒜         n}
        (fun u => (𝒜         n) ^ ((d + 1) * d) * WW d ((𝒜         n)⁻¹ • u) *
          (BB d ((𝒜         n)⁻¹ • u) *
            (if b then QQ d ((𝒜         n)⁻¹ • u) else BB d ((𝒜         n)⁻¹ • u)) ^ (n - 1)).re) u
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := by
    intro n
    by_cases hn : n < 2
    · simp only [F, if_pos hn]; exact aestronglyMeasurable_const
    · simp only [F, if_neg hn]
      have hset : MeasurableSet {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * 𝒜         n} := by
        have : {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * 𝒜         n} =
            ⋂ i : Fin d, {u : Fin d → ℝ | |u i| ≤ Real.pi * 𝒜         n} := by
          ext u; simp
        rw [this]
        exact MeasurableSet.iInter fun i =>
          isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const |>.measurableSet
      have hcont_ang : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => ang d x i) := fun i =>
        Fin.cases continuous_const (fun m => continuous_apply m) i
      have hcont_zz : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => zz d x i) := fun i =>
        𝓰.comp                      (continuous_const.mul (𝓁.comp                         (hcont_ang i)))
      have hcont_WW : Continuous (WW d) :=
        continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
          ((hcont_zz i).sub (hcont_zz j)).norm
      have hcont_ZZ : Continuous (ZZ d) := continuous_finsetProd _ fun i _ => hcont_zz i
      have hne_ZZ : ∀ x, ZZ d x ≠ 0 := fun x =>
        𝓙.mpr                       fun i _ => 𝓣                   _
      have hcont_SS : Continuous (SS d) := continuous_finsetSum _ fun i _ => hcont_zz i
      have hcont_BB : Continuous (BB d) :=
        ((hcont_SS.div_const _).pow (d + 1)).div hcont_ZZ hne_ZZ
      have hcont_QQ : Continuous (QQ d) :=
        (continuous_finsetProd _ fun i _ => ((hcont_SS.add (hcont_zz i)).div_const _)).div hcont_ZZ hne_ZZ
      have hcont_inner : Continuous (fun u : Fin d → ℝ =>
          (𝒜         n) ^ ((d + 1) * d) * WW d ((𝒜         n)⁻¹ • u) *
            (BB d ((𝒜         n)⁻¹ • u) *
              (if b then QQ d ((𝒜         n)⁻¹ • u) else BB d ((𝒜         n)⁻¹ • u)) ^ (n - 1)).re) := by
        have hsc : Continuous (fun u : Fin d → ℝ => (𝒜         n)⁻¹ • u) := continuous_const_smul _
        refine (continuous_const.mul (hcont_WW.comp hsc)).mul ?_
        refine 𝔂.comp                     ((hcont_BB.comp hsc).mul ?_)
        cases b
        · exact (hcont_BB.comp hsc).pow (n - 1)
        · exact (hcont_QQ.comp hsc).pow (n - 1)
      exact hcont_inner.aestronglyMeasurable.indicator hset
  have hF_bd : ∀ n : ℕ, ∀ᵐ u : Fin d → ℝ ∂volume, ‖F n u‖ ≤ bound u := by
    intro n
    filter_upwards with u
    by_cases hn : n < 2
    · simp only [F, if_pos hn, norm_zero]
      exact mul_nonneg (W0_nonneg d u) (𝓠            _).le
    · simp only [F, if_neg hn]
      by_cases hu : ∀ i, |u i| ≤ Real.pi * 𝒜         n
      · rw [𝓷                    (show u ∈ {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * 𝒜         n} from hu)]
        have hn1 : 1 ≤ n := by omega
        have hsq_pos : 0 < 𝒜         n := 𝓖.mpr             (by exact_mod_cast hn1)
        set x : Fin d → ℝ := (𝒜         n)⁻¹ • u
        have hx : ∀ i, |x i| ≤ Real.pi := by
          intro i
          simp only [x, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hsq_pos]
          rw [inv_mul_le_iff₀ hsq_pos, mul_comm]
          exact hu i
        have hW : (𝒜         n) ^ ((d + 1) * d) * WW d x ≤ W0 d u := by
          calc
            (𝒜         n) ^ ((d + 1) * d) * WW d x
              ≤ (𝒜         n) ^ ((d + 1) * d) * W0 d x :=
                  mul_le_mul_of_nonneg_left (WW_le_W0 d x) (by positivity)
            _ = (𝒜         n) ^ ((d + 1) * d) * (|(𝒜         n)⁻¹| ^ ((d + 1) * d) * W0 d u) := by
                  rw [W0_smul]
            _ = W0 d u := by
                  rw [abs_of_pos (inv_pos.mpr hsq_pos), inv_pow, ← mul_assoc,
                    mul_inv_cancel₀ (pow_ne_zero _ hsq_pos.ne'), one_mul]
        have hBQ := norm_BB_and_QQ_le_exp d x hx
        have hbase : ‖if b then QQ d x else BB d x‖ ≤ 𝒪        (-(c / 2) * ∑ m : Fin d, (x m) ^ 2) := by
          cases b
          · exact hBQ.1
          · exact hBQ.2
        have hsum_x : ∑ m : Fin d, (x m) ^ 2 = (∑ m : Fin d, (u m) ^ 2) / (n : ℝ) := by
          have hterm : ∀ m : Fin d, (x m) ^ 2 = (u m) ^ 2 / (n : ℝ) := by
            intro m
            simp only [x, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, 𝓔            (𝓊               n),
              div_eq_inv_mul]
          simp_rw [hterm, ← 𝓱             ]
        have hre_bd : |(BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re| ≤
            𝒪        (-(c / 4) * ∑ m : Fin d, (u m) ^ 2) := by
          calc
            |(BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re|
              ≤ ‖BB d x * (if b then QQ d x else BB d x) ^ (n - 1)‖ := 𝖖                      _
            _ = ‖BB d x‖ * ‖if b then QQ d x else BB d x‖ ^ (n - 1) := by rw [norm_mul, norm_pow]
            _ ≤ 1 * (𝒪        (-(c / 2) * ∑ m : Fin d, (x m) ^ 2)) ^ (n - 1) :=
                  mul_le_mul (norm_BB_le_one d x)
                    (pow_le_pow_left₀ (norm_nonneg _) hbase (n - 1)) (by positivity) (by norm_num)
            _ = 𝒪        (((n - 1 : ℕ) : ℝ) * (-(c / 2) * ((∑ m : Fin d, (u m) ^ 2) / (n : ℝ)))) := by
                  rw [one_mul, ← 𝔚               , hsum_x]
            _ ≤ 𝒪        (-(c / 4) * ∑ m : Fin d, (u m) ^ 2) := by
                  apply 𝔄.mpr              
                  have hr_nn : 0 ≤ ∑ m : Fin d, (u m) ^ 2 := 𝓲                 fun _ _ => sq_nonneg _
                  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
                  have hhalf : (1 / 2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
                    rw [𝔲            hn1, 𝔳           , le_div_iff₀ (by linarith)]
                    linarith
                  have hlhs : ((n - 1 : ℕ) : ℝ) * (-(c / 2) * ((∑ m : Fin d, (u m) ^ 2) / (n : ℝ))) =
                      -(((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (c / 2 * ∑ m : Fin d, (u m) ^ 2) := by ring
                  rw [hlhs]
                  nlinarith [mul_nonneg (show 0 ≤ c / 2 by positivity) hr_nn]
        rw [𝔙               , abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (WW_nonneg d x))]
        exact mul_le_mul hW hre_bd (abs_nonneg _) (W0_nonneg d u)
      · rw [𝔁                       (show u ∉ {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * 𝒜         n} from hu), norm_zero]
        exact mul_nonneg (W0_nonneg d u) (𝓠            _).le
  have hF_lim : ∀ᵐ u : Fin d → ℝ ∂volume,
      Tendsto (fun n => F n u) atTop
        (𝓝 (W0 d u * 𝒪        (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u))) := by
    filter_upwards with u
    have hpow_lim : Tendsto (fun n : ℕ =>
        (if b then QQ d ((𝒜         n)⁻¹ • u) else BB d ((𝒜         n)⁻¹ • u)) ^ (n - 1))
        atTop (𝓝 (𝒞           (-(((d + 1 : ℕ) : ℂ) / 2) * (α : ℂ) * (VV d u : ℂ)))) := by
      cases b
      · simpa [α] using tendsto_BB_scaled d u
      · simpa [α] using tendsto_QQ_scaled d u
    have hre_lim : Tendsto (fun n : ℕ =>
        (BB d ((𝒜         n)⁻¹ • u) *
          (if b then QQ d ((𝒜         n)⁻¹ • u) else BB d ((𝒜         n)⁻¹ • u)) ^ (n - 1)).re)
        atTop (𝓝 (𝒪        (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u))) := by
      have hmul := (tendsto_BB_zero d u).mul hpow_lim
      rw [one_mul] at hmul
      have hre := 𝔂.continuousAt.tendsto.comp                     hmul
      have hval : (𝒞           (-(((d + 1 : ℕ) : ℂ) / 2) * (α : ℂ) * (VV d u : ℂ))).re =
          𝒪        (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u) := by
        have harg : -(((d + 1 : ℕ) : ℂ) / 2) * (α : ℂ) * (VV d u : ℂ) =
            ((-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u : ℝ) : ℂ) := by push_cast; ring
        rw [harg, ← 𝖆                 , 𝓻                ]
      rwa [hval] at hre
    have hprod := (tendsto_WW_scaled d u).mul hre_lim
    refine hprod.congr' ?_
    have hev_in : ∀ᶠ n : ℕ in atTop, ∀ i : Fin d, |u i| ≤ Real.pi * 𝒜         n := by
      have hall : ∀ i : Fin d, ∀ᶠ n : ℕ in atTop, |u i| ≤ Real.pi * 𝒜         n := by
        intro i
        have htop : Tendsto (fun n : ℕ => Real.pi * 𝒜         n) atTop atTop :=
          Tendsto.const_mul_atTop 𝓼          
            (𝓚.comp                       tendsto_natCast_atTop_atTop)
        exact htop.eventually_ge_atTop |u i|
      exact Filter.eventually_all.mpr hall
    filter_upwards [eventually_ge_atTop 2, hev_in] with n hn hin
    simp only [F, if_neg (show ¬n < 2 by omega),
      𝓷                    (show u ∈ {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * 𝒜         n} from hin)]
  have hdct := 𝕪                                                       bound hF_meas hbound_int hF_bd hF_lim
  refine hdct.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have hsq_pos : 0 < 𝒜         n := 𝓖.mpr             (by exact_mod_cast hn1)
  have hset_x : MeasurableSet {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} := by
    have : {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} =
        ⋂ i : Fin d, {x : Fin d → ℝ | |x i| ≤ Real.pi} := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const |>.measurableSet
  have hmeas_g : AEStronglyMeasurable
      (𝕦             {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi}
        (fun x => WW d x * (BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re)) volume := by
    have hcont_ang : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => ang d x i) := fun i =>
      Fin.cases continuous_const (fun m => continuous_apply m) i
    have hcont_zz : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => zz d x i) := fun i =>
      𝓰.comp                      (continuous_const.mul (𝓁.comp                         (hcont_ang i)))
    have hcont_WW : Continuous (WW d) :=
      continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
        ((hcont_zz i).sub (hcont_zz j)).norm
    have hcont_ZZ : Continuous (ZZ d) := continuous_finsetProd _ fun i _ => hcont_zz i
    have hne_ZZ : ∀ x, ZZ d x ≠ 0 := fun x =>
      𝓙.mpr                       fun i _ => 𝓣                   _
    have hcont_SS : Continuous (SS d) := continuous_finsetSum _ fun i _ => hcont_zz i
    have hcont_BB : Continuous (BB d) :=
      ((hcont_SS.div_const _).pow (d + 1)).div hcont_ZZ hne_ZZ
    have hcont_QQ : Continuous (QQ d) :=
      (continuous_finsetProd _ fun i _ => ((hcont_SS.add (hcont_zz i)).div_const _)).div hcont_ZZ hne_ZZ
    have hcont_g : Continuous (fun x : Fin d → ℝ =>
        WW d x * (BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re) := by
      refine hcont_WW.mul (𝔂.comp                     (hcont_BB.mul ?_))
      cases b
      · exact hcont_BB.pow (n - 1)
      · exact hcont_QQ.pow (n - 1)
    exact hcont_g.aestronglyMeasurable.indicator hset_x
  rw [← 𝕮                                hset_x,
    integral_comp_smul_pi d (𝒜         n)⁻¹ (inv_pos.mpr hsq_pos) _ hmeas_g]
  have hpow_split : (𝒜         n) ^ (d * (d + 2)) * ((𝒜         n)⁻¹) ^ d =
      (𝒜         n) ^ ((d + 1) * d) := by
    rw [show d * (d + 2) = (d + 1) * d + d by ring, pow_add, inv_pow, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero d hsq_pos.ne'), mul_one]
  rw [← mul_assoc, hpow_split, ← 𝔇                               ]
  refine 𝕯                               (Filter.Eventually.of_forall fun u => ?_)
  simp only [F, if_neg (show ¬n < 2 by omega)]
  have hiff : (∀ i : Fin d, |((𝒜         n)⁻¹ • u) i| ≤ Real.pi) ↔
      (∀ i : Fin d, |u i| ≤ Real.pi * 𝒜         n) := by
    refine forall_congr' fun i => ?_
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hsq_pos]
    rw [inv_mul_le_iff₀ hsq_pos, mul_comm]
  by_cases hu : ∀ i, |u i| ≤ Real.pi * 𝒜         n
  · rw [𝓷                    (show u ∈ {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * 𝒜         n} from hu),
      𝓷                    (show ((𝒜         n)⁻¹ • u) ∈ {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} from hiff.mpr hu)]; ring
  · rw [𝔁                       (show u ∉ {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * 𝒜         n} from hu),
      𝔁                       (show ((𝒜         n)⁻¹ • u) ∉ {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} from mt hiff.mp hu),
      mul_zero]

private theorem gaussian_comparison_generic (d : ℕ) :
    let α : ℝ := ((d + 1 : ℕ) * (d + 3 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) ^ 2
    let I (n : ℕ) (b : Bool) : ℝ :=
      (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
        WW d x * (BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re) /
        (((d + 1).factorial : ℝ) * (2 * Real.pi) ^ d)
    Tendsto (fun n => I n true / I n false) atTop (𝓝 (1 / (𝒜         α) ^ (d * (d + 2)))) := by
  intro α I
  have hα_pos : 0 < α := by positivity
  have ht := tendsto_scaled_Jint d true
  have hf := tendsto_scaled_Jint d false
  simp only [↓reduceIte] at ht
  simp only [𝕗                 , ↓reduceIte, mul_one] at hf
  set C0 : ℝ := ∫ u : Fin d → ℝ, W0 d u * 𝒪        (-(((d + 1 : ℕ) : ℝ) / 2) * VV d u)
  have hC0_pos : 0 < C0 := integral_W0_exp_VV_pos d (((d + 1 : ℕ) : ℝ) / 2) (by positivity)
  have hC1 : (∫ u : Fin d → ℝ, W0 d u * 𝒪        (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u)) =
      (1 / (𝒜         α) ^ (d * (d + 2))) * C0 := by
    let g : (Fin d → ℝ) → ℝ := fun u =>
      W0 d u * 𝒪        (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u)
    have hg_int : Integrable g volume := by
      have : g = fun u => W0 d u * 𝒪        (-((((d + 1 : ℕ) : ℝ) / 2 * α)) * VV d u) := by
        ext u; dsimp only [g]; congr 1; congr 1; ring
      rw [this]
      exact integrable_W0_exp_VV d (((d + 1 : ℕ) : ℝ) / 2 * α) (by positivity)
    rw [integral_comp_smul_pi d (𝒜         α)⁻¹ (inv_pos.mpr (𝓖.mpr             hα_pos)) g
      hg_int.aestronglyMeasurable]
    have hscale : ∀ v : Fin d → ℝ,
        g ((𝒜         α)⁻¹ • v) =
          ((𝒜         α)⁻¹) ^ ((d + 1) * d) *
            (W0 d v * 𝒪        (-(((d + 1 : ℕ) : ℝ) / 2) * VV d v)) := by
      intro v
      dsimp only [g]
      rw [W0_smul, VV_smul, abs_of_pos (inv_pos.mpr (𝓖.mpr             hα_pos))]
      simp only [inv_pow, 𝓔            hα_pos.le]
      have hcancel : -(((d + 1 : ℕ) : ℝ) / 2) * α * (α⁻¹ * VV d v) =
          -(((d + 1 : ℕ) : ℝ) / 2) * VV d v := by
        field_simp [hα_pos.ne']
      rw [hcancel]
      ring
    simp_rw [hscale, 𝔇                               ]
    rw [← mul_assoc, ← pow_add, show d + (d + 1) * d = d * (d + 2) by ring, inv_pow, one_div]
  change Tendsto _ atTop (𝓝 (∫ u : Fin d → ℝ, W0 d u * 𝒪        (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u))) at ht
  rw [hC1] at ht
  have hdiv := ht.div hf hC0_pos.ne'
  rw [mul_div_cancel_right₀ _ hC0_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hden : (((d + 1).factorial : ℝ) * (2 * Real.pi) ^ d) ≠ 0 := by positivity
  have hsq : (𝒜         n) ^ (d * (d + 2)) ≠ 0 :=
    pow_ne_zero _ (𝓖.mpr             (by exact_mod_cast hn)).ne'
  dsimp only [I]
  simp only [Pi.div_apply, 𝕗                 , ↓reduceIte]
  rw [div_div_div_cancel_right₀ hden, mul_div_mul_left _ _ hsq]

end GenericGaussian

theorem oeis_a227597_case2Proof : OMA.R_oeis_a227597_R1.H2 := by
  have h := gaussian_comparison_generic 5
  have hα : ((5 + 1 : ℕ) * (5 + 3 : ℕ) : ℝ) / ((5 + 2 : ℕ) : ℝ) ^ 2 = (48 / 49 : ℝ) := by norm_num
  have hexp : 5 * (5 + 2) = 35 := by norm_num
  dsimp only at h
  rw [hα, hexp] at h
  unfold OMA.R_oeis_a227597_R1.H2
  refine h.congr' ?_
  filter_upwards with n
  dsimp only [WW, BB, QQ, SS, ZZ, zz, ang]
  norm_num

end OMACombCase2


theorem OMA.solution : type_of% @OMA.S_oeis_a227597.main :=
  OMA.R_oeis_a227597_R1.main OMACombCase1.oeis_a227597_case1Proof OMACombCase2.oeis_a227597_case2Proof
