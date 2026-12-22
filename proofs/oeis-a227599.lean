import OMAStatements.S_oeis_a227599
import Mathlib
open Bool renaming false_eq_true → 𝕗
open Complex renaming exp → 𝒥,continuous_ofReal → 𝓀,ofReal_zero → 𝓎,exp_ne_zero → 𝓏,ofReal_sum → 𝓜,ofReal_sin → 𝓠,ofReal_cos → 𝓢,exp_mul_I → 𝓩,continuous_exp → 𝓪,exp_add → 𝓳,ofReal_re → 𝓺,ofReal_natCast → 𝓿,continuous_re → 𝔂,log → 𝔄,norm_natCast → 𝔇,exp_nat_mul → 𝔎,norm_exp_ofReal_mul_I → 𝔘,re_ofReal_mul → 𝔧,ofReal_ofNat → 𝔬,exp_int_mul → 𝔲,ofReal_pow → 𝔶,ofReal_neg → 𝔷,ofReal_mul → 𝔸,ofReal_div → 𝔹,ofReal_im → 𝕍,exp_sum → 𝕖,mul_re → 𝕚,reCLM → 𝕛,I_re → 𝕝,I_im → 𝕞,sq_norm → 𝖂,slitPlane → 𝖃,re_sum → 𝖄,reCLM_apply → 𝖅,ofReal_sub → 𝖆,ofReal_one → 𝖇,ofReal_intCast → 𝖈,ofReal_exp → 𝖉,norm_real → 𝖊,norm_ofNat → 𝖋,norm_I → 𝖌,normSq_eq_norm_sq → 𝖍,normSq_apply → 𝖎,mul_im → 𝖏,mul_conj → 𝖐,im_sum → 𝖑,hasDerivAt_log → 𝖒,exp_log → 𝖓,exp_int_mul_two_pi_mul_I → 𝖔,exp_conj → 𝖕,conj_ofReal → 𝖖,conj_I → 𝖗,add_re → 𝖘,add_im → 𝖙,abs_re_le_norm → 𝖚,I_sq → 𝖛
open Finset renaming univ → 𝒦,sum_congr → 𝒩,prod_mul_distrib → 𝒯,card_univ → 𝒳,prod_congr → 𝒴,mul_sum → 𝒵,mem_univ → 𝒶,range → 𝒷,prod_const → 𝒻,sum_add_distrib → 𝒽,sum_const → 𝒿,sum_insert → 𝓁,mem_filter → 𝓃,mem_Ico → 𝓊,prod_ne_zero_iff → 𝓐,sum_eq_zero → 𝓓,prod_nonneg → 𝓔,sum_neg_distrib → 𝓖,ne_of_mem_erase → 𝓗,mul_prod_erase → 𝓙,prod_le_prod → 𝓚,card_erase_of_mem → 𝓛,Ioi → 𝓣,sum_mul → 𝓫,sum_div → 𝓬,sum_nonneg → 𝓭,sum_sub_distrib → 𝓮,Ico → 𝓰,mem_erase → 𝓱,induction_on → 𝓵,mem_coe → 𝓷,mem_Ioi → 𝓸,mem_insert_of_mem → 𝓻,mem_sigma → 𝓽,mem_range → 𝓾,mem_Iio → 𝔈,disjoint_left → 𝔊,mem_union → 𝔗,prod_pos → 𝔜,prod_div_distrib → 𝔣,mem_insert_self → 𝔦,mem_piAntidiag → 𝔫,sum_eq_single → 𝔰,add_sum_erase → 𝔱,prod_eq_zero → 𝔵,Iio → 𝔾,sum_product → 𝕂,sum_mul_sum → 𝕃,sum_ite_eq' → 𝕄,prod_sigma' → 𝕆,prod_insert → 𝕊,prod_filter → 𝕌,sum_le_sum → 𝕒,sum_union → 𝕕,prod_pow → 𝕙,sum_sigma' → ā,sum_range_succ → Ă,sum_pow_eq_sum_piAntidiag → ă,sum_filter_add_sum_filter_not → Ą,sum_eq_sum_iff_of_le → ą,sum_comm → Ć,ssubset_iff_subset_ne → ć,single_le_sum → Ĉ,prod_union → ĉ,prod_range_succ → Ċ,prod_pow_eq_pow_sum → ċ,prod_inv_distrib → Č,prod_comm → č,prod_bij → Ď,mem_of_mem_erase → ď,induction → Đ,card_range → đ,card_lt_card → Ē,card_le_card_of_injOn → ē
open Fintype renaming card_fin → 𝒲,sum_equiv → 𝕾,card_perm → 𝕿
open Function renaming update → 𝒞,update_self → 𝒰,update_of_ne → 𝒱,comp_apply → 𝔉,onFun → 𝕽
open Int renaming castRingHom → 𝒸,cast_zero → 𝕡,cast_sum → 𝕥,cast_mul → 𝕦
open List renaming isChain_cons_cons → 𝔃,head?_cons → 𝔡,getLast?_cons_cons → 𝔪,mem_singleton → ģ,mem_cons_of_mem → Ĥ,mem_cons → ĥ,getLast?_singleton → Ħ
open Matrix renaming det_vandermonde → 𝔥,det_transpose → 𝔯,vandermonde → 𝕁,det_apply' → 𝕐,of → 𝕤,vandermonde_apply → 𝖝,transpose_apply → 𝖞,of_apply → 𝖟,det_eval_matrixOfPolynomials_eq_det_vandermonde → Ā
open MeasureTheory renaming integral_const_mul → 𝓉,tendsto_integral_of_dominated_convergence → 𝕧,integral_smul_measure → 𝕨,integral_pos_iff_support_of_nonneg → 𝕩,integral_map → 𝕪,integral_indicator → 𝕫,integral_congr_ae → 𝕬
open MvPolynomial renaming rename → 𝒾,rename_X → 𝓒,monomial → 𝓦,X_pow_eq_monomial → 𝓧,isHomogeneous_X → 𝓯,coeff → 𝓲,mem_support_iff → 𝔑,coeff_monomial → 𝔓,coeff_sum → 𝔞,coeff_X → 𝔢,notMem_support_iff → 𝕭,monomial_zero' → 𝕮,monomial_mul → 𝕯,coeff_zero → 𝕰,coeff_rename_mapDomain → 𝕱,coeff_one → 𝕲,coeff_mul → 𝕳,coeff_monomial_mul' → 𝕴,coeff_add → 𝕵,C_mul_monomial → 𝕶,C → 𝕷
open MvPolynomial.IsHomogeneous renaming sum → 𝓹,prod → 𝔨
open Nat renaming cast_ne_zero → 𝒹,succ_ne_zero → 𝓂,exists_eq_succ_of_ne_zero → 𝓆,multinomial → 𝓇,cast_nonneg → 𝓈,factorial → 𝓥,add_sub_cancel → 𝓨,succ_sub_one → 𝔀,factorial_ne_zero → 𝔍,cast_prod → 𝔔,cast_one → 𝔙,cast_zero → 𝔩,mul_comm → 𝔳,cast_sub → 𝔴,cast_mul → 𝕣
open Option.some renaming injEq → 𝓶,inj → 𝕹
open Polynomial renaming C → 𝔟,X → 𝕓,natDegree_mul → 𝕺,natDegree_X_sub_C → 𝕻,monic_X_sub_C → 𝕼
open Real renaming sqrt → 𝒜,exp → 𝒪,sin → 𝓅,cos → 𝓋,sq_sqrt → 𝓌,sqrt_pos → 𝓍,tendsto_sqrt_atTop → 𝓑,exp_pos → 𝓘,pi_pos → 𝓼,exp_le_exp → 𝔅,norm_of_nonneg → 𝔐,sqrt_mul → 𝔒,sin_nonneg_of_nonneg_of_le_pi → 𝔖,norm_eq_abs → 𝔚,exp_nat_mul → 𝔛,sin_neg → 𝔭,sin_sq_add_cos_sq → 𝔮,sin_gt_sub_cube → 𝕀,continuous_exp → 𝕎,add_one_le_exp → 𝕏,cos_two_mul' → 𝕘,sin_lt → 𝕢,sqrt_nonneg → ĕ,sqrt_eq_rpow → Ė,rpow_mul_natCast → ė,pow_div_factorial_le_exp → Ę,mul_le_sin → ę,hasDerivAt_sin → Ě,exp_sum → ě,exp_neg → Ĝ,exp_le_one_iff → ĝ,exp_add → Ğ,cos_sub → ğ,cos_neg → Ġ,cos_le_one → ġ,abs_sin_le_abs → Ģ
open Set renaming indicator_of_mem → 𝓴,indicator_of_notMem → 𝔁,PairwiseDisjoint → 𝔏,disjoint_iUnion_right → 𝔤,indicator → 𝕠


/- Combined proof assembled from the merged child components. Credits to the original authors. -/


-- Credit: @minimumnz
/-!
The exact Weyl coefficient and a comparison of two explicit compact integrals
separate the combinatorial identification from the local limit calculation.
The rectangular factorial asymptotic, its transfer, and the numerical
prefactor are proved below. The desk notes give proofs of both hypotheses.
-/
namespace OMA.R_oeis_a227599_R1

open OMA.S_oeis_a227599 Filter Finset MeasureTheory
open scoped Topology
/-- Paired rectangular Weyl integrals for sorted paths and standard tableaux. -/
def H1 : Prop :=
  let angle (x : Fin 7 → ℝ) : Fin 8 → ℝ := Fin.cases 0 x
  let z (x : Fin 7 → ℝ) (i : Fin 8) : ℂ := 𝒥           (Complex.I * angle x i)
  let S (x : Fin 7 → ℝ) := ∑ i, z x i
  let Z (x : Fin 7 → ℝ) := ∏ i, z x i
  let B (x : Fin 7 → ℝ) := (S x/8)^8/Z x
  let Q (x : Fin 7 → ℝ) := (∏ i, (S x+z x i)/9)/Z x
  let W (x : Fin 7 → ℝ) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i-z x j‖
  let I (n : ℕ) (b : Bool) : ℝ :=
    (∫ x in {x : Fin 7 → ℝ | ∀ i, |x i| ≤ Real.pi},
        W x * (B x * (if b then Q x else B x)^(n-1)).re) /
        ((𝓥             8:ℝ)*(2*Real.pi)^7)
  ∀ n : ℕ, 0 < n →
    (a n:ℝ) = 8^8 * 9^(8*(n-1)) * I n true ∧
    (((8*n).factorial:ℝ) * (∏ j ∈ range 8, (j.factorial:ℝ)) /
      ∏ j ∈ range 8, ((n+j).factorial:ℝ)) = 8^(8*n) * I n false

/-- Gaussian comparison for the two explicit trigonometric integrals. -/
def H2 : Prop :=
  let angle (x : Fin 7 → ℝ) : Fin 8 → ℝ := Fin.cases 0 x
  let z (x : Fin 7 → ℝ) (i : Fin 8) : ℂ := 𝒥           (Complex.I * angle x i)
  let S (x : Fin 7 → ℝ) := ∑ i, z x i
  let Z (x : Fin 7 → ℝ) := ∏ i, z x i
  let B (x : Fin 7 → ℝ) := (S x/8)^8/Z x
  let Q (x : Fin 7 → ℝ) := (∏ i, (S x+z x i)/9)/Z x
  let W (x : Fin 7 → ℝ) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i-z x j‖
  let I (n : ℕ) (b : Bool) : ℝ :=
    (∫ x in {x : Fin 7 → ℝ | ∀ i, |x i| ≤ Real.pi},
        W x * (B x * (if b then Q x else B x)^(n-1)).re) /
        ((𝓥             8:ℝ)*(2*Real.pi)^7)
  Tendsto (fun n => I n true / I n false) atTop (𝓝 (1 / (𝒜         (80/81:ℝ))^63))

set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227599.main := by
  classical
  intro count gaussian
  let stir (n : ℕ) : ℝ := (n.factorial:ℝ)/(𝒜         n * ((n:ℝ)/𝒪        1)^n)
  let hook (k n : ℕ) : ℝ :=
    ((k*n).factorial:ℝ) * (∏ j ∈ range k, (j.factorial:ℝ)) / ∏ j ∈ range k, ((n+j).factorial:ℝ)
  let U (k : ℕ) : ℝ :=
    𝒜         k * (∏ j ∈ range k, (j.factorial:ℝ)) / (𝒜         (2*Real.pi))^(k-1)

  have stir_lim : Tendsto stir atTop (𝓝 (𝒜         (2*Real.pi))) := by
    have ht := Stirling.tendsto_stirlingSeq_sqrt_pi.const_mul (𝒜         2)
    rw [← 𝔒             (by norm_num)] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [Stirling.stirlingSeq,stir,𝔒             (by norm_num : (0:ℝ)≤2)]
    field_simp

  have shift_ratio (j : ℕ) : Tendsto (fun n:ℕ => (n:ℝ)^j * (n.factorial:ℝ) / ((n+j).factorial:ℝ))
      atTop (𝓝 1) := by
    induction j with
    | zero => simp [𝔍                    ]
    | succ j ih =>
      have h := ih.mul (tendsto_natCast_div_add_atTop (𝕜:=ℝ) ((j:ℝ)+1))
      rw [one_mul] at h
      apply h.congr
      intro n
      rw [show n+j.succ=(n+j)+1 by omega, Nat.factorial_succ]
      push_cast
      rw [pow_succ]
      have hn : ((n+j:ℕ):ℝ)+1 ≠ 0 := by positivity
      push_cast at hn
      field_simp [𝔍                    ]
      <;> ring

  have triangle (d : ℕ) :
      (d+1)^2-1 = d + 2*(∑ j ∈ range (d+1), j) := by
    have h := sum_range_id_mul_two (d+1)
    simp only [𝓨                 ] at h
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
      rw [𝔳            n k]
    have hex : (𝒜         n)^((d+1)^2-1) = (𝒜         n)^d * ∏ j ∈ range k, (n:ℝ)^j := by
      rw [triangle, pow_add, pow_mul, 𝓌            hnP.le, ← ċ                         ]
    rw [show (d:ℝ)+1 = (k:ℝ) from by simp [k]]
    change 𝒜         k * (∏ j ∈ range k,(j.factorial:ℝ)) * (stir (k*n)/(stir n)^k) *
      (∏ j ∈ range k, ((n:ℝ)^j*(n.factorial:ℝ)/((n+j).factorial:ℝ))) =
      hook k n * (𝒜         n)^((d+1)^2-1) / (k:ℝ)^(k*n)
    rw [hex]
    simp only [stir,hook,hp,𝕣           ,𝔒             hkP.le,𝔣                      ,
      𝒯                      ,𝒻                ,đ                ,mul_pow,div_pow]
    have he : (𝒜         n)^k = (𝒜         n)^d * 𝒜         n := pow_succ _ _
    rw [he]
    field_simp
    <;> ring
  let angle (x : Fin 7 → ℝ) : Fin 8 → ℝ := Fin.cases 0 x
  let z (x : Fin 7 → ℝ) (i : Fin 8) : ℂ := 𝒥           (Complex.I * angle x i)
  let S (x : Fin 7 → ℝ) := ∑ i, z x i
  let Z (x : Fin 7 → ℝ) := ∏ i, z x i
  let B (x : Fin 7 → ℝ) := (S x/8)^8/Z x
  let Q (x : Fin 7 → ℝ) := (∏ i, (S x+z x i)/9)/Z x
  let W (x : Fin 7 → ℝ) := ∏ i, ∏ j ∈ univ.erase i, ‖z x i-z x j‖
  let I (n : ℕ) (b : Bool) : ℝ :=
    (∫ x in {x : Fin 7 → ℝ | ∀ i, |x i| ≤ Real.pi},
        W x * (B x * (if b then Q x else B x)^(n-1)).re) /
        ((𝓥             8:ℝ)*(2*Real.pi)^7)
  have hexact : ∀ n : ℕ, 0 < n →
    (a n:ℝ) = 8^8 * 9^(8*(n-1)) * I n true ∧
    (((8*n).factorial:ℝ) * (∏ j ∈ range 8, (j.factorial:ℝ)) /
      ∏ j ∈ range 8, ((n+j).factorial:ℝ)) = 8^(8*n) * I n false := count
  have hg : Tendsto (fun n => I n true / I n false) atTop (𝓝 (1 / (𝒜         (80/81:ℝ))^63)) := gaussian
  let C : ℝ := (8/9:ℝ)^8 * (U 8 * (1 / (𝒜         (80/81:ℝ))^63))
  have hU : U 8 = 𝒜         8 * 125411328000 / (𝒜         (2*Real.pi))^7 := by
    norm_num [U, Ċ                     , 𝓥            ]
  have hC : 0 < C := by dsimp only [C]; rw [hU]; positivity
  have hr : Tendsto (fun n : ℕ => hook 8 n * (𝒜         n)^63 / (8:ℝ)^(8*n))
      atTop (𝓝 (U 8)) := by
    have t := scaled_hook 7
    rw [show ((7:ℕ):ℝ)+1=8 by norm_num] at t
    exact t
  have comb := (hr.mul hg).const_mul ((8/9:ℝ)^8)
  have norm : Tendsto (fun n : ℕ => (a n:ℝ) * (𝒜         n)^63 / (9:ℝ)^(8*n))
      atTop (𝓝 C) := by
    apply comb.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨ha, hh⟩ := hexact n hn
    change hook 8 n = _ at hh
    have pos : 0 < hook 8 n := by dsimp [hook]; positivity
    have hi : I n false ≠ 0 := by
      intro h
      rw [hh,h,mul_zero] at pos
      exact (lt_irrefl _ pos)
    have hpow : (9:ℝ)^(8*n) = 9^(8*(n-1))*9^8 := by
      rw [← pow_add]
      congr 1
      omega
    try dsimp only
    rw [ha, hh, hpow]
    field_simp [hi]
    <;> ring
  have rootpow (x : ℝ) (hx : 0 ≤ x) (q : ℕ) :
      (𝒜         x ^ q)^2 = x^q := by
    rw [←pow_mul, 𝔳           , pow_mul, 𝓌            hx]
  have hp : (𝒜         Real.pi)^2=Real.pi := 𝓌            𝓼.le          
  have hconst : C = (42*𝒜         5*9^58/(8^20*10^29)) / (𝒜         Real.pi)^7 := by
    dsimp only [C]
    rw [hU, 𝔒             (by norm_num : (0:ℝ)≤2), mul_pow]
    have small : (8/9:ℝ)^8 * (𝒜         8 * 125411328000 / (𝒜         2)^7 * (1 / (𝒜         (80/81:ℝ))^63))
        = 42*𝒜         5*9^58/(8^20*10^29) := by
      apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
      simp only [mul_pow, div_pow, one_pow, rootpow 2 (by norm_num) 7, rootpow (80/81:ℝ) (by norm_num) 63,
        𝓌            (by norm_num : (0:ℝ)≤8), 𝓌            (by norm_num : (0:ℝ)≤5)]
      norm_num
    linear_combination (norm := field_simp <;> ring) (1 / (𝒜         Real.pi)^7) * small
  have rr (x : ℝ) (hx : 0≤x) (q : ℕ) : x^((q:ℝ)/2)=(𝒜         x)^q := by
    rw [Ė                , ← ė                     hx]
    congr 1
    ring
  have target (n : ℕ) : 42 * 𝒜         5 * (9 : ℝ) ^ (8 * n + 58) /
        ((8 : ℝ) ^ 20 * (10 : ℝ) ^ 29 * (n : ℝ) ^ ((63 : ℝ) / 2) * Real.pi ^ ((7 : ℝ) / 2)) =
      C * (9:ℝ)^(8*n) / (𝒜         n)^63 := by
    rw [hconst, pow_add]
    rw [← rr Real.pi 𝓼.le           7, ← rr (n:ℝ) (𝓈               n) 63]
    ring
  apply Asymptotics.isEquivalent_of_tendsto_one
  have ht := norm.div_const C
  rw [div_self hC.ne'] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  calc
    _ = (a n:ℝ) / (C*(9:ℝ)^(8*n)/(𝒜         n)^63) := by
      try dsimp only
      field_simp [hC.ne']
      <;> ring
    _ = _ := congrArg (fun x : ℝ => (a n:ℝ)/x) (target n).symm

end OMA.R_oeis_a227599_R1


namespace OMACombCase1

-- Credit: @MBimrose

-- Proof of oeis-a227599.R1.H1 (the Fin 8 / dimension-7 integration analogue).
-- Adapted from proofs/oeis-a227598.R1.H1.lean in lefttosolve2/open-math-agents PR #210053
-- (head commit dc0fed9234d0ff3562a81ae928ab67f4847cff54), by the uniform shift
-- (Fin 6, Fin 7, 7, 8) -> (Fin 7, Fin 8, 8, 9) of that dimension-7 proof.
-- Uses the cube Fourier orthogonality lemmas from desk note #1009256
-- together with an exact MvPolynomial alternating-coefficient recurrence for sorted lattice paths
-- and Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde for the rectangular hook-length count.

open MeasureTheory Set Finset MvPolynomial
open scoped BigOperators

namespace OMA_A227599_H1

/-! ### Part 1: Cube Fourier Orthogonality (following desk note #1009256) -/

private lemma integral_char (k : ℤ) :
    (∫ x in Icc (-Real.pi) Real.pi, 𝒥           ((k : ℂ) * Complex.I * (x : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [𝓼          ])]
  by_cases hk : k = 0
  · subst k
    simp
    ring
  · rw [if_neg hk, integral_exp_mul_complex (mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero)]
    have he := 𝖔                                k
    have hr : (k : ℂ) * Complex.I * (Real.pi : ℂ) =
        (k : ℂ) * Complex.I * ((-Real.pi : ℝ) : ℂ) + k * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    conv_lhs => lhs; lhs; rw [hr, 𝓳              , he, mul_one]
    simp

private lemma cube_char {d : ℕ} (k : Fin d → ℤ) :
    (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
      ∏ i, 𝒥           ((k i : ℂ) * Complex.I * (x i : ℂ))) =
      if k = 0 then (2 * Real.pi : ℂ) ^ d else 0 := by
  classical
  have box : {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} =
      Set.univ.pi (fun _ => Icc (-Real.pi) Real.pi) := by
    ext x
    simp [abs_le, Pi.le_def, forall_and]
  rw [box, volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun (i : Fin d) (x : ℝ) => 𝒥           ((k i : ℂ) * Complex.I * (x : ℂ)))]
  simp_rw [integral_char]
  by_cases hk : k = 0
  · subst k
    simp
  · rw [if_neg hk]
    obtain ⟨i, hi⟩ : ∃ i, k i ≠ 0 := by simpa [_root_.funext_iff] using hk
    exact 𝔵                   (𝒶               i) (if_neg hi)

private lemma finite_fourier_integral {d : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (k : ι → Fin d → ℤ) :
    (∫ x in {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi},
      ∑ j ∈ s, c j * ∏ i, 𝒥           ((k j i : ℂ) * Complex.I * (x i : ℂ))) =
      (∑ j ∈ s, if k j = 0 then c j else 0) * (2 * Real.pi : ℂ) ^ d := by
  classical
  have box : {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} =
      Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi) := by
    ext x
    simp [abs_le, Pi.le_def, forall_and]
  rw [integral_finsetSum, 𝓫             ]
  · apply 𝒩                rfl
    intro j _
    rw [integral_const_mul, cube_char]
    split <;> simp_all
  · intro j _
    rw [box]
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    fun_prop

/-! ### Part 2: Alternating Coefficients and the Weyl Integral Bridge -/

private noncomputable def coeffInt (F : MvPolynomial (Fin 8) ℤ) (e : Fin 8 → ℤ) : ℤ :=
  if ∀ i, 0 ≤ e i then F.coeff (Finsupp.equivFunOnFinite.symm (fun i => (e i).toNat)) else 0

private noncomputable def altCoeff (p : Fin 8 → ℕ) (F : MvPolynomial (Fin 8) ℤ) : ℤ :=
  ∑ π : Equiv.Perm (Fin 8), (Equiv.Perm.sign π : ℤ) *
    coeffInt F (fun i => (p i : ℤ) + (i : ℤ) - (π i : ℤ))

private lemma coeffInt_add (F G : MvPolynomial (Fin 8) ℤ) (e : Fin 8 → ℤ) :
    coeffInt (F + G) e = coeffInt F e + coeffInt G e := by
  unfold coeffInt
  split_ifs
  · exact 𝕵                      _ F G
  · ring

private lemma coeffInt_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 8) ℤ)
    (e : Fin 8 → ℤ) :
    coeffInt (∑ a ∈ s, f a) e = ∑ a ∈ s, coeffInt (f a) e := by
  classical
  induction s using 𝓵                   with
  | empty => simp [coeffInt]
  | insert a s ha ih =>
    rw [𝓁                 ha, coeffInt_add, ih, 𝓁                 ha]

private lemma altCoeff_add (p : Fin 8 → ℕ) (F G : MvPolynomial (Fin 8) ℤ) :
    altCoeff p (F + G) = altCoeff p F + altCoeff p G := by
  simp only [altCoeff, coeffInt_add, mul_add, 𝒽                     ]

private lemma altCoeff_sum {ι : Type*} (p : Fin 8 → ℕ) (s : Finset ι)
    (f : ι → MvPolynomial (Fin 8) ℤ) :
    altCoeff p (∑ a ∈ s, f a) = ∑ a ∈ s, altCoeff p (f a) := by
  classical
  induction s using 𝓵                   with
  | empty => simp [altCoeff, coeffInt]
  | insert a s ha ih =>
    rw [𝓁                 ha, altCoeff_add, ih, 𝓁                 ha]

private lemma coeffInt_X_pow_mul (i : Fin 8) (d : ℕ) (F : MvPolynomial (Fin 8) ℤ)
    (e : Fin 8 → ℤ) :
    coeffInt (X i ^ d * F) e = coeffInt F (𝒞               e i (e i - d)) := by
  unfold coeffInt
  by_cases h1 : ∀ j, 0 ≤ e j
  · rw [if_pos h1]
    by_cases h2 : ∀ j, 0 ≤ 𝒞               e i (e i - d) j
    · rw [if_pos h2]
      have hdi : (d : ℤ) ≤ e i := by
        have := h2 i
        simp only [𝒰                   ] at this
        omega
      let m1 : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (e j).toNat)
      let m2 : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm
        (fun j => (𝒞               e i (e i - d) j).toNat)
      have hm : m1 = Finsupp.single i d + m2 := by
        ext j
        change (e j).toNat = (Finsupp.single i d j) + (𝒞               e i (e i - d) j).toNat
        by_cases hj : j = i
        · subst hj
          simp only [Finsupp.single_eq_same, 𝒰                   ]
          have h1i := h1 j
          omega
        · simp [hj]
      change 𝓲                  m1 (X i ^ d * F) = 𝓲                  m2 F
      rw [𝓧                             , hm, 𝕴                               ]
      simp
    · rw [if_neg h2]
      have hlt : e i < d := by
        by_contra hge
        push Not at hge
        apply h2
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [𝒰                   ]
          omega
        · rw [𝒱                     hj]
          exact h1 j
      rw [show X i ^ d = 𝓦                     (Finsupp.single i d) (1 : ℤ) by
            rw [𝓧                             ]]
      rw [𝕳                     ]
      apply 𝓓                 
      intro x hx
      rcases x with ⟨x1, x2⟩
      rw [𝔓                          ]
      split_ifs with hx1
      · simp only at hx1
        subst hx1
        have hsum : Finsupp.single i d + x2 = Finsupp.equivFunOnFinite.symm (fun j => (e j).toNat) := by
          simpa using hx
        have hle_i := congrArg (fun f => f i) hsum
        simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle_i
        change d + x2 i = (e i).toNat at hle_i
        have h1i := h1 i
        omega
      · simp
  · rw [if_neg h1]
    rw [if_neg]
    intro h2
    apply h1
    intro j
    have hj2 := h2 j
    by_cases hj : j = i
    · subst hj
      simp only [𝒰                   ] at hj2
      omega
    · rwa [𝒱                     hj] at hj2

private lemma coeffInt_rename (τ : Equiv.Perm (Fin 8)) (F : MvPolynomial (Fin 8) ℤ)
    (e : Fin 8 → ℤ) :
    coeffInt (𝒾                   τ F) e = coeffInt F (e ∘ τ) := by
  unfold coeffInt
  have hiff : (∀ i, 0 ≤ e i) ↔ (∀ i, 0 ≤ (e ∘ τ) i) :=
    ⟨fun h i => h (τ i), fun h i => by simpa using h (τ⁻¹ i)⟩
  by_cases h : ∀ i, 0 ≤ e i
  · rw [if_pos h, if_pos (hiff.mp h)]
    have hmap : Finsupp.equivFunOnFinite.symm (fun i => (e i).toNat) =
        Finsupp.mapDomain τ (Finsupp.equivFunOnFinite.symm (fun i => ((e ∘ τ) i).toNat)) := by
      ext j
      rw [Finsupp.mapDomain_equiv_apply]
      change (e j).toNat = (e (τ (τ⁻¹ j))).toNat
      simp
    rw [hmap, 𝕱                                   τ τ.injective]
  · rw [if_neg h, if_neg (mt hiff.mpr h)]

private lemma coeffInt_rename_eq (τ : Equiv.Perm (Fin 8)) (F : MvPolynomial (Fin 8) ℤ)
    (hF : 𝒾                   τ F = F) (e : Fin 8 → ℤ) :
    coeffInt F (e ∘ τ) = coeffInt F e := by
  rw [← coeffInt_rename, hF]

private def angle7 (x : Fin 7 → ℝ) : Fin 8 → ℝ := Fin.cases 0 x
private noncomputable def z7 (x : Fin 7 → ℝ) (i : Fin 8) : ℂ := 𝒥           (Complex.I * angle7 x i)
private noncomputable def Z7 (x : Fin 7 → ℝ) : ℂ := ∏ i : Fin 8, z7 x i
private noncomputable def W7 (x : Fin 7 → ℝ) : ℝ :=
  ∏ i : Fin 8, ∏ j ∈ 𝒦.erase           i, ‖z7 x i - z7 x j‖

private lemma z7_zpow (x : Fin 7 → ℝ) (i : Fin 8) (m : ℤ) :
    (z7 x i) ^ m = 𝒥           ((m : ℂ) * Complex.I * (angle7 x i : ℂ)) := by
  unfold z7
  rw [← 𝔲                  ]
  congr 1
  ring

private lemma z7_pow (x : Fin 7 → ℝ) (i : Fin 8) (m : ℕ) :
    (z7 x i) ^ m = 𝒥           ((m : ℂ) * Complex.I * (angle7 x i : ℂ)) := by
  simpa using z7_zpow x i (m : ℤ)

private lemma z7_conj (x : Fin 7 → ℝ) (i : Fin 8) :
    starRingEnd ℂ (z7 x i) = (z7 x i) ^ (-1 : ℤ) := by
  unfold z7
  rw [← 𝖕               , map_mul, 𝖗             , 𝖖                  ]
  rw [← 𝔲                  ]
  congr 1
  push_cast
  ring

private lemma z7_ne_zero (x : Fin 7 → ℝ) (i : Fin 8) : z7 x i ≠ 0 :=
  𝓏                   _

private lemma W7_eq_norm_sq_vandermonde (x : Fin 7 → ℝ) :
    (W7 x : ℂ) =
      ∑ σ : Equiv.Perm (Fin 8), ∑ τ : Equiv.Perm (Fin 8),
        ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i : Fin 8, (z7 x i) ^ ((σ i : ℤ) - (τ i : ℤ)) := by
  let V : ℂ := ∏ i : Fin 8, ∏ j ∈ 𝓣          i, (z7 x j - z7 x i)
  have hW : W7 x = ‖V‖ ^ 2 := by
    have hsplit : ∀ i : Fin 8,
        ∏ j ∈ 𝒦.erase           i, ‖z7 x i - z7 x j‖ =
          (∏ j ∈ 𝔾          i, ‖z7 x i - z7 x j‖) *
          (∏ j ∈ 𝓣          i, ‖z7 x i - z7 x j‖) := by
      intro i
      rw [← ĉ                ]
      · congr 1
        ext j
        simp only [𝓱               , 𝒶              , and_true, 𝔗               ,
          𝔈             , 𝓸             ]
        exact ne_iff_lt_or_gt
      · rw [𝔊                   ]
        intro j hj1 hj2
        simp only [𝔈             , 𝓸             ] at hj1 hj2
        exact lt_asymm hj1 hj2
    have hW1 : W7 x = (∏ i : Fin 8, ∏ j ∈ 𝔾          i, ‖z7 x i - z7 x j‖) *
        (∏ i : Fin 8, ∏ j ∈ 𝓣          i, ‖z7 x i - z7 x j‖) := by
      unfold W7
      simp_rw [hsplit, 𝒯                      ]
    have hswap : (∏ i : Fin 8, ∏ j ∈ 𝔾          i, ‖z7 x i - z7 x j‖) =
        ∏ i : Fin 8, ∏ j ∈ 𝓣          i, ‖z7 x j - z7 x i‖ := by
      rw [𝕆                 , 𝕆                 ]
      refine Ď               (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [𝓽               , 𝒶              , 𝔈             , 𝓸             , true_and] at hp ⊢
        exact hp
      · intro p1 _ p2 _ h
        cases p1; cases p2
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        simp [h.1, h.2]
      · intro q hq
        refine ⟨⟨q.2, q.1⟩, ?_, rfl⟩
        simp only [𝓽               , 𝒶              , 𝔈             , 𝓸             , true_and] at hq ⊢
        exact hq
      · intro p _
        rfl
    have hrev : (∏ i : Fin 8, ∏ j ∈ 𝓣          i, ‖z7 x i - z7 x j‖) =
        ∏ i : Fin 8, ∏ j ∈ 𝓣          i, ‖z7 x j - z7 x i‖ := by
      apply 𝒴                 rfl
      intro i _
      apply 𝒴                 rfl
      intro j _
      exact norm_sub_rev _ _
    rw [hW1, hswap, hrev, ← sq]
    simp only [V, norm_prod]
  have hVc : (W7 x : ℂ) = V * starRingEnd ℂ V := by
    rw [hW]
    have hmul := 𝖐                V
    rw [𝖍                        ] at hmul
    exact hmul.symm
  have hVdet : V = ∑ σ : Equiv.Perm (Fin 8),
      (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin 8, (z7 x i) ^ (σ i : ℕ) := by
    have hv := 𝔥                      (z7 x)
    have hdet : (𝕁                  (z7 x)).det =
        ∑ σ : Equiv.Perm (Fin 8), (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin 8, (z7 x i) ^ (σ i : ℕ) := by
      rw [← 𝔯                   , 𝕐                ]
      apply 𝒩                rfl
      intro σ _
      simp [𝖝                       ]
    rw [← hdet, hv]
  have hVconj : starRingEnd ℂ V = ∑ τ : Equiv.Perm (Fin 8),
      (Equiv.Perm.sign τ : ℂ) * ∏ i : Fin 8, (z7 x i) ^ (-(τ i : ℤ)) := by
    rw [hVdet, map_sum]
    apply 𝒩                rfl
    intro τ _
    rw [map_mul, map_intCast, map_prod]
    congr 1
    apply 𝒴                 rfl
    intro i _
    rw [map_pow, z7_conj, ← zpow_natCast, ← zpow_mul]
    congr 1
    ring
  rw [hVc, hVconj, hVdet, 𝓫             ]
  apply 𝒩                rfl
  intro σ _
  rw [𝒵             ]
  apply 𝒩                rfl
  intro τ _
  push_cast
  have hprod : (∏ i : Fin 8, (z7 x i) ^ (σ i : ℕ)) * (∏ i : Fin 8, (z7 x i) ^ (-(τ i : ℤ))) =
      ∏ i : Fin 8, (z7 x i) ^ ((σ i : ℤ) - (τ i : ℤ)) := by
    rw [← 𝒯                      ]
    apply 𝒴                 rfl
    intro i _
    rw [← zpow_natCast, ← zpow_add₀ (z7_ne_zero x i), sub_eq_add_neg]
  calc
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin 8, (z7 x i) ^ (σ i : ℕ)) *
        (((Equiv.Perm.sign τ : ℤ) : ℂ) * ∏ i : Fin 8, (z7 x i) ^ (-(τ i : ℤ)))
      = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ((∏ i : Fin 8, (z7 x i) ^ (σ i : ℕ)) * (∏ i : Fin 8, (z7 x i) ^ (-(τ i : ℤ)))) := by ring
    _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i : Fin 8, (z7 x i) ^ ((σ i : ℤ) - (τ i : ℤ)) := by rw [hprod]

private lemma prod_z7_zpow (x : Fin 7 → ℝ) (e : Fin 8 → ℤ) :
    (∏ i : Fin 8, (z7 x i) ^ (e i)) =
      ∏ j : Fin 7, 𝒥           ((e (Fin.succ j) : ℂ) * Complex.I * (x j : ℂ)) := by
  rw [Fin.prod_univ_succ]
  have h0 : (z7 x 0) ^ (e 0) = 1 := by
    rw [z7_zpow]
    simp [angle7]
  rw [h0, one_mul]
  apply 𝒴                 rfl
  intro j _
  rw [z7_zpow]
  simp [angle7]

private lemma weyl_integral_bridge (n : ℕ) (F : MvPolynomial (Fin 8) ℤ)
    (hHom : ∀ α ∈ F.support, ∑ i : Fin 8, α i = 8 * n)
    (hSym : ∀ τ : Equiv.Perm (Fin 8), 𝒾                   τ F = F) :
    (∫ x in {x : Fin 7 → ℝ | ∀ i, |x i| ≤ Real.pi},
        W7 x * (MvPolynomial.eval₂ (𝒸               ℂ) (z7 x) F / (Z7 x) ^ n).re) /
      ((𝓥             8 : ℝ) * (2 * Real.pi) ^ 7) =
      (altCoeff (fun _ => n) F : ℝ) := by
  classical
  let box : Set (Fin 7 → ℝ) := {x : Fin 7 → ℝ | ∀ i, |x i| ≤ Real.pi}
  let idx : Finset (Equiv.Perm (Fin 8) × Equiv.Perm (Fin 8) × (Fin 8 →₀ ℕ)) :=
    𝒦           ×ˢ (𝒦           ×ˢ F.support)
  let c : Equiv.Perm (Fin 8) × Equiv.Perm (Fin 8) × (Fin 8 →₀ ℕ) → ℂ := fun t =>
    ((Equiv.Perm.sign t.1 * Equiv.Perm.sign t.2.1 * F.coeff t.2.2 : ℤ) : ℂ)
  let k : Equiv.Perm (Fin 8) × Equiv.Perm (Fin 8) × (Fin 8 →₀ ℕ) → Fin 7 → ℤ := fun t j =>
    (t.2.2 (Fin.succ j) : ℤ) + (t.1 (Fin.succ j) : ℤ) - (t.2.1 (Fin.succ j) : ℤ) - (n : ℤ)
  have hexpand : ∀ x : Fin 7 → ℝ,
      (W7 x : ℂ) * (MvPolynomial.eval₂ (𝒸               ℂ) (z7 x) F / (Z7 x) ^ n) =
        ∑ t ∈ idx, c t * ∏ j : Fin 7, 𝒥           ((k t j : ℂ) * Complex.I * (x j : ℂ)) := by
    intro x
    rw [W7_eq_norm_sq_vandermonde, MvPolynomial.eval₂_eq']
    have hZ : ((Z7 x) ^ n)⁻¹ = ∏ i : Fin 8, (z7 x i) ^ (-(n : ℤ)) := by
      unfold Z7
      rw [← 𝕙              , ← Č                      ]
      apply 𝒴                 rfl
      intro i _
      rw [zpow_neg, zpow_natCast]
    rw [div_eq_mul_inv, hZ]
    rw [𝓫             ]
    simp_rw [𝓫             , 𝒵             ]
    simp only [idx, 𝕂                 ]
    apply 𝒩                rfl
    intro σ _
    apply 𝒩                rfl
    intro τ _
    apply 𝒩                rfl
    intro α _
    simp only [c, k, 𝕦           , eq_intCast]
    rw [← prod_z7_zpow x (fun i => (α i : ℤ) + (σ i : ℤ) - (τ i : ℤ) - (n : ℤ))]
    have hprod :
        (∏ i : Fin 8, (z7 x i) ^ ((σ i : ℤ) - (τ i : ℤ))) *
        ((∏ i : Fin 8, (z7 x i) ^ (α i : ℕ)) * (∏ i : Fin 8, (z7 x i) ^ (-(n : ℤ)))) =
        ∏ i : Fin 8, (z7 x i) ^ ((α i : ℤ) + (σ i : ℤ) - (τ i : ℤ) - (n : ℤ)) := by
      rw [← 𝒯                      , ← 𝒯                      ]
      apply 𝒴                 rfl
      intro i _
      rw [← zpow_natCast, ← zpow_add₀ (z7_ne_zero x i), ← zpow_add₀ (z7_ne_zero x i)]
      congr 1
      ring
    calc
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (∏ i : Fin 8, (z7 x i) ^ ((σ i : ℤ) - (τ i : ℤ))) *
          ((((F.coeff α : ℤ) : ℂ) * ∏ i : Fin 8, (z7 x i) ^ (α i : ℕ)) *
            ∏ i : Fin 8, (z7 x i) ^ (-(n : ℤ)))
        = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((F.coeff α : ℤ) : ℂ) *
            ((∏ i : Fin 8, (z7 x i) ^ ((σ i : ℤ) - (τ i : ℤ))) *
              ((∏ i : Fin 8, (z7 x i) ^ (α i : ℕ)) *
                ∏ i : Fin 8, (z7 x i) ^ (-(n : ℤ)))) := by ring
      _ = ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) * ((F.coeff α : ℤ) : ℂ) *
            ∏ i : Fin 8, (z7 x i) ^ ((α i : ℤ) + (σ i : ℤ) - (τ i : ℤ) - (n : ℤ)) := by
          rw [hprod]
  have hint_c : IntegrableOn (fun x => (W7 x : ℂ) *
      (MvPolynomial.eval₂ (𝒸               ℂ) (z7 x) F / (Z7 x) ^ n)) box volume := by
    have hbox : box = Set.Icc (fun _ => -Real.pi) (fun _ => Real.pi) := by
      ext x
      simp [box, abs_le, Pi.le_def, forall_and]
    rw [hbox]
    have hcont : Continuous (fun x => (W7 x : ℂ) *
        (MvPolynomial.eval₂ (𝒸               ℂ) (z7 x) F / (Z7 x) ^ n)) := by
      simp_rw [hexpand]
      fun_prop
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hre : (∫ x in box, W7 x *
      (MvPolynomial.eval₂ (𝒸               ℂ) (z7 x) F / (Z7 x) ^ n).re) =
      (∫ x in box, (W7 x : ℂ) *
        (MvPolynomial.eval₂ (𝒸               ℂ) (z7 x) F / (Z7 x) ^ n)).re := by
    have hpt : ∀ x, W7 x * (MvPolynomial.eval₂ (𝒸               ℂ) (z7 x) F / (Z7 x) ^ n).re =
        𝕛             ((W7 x : ℂ) *
          (MvPolynomial.eval₂ (𝒸               ℂ) (z7 x) F / (Z7 x) ^ n)) := by
      intro x
      simp [𝖅                  , 𝕚             ]
    simp_rw [hpt]
    exact 𝕛.integral_comp_comm             hint_c
  have hval_c : (∫ x in box, (W7 x : ℂ) *
      (MvPolynomial.eval₂ (𝒸               ℂ) (z7 x) F / (Z7 x) ^ n)) =
      (((𝓥             8 : ℤ) * altCoeff (fun _ => n) F : ℤ) : ℂ) * (2 * Real.pi : ℂ) ^ 7 := by
    simp_rw [hexpand]
    rw [finite_fourier_integral idx c k]
    congr 1
    simp only [idx, 𝕂                 ]
    have hinner : ∀ σ τ : Equiv.Perm (Fin 8),
        (∑ α ∈ F.support, if k (σ, τ, α) = 0 then c (σ, τ, α) else 0) =
          ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
            (coeffInt F (fun i => (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) : ℂ) := by
      intro σ τ
      have hcond : ∀ α ∈ F.support,
          k (σ, τ, α) = 0 ↔ ∀ i : Fin 8, (α i : ℤ) = (n : ℤ) + (τ i : ℤ) - (σ i : ℤ) := by
        intro α hα
        constructor
        · intro hk
          have hsucc : ∀ j : Fin 7,
              (α (Fin.succ j) : ℤ) = (n : ℤ) + (τ (Fin.succ j) : ℤ) - (σ (Fin.succ j) : ℤ) := by
            intro j
            have hj := congrFun hk j
            simp only [k, Pi.zero_apply] at hj
            omega
          have hsum_α : ∑ i : Fin 8, (α i : ℤ) = 8 * (n : ℤ) := by
            have := hHom α hα
            exact_mod_cast this
          have hsum_σ : ∑ i : Fin 8, (σ i : ℤ) = ∑ i : Fin 8, (i : ℤ) :=
            Equiv.sum_comp σ (fun i : Fin 8 => (i : ℤ))
          have hsum_τ : ∑ i : Fin 8, (τ i : ℤ) = ∑ i : Fin 8, (i : ℤ) :=
            Equiv.sum_comp τ (fun i : Fin 8 => (i : ℤ))
          have hsum_e : ∑ i : Fin 8, ((α i : ℤ) + (σ i : ℤ) - (τ i : ℤ) - (n : ℤ)) = 0 := by
            simp only [𝓮                     , 𝒽                     , 𝒿               ,
              𝒳               , 𝒲               , nsmul_eq_mul]
            omega
          rw [Fin.sum_univ_succ] at hsum_e
          have hrest : ∑ j : Fin 7,
              ((α (Fin.succ j) : ℤ) + (σ (Fin.succ j) : ℤ) - (τ (Fin.succ j) : ℤ) - (n : ℤ)) = 0 := by
            apply 𝓓                 
            intro j _
            have := hsucc j
            omega
          have h0 : (α 0 : ℤ) = (n : ℤ) + (τ 0 : ℤ) - (σ 0 : ℤ) := by omega
          intro i
          refine Fin.cases h0 hsucc i
        · intro hall
          ext j
          simp only [k, Pi.zero_apply]
          have := hall (Fin.succ j)
          omega
      have hsum_eq :
          (∑ α ∈ F.support, if k (σ, τ, α) = 0 then c (σ, τ, α) else 0) =
            ∑ α ∈ F.support, if (∀ i : Fin 8, (α i : ℤ) = (n : ℤ) + (τ i : ℤ) - (σ i : ℤ))
              then c (σ, τ, α) else 0 := by
        apply 𝒩                rfl
        intro α hα
        rw [if_congr (hcond α hα) rfl rfl]
      rw [hsum_eq]
      unfold coeffInt
      by_cases hnn : ∀ i : Fin 8, 0 ≤ (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)
      · rw [if_pos hnn]
        let α0 : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm
          (fun i => ((n : ℤ) + (τ i : ℤ) - (σ i : ℤ)).toNat)
        have hα0_eq : ∀ α : Fin 8 →₀ ℕ,
            (∀ i : Fin 8, (α i : ℤ) = (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) ↔ α = α0 := by
          intro α
          constructor
          · intro h
            ext i
            have hi := h i
            have hnni := hnn i
            change α i = ((n : ℤ) + (τ i : ℤ) - (σ i : ℤ)).toNat
            omega
          · rintro rfl i
            have hnni := hnn i
            change (((n : ℤ) + (τ i : ℤ) - (σ i : ℤ)).toNat : ℤ) = (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)
            omega
        simp_rw [hα0_eq]
        rw [𝕄                 ]
        by_cases hmem : α0 ∈ F.support
        · rw [if_pos hmem]
          simp [c, α0]
        · rw [if_neg hmem]
          have hc0 : F.coeff α0 = 0 := 𝕭.mp                               hmem
          change 0 = ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) * ((F.coeff α0 : ℤ) : ℂ)
          rw [hc0]
          simp
      · rw [if_neg hnn]
        simp only [𝕡            , mul_zero]
        apply 𝓓                 
        intro α _
        rw [if_neg]
        intro h
        apply hnn
        intro i
        rw [← h i]
        exact Int.natCast_nonneg _
    have hsum_st :
        (∑ σ : Equiv.Perm (Fin 8), ∑ τ : Equiv.Perm (Fin 8),
          ∑ α ∈ F.support, if k (σ, τ, α) = 0 then c (σ, τ, α) else 0) =
        ∑ τ : Equiv.Perm (Fin 8), ∑ σ : Equiv.Perm (Fin 8),
          ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
            (coeffInt F (fun i => (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) : ℂ) := by
      rw [Ć              ]
      apply 𝒩                rfl
      intro τ _
      apply 𝒩                rfl
      intro σ _
      exact hinner σ τ
    rw [hsum_st]
    have htau : ∀ τ : Equiv.Perm (Fin 8),
        (∑ σ : Equiv.Perm (Fin 8),
          ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
            (coeffInt F (fun i => (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) : ℂ)) =
          (altCoeff (fun _ => n) F : ℂ) := by
      intro τ
      rw [altCoeff, 𝕥           ]
      refine 𝕾                 (Equiv.mulRight τ).symm _ _ ?_
      intro σ
      let π : Equiv.Perm (Fin 8) := σ * τ⁻¹
      change ((Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) : ℂ) *
          (coeffInt F (fun i => (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) : ℂ) =
        (((Equiv.Perm.sign π : ℤ) * coeffInt F (fun i => (n : ℤ) + (i : ℤ) - (π i : ℤ)) : ℤ) : ℂ)
      have hsgn : (Equiv.Perm.sign σ * Equiv.Perm.sign τ : ℤ) = (Equiv.Perm.sign π : ℤ) := by
        have h1 : σ = π * τ := by simp [π]
        rw [h1, map_mul]
        have hsq : ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ)) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
        calc
          ((Equiv.Perm.sign π * Equiv.Perm.sign τ : ℤˣ) : ℤ) * (Equiv.Perm.sign τ : ℤ)
            = (Equiv.Perm.sign π : ℤ) * ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ)) := by
                push_cast; ring
          _ = (Equiv.Perm.sign π : ℤ) := by rw [hsq, mul_one]
      have hcoeff : coeffInt F (fun i => (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) =
          coeffInt F (fun i => (n : ℤ) + (i : ℤ) - (π i : ℤ)) := by
        have heq : (fun i => (n : ℤ) + (τ i : ℤ) - (σ i : ℤ)) =
            (fun j : Fin 8 => (n : ℤ) + (j : ℤ) - (π j : ℤ)) ∘ τ := by
          ext i
          simp [π]
        rw [heq]
        exact coeffInt_rename_eq τ F (hSym τ) _
      rw [hsgn, hcoeff]
      push_cast
      rfl
    simp_rw [htau]
    rw [𝒿               , 𝒳               , 𝕿                , 𝒲               ]
    simp [nsmul_eq_mul]
  rw [hre, hval_c]
  have hpi : (2 * Real.pi : ℂ) ^ 7 = (((2 * Real.pi) ^ 7 : ℝ) : ℂ) := by push_cast; rfl
  rw [hpi, ← 𝖈                     , ← 𝔸                 , 𝓺                ]
  push_cast
  have hfac : (𝓥             8 : ℝ) ≠ 0 := by positivity
  have hpi6 : (2 * Real.pi) ^ 7 ≠ 0 := by positivity
  field_simp

/-! ### Part 3: Combinatorial Path Count Recurrence and Polynomial Identity -/

private noncomputable def SPoly : MvPolynomial (Fin 8) ℤ := ∑ i : Fin 8, X i

private noncomputable def Phi : ℕ → MvPolynomial (Fin 8) ℤ → MvPolynomial (Fin 8) ℤ
  | 0, _ => 1
  | m + 1, x => SPoly * (SPoly + x) ^ m

private noncomputable def PPoly (p : Fin 8 → ℕ) : MvPolynomial (Fin 8) ℤ :=
  ∏ i : Fin 8, Phi (p i) (X i)

private lemma SPoly_rename (τ : Equiv.Perm (Fin 8)) :
    𝒾                   τ SPoly = SPoly := by
  unfold SPoly
  rw [map_sum]
  simp_rw [𝓒                    ]
  exact Equiv.sum_comp τ (fun i : Fin 8 => (X i : MvPolynomial (Fin 8) ℤ))

private lemma SPoly_ne_zero : SPoly ≠ 0 := by
  intro h
  have h0 := congrArg (𝓲                  (Finsupp.single (0 : Fin 8) 1)) h
  rw [SPoly, 𝔞                     , 𝕰                      ] at h0
  rw [𝔰                    (0 : Fin 8)] at h0
  · simp [𝔢                   ] at h0
  · intro b _ hb
    rw [𝔢                   ]
    rw [if_neg]
    intro heq
    have := congrArg (fun f => f b) heq
    simp [hb] at this
  · intro hmem
    exact (hmem (𝒶               _)).elim

private lemma phi_geom_sum (m : ℕ) (hm : 1 ≤ m) (x : MvPolynomial (Fin 8) ℤ) :
    ∑ q ∈ 𝒷            m, Phi q x * x ^ (m - q) = x * (SPoly + x) ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := 𝓆                             (by omega : m ≠ 0)
  induction k with
  | zero =>
    simp [Phi]
  | succ k ih =>
    rw [Ă                    ]
    have hshift : ∑ q ∈ 𝒷            (k + 1), Phi q x * x ^ (k + 2 - q) =
        x * ∑ q ∈ 𝒷            (k + 1), Phi q x * x ^ (k + 1 - q) := by
      rw [𝒵             ]
      apply 𝒩                rfl
      intro q hq
      have hqk : q < k + 1 := 𝓾.mp                hq
      have hexp : k + 2 - q = (k + 1 - q) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hshift, ih (by omega)]
    simp only [𝔀               , Phi]
    have hexp : k + 1 + 1 - (k + 1) = 1 := by omega
    rw [hexp, pow_one, pow_succ]
    ring

private lemma altCoeff_X_mul_vanish (p : Fin 8 → ℕ) (hp : Monotone p) (i : Fin 8)
    (hpi : p i = 0) (Q : MvPolynomial (Fin 8) ℤ) :
    altCoeff p (X i * Q) = 0 := by
  unfold altCoeff
  apply 𝓓                 
  intro π _
  have hzero : coeffInt (X i * Q) (fun j => (p j : ℤ) + (j : ℤ) - (π j : ℤ)) = 0 := by
    have hpow : X i * Q = X i ^ 1 * Q := by simp
    rw [hpow, coeffInt_X_pow_mul]
    unfold coeffInt
    rw [if_neg]
    intro hall
    have hle_j : ∀ j : Fin 8, j.1 ≤ i.1 → (π j).1 ≤ j.1 := by
      intro j hj
      have hpj : p j = 0 := by
        have hle := hp (show j ≤ i from hj)
        omega
      have hnn := hall j
      by_cases hji : j = i
      · subst hji
        simp only [𝒰                   , hpj, 𝔩            , zero_add, 𝔙           ] at hnn
        omega
      · simp only [𝒱                     hji, hpj, 𝔩            , zero_add] at hnn
        omega
    have hlt_i : (π i).1 < i.1 := by
      have hnn := hall i
      simp only [𝒰                   , hpi, 𝔩            , zero_add, 𝔙           ] at hnn
      omega
    let S : Finset (Fin 8) := 𝒦.filter           (fun j : Fin 8 => j.1 ≤ i.1)
    let T : Finset (Fin 8) := 𝒦.filter           (fun j : Fin 8 => j.1 < i.1)
    have hmaps : Set.MapsTo π S T := by
      intro j hj
      simp only [S, T, 𝓷             , 𝓃                , 𝒶              , true_and] at hj ⊢
      by_cases hji : j = i
      · subst hji; exact hlt_i
      · have hlt : j.1 < i.1 := by omega
        have := hle_j j hj
        omega
    have hcard : S.card ≤ T.card := ē                            π hmaps π.injective.injOn
    have hST : T ⊂ S := by
      rw [ć                           ]
      refine ⟨?_, ?_⟩
      · intro j hj
        simp only [S, T, 𝓃                , 𝒶              , true_and] at hj ⊢
        omega
      · intro heq
        have hiS : i ∈ S := by simp [S]
        rw [← heq] at hiS
        simp [T] at hiS
    have := Ē                   hST
    omega
  rw [hzero, mul_zero]

private lemma altCoeff_swap_vanish (p : Fin 8 → ℕ) (i j : Fin 8) (hij : i ≠ j)
    (d : ℕ) (R : MvPolynomial (Fin 8) ℤ)
    (hR : 𝒾                   (Equiv.swap i j) R = R)
    (heq : (p i : ℤ) + (i : ℤ) - (d : ℤ) = (p j : ℤ) + (j : ℤ)) :
    altCoeff p (X i ^ d * R) = 0 := by
  let τ : Equiv.Perm (Fin 8) := Equiv.swap i j
  have hterm : ∀ π : Equiv.Perm (Fin 8),
      (Equiv.Perm.sign π : ℤ) *
          coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - (π k : ℤ)) =
        - ((Equiv.Perm.sign (π * τ) : ℤ) *
          coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - ((π * τ) k : ℤ))) := by
    intro π
    have hsgn : (Equiv.Perm.sign (π * τ) : ℤ) = -(Equiv.Perm.sign π : ℤ) := by
      rw [map_mul, Equiv.Perm.sign_swap hij]
      push_cast
      ring
    rw [hsgn]
    rw [coeffInt_X_pow_mul, coeffInt_X_pow_mul]
    have hβ : 𝒞               (fun k => (p k : ℤ) + (k : ℤ) - ((π * τ) k : ℤ)) i
        ((p i : ℤ) + (i : ℤ) - ((π * τ) i : ℤ) - (d : ℤ)) =
      (𝒞               (fun k => (p k : ℤ) + (k : ℤ) - (π k : ℤ)) i
        ((p i : ℤ) + (i : ℤ) - (π i : ℤ) - (d : ℤ))) ∘ τ := by
      ext k
      by_cases hki : k = i
      · subst hki
        simp only [𝒰                   , 𝔉                  , τ, Equiv.Perm.mul_apply,
          Equiv.swap_apply_left]
        rw [𝒱                     hij.symm]
        omega
      · rw [𝒱                     hki]
        by_cases hkj : k = j
        · subst hkj
          simp only [𝔉                  , τ, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
            𝒰                   ]
          omega
        · simp only [𝔉                  , τ, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hki hkj, 𝒱                     hki]
    rw [hβ, coeffInt_rename_eq τ R hR]
    ring
  have hneg : altCoeff p (X i ^ d * R) = - altCoeff p (X i ^ d * R) := by
    unfold altCoeff
    calc
      ∑ π : Equiv.Perm (Fin 8), (Equiv.Perm.sign π : ℤ) *
          coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - (π k : ℤ))
        = ∑ π : Equiv.Perm (Fin 8), - ((Equiv.Perm.sign (π * τ) : ℤ) *
            coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - ((π * τ) k : ℤ))) := by
            apply 𝒩                rfl; intro π _; exact hterm π
      _ = - ∑ π : Equiv.Perm (Fin 8), (Equiv.Perm.sign (π * τ) : ℤ) *
            coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - ((π * τ) k : ℤ)) := by
            rw [𝓖                     ]
      _ = - ∑ π : Equiv.Perm (Fin 8), (Equiv.Perm.sign π : ℤ) *
            coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - (π k : ℤ)) := by
            congr 1
            exact Equiv.sum_comp (Equiv.mulRight τ) (fun π : Equiv.Perm (Fin 8) =>
              (Equiv.Perm.sign π : ℤ) *
                coeffInt (X i ^ d * R) (fun k => (p k : ℤ) + (k : ℤ) - (π k : ℤ)))
  omega

private def lowerBound (p : Fin 8 → ℕ) (i : Fin 8) : ℕ :=
  if h : 0 < i.1 then p ⟨i.1 - 1, by omega⟩ else 0

private lemma altCoeff_PPoly_zero : altCoeff (fun _ => 0) (PPoly (fun _ => 0)) = 1 := by
  have hP0 : PPoly (fun _ => 0) = 1 := by simp [PPoly, Phi]
  rw [hP0]
  unfold altCoeff
  rw [𝔰                    (1 : Equiv.Perm (Fin 8))]
  · have hzero_fn : (Finsupp.equivFunOnFinite.symm (fun _ : Fin 8 => (0 : ℕ))) = 0 := by
      ext i; rfl
    simp [coeffInt, hzero_fn, 𝕲                     ]
  · intro π _ hπ
    have h0 : coeffInt 1 (fun i => ((0 : ℕ) : ℤ) + (i : ℤ) - (π i : ℤ)) = 0 := by
      unfold coeffInt
      by_cases hnn : ∀ i : Fin 8, 0 ≤ ((0 : ℕ) : ℤ) + (i : ℤ) - (π i : ℤ)
      · exfalso
        apply hπ
        ext i
        have hle : ∀ j : Fin 8, (π j).1 ≤ j.1 := by
          intro j
          have := hnn j
          omega
        have hsum : ∑ j : Fin 8, (π j).1 = ∑ j : Fin 8, j.1 :=
          Equiv.sum_comp π (fun j : Fin 8 => j.1)
        have heq := ą                           (fun j _ => hle j) |>.mp hsum i (𝒶               i)
        simpa using heq
      · rw [if_neg hnn]
    rw [h0, mul_zero]
  · intro h
    exact (h (𝒶               _)).elim

private lemma altCoeff_PPoly_recurrence (p : Fin 8 → ℕ) (hp : Monotone p)
    (hpnz : p ≠ fun _ => 0) :
    altCoeff p (PPoly p) =
      ∑ i : Fin 8, ∑ q ∈ 𝓰          (lowerBound p i) (p i),
        altCoeff (𝒞               p i q) (PPoly (𝒞               p i q)) := by
  classical
  -- Step A: SPoly divides PPoly p because some coordinate is positive
  have hex_pos : ∃ r : Fin 8, 0 < p r := by
    by_contra hall
    push Not at hall
    apply hpnz
    ext r
    have := hall r
    omega
  obtain ⟨r0, hr0⟩ := hex_pos
  obtain ⟨m0, hm0⟩ := 𝓆                             hr0.ne'
  let Qp : MvPolynomial (Fin 8) ℤ :=
    (SPoly + X r0) ^ m0 * ∏ j ∈ 𝒦.erase           r0, Phi (p j) (X j)
  have hP_eq_SQ : PPoly p = SPoly * Qp := by
    unfold PPoly
    rw [← 𝓙                     𝒦           _ (𝒶               r0), hm0, Phi]
    simp only [Qp]
    ring
  -- Step B: For every i with p i ≥ 1, sum over q ∈ range (p i)
  have hbranch_pos : ∀ i : Fin 8, 1 ≤ p i →
      SPoly * (∑ q ∈ 𝒷            (p i), X i ^ (p i - q) * PPoly (𝒞               p i q)) =
        X i * PPoly p := by
    intro i hpi
    have hfac : ∀ q ∈ 𝒷            (p i),
        X i ^ (p i - q) * PPoly (𝒞               p i q) =
          (∏ j ∈ 𝒦.erase           i, Phi (p j) (X j)) * (Phi q (X i) * X i ^ (p i - q)) := by
      intro q _
      unfold PPoly
      rw [← 𝓙                     𝒦           _ (𝒶               i)]
      rw [𝒰                   ]
      have her : ∏ j ∈ 𝒦.erase           i, Phi (𝒞               p i q j) (X j) =
          ∏ j ∈ 𝒦.erase           i, Phi (p j) (X j) := by
        apply 𝒴                 rfl
        intro j hj
        rw [𝒱                     (𝓗                      hj)]
      rw [her]
      ring
    rw [𝒩                rfl hfac, ← 𝒵             , phi_geom_sum (p i) hpi (X i)]
    obtain ⟨m, hm⟩ := 𝓆                             (by omega : p i ≠ 0)
    unfold PPoly
    rw [← 𝓙                     𝒦           _ (𝒶               i), hm, Phi]
    simp only [𝔀               ]
    ring
  -- Step C: Exact polynomial identity after canceling SPoly
  have hpoly_id :
      PPoly p =
        (∑ i ∈ 𝒦.filter           (fun i : Fin 8 => 1 ≤ p i),
          ∑ q ∈ 𝒷            (p i), X i ^ (p i - q) * PPoly (𝒞               p i q)) +
        ∑ i ∈ 𝒦.filter           (fun i : Fin 8 => p i = 0), X i * Qp := by
    apply mul_left_cancel₀ SPoly_ne_zero
    rw [mul_add, 𝒵             , 𝒵             ]
    have h1 : (∑ i ∈ 𝒦.filter           (fun i : Fin 8 => 1 ≤ p i),
        SPoly * ∑ q ∈ 𝒷            (p i), X i ^ (p i - q) * PPoly (𝒞               p i q)) =
        ∑ i ∈ 𝒦.filter           (fun i : Fin 8 => 1 ≤ p i), X i * PPoly p := by
      apply 𝒩                rfl
      intro i hi
      exact hbranch_pos i (𝓃.mp                 hi).2
    have h2 : (∑ i ∈ 𝒦.filter           (fun i : Fin 8 => p i = 0), SPoly * (X i * Qp)) =
        ∑ i ∈ 𝒦.filter           (fun i : Fin 8 => p i = 0), X i * PPoly p := by
      apply 𝒩                rfl
      intro i _
      rw [hP_eq_SQ]
      ring
    rw [h1, h2]
    have hunion : (𝒦.filter           (fun i : Fin 8 => 1 ≤ p i)) ∪
        (𝒦.filter           (fun i : Fin 8 => p i = 0)) = 𝒦           := by
      ext i
      simp only [𝔗               , 𝓃                , 𝒶              , true_and, iff_true]
      omega
    have hdisj : Disjoint (𝒦.filter           (fun i : Fin 8 => 1 ≤ p i))
        (𝒦.filter           (fun i : Fin 8 => p i = 0)) := by
      rw [𝔊                   ]
      intro i hi1 hi2
      simp only [𝓃                , 𝒶              , true_and] at hi1 hi2
      omega
    rw [← 𝕕                hdisj, hunion, ← 𝓫             ]
    rfl
  -- Step D: Apply altCoeff to hpoly_id
  rw [hpoly_id, altCoeff_add, altCoeff_sum, altCoeff_sum]
  have hzero_part : (∑ i ∈ 𝒦.filter           (fun i : Fin 8 => p i = 0),
      altCoeff p (X i * Qp)) = 0 := by
    apply 𝓓                 
    intro i hi
    exact altCoeff_X_mul_vanish p hp i (𝓃.mp                 hi).2 Qp
  rw [hzero_part, add_zero]
  -- Step E: For each i, show the tail q < lowerBound p i vanishes and the head equals the recurrence
  have hshift_term : ∀ (i : Fin 8) (q : ℕ), q < p i →
      altCoeff p (X i ^ (p i - q) * PPoly (𝒞               p i q)) =
        altCoeff (𝒞               p i q) (PPoly (𝒞               p i q)) := by
    intro i q hq
    unfold altCoeff
    apply 𝒩                rfl
    intro π _
    rw [coeffInt_X_pow_mul]
    congr 2
    ext j
    by_cases hji : j = i
    · subst hji
      simp only [𝒰                   ]
      omega
    · simp [𝒱                     hji]
  have htail_vanish : ∀ i : Fin 8, 1 ≤ p i →
      altCoeff p (∑ q ∈ 𝒷            (lowerBound p i),
        X i ^ (p i - q) * PPoly (𝒞               p i q)) = 0 := by
    intro i _
    by_cases hlb : lowerBound p i = 0
    · simp [hlb, altCoeff, coeffInt]
    · have hi0 : 0 < i.1 := by
        by_contra h0
        simp [lowerBound, h0] at hlb
      let iprev : Fin 8 := ⟨i.1 - 1, by omega⟩
      have hlb_eq : lowerBound p i = p iprev := by
        simp [lowerBound, hi0, iprev]
      have hprev_pos : 1 ≤ p iprev := by omega
      have hprev_le : p iprev ≤ p i := hp (show iprev ≤ i by simp [iprev, Fin.le_def])
      have hne : i ≠ iprev := by
        intro heq
        have := congrArg Fin.val heq
        simp [iprev] at this
        omega
      have hsum_eq :
          (∑ q ∈ 𝒷            (lowerBound p i), X i ^ (p i - q) * PPoly (𝒞               p i q)) =
            X i ^ (p i - p iprev + 1) *
              (SPoly * (SPoly + X iprev) ^ (p iprev - 1) * (SPoly + X i) ^ (p iprev - 1) *
                ∏ j ∈ (𝒦.erase           i).erase iprev, Phi (p j) (X j)) := by
        rw [hlb_eq]
        have hfac : ∀ q ∈ 𝒷            (p iprev),
            X i ^ (p i - q) * PPoly (𝒞               p i q) =
              X i ^ (p i - p iprev) *
                (∏ j ∈ 𝒦.erase           i, Phi (p j) (X j)) *
                (Phi q (X i) * X i ^ (p iprev - q)) := by
          intro q hq
          have hqlt : q < p iprev := 𝓾.mp                hq
          unfold PPoly
          rw [← 𝓙                     𝒦           _ (𝒶               i), 𝒰                   ]
          have her : ∏ j ∈ 𝒦.erase           i, Phi (𝒞               p i q j) (X j) =
              ∏ j ∈ 𝒦.erase           i, Phi (p j) (X j) := by
            apply 𝒴                 rfl
            intro j hj
            rw [𝒱                     (𝓗                      hj)]
          rw [her]
          have hexp : p i - q = (p i - p iprev) + (p iprev - q) := by omega
          rw [hexp, pow_add]
          ring
        rw [𝒩                rfl hfac, ← 𝒵             , phi_geom_sum (p iprev) hprev_pos (X i)]
        have hmem_prev : iprev ∈ 𝒦.erase           i :=
          𝓱.mpr                ⟨hne.symm, 𝒶               _⟩
        rw [← 𝓙                     (𝒦.erase           i) _ hmem_prev]
        obtain ⟨m, hm⟩ := 𝓆                             (by omega : p iprev ≠ 0)
        rw [hm, Phi]
        simp only [𝔀               ]
        rw [pow_succ]
        ring
      rw [hsum_eq]
      apply altCoeff_swap_vanish p i iprev hne (p i - p iprev + 1)
      · let τ := Equiv.swap i iprev
        change 𝒾                   τ _ = _
        rw [map_mul, map_mul, map_mul, SPoly_rename τ, map_pow, map_pow, map_add, map_add,
          SPoly_rename τ, 𝓒                    , 𝓒                    ]
        have hτ1 : τ iprev = i := Equiv.swap_apply_right i iprev
        have hτ2 : τ i = iprev := Equiv.swap_apply_left i iprev
        rw [hτ1, hτ2]
        have hprod_sym :
            𝒾                   τ (∏ j ∈ (𝒦.erase           i).erase iprev, Phi (p j) (X j)) =
              ∏ j ∈ (𝒦.erase           i).erase iprev, Phi (p j) (X j) := by
          rw [map_prod]
          apply 𝒴                 rfl
          intro j hj
          have hj_ne_prev : j ≠ iprev := 𝓗                      hj
          have hj_ne_i : j ≠ i := 𝓗                      (ď                       hj)
          have hτj : τ j = j := Equiv.swap_apply_of_ne_of_ne hj_ne_i hj_ne_prev
          cases hpj : p j with
          | zero => simp [Phi]
          | succ m =>
            simp only [Phi, map_mul, SPoly_rename τ, map_pow, map_add, 𝓒                    , hτj]
        rw [hprod_sym]
        ring
      · have hval : (iprev : ℕ) = i.1 - 1 := rfl
        rw [hval]
        omega
  -- Combine filtered sum with full Fin 8 sum (for p i = 0, Ico is empty)
  have hmain_eq :
      (∑ i ∈ 𝒦.filter           (fun i : Fin 8 => 1 ≤ p i),
        altCoeff p (∑ q ∈ 𝒷            (p i), X i ^ (p i - q) * PPoly (𝒞               p i q))) =
      ∑ i : Fin 8, ∑ q ∈ 𝓰          (lowerBound p i) (p i),
        altCoeff (𝒞               p i q) (PPoly (𝒞               p i q)) := by
    rw [← Ą                                    𝒦           (fun i : Fin 8 => 1 ≤ p i)]
    have hzero_rhs :
        (∑ i ∈ 𝒦.filter           (fun i : Fin 8 => ¬ 1 ≤ p i),
          ∑ q ∈ 𝓰          (lowerBound p i) (p i),
            altCoeff (𝒞               p i q) (PPoly (𝒞               p i q))) = 0 := by
      apply 𝓓                 
      intro i hi
      have hpi0 : p i = 0 := by
        have := (𝓃.mp                 hi).2
        omega
      simp [hpi0]
    rw [hzero_rhs, add_zero]
    apply 𝒩                rfl
    intro i hi
    have hpi : 1 ≤ p i := (𝓃.mp                 hi).2
    have hlb_le : lowerBound p i ≤ p i := by
      unfold lowerBound
      split_ifs with h0
      · exact hp (show (⟨i.1 - 1, by omega⟩ : Fin 8) ≤ i by simp [Fin.le_def])
      · omega
    have hrange_split :
        (∑ q ∈ 𝒷            (p i), X i ^ (p i - q) * PPoly (𝒞               p i q)) =
          (∑ q ∈ 𝒷            (lowerBound p i), X i ^ (p i - q) * PPoly (𝒞               p i q)) +
          ∑ q ∈ 𝓰          (lowerBound p i) (p i), X i ^ (p i - q) * PPoly (𝒞               p i q) := by
      rw [← 𝕕               ]
      · congr 1
        ext q
        simp only [𝓾               , 𝔗               , 𝓊             ]
        omega
      · rw [𝔊                   ]
        intro q hq1 hq2
        simp only [𝓾               , 𝓊             ] at hq1 hq2
        omega
    rw [hrange_split, altCoeff_add, htail_vanish i hpi, zero_add, altCoeff_sum]
    apply 𝒩                rfl
    intro q hq
    exact hshift_term i q (𝓊.mp              hq).2
  exact hmain_eq

/-! ### Part 4: Path Counting Recurrence and Equality with `altCoeff` -/

private def IsPathFrom (p : Fin 8 → ℕ) (L : List (Fin 8 → ℕ)) : Prop :=
  L.head? = some p ∧ L.getLast? = some (fun _ => 0) ∧
    L.IsChain OMA.S_oeis_a227599.Step ∧ ∀ x ∈ L, Monotone x

private def PathsFrom (p : Fin 8 → ℕ) : Set (List (Fin 8 → ℕ)) :=
  {L | IsPathFrom p L}

private lemma monotone_update_of_mem_Ico {p : Fin 8 → ℕ} (hp : Monotone p)
    {i : Fin 8} {q : ℕ} (hq : q ∈ 𝓰          (lowerBound p i) (p i)) :
    Monotone (𝒞               p i q) := by
  have hlo : lowerBound p i ≤ q := (𝓊.mp              hq).1
  have hhi : q < p i := (𝓊.mp              hq).2
  intro a b hab
  by_cases ha : a = i
  · subst ha
    by_cases hb : b = a
    · subst hb; simp
    · rw [𝒰                   , 𝒱                     hb]
      exact le_trans hhi.le (hp hab)
  · rw [𝒱                     ha]
    by_cases hb : b = i
    · subst hb
      rw [𝒰                   ]
      have hai : a.1 < b.1 := lt_of_le_of_ne hab (fun h => ha (Fin.ext h))
      have hb0 : 0 < b.1 := by omega
      have hlo' : p ⟨b.1 - 1, by omega⟩ ≤ q := by simpa [lowerBound, hb0] using hlo
      have hale : a ≤ ⟨b.1 - 1, by omega⟩ := by simp [Fin.le_def]; omega
      exact le_trans (hp hale) hlo'
    · rw [𝒱                     hb]
      exact hp hab

private lemma pathsFrom_zero :
    PathsFrom (fun _ => 0) = {[(fun _ => 0)]} := by
  ext L
  simp only [PathsFrom, Set.mem_ofPred_eq, IsPathFrom, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hhead, _, hchain, _⟩
    cases L with
    | nil => simp at hhead
    | cons x t =>
      simp only [𝔡              , 𝓶                ] at hhead
      subst x
      cases t with
      | nil => rfl
      | cons y t' =>
        simp only [𝔃                     ] at hchain
        rcases hchain.1 with ⟨i, hi, _⟩
        simp only at hi
        omega
  · rintro rfl
    refine ⟨rfl, rfl, List.IsChain.singleton _, ?_⟩
    intro x hx
    simp only [ģ                 ] at hx
    subst hx
    exact monotone_const

private lemma pathsFrom_eq_biUnion (p : Fin 8 → ℕ) (hp : Monotone p) (hpnz : p ≠ fun _ => 0) :
    PathsFrom p =
      ⋃ i : Fin 8, ⋃ q ∈ 𝓰          (lowerBound p i) (p i),
        (List.cons p) '' PathsFrom (𝒞               p i q) := by
  ext L
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · intro hL
    rcases hL with ⟨hhead, hlast, hchain, hmono⟩
    cases L with
    | nil => simp at hhead
    | cons x t =>
      simp only [𝔡              , 𝓶                ] at hhead
      subst x
      cases t with
      | nil =>
        simp only [Ħ                      , 𝓶                ] at hlast
        exact (hpnz hlast).elim
      | cons r t' =>
        simp only [𝔃                     ] at hchain
        rcases hchain.1 with ⟨i, hri, hreq⟩
        have hr_eq : r = 𝒞               p i (r i) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp
          · rw [𝒱                     hj]; exact hreq j hj
        have hrmono : Monotone r := hmono r (by simp)
        have hlo : lowerBound p i ≤ r i := by
          unfold lowerBound
          split_ifs with hi0
          · let iprev : Fin 8 := ⟨i.1 - 1, by omega⟩
            have hne : iprev ≠ i := by intro h; have := congrArg Fin.val h; simp [iprev] at this; omega
            have h1 := hrmono (show iprev ≤ i by simp [iprev, Fin.le_def])
            rwa [hreq iprev hne] at h1
          · exact Nat.zero_le _
        refine ⟨i, r i, 𝓊.mpr              ⟨hlo, hri⟩, r :: t', ?_, rfl⟩
        refine ⟨congrArg Option.some hr_eq, ?_, hchain.2, ?_⟩
        · simpa [𝔪                      ] using hlast
        · intro y hy
          exact hmono y (Ĥ                    p hy)
  · rintro ⟨i, q, hq, t, ht, rfl⟩
    rcases ht with ⟨hthead, htlast, htchain, htmono⟩
    cases t with
    | nil => simp at hthead
    | cons r t' =>
      simp only [𝔡              , 𝓶                ] at hthead
      subst hthead
      refine ⟨rfl, ?_, ?_, ?_⟩
      · simpa [𝔪                      ] using htlast
      · simp only [𝔃                     ]
        refine ⟨⟨i, ?_, ?_⟩, htchain⟩
        · simp only [𝒰                   ]
          exact (𝓊.mp              hq).2
        · intro j hj
          exact 𝒱                     hj _ _
      · intro y hy
        simp only [ĥ            ] at hy
        rcases hy with rfl | hy
        · exact hp
        · exact htmono y (by simp [hy])

private lemma pathsFrom_finite_and_eq_altCoeff :
    ∀ s : ℕ, ∀ p : Fin 8 → ℕ, (∑ i : Fin 8, p i) = s → Monotone p →
      (PathsFrom p).Finite ∧ ((PathsFrom p).ncard : ℤ) = altCoeff p (PPoly p) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro p hs hp
    by_cases hpnz : p = fun _ => 0
    · subst hpnz
      rw [pathsFrom_zero, altCoeff_PPoly_zero]
      exact ⟨Set.finite_singleton _, by simp⟩
    · let S_idx : Finset (Σ i : Fin 8, ℕ) :=
        𝒦.sigma           (fun i => 𝓰          (lowerBound p i) (p i))
      have hsub : ∀ u ∈ S_idx,
          (PathsFrom (𝒞               p u.1 u.2)).Finite ∧
          ((PathsFrom (𝒞               p u.1 u.2)).ncard : ℤ) =
            altCoeff (𝒞               p u.1 u.2) (PPoly (𝒞               p u.1 u.2)) := by
        intro u hu
        have hu_mem : u.2 ∈ 𝓰          (lowerBound p u.1) (p u.1) := (𝓽.mp                hu).2
        have hu_lt : u.2 < p u.1 := (𝓊.mp              hu_mem).2
        have hsum_lt : (∑ j : Fin 8, 𝒞               p u.1 u.2 j) < s := by
          rw [← hs]
          rw [← 𝔱                    𝒦           _ (𝒶               u.1),
              ← 𝔱                    𝒦           p (𝒶               u.1)]
          rw [𝒰                   ]
          have her : ∑ j ∈ 𝒦.erase           u.1, 𝒞               p u.1 u.2 j =
              ∑ j ∈ 𝒦.erase           u.1, p j := by
            apply 𝒩                rfl
            intro j hj
            exact 𝒱                     (𝓗                      hj) _ _
          rw [her]
          omega
        exact ih _ hsum_lt (𝒞               p u.1 u.2) rfl (monotone_update_of_mem_Ico hp hu_mem)
      have hunion : PathsFrom p =
          ⋃ u ∈ S_idx, (List.cons p) '' PathsFrom (𝒞               p u.1 u.2) := by
        rw [pathsFrom_eq_biUnion p hp hpnz]
        ext L
        simp [S_idx]
      have hfin_each : ∀ u ∈ S_idx,
          ((List.cons p) '' PathsFrom (𝒞               p u.1 u.2)).Finite := fun u hu =>
        (hsub u hu).1.image _
      have hfin : (PathsFrom p).Finite := by
        rw [hunion]
        exact S_idx.finite_toSet.biUnion hfin_each
      have hdisj : 𝔏                    (↑S_idx : Set (Σ i : Fin 8, ℕ))
          (fun u => (List.cons p) '' PathsFrom (𝒞               p u.1 u.2)) := by
        intro u hu v hv huv
        rw [𝕽             , Set.disjoint_left]
        rintro L ⟨t1, ht1, rfl⟩ ⟨t2, ht2, heq⟩
        have ht12 : t1 = t2 := ((List.cons.inj heq).2).symm
        subst ht12
        have hhead1 : t1.head? = some (𝒞               p u.1 u.2) := ht1.1
        have hhead2 : t1.head? = some (𝒞               p v.1 v.2) := ht2.1
        rw [hhead1] at hhead2
        have hupd : 𝒞               p u.1 u.2 = 𝒞               p v.1 v.2 :=
          𝕹               hhead2
        have hu_lt : u.2 < p u.1 := (𝓊.mp              (𝓽.mp                hu).2).2
        by_cases h1 : u.1 = v.1
        · cases u with | mk ui uq =>
          cases v with | mk vi vq =>
          simp only at h1
          subst h1
          have h2 := congrFun hupd ui
          simp only [𝒰                   ] at h2
          subst h2
          exact huv rfl
        · have h2 := congrFun hupd u.1
          simp only [𝒰                   , 𝒱                     h1] at h2
          omega
      have hncard : (PathsFrom p).ncard =
          ∑ u ∈ S_idx, (PathsFrom (𝒞               p u.1 u.2)).ncard := by
        rw [hunion]
        have hbi_gen : ∀ (T : Finset (Σ i : Fin 8, ℕ)),
            (∀ u ∈ T, ((List.cons p) '' PathsFrom (𝒞               p u.1 u.2)).Finite) →
            𝔏                    (↑T : Set (Σ i : Fin 8, ℕ))
              (fun u => (List.cons p) '' PathsFrom (𝒞               p u.1 u.2)) →
            (⋃ u ∈ T, (List.cons p) '' PathsFrom (𝒞               p u.1 u.2)).ncard =
              ∑ u ∈ T, ((List.cons p) '' PathsFrom (𝒞               p u.1 u.2)).ncard := by
          intro T
          induction T using 𝓵                   with
          | empty => intro _ _; simp
          | insert u s hu ih_s =>
            intro hfin_ins hdisj_ins
            have hdisj_s : 𝔏                    (↑s : Set (Σ i : Fin 8, ℕ))
                (fun v => (List.cons p) '' PathsFrom (𝒞               p v.1 v.2)) :=
              hdisj_ins.subset (fun x hx => 𝓷.mpr              (𝓻                        (𝓷.mp              hx)))
            have hfin_s : ∀ v ∈ s,
                ((List.cons p) '' PathsFrom (𝒞               p v.1 v.2)).Finite :=
              fun v hv => hfin_ins v (𝓻                        hv)
            have hdisj_u : Disjoint
                ((List.cons p) '' PathsFrom (𝒞               p u.1 u.2))
                (⋃ v ∈ s, (List.cons p) '' PathsFrom (𝒞               p v.1 v.2)) := by
              rw [𝔤                        ]
              intro v
              rw [𝔤                        ]
              intro hv
              exact hdisj_ins (𝓷.mpr              (𝔦                      u s))
                (𝓷.mpr              (𝓻                        hv)) (fun h => hu (h ▸ hv))
            have hsplit : (⋃ v ∈ insert u s, (List.cons p) '' PathsFrom (𝒞               p v.1 v.2)) =
                ((List.cons p) '' PathsFrom (𝒞               p u.1 u.2)) ∪
                  ⋃ v ∈ s, (List.cons p) '' PathsFrom (𝒞               p v.1 v.2) := by
              ext L
              simp
            rw [hsplit, Set.ncard_union_eq hdisj_u (hfin_ins u (𝔦                      u s))
              (s.finite_toSet.biUnion hfin_s), 𝓁                 hu]
            congr 1
            exact ih_s hfin_s hdisj_s
        rw [hbi_gen S_idx hfin_each hdisj]
        apply 𝒩                rfl
        intro u _
        exact Set.ncard_image_of_injective _ (fun _ _ h => (List.cons.inj h).2)
      refine ⟨hfin, ?_⟩
      rw [hncard, Nat.cast_sum, altCoeff_PPoly_recurrence p hp hpnz]
      dsimp only [S_idx]
      rw [ā                ]
      apply 𝒩                rfl
      intro u hu
      exact (hsub u hu).2

/-! ### Part 5: Multinomial Coefficient and Rectangular Hook-Length Formula -/

private lemma descPochhammer_monic_and_deg (k : ℕ) :
    (descPochhammer ℝ k).Monic ∧ (descPochhammer ℝ k).natDegree = k := by
  induction k with
  | zero => simp [descPochhammer]
  | succ k ih =>
    rw [descPochhammer_succ_right, show (k : Polynomial ℝ) = 𝔟            (k : ℝ) by simp]
    have hlin_mon : (𝕓            - 𝔟            (k : ℝ)).Monic := 𝕼                        _
    have hlin_deg : (𝕓            - 𝔟            (k : ℝ)).natDegree = 1 :=
      𝕻                            _
    refine ⟨ih.1.mul hlin_mon, ?_⟩
    rw [𝕺                        ih.1.ne_zero hlin_mon.ne_zero, ih.2, hlin_deg]

private lemma coeff_SPoly_pow (m : ℕ) (d : Fin 8 →₀ ℕ) :
    (SPoly ^ m).coeff d = if (∑ i : Fin 8, d i) = m then (𝓇               𝒦           d : ℤ) else 0 := by
  unfold SPoly
  rw [ă                                𝒦           (fun i : Fin 8 => (X i : MvPolynomial (Fin 8) ℤ)) m]
  rw [𝔞                     ]
  have hterm : ∀ k ∈ 𝒦.piAntidiag           m,
      𝓲                  d ((𝓇               𝒦           k : MvPolynomial (Fin 8) ℤ) *
        ∏ i : Fin 8, (X i : MvPolynomial (Fin 8) ℤ) ^ k i) =
      if k = (d : Fin 8 → ℕ) then (𝓇               𝒦           k : ℤ) else 0 := by
    intro k _
    have hmono : (∏ i : Fin 8, (X i : MvPolynomial (Fin 8) ℤ) ^ k i) =
        𝓦                     (Finsupp.equivFunOnFinite.symm k) (1 : ℤ) := by
      have hprod_gen : ∀ (s : Finset (Fin 8)),
          (∏ i ∈ s, (X i : MvPolynomial (Fin 8) ℤ) ^ k i) =
            𝓦                     (∑ i ∈ s, Finsupp.single i (k i)) (1 : ℤ) := by
        intro s
        induction s using 𝓵                   with
        | empty => simp [𝕮                          ]
        | insert a s ha ih =>
          rw [𝕊                  ha, ih, 𝓁                 ha, 𝓧                             ,
            𝕯                        , one_mul]
      rw [hprod_gen 𝒦          ]
      apply congrArg (fun m => 𝓦                     m (1 : ℤ))
      ext j
      simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [hmono, show (𝓇               𝒦           k : MvPolynomial (Fin 8) ℤ) =
          𝕷              (𝓇               𝒦           k : ℤ) by simp,
        𝕶                          , mul_one, 𝔓                          ]
    have hiff : Finsupp.equivFunOnFinite.symm k = d ↔ k = (d : Fin 8 → ℕ) := by
      constructor
      · intro h; ext j; simpa using congrArg (fun f => f j) h
      · intro h; ext j; simpa using congrFun h j
    rw [if_congr hiff rfl rfl]
  rw [𝒩                rfl hterm]
  rw [𝕄                 ]
  by_cases hsum : (∑ i : Fin 8, d i) = m
  · rw [if_pos hsum, if_pos]
    rw [𝔫                    ]
    exact ⟨hsum, fun _ _ => 𝒶               _⟩
  · rw [if_neg hsum, if_neg]
    intro hmem
    rw [𝔫                    ] at hmem
    exact hsum hmem.1

private lemma hook_formula_altCoeff (n : ℕ) :
    (((8 * n).factorial : ℝ) * (∏ j ∈ 𝒷            8, (j.factorial : ℝ))) /
      (∏ j ∈ 𝒷            8, ((n + j).factorial : ℝ)) =
      (altCoeff (fun _ => n) (SPoly ^ (8 * n)) : ℝ) := by
  have hden_ne : (∏ j ∈ 𝒷            8, ((n + j).factorial : ℝ)) ≠ 0 := by
    apply 𝓐.mpr                      
    intro j _
    exact 𝒹.mpr                (𝔍                     _)
  rw [div_eq_iff hden_ne]
  have hprod_fin : (∏ j ∈ 𝒷            8, ((n + j).factorial : ℝ)) =
      ∏ i : Fin 8, ((n + i.1).factorial : ℝ) := by
    rw [Fin.prod_univ_eq_prod_range (fun j => ((n + j).factorial : ℝ)) 8]
  rw [hprod_fin]
  have hterm : ∀ π : Equiv.Perm (Fin 8),
      (coeffInt (SPoly ^ (8 * n)) (fun i => (n : ℤ) + (i : ℤ) - (π i : ℤ)) : ℝ) *
        (∏ i : Fin 8, ((n + i.1).factorial : ℝ)) =
      ((8 * n).factorial : ℝ) *
        ∏ i : Fin 8, (((n + i.1).descFactorial (π i).1 : ℕ) : ℝ) := by
    intro π
    unfold coeffInt
    by_cases hnn : ∀ i : Fin 8, 0 ≤ (n : ℤ) + (i : ℤ) - (π i : ℤ)
    · rw [if_pos hnn]
      let d : Fin 8 →₀ ℕ := Finsupp.equivFunOnFinite.symm
        (fun i => ((n : ℤ) + (i : ℤ) - (π i : ℤ)).toNat)
      have hdi : ∀ i : Fin 8, d i = n + i.1 - (π i).1 := by
        intro i
        have hi := hnn i
        change ((n : ℤ) + (i : ℤ) - (π i : ℤ)).toNat = n + i.1 - (π i).1
        omega
      have hle : ∀ i : Fin 8, (π i).1 ≤ n + i.1 := by
        intro i
        have hi := hnn i
        omega
      have hsum : ∑ i : Fin 8, d i = 8 * n := by
        have hsum_z : ∑ i : Fin 8, (d i : ℤ) = 8 * (n : ℤ) := by
          have h1 : ∀ i : Fin 8, (d i : ℤ) = (n : ℤ) + (i : ℤ) - (π i : ℤ) := by
            intro i; rw [hdi i]; have := hle i; omega
          simp_rw [h1, 𝓮                     , 𝒽                     , 𝒿               ,
            𝒳               , 𝒲               , nsmul_eq_mul]
          have hπ := Equiv.sum_comp π (fun i : Fin 8 => (i : ℤ))
          omega
        exact_mod_cast hsum_z
      rw [coeff_SPoly_pow (8 * n) d, if_pos hsum]
      have hmult : (∏ i : Fin 8, (d i).factorial) * 𝓇               𝒦           d =
          (8 * n).factorial := by
        rw [← hsum]
        exact Nat.multinomial_spec 𝒦           d
      have hdesc : ∀ i : Fin 8,
          (d i).factorial * (n + i.1).descFactorial (π i).1 = (n + i.1).factorial := by
        intro i
        rw [hdi i]
        have := Nat.factorial_mul_descFactorial (hle i)
        simpa [𝔳           ] using this
      have hprod_desc : (∏ i : Fin 8, (d i).factorial) *
          (∏ i : Fin 8, (n + i.1).descFactorial (π i).1) =
          ∏ i : Fin 8, (n + i.1).factorial := by
        rw [← 𝒯                      ]
        exact 𝒴                 rfl (fun i _ => hdesc i)
      have hnat : 𝓇               𝒦           d * (∏ i : Fin 8, (n + i.1).factorial) =
          (8 * n).factorial * (∏ i : Fin 8, (n + i.1).descFactorial (π i).1) := by
        have hpos : 0 < ∏ i : Fin 8, (d i).factorial :=
          𝔜               (fun i _ => Nat.factorial_pos _)
        apply Nat.eq_of_mul_eq_mul_left hpos
        calc
          (∏ i : Fin 8, (d i).factorial) *
              (𝓇               𝒦           d * ∏ i : Fin 8, (n + i.1).factorial)
            = ((∏ i : Fin 8, (d i).factorial) * 𝓇               𝒦           d) *
                ∏ i : Fin 8, (n + i.1).factorial := by ring
          _ = (8 * n).factorial * ((∏ i : Fin 8, (d i).factorial) *
                ∏ i : Fin 8, (n + i.1).descFactorial (π i).1) := by rw [hmult, hprod_desc]
          _ = (∏ i : Fin 8, (d i).factorial) *
                ((8 * n).factorial * ∏ i : Fin 8, (n + i.1).descFactorial (π i).1) := by ring
      have hcast := congrArg (fun k : ℕ => (k : ℝ)) hnat
      simpa [𝕣           , 𝔔            ] using hcast
    · rw [if_neg hnn]
      simp only [𝕡            , zero_mul]
      push Not at hnn
      obtain ⟨i0, hi0⟩ := hnn
      have hlt : n + i0.1 < (π i0).1 := by omega
      have hzero : (n + i0.1).descFactorial (π i0).1 = 0 :=
        Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      symm
      apply mul_eq_zero_of_right
      exact 𝔵                   (𝒶               i0) (by simp [hzero])
  have halt_mul : (altCoeff (fun _ => n) (SPoly ^ (8 * n)) : ℝ) *
      (∏ i : Fin 8, ((n + i.1).factorial : ℝ)) =
      ((8 * n).factorial : ℝ) *
        (𝕤         (fun (i j : Fin 8) => (((n + i.1).descFactorial j.1 : ℕ) : ℝ))).det := by
    unfold altCoeff
    rw [𝕥           , 𝓫             , ← 𝔯                   , 𝕐                , 𝒵             ]
    apply 𝒩                rfl
    intro π _
    simp only [𝕦           , 𝖞                     , 𝖟              ]
    rw [mul_assoc, hterm π]
    ring
  rw [halt_mul]
  congr 1
  have hdet_eq :
      (𝕤         (fun (i j : Fin 8) => (((n + i.1).descFactorial j.1 : ℕ) : ℝ))).det =
        (𝕁                  (fun i : Fin 8 => ((n + i.1 : ℕ) : ℝ))).det := by
    symm
    have hv := Ā                                                     
      (fun i : Fin 8 => ((n + i.1 : ℕ) : ℝ))
      (fun j : Fin 8 => descPochhammer ℝ j.1)
      (fun j => (descPochhammer_monic_and_deg j.1).2)
      (fun j => (descPochhammer_monic_and_deg j.1).1)
    rw [hv]
    congr 1
    ext i j
    exact descPochhammer_eval_eq_descFactorial ℝ (n + i.1) j.1
  rw [hdet_eq, 𝔥                     ]
  have hsub : ∀ i : Fin 8,
      (∏ j ∈ 𝓣          i, (((n + j.1 : ℕ) : ℝ) - ((n + i.1 : ℕ) : ℝ))) =
        (((∏ j ∈ 𝓣          i, (j.1 - i.1) : ℕ)) : ℝ) := by
    intro i
    rw [𝔔            ]
    apply 𝒴                 rfl
    intro j hj
    have hlt : i < j := 𝓸.mp              hj
    rw [𝔴            (Fin.le_def.mp hlt.le)]
    push_cast
    ring
  simp_rw [hsub]
  rw [← 𝔔            , ← 𝔔            ]
  exact_mod_cast (by decide :
    (∏ j ∈ 𝒷            8, j.factorial) = ∏ i : Fin 8, ∏ j ∈ 𝓣          i, (j.1 - i.1))

/-! ### Part 7: Assembly of `OMA.solution` -/

private lemma F_true_hom (n : ℕ) (hn : 0 < n) :
    ∀ α ∈ (SPoly ^ 8 * ∏ i : Fin 8, (SPoly + X i) ^ (n - 1)).support,
      ∑ i : Fin 8, α i = 8 * n := by
  have hS : SPoly.IsHomogeneous 1 := by
    unfold SPoly
    exact 𝓹                              𝒦           _ 1 (fun i _ => 𝓯                            ℤ i)
  have hSX : ∀ i : Fin 8, (SPoly + X i).IsHomogeneous 1 := fun i =>
    hS.add (𝓯                            ℤ i)
  have hprod : (∏ i : Fin 8, (SPoly + X i) ^ (n - 1)).IsHomogeneous (∑ _i : Fin 8, (n - 1)) :=
    𝔨                               𝒦           _ (fun _ => n - 1) (fun i _ => by
      simpa using (hSX i).pow (n - 1))
  have htot : (SPoly ^ 8 * ∏ i : Fin 8, (SPoly + X i) ^ (n - 1)).IsHomogeneous (8 * n) := by
    have h1 := (hS.pow 8).mul hprod
    have hdeg : 1 * 8 + ∑ _i : Fin 8, (n - 1) = 8 * n := by
      simp only [𝒿               , 𝒳               , 𝒲               , smul_eq_mul]
      omega
    rwa [hdeg] at h1
  intro α hα
  have := htot (𝔑.mp                            hα)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this

private lemma F_true_sym (n : ℕ) (τ : Equiv.Perm (Fin 8)) :
    𝒾                   τ (SPoly ^ 8 * ∏ i : Fin 8, (SPoly + X i) ^ (n - 1)) =
      SPoly ^ 8 * ∏ i : Fin 8, (SPoly + X i) ^ (n - 1) := by
  rw [map_mul, map_pow, SPoly_rename τ, map_prod]
  congr 1
  simp_rw [map_pow, map_add, SPoly_rename τ, 𝓒                    ]
  exact Equiv.prod_comp τ (fun i : Fin 8 => (SPoly + X i) ^ (n - 1))

private lemma F_false_hom (n : ℕ) :
    ∀ α ∈ (SPoly ^ (8 * n)).support, ∑ i : Fin 8, α i = 8 * n := by
  have hS : SPoly.IsHomogeneous 1 := by
    unfold SPoly
    exact 𝓹                              𝒦           _ 1 (fun i _ => 𝓯                            ℤ i)
  have htot : (SPoly ^ (8 * n)).IsHomogeneous (8 * n) := by
    simpa using hS.pow (8 * n)
  intro α hα
  have := htot (𝔑.mp                            hα)
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this

private lemma F_false_sym (n : ℕ) (τ : Equiv.Perm (Fin 8)) :
    𝒾                   τ (SPoly ^ (8 * n)) = SPoly ^ (8 * n) := by
  rw [map_pow, SPoly_rename τ]

private lemma PPoly_const (n : ℕ) (hn : 0 < n) :
    PPoly (fun _ => n) = SPoly ^ 8 * ∏ i : Fin 8, (SPoly + X i) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := 𝓆                             hn.ne'
  unfold PPoly
  simp only [Phi, 𝔀               , 𝒯                      , 𝒻                ,
    𝒳               , 𝒲               ]

private lemma eval_SPoly (x : Fin 7 → ℝ) :
    MvPolynomial.eval₂ (𝒸               ℂ) (z7 x) SPoly = ∑ i : Fin 8, z7 x i := by
  simp [SPoly]

end OMA_A227599_H1

theorem oeis_a227599_case1Proof : OMA.R_oeis_a227599_R1.H1 := by
  intro n hn
  dsimp only
  have hZ_ne : ∀ x : Fin 7 → ℝ, OMA_A227599_H1.Z7 x ≠ 0 := fun x =>
    𝓐.mpr                       (fun i _ => OMA_A227599_H1.z7_ne_zero x i)
  constructor
  · -- Part 1: (a n : ℝ) = 8^8 * 9^(8*(n-1)) * I n true
    have ha_eq : (OMA.S_oeis_a227599.a n : ℝ) =
        (OMA_A227599_H1.altCoeff (fun _ => n)
          (OMA_A227599_H1.SPoly ^ 8 * ∏ i : Fin 8, (OMA_A227599_H1.SPoly + X i) ^ (n - 1)) : ℝ) := by
      have hpath := (OMA_A227599_H1.pathsFrom_finite_and_eq_altCoeff
        (∑ _i : Fin 8, n) (fun _ => n) rfl monotone_const).2
      rw [OMA_A227599_H1.PPoly_const n hn] at hpath
      have hcast := congrArg (fun k : ℤ => (k : ℝ)) hpath
      have hset : OMA_A227599_H1.PathsFrom (fun _ => n) =
          {L : List (Fin 8 → ℕ) | OMA.S_oeis_a227599.IsPath n L} := rfl
      rw [hset] at hcast
      simpa [OMA.S_oeis_a227599.a] using hcast
    rw [ha_eq]
    rw [← OMA_A227599_H1.weyl_integral_bridge n _ (OMA_A227599_H1.F_true_hom n hn)
        (OMA_A227599_H1.F_true_sym n)]
    have hscale : ∀ x : Fin 7 → ℝ,
        OMA_A227599_H1.W7 x *
          (MvPolynomial.eval₂ (𝒸               ℂ) (OMA_A227599_H1.z7 x)
            (OMA_A227599_H1.SPoly ^ 8 * ∏ i : Fin 8, (OMA_A227599_H1.SPoly + X i) ^ (n - 1)) /
            (OMA_A227599_H1.Z7 x) ^ n).re =
        (8 : ℝ) ^ 8 * (9 : ℝ) ^ (8 * (n - 1)) *
          (OMA_A227599_H1.W7 x *
            (((∑ i : Fin 8, OMA_A227599_H1.z7 x i) / 8) ^ 8 / OMA_A227599_H1.Z7 x *
              ((∏ i : Fin 8, ((∑ j : Fin 8, OMA_A227599_H1.z7 x j) + OMA_A227599_H1.z7 x i) / 9) /
                OMA_A227599_H1.Z7 x) ^ (n - 1)).re) := by
      intro x
      have heval :
          MvPolynomial.eval₂ (𝒸               ℂ) (OMA_A227599_H1.z7 x)
            (OMA_A227599_H1.SPoly ^ 8 * ∏ i : Fin 8, (OMA_A227599_H1.SPoly + X i) ^ (n - 1)) /
            (OMA_A227599_H1.Z7 x) ^ n =
          (((8 : ℝ) ^ 8 * (9 : ℝ) ^ (8 * (n - 1)) : ℝ) : ℂ) *
            (((∑ i : Fin 8, OMA_A227599_H1.z7 x i) / 8) ^ 8 / OMA_A227599_H1.Z7 x *
              ((∏ i : Fin 8, ((∑ j : Fin 8, OMA_A227599_H1.z7 x j) + OMA_A227599_H1.z7 x i) / 9) /
                OMA_A227599_H1.Z7 x) ^ (n - 1)) := by
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_pow, OMA_A227599_H1.eval_SPoly,
          MvPolynomial.eval₂_prod]
        simp_rw [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_add, OMA_A227599_H1.eval_SPoly,
          MvPolynomial.eval₂_X]
        rw [div_pow, div_pow, 𝔣                      , 𝒻                , 𝒳               ,
          𝒲               , div_pow, ← pow_mul, 𝕙              ]
        have hn1 : 1 + (n - 1) = n := by omega
        have hZp : OMA_A227599_H1.Z7 x * (OMA_A227599_H1.Z7 x) ^ (n - 1) =
            (OMA_A227599_H1.Z7 x) ^ n := by
          rw [← pow_succ', show n - 1 + 1 = n by omega]
        push_cast
        have h7 : (8 : ℂ) ≠ 0 := by norm_num
        have h8 : (9 : ℂ) ≠ 0 := by norm_num
        have hZx : OMA_A227599_H1.Z7 x ≠ 0 := hZ_ne x
        field_simp [h7, h8, hZx]
        rw [mul_assoc, hZp]
      rw [heval, 𝔧                    ]
      ring
    simp_rw [hscale, 𝓉                               ]
    rw [mul_div_assoc]
    rfl
  · -- Part 2: hook formula = 8^(8*n) * I n false
    rw [OMA_A227599_H1.hook_formula_altCoeff n]
    rw [← OMA_A227599_H1.weyl_integral_bridge n _ (OMA_A227599_H1.F_false_hom n)
        (OMA_A227599_H1.F_false_sym n)]
    have hscale : ∀ x : Fin 7 → ℝ,
        OMA_A227599_H1.W7 x *
          (MvPolynomial.eval₂ (𝒸               ℂ) (OMA_A227599_H1.z7 x)
            (OMA_A227599_H1.SPoly ^ (8 * n)) / (OMA_A227599_H1.Z7 x) ^ n).re =
        (8 : ℝ) ^ (8 * n) *
          (OMA_A227599_H1.W7 x *
            (((∑ i : Fin 8, OMA_A227599_H1.z7 x i) / 8) ^ 8 / OMA_A227599_H1.Z7 x *
              (((∑ i : Fin 8, OMA_A227599_H1.z7 x i) / 8) ^ 8 / OMA_A227599_H1.Z7 x) ^ (n - 1)).re) := by
      intro x
      have heval :
          MvPolynomial.eval₂ (𝒸               ℂ) (OMA_A227599_H1.z7 x)
            (OMA_A227599_H1.SPoly ^ (8 * n)) / (OMA_A227599_H1.Z7 x) ^ n =
          (((8 : ℝ) ^ (8 * n) : ℝ) : ℂ) *
            (((∑ i : Fin 8, OMA_A227599_H1.z7 x i) / 8) ^ 8 / OMA_A227599_H1.Z7 x *
              (((∑ i : Fin 8, OMA_A227599_H1.z7 x i) / 8) ^ 8 / OMA_A227599_H1.Z7 x) ^ (n - 1)) := by
        rw [MvPolynomial.eval₂_pow, OMA_A227599_H1.eval_SPoly]
        have hpow_comb :
            (((∑ i : Fin 8, OMA_A227599_H1.z7 x i) / 8) ^ 8 / OMA_A227599_H1.Z7 x) *
            (((∑ i : Fin 8, OMA_A227599_H1.z7 x i) / 8) ^ 8 / OMA_A227599_H1.Z7 x) ^ (n - 1) =
            (((∑ i : Fin 8, OMA_A227599_H1.z7 x i) / 8) ^ 8 / OMA_A227599_H1.Z7 x) ^ n := by
          rw [← pow_succ', show n - 1 + 1 = n by omega]
        rw [hpow_comb, div_pow, div_pow, div_pow, ← pow_mul, ← pow_mul]
        push_cast
        have h7 : (8 : ℂ) ≠ 0 := by norm_num
        have hZx : OMA_A227599_H1.Z7 x ≠ 0 := hZ_ne x
        field_simp [h7, hZx]
      rw [heval, 𝔧                    ]
      ring
    simp_rw [hscale, 𝓉                               ]
    rw [mul_div_assoc]
    rfl

end OMACombCase1


namespace OMACombCase2


open Filter Finset MeasureTheory Set
open scoped Topology Pointwise

section GenericGaussian

private def ang (d : ℕ) (x : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cases 0 x

private noncomputable def zz (d : ℕ) (x : Fin d → ℝ) (i : Fin (d + 1)) : ℂ :=
  𝒥           (Complex.I * (ang d x i : ℂ))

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
  simp_rw [ang_smul, ← 𝒵             , mul_div_assoc]

private lemma yy_smul (d : ℕ) (c : ℝ) (u : Fin d → ℝ) (i : Fin (d + 1)) :
    yy d (c • u) i = c * yy d u i := by
  unfold yy
  rw [ang_smul, mu_smul, mul_sub]

private lemma sum_yy (d : ℕ) (u : Fin d → ℝ) :
    ∑ i : Fin (d + 1), yy d u i = 0 := by
  unfold yy mu
  rw [𝓮                     , 𝒿               , 𝒳               , 𝒲               , nsmul_eq_mul]
  have hd : ((d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hd]
  ring

private lemma VV_smul (d : ℕ) (c : ℝ) (u : Fin d → ℝ) :
    VV d (c • u) = c ^ 2 * VV d u := by
  unfold VV
  simp_rw [yy_smul, mul_pow, ← 𝒵             , mul_div_assoc]

private lemma VV_nonneg (d : ℕ) (u : Fin d → ℝ) : 0 ≤ VV d u := by
  unfold VV
  exact div_nonneg (𝓭                 fun _ _ => sq_nonneg _) (by positivity)

private lemma W0_nonneg (d : ℕ) (u : Fin d → ℝ) : 0 ≤ W0 d u := by
  unfold W0
  exact 𝓔                  fun _ _ => 𝓔                  fun _ _ => abs_nonneg _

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
          refine 𝒴                 rfl fun i _ => 𝒴                 rfl fun j hj => hterm i j hj
    _ = ∏ i : Fin (d + 1), (|c| ^ d * ∏ j ∈ univ.erase i, |ang d u i - ang d u j|) := by
          refine 𝒴                 rfl fun i _ => ?_
          rw [𝒯                      , 𝒻                , 𝓛                        (mem_univ i),
            𝒳               , 𝒲               , 𝓨                 ]
    _ = |c| ^ ((d + 1) * d) * W0 d u := by
          rw [𝒯                      , 𝒻                , 𝒳               , 𝒲               ,
            ← pow_mul, mul_comm d (d + 1)]
          rfl

private lemma norm_exp_I_sub_exp_I (a b : ℝ) :
    ‖𝒥           (Complex.I * (a : ℂ)) - 𝒥           (Complex.I * (b : ℂ))‖ =
      2 * |𝓅        ((a - b) / 2)| := by
  have h1 : 𝒥           (Complex.I * (a : ℂ)) - 𝒥           (Complex.I * (b : ℂ)) =
      𝒥           (Complex.I * (((a + b) / 2 : ℝ) : ℂ)) *
        (𝒥           (Complex.I * (((a - b) / 2 : ℝ) : ℂ)) -
          𝒥           (-(Complex.I * (((a - b) / 2 : ℝ) : ℂ)))) := by
    rw [mul_sub, ← 𝓳              , ← 𝓳              ]
    congr 1
    · congr 1; push_cast; ring
    · congr 1; push_cast; ring
  have h2 : ∀ t : ℝ,
      𝒥           (Complex.I * (t : ℂ)) - 𝒥           (-(Complex.I * (t : ℂ))) =
        2 * Complex.I * (𝓅        t : ℂ) := by
    intro t
    have he1 : 𝒥           (Complex.I * (t : ℂ)) =
        (𝓋        t : ℂ) + (𝓅        t : ℂ) * Complex.I := by
      rw [mul_comm, 𝓩                ]; simp [𝓢                 , 𝓠                 ]
    have he2 : 𝒥           (-(Complex.I * (t : ℂ))) =
        (𝓋        t : ℂ) - (𝓅        t : ℂ) * Complex.I := by
      rw [show -(Complex.I * (t : ℂ)) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
        𝓩                ]
      simp [𝓢                 , 𝓠                 , sub_eq_add_neg]
    rw [he1, he2]; ring
  rw [h1, h2, norm_mul, mul_comm Complex.I _, 𝔘                            , one_mul,
    norm_mul, norm_mul, 𝖋                 , 𝖌             , mul_one, 𝖊                ,
    𝔚               ]

private lemma norm_exp_I_sub_le (a b : ℝ) :
    ‖𝒥           (Complex.I * (a : ℂ)) - 𝒥           (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  rw [norm_exp_I_sub_exp_I]
  have h := @Ģ                   ((a - b) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

private lemma WW_nonneg (d : ℕ) (x : Fin d → ℝ) : 0 ≤ WW d x := by
  unfold WW
  exact 𝓔                  fun _ _ => 𝓔                  fun _ _ => norm_nonneg _

private lemma WW_le_W0 (d : ℕ) (x : Fin d → ℝ) : WW d x ≤ W0 d x := by
  unfold WW W0
  refine 𝓚                   (fun _ _ => 𝓔                  fun _ _ => norm_nonneg _) fun i _ => ?_
  refine 𝓚                   (fun _ _ => norm_nonneg _) fun j _ => ?_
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
  rw [norm_div, norm_ZZ, div_one, norm_pow, norm_div, 𝔇                   ]
  have h : ‖SS d x‖ / ((d + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact norm_SS_le d x
  exact pow_le_one₀ (div_nonneg (norm_nonneg _) (by positivity)) h

private lemma one_sub_cos_ge (t : ℝ) (ht : |t| ≤ Real.pi) :
    (2 / Real.pi ^ 2) * t ^ 2 ≤ 1 - 𝓋        t := by
  have hcos : 1 - 𝓋        t = 2 * (𝓅        (t / 2)) ^ 2 := by
    have := 𝕘                 (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    have hsq := 𝔮                      (t / 2)
    linarith
  rw [hcos]
  have habs : |t / 2| ≤ Real.pi / 2 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsin : 2 / Real.pi * |t / 2| ≤ 𝓅        |t / 2| :=
    ę               (abs_nonneg _) habs
  have hsin_eq : 𝓅        |t / 2| = |𝓅        (t / 2)| := by
    rcases le_or_gt 0 (t / 2) with h | h
    · have ht2 : t / 2 ≤ Real.pi / 2 := by rw [abs_of_nonneg h] at habs; exact habs
      rw [abs_of_nonneg h, abs_of_nonneg (𝔖                                  h (by linarith [𝓼          , ht2]))]
    · have ht2 : -(t / 2) ≤ Real.pi / 2 := by rw [abs_of_neg h] at habs; exact habs
      rw [abs_of_neg h, 𝔭           , abs_of_nonpos]
      have : 0 ≤ 𝓅        (-(t / 2)) :=
        𝔖                                  (by linarith) (by linarith [𝓼          , ht2])
      rw [𝔭           ] at this; linarith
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
    ‖SS d x‖ ^ 2 = ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), 𝓋        (ang d x i - ang d x j) := by
  have hre : (SS d x).re = ∑ i : Fin (d + 1), 𝓋        (ang d x i) := by
    unfold SS zz
    rw [𝖄             ]
    refine 𝒩                rfl fun i _ => ?_
    rw [mul_comm, 𝓩                , ← 𝓢                 , ← 𝓠                 ]
    simp only [𝖘             , 𝕚             , 𝓺                , 𝕍                , 𝕝           ,
      𝕞           , mul_zero, zero_mul, sub_zero, add_zero]
  have him : (SS d x).im = ∑ i : Fin (d + 1), 𝓅        (ang d x i) := by
    unfold SS zz
    rw [𝖑             ]
    refine 𝒩                rfl fun i _ => ?_
    rw [mul_comm, 𝓩                , ← 𝓢                 , ← 𝓠                 ]
    simp only [𝖙             , 𝖏             , 𝓺                , 𝕍                , 𝕝           ,
      𝕞           , mul_zero, mul_one, zero_add, add_zero]
  rw [𝖂              , 𝖎                   , ← sq, ← sq, hre, him, sq, sq,
    𝕃                 , 𝕃                 , ← 𝒽                     ]
  refine 𝒩                rfl fun i _ => ?_
  rw [← 𝒽                     ]
  refine 𝒩                rfl fun j _ => ?_
  rw [ğ           ]

private lemma norm_BB_and_QQ_le_exp (d : ℕ) (x : Fin d → ℝ) (hx : ∀ i, |x i| ≤ Real.pi) :
    let c : ℝ := 1 / (((d + 1 : ℕ) : ℝ) ^ 2 * Real.pi ^ 2)
    ‖BB d x‖ ≤ 𝒪        (-(c / 2) * ∑ m : Fin d, (x m) ^ 2) ∧
    ‖QQ d x‖ ≤ 𝒪        (-(c / 2) * ∑ m : Fin d, (x m) ^ 2) := by
  intro c
  have hc_pos : 0 < c := by unfold c; positivity
  set r : ℝ := ∑ m : Fin d, (x m) ^ 2
  have hr_nn : 0 ≤ r := 𝓭                 fun _ _ => sq_nonneg _
  have hSsq : ‖SS d x‖ ^ 2 ≤ ((d + 1 : ℕ) : ℝ) ^ 2 - (2 / Real.pi ^ 2) * r := by
    rw [norm_SS_sq_eq]
    have hdiff : ((d + 1 : ℕ) : ℝ) ^ 2 -
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), 𝓋        (ang d x i - ang d x j) =
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (1 - 𝓋        (ang d x i - ang d x j)) := by
      simp_rw [𝓮                     , 𝒿               , 𝒳               , 𝒲               ,
        nsmul_eq_mul, mul_one]
      ring
    have hge : (2 / Real.pi ^ 2) * r ≤
        ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (1 - 𝓋        (ang d x i - ang d x j)) := by
      have h0 : ∑ j : Fin (d + 1), (1 - 𝓋        (ang d x 0 - ang d x j)) ≤
          ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), (1 - 𝓋        (ang d x i - ang d x j)) :=
        Ĉ                   
          (f := fun i : Fin (d + 1) => ∑ j : Fin (d + 1), (1 - 𝓋        (ang d x i - ang d x j)))
          (fun i _ => 𝓭                 fun j _ => by linarith [ġ               (ang d x i - ang d x j)])
          (mem_univ (0 : Fin (d + 1)))
      have h0' : (2 / Real.pi ^ 2) * r ≤ ∑ j : Fin (d + 1), (1 - 𝓋        (ang d x 0 - ang d x j)) := by
        rw [Fin.sum_univ_succ]
        have hzero : 1 - 𝓋        (ang d x 0 - ang d x 0) = 0 := by simp
        rw [hzero, zero_add]
        dsimp only [r]
        rw [𝒵             ]
        refine 𝕒                 fun m _ => ?_
        have hang : ang d x 0 - ang d x m.succ = -x m := by simp [ang]
        rw [hang, Ġ           ]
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
    rw [norm_div, norm_ZZ, div_one, norm_pow, norm_div, 𝔇                   ]
    change a ^ (d + 1) ≤ 𝒪        (-(c / 2) * r)
    have hexp : a ≤ 𝒪        (-c * r) := by
      calc a ≤ 1 - c * r := ha_le
        _ = -c * r + 1 := by ring
        _ ≤ 𝒪        (-c * r) := 𝕏                   _
    calc
      a ^ (d + 1) ≤ (𝒪        (-c * r)) ^ (d + 1) := pow_le_pow_left₀ ha_nn hexp (d + 1)
      _ = 𝒪        (((d + 1 : ℕ) : ℝ) * (-c * r)) := by rw [← 𝔛               ]
      _ ≤ 𝒪        (-(c / 2) * r) := by
          apply 𝔅.mpr              
          have h1 : (1 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos d
          nlinarith [mul_nonneg hc_pos.le hr_nn]
  · unfold QQ
    rw [norm_div, norm_ZZ, div_one, norm_prod]
    have hfac : ∀ i : Fin (d + 1),
        ‖(SS d x + zz d x i) / ((d + 2 : ℕ) : ℂ)‖ ≤
          𝒪        (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r) := by
      intro i
      rw [norm_div, 𝔇                   ]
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
        _ ≤ 𝒪        (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r) := 𝕏                   _
    calc
      ∏ i : Fin (d + 1), ‖(SS d x + zz d x i) / ((d + 2 : ℕ) : ℂ)‖
        ≤ ∏ _i : Fin (d + 1), 𝒪        (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r) :=
            𝓚                   (fun _ _ => norm_nonneg _) (fun i _ => hfac i)
      _ = (𝒪        (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r)) ^ (d + 1) := by
            rw [𝒻                , 𝒳               , 𝒲               ]
      _ = 𝒪        (((d + 1 : ℕ) : ℝ) * (-(((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) * c * r)) := by
            rw [← 𝔛               ]
      _ ≤ 𝒪        (-(c / 2) * r) := by
            apply 𝔅.mpr              
            have hcoef : (1 / 2 : ℝ) ≤ ((d + 1 : ℕ) : ℝ) * (((d + 1 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ)) := by
              have hd2 : (0 : ℝ) < ((d + 2 : ℕ) : ℝ) := by positivity
              rw [← mul_div_assoc, le_div_iff₀ hd2]
              have hd0 : (0 : ℝ) ≤ (d : ℝ) := 𝓈               d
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
        rw [← Ğ           ]; congr 1; ring
      have hfac : (t ^ 2) ^ d * 𝒪        (-(b / 2) * t ^ 2) ≤ (d.factorial : ℝ) / (b / 2) ^ d := by
        have hle := Ę                             ((b / 2) * t ^ 2) (by positivity) d
        have hpos : 0 < 𝒪        ((b / 2) * t ^ 2) := 𝓘            _
        rw [mul_pow] at hle
        have hmul : (b / 2) ^ d * (t ^ 2) ^ d ≤ (d.factorial : ℝ) * 𝒪        ((b / 2) * t ^ 2) := by
          rw [div_le_iff₀ (by positivity : (0 : ℝ) < (d.factorial : ℝ))] at hle
          linarith
        rw [show -(b / 2) * t ^ 2 = -((b / 2) * t ^ 2) by ring, Ĝ           ,
          ← div_eq_mul_inv, div_le_div_iff₀ hpos (by positivity)]
        linarith
      have h1e : 1 * 𝒪        (-(b / 2) * t ^ 2) ≤ 1 := by
        rw [one_mul, ĝ                  ]; nlinarith [sq_nonneg t]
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
            apply mul_le_mul_of_nonneg_right _ (𝓘            _).le
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    obtain ⟨C, _, hC⟩ := hbd
    refine ((integrable_exp_neg_mul_sq (by positivity : 0 < b / 2)).const_mul C).mono' ?_ ?_
    · exact (by fun_prop : Continuous fun t : ℝ => (1 + |t|) ^ (2 * d) * 𝒪        (-b * t ^ 2)).aestronglyMeasurable
    · filter_upwards with t
      rw [𝔐                   (by positivity)]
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
            refine 𝓚                   (fun _ _ => 𝓔                  fun _ _ => abs_nonneg _) fun i _ => ?_
            refine 𝓚                   (fun _ _ => abs_nonneg _) fun j _ => hab _ _
      _ = (∏ i : Fin (d + 1), (1 + |ang d u i|) ^ d) *
            (∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, (1 + |ang d u j|)) := by
            simp_rw [𝒯                      , 𝒻                ,
              𝓛                        (mem_univ _), 𝒳               , 𝒲               ,
              𝓨                 ]
      _ = ∏ i : Fin (d + 1), (1 + |ang d u i|) ^ (2 * d) := by
            have hswap : (∏ i : Fin (d + 1), ∏ j ∈ univ.erase i, (1 + |ang d u j|)) =
                ∏ j : Fin (d + 1), (1 + |ang d u j|) ^ d := by
              have h1 : ∀ i : Fin (d + 1),
                  (∏ j ∈ univ.erase i, (1 + |ang d u j|)) =
                  ∏ j : Fin (d + 1), if j ≠ i then (1 + |ang d u j|) else 1 := by
                intro i
                rw [← 𝕌                 ]
                congr 1; ext j; simp [𝓱               , 𝓃                ]
              simp_rw [h1]
              rw [č               ]
              refine 𝒴                 rfl fun j _ => ?_
              rw [← 𝕌                 ]
              have hfilt : univ.filter (fun i : Fin (d + 1) => j ≠ i) = univ.erase j := by
                ext i; simp [𝓱               , ne_comm]
              rw [hfilt, 𝒻                , 𝓛                        (mem_univ j),
                𝒳               , 𝒲               , 𝓨                 ]
            rw [hswap, ← 𝒯                      ]
            refine 𝒴                 rfl fun i _ => ?_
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
    rw [𝔐                   (mul_nonneg (W0_nonneg d u) (𝓘            _).le)]
    rw [𝒯                      , ← ě           , ← 𝒵             ]
    exact mul_le_mul_of_nonneg_right (hle_W0 u) (𝓘            _).le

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
            𝕒                 fun m _ => hterm m
      _ = 2 * (∑ m : Fin d, (yy d u m.succ) ^ 2) + 2 * (d : ℝ) * (yy d u 0) ^ 2 := by
            rw [𝒽                     , ← 𝒵             , 𝒿               , 𝒳               ,
              𝒲               , nsmul_eq_mul]; ring
      _ ≤ 2 * ((d + 1 : ℕ) : ℝ) * ((yy d u 0) ^ 2 + ∑ m : Fin d, (yy d u m.succ) ^ 2) := by
            have hs_nn : 0 ≤ ∑ m : Fin d, (yy d u m.succ) ^ 2 :=
              𝓭                 fun _ _ => sq_nonneg _
            have hd_nn : (0 : ℝ) ≤ (d : ℝ) := 𝓈               d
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
      exact hW0.mul (𝕎.comp                   (continuous_const.mul hVV))
    exact hcont.aestronglyMeasurable
  · filter_upwards with u
    rw [𝔐                   (mul_nonneg (W0_nonneg d u) (𝓘            _).le)]
    apply mul_le_mul_of_nonneg_left _ (W0_nonneg d u)
    apply 𝔅.mpr              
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
    have h1 := 𝕪                          (continuous_const_smul c).measurable.aemeasurable
      (by rw [hmap]; exact hf.smul_measure _)
    rw [hmap, 𝕨                                  , ENNReal.toReal_ofReal (by positivity),
      smul_eq_mul] at h1
    exact h1.symm
  rw [hint, abs_of_pos (inv_pos.mpr hc), inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hc.ne'),
    one_mul]

private lemma integral_W0_exp_VV_pos (d : ℕ) (a : ℝ) (ha : 0 < a) :
    0 < ∫ u : Fin d → ℝ, W0 d u * 𝒪        (-a * VV d u) := by
  let f : (Fin d → ℝ) → ℝ := fun u => W0 d u * 𝒪        (-a * VV d u)
  have hf_nn : 0 ≤ f := fun u => mul_nonneg (W0_nonneg d u) (𝓘            _).le
  have hf_int : Integrable f volume := integrable_W0_exp_VV d a ha
  rw [𝕩                                                hf_nn hf_int]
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
    exact hW0.mul (𝕎.comp                   (continuous_const.mul hVV))
  let u0 : Fin d → ℝ := fun m => ((m.1 + 1 : ℕ) : ℝ)
  have hu0 : 0 < f u0 := by
    apply mul_pos _ (𝓘            _)
    unfold W0
    refine 𝔜               fun i _ => 𝔜               fun j hj => ?_
    have hne : i ≠ j := (𝓱.mp                hj).1.symm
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
        𝓑.comp                       tendsto_natCast_atTop_atTop
      have hmul : Tendsto (fun n : ℕ => 2 * 𝒜         n) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num) hsq
      exact tendsto_const_nhds.div_atTop hmul
    have hderiv : HasDerivAt 𝓅        1 0 := by simpa using Ě                   0
    have hslope := hderiv.tendsto_slope_zero_right
    have hslope' : Tendsto (fun x : ℝ => 𝓅        x / x) (𝓝[≠] 0) (𝓝 1) := by
      have h0 := hderiv.tendsto_slope_zero
      refine h0.congr fun x => ?_
      simp [smul_eq_mul, div_eq_inv_mul]
    have hne : ∀ᶠ n : ℕ in atTop, t / (2 * 𝒜         n) ≠ 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hpos : 0 < 𝒜         n := 𝓍.mpr             (by exact_mod_cast hn)
      exact div_ne_zero ht (by positivity)
    have hcomp : Tendsto (fun n : ℕ => 𝓅        (t / (2 * 𝒜         n)) / (t / (2 * 𝒜         n)))
        atTop (𝓝 1) :=
      hslope'.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs hne)
    have hres := hcomp.const_mul (t / 2)
    rw [mul_one] at hres
    refine hres.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : (𝒜         n : ℝ) ≠ 0 := (𝓍.mpr             (by exact_mod_cast hn)).ne'
    field_simp [ht, hpos]

private lemma abs_sin_sub_le_cube (x : ℝ) : |𝓅        x - x| ≤ |x| ^ 3 / 6 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    have h1 := 𝕀                    hpos
    have h2 := 𝕢           hpos
    rw [𝔭           ] at h1 h2
    rw [abs_of_neg hx, abs_of_nonneg (by linarith)]
    linarith [show (-x) ^ 3 = -(x ^ 3) by ring]
  · simp
  · have h1 := 𝕀                    hx
    have h2 := 𝕢           hx
    rw [abs_of_pos hx, abs_of_nonpos (by linarith)]
    linarith

private lemma tendsto_nat_mul_exp_I_rem (y : ℝ) :
    Tendsto (fun n : ℕ => (n : ℂ) * (𝒥           (Complex.I * ((y / 𝒜         n : ℝ) : ℂ)) - 1 -
      Complex.I * ((y / 𝒜         n : ℝ) : ℂ))) atTop (𝓝 ((-(y ^ 2 / 2) : ℝ) : ℂ)) := by
  have hre : Tendsto (fun n : ℕ => (n : ℝ) * (𝓋        (y / 𝒜         n) - 1)) atTop
      (𝓝 (-(y ^ 2 / 2))) := by
    have h := ((tendsto_sqrt_mul_sin_div y).pow 2).const_mul (-2 : ℝ)
    have hlim : (-2 : ℝ) * (y / 2) ^ 2 = -(y ^ 2 / 2) := by ring
    rw [hlim] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hcos : 𝓋        (y / 𝒜         n) - 1 = -2 * (𝓅        (y / (2 * 𝒜         n))) ^ 2 := by
      have := 𝕘                 (y / (2 * 𝒜         n))
      rw [show 2 * (y / (2 * 𝒜         n)) = y / 𝒜         n by ring] at this
      have hsq := 𝔮                      (y / (2 * 𝒜         n))
      linarith
    rw [hcos, mul_pow, 𝓌            (𝓈               n)]
    ring
  have him : Tendsto (fun n : ℕ => (n : ℝ) * (𝓅        (y / 𝒜         n) - y / 𝒜         n))
      atTop (𝓝 0) := by
    have hbd : Tendsto (fun n : ℕ => |y| ^ 3 / (6 * 𝒜         n)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ => 6 * 𝒜         n) atTop atTop :=
        Tendsto.const_mul_atTop (by norm_num)
          (𝓑.comp                       tendsto_natCast_atTop_atTop)
      exact tendsto_const_nhds.div_atTop hsq
    refine squeeze_zero_norm' ?_ hbd
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < 𝒜         n := 𝓍.mpr             (by exact_mod_cast hn)
    rw [𝔚               , abs_mul, abs_of_nonneg (𝓈               n)]
    calc
      (n : ℝ) * |𝓅        (y / 𝒜         n) - y / 𝒜         n|
        ≤ (n : ℝ) * (|y / 𝒜         n| ^ 3 / 6) :=
            mul_le_mul_of_nonneg_left (abs_sin_sub_le_cube _) (𝓈               n)
      _ = |y| ^ 3 / (6 * 𝒜         n) := by
            rw [abs_div, abs_of_pos hpos, div_pow]
            have hsq : 𝒜         n ^ 2 = (n : ℝ) := 𝓌            (𝓈               n)
            have h3 : 𝒜         n ^ 3 = (n : ℝ) * 𝒜         n := by rw [pow_succ', hsq, mul_comm]
            rw [h3]
            field_simp [hpos.ne', (show (n : ℝ) ≠ 0 by exact_mod_cast Nat.pos_of_ne_zero (by omega) |>.ne')]
  have hcomb : Tendsto (fun n : ℕ =>
      (((n : ℝ) * (𝓋        (y / 𝒜         n) - 1) : ℝ) : ℂ) +
        Complex.I * (((n : ℝ) * (𝓅        (y / 𝒜         n) - y / 𝒜         n) : ℝ) : ℂ))
      atTop (𝓝 (((-(y ^ 2 / 2) : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ))) :=
    (𝓀.continuousAt.tendsto.comp                         hre).add
      (tendsto_const_nhds.mul (𝓀.continuousAt.tendsto.comp                         him))
  simp only [𝓎                  , mul_zero, add_zero] at hcomb
  refine hcomb.congr fun n => ?_
  rw [mul_comm Complex.I ((y / 𝒜         n : ℝ) : ℂ), 𝓩                ]
  simp only [← 𝓢                 , ← 𝓠                 , 𝔸                 , 𝖆                 ,
    𝖇                 , 𝓿                     ]
  ring

private lemma tendsto_inv_natCast_complex :
    Tendsto (fun n : ℕ => ((n : ℂ))⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hc := 𝓀.continuousAt.tendsto.comp                         h
  rw [𝓎                  ] at hc
  exact hc.congr fun n => by simp

private lemma tendsto_pow_sub_one_exp {w : ℕ → ℂ} {L : ℂ}
    (hw : Tendsto (fun n : ℕ => (n : ℂ) * w n) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => (1 + w n) ^ (n - 1)) atTop (𝓝 (𝒥           L)) := by
  have hw0 : Tendsto w atTop (𝓝 0) := by
    have hmul := tendsto_inv_natCast_complex.mul hw
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := 𝒹.mpr                (by omega)
    rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  have hlog : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℂ) * 𝔄           (1 + w n)) atTop (𝓝 L) := by
    have hderiv : HasDerivAt 𝔄           1 1 := by
      simpa using 𝖒                      (show (1 : ℂ) ∈ 𝖃                 by left; norm_num)
    have hslope : Tendsto (fun z : ℂ => if z = 0 then (1 : ℂ) else 𝔄           (1 + z) / z)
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
    have hq : Tendsto (fun n : ℕ => if w n = 0 then (1 : ℂ) else 𝔄           (1 + w n) / w n)
        atTop (𝓝 1) := hslope.comp hw0
    have hratio : Tendsto (fun n : ℕ => ((n - 1 : ℕ) : ℂ) / (n : ℂ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℂ) - ((n : ℂ))⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub tendsto_inv_natCast_complex
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℂ) ≠ 0 := 𝒹.mpr                (by omega)
      rw [𝔴            hn, 𝔙           , sub_div, div_self hn0, one_div]
    have hprod := (hratio.mul hw).mul hq
    rw [one_mul, mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℂ) ≠ 0 := 𝒹.mpr                (by omega)
    by_cases hwz : w n = 0
    · simp [hwz]
    · rw [if_neg hwz]
      field_simp [hn0, hwz]
  have hexp := (𝓪.continuousAt.tendsto                     ).comp hlog
  refine hexp.congr' ?_
  have hne : ∀ᶠ n : ℕ in atTop, 1 + w n ≠ 0 := by
    have h1 : Tendsto (fun n : ℕ => 1 + w n) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add hw0
    exact h1.eventually_ne one_ne_zero
  filter_upwards [hne] with n hn
  change 𝒥           (((n - 1 : ℕ) : ℂ) * 𝔄           (1 + w n)) = (1 + w n) ^ (n - 1)
  rw [𝔎                  , 𝖓               hn]

private lemma tendsto_finset_prod_expansion {ι : Type*} (s : Finset ι)
    (a L : ι → ℂ) (b : ι → ℕ → ℂ)
    (hb : ∀ i ∈ s, Tendsto (fun n : ℕ => (n : ℂ) * b i n) atTop (𝓝 (L i))) :
    Tendsto (fun n : ℕ => (n : ℂ) *
      ((∏ i ∈ s, (1 + a i / (𝒜         n : ℂ) + b i n)) - 1 -
        (∑ i ∈ s, a i) / (𝒜         n : ℂ)))
      atTop (𝓝 ((∑ i ∈ s, L i) + ((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, (a i) ^ 2) / 2)) := by
  classical
  induction s using Đ                with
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
      have h := tendsto_inv_atTop_zero.comp (𝓑.comp                       tendsto_natCast_atTop_atTop)
      have hc := 𝓀.continuousAt.tendsto.comp                         h
      rw [𝓎                  ] at hc
      exact hc.congr fun n => by simp
    have hR0 : Tendsto R atTop (𝓝 0) := by
      have hmul := tendsto_inv_natCast_complex.mul hih
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℂ) ≠ 0 := 𝒹.mpr                (by omega)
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
      rw [𝓁                 hk, 𝓁                 hk, 𝓁                 hk]
      dsimp only [RL, A]
      ring
    rw [hlim_eq] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsq : ((𝒜         n : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
      exact_mod_cast 𝓌            (𝓈               n)
    have hsq0 : ((𝒜         n : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (𝓍.mpr             (by exact_mod_cast hn)).ne'
    rw [𝕊                  hk, 𝓁                 hk]
    have hP : ∏ i ∈ s, (1 + a i / ((𝒜         n : ℝ) : ℂ) + b i n) =
        1 + A / ((𝒜         n : ℝ) : ℂ) + R n := by
      dsimp only [R]; ring
    rw [hP]
    have hdiv : (n : ℂ) * (a k / ((𝒜         n : ℝ) : ℂ) * (A / ((𝒜         n : ℝ) : ℂ))) =
        a k * A := by
      have hn0 : (n : ℂ) ≠ 0 := 𝒹.mpr                (show n ≠ 0 by omega)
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
    BB d x = ((∑ i : Fin (d + 1), 𝒥           (Complex.I * (yy d x i : ℂ))) /
      ((d + 1 : ℕ) : ℂ)) ^ (d + 1) := by
  unfold BB SS ZZ zz yy
  have hshift : ∀ i : Fin (d + 1),
      𝒥           (Complex.I * (ang d x i : ℂ)) =
        𝒥           (Complex.I * (mu d x : ℂ)) * 𝒥           (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ)) := by
    intro i; rw [← 𝓳              ]; congr 1; push_cast; ring
  have hsum : (∑ i : Fin (d + 1), 𝒥           (Complex.I * (ang d x i : ℂ))) =
      𝒥           (Complex.I * (mu d x : ℂ)) *
        ∑ i : Fin (d + 1), 𝒥           (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ)) := by
    rw [𝒵             ]; refine 𝒩                rfl fun i _ => hshift i
  have hprod : (∏ i : Fin (d + 1), 𝒥           (Complex.I * (ang d x i : ℂ))) =
      (𝒥           (Complex.I * (mu d x : ℂ))) ^ (d + 1) := by
    have h1 : (∏ i : Fin (d + 1), 𝒥           (Complex.I * (ang d x i : ℂ))) =
        𝒥           (∑ i : Fin (d + 1), Complex.I * (ang d x i : ℂ)) := by
      rw [𝕖              ]
    rw [h1, ← 𝒵             , ← 𝔎                  ]
    congr 1
    unfold mu
    have hd : ((d + 1 : ℕ) : ℂ) ≠ 0 := 𝒹.mpr                (𝓂                d)
    push_cast
    field_simp [hd]
  rw [hsum, hprod, mul_div_assoc, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ (𝓏                   _))]

private lemma QQ_shift (d : ℕ) (x : Fin d → ℝ) :
    QQ d x = ∏ i : Fin (d + 1),
      (((∑ j : Fin (d + 1), 𝒥           (Complex.I * (yy d x j : ℂ))) +
        𝒥           (Complex.I * (yy d x i : ℂ))) / ((d + 2 : ℕ) : ℂ)) := by
  unfold QQ SS ZZ zz yy
  have hshift : ∀ i : Fin (d + 1),
      𝒥           (Complex.I * (ang d x i : ℂ)) =
        𝒥           (Complex.I * (mu d x : ℂ)) * 𝒥           (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ)) := by
    intro i; rw [← 𝓳              ]; congr 1; push_cast; ring
  have hsum : (∑ j : Fin (d + 1), 𝒥           (Complex.I * (ang d x j : ℂ))) =
      𝒥           (Complex.I * (mu d x : ℂ)) *
        ∑ j : Fin (d + 1), 𝒥           (Complex.I * ((ang d x j - mu d x : ℝ) : ℂ)) := by
    rw [𝒵             ]; refine 𝒩                rfl fun j _ => hshift j
  have hprod : (∏ i : Fin (d + 1), 𝒥           (Complex.I * (ang d x i : ℂ))) =
      (𝒥           (Complex.I * (mu d x : ℂ))) ^ (d + 1) := by
    rw [← 𝕖              , ← 𝒵             , ← 𝔎                  ]
    congr 1
    unfold mu
    have hd : ((d + 1 : ℕ) : ℂ) ≠ 0 := 𝒹.mpr                (𝓂                d)
    push_cast
    field_simp [hd]
  rw [hprod]
  have hnum : (∏ i : Fin (d + 1),
      ((∑ j : Fin (d + 1), 𝒥           (Complex.I * (ang d x j : ℂ))) +
        𝒥           (Complex.I * (ang d x i : ℂ))) / ((d + 2 : ℕ) : ℂ)) =
      (𝒥           (Complex.I * (mu d x : ℂ))) ^ (d + 1) *
        ∏ i : Fin (d + 1),
          (((∑ j : Fin (d + 1), 𝒥           (Complex.I * ((ang d x j - mu d x : ℝ) : ℂ))) +
            𝒥           (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ))) / ((d + 2 : ℕ) : ℂ)) := by
    have hfac : ∀ i : Fin (d + 1),
        ((∑ j : Fin (d + 1), 𝒥           (Complex.I * (ang d x j : ℂ))) +
          𝒥           (Complex.I * (ang d x i : ℂ))) / ((d + 2 : ℕ) : ℂ) =
        𝒥           (Complex.I * (mu d x : ℂ)) *
          (((∑ j : Fin (d + 1), 𝒥           (Complex.I * ((ang d x j - mu d x : ℝ) : ℂ))) +
            𝒥           (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ))) / ((d + 2 : ℕ) : ℂ)) := by
      intro i; rw [hsum, hshift i, ← mul_add, mul_div_assoc]
    calc
      _ = ∏ i : Fin (d + 1), (𝒥           (Complex.I * (mu d x : ℂ)) *
            (((∑ j : Fin (d + 1), 𝒥           (Complex.I * ((ang d x j - mu d x : ℝ) : ℂ))) +
              𝒥           (Complex.I * ((ang d x i - mu d x : ℝ) : ℂ))) / ((d + 2 : ℕ) : ℂ))) :=
          𝒴                 rfl fun i _ => hfac i
      _ = _ := by rw [𝒯                      , 𝒻                , 𝒳               , 𝒲               ]
  rw [hnum, mul_div_cancel_left₀ _ (pow_ne_zero _ (𝓏                   _))]

private lemma tendsto_BB_scaled (d : ℕ) (u : Fin d → ℝ) :
    Tendsto (fun n : ℕ => BB d ((𝒜         n)⁻¹ • u) ^ (n - 1)) atTop
      (𝓝 (𝒥           (-(((d + 1 : ℕ) : ℂ) / 2) * (VV d u : ℂ)))) := by
  let r : Fin (d + 1) → ℕ → ℂ := fun i n =>
    𝒥           (Complex.I * ((yy d u i / 𝒜         n : ℝ) : ℂ)) - 1 -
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
      simp only [𝔷                 , 𝔹                 , 𝔶                 , 𝔬                   ,
        𝓜                 , 𝓿                     , 𝓖                     , ← 𝓬             ]
      ring
    rw [hlim] at hdiv
    refine hdiv.congr fun n => ?_
    dsimp only [s]
    rw [← 𝒵             , mul_div_assoc]
  have hs0 : Tendsto s atTop (𝓝 0) := by
    have hmul := tendsto_inv_natCast_complex.mul hs
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [← mul_assoc, inv_mul_cancel₀ (𝒹.mpr                (by omega)), one_mul]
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
      simp_rw [this, ← 𝒵             , ← 𝓜                 , sum_yy, 𝓎                  , mul_zero]
    have hsum_e : (∑ i : Fin (d + 1), 𝒥           (Complex.I * (yy d ((𝒜         n)⁻¹ • u) i : ℂ))) =
        ((d + 1 : ℕ) : ℂ) + ∑ i : Fin (d + 1), r i n := by
      have he : ∀ i : Fin (d + 1),
          𝒥           (Complex.I * (yy d ((𝒜         n)⁻¹ • u) i : ℂ)) =
            1 + Complex.I * ((yy d u i / 𝒜         n : ℝ) : ℂ) + r i n := by
        intro i
        rw [yy_smul, inv_mul_eq_div]
        dsimp only [r]; ring
      simp_rw [he, 𝒽                     , 𝒿               , 𝒳               , 𝒲               ,
        nsmul_eq_mul, mul_one, hsum_y, add_zero]
    rw [hsum_e, add_div, div_self (𝒹.mpr                (𝓂                d))]
  rw [hBB]

private lemma tendsto_QQ_scaled (d : ℕ) (u : Fin d → ℝ) :
    Tendsto (fun n : ℕ => QQ d ((𝒜         n)⁻¹ • u) ^ (n - 1)) atTop
      (𝓝 (𝒥           (-(((d + 1 : ℕ) : ℂ) / 2) *
        ((((d + 1 : ℕ) * (d + 3 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (VV d u : ℂ)))) := by
  let r : Fin (d + 1) → ℕ → ℂ := fun i n =>
    𝒥           (Complex.I * ((yy d u i / 𝒜         n : ℝ) : ℂ)) - 1 -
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
      have hd1 : ((d + 1 : ℕ) : ℂ) ≠ 0 := 𝒹.mpr                (𝓂                d)
      have hd2 : ((d + 2 : ℕ) : ℂ) ≠ 0 := 𝒹.mpr                (𝓂                (d + 1))
      simp only [𝔷                 , 𝔹                 , 𝔶                 , 𝔬                   ,
        𝓜                 , 𝓿                     , 𝓖                     , ← 𝓬             ]
      field_simp [hd1, hd2]
      ring
    rw [hlim] at hdiv
    refine hdiv.congr fun n => ?_
    dsimp only [b]
    rw [← 𝒵             , ← mul_add, mul_div_assoc]
  have hexp_prod := tendsto_finset_prod_expansion (univ : Finset (Fin (d + 1))) a L b hb
  have hsum_a : ∑ i : Fin (d + 1), a i = 0 := by
    dsimp only [a]
    simp_rw [← 𝓬             , ← 𝒵             , ← 𝓜                 , sum_yy,
      𝓎                  , mul_zero, zero_div]
  simp only [hsum_a, zero_div, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_sub] at hexp_prod
  have hlim_eq : (∑ i : Fin (d + 1), L i) + (-(∑ i : Fin (d + 1), (a i) ^ 2)) / 2 =
      -(((d + 1 : ℕ) : ℂ) / 2) *
        ((((d + 1 : ℕ) * (d + 3 : ℕ) : ℝ) / ((d + 2 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) * (VV d u : ℂ) := by
    have hsum_yy2 : ∑ i : Fin (d + 1), (yy d u i : ℂ) ^ 2 = ((d + 1 : ℕ) : ℂ) * (VV d u : ℂ) := by
      unfold VV
      have hd1 : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast 𝓂                d
      push_cast
      rw [mul_div_cancel₀ _ hd1]
    have hsumL : ∑ i : Fin (d + 1), L i = -(((d + 1 : ℕ) : ℂ) / 2) * (VV d u : ℂ) := by
      dsimp only [L]
      rw [← 𝓬             , 𝓖                     , 𝒽                     , 𝒿               ,
        𝒳               , 𝒲               , nsmul_eq_mul, hsum_yy2]
      have hd2 : ((d : ℂ) + 2) ≠ 0 := by exact_mod_cast 𝓂                (d + 1)
      push_cast
      field_simp [hd2]
      ring
    have hsuma2 : ∑ i : Fin (d + 1), (a i) ^ 2 =
        -(((d + 1 : ℕ) : ℂ) * (VV d u : ℂ)) / ((d + 2 : ℕ) : ℂ) ^ 2 := by
      dsimp only [a]
      have hterm : ∀ i : Fin (d + 1),
          (Complex.I * (yy d u i : ℂ) / ((d + 2 : ℕ) : ℂ)) ^ 2 =
            -((yy d u i : ℂ) ^ 2) / ((d + 2 : ℕ) : ℂ) ^ 2 := by
        intro i; rw [div_pow, mul_pow, 𝖛           ]; ring
      simp_rw [hterm, ← 𝓬             , 𝓖                     , hsum_yy2]
    rw [hsumL, hsuma2]
    have hd2 : ((d : ℂ) + 2) ≠ 0 := by exact_mod_cast 𝓂                (d + 1)
    push_cast
    field_simp [hd2]
    ring
  rw [hlim_eq] at hexp_prod
  have hpow := tendsto_pow_sub_one_exp hexp_prod
  refine hpow.congr fun n => ?_
  congr 1
  rw [add_sub_cancel, QQ_shift]
  refine 𝒴                 rfl fun i _ => ?_
  have hsum_y : ∑ j : Fin (d + 1), Complex.I * ((yy d u j / 𝒜         n : ℝ) : ℂ) = 0 := by
    have : ∀ j : Fin (d + 1),
        Complex.I * ((yy d u j / 𝒜         n : ℝ) : ℂ) =
          (Complex.I / (𝒜         n : ℂ)) * (yy d u j : ℂ) := by
      intro j; push_cast; ring
    simp_rw [this, ← 𝒵             , ← 𝓜                 , sum_yy, 𝓎                  , mul_zero]
  have he : ∀ j : Fin (d + 1),
      𝒥           (Complex.I * (yy d ((𝒜         n)⁻¹ • u) j : ℂ)) =
        1 + Complex.I * ((yy d u j / 𝒜         n : ℝ) : ℂ) + r j n := by
    intro j
    rw [yy_smul, inv_mul_eq_div]
    dsimp only [r]; ring
  rw [he i]
  have hsum_e : (∑ j : Fin (d + 1), 𝒥           (Complex.I * (yy d ((𝒜         n)⁻¹ • u) j : ℂ))) =
      ((d + 1 : ℕ) : ℂ) + ∑ j : Fin (d + 1), r j n := by
    simp_rw [he, 𝒽                     , 𝒿               , 𝒳               , 𝒲               ,
      nsmul_eq_mul, mul_one, hsum_y, add_zero]
  rw [hsum_e]
  dsimp only [a, b]
  have hd2 : ((d : ℂ) + 2) ≠ 0 := by exact_mod_cast 𝓂                (d + 1)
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
      abs_mul, abs_of_nonneg (ĕ                n)]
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
    rw [𝒯                      , 𝒻                , 𝓛                        (mem_univ i),
      𝒳               , 𝒲               , 𝓨                 ]
  simp_rw [h1]
  rw [𝒯                      , 𝒻                , 𝒳               , 𝒲               ,
    ← pow_mul, mul_comm d (d + 1)]

private lemma tendsto_BB_zero (d : ℕ) (u : Fin d → ℝ) :
    Tendsto (fun n : ℕ => BB d ((𝒜         n)⁻¹ • u)) atTop (𝓝 1) := by
  have hinv : Tendsto (fun n : ℕ => (𝒜         n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (𝓑.comp                       tendsto_natCast_atTop_atTop)
  have hsmul : Tendsto (fun n : ℕ => (𝒜         n)⁻¹ • u) atTop (𝓝 (0 : Fin d → ℝ)) := by
    simpa using hinv.smul_const u
  have hcont : Continuous (BB d) := by
    have hang : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => ang d x i) := fun i =>
      Fin.cases continuous_const (fun m => continuous_apply m) i
    have hzz : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => zz d x i) := fun i =>
      𝓪.comp                      (continuous_const.mul (𝓀.comp                         (hang i)))
    unfold BB SS ZZ
    refine Continuous.div ?_ (continuous_finsetProd _ fun i _ => hzz i) ?_
    · exact (((continuous_finsetSum _ fun i _ => hzz i).div_const _).pow (d + 1))
    · intro x
      exact 𝓐.mpr                       fun i _ => 𝓏                   _
  have hBB0 : BB d 0 = 1 := by
    unfold BB SS ZZ zz ang
    have h0 : ∀ i : Fin (d + 1), 𝒥           (Complex.I * ((Fin.cases (0 : ℝ) (0 : Fin d → ℝ) i : ℝ) : ℂ)) = 1 := by
      intro i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp
    have hd1 : ((d + 1 : ℕ) : ℂ) ≠ 0 := 𝒹.mpr                (𝓂                d)
    simp only [h0, 𝒿               , 𝒳               , 𝒲               , nsmul_eq_mul, mul_one,
      div_self hd1, one_pow, 𝒻                , div_one]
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
      𝕠             {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * 𝒜         n}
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
        𝓪.comp                      (continuous_const.mul (𝓀.comp                         (hcont_ang i)))
      have hcont_WW : Continuous (WW d) :=
        continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
          ((hcont_zz i).sub (hcont_zz j)).norm
      have hcont_ZZ : Continuous (ZZ d) := continuous_finsetProd _ fun i _ => hcont_zz i
      have hne_ZZ : ∀ x, ZZ d x ≠ 0 := fun x =>
        𝓐.mpr                       fun i _ => 𝓏                   _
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
      exact mul_nonneg (W0_nonneg d u) (𝓘            _).le
    · simp only [F, if_neg hn]
      by_cases hu : ∀ i, |u i| ≤ Real.pi * 𝒜         n
      · rw [𝓴                    (show u ∈ {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * 𝒜         n} from hu)]
        have hn1 : 1 ≤ n := by omega
        have hsq_pos : 0 < 𝒜         n := 𝓍.mpr             (by exact_mod_cast hn1)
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
            simp only [x, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, 𝓌            (𝓈               n),
              div_eq_inv_mul]
          simp_rw [hterm, ← 𝓬             ]
        have hre_bd : |(BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re| ≤
            𝒪        (-(c / 4) * ∑ m : Fin d, (u m) ^ 2) := by
          calc
            |(BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re|
              ≤ ‖BB d x * (if b then QQ d x else BB d x) ^ (n - 1)‖ := 𝖚                      _
            _ = ‖BB d x‖ * ‖if b then QQ d x else BB d x‖ ^ (n - 1) := by rw [norm_mul, norm_pow]
            _ ≤ 1 * (𝒪        (-(c / 2) * ∑ m : Fin d, (x m) ^ 2)) ^ (n - 1) :=
                  mul_le_mul (norm_BB_le_one d x)
                    (pow_le_pow_left₀ (norm_nonneg _) hbase (n - 1)) (by positivity) (by norm_num)
            _ = 𝒪        (((n - 1 : ℕ) : ℝ) * (-(c / 2) * ((∑ m : Fin d, (u m) ^ 2) / (n : ℝ)))) := by
                  rw [one_mul, ← 𝔛               , hsum_x]
            _ ≤ 𝒪        (-(c / 4) * ∑ m : Fin d, (u m) ^ 2) := by
                  apply 𝔅.mpr              
                  have hr_nn : 0 ≤ ∑ m : Fin d, (u m) ^ 2 := 𝓭                 fun _ _ => sq_nonneg _
                  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
                  have hhalf : (1 / 2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
                    rw [𝔴            hn1, 𝔙           , le_div_iff₀ (by linarith)]
                    linarith
                  have hlhs : ((n - 1 : ℕ) : ℝ) * (-(c / 2) * ((∑ m : Fin d, (u m) ^ 2) / (n : ℝ))) =
                      -(((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (c / 2 * ∑ m : Fin d, (u m) ^ 2) := by ring
                  rw [hlhs]
                  nlinarith [mul_nonneg (show 0 ≤ c / 2 by positivity) hr_nn]
        rw [𝔚               , abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (WW_nonneg d x))]
        exact mul_le_mul hW hre_bd (abs_nonneg _) (W0_nonneg d u)
      · rw [𝔁                       (show u ∉ {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * 𝒜         n} from hu), norm_zero]
        exact mul_nonneg (W0_nonneg d u) (𝓘            _).le
  have hF_lim : ∀ᵐ u : Fin d → ℝ ∂volume,
      Tendsto (fun n => F n u) atTop
        (𝓝 (W0 d u * 𝒪        (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u))) := by
    filter_upwards with u
    have hpow_lim : Tendsto (fun n : ℕ =>
        (if b then QQ d ((𝒜         n)⁻¹ • u) else BB d ((𝒜         n)⁻¹ • u)) ^ (n - 1))
        atTop (𝓝 (𝒥           (-(((d + 1 : ℕ) : ℂ) / 2) * (α : ℂ) * (VV d u : ℂ)))) := by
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
      have hval : (𝒥           (-(((d + 1 : ℕ) : ℂ) / 2) * (α : ℂ) * (VV d u : ℂ))).re =
          𝒪        (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u) := by
        have harg : -(((d + 1 : ℕ) : ℂ) / 2) * (α : ℂ) * (VV d u : ℂ) =
            ((-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u : ℝ) : ℂ) := by push_cast; ring
        rw [harg, ← 𝖉                 , 𝓺                ]
      rwa [hval] at hre
    have hprod := (tendsto_WW_scaled d u).mul hre_lim
    refine hprod.congr' ?_
    have hev_in : ∀ᶠ n : ℕ in atTop, ∀ i : Fin d, |u i| ≤ Real.pi * 𝒜         n := by
      have hall : ∀ i : Fin d, ∀ᶠ n : ℕ in atTop, |u i| ≤ Real.pi * 𝒜         n := by
        intro i
        have htop : Tendsto (fun n : ℕ => Real.pi * 𝒜         n) atTop atTop :=
          Tendsto.const_mul_atTop 𝓼          
            (𝓑.comp                       tendsto_natCast_atTop_atTop)
        exact htop.eventually_ge_atTop |u i|
      exact Filter.eventually_all.mpr hall
    filter_upwards [eventually_ge_atTop 2, hev_in] with n hn hin
    simp only [F, if_neg (show ¬n < 2 by omega),
      𝓴                    (show u ∈ {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * 𝒜         n} from hin)]
  have hdct := 𝕧                                                       bound hF_meas hbound_int hF_bd hF_lim
  refine hdct.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn1 : 1 ≤ n := by omega
  have hsq_pos : 0 < 𝒜         n := 𝓍.mpr             (by exact_mod_cast hn1)
  have hset_x : MeasurableSet {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} := by
    have : {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} =
        ⋂ i : Fin d, {x : Fin d → ℝ | |x i| ≤ Real.pi} := by ext x; simp
    rw [this]
    exact MeasurableSet.iInter fun i =>
      isClosed_le (continuous_abs.comp (continuous_apply i)) continuous_const |>.measurableSet
  have hmeas_g : AEStronglyMeasurable
      (𝕠             {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi}
        (fun x => WW d x * (BB d x * (if b then QQ d x else BB d x) ^ (n - 1)).re)) volume := by
    have hcont_ang : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => ang d x i) := fun i =>
      Fin.cases continuous_const (fun m => continuous_apply m) i
    have hcont_zz : ∀ i : Fin (d + 1), Continuous (fun x : Fin d → ℝ => zz d x i) := fun i =>
      𝓪.comp                      (continuous_const.mul (𝓀.comp                         (hcont_ang i)))
    have hcont_WW : Continuous (WW d) :=
      continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
        ((hcont_zz i).sub (hcont_zz j)).norm
    have hcont_ZZ : Continuous (ZZ d) := continuous_finsetProd _ fun i _ => hcont_zz i
    have hne_ZZ : ∀ x, ZZ d x ≠ 0 := fun x =>
      𝓐.mpr                       fun i _ => 𝓏                   _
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
  rw [← 𝕫                                hset_x,
    integral_comp_smul_pi d (𝒜         n)⁻¹ (inv_pos.mpr hsq_pos) _ hmeas_g]
  have hpow_split : (𝒜         n) ^ (d * (d + 2)) * ((𝒜         n)⁻¹) ^ d =
      (𝒜         n) ^ ((d + 1) * d) := by
    rw [show d * (d + 2) = (d + 1) * d + d by ring, pow_add, inv_pow, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero d hsq_pos.ne'), mul_one]
  rw [← mul_assoc, hpow_split, ← 𝓉                               ]
  refine 𝕬                               (Filter.Eventually.of_forall fun u => ?_)
  simp only [F, if_neg (show ¬n < 2 by omega)]
  have hiff : (∀ i : Fin d, |((𝒜         n)⁻¹ • u) i| ≤ Real.pi) ↔
      (∀ i : Fin d, |u i| ≤ Real.pi * 𝒜         n) := by
    refine forall_congr' fun i => ?_
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hsq_pos]
    rw [inv_mul_le_iff₀ hsq_pos, mul_comm]
  by_cases hu : ∀ i, |u i| ≤ Real.pi * 𝒜         n
  · rw [𝓴                    (show u ∈ {u : Fin d → ℝ | ∀ i, |u i| ≤ Real.pi * 𝒜         n} from hu),
      𝓴                    (show ((𝒜         n)⁻¹ • u) ∈ {x : Fin d → ℝ | ∀ i, |x i| ≤ Real.pi} from hiff.mpr hu)]; ring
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
    rw [integral_comp_smul_pi d (𝒜         α)⁻¹ (inv_pos.mpr (𝓍.mpr             hα_pos)) g
      hg_int.aestronglyMeasurable]
    have hscale : ∀ v : Fin d → ℝ,
        g ((𝒜         α)⁻¹ • v) =
          ((𝒜         α)⁻¹) ^ ((d + 1) * d) *
            (W0 d v * 𝒪        (-(((d + 1 : ℕ) : ℝ) / 2) * VV d v)) := by
      intro v
      dsimp only [g]
      rw [W0_smul, VV_smul, abs_of_pos (inv_pos.mpr (𝓍.mpr             hα_pos))]
      simp only [inv_pow, 𝓌            hα_pos.le]
      have hcancel : -(((d + 1 : ℕ) : ℝ) / 2) * α * (α⁻¹ * VV d v) =
          -(((d + 1 : ℕ) : ℝ) / 2) * VV d v := by
        field_simp [hα_pos.ne']
      rw [hcancel]
      ring
    simp_rw [hscale, 𝓉                               ]
    rw [← mul_assoc, ← pow_add, show d + (d + 1) * d = d * (d + 2) by ring, inv_pow, one_div]
  change Tendsto _ atTop (𝓝 (∫ u : Fin d → ℝ, W0 d u * 𝒪        (-(((d + 1 : ℕ) : ℝ) / 2) * α * VV d u))) at ht
  rw [hC1] at ht
  have hdiv := ht.div hf hC0_pos.ne'
  rw [mul_div_cancel_right₀ _ hC0_pos.ne'] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hden : (((d + 1).factorial : ℝ) * (2 * Real.pi) ^ d) ≠ 0 := by positivity
  have hsq : (𝒜         n) ^ (d * (d + 2)) ≠ 0 :=
    pow_ne_zero _ (𝓍.mpr             (by exact_mod_cast hn)).ne'
  dsimp only [I]
  simp only [Pi.div_apply, 𝕗                 , ↓reduceIte]
  rw [div_div_div_cancel_right₀ hden, mul_div_mul_left _ _ hsq]

end GenericGaussian

theorem oeis_a227599_case2Proof : OMA.R_oeis_a227599_R1.H2 := by
  have h := gaussian_comparison_generic 7
  have hα : ((7 + 1 : ℕ) * (7 + 3 : ℕ) : ℝ) / ((7 + 2 : ℕ) : ℝ) ^ 2 = (80 / 81 : ℝ) := by norm_num
  have hexp : 7 * (7 + 2) = 63 := by norm_num
  dsimp only at h
  rw [hα, hexp] at h
  unfold OMA.R_oeis_a227599_R1.H2
  refine h.congr' ?_
  filter_upwards with n
  dsimp only [WW, BB, QQ, SS, ZZ, zz, ang]
  norm_num

end OMACombCase2


theorem OMA.solution : type_of% @OMA.S_oeis_a227599.main :=
  OMA.R_oeis_a227599_R1.main OMACombCase1.oeis_a227599_case1Proof OMACombCase2.oeis_a227599_case2Proof
