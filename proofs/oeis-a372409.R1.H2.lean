import OMAReductions.R_oeis_a372409_R1
import Mathlib
open Complex renaming log → 𝓬,ofReal_re → 𝓶,ofReal_im → 𝓷,exp_nat_mul → 𝓿,mul_im → 𝔂,I_re → 𝔥,I_im → 𝔦,exp_add → 𝔯,re → 𝕛,ofReal_sin → 𝕟,ofReal_cos → 𝕠,exp_mul_I → 𝕤,sub_re → 𝕻,one_re → 𝕼,mul_re → 𝕽,add_re → 𝕾,add_im → 𝕿,exp → 𝖎,sub_im → Ĉ,slitPlane → ĉ,sin → Ċ,one_im → ċ,ofReal_one → Č,ofReal_natCast → Ď,ofReal_mul → ď,ofReal_intCast → Đ,ofReal_add → đ,norm_real → Ē,norm_exp_ofReal_mul_I → ē,neg_im → Ĕ,mem_slitPlane_iff → ĕ,log_im → Ė,isPrimitiveRoot_exp → ė,intCast_re → Ę,intCast_im → ę,im_sum → Ě,imCLM_apply → ě,imCLM → Ĝ,im → ĝ,hasSum_taylorSeries_neg_log → Ğ,ext_iff → ğ,ext → Ġ,exp_sum → ġ,exp_nat_mul_two_pi_mul_I → Ģ,exp_int_mul_two_pi_mul_I → ģ,exp_eq_one_iff → Ĥ,continuous_ofReal → ĥ,continuous_im → Ħ,arg_real_mul → ħ,arg_exp_mul_I → Ĩ
open Finset renaming Icc → 𝒜,mem_filter → 𝒞,mem_Icc → 𝒢,range → 𝒦,sum_congr → 𝒩,mem_range → 𝒪,mem_product → 𝒰,mul_sum → 𝒱,mem_univ → 𝒲,Ioi → 𝒳,sum_const → 𝒻,mem_insert → 𝒾,mem_singleton → 𝓃,sum_bij → 𝓅,card_eq_sum_card_fiberwise → 𝓈,sum_add_distrib → 𝓉,disjoint_left → 𝓐,sum_insert → 𝓒,abs_sum_le_sum_abs → 𝓖,sum_le_sum → 𝓗,sum_eq_single → 𝓘,card_bij → 𝓩,univ → 𝓮,eq_empty_iff_forall_notMem → 𝓵,sum_filter → 𝓸,prod_equiv → 𝓹,card_range → 𝓺,sum_sub_distrib → 𝓻,sum_union → 𝓼,mem_union → 𝓽,mem_sigma → 𝓾,card_pair → 𝔉,prod_mul_distrib → 𝔊,sum_range_succ → 𝔔,mem_Ioi → 𝔛,Iio → 𝔢,sum_eq_zero → 𝔤,sum_empty → 𝔭,sum_mul → 𝔶,notMem_range_self → 𝕃,sum_range_succ' → 𝕏,range_add_one → 𝕘,sum_product' → 𝕜,induction_on → 𝕝,card_eq_zero → 𝕞,prod_congr → 𝕭,card_sigma → 𝕮,card_empty → 𝕯,mem_erase → 𝕶,sum_comm → 𝕹,prod_pos → 𝕺,mem_Ioo → 𝖄,mem_Iio → 𝖅,sum_singleton → Ļ,sum_nonneg → ļ,sum_neg_distrib → Ľ,sum_map → ľ,sum_fiberwise_of_maps_to → Ŀ,sum_div → ŀ,prod_subtype → Ł,prod_pow_eq_pow_sum → ł,prod_dvd_of_coprime → Ń,prod_const → ń,prod_comm → Ņ,notMem_empty → ņ,mem_map → Ň,mem_attach → ň,filter_true_of_mem → ŉ,filter → Ŋ,equivFinOfCardEq → ŋ,card_univ → Ō,card_singleton → ō,card_product → Ŏ,card_pos → ŏ,card_map → Ő,card_erase_of_mem → ő,card_attach → Œ,Ioo → œ,Icc_self → Ŕ,Icc_eq_empty_of_lt → ŕ,Icc_eq_empty_iff → Ŗ
open Fintype renaming sum_sigma → 𝕣,card_fin → 𝕬,sum_equiv → Ą,prod_sigma → ą,card_sigma → Ć,card → ć
open Int renaming cast_one → 𝓂,toNat_of_nonneg → 𝓌,cast_natCast → 𝓏,castRingHom → 𝓛,cast_neg → 𝓜,gcd_dvd_right → 𝓠,mul_ediv_cancel' → 𝓢,gcd_dvd_left → 𝓧,natCast_dvd_natCast → 𝓨,natCast_pos → 𝓫,coe_castRingHom → 𝓲,cast_pow → 𝔘,emod_nonneg → 𝔚,mul_ediv_add_emod → 𝔜,natCast_ne_zero → 𝔧,emod_lt_of_pos → 𝔪,one_le_abs → 𝕊,cast_zero → 𝕓,cast_pos → 𝕚,lt_floor_add_one → 𝕫,gcd_eq_zero_iff → 𝕴,ceil_lt_add_one → 𝕵,emod_eq_of_lt → 𝖃,gcd_mul_left → 𝖉,floor_le → 𝖕,cast_sum → 𝖖,cast_mul → 𝖗,card_Icc → 𝖘,le_ceil → 𝖛,cast_le → 𝖜,cast → Ā
open Matrix renaming of → 𝓊,of_apply → 𝓋,vandermonde → 𝓔,mul_apply → 𝓯,vandermonde_apply → 𝓱,toLin' → 𝔇,diagonal → 𝔐,det_diagonal → 𝔞,det_submatrix_equiv_self → 𝔫,det_mul → 𝔵,fromBlocks_toBlocks → 𝔹,trace_toLin'_eq → 𝕍,submatrix_apply → 𝕎,trace_diagonal → 𝕔,diagonal_apply → 𝕕,det_transpose → 𝕖,cons_val_zero → 𝕗,toLin'_pow → 𝕩,smul_apply → 𝕪,tail_cons → 𝕱,one_apply → 𝕲,head_cons → 𝕳,trace → 𝖍,diag → 𝖐,transpose_apply → Ī,toLin'_one → ī,mul_diagonal → Ĭ,map_apply → ĭ,diagonal_pow → Į,det_vandermonde_ne_zero_iff → į,det_vandermonde → İ,det_succ_row → ı,det_smul → Ĳ,det_permute → ĳ,det_one → Ĵ,det_of_isLowerTriangular → ĵ,det_fin_two → Ķ,det → ķ,cons_val_two → ĸ,cons_val_three → Ĺ,cons_val_one → ĺ
open MeasureTheory renaming volume → 𝒹
open Nat renaming mod_eq_of_lt → 𝒴,mem_divisors → 𝒶,le_of_dvd → 𝒷,mul_div_cancel' → 𝒽,gcd_dvd_right → 𝒿,Coprime → 𝓀,cast_nonneg → 𝓁,pos_of_ne_zero → 𝓆,pos_of_dvd_of_pos → 𝓍,cast_pos → 𝓑,exists_eq_add_of_le → 𝓓,mul_dvd_mul_iff_left → 𝓣,gcd_dvd_left → 𝓥,cast_ne_zero → 𝓦,add_sub_cancel → 𝓪,eq_of_mul_eq_mul_left → 𝓰,odd_iff → 𝔀,mod_add_div → 𝔁,cast_mul → 𝔃,dvd_gcd → 𝔈,dvd_add_left → 𝔏,strong_induction_on → 𝔑,cast_sum → 𝔖,cast_sub → 𝔗,mod_eq_zero_of_dvd → 𝔙,div_pos → 𝔟,div_lt_of_lt_mul → 𝔡,mod_lt → 𝔨,div_dvd_of_dvd → 𝔩,cast_one → 𝔮,dvd_antisymm → 𝔳,mul_pos → 𝔴,sqrt → 𝕄,cast_ofNat → 𝕆,prime_two → 𝕐,cast_zero → 𝕒,floor_le → 𝕙,cast → 𝕥,add_mod → 𝕦,not_odd_iff_even → 𝕧,mul_dvd_mul_left → 𝕨,div_mul_le_self → 𝕰,mul_div_cancel → 𝕸,dvd_add_right → 𝖁,add_mod_right → 𝖂,lt_succ_self → 𝖈,one_ne_zero → 𝖊,le_antisymm → 𝖋,gcd_eq_left → 𝖌,sub_self → 𝖓,cast_add → 𝖔,le_succ → 𝖙,cast_lt → 𝖚
open Polynomial renaming compRingHom → 𝔸,ofFn → 𝖞,mapRingHom → 𝖟
open Real renaming sqrt → 𝒥,sin → 𝓇,norm_eq_abs → 𝓎,sqrt_pos → 𝓴,mul_self_sqrt → 𝔅,tendsto_sqrt_atTop → 𝔎,sq_sqrt → 𝔒,dist_eq → 𝔬,sqrt_nonneg → 𝔱,pi_pos → 𝔲,sin_pos_of_pos_of_lt_pi → 𝔷,sin_add_int_mul_two_pi → 𝕀,cos → 𝕂,sqrt_mul → 𝕌,continuous_sqrt → 𝕢,sqrt_le_sqrt → 𝕷,sqrt_sq → 𝖑,le_sqrt → 𝖒,two_pi_pos → Ş,sqrt_sq_eq_abs → ş,sqrt_lt' → Š
open Ring renaming two_ne_zero → 𝔰
open ZMod renaming natCast_eq_zero_iff → 𝒬,natCast_zmod_val → 𝒯,stdAddChar → 𝒵,val_natCast → 𝒸,injective_stdAddChar → 𝓙,card → 𝓚,natCast_self → 𝓭,val_injective → 𝔄,natCast_mod → 𝔍,val_natCast_of_lt → 𝔓,stdAddChar_coe → 𝔣,isPrimitive_stdAddChar → 𝔾,val → 𝕁,ringChar_zmod_n → 𝕡,val_eq_zero → 𝖀,val_zero → 𝖏,wilsons_lemma → ŗ,pow_card_sub_one_eq_one → Ř,intCast_zmod_eq_zero_iff_dvd → ř,intCast_mod → Ś,chineseRemainder → ś,cast_descFactorial → Ŝ,castHom → ŝ


-- Adapted from the Apache-2.0 open batch PR #187184 by xor2k.

open scoped BigOperators Matrix
open Finset Polynomial

/-!
The reduced-form count and the evaluation of the character series are adapted from
`proofs/oeis-a002143.lean` by @PrimordialAA. The reduction and lattice count
apply to both odd discriminant classes modulo eight. The case $p \equiv 7 \pmod 8$
uses the two roots of the quadratic congruence at powers of $2$.
-/
namespace OMA.A002143Proof

open Real Complex Filter Finset
open scoped Topology

/-! ### Part 1: Legendre symbol helpers and trigonometric identity -/

lemma legendreSym_congr (p : ℕ) [Fact p.Prime] {a b : ℤ} (h : (a : ZMod p) = (b : ZMod p)) :
    legendreSym p a = legendreSym p b := by
  simp only [legendreSym, h]

lemma abs_legendreSym_le_one (p : ℕ) [Fact p.Prime] (a : ℤ) :
    |(legendreSym p a : ℝ)| ≤ 1 := by
  by_cases h : (a : ZMod p) = 0
  · rw [(legendreSym.eq_zero_iff p a).mpr h]; simp
  · rcases legendreSym.eq_one_or_neg_one p h with h1 | h1 <;> rw [h1] <;> norm_num

lemma legendre_neg_one_of_mod4 (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3) :
    legendreSym p (-1) = -1 := by
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := by omega
  rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_eq_if_mod_four]
  simp [h4, hodd]

lemma legendre_sub_self (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3) {r : ℕ} (hr : r ≤ p) :
    legendreSym p ((p - r : ℕ) : ℤ) = -legendreSym p (r : ℤ) := by
  have h1 : (((p - r : ℕ) : ℤ) : ZMod p) = -((r : ℤ) : ZMod p) := by
    rw [𝓏               , 𝔗            hr, 𝓭                , zero_sub, 𝓏               ]
  have h2 : legendreSym p ((p - r : ℕ) : ℤ) = legendreSym p (-(r : ℤ)) :=
    legendreSym_congr p (by simpa using h1)
  rw [h2, show -(r : ℤ) = (-1) * (r : ℤ) by ring, legendreSym.mul, legendre_neg_one_of_mod4 p h4]
  ring

lemma sum_legendre_Icc_eq_zero (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3) :
    ∑ r ∈ 𝒜          1 (p - 1), (legendreSym p r : ℝ) = 0 := by
  have hrev : ∑ r ∈ 𝒜          1 (p - 1), (legendreSym p r : ℝ) =
      ∑ r ∈ 𝒜          1 (p - 1), (legendreSym p ((p - r : ℕ) : ℤ) : ℝ) := by
    refine 𝓅              (fun r _ => p - r) ?_ ?_ ?_ ?_
    · intro r hr; simp only [𝒢             ] at hr ⊢; omega
    · intro r₁ hr₁ r₂ hr₂ h; simp only [𝒢             ] at hr₁ hr₂; omega
    · intro r hr; simp only [𝒢             ] at hr
      exact ⟨p - r, 𝒢.mpr              ⟨by omega, by omega⟩, by omega⟩
    · intro r hr; simp only [𝒢             ] at hr
      rw [Nat.sub_sub_self (by omega)]
  have hneg : ∑ r ∈ 𝒜          1 (p - 1), (legendreSym p ((p - r : ℕ) : ℤ) : ℝ) =
      -∑ r ∈ 𝒜          1 (p - 1), (legendreSym p r : ℝ) := by
    rw [← Ľ                     ]
    refine 𝒩                rfl fun r hr => ?_
    simp only [𝒢             ] at hr
    rw [legendre_sub_self p h4 (by omega)]
    push_cast
    ring
  linarith

/-- The real sine Gauss sum `G_p = ∑_{r=1}^{p-1} (r/p) sin(2πr/p)`. -/
noncomputable def sineGauss (p : ℕ) [Fact p.Prime] : ℝ :=
  ∑ r ∈ 𝒜          1 (p - 1), (legendreSym p r : ℝ) * 𝓇        (2 * π * (r : ℝ) / p)

/-- Complex exponential `e(x) = exp(2π i x)`. -/
noncomputable def eC (x : ℝ) : ℂ := 𝖎           (2 * π * Complex.I * x)

lemma eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  simp only [eC, đ                 , mul_add, 𝔯              ]

lemma eC_nat_mul (n : ℕ) (x : ℝ) : eC (n * x) = eC x ^ n := by
  simp only [eC, ď                 , Ď                     , ← 𝓿                  ]
  congr 1; ring

lemma eC_int (k : ℤ) : eC k = 1 := by
  simp only [eC, Đ                     ]
  rw [show (2 : ℂ) * π * Complex.I * k = k * (2 * π * Complex.I) by ring]
  exact ģ                                k

lemma eC_eq_cos_add_sin_mul_I (x : ℝ) :
    eC x = (𝕂        (2 * π * x) : ℂ) + (𝓇        (2 * π * x) : ℂ) * Complex.I := by
  simp only [eC]
  rw [show (2 : ℂ) * π * Complex.I * x = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [𝕤                , ← 𝕠                 , ← 𝕟                 ]

lemma eC_im (x : ℝ) : (eC x).im = 𝓇        (2 * π * x) := by
  rw [eC_eq_cos_add_sin_mul_I]
  simp only [𝕿             , 𝔂             , 𝓶                , 𝓷                ,
    𝔥           , 𝔦           , mul_one, mul_zero, add_zero, zero_add]

lemma eC_re (x : ℝ) : (eC x).re = 𝕂        (2 * π * x) := by
  rw [eC_eq_cos_add_sin_mul_I]
  simp only [𝕾             , 𝕽             , 𝓶                , 𝓷                ,
    𝔥           , 𝔦           ]
  ring

lemma norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  simp only [eC]
  rw [show (2 : ℂ) * π * Complex.I * x = ((2 * π * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact ē                             (2 * π * x)

lemma sum_eC_div_p (p : ℕ) (hp : 0 < p) (m : ℤ) :
    ∑ r ∈ 𝒦            p, eC ((m * r : ℤ) / (p : ℝ)) = if (p : ℤ) ∣ m then (p : ℂ) else 0 := by
  split_ifs with hdvd
  · obtain ⟨k, rfl⟩ := hdvd
    have h1 : ∀ r ∈ 𝒦            p, eC (((p : ℤ) * k * r : ℤ) / (p : ℝ)) = 1 := by
      intro r _
      have hp0 : (p : ℝ) ≠ 0 := 𝓦.mpr                hp.ne'
      have harg : (((p : ℤ) * k * r : ℤ) : ℝ) / (p : ℝ) = ((k * r : ℤ) : ℝ) := by
        push_cast; field_simp [hp0]
      rw [harg, eC_int]
    rw [𝒩                rfl h1]; simp
  · set ζ : ℂ := eC ((m : ℝ) / (p : ℝ))
    have hterm : ∀ r ∈ 𝒦            p, eC ((m * r : ℤ) / (p : ℝ)) = ζ ^ r := by
      intro r _
      have harg : ((m * r : ℤ) : ℝ) / (p : ℝ) = (r : ℕ) * ((m : ℝ) / (p : ℝ)) := by
        push_cast; ring
      rw [harg, eC_nat_mul]
    rw [𝒩                rfl hterm]
    have hζp : ζ ^ p = 1 := by
      rw [← eC_nat_mul]
      have hp0 : (p : ℝ) ≠ 0 := 𝓦.mpr                hp.ne'
      have : (p : ℝ) * ((m : ℝ) / (p : ℝ)) = (m : ℝ) := by field_simp [hp0]
      rw [this, eC_int]
    have hζ1 : ζ ≠ 1 := by
      intro h
      simp only [ζ, eC] at h
      rw [Ĥ                     ] at h
      obtain ⟨k, hk⟩ := h
      have hp0 : (p : ℝ) ≠ 0 := 𝓦.mpr                hp.ne'
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hm : (((m : ℝ) / (p : ℝ) : ℝ) : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero)
        linear_combination hk
      have hmr : (m : ℝ) = (k : ℝ) * (p : ℝ) := by
        have hmr' : (m : ℝ) / (p : ℝ) = (k : ℝ) := by exact_mod_cast hm
        exact (div_eq_iff hp0).mp hmr'
      have hmz : m = (p : ℤ) * k := by
        have : m = k * (p : ℤ) := by exact_mod_cast hmr
        linarith
      exact hdvd ⟨k, hmz⟩
    have : (ζ - 1) * ∑ r ∈ 𝒦            p, ζ ^ r = 0 := by
      rw [mul_comm, geom_sum_mul, hζp, sub_self]
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hζ1)

lemma sineGauss_shift (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3) (a : ℤ) :
    ∑ r ∈ 𝒜          1 (p - 1), (legendreSym p r : ℝ) * 𝓇        (2 * π * (a * r : ℤ) / p) =
      (legendreSym p a : ℝ) * sineGauss p := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  by_cases ha : (p : ℤ) ∣ a
  · obtain ⟨k, rfl⟩ := ha
    have hleg : legendreSym p ((p : ℤ) * k) = 0 := by
      rw [legendreSym.eq_zero_iff]; simp
    rw [hleg, 𝕓            , zero_mul]
    refine 𝔤                  fun r _ => ?_
    have hp0 : (p : ℝ) ≠ 0 := 𝓦.mpr                hp.ne_zero
    have harg : 2 * π * (((p : ℤ) * k * r : ℤ) : ℝ) / p = ((k * r : ℤ) : ℝ) * (2 * π) := by
      push_cast; field_simp [hp0]
    rw [harg]
    have : 𝓇        (((k * r : ℤ) : ℝ) * (2 * π)) = 0 := by
      simpa using 𝕀                           0 (k * r)
    rw [this, mul_zero]
  · set a0 : ℕ := (a % (p : ℤ)).toNat
    have ha_mod_pos : 0 < a % (p : ℤ) := by
      have hnn := 𝔚               a (𝔧.mpr                   hp.ne_zero)
      have hne : a % (p : ℤ) ≠ 0 := fun h => ha (Int.dvd_of_emod_eq_zero h)
      omega
    have ha0_pos : 1 ≤ a0 := by omega
    have ha0_lt : a0 < p := by
      have := 𝔪                  a (𝓫.mpr               hp_pos); omega
    have ha0_cast : (a0 : ℤ) = a % (p : ℤ) := 𝓌                   (by omega)
    have hleg_a : legendreSym p a = legendreSym p (a0 : ℤ) := by
      rw [ha0_cast, legendreSym.mod]
    have ha0_ne0 : (a0 : ZMod p) ≠ 0 := by
      intro h
      have hd := (𝒬                        a0 p).mp h
      have := 𝒷             (by omega) hd; omega
    have ha0_ne0' : ((a0 : ℤ) : ZMod p) ≠ 0 := by simpa using ha0_ne0
    have hleg_sq : (legendreSym p (a0 : ℤ) : ℝ) ^ 2 = 1 := by
      rcases legendreSym.eq_one_or_neg_one p ha0_ne0' with h | h <;> rw [h] <;> norm_num
    rw [hleg_a, sineGauss, 𝒱             ]
    refine 𝓅              (fun r _ => (a0 * r) % p) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [𝒢             ] at hr ⊢
      have hndvd : ¬ p ∣ a0 * r := fun h => by
        rcases hp.dvd_mul.mp h with h1 | h2
        · have := 𝒷             (by omega) h1; omega
        · have := 𝒷             (by omega) h2; omega
      have hpos : 0 < (a0 * r) % p := 𝓆                  (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
      have hlt := 𝔨          (a0 * r) hp_pos; omega
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [𝒢             ] at hr₁ hr₂
      have hz : (a0 : ZMod p) * (r₁ : ZMod p) = (a0 : ZMod p) * (r₂ : ZMod p) := by
        have h' : (((a0 * r₁) % p : ℕ) : ZMod p) = (((a0 * r₂) % p : ℕ) : ZMod p) := congrArg 𝕥        heq
        simpa [𝔍               ] using h'
      have hr_eq := mul_left_cancel₀ ha0_ne0 hz
      have hmod : r₁ % p = r₂ % p := by rw [← 𝒸               , ← 𝒸               , hr_eq]
      rwa [𝒴                (by omega), 𝒴                (by omega)] at hmod
    · intro u hu
      simp only [𝒢             ] at hu
      set v : ZMod p := (a0 : ZMod p)⁻¹ * (u : ZMod p)
      have hv0 : v ≠ 0 := by
        apply mul_ne_zero (inv_ne_zero ha0_ne0)
        intro h
        have hd := (𝒬                        u p).mp h
        have := 𝒷             (by omega) hd; omega
      have hv_pos : 1 ≤ v.val := 𝓆                  (fun h => hv0 ((𝖀                v).mp h))
      refine ⟨v.val, 𝒢.mpr              ⟨hv_pos, by have := v.val_lt; omega⟩, ?_⟩
      have h1 : (((a0 * v.val) : ℕ) : ZMod p) = (u : ZMod p) := by
        rw [𝔃           , 𝒯                    ]
        simp [v, mul_inv_cancel_left₀ ha0_ne0]
      have h2 : (((a0 * v.val) : ℕ) : ZMod p).val = (u : ZMod p).val := congrArg 𝕁        h1
      rw [𝒸               , 𝒸               ] at h2
      exact h2.trans (𝒴                (by omega))
    · intro r _
      have hsin : 𝓇        (2 * π * ((a * (r : ℤ) : ℤ) : ℝ) / p) =
          𝓇        (2 * π * ((a0 * r % p : ℕ) : ℝ) / p) := by
        have hcong : (p : ℤ) ∣ (a * (r : ℤ) - ((a0 * r % p : ℕ) : ℤ)) := by
          rw [← ř                                ]
          have ha_zm : (a : ZMod p) = (a0 : ZMod p) := by
            have := congrArg (Ā        (R := ZMod p)) ha0_cast
            simpa [Ś               ] using this.symm
          push_cast
          rw [ha_zm, sub_self]
        obtain ⟨k, hk⟩ := hcong
        have hp0 : (p : ℝ) ≠ 0 := 𝓦.mpr                hp.ne_zero
        set m0 : ℕ := a0 * r % p
        have hkr : ((a * (r : ℤ) : ℤ) : ℝ) = (m0 : ℝ) + (p : ℝ) * (k : ℝ) := by
          have hz : a * (r : ℤ) = (m0 : ℤ) + (p : ℤ) * k := by linarith
          have hr' := congrArg (Ā        (R := ℝ)) hz
          simpa only [Int.cast_add, 𝖗           , 𝓏               ] using hr'
        have harg : 2 * π * ((a * (r : ℤ) : ℤ) : ℝ) / p =
            2 * π * (m0 : ℝ) / p + k * (2 * π) := by
          rw [hkr]; field_simp [hp0]
        rw [harg, 𝕀                          ]
      have hleg_r : (legendreSym p (r : ℤ) : ℝ) =
          (legendreSym p (a0 : ℤ) : ℝ) * (legendreSym p ((a0 * r % p : ℕ) : ℤ) : ℝ) := by
        have h1 : legendreSym p ((a0 * r % p : ℕ) : ℤ) =
            legendreSym p (a0 : ℤ) * legendreSym p (r : ℤ) := by
          rw [← legendreSym.mul]
          exact legendreSym_congr p (by simp)
        rw [h1]; push_cast
        calc
          (legendreSym p (r : ℤ) : ℝ)
              = (legendreSym p (a0 : ℤ) : ℝ) ^ 2 * (legendreSym p (r : ℤ) : ℝ) := by
                  rw [hleg_sq, one_mul]
          _ = (legendreSym p (a0 : ℤ) : ℝ) * ((legendreSym p (a0 : ℤ) : ℝ) * (legendreSym p (r : ℤ) : ℝ)) := by
                  ring
      rw [hsin, hleg_r, mul_assoc]


/-- Partial sum of `L(1, χ_p)` up to `N`. -/
noncomputable def LPartial (p : ℕ) [Fact p.Prime] (N : ℕ) : ℝ :=
  ∑ n ∈ 𝒜          1 N, (legendreSym p n : ℝ) / n

/-- Partial sum of `χ_p` up to `N`. -/
noncomputable def chiSum (p : ℕ) [Fact p.Prime] (N : ℕ) : ℝ :=
  ∑ n ∈ 𝒜          1 N, (legendreSym p n : ℝ)

lemma sum_legendre_block_eq_zero (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3) (m : ℕ) :
    ∑ k ∈ 𝒦            p, (legendreSym p ((m + k : ℕ) : ℤ) : ℝ) = 0 := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have h0 : ∑ k ∈ 𝒦            p, (legendreSym p (k : ℤ) : ℝ) = 0 := by
    have hrange : 𝒦            p = insert 0 (𝒜          1 (p - 1)) := by
      ext x; simp only [𝒪               , 𝒾                , 𝒢             ]; omega
    rw [hrange, 𝓒                 (by simp)]
    simp [sum_legendre_Icc_eq_zero p h4]
  rw [← h0]
  refine 𝓅              (fun k _ => (m + k) % p) ?_ ?_ ?_ ?_
  · intro k _; exact 𝒪.mpr                (𝔨          _ hp_pos)
  · intro k₁ hk₁ k₂ hk₂ heq
    simp only [𝒪               ] at hk₁ hk₂
    have hz : ((m + k₁ : ℕ) : ZMod p) = ((m + k₂ : ℕ) : ZMod p) := by
      have h' : (((m + k₁) % p : ℕ) : ZMod p) = (((m + k₂) % p : ℕ) : ZMod p) := congrArg 𝕥        heq
      simpa [𝔍               ] using h'
    push_cast at hz
    have hkeq : (k₁ : ZMod p) = (k₂ : ZMod p) := add_left_cancel hz
    have hmod : k₁ % p = k₂ % p := by rw [← 𝒸               , ← 𝒸               , hkeq]
    rwa [𝒴                hk₁, 𝒴                hk₂] at hmod
  · intro u hu
    simp only [𝒪               ] at hu
    set v : ZMod p := (u : ZMod p) - (m : ZMod p)
    refine ⟨v.val, 𝒪.mpr                v.val_lt, ?_⟩
    have h1 : ((m + v.val : ℕ) : ZMod p) = (u : ZMod p) := by
      rw [𝖔           , 𝒯                    ]; simp [v]
    have h2 : ((m + v.val : ℕ) : ZMod p).val = (u : ZMod p).val := congrArg 𝕁        h1
    rw [𝒸               , 𝒸               , 𝒴                hu] at h2
    exact h2
  · intro k _
    congr 1
    exact legendreSym_congr p (by simp)

lemma abs_chiSum_le (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3) (N : ℕ) :
    |chiSum p N| ≤ p := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  induction N using 𝔑                       with
  | h N ih =>
    by_cases hlt : N < p
    · calc
        |chiSum p N| ≤ ∑ n ∈ 𝒜          1 N, |(legendreSym p n : ℝ)| := 𝓖                         _ _
        _ ≤ ∑ _n ∈ 𝒜          1 N, (1 : ℝ) :=
            𝓗                 fun n _ => abs_legendreSym_le_one p (n : ℤ)
        _ = (N : ℝ) := by simp
        _ ≤ (p : ℝ) := by exact_mod_cast hlt.le
    · have hge : p ≤ N := Nat.le_of_not_lt hlt
      have hsplit : chiSum p N = chiSum p (N - p) +
          ∑ k ∈ 𝒦            p, (legendreSym p (((N - p + 1) + k : ℕ) : ℤ) : ℝ) := by
        simp only [chiSum]
        have hIcc : 𝒜          1 N = 𝒜          1 (N - p) ∪ 𝒜          (N - p + 1) N := by
          ext x; simp only [𝒢             , 𝓽               ]; omega
        have hdisj : Disjoint (𝒜          1 (N - p)) (𝒜          (N - p + 1) N) := by
          rw [𝓐                   ]; intro x h1 h2; simp only [𝒢             ] at h1 h2; omega
        rw [hIcc, 𝓼                hdisj]
        congr 1
        refine 𝓅              (fun x _ => x - (N - p + 1)) ?_ ?_ ?_ ?_
        · intro x hx; simp only [𝒢             , 𝒪               ] at hx ⊢; omega
        · intro x₁ hx₁ x₂ hx₂ h; simp only [𝒢             ] at hx₁ hx₂; omega
        · intro k hk; simp only [𝒪               ] at hk
          exact ⟨N - p + 1 + k, 𝒢.mpr              ⟨by omega, by omega⟩, by omega⟩
        · intro x hx; simp only [𝒢             ] at hx
          rw [show N - p + 1 + (x - (N - p + 1)) = x by omega]
      rw [hsplit, sum_legendre_block_eq_zero p h4, add_zero]
      exact ih (N - p) (by omega)

/-- Summation by parts on `Icc (M + 1) N` against a nonincreasing nonnegative function `f`. -/
lemma abel_sum_Icc_bound (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3)
    {M N : ℕ} (hMN : M ≤ N) {f : ℕ → ℝ}
    (hf_nonneg : ∀ n, 0 ≤ f n) (hf_anti : ∀ n, M + 1 ≤ n → f (n + 1) ≤ f n) :
    |∑ n ∈ 𝒜          (M + 1) N, (legendreSym p n : ℝ) * f n| ≤ 2 * (p : ℝ) * f (M + 1) := by
  have hp0 : (0 : ℝ) ≤ p := 𝓁               p
  by_cases hEq : M = N
  · subst hEq
    have : 𝒜          (M + 1) M = ∅ := by ext x; simp
    rw [this, 𝔭               , abs_zero]
    exact mul_nonneg (mul_nonneg (by norm_num) hp0) (hf_nonneg _)
  have hlt : M < N := Nat.lt_of_le_of_ne hMN hEq
  have hdiff : ∀ n : ℕ, 1 ≤ n → (legendreSym p n : ℝ) = chiSum p n - chiSum p (n - 1) := by
    intro n hn
    simp only [chiSum]
    have hIcc : 𝒜          1 n = insert n (𝒜          1 (n - 1)) := by
      ext x; simp only [𝒢             , 𝒾                ]; omega
    rw [hIcc, 𝓒                 (by simp only [𝒢             ]; omega)]
    ring
  have habel : ∑ n ∈ 𝒜          (M + 1) N, (legendreSym p n : ℝ) * f n =
      chiSum p N * f N - chiSum p M * f (M + 1) +
        ∑ n ∈ 𝒜          (M + 1) (N - 1), chiSum p n * (f n - f (n + 1)) := by
    obtain ⟨k, rfl⟩ := 𝓓                       (show M + 1 ≤ N by omega)
    clear hMN hEq hlt
    induction k with
    | zero =>
      simp only [add_zero, Ŕ              , Ļ                   , 𝓪                 ]
      have hEmp : 𝒜          (M + 1) M = ∅ := by ext x; simp
      rw [hEmp, 𝔭               , add_zero, hdiff (M + 1) (by omega), 𝓪                 ]
      ring
    | succ k ih =>
      have hIcc1 : 𝒜          (M + 1) (M + 1 + (k + 1)) =
          insert (M + 1 + (k + 1)) (𝒜          (M + 1) (M + 1 + k)) := by
        ext x; simp only [𝒢             , 𝒾                ]; omega
      have hIcc2 : 𝒜          (M + 1) (M + 1 + (k + 1) - 1) =
          insert (M + 1 + k) (𝒜          (M + 1) (M + 1 + k - 1)) := by
        ext x; simp only [𝒢             , 𝒾                ]; omega
      rw [hIcc1, 𝓒                 (by simp only [𝒢             ]; omega), ih,
        hIcc2, 𝓒                 (by simp only [𝒢             ]; omega),
        hdiff (M + 1 + (k + 1)) (by omega)]
      have hsub : M + 1 + (k + 1) - 1 = M + 1 + k := by omega
      rw [hsub, show M + 1 + k + 1 = M + 1 + (k + 1) by omega]
      ring
  rw [habel]
  have htele : ∑ n ∈ 𝒜          (M + 1) (N - 1), (f n - f (n + 1)) = f (M + 1) - f N := by
    obtain ⟨k, rfl⟩ := 𝓓                       (show M + 1 ≤ N by omega)
    clear hMN hEq hlt habel hf_anti
    induction k with
    | zero => simp
    | succ k ih =>
      have hIcc2 : 𝒜          (M + 1) (M + 1 + (k + 1) - 1) =
          insert (M + 1 + k) (𝒜          (M + 1) (M + 1 + k - 1)) := by
        ext x; simp only [𝒢             , 𝒾                ]; omega
      rw [hIcc2, 𝓒                 (by simp only [𝒢             ]; omega), ih,
        show M + 1 + k + 1 = M + 1 + (k + 1) by omega]
      ring
  have hsum_bound : |∑ n ∈ 𝒜          (M + 1) (N - 1), chiSum p n * (f n - f (n + 1))| ≤
      (p : ℝ) * (f (M + 1) - f N) := by
    calc
      |∑ n ∈ 𝒜          (M + 1) (N - 1), chiSum p n * (f n - f (n + 1))|
          ≤ ∑ n ∈ 𝒜          (M + 1) (N - 1), |chiSum p n * (f n - f (n + 1))| :=
            𝓖                         _ _
      _ ≤ ∑ n ∈ 𝒜          (M + 1) (N - 1), (p : ℝ) * (f n - f (n + 1)) := by
            refine 𝓗                 fun n hn => ?_
            simp only [𝒢             ] at hn
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hf_anti n hn.1))]
            exact mul_le_mul_of_nonneg_right (abs_chiSum_le p h4 n) (sub_nonneg.mpr (hf_anti n hn.1))
      _ = (p : ℝ) * ∑ n ∈ 𝒜          (M + 1) (N - 1), (f n - f (n + 1)) := by rw [← 𝒱             ]
      _ = (p : ℝ) * (f (M + 1) - f N) := by rw [htele]
  have h1 : |chiSum p N * f N| ≤ (p : ℝ) * f N := by
    rw [abs_mul, abs_of_nonneg (hf_nonneg N)]
    exact mul_le_mul_of_nonneg_right (abs_chiSum_le p h4 N) (hf_nonneg N)
  have h2 : |chiSum p M * f (M + 1)| ≤ (p : ℝ) * f (M + 1) := by
    rw [abs_mul, abs_of_nonneg (hf_nonneg (M + 1))]
    exact mul_le_mul_of_nonneg_right (abs_chiSum_le p h4 M) (hf_nonneg (M + 1))
  have htri1 := abs_add_le (chiSum p N * f N - chiSum p M * f (M + 1))
    (∑ n ∈ 𝒜          (M + 1) (N - 1), chiSum p n * (f n - f (n + 1)))
  have htri2 := abs_sub (chiSum p N * f N) (chiSum p M * f (M + 1))
  linarith

lemma cauchySeq_LPartial (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3) :
    CauchySeq (LPartial p) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (p : ℝ) / ε)
  refine ⟨N₀, fun m hm n hn => ?_⟩
  wlog hle : m ≤ n generalizing m n
  · rw [𝔬           , abs_sub_comm]
    exact this n hn m hm (le_of_not_ge hle)
  rw [𝔬           , abs_sub_comm]
  have hsub : LPartial p n - LPartial p m =
      ∑ k ∈ 𝒜          (m + 1) n, (legendreSym p k : ℝ) * ((k : ℝ)⁻¹) := by
    simp only [LPartial, div_eq_mul_inv]
    have hIcc : 𝒜          1 n = 𝒜          1 m ∪ 𝒜          (m + 1) n := by
      ext x; simp only [𝒢             , 𝓽               ]; omega
    have hdisj : Disjoint (𝒜          1 m) (𝒜          (m + 1) n) := by
      rw [𝓐                   ]; intro x h1 h2; simp only [𝒢             ] at h1 h2; omega
    rw [hIcc, 𝓼                hdisj]; ring
  rw [hsub]
  have hb := abel_sum_Icc_bound p h4 hle (f := fun k : ℕ => (k : ℝ)⁻¹)
    (fun k => inv_nonneg.mpr (𝓁               k))
    (fun k hk => inv_anti₀ (𝓑.mpr            (by omega)) (by exact_mod_cast 𝖙           k))
  have hpos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have hgt : 2 * (p : ℝ) / ε < ((m + 1 : ℕ) : ℝ) := by
    have : (N₀ : ℝ) < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show N₀ < m + 1 by omega)
    linarith
  have hlt : 2 * (p : ℝ) * (((m + 1 : ℕ) : ℝ)⁻¹) < ε := by
    rw [← div_eq_mul_inv, div_lt_iff₀ hpos]
    exact (div_lt_iff₀ hε).mp hgt |>.trans_eq (mul_comm _ _)
  exact lt_of_le_of_lt hb hlt

/-- The limit value `L(1, χ_p) = lim_{N → ∞} ∑_{n=1}^N (n/p)/n`. -/
noncomputable def LVal (p : ℕ) [Fact p.Prime] : ℝ :=
  limUnder atTop (LPartial p)

lemma tendsto_LPartial (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3) :
    Tendsto (LPartial p) atTop (𝓝 (LVal p)) :=
  (cauchySeq_tendsto_of_complete (cauchySeq_LPartial p h4)).choose_spec |> fun h => by
    have heq : LVal p = (cauchySeq_tendsto_of_complete (cauchySeq_LPartial p h4)).choose :=
      tendsto_nhds_unique (tendsto_nhds_limUnder ⟨_, h⟩) h
    rwa [heq]

/-- Abel power series `F_p(t) = ∑' n, (n/p)/n * t^n` for `0 < t < 1`. -/
noncomputable def abelF (p : ℕ) [Fact p.Prime] (t : ℝ) : ℝ :=
  ∑' n : ℕ, (legendreSym p n : ℝ) / n * t ^ n

lemma summable_abelF (p : ℕ) [Fact p.Prime] {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun n : ℕ => (legendreSym p n : ℝ) / n * t ^ n) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => t ^ n)
    (summable_geometric_of_lt_one ht0 ht1) fun n => ?_
  rw [𝓎               , abs_mul, abs_div, abs_of_nonneg (pow_nonneg ht0 n)]
  by_cases hn : n = 0
  · subst hn; simp
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast 𝓆                  hn
    have hchi := abs_legendreSym_le_one p (n : ℤ)
    have hdiv : |(legendreSym p n : ℝ)| / |(n : ℝ)| ≤ 1 := by
      rw [abs_of_nonneg (𝓁               (α := ℝ) n), div_le_one (by linarith)]
      linarith
    nlinarith [pow_nonneg ht0 n]

lemma abelF_eq_one_sub_mul_tsum (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    abelF p t = (1 - t) * ∑' n : ℕ, LPartial p n * t ^ n := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ n, |LPartial p n| ≤ B := by
    obtain ⟨C, hC⟩ := (tendsto_LPartial p h4).bddAbove_range
    obtain ⟨D, hD⟩ := (tendsto_LPartial p h4).bddBelow_range
    refine ⟨max |C| |D| + 1, fun n => ?_⟩
    have h1 : LPartial p n ≤ C := hC ⟨n, rfl⟩
    have h2 : D ≤ LPartial p n := hD ⟨n, rfl⟩
    rw [abs_le]
    constructor <;> linarith [le_abs_self C, neg_abs_le D, le_max_left |C| |D|, le_max_right |C| |D|]
  have hsumL : Summable (fun n : ℕ => LPartial p n * t ^ n) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => B * t ^ n)
      ((summable_geometric_of_lt_one ht0 ht1).mul_left B) fun n => ?_
    rw [𝓎               , abs_mul, abs_of_nonneg (pow_nonneg ht0 n)]
    exact mul_le_mul_of_nonneg_right (hB n) (pow_nonneg ht0 n)
  have hsumL_shift : Summable (fun n : ℕ => LPartial p n * t ^ (n + 1)) := by
    simpa [pow_succ, mul_assoc] using hsumL.mul_right t
  have hL0 : LPartial p 0 = 0 := by simp [LPartial]
  have hstep : ∀ n : ℕ, (legendreSym p ((n + 1 : ℕ) : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ) * t ^ (n + 1) =
      LPartial p (n + 1) * t ^ (n + 1) - LPartial p n * t ^ (n + 1) := by
    intro n
    have hIcc : 𝒜          1 (n + 1) = insert (n + 1) (𝒜          1 n) := by
      ext x; simp only [𝒢             , 𝒾                ]; omega
    simp only [LPartial]
    rw [hIcc, 𝓒                 (by simp only [𝒢             ]; omega)]
    ring
  have h1 : abelF p t = ∑' n : ℕ, (legendreSym p ((n + 1 : ℕ) : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ) * t ^ (n + 1) := by
    rw [abelF, (summable_abelF p ht0 ht1).tsum_eq_zero_add]
    simp only [𝕒            , div_zero, zero_mul, zero_add]
  have h2 : (∑' n : ℕ, LPartial p (n + 1) * t ^ (n + 1)) = ∑' n : ℕ, LPartial p n * t ^ n := by
    rw [hsumL.tsum_eq_zero_add, hL0, zero_mul, zero_add]
  have h3 : (∑' n : ℕ, LPartial p n * t ^ (n + 1)) = t * ∑' n : ℕ, LPartial p n * t ^ n := by
    simp_rw [pow_succ', ← mul_assoc, mul_comm _ t, mul_assoc]
    rw [tsum_mul_left]
  rw [h1]
  simp_rw [hstep]
  have hsum_succ : Summable (fun n : ℕ => LPartial p (n + 1) * t ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsumL
  rw [hsum_succ.tsum_sub hsumL_shift, h2, h3]
  ring

lemma tendsto_abelF (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3) :
    Tendsto (abelF p) (𝓝[<] 1) (𝓝 (LVal p)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (tendsto_LPartial p h4) (ε / 2) (by linarith)
  set C : ℝ := ∑ n ∈ 𝒦            N₀, |LPartial p n - LVal p|
  have hC0 : 0 ≤ C := ļ                 fun _ _ => abs_nonneg _
  set δ : ℝ := min (1 / 2) (ε / (2 * (C + 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  filter_upwards [Ioo_mem_nhdsLT (show 1 - δ < 1 by linarith)] with t ⟨htlo, ht1⟩
  have ht0 : 0 ≤ t := by
    have : δ ≤ 1 / 2 := min_le_left _ _
    linarith
  have h1t : 0 < 1 - t := by linarith
  rw [𝔬           , abelF_eq_one_sub_mul_tsum p h4 ht0 ht1]
  have hgeom : (1 - t) * ∑' n : ℕ, t ^ n = 1 := by
    rw [tsum_geometric_of_lt_one ht0 ht1]; field_simp [h1t.ne']
  have hL : Summable (fun n : ℕ => LPartial p n * t ^ n) := by
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ n, |LPartial p n| ≤ M := by
      obtain ⟨U, hU⟩ := (tendsto_LPartial p h4).bddAbove_range
      obtain ⟨L, hL'⟩ := (tendsto_LPartial p h4).bddBelow_range
      refine ⟨max |U| |L| + 1, fun n => ?_⟩
      have h1 : LPartial p n ≤ U := hU ⟨n, rfl⟩
      have h2 : L ≤ LPartial p n := hL' ⟨n, rfl⟩
      rw [abs_le]; constructor <;> linarith [le_abs_self U, neg_abs_le L, le_max_left |U| |L|, le_max_right |U| |L|]
    refine Summable.of_norm_bounded (g := fun n : ℕ => M * t ^ n)
      ((summable_geometric_of_lt_one ht0 ht1).mul_left M) fun n => ?_
    rw [𝓎               , abs_mul, abs_of_nonneg (pow_nonneg ht0 n)]
    exact mul_le_mul_of_nonneg_right (hM n) (pow_nonneg ht0 n)
  have hV : Summable (fun n : ℕ => LVal p * t ^ n) :=
    (summable_geometric_of_lt_one ht0 ht1).mul_left (LVal p)
  have hsum_diff : Summable (fun n : ℕ => (LPartial p n - LVal p) * t ^ n) := by
    simpa [sub_mul] using hL.sub hV
  have hrew : (1 - t) * (∑' n : ℕ, LPartial p n * t ^ n) - LVal p =
      (1 - t) * ∑' n : ℕ, (LPartial p n - LVal p) * t ^ n := by
    have hsub : (∑' n : ℕ, (LPartial p n - LVal p) * t ^ n) =
        (∑' n : ℕ, LPartial p n * t ^ n) - (∑' n : ℕ, LVal p * t ^ n) := by
      simp_rw [sub_mul]; exact hL.tsum_sub hV
    rw [hsub, tsum_mul_left, mul_sub]
    have : (1 - t) * (LVal p * ∑' n : ℕ, t ^ n) = LVal p := by
      rw [← mul_assoc, mul_comm (1 - t), mul_assoc, hgeom, mul_one]
    linarith
  rw [hrew, abs_mul, abs_of_pos h1t]
  rw [← hsum_diff.sum_add_tsum_nat_add N₀]
  have hhead : |∑ n ∈ 𝒦            N₀, (LPartial p n - LVal p) * t ^ n| ≤ C := by
    calc
      |∑ n ∈ 𝒦            N₀, (LPartial p n - LVal p) * t ^ n|
          ≤ ∑ n ∈ 𝒦            N₀, |(LPartial p n - LVal p) * t ^ n| :=
            𝓖                         _ _
      _ ≤ ∑ n ∈ 𝒦            N₀, |LPartial p n - LVal p| := by
            refine 𝓗                 fun n _ => ?_
            rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 n)]
            have htpow : t ^ n ≤ 1 := pow_le_one₀ ht0 ht1.le
            nlinarith [abs_nonneg (LPartial p n - LVal p)]
  have htail_bound_pt : ∀ k : ℕ, |(LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)| ≤ (ε / 2) * t ^ k := by
    intro k
    rw [abs_mul, abs_of_nonneg (pow_nonneg ht0 _)]
    have hk := hN₀ (k + N₀) (by omega)
    rw [𝔬           ] at hk
    have hpow : t ^ (k + N₀) ≤ t ^ k := by
      rw [pow_add]; nlinarith [pow_nonneg ht0 k, pow_le_one₀ ht0 ht1.le (n := N₀)]
    nlinarith [pow_nonneg ht0 (k + N₀)]
  have htail_sum : Summable (fun k : ℕ => ‖(LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun k => by simpa only [𝓎               ] using htail_bound_pt k)
      ((summable_geometric_of_lt_one ht0 ht1).mul_left (ε / 2))
  have htail : |∑' k : ℕ, (LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)| ≤
      (ε / 2) * ∑' k : ℕ, t ^ k := by
    calc
      |∑' k : ℕ, (LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)|
          = ‖∑' k : ℕ, (LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)‖ := (𝓎                _).symm
      _ ≤ ∑' k : ℕ, ‖(LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)‖ := norm_tsum_le_tsum_norm htail_sum
      _ ≤ ∑' k : ℕ, (ε / 2) * t ^ k :=
            htail_sum.tsum_le_tsum (fun k => by simpa only [𝓎               ] using htail_bound_pt k)
              ((summable_geometric_of_lt_one ht0 ht1).mul_left _)
      _ = (ε / 2) * ∑' k : ℕ, t ^ k := tsum_mul_left
  have htri := abs_add_le (∑ n ∈ 𝒦            N₀, (LPartial p n - LVal p) * t ^ n)
    (∑' k : ℕ, (LPartial p (k + N₀) - LVal p) * t ^ (k + N₀))
  have htail_mul : (1 - t) * ((ε / 2) * ∑' k : ℕ, t ^ k) = ε / 2 := by
    rw [← mul_assoc, mul_comm (1 - t), mul_assoc, hgeom, mul_one]
  have hhead_mul : (1 - t) * C < ε / 2 := by
    have hlt1 : 1 - t < ε / (2 * (C + 1)) := lt_of_lt_of_le (by linarith) (min_le_right _ _)
    have hmul : (1 - t) * (C + 1) < ε / 2 := by
      have := (lt_div_iff₀ (show (0 : ℝ) < 2 * (C + 1) by linarith)).mp hlt1
      linarith
    nlinarith
  calc
    (1 - t) * |∑ n ∈ 𝒦            N₀, (LPartial p n - LVal p) * t ^ n +
        ∑' k : ℕ, (LPartial p (k + N₀) - LVal p) * t ^ (k + N₀)|
        ≤ (1 - t) * (C + (ε / 2) * ∑' k : ℕ, t ^ k) :=
          mul_le_mul_of_nonneg_left (le_trans htri (add_le_add hhead htail)) h1t.le
    _ = (1 - t) * C + (1 - t) * ((ε / 2) * ∑' k : ℕ, t ^ k) := mul_add _ _ _
    _ < ε / 2 + ε / 2 := by linarith
    _ = ε := by ring

lemma one_sub_eC_mem_slitPlane {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    1 - eC x ∈ ĉ                 := by
  rw [ĕ                        ]
  left
  rw [𝕻             , 𝕼             , eC_re]
  have hcos : 𝕂        (2 * π * x) < 1 := by
    by_contra h
    have hge : 1 ≤ 𝕂        (2 * π * x) := not_lt.mp h
    have heq : 𝕂        (2 * π * x) = 1 := le_antisymm (Real.cos_le_one _) hge
    rw [Real.cos_eq_one_iff] at heq
    obtain ⟨k, hk⟩ := heq
    have hkx : (k : ℝ) = x := by nlinarith [𝔲          ]
    have hk0 : (0 : ℤ) < k := by exact_mod_cast (show (0 : ℝ) < k by linarith)
    have hk1 : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by linarith)
    omega
  linarith

lemma neg_log_one_sub_eC_im {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (-𝓬           (1 - eC x)).im = π / 2 - π * x := by
  rw [Ĕ             , Ė             ]
  set θ : ℝ := π * x
  have hθ0 : 0 < θ := mul_pos 𝔲           hx0
  have hθ1 : θ < π := by nlinarith [𝔲          ]
  have hsin : 0 < 𝓇        θ := 𝔷                            hθ0 hθ1
  have hfac : 1 - eC x = ((2 * 𝓇        θ : ℝ) : ℂ) * 𝖎           (((θ - π / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [eC_eq_cos_add_sin_mul_I, 𝕤                , ← 𝕠                 , ← 𝕟                 ,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
    have h2 : 2 * π * x = 2 * θ := by simp only [θ]; ring
    rw [h2, Real.cos_two_mul, Real.sin_two_mul]
    have hsc := Real.sin_sq_add_cos_sq θ
    apply Ġ          
    · simp only [𝕻             , 𝕼             , 𝕾             , 𝕽             ,
        𝓶                , 𝓷                , 𝔥           , 𝔦           ,
        mul_zero, mul_one, sub_zero, add_zero]
      nlinarith
    · simp only [Ĉ             , ċ             , 𝕿             , 𝔂             ,
        𝓶                , 𝓷                , 𝔥           , 𝔦           ,
        mul_zero, mul_one, add_zero, zero_sub]
      ring
  rw [hfac, ħ                    _ (by linarith), Ĩ                    ]
  have hmem : θ - π / 2 ∈ Set.Ioc (-π) (-π + 2 * π) := ⟨by linarith, by linarith⟩
  rw [(toIocMod_eq_self Ş              ).mpr hmem]
  simp only [θ]; ring

lemma sineGauss_mul_LVal (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 3) :
    sineGauss p * LVal p = -(π / p) * ∑ a ∈ 𝒜          1 (p - 1), (a : ℝ) * (legendreSym p a : ℝ) := by
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < p := 𝓑.mpr            hp.pos
  have hFt : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      sineGauss p * abelF p t =
        ∑ a ∈ 𝒜          1 (p - 1),
          (legendreSym p a : ℝ) * (-𝓬           (1 - (t : ℂ) * eC ((a : ℝ) / p))).im := by
    intro t ⟨ht0, ht1⟩
    rw [abelF, ← tsum_mul_left]
    have hterm : ∀ n : ℕ,
        sineGauss p * ((legendreSym p n : ℝ) / n * t ^ n) =
        ∑ a ∈ 𝒜          1 (p - 1),
          (legendreSym p a : ℝ) * (𝓇        (2 * π * (n * a : ℤ) / p) * (t ^ n / n)) := by
      intro n
      have hs := sineGauss_shift p h4 (n : ℤ)
      calc
        sineGauss p * ((legendreSym p n : ℝ) / n * t ^ n)
            = ((legendreSym p n : ℝ) * sineGauss p) * (t ^ n / n) := by ring
        _ = (∑ a ∈ 𝒜          1 (p - 1), (legendreSym p a : ℝ) * 𝓇        (2 * π * (n * a : ℤ) / p)) * (t ^ n / n) := by
            rw [← hs]
        _ = ∑ a ∈ 𝒜          1 (p - 1),
              (legendreSym p a : ℝ) * (𝓇        (2 * π * (n * a : ℤ) / p) * (t ^ n / n)) := by
            rw [𝔶             ]; refine 𝒩                rfl fun a _ => by ring
    simp_rw [hterm]
    have hsum_a : ∀ a ∈ 𝒜          1 (p - 1),
        Summable (fun n : ℕ => (legendreSym p a : ℝ) * (𝓇        (2 * π * (n * a : ℤ) / p) * (t ^ n / n))) := by
      intro a _
      refine Summable.of_norm_bounded (g := fun n : ℕ => t ^ n)
        (summable_geometric_of_lt_one ht0.le ht1) fun n => ?_
      rw [𝓎               , abs_mul, abs_mul, abs_div, abs_of_nonneg (pow_nonneg ht0.le n)]
      by_cases hn : n = 0
      · subst hn; simp
      · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast 𝓆                  hn
        have hchi := abs_legendreSym_le_one p (a : ℤ)
        have hsin : |𝓇        (2 * π * (n * a : ℤ) / p)| ≤ 1 := Real.abs_sin_le_one _
        have hdiv : t ^ n / |(n : ℝ)| ≤ t ^ n := by
          rw [abs_of_nonneg (𝓁               (α := ℝ) n)]
          exact div_le_self (pow_nonneg ht0.le n) hn1
        have hprod : |(legendreSym p a : ℝ)| * |𝓇        (2 * π * (n * a : ℤ) / p)| ≤ 1 := by
          nlinarith [abs_nonneg (legendreSym p a : ℝ), abs_nonneg (𝓇        (2 * π * (n * a : ℤ) / p))]
        nlinarith [pow_nonneg ht0.le n, div_nonneg (pow_nonneg ht0.le n) (abs_nonneg (n : ℝ))]
    rw [Summable.tsum_finsetSum hsum_a]
    refine 𝒩                rfl fun a _ => ?_
    rw [tsum_mul_left]
    congr 1
    set z : ℂ := (t : ℂ) * eC ((a : ℝ) / p)
    have hznorm : ‖z‖ < 1 := by
      rw [norm_mul, Ē                , 𝓎               , abs_of_pos ht0, norm_eC, mul_one]
      exact ht1
    have hlog := Ğ                                   hznorm
    have him : ∑' n : ℕ, (z ^ n / (n : ℂ)).im = (-𝓬           (1 - z)).im := by
      simpa only [ě                  ] using (Ĝ.hasSum             hlog).tsum_eq
    rw [← him]
    refine tsum_congr fun n => ?_
    simp only [z, mul_pow, ← eC_nat_mul]
    rw [show ((t : ℂ) ^ n * eC ((n : ℕ) * ((a : ℝ) / p))) / (n : ℂ) =
      (((t ^ n / n : ℝ) : ℂ)) * eC ((n : ℕ) * ((a : ℝ) / p)) by push_cast; ring]
    rw [𝔂             , 𝓶                , 𝓷                , zero_mul, add_zero, eC_im]
    rw [mul_comm]; congr 2; push_cast; ring
  have hlim_lhs : Tendsto (fun t => sineGauss p * abelF p t) (𝓝[<] 1) (𝓝 (sineGauss p * LVal p)) :=
    (tendsto_abelF p h4).const_mul (sineGauss p)
  have hlim_rhs : Tendsto
      (fun t : ℝ => ∑ a ∈ 𝒜          1 (p - 1),
        (legendreSym p a : ℝ) * (-𝓬           (1 - (t : ℂ) * eC ((a : ℝ) / p))).im)
      (𝓝[<] 1)
      (𝓝 (∑ a ∈ 𝒜          1 (p - 1), (legendreSym p a : ℝ) * (π / 2 - π * ((a : ℝ) / p)))) := by
    refine tendsto_finsetSum _ fun a ha => ?_
    simp only [𝒢             ] at ha
    have ha0 : 0 < (a : ℝ) / p := div_pos (𝓑.mpr            (by omega)) hp_pos
    have ha1 : (a : ℝ) / p < 1 := by
      rw [div_lt_one hp_pos]; exact_mod_cast (show a < p by omega)
    have hslit := one_sub_eC_mem_slitPlane ha0 ha1
    have hcont : ContinuousAt (fun t : ℝ => (-𝓬           (1 - (t : ℂ) * eC ((a : ℝ) / p))).im) 1 := by
      have h1 : ContinuousAt (fun t : ℝ => (1 : ℂ) - (t : ℂ) * eC ((a : ℝ) / p)) 1 :=
        (continuous_const.sub (ĥ.mul                         continuous_const)).continuousAt
      have h2 : ContinuousAt 𝓬           ((1 : ℂ) - ((1 : ℝ) : ℂ) * eC ((a : ℝ) / p)) := by
        simpa only [Č                 , one_mul] using continuousAt_clog hslit
      have h3 : ContinuousAt (fun t : ℝ => 𝓬           ((1 : ℂ) - (t : ℂ) * eC ((a : ℝ) / p))) 1 :=
        ContinuousAt.comp (g := 𝓬          ) (f := fun t : ℝ => (1 : ℂ) - (t : ℂ) * eC ((a : ℝ) / p)) h2 h1
      exact Ħ.continuousAt.comp                     h3.neg
    have htend : Tendsto (fun t : ℝ => (-𝓬           (1 - (t : ℂ) * eC ((a : ℝ) / p))).im)
        (𝓝[<] 1) (𝓝 (π / 2 - π * ((a : ℝ) / p))) := by
      have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      simpa [one_mul, neg_log_one_sub_eC_im ha0 ha1] using h
    exact htend.const_mul _
  have heq : sineGauss p * LVal p =
      ∑ a ∈ 𝒜          1 (p - 1), (legendreSym p a : ℝ) * (π / 2 - π * ((a : ℝ) / p)) := by
    refine tendsto_nhds_unique (hlim_lhs.congr' ?_) hlim_rhs
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hFt t ht
  rw [heq]
  have hsum_split : ∑ a ∈ 𝒜          1 (p - 1), (legendreSym p a : ℝ) * (π / 2 - π * ((a : ℝ) / p)) =
      (π / 2) * ∑ a ∈ 𝒜          1 (p - 1), (legendreSym p a : ℝ) -
      (π / p) * ∑ a ∈ 𝒜          1 (p - 1), (a : ℝ) * (legendreSym p a : ℝ) := by
    simp_rw [mul_sub, 𝓻                     , 𝒱             ]
    congr 1
    · refine 𝒩                rfl fun a _ => by ring
    · refine 𝒩                rfl fun a _ => by ring
  rw [hsum_split, sum_legendre_Icc_eq_zero p h4, mul_zero, zero_sub]
  ring

end OMA.A002143Proof


namespace OMA.A002143Part3

open Finset

/-- Reduced primitive positive definite forms of discriminant `-p`. -/
noncomputable def RedForms (p : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (𝒜          (1 : ℤ) p ×ˢ 𝒜          (-(p : ℤ)) p ×ˢ 𝒜          (1 : ℤ) p).filter fun t =>
    t.2.1 ^ 2 - 4 * t.1 * t.2.2 = -(p : ℤ) ∧ |t.2.1| ≤ t.1 ∧ t.1 ≤ t.2.2 ∧
      Int.gcd (Int.gcd t.1 t.2.1) t.2.2 = 1 ∧
      ((|t.2.1| = t.1 ∨ t.1 = t.2.2) → 0 ≤ t.2.1)

/-- Positive definite integer binary quadratic form of discriminant `-p`. -/
def IsPosForm (p : ℕ) (f : ℤ × ℤ × ℤ) : Prop :=
  0 < f.1 ∧ f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -(p : ℤ)

/-- Reduced positive definite form of discriminant `-p`. -/
def IsRedForm (p : ℕ) (f : ℤ × ℤ × ℤ) : Prop :=
  IsPosForm p f ∧ |f.2.1| ≤ f.1 ∧ f.1 ≤ f.2.2 ∧ ((|f.2.1| = f.1 ∨ f.1 = f.2.2) → 0 ≤ f.2.1)

/-- Evaluate `a x^2 + b x y + c y^2`. -/
def evalForm (f : ℤ × ℤ × ℤ) (x y : ℤ) : ℤ := f.1 * x ^ 2 + f.2.1 * x * y + f.2.2 * y ^ 2

/-- Action of `M = [[α, β], [γ, δ]]` on `f = (a, b, c)`. -/
def actForm (f : ℤ × ℤ × ℤ) (α β γ δ : ℤ) : ℤ × ℤ × ℤ :=
  (evalForm f α γ,
   2 * f.1 * α * β + f.2.1 * (α * δ + β * γ) + 2 * f.2.2 * γ * δ,
   evalForm f β δ)

lemma evalForm_actForm (f : ℤ × ℤ × ℤ) (α β γ δ x y : ℤ) :
    evalForm (actForm f α β γ δ) x y = evalForm f (α * x + β * y) (γ * x + δ * y) := by
  simp only [actForm, evalForm]; ring

lemma disc_actForm (f : ℤ × ℤ × ℤ) (α β γ δ : ℤ) (hdet : α * δ - β * γ = 1) :
    (actForm f α β γ δ).2.1 ^ 2 - 4 * (actForm f α β γ δ).1 * (actForm f α β γ δ).2.2 =
      f.2.1 ^ 2 - 4 * f.1 * f.2.2 := by
  simp only [actForm, evalForm]
  have h : (2 * f.1 * α * β + f.2.1 * (α * δ + β * γ) + 2 * f.2.2 * γ * δ) ^ 2 -
      4 * (f.1 * α ^ 2 + f.2.1 * α * γ + f.2.2 * γ ^ 2) *
        (f.1 * β ^ 2 + f.2.1 * β * δ + f.2.2 * δ ^ 2) =
      (f.2.1 ^ 2 - 4 * f.1 * f.2.2) * (α * δ - β * γ) ^ 2 := by ring
  rw [h, hdet, one_pow, mul_one]

lemma actForm_comp (f : ℤ × ℤ × ℤ) (α₁ β₁ γ₁ δ₁ α₂ β₂ γ₂ δ₂ : ℤ) :
    actForm (actForm f α₁ β₁ γ₁ δ₁) α₂ β₂ γ₂ δ₂ =
      actForm f (α₁ * α₂ + β₁ * γ₂) (α₁ * β₂ + β₁ * δ₂)
                (γ₁ * α₂ + δ₁ * γ₂) (γ₁ * β₂ + δ₁ * δ₂) := by
  simp only [actForm, evalForm]; ext <;> ring

lemma actForm_id (f : ℤ × ℤ × ℤ) : actForm f 1 0 0 1 = f := by
  rcases f with ⟨a, b, c⟩; simp [actForm, evalForm]

lemma actForm_neg_id (f : ℤ × ℤ × ℤ) : actForm f (-1) 0 0 (-1) = f := by
  rcases f with ⟨a, b, c⟩; simp [actForm, evalForm]

lemma actForm_inv_cancel (f : ℤ × ℤ × ℤ) (α β γ δ : ℤ) (hdet : α * δ - β * γ = 1) :
    actForm (actForm f α β γ δ) δ (-β) (-γ) α = f := by
  rw [actForm_comp]
  have h1 : α * δ + β * (-γ) = 1 := by linarith
  have h2 : α * (-β) + β * α = 0 := by ring
  have h3 : γ * δ + δ * (-γ) = 0 := by ring
  have h4 : γ * (-β) + δ * α = 1 := by linarith
  rw [h1, h2, h3, h4, actForm_id]

lemma evalForm_pos_of_posForm {p : ℕ} (hp : 0 < p) {f : ℤ × ℤ × ℤ} {x y : ℤ}
    (hf : IsPosForm p f) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < evalForm f x y := by
  have hid : 4 * f.1 * evalForm f x y = (2 * f.1 * x + f.2.1 * y) ^ 2 + (p : ℤ) * y ^ 2 := by
    simp only [evalForm]; nlinarith [hf.2]
  have hpos : 0 < (2 * f.1 * x + f.2.1 * y) ^ 2 + (p : ℤ) * y ^ 2 := by
    rcases hxy with hx | hy
    · by_cases hy0 : y = 0
      · subst hy0; simp only [mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
        exact sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hf.1.ne') hx)
      · have : 0 < (p : ℤ) * y ^ 2 := mul_pos (𝓫.mpr               hp) (sq_pos_of_ne_zero hy0)
        nlinarith [sq_nonneg (2 * f.1 * x + f.2.1 * y)]
    · have : 0 < (p : ℤ) * y ^ 2 := mul_pos (𝓫.mpr               hp) (sq_pos_of_ne_zero hy)
      nlinarith [sq_nonneg (2 * f.1 * x + f.2.1 * y)]
  nlinarith [hf.1]

lemma actForm_isPosForm {p : ℕ} (hp : 0 < p) {f : ℤ × ℤ × ℤ} {α β γ δ : ℤ}
    (hf : IsPosForm p f) (hdet : α * δ - β * γ = 1) :
    IsPosForm p (actForm f α β γ δ) := by
  refine ⟨?_, ?_⟩
  · have hne : α ≠ 0 ∨ γ ≠ 0 := by
      by_contra h
      have h1 : α = 0 := not_not.mp (not_or.mp h).1
      have h2 : γ = 0 := not_not.mp (not_or.mp h).2
      rw [h1, h2] at hdet; norm_num at hdet
    exact evalForm_pos_of_posForm hp hf hne
  · rw [disc_actForm f α β γ δ hdet, hf.2]

lemma isPosForm_c_pos {p : ℕ} (hp : 0 < p) {f : ℤ × ℤ × ℤ} (hf : IsPosForm p f) : 0 < f.2.2 := by
  have : 4 * f.1 * f.2.2 = f.2.1 ^ 2 + (p : ℤ) := by linarith [hf.2]
  have hpz : (0 : ℤ) < p := 𝓫.mpr               hp
  nlinarith [hf.1, sq_nonneg f.2.1]

lemma isPosForm_gcd_eq_one {p : ℕ} (hp : p.Prime) {f : ℤ × ℤ × ℤ} (hf : IsPosForm p f) :
    Int.gcd (Int.gcd f.1 f.2.1) f.2.2 = 1 := by
  set d : ℕ := Int.gcd (Int.gcd f.1 f.2.1) f.2.2
  have hd_ab : (d : ℤ) ∣ Int.gcd f.1 f.2.1 := 𝓧                _ _
  have hd_c : (d : ℤ) ∣ f.2.2 := 𝓠                 _ _
  have hd_a : (d : ℤ) ∣ f.1 := dvd_trans hd_ab (𝓧                _ _)
  have hd_b : (d : ℤ) ∣ f.2.1 := dvd_trans hd_ab (𝓠                 _ _)
  obtain ⟨a', ha'⟩ := hd_a
  obtain ⟨b', hb'⟩ := hd_b
  obtain ⟨c', hc'⟩ := hd_c
  have hdsq : (d : ℤ) ^ 2 ∣ (p : ℤ) := by
    refine ⟨4 * a' * c' - b' ^ 2, ?_⟩
    have := hf.2; rw [ha', hb', hc'] at this; linarith
  have hdsq_nat : d ^ 2 ∣ p := 𝓨.mp                       (by simpa using hdsq)
  rcases hp.eq_one_or_self_of_dvd d (dvd_trans (dvd_pow_self d (by norm_num)) hdsq_nat) with h1 | hdp
  · exact h1
  · exfalso; rw [hdp] at hdsq_nat
    have := 𝒷             hp.pos hdsq_nat
    nlinarith [hp.two_le]

lemma mem_RedForms_iff {p : ℕ} (hp : p.Prime) (f : ℤ × ℤ × ℤ) :
    f ∈ RedForms p ↔ IsRedForm p f := by
  rcases f with ⟨a, b, c⟩
  simp only [RedForms, 𝒞                , 𝒰                 , 𝒢             , IsRedForm, IsPosForm]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, hdisc, hba, hac, _, hbdry⟩
    exact ⟨⟨by omega, hdisc⟩, hba, hac, hbdry⟩
  · rintro ⟨⟨ha0, hdisc⟩, hba, hac, hbdry⟩
    have hc0 : 0 < c := isPosForm_c_pos hp.pos (f := (a, b, c)) ⟨ha0, hdisc⟩
    have hgcd := isPosForm_gcd_eq_one hp (f := (a, b, c)) ⟨ha0, hdisc⟩
    have hba2 : b ^ 2 ≤ a ^ 2 := sq_le_sq.mpr (by rw [abs_of_pos ha0]; exact hba)
    have ha_le : a ≤ p := by
      have : 3 * a ^ 2 ≤ (p : ℤ) := by nlinarith
      nlinarith
    have hb_lo : -(p : ℤ) ≤ b := by have := abs_le.mp hba; omega
    have hb_hi : b ≤ p := by have := abs_le.mp hba; omega
    have hc_le : c ≤ p := by
      have : 4 * a * c = b ^ 2 + (p : ℤ) := by linarith
      have : 3 * a ^ 2 ≤ (p : ℤ) := by nlinarith
      have : 4 * c ≤ 4 * a * c := by nlinarith
      nlinarith
    exact ⟨⟨⟨by omega, ha_le⟩, ⟨hb_lo, hb_hi⟩, ⟨by omega, hc_le⟩⟩, hdisc, hba, hac, hgcd, hbdry⟩

/-- Every positive definite form of discriminant `-p` is `SL₂(ℤ)`-equivalent to a reduced form. -/
theorem exists_redForm_equiv {p : ℕ} (hp : 0 < p) {f : ℤ × ℤ × ℤ} (hf : IsPosForm p f) :
    ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧ IsRedForm p (actForm f α β γ δ) := by
  suffices ∀ (n : ℕ) (f : ℤ × ℤ × ℤ), f.1.toNat = n → IsPosForm p f →
      ∃ α β γ δ : ℤ, α * δ - β * γ = 1 ∧ IsRedForm p (actForm f α β γ δ) by
    exact this f.1.toNat f rfl hf
  intro n
  induction n using 𝔑                       with
  | h n ih =>
    intro f hfn hf
    rcases f with ⟨a, b, c⟩
    simp only [IsPosForm] at hf
    set k : ℤ := (a - b) / (2 * a)
    set b1 : ℤ := b + 2 * a * k
    have hT_det : (1 : ℤ) * 1 - k * 0 = 1 := by ring
    set f1 := actForm (a, b, c) 1 k 0 1
    have hf1 : IsPosForm p f1 := actForm_isPosForm hp hf hT_det
    set c1 : ℤ := f1.2.2
    have hf1_eq : f1 = (a, b1, c1) := by
      simp only [f1, actForm, evalForm, b1, c1]; ext <;> ring
    have hb1_bounds : -a < b1 ∧ b1 ≤ a := by
      have h2a : 0 < 2 * a := by linarith [hf.1]
      have hrem := 𝔚               (a - b) h2a.ne'
      have hlt := 𝔪                  (a - b) h2a
      have hdiv := 𝔜                     (a - b) (2 * a)
      have hb1_eq : b1 = a - (a - b) % (2 * a) := by simp only [b1, k]; linarith
      omega
    have hb1_abs : |b1| ≤ a := abs_le.mpr ⟨by omega, hb1_bounds.2⟩
    have hc1_pos : 0 < c1 := isPosForm_c_pos hp hf1
    by_cases hac : a ≤ c1
    · by_cases hflip : a = c1 ∧ b1 < 0
      · refine ⟨k, -1, 1, 0, by ring, ?_⟩
        have hcomp : actForm (a, b, c) k (-1) 1 0 = actForm f1 0 (-1) 1 0 := by
          simp only [f1, actForm_comp]; congr 1 <;> ring
        have hS : actForm f1 0 (-1) 1 0 = (c1, -b1, a) := by
          rw [hf1_eq]; simp only [actForm, evalForm]; ext <;> ring
        rw [hcomp, hS]
        refine ⟨⟨hc1_pos, ?_⟩, ?_, ?_, ?_⟩
        · dsimp only; have := hf1.2; rw [hf1_eq] at this; linarith
        · dsimp only; rw [abs_neg]; omega
        · dsimp only; omega
        · dsimp only; intro _; omega
      · refine ⟨1, k, 0, 1, hT_det, ?_⟩
        change IsRedForm p f1
        rw [hf1_eq]
        refine ⟨by rwa [← hf1_eq], hb1_abs, hac, ?_⟩
        dsimp only
        rintro (habs | heq)
        · rcases (abs_eq hf.1.le).mp habs with hpos | hneg <;> omega
        · by_contra hlt; exact hflip ⟨heq, not_le.mp hlt⟩
    · have hc1_lt : c1 < a := not_le.mp hac
      have hS_det : (0 : ℤ) * 0 - (-1) * 1 = 1 := by ring
      set f2 := actForm f1 0 (-1) 1 0
      have hf2 : IsPosForm p f2 := actForm_isPosForm hp hf1 hS_det
      have hf2_eq : f2 = (c1, -b1, a) := by
        simp only [f2]; rw [hf1_eq]; simp only [actForm, evalForm]; ext <;> ring
      have hlt_nat : f2.1.toNat < n := by rw [hf2_eq]; simp only; omega
      obtain ⟨α₂, β₂, γ₂, δ₂, hdet₂, hred₂⟩ := ih f2.1.toNat hlt_nat f2 rfl hf2
      refine ⟨k * α₂ + (-1) * γ₂, k * β₂ + (-1) * δ₂, α₂, β₂, ?_, ?_⟩
      · linear_combination hdet₂
      · have hcomp : actForm (a, b, c) (k * α₂ + (-1) * γ₂) (k * β₂ + (-1) * δ₂) α₂ β₂ =
            actForm f2 α₂ β₂ γ₂ δ₂ := by
          simp only [f2, f1, actForm_comp]; congr 1 <;> ring
        rw [hcomp]; exact hred₂

lemma evalForm_ge_c_of_redForm {p : ℕ} {f : ℤ × ℤ × ℤ} {x y : ℤ}
    (hf : IsRedForm p f) (hy : y ≠ 0) : f.2.2 ≤ evalForm f x y := by
  rcases f with ⟨a, b, c⟩
  simp only [IsRedForm, IsPosForm, evalForm] at hf ⊢
  have ha0 : 0 < a := hf.1.1
  have hba : |b| ≤ a := hf.2.1
  have hac : a ≤ c := hf.2.2.1
  have hxy : -(|b| * |x| * |y|) ≤ b * x * y := by
    have h1 := neg_abs_le (b * x * y); rw [abs_mul, abs_mul] at h1; exact h1
  have hba_xy : |b| * |x| * |y| ≤ a * |x| * |y| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hba (abs_nonneg x)) (abs_nonneg y)
  have hx2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have hy2 : y ^ 2 = |y| ^ 2 := (sq_abs y).symm
  have hx_nn : 0 ≤ |x| := abs_nonneg x
  have hy1 : 1 ≤ |y| := 𝕊              hy
  have hy2_ge : 1 ≤ |y| ^ 2 := by nlinarith
  by_cases hle : |x| ≤ |y|
  · have h1 : a * |x| ^ 2 - a * |x| * |y| + a * |y| ^ 2 ≥ a := by
      have hid : a * |x| ^ 2 - a * |x| * |y| + a * |y| ^ 2 =
          a * (|y| - |x|) ^ 2 + a * |x| * |y| := by ring
      have hsq : 0 ≤ a * (|y| - |x|) ^ 2 := mul_nonneg ha0.le (sq_nonneg _)
      by_cases hx0 : |x| = 0
      · rw [hx0]; nlinarith
      · have hx1 : 1 ≤ |x| := by omega
        have hprod : 1 ≤ |x| * |y| := by nlinarith
        nlinarith
    have h2 : (c - a) * |y| ^ 2 ≥ c - a := by nlinarith
    nlinarith
  · have h1 : |y| ≤ |x| := by omega
    have h2 : 0 ≤ a * |x| * (|x| - |y|) := mul_nonneg (mul_nonneg ha0.le hx_nn) (by omega)
    have h3 : c ≤ c * |y| ^ 2 := by nlinarith
    nlinarith

lemma redForm_equiv_eq_and_unit {p : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    {f f' : ℤ × ℤ × ℤ} {α β γ δ : ℤ}
    (hf : IsRedForm p f) (hf' : IsRedForm p f')
    (hdet : α * δ - β * γ = 1) (hact : actForm f α β γ δ = f') :
    f' = f ∧ ((α = 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 1) ∨ (α = -1 ∧ β = 0 ∧ γ = 0 ∧ δ = -1)) := by
  have hmain : ∀ {f f' : ℤ × ℤ × ℤ} {α β γ δ : ℤ},
      IsRedForm p f → IsRedForm p f' →
      α * δ - β * γ = 1 → actForm f α β γ δ = f' → f'.1 ≤ f.1 →
      f' = f ∧ ((α = 1 ∧ β = 0 ∧ γ = 0 ∧ δ = 1) ∨ (α = -1 ∧ β = 0 ∧ γ = 0 ∧ δ = -1)) := by
    intro f f' α β γ δ hf hf' hdet hact hle
    rcases f with ⟨a, b, c⟩
    rcases f' with ⟨a', b', c'⟩
    have ha'_eq : evalForm (a, b, c) α γ = a' := by
      have := congrArg Prod.fst hact; simpa [actForm] using this
    have hb'_eq : 2 * a * α * β + b * (α * δ + β * γ) + 2 * c * γ * δ = b' := by
      have := congrArg (fun t => t.2.1) hact; simpa [actForm] using this
    have hc'_eq : evalForm (a, b, c) β δ = c' := by
      have := congrArg (fun t => t.2.2) hact; simpa [actForm] using this
    by_cases hγ : γ = 0
    · subst hγ
      have hαδ : α * δ = 1 := by linarith
      have hα_cases : (α = 1 ∧ δ = 1) ∨ (α = -1 ∧ δ = -1) :=
        Int.mul_eq_one_iff_eq_one_or_neg_one.mp hαδ
      have ha_eq : a' = a := by
        rw [← ha'_eq, evalForm]
        rcases hα_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
      have hβ0 : β = 0 := by
        have hb_rel : b' = b + 2 * a * (α * β) := by
          rcases hα_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith
        have ha0 : 0 < a := hf.1.1
        have hba : |b| ≤ a := hf.2.1
        have hba' : |b'| ≤ a := by rw [← ha_eq]; exact hf'.2.1
        have hb_gt : -a < b := by
          have := abs_le.mp hba
          by_contra h
          have hneg : b = -a := by omega
          have h0 : 0 ≤ b := hf.2.2.2 (Or.inl (by rw [hneg, abs_neg, abs_of_pos ha0]))
          omega
        have hb'_gt : -a < b' := by
          have := abs_le.mp hba'
          by_contra h
          have hneg : b' = -a := by omega
          have h0 : 0 ≤ b' := hf'.2.2.2 (Or.inl (by rw [hneg, ha_eq, abs_neg, abs_of_pos ha0]))
          omega
        have hdiff : |b' - b| < 2 * a := by
          have := abs_le.mp hba; have := abs_le.mp hba'; rw [abs_lt]; omega
        have hαβ0 : α * β = 0 := by
          have h1 : |2 * a * (α * β)| < 2 * a := by
            have : b' - b = 2 * a * (α * β) := by linarith
            rwa [← this]
          rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * a)] at h1
          have h2 : |α * β| < 1 := by nlinarith
          have h3 : 0 ≤ |α * β| := abs_nonneg _
          exact abs_eq_zero.mp (by omega)
        rcases mul_eq_zero.mp hαβ0 with hα0 | hβ
        · rcases hα_cases with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
        · exact hβ
      subst hβ0
      rcases hα_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [actForm_id] at hact; exact ⟨hact.symm, Or.inl ⟨rfl, rfl, rfl, rfl⟩⟩
      · rw [actForm_neg_id] at hact; exact ⟨hact.symm, Or.inr ⟨rfl, rfl, rfl, rfl⟩⟩
    · exfalso
      have hge := evalForm_ge_c_of_redForm (x := α) hf hγ
      dsimp only at hge hle
      have hac : a ≤ c := hf.2.2.1
      have ha_eq_c : a = c := by omega
      have ha'_eq_a : a' = a := by omega
      have ha0 : 0 < a := hf.1.1
      have hb_nn : 0 ≤ b := hf.2.2.2 (Or.inr ha_eq_c)
      have hb_pos : 0 < b := by
        by_contra h
        have hb0 : b = 0 := by omega
        have h4 : 4 * a ^ 2 = (p : ℤ) := by
          have hdisc := hf.1.2; dsimp only at hdisc; rw [hb0, ← ha_eq_c] at hdisc; nlinarith
        have h2nat : 2 ∣ p := 𝓨.mp                       ⟨2 * a ^ 2, by push_cast; linarith⟩
        rcases hp.eq_one_or_self_of_dvd 2 h2nat with h1 | h2p <;> omega
      have hb_lt : b < a := by
        have hle_b : b ≤ a := (abs_le.mp hf.2.1).2
        by_contra h
        have hba : b = a := by omega
        have h3 : 3 * a ^ 2 = (p : ℤ) := by
          have hdisc := hf.1.2; dsimp only at hdisc; rw [hba, ← ha_eq_c] at hdisc; nlinarith
        have h3nat : 3 ∣ p := 𝓨.mp                       ⟨a ^ 2, by push_cast; linarith⟩
        rcases hp.eq_one_or_self_of_dvd 3 h3nat with h1 | h3p <;> omega
      have hα0 : α = 0 := by
        by_contra hα_ne
        have hα1 : 1 ≤ |α| := 𝕊              hα_ne
        have hγ1 : 1 ≤ |γ| := 𝕊              hγ
        have hxy : -(b * |α| * |γ|) ≤ b * α * γ := by
          have h1 := neg_abs_le (b * α * γ)
          rw [abs_mul, abs_mul, abs_of_pos hb_pos] at h1; exact h1
        have hstrict : a < evalForm (a, b, c) α γ := by
          simp only [evalForm, ← ha_eq_c]
          have hsq1 : α ^ 2 = |α| ^ 2 := (sq_abs α).symm
          have hsq2 : γ ^ 2 = |γ| ^ 2 := (sq_abs γ).symm
          have hsq_nn : 0 ≤ (|α| - |γ|) ^ 2 := sq_nonneg _
          have hprod : 1 ≤ |α| * |γ| := by nlinarith
          nlinarith
        omega
      subst hα0
      have hβγ : β * γ = -1 := by linarith
      have hb'_rel : b' = -b + 2 * a * (γ * δ) := by
        rw [← ha_eq_c] at hb'_eq
        linear_combination -hb'_eq + b * hβγ
      have hba' : |b'| ≤ a := by rw [← ha'_eq_a]; exact hf'.2.1
      have hγδ0 : γ * δ = 0 := by
        have hbounds := abs_le.mp hba'
        by_cases hpos : 1 ≤ γ * δ
        · have : 2 * a * (γ * δ) ≥ 2 * a := by nlinarith
          omega
        · by_cases hneg : γ * δ ≤ -1
          · have : 2 * a * (γ * δ) ≤ -2 * a := by nlinarith
            omega
          · omega
      have hδ0 : δ = 0 := (mul_eq_zero.mp hγδ0).resolve_left hγ
      subst hδ0
      have hb'_eq_neg : b' = -b := by linarith
      have hc'_eq_a : c' = a := by
        rw [← hc'_eq, evalForm]
        have hβ_sq : β ^ 2 = 1 := by
          rcases Int.mul_eq_neg_one_iff_eq_one_or_neg_one.mp hβγ with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
        rw [hβ_sq]; ring
      have hb'_nn : 0 ≤ b' := hf'.2.2.2 (Or.inr (show a' = c' by omega))
      omega
  by_cases hle : f'.1 ≤ f.1
  · exact hmain hf hf' hdet hact hle
  · have hdet_inv : δ * α - (-β) * (-γ) = 1 := by linarith
    have hact_inv : actForm f' δ (-β) (-γ) α = f := by
      rw [← hact]; exact actForm_inv_cancel f α β γ δ hdet
    obtain ⟨heq, hunit⟩ := hmain hf' hf hdet_inv hact_inv (by omega)
    refine ⟨heq.symm, ?_⟩
    rcases hunit with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨by omega, by omega, by omega, by omega⟩
    · exact Or.inr ⟨by omega, by omega, by omega, by omega⟩

/-! ### Representation sets and bijection for primitive representations -/

/-- All representations `(f, (x, y))` of `n` by reduced forms of discriminant `-p`. -/
noncomputable def repSet (p n : ℕ) : Finset ((ℤ × ℤ × ℤ) × ℤ × ℤ) :=
  (RedForms p ×ˢ 𝒜          (-(2 * (n : ℤ))) (2 * (n : ℤ)) ×ˢ
      𝒜          (-(2 * (n : ℤ))) (2 * (n : ℤ))).filter fun t =>
    evalForm t.1 t.2.1 t.2.2 = (n : ℤ)

/-- Primitive representations `(f, (x, y))` of `n` (`gcd(x, y) = 1`). -/
noncomputable def primRepSet (p n : ℕ) : Finset ((ℤ × ℤ × ℤ) × ℤ × ℤ) :=
  (repSet p n).filter fun t => Int.gcd t.2.1 t.2.2 = 1

/-- Roots `b ∈ [0, 2n)` of `b^2 + p ≡ 0 (mod 4n)`. -/
def quadRootSet (p n : ℕ) : Finset ℕ :=
  (𝒦            (2 * n)).filter fun b => 4 * n ∣ b ^ 2 + p

lemma rep_coords_bound {p n : ℕ} (hp : p.Prime) {f : ℤ × ℤ × ℤ} {x y : ℤ}
    (hf : IsRedForm p f) (heval : evalForm f x y = (n : ℤ)) :
    |x| ≤ 2 * (n : ℤ) ∧ |y| ≤ 2 * (n : ℤ) := by
  have hmem := (mem_RedForms_iff hp f).mpr hf
  simp only [RedForms, 𝒞                , 𝒰                 , 𝒢             ] at hmem
  have ha_le : f.1 ≤ p := hmem.1.1.2
  have hc_le : f.2.2 ≤ p := hmem.1.2.2.2
  have hpy : (p : ℤ) * y ^ 2 ≤ 4 * f.1 * (n : ℤ) := by
    have : 4 * f.1 * evalForm f x y = (2 * f.1 * x + f.2.1 * y) ^ 2 + (p : ℤ) * y ^ 2 := by
      simp only [evalForm]; nlinarith [hf.1.2]
    rw [heval] at this; nlinarith [sq_nonneg (2 * f.1 * x + f.2.1 * y)]
  have hpx : (p : ℤ) * x ^ 2 ≤ 4 * f.2.2 * (n : ℤ) := by
    have : 4 * f.2.2 * evalForm f x y = (f.2.1 * x + 2 * f.2.2 * y) ^ 2 + (p : ℤ) * x ^ 2 := by
      simp only [evalForm]; nlinarith [hf.1.2]
    rw [heval] at this; nlinarith [sq_nonneg (f.2.1 * x + 2 * f.2.2 * y)]
  have hpz : (0 : ℤ) < p := 𝓫.mpr               hp.pos
  have hy2 : y ^ 2 ≤ 4 * (n : ℤ) := by nlinarith
  have hx2 : x ^ 2 ≤ 4 * (n : ℤ) := by nlinarith
  constructor
  · have : |x| ^ 2 ≤ (2 * (n : ℤ)) ^ 2 := by
      rw [sq_abs]
      by_cases hn0 : n = 0
      · subst hn0; simp at hx2 ⊢; nlinarith [sq_nonneg x]
      · have hn1 : (1 : ℤ) ≤ n := by omega
        nlinarith
    nlinarith [abs_nonneg x]
  · have : |y| ^ 2 ≤ (2 * (n : ℤ)) ^ 2 := by
      rw [sq_abs]
      by_cases hn0 : n = 0
      · subst hn0; simp at hy2 ⊢; nlinarith [sq_nonneg y]
      · have hn1 : (1 : ℤ) ≤ n := by omega
        nlinarith
    nlinarith [abs_nonneg y]

lemma mem_repSet_iff {p n : ℕ} (hp : p.Prime) (t : (ℤ × ℤ × ℤ) × ℤ × ℤ) :
    t ∈ repSet p n ↔ t.1 ∈ RedForms p ∧ evalForm t.1 t.2.1 t.2.2 = (n : ℤ) := by
  simp only [repSet, 𝒞                , 𝒰                 , 𝒢             ]
  constructor
  · rintro ⟨⟨hf, _, _⟩, hev⟩; exact ⟨hf, hev⟩
  · rintro ⟨hf, hev⟩
    have hb := rep_coords_bound hp ((mem_RedForms_iff hp t.1).mp hf) hev
    exact ⟨⟨hf, abs_le.mp hb.1, abs_le.mp hb.2⟩, hev⟩

theorem primRepSet_card_eq_two_mul_quadRootSet_card {p n : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hn : 0 < n) :
    (primRepSet p n).card = 2 * (quadRootSet p n).card := by
  have hbez : ∀ (x y : ℤ), Int.gcd x y = 1 → ∃ β δ : ℤ, x * δ - β * y = 1 := by
    intro x y h
    refine ⟨-Int.gcdB x y, Int.gcdA x y, ?_⟩
    have := Int.gcd_eq_gcd_ab x y
    rw [h] at this; push_cast at this; linarith
  let φ : ((ℤ × ℤ × ℤ) × ℤ × ℤ) → ℕ := fun t =>
    if h : Int.gcd t.2.1 t.2.2 = 1 then
      let β := (hbez t.2.1 t.2.2 h).choose
      let δ := (hbez t.2.1 t.2.2 h).choose_spec.choose
      (((actForm t.1 t.2.1 β t.2.2 δ).2.1) % (2 * (n : ℤ))).toNat
    else 0
  have hφ_indep : ∀ (f : ℤ × ℤ × ℤ) (x y β₁ δ₁ β₂ δ₂ : ℤ),
      evalForm f x y = (n : ℤ) →
      x * δ₁ - β₁ * y = 1 → x * δ₂ - β₂ * y = 1 →
      (actForm f x β₁ y δ₁).2.1 % (2 * (n : ℤ)) =
        (actForm f x β₂ y δ₂).2.1 % (2 * (n : ℤ)) := by
    intro f x y β₁ δ₁ β₂ δ₂ hev hd1 hd2
    set k : ℤ := δ₁ * β₂ - β₁ * δ₂
    have hβ2 : β₂ = β₁ + k * x := by simp only [k]; linear_combination -β₂ * hd1 + β₁ * hd2
    have hδ2 : δ₂ = δ₁ + k * y := by simp only [k]; linear_combination -δ₂ * hd1 + δ₁ * hd2
    have hshift : (actForm f x β₂ y δ₂).2.1 = (actForm f x β₁ y δ₁).2.1 + 2 * (n : ℤ) * k := by
      rw [hβ2, hδ2]; simp only [actForm, evalForm] at hev ⊢; linear_combination 2 * k * hev
    rw [hshift]; simp [Int.add_mul_emod_self_left]
  have hφ_mem : ∀ t ∈ primRepSet p n, φ t ∈ quadRootSet p n := by
    intro t ht
    simp only [primRepSet, 𝒞                , mem_repSet_iff hp] at ht
    rcases ht with ⟨⟨hf, hev⟩, hgcd⟩
    have hred := (mem_RedForms_iff hp t.1).mp hf
    simp only [φ, dif_pos hgcd]
    set β := (hbez t.2.1 t.2.2 hgcd).choose
    set δ := (hbez t.2.1 t.2.2 hgcd).choose_spec.choose
    have hdet : t.2.1 * δ - β * t.2.2 = 1 := (hbez t.2.1 t.2.2 hgcd).choose_spec.choose_spec
    set f' := actForm t.1 t.2.1 β t.2.2 δ
    have hdisc : f'.2.1 ^ 2 - 4 * (n : ℤ) * f'.2.2 = -(p : ℤ) := by
      have h1 := disc_actForm t.1 t.2.1 β t.2.2 δ hdet
      have hf1 : f'.1 = (n : ℤ) := hev
      change f'.2.1 ^ 2 - 4 * f'.1 * f'.2.2 = t.1.2.1 ^ 2 - 4 * t.1.1 * t.1.2.2 at h1
      rw [hf1, hred.1.2] at h1; exact h1
    set r : ℤ := f'.2.1 % (2 * (n : ℤ))
    have h2n_pos : (0 : ℤ) < 2 * (n : ℤ) := by omega
    have hr_nn : 0 ≤ r := 𝔚               _ h2n_pos.ne'
    have hr_lt : r < 2 * (n : ℤ) := 𝔪                  _ h2n_pos
    simp only [quadRootSet, 𝒞                , 𝒪               ]
    refine ⟨by omega, ?_⟩
    have hcast : ((r.toNat : ℤ)) = r := 𝓌                   hr_nn
    have h4n_dvd : (4 * (n : ℤ)) ∣ r ^ 2 + (p : ℤ) := by
      set q : ℤ := f'.2.1 / (2 * (n : ℤ))
      have hq : f'.2.1 = 2 * (n : ℤ) * q + r := by
        simp only [q, r]; linarith [𝔜                     f'.2.1 (2 * (n : ℤ))]
      refine ⟨f'.2.2 - (n : ℤ) * q ^ 2 - q * r, ?_⟩
      rw [hq] at hdisc; linarith
    exact 𝓨.mp                       (by push_cast; rwa [hcast])
  rw [𝓈                                 hφ_mem]
  have hfiber : ∀ b ∈ quadRootSet p n, ({t ∈ primRepSet p n | φ t = b}).card = 2 := by
    intro b hb
    simp only [quadRootSet, 𝒞                , 𝒪               ] at hb
    obtain ⟨hb_lt, ⟨c_nat, hc_nat⟩⟩ := hb
    have hpos : IsPosForm p ((n : ℤ), (b : ℤ), (c_nat : ℤ)) := by
      refine ⟨by omega, ?_⟩
      have hz : ((b ^ 2 + p : ℕ) : ℤ) = ((4 * n * c_nat : ℕ) : ℤ) := congrArg 𝕥        hc_nat
      push_cast at hz; linarith
    obtain ⟨α, β, γ, δ, hdet, hred⟩ := exists_redForm_equiv hp.pos hpos
    set f := actForm ((n : ℤ), (b : ℤ), (c_nat : ℤ)) α β γ δ
    have hf_mem : f ∈ RedForms p := (mem_RedForms_iff hp f).mpr hred
    have hinv_det : δ * α - (-β) * (-γ) = 1 := by linarith
    have hinv_act : actForm f δ (-β) (-γ) α = ((n : ℤ), (b : ℤ), (c_nat : ℤ)) :=
      actForm_inv_cancel ((n : ℤ), (b : ℤ), (c_nat : ℤ)) α β γ δ hdet
    set t₁ : (ℤ × ℤ × ℤ) × ℤ × ℤ := (f, (δ, -γ))
    set t₂ : (ℤ × ℤ × ℤ) × ℤ × ℤ := (f, (-δ, γ))
    have ht1_ne_t2 : t₁ ≠ t₂ := by
      intro heq
      have h1 : δ = -δ := congrArg (fun t => t.2.1) heq
      have h2 : -γ = γ := congrArg (fun t => t.2.2) heq
      have hδ0 : δ = 0 := by omega
      have hγ0 : γ = 0 := by omega
      rw [hδ0, hγ0] at hdet; norm_num at hdet
    have hgcd_d_g : Int.gcd δ (-γ) = 1 := by
      have hdvd : ((Int.gcd δ (-γ) : ℕ) : ℤ) ∣ 1 := by
        rw [← hinv_det]
        exact dvd_sub (dvd_mul_of_dvd_left (𝓧                δ (-γ)) α)
          (dvd_mul_of_dvd_right (𝓠                 δ (-γ)) (-β))
      exact Nat.eq_one_of_dvd_one (𝓨.mp                       (by simpa using hdvd))
    have ht1_mem : t₁ ∈ ({t ∈ primRepSet p n | φ t = b} : Finset _) := by
      simp only [𝒞                , primRepSet, mem_repSet_iff hp]
      have hev1 : evalForm f δ (-γ) = (n : ℤ) := by
        have := congrArg Prod.fst hinv_act; simpa [actForm] using this
      refine ⟨⟨⟨hf_mem, hev1⟩, hgcd_d_g⟩, ?_⟩
      change (if h : Int.gcd δ (-γ) = 1 then _ else 0) = b
      rw [dif_pos hgcd_d_g]
      dsimp only
      have hmod := hφ_indep f δ (-γ)
        ((hbez δ (-γ) hgcd_d_g).choose) ((hbez δ (-γ) hgcd_d_g).choose_spec.choose)
        (-β) α hev1 ((hbez δ (-γ) hgcd_d_g).choose_spec.choose_spec) hinv_det
      rw [hmod, hinv_act]
      have hbmod : (b : ℤ) % (2 * (n : ℤ)) = (b : ℤ) := 𝖃                 (by omega) (by omega)
      rw [hbmod]; omega
    have hgcd_neg : Int.gcd (-δ) γ = 1 := by
      have : Int.gcd (-δ) γ = Int.gcd δ (-γ) := by simp [Int.gcd]
      rw [this]; exact hgcd_d_g
    have ht2_mem : t₂ ∈ ({t ∈ primRepSet p n | φ t = b} : Finset _) := by
      simp only [𝒞                , primRepSet, mem_repSet_iff hp]
      have hinv_act2 : actForm f (-δ) β γ (-α) = ((n : ℤ), (b : ℤ), (c_nat : ℤ)) := by
        rw [← actForm_neg_id f, actForm_comp]
        convert hinv_act using 1 <;> ring
      have hev2 : evalForm f (-δ) γ = (n : ℤ) := by
        have := congrArg Prod.fst hinv_act2; simpa [actForm] using this
      refine ⟨⟨⟨hf_mem, hev2⟩, hgcd_neg⟩, ?_⟩
      change (if h : Int.gcd (-δ) γ = 1 then _ else 0) = b
      rw [dif_pos hgcd_neg]
      dsimp only
      have hdet2 : (-δ) * (-α) - β * γ = 1 := by linarith
      have hmod := hφ_indep f (-δ) γ
        ((hbez (-δ) γ hgcd_neg).choose) ((hbez (-δ) γ hgcd_neg).choose_spec.choose)
        β (-α) hev2 ((hbez (-δ) γ hgcd_neg).choose_spec.choose_spec) hdet2
      rw [hmod, hinv_act2]
      have hbmod : (b : ℤ) % (2 * (n : ℤ)) = (b : ℤ) := 𝖃                 (by omega) (by omega)
      rw [hbmod]; omega
    have hset_eq : ({t ∈ primRepSet p n | φ t = b} : Finset _) = {t₁, t₂} := by
      ext t
      constructor
      · intro ht
        simp only [𝒞                , primRepSet, mem_repSet_iff hp] at ht
        rcases ht with ⟨⟨⟨hft_mem, hevt⟩, hgcd_t⟩, hφt⟩
        have hred_t := (mem_RedForms_iff hp t.1).mp hft_mem
        simp only [φ, dif_pos hgcd_t] at hφt
        set βt := (hbez t.2.1 t.2.2 hgcd_t).choose
        set δt := (hbez t.2.1 t.2.2 hgcd_t).choose_spec.choose
        have hdet_t : t.2.1 * δt - βt * t.2.2 = 1 := (hbez t.2.1 t.2.2 hgcd_t).choose_spec.choose_spec
        set ft := actForm t.1 t.2.1 βt t.2.2 δt
        have h2n_pos : (0 : ℤ) < 2 * (n : ℤ) := by omega
        have hft_mod : ft.2.1 % (2 * (n : ℤ)) = (b : ℤ) := by
          have hnn := 𝔚               ft.2.1 h2n_pos.ne'; omega
        set q : ℤ := ft.2.1 / (2 * (n : ℤ))
        have hft_b : ft.2.1 = (b : ℤ) + 2 * (n : ℤ) * q := by
          simp only [q]; linarith [𝔜                     ft.2.1 (2 * (n : ℤ))]
        set β' := βt + (-q) * t.2.1
        set δ' := δt + (-q) * t.2.2
        have hdet' : t.2.1 * δ' - β' * t.2.2 = 1 := by simp only [β', δ']; linear_combination hdet_t
        have hact' : actForm t.1 t.2.1 β' t.2.2 δ' = ((n : ℤ), (b : ℤ), (c_nat : ℤ)) := by
          have hcomp : actForm t.1 t.2.1 β' t.2.2 δ' = actForm ft 1 (-q) 0 1 := by
            simp only [ft, actForm_comp, β', δ']; congr 1 <;> ring
          have h1 : (actForm t.1 t.2.1 β' t.2.2 δ').1 = (n : ℤ) := hevt
          have h2 : (actForm t.1 t.2.1 β' t.2.2 δ').2.1 = (b : ℤ) := by
            rw [hcomp]; simp only [actForm, evalForm]
            have hft1 : ft.1 = (n : ℤ) := hevt
            rw [hft1, hft_b]; ring
          have hdisc' := disc_actForm t.1 t.2.1 β' t.2.2 δ' hdet'
          rw [h1, h2, hred_t.1.2] at hdisc'
          have h3 : (actForm t.1 t.2.1 β' t.2.2 δ').2.2 = (c_nat : ℤ) := by
            have := hpos.2; nlinarith
          exact Prod.ext h1 (Prod.ext h2 h3)
        set M11 := t.2.1 * α + β' * γ
        set M12 := t.2.1 * β + β' * δ
        set M21 := t.2.2 * α + δ' * γ
        set M22 := t.2.2 * β + δ' * δ
        have hMdet : M11 * M22 - M12 * M21 = 1 := by
          simp only [M11, M12, M21, M22]
          have : (t.2.1 * α + β' * γ) * (t.2.2 * β + δ' * δ) -
              (t.2.1 * β + β' * δ) * (t.2.2 * α + δ' * γ) =
              (t.2.1 * δ' - β' * t.2.2) * (α * δ - β * γ) := by ring
          rw [this, hdet', hdet, mul_one]
        have hMact : actForm t.1 M11 M12 M21 M22 = f := by
          simp only [f, ← hact', actForm_comp, M11, M12, M21, M22]
        obtain ⟨hf_eq, hunit⟩ := redForm_equiv_eq_and_unit hp hp3 hred_t hred hMdet hMact
        simp only [𝒾                , 𝓃                   ]
        rcases hunit with ⟨h11, h12, h21, h22⟩ | ⟨h11, h12, h21, h22⟩
        · left
          have hx : t.2.1 = δ := by
            have : M11 * δ - M12 * γ = t.2.1 * (α * δ - β * γ) := by simp only [M11, M12]; ring
            rw [h11, h12, hdet] at this; linarith
          have hy : t.2.2 = -γ := by
            have : M21 * δ - M22 * γ = t.2.2 * (α * δ - β * γ) := by simp only [M21, M22]; ring
            rw [h21, h22, hdet] at this; linarith
          exact Prod.ext hf_eq.symm (Prod.ext hx hy)
        · right
          have hx : t.2.1 = -δ := by
            have : M11 * δ - M12 * γ = t.2.1 * (α * δ - β * γ) := by simp only [M11, M12]; ring
            rw [h11, h12, hdet] at this; linarith
          have hy : t.2.2 = γ := by
            have : M21 * δ - M22 * γ = t.2.2 * (α * δ - β * γ) := by simp only [M21, M22]; ring
            rw [h21, h22, hdet] at this; linarith
          exact Prod.ext hf_eq.symm (Prod.ext hx hy)
      · intro ht
        simp only [𝒾                , 𝓃                   ] at ht
        rcases ht with rfl | rfl
        · exact ht1_mem
        · exact ht2_mem
    rw [hset_eq, 𝔉                ht1_ne_t2]
  rw [𝒩                rfl hfiber, 𝒻               , smul_eq_mul, mul_comm]

/-! ### Part 3b: Grouping by gcd and multiplicativity of quadratic root count -/

lemma repSet_card_eq_sum_primRepSet_card {p n : ℕ} (hp : p.Prime) (hn : 0 < n) :
    (repSet p n).card =
      ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), (primRepSet p (n / d ^ 2)).card := by
  have hmaps : ∀ t ∈ repSet p n, Int.gcd t.2.1 t.2.2 ∈ n.divisors.filter (fun d => d ^ 2 ∣ n) := by
    intro t ht
    rw [mem_repSet_iff hp] at ht
    set d := Int.gcd t.2.1 t.2.2
    have hne : t.2.1 ≠ 0 ∨ t.2.2 ≠ 0 := by
      by_contra h
      have hx : t.2.1 = 0 := not_not.mp (not_or.mp h).1
      have hy : t.2.2 = 0 := not_not.mp (not_or.mp h).2
      have := ht.2; rw [hx, hy] at this; simp [evalForm] at this; omega
    have hd_pos : 0 < d := by
      rcases hne with hx | hy
      · exact 𝓆                  fun h => hx (𝕴.mp                   h).1
      · exact 𝓆                  fun h => hy (𝕴.mp                   h).2
    have hdx0 : (d : ℤ) ∣ t.2.1 := 𝓧                t.2.1 t.2.2
    have hdy0 : (d : ℤ) ∣ t.2.2 := 𝓠                 t.2.1 t.2.2
    obtain ⟨x', hx'⟩ := hdx0
    obtain ⟨y', hy'⟩ := hdy0
    have hev : (d : ℤ) ^ 2 * evalForm t.1 x' y' = (n : ℤ) := by
      have hscal : (d : ℤ) ^ 2 * evalForm t.1 x' y' = evalForm t.1 ((d : ℤ) * x') ((d : ℤ) * y') := by
        simp only [evalForm]; ring
      rw [hscal, ← hx', ← hy', ht.2]
    have hev_pos : 0 < evalForm t.1 x' y' := by
      have hd2_pos : (0 : ℤ) < (d : ℤ) ^ 2 := sq_pos_of_pos (𝓫.mpr               hd_pos)
      nlinarith
    have hd2_dvd : d ^ 2 ∣ n := by
      refine ⟨(evalForm t.1 x' y').toNat, ?_⟩
      have hz : ((d ^ 2 * (evalForm t.1 x' y').toNat : ℕ) : ℤ) = (n : ℤ) := by
        push_cast; rw [𝓌                   hev_pos.le]; exact hev
      exact_mod_cast hz.symm
    exact 𝒞.mpr                 ⟨𝒶.mpr                ⟨dvd_trans (dvd_pow_self d (by norm_num)) hd2_dvd, hn.ne'⟩, hd2_dvd⟩
  rw [𝓈                                 hmaps]
  refine 𝒩                rfl fun d hd => ?_
  simp only [𝒞                , 𝒶               ] at hd
  rcases hd with ⟨⟨_, _⟩, hd2⟩
  have hd_pos : 0 < d := by
    by_contra h
    have hd0 : d = 0 := by omega
    rw [hd0] at hd2; simp at hd2; omega
  refine 𝓩               (fun t _ => (t.1, (t.2.1 / (d : ℤ), t.2.2 / (d : ℤ)))) ?_ ?_ ?_
  · intro t ht
    simp only [𝒞                , mem_repSet_iff hp] at ht
    rcases ht with ⟨⟨hf, hev⟩, hgcd⟩
    simp only [primRepSet, 𝒞                , mem_repSet_iff hp]
    have hdx : (d : ℤ) ∣ t.2.1 := hgcd ▸ 𝓧                t.2.1 t.2.2
    have hdy : (d : ℤ) ∣ t.2.2 := hgcd ▸ 𝓠                 t.2.1 t.2.2
    have hmul_x : (d : ℤ) * (t.2.1 / (d : ℤ)) = t.2.1 := 𝓢                    hdx
    have hmul_y : (d : ℤ) * (t.2.2 / (d : ℤ)) = t.2.2 := 𝓢                    hdy
    have hev' : evalForm t.1 (t.2.1 / (d : ℤ)) (t.2.2 / (d : ℤ)) = ((n / d ^ 2 : ℕ) : ℤ) := by
      have h1 : (d : ℤ) ^ 2 * evalForm t.1 (t.2.1 / (d : ℤ)) (t.2.2 / (d : ℤ)) = (n : ℤ) := by
        have hscal : (d : ℤ) ^ 2 * evalForm t.1 (t.2.1 / (d : ℤ)) (t.2.2 / (d : ℤ)) =
            evalForm t.1 ((d : ℤ) * (t.2.1 / (d : ℤ))) ((d : ℤ) * (t.2.2 / (d : ℤ))) := by
          simp only [evalForm]; ring
        rw [hscal, hmul_x, hmul_y, hev]
      have h2 : (d : ℤ) ^ 2 * ((n / d ^ 2 : ℕ) : ℤ) = (n : ℤ) := by
        exact_mod_cast 𝒽                   hd2
      have hd2_ne : (d : ℤ) ^ 2 ≠ 0 := pow_ne_zero 2 (𝔧.mpr                   hd_pos.ne')
      exact mul_left_cancel₀ hd2_ne (h1.trans h2.symm)
    have hgcd' : Int.gcd (t.2.1 / (d : ℤ)) (t.2.2 / (d : ℤ)) = 1 := by
      have h1 : Int.gcd ((d : ℤ) * (t.2.1 / (d : ℤ))) ((d : ℤ) * (t.2.2 / (d : ℤ))) =
          d * Int.gcd (t.2.1 / (d : ℤ)) (t.2.2 / (d : ℤ)) := by
        rw [𝖉               ]; simp
      rw [hmul_x, hmul_y, hgcd] at h1
      exact 𝓰                         hd_pos (by omega)
    exact ⟨⟨hf, hev'⟩, hgcd'⟩
  · intro t₁ ht₁ t₂ ht₂ heq
    simp only [𝒞                ] at ht₁ ht₂
    have hdx1 : (d : ℤ) ∣ t₁.2.1 := ht₁.2 ▸ 𝓧                _ _
    have hdy1 : (d : ℤ) ∣ t₁.2.2 := ht₁.2 ▸ 𝓠                 _ _
    have hdx2 : (d : ℤ) ∣ t₂.2.1 := ht₂.2 ▸ 𝓧                _ _
    have hdy2 : (d : ℤ) ∣ t₂.2.2 := ht₂.2 ▸ 𝓠                 _ _
    have hf_eq : t₁.1 = t₂.1 := (Prod.mk.inj heq).1
    have hxy_eq := Prod.mk.inj (Prod.mk.inj heq).2
    have hx_eq : t₁.2.1 / (d : ℤ) = t₂.2.1 / (d : ℤ) := hxy_eq.1
    have hy_eq : t₁.2.2 / (d : ℤ) = t₂.2.2 / (d : ℤ) := hxy_eq.2
    have hx : t₁.2.1 = t₂.2.1 := by
      rw [← 𝓢                    hdx1, ← 𝓢                    hdx2, hx_eq]
    have hy : t₁.2.2 = t₂.2.2 := by
      rw [← 𝓢                    hdy1, ← 𝓢                    hdy2, hy_eq]
    exact Prod.ext hf_eq (Prod.ext hx hy)
  · intro u hu
    simp only [primRepSet, 𝒞                , mem_repSet_iff hp] at hu
    rcases hu with ⟨⟨hf, hev⟩, hgcd⟩
    refine ⟨(u.1, ((d : ℤ) * u.2.1, (d : ℤ) * u.2.2)), ?_, ?_⟩
    · simp only [𝒞                , mem_repSet_iff hp]
      have hev' : evalForm u.1 ((d : ℤ) * u.2.1) ((d : ℤ) * u.2.2) = (n : ℤ) := by
        have hscal : evalForm u.1 ((d : ℤ) * u.2.1) ((d : ℤ) * u.2.2) =
            (d : ℤ) ^ 2 * evalForm u.1 u.2.1 u.2.2 := by simp only [evalForm]; ring
        rw [hscal, hev]
        exact_mod_cast 𝒽                   hd2
      have hgcd' : Int.gcd ((d : ℤ) * u.2.1) ((d : ℤ) * u.2.2) = d := by
        rw [𝖉               , hgcd]; simp
      exact ⟨⟨hf, hev'⟩, hgcd'⟩
    · have hd_ne : (d : ℤ) ≠ 0 := 𝔧.mpr                   hd_pos.ne'
      simp [Int.mul_ediv_cancel_left _ hd_ne]

/-- Solutions `b ∈ ZMod m` to `b^2 = -p`. -/
def quadRootZMod (p m : ℕ) [NeZero m] : Finset (ZMod m) :=
  𝓮.filter           fun b : ZMod m => b ^ 2 = -(p : ZMod m)

lemma two_mul_quadRootSet_card (p m : ℕ) (hm : 0 < m) :
    haveI : NeZero (4 * m) := ⟨by omega⟩
    2 * (quadRootSet p m).card = (quadRootZMod p (4 * m)).card := by
  haveI : NeZero (4 * m) := ⟨by omega⟩
  have hmaps : ∀ x ∈ quadRootZMod p (4 * m), x.val % (2 * m) ∈ quadRootSet p m := by
    intro x hx
    simp only [quadRootZMod, 𝒞                , 𝒲              , true_and] at hx
    simp only [quadRootSet, 𝒞                , 𝒪               ]
    refine ⟨𝔨          _ (by omega), ?_⟩
    have hx_dvd : 4 * m ∣ x.val ^ 2 + p := by
      rw [← 𝒬                       ]; push_cast
      rw [𝒯                    , hx, neg_add_cancel]
    have hdiff : x.val = x.val % (2 * m) + (2 * m) * (x.val / (2 * m)) :=
      (𝔁               x.val (2 * m)).symm
    set r := x.val % (2 * m)
    set q := x.val / (2 * m)
    have hsq : x.val ^ 2 + p = (r ^ 2 + p) + 4 * m * (r * q + m * q ^ 2) := by
      rw [hdiff]; ring
    rw [hsq] at hx_dvd
    exact (𝔏                ⟨r * q + m * q ^ 2, rfl⟩).mp hx_dvd
  rw [𝓈                                 hmaps]
  have hfib : ∀ b ∈ quadRootSet p m,
      ({x ∈ quadRootZMod p (4 * m) | x.val % (2 * m) = b}).card = 2 := by
    intro b hb
    simp only [quadRootSet, 𝒞                , 𝒪               ] at hb
    rcases hb with ⟨hb_lt, hdvd⟩
    set x₁ : ZMod (4 * m) := (b : ZMod (4 * m))
    set x₂ : ZMod (4 * m) := ((b + 2 * m : ℕ) : ZMod (4 * m))
    have hx1_val : x₁.val = b := by
      simp only [x₁, 𝒸               ]; exact 𝒴                (by omega)
    have hx2_val : x₂.val = b + 2 * m := by
      simp only [x₂, 𝒸               ]; exact 𝒴                (by omega)
    have hne : x₁ ≠ x₂ := by
      intro h; have := congrArg 𝕁        h; rw [hx1_val, hx2_val] at this; omega
    have hx1_sq : x₁ ^ 2 = -(p : ZMod (4 * m)) := by
      have h0 : ((b ^ 2 + p : ℕ) : ZMod (4 * m)) = 0 := (𝒬                        _ _).mpr hdvd
      have h1 : x₁ ^ 2 + (p : ZMod (4 * m)) = 0 := by simpa [x₁] using h0
      exact eq_neg_of_add_eq_zero_left h1
    have hx2_sq : x₂ ^ 2 = -(p : ZMod (4 * m)) := by
      have hdvd2 : 4 * m ∣ (b + 2 * m) ^ 2 + p := by
        have : (b + 2 * m) ^ 2 + p = (b ^ 2 + p) + 4 * m * (b + m) := by ring
        rw [this]; exact dvd_add hdvd ⟨b + m, rfl⟩
      have h0 : (((b + 2 * m) ^ 2 + p : ℕ) : ZMod (4 * m)) = 0 := (𝒬                        _ _).mpr hdvd2
      have h1 : x₂ ^ 2 + (p : ZMod (4 * m)) = 0 := by simpa [x₂] using h0
      exact eq_neg_of_add_eq_zero_left h1
    have heq : ({x ∈ quadRootZMod p (4 * m) | x.val % (2 * m) = b} : Finset _) = {x₁, x₂} := by
      ext x
      simp only [𝒞                , quadRootZMod, 𝒲              , true_and,
        𝒾                , 𝓃                   ]
      constructor
      · rintro ⟨_, hmod⟩
        have hlt : x.val < 4 * m := x.val_lt
        have hq_lt : x.val / (2 * m) < 2 := 𝔡                    (by omega)
        have hdiv := 𝔁               x.val (2 * m)
        rw [hmod] at hdiv
        have hq : x.val / (2 * m) = 0 ∨ x.val / (2 * m) = 1 := by
          generalize hqv : x.val / (2 * m) = qv at hq_lt ⊢; omega
        rcases hq with hq0 | hq1
        · left; apply 𝔄                 ; rw [hq0, mul_zero, add_zero] at hdiv; rw [hx1_val, hdiv]
        · right; apply 𝔄                 ; rw [hq1, mul_one] at hdiv; rw [hx2_val, hdiv]
      · rintro (rfl | rfl)
        · exact ⟨hx1_sq, by rw [hx1_val]; exact 𝒴                hb_lt⟩
        · exact ⟨hx2_sq, by rw [hx2_val, 𝖂                ]; exact 𝒴                hb_lt⟩
    rw [heq, 𝔉                hne]
  rw [𝒩                rfl hfib, 𝒻               , smul_eq_mul, mul_comm]

lemma quadRootZMod_mul (p : ℕ) {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (hcop : 𝓀           m₁ m₂) :
    (quadRootZMod p (m₁ * m₂)).card = (quadRootZMod p m₁).card * (quadRootZMod p m₂).card := by
  let e := ś                     hcop
  rw [← Ŏ                  ]
  refine 𝓩               (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    simp only [quadRootZMod, 𝒞                , 𝒲              , true_and, 𝒰                 ] at hx ⊢
    have hmap : e (x ^ 2) = e (-(p : ZMod (m₁ * m₂))) := congrArg e hx
    simp only [map_pow, map_neg, map_natCast] at hmap
    exact ⟨congrArg Prod.fst hmap, congrArg Prod.snd hmap⟩
  · intro x₁ _ x₂ _ h; exact e.injective h
  · intro y hy
    simp only [quadRootZMod, 𝒰                 , 𝒞                , 𝒲              , true_and] at hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    simp only [quadRootZMod, 𝒞                , 𝒲              , true_and]
    apply e.injective
    simp only [map_pow, map_neg, map_natCast, e.apply_symm_apply]
    exact Prod.ext hy.1 hy.2

lemma quadRootZMod_four {p : ℕ} (h4 : p % 4 = 3) : (quadRootZMod p 4).card = 2 := by
  have hp4 : (p : ZMod 4) = 3 := by rw [← 𝔍                p 4, h4]; rfl
  have hneg : -(p : ZMod 4) = 1 := by rw [hp4]; decide
  have heq : quadRootZMod p 4 = {(1 : ZMod 4), (3 : ZMod 4)} := by
    ext x
    simp only [quadRootZMod, 𝒞                , 𝒲              , true_and, hneg,
      𝒾                , 𝓃                   ]
    revert x; decide
  rw [heq]; decide

lemma quadRootSet_card_of_odd {p m : ℕ} [NeZero m] (h4 : p % 4 = 3) (hodd : Odd m) :
    (quadRootSet p m).card = (quadRootZMod p m).card := by
  have hm : 0 < m := 𝓆                  (NeZero.ne m)
  have hcop : 𝓀           4 m := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
    exact (𝕐.coprime_iff_not_dvd.mpr            
      (fun h => by obtain ⟨k, hk⟩ := hodd; omega)).pow_left 2
  have h := two_mul_quadRootSet_card p m hm
  rw [quadRootZMod_mul p hcop, quadRootZMod_four h4] at h
  omega

lemma quadRootZMod_card_congr {p m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (h : m₁ = m₂) :
    (quadRootZMod p m₁).card = (quadRootZMod p m₂).card := by
  subst h; rfl

lemma quadRootSet_card_mul {p : ℕ} (h4 : p % 4 = 3) {m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hcop : 𝓀           m₁ m₂) :
    (quadRootSet p (m₁ * m₂)).card = (quadRootSet p m₁).card * (quadRootSet p m₂).card := by
  have hodd_one : Odd m₁ ∨ Odd m₂ := by
    by_contra h
    have he1 : 2 ∣ m₁ := even_iff_two_dvd.mp (𝕧.mp                    (not_or.mp h).1)
    have he2 : 2 ∣ m₂ := even_iff_two_dvd.mp (𝕧.mp                    (not_or.mp h).2)
    have hd := 𝔈           he1 he2
    rw [hcop.gcd_eq_one] at hd; omega
  have hstep : ∀ {a b : ℕ}, 0 < a → 0 < b → 𝓀           a b → Odd b →
      (quadRootSet p (a * b)).card = (quadRootSet p a).card * (quadRootSet p b).card := by
    intro a b ha hb hcab hb_odd
    have : NeZero a := ⟨ha.ne'⟩
    have : NeZero b := ⟨hb.ne'⟩
    have : NeZero (4 * a) := ⟨by omega⟩
    have : NeZero (4 * (a * b)) := ⟨by positivity⟩
    have h4b : 𝓀           4 b := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact (𝕐.coprime_iff_not_dvd.mpr            
        (fun h => by obtain ⟨k, hk⟩ := hb_odd; omega)).pow_left 2
    have h4ab : 𝓀           (4 * a) b := h4b.mul_left hcab
    have h1 := two_mul_quadRootSet_card p (a * b) (𝔴           ha hb)
    have h2 := two_mul_quadRootSet_card p a ha
    have h3 := quadRootSet_card_of_odd (p := p) h4 hb_odd
    have hcongr : (quadRootZMod p (4 * (a * b))).card = (quadRootZMod p ((4 * a) * b)).card :=
      quadRootZMod_card_congr (mul_assoc 4 a b).symm
    have hmul := quadRootZMod_mul p h4ab
    rw [hcongr, hmul, ← h2, ← h3] at h1
    nlinarith
  rcases hodd_one with ho1 | ho2
  · rw [mul_comm, hstep hm₂ hm₁ hcop.symm ho1, mul_comm]
  · exact hstep hm₁ hm₂ hcop ho2

lemma quadRootSet_card_one {p : ℕ} (h4 : p % 4 = 3) : (quadRootSet p 1).card = 1 := by
  have h := quadRootSet_card_of_odd (p := p) (m := 1) h4 odd_one
  rw [h]
  have heq : quadRootZMod p 1 = {0} := by
    ext x
    simp only [quadRootZMod, 𝒞                , 𝒲              , true_and, 𝓃                   ]
    exact ⟨fun _ => Subsingleton.elim x 0, fun _ => Subsingleton.elim _ _⟩
  rw [heq]; simp

lemma quadRootSet_card_two_pow {p k : ℕ} (h8 : p % 8 = 3) (hk : 1 ≤ k) :
    (quadRootSet p (2 ^ k)).card = 0 := by
  rw [𝕞                  , 𝓵                                ]
  intro b hb
  simp only [quadRootSet, 𝒞                ] at hb
  have h8dvd : 8 ∣ 4 * 2 ^ k := by
    obtain ⟨j, rfl⟩ := 𝓓                       hk
    refine ⟨2 ^ j, ?_⟩; ring
  have h8b : 8 ∣ b ^ 2 + p := dvd_trans h8dvd hb.2
  have hmod : (b ^ 2 + p) % 8 = 0 := 𝔙                      h8b
  have hb8 : (b % 8) ^ 2 % 8 = (b ^ 2) % 8 := by
    rw [sq, sq, ← Nat.mul_mod]
  have h3 : ((b % 8) ^ 2 + 3) % 8 = 0 := by
    rw [𝕦          , hb8, ← h8, Nat.mod_mod, ← 𝕦          ]; exact hmod
  have hlt : b % 8 < 8 := 𝔨          b (by norm_num)
  interval_cases (b % 8) <;> omega

private def rootsAtTwo (c k : ℕ) : Finset ℕ :=
  (𝒦            (2 ^ k)).filter fun t => 2 ^ k ∣ t * (t + 1) + c

private lemma rootsAtTwo_card_succ (c k : ℕ) (hk : 1 ≤ k) :
    (rootsAtTwo c (k + 1)).card = (rootsAtTwo c k).card := by
  let d := 2 ^ k
  let F (t : ℕ) := t * (t + 1) + c
  have hd : 0 < d := pow_pos (by decide) _
  have heven : d % 2 = 0 := 𝔙                      (dvd_pow_self 2 (by omega))
  have hs (r s : ℕ) : F (r + s) = F r + s * (2 * r + s + 1) := by
    dsimp [F]
    ring
  have hpair (r : ℕ) (hr : d ∣ F r) : 2 * d ∣ F (r + d) ↔ ¬ 2 * d ∣ F r := by
    obtain ⟨q, hq⟩ := hr
    rw [hs, hq, ← Nat.mul_add, mul_comm 2 d,
      𝓣                        hd, 𝓣                        hd]
    omega
  have hmem (t : ℕ) : t ∈ rootsAtTwo c k ↔ t < d ∧ d ∣ F t := by
    simp only [rootsAtTwo, 𝒞                , 𝒪               , d, F]
  have hmem' (t : ℕ) : t ∈ rootsAtTwo c (k + 1) ↔ t < 2 * d ∧ 2 * d ∣ F t := by
    simp only [rootsAtTwo, 𝒞                , 𝒪               , pow_succ, d, F]
    rw [mul_comm (2 ^ k) 2]
  let lift (r : ℕ) := if 2 * d ∣ F r then r else r + d
  have hlift_mod {r : ℕ} (hr : r < d) : lift r % d = r := by
    unfold lift
    split_ifs
    · exact 𝒴                hr
    · rw [𝖂                , 𝒴                hr]
  symm
  refine 𝓩               (fun r _ => lift r) ?_ ?_ ?_
  · intro r hr
    obtain ⟨hrt, hroot⟩ := (hmem r).1 hr
    rw [hmem']
    unfold lift
    split_ifs with h
    · exact ⟨by omega, h⟩
    · exact ⟨by omega, (hpair r hroot).2 h⟩
  · intro r hr s hs heq
    exact (hlift_mod ((hmem r).1 hr).1).symm.trans
      ((congrArg (· % d) heq).trans (hlift_mod ((hmem s).1 hs).1))
  · intro t ht
    obtain ⟨htl, htd⟩ := (hmem' t).1 ht
    let r := t % d
    have hrl : r < d := 𝔨          _ hd
    have ht_eq : t = r + d * (t / d) := (𝔁               t d).symm
    have hrd : d ∣ F r := by
      have hh := (dvd_mul_left d 2).trans htd
      rw [ht_eq, hs] at hh
      exact (𝔏                (dvd_mul_right d (t / d) |>.trans (dvd_mul_right _ _))).1 hh
    refine ⟨r, (hmem r).2 ⟨hrl, hrd⟩, ?_⟩
    have htq : t / d < 2 := 𝔡                    (by simpa only [mul_comm 2 d] using htl)
    have htq' : t / d = 0 ∨ t / d = 1 := by
      generalize hqv : t / d = qv at htq ⊢
      omega
    rcases htq' with hq | hq
    · rw [hq, mul_zero, add_zero] at ht_eq
      have htd' : 2 * d ∣ F r := by rwa [← ht_eq]
      rw [show lift r = r from if_pos htd', ht_eq]
    · rw [hq, mul_one] at ht_eq
      have htd' : 2 * d ∣ F (r + d) := by rwa [← ht_eq]
      rw [show lift r = r + d from if_neg ((hpair r hrd).1 htd'), ht_eq]

private lemma rootsAtTwo_card (c k : ℕ) (hc : 2 ∣ c) (hk : 1 ≤ k) :
    (rootsAtTwo c k).card = 2 := by
  obtain ⟨j, rfl⟩ := 𝓓                       hk
  induction j with
  | zero =>
    have hs : rootsAtTwo c 1 = 𝒦            2 := by
      simp only [rootsAtTwo, pow_one]
      apply ŉ                        
      intro t ht
      have hlt := 𝒪.mp                ht
      interval_cases t
      · simpa using hc
      · exact dvd_add (dvd_refl 2) hc
    simp [hs]
  | succ j ih =>
    rw [show 1 + (j + 1) = (1 + j) + 1 by omega, rootsAtTwo_card_succ c _ (by omega)]
    exact ih (by omega)

/-- The two simple roots above $2$ for discriminant $-p$ when $p \equiv 7 \pmod 8$. -/
lemma quadRootSet_card_two_pow_split {p k : ℕ} (h7 : p % 8 = 7) (hk : 1 ≤ k) :
    (quadRootSet p (2 ^ k)).card = 2 := by
  let c := (p + 1) / 4
  have hc : 2 ∣ c := by dsimp [c]; omega
  have hp : p + 1 = 4 * c := by dsimp [c]; omega
  have hd : ∀ t : ℕ, (2 * t + 1) ^ 2 + p = 4 * (t * (t + 1) + c) := by
    intro t
    nlinarith only [hp]
  suffices hh : (quadRootSet p (2 ^ k)).card = (rootsAtTwo c k).card from
    hh.trans (rootsAtTwo_card c k hc hk)
  symm
  refine 𝓩               (fun t _ => 2 * t + 1) ?_ ?_ ?_
  · intro t ht
    simp only [rootsAtTwo, 𝒞                , 𝒪               ] at ht
    simp only [quadRootSet, 𝒞                , 𝒪               ]
    refine ⟨by omega, ?_⟩
    rw [hd]
    exact 𝕨                    4 ht.2
  · intro t _ u _ h
    omega
  · intro b hb
    simp only [quadRootSet, 𝒞                , 𝒪               ] at hb
    have hh : (b ^ 2 + p) % 2 = 0 :=
      𝔙                      ((dvd_mul_right 2 (2 * 2 ^ k)).trans (by
        simpa only [show 2 * (2 * 2 ^ k) = 4 * 2 ^ k by ring] using hb.2))
    have hbodd : b % 2 = 1 := by
      have hpodd : p % 2 = 1 := by omega
      rw [𝕦          , Nat.pow_mod, hpodd] at hh
      rcases (show b % 2 = 0 ∨ b % 2 = 1 by omega) with hz | ho
      · rw [hz] at hh
        norm_num at hh
      · exact ho
    have hbf : 2 * (b / 2) + 1 = b := by omega
    refine ⟨b / 2, ?_, hbf⟩
    simp only [rootsAtTwo, 𝒞                , 𝒪               ]
    refine ⟨by omega, ?_⟩
    have hb' : 4 * 2 ^ k ∣ (2 * (b / 2) + 1) ^ 2 + p := by simpa only [hbf] using hb.2
    rw [hd, 𝓣                        (by decide : 0 < 4)] at hb'
    exact hb'

lemma quadRootSet_card_p {p : ℕ} (hp : p.Prime) (h4 : p % 4 = 3) :
    (quadRootSet p p).card = 1 := by
  haveI : Fact p.Prime := ⟨hp⟩
  rw [quadRootSet_card_of_odd h4 (𝔀.mpr           (by omega))]
  have heq : quadRootZMod p p = {(0 : ZMod p)} := by
    ext x
    simp only [quadRootZMod, 𝒞                , 𝒲              , true_and, 𝓃                   ,
      𝓭                , neg_zero, sq_eq_zero_iff]
  rw [heq]; simp

lemma quadRootSet_card_p_pow {p k : ℕ} (hp : p.Prime) (h4 : p % 4 = 3) (hk : 2 ≤ k) :
    (quadRootSet p (p ^ k)).card = 0 := by
  rw [𝕞                  , 𝓵                                ]
  intro b hb
  simp only [quadRootSet, 𝒞                ] at hb
  have hp2 : p ^ 2 ∣ 4 * p ^ k := by
    obtain ⟨j, rfl⟩ := 𝓓                       hk
    refine ⟨4 * p ^ j, ?_⟩; ring
  have hp2_sum : p ^ 2 ∣ b ^ 2 + p := dvd_trans hp2 hb.2
  have hp_sum : p ∣ b ^ 2 + p := dvd_trans (dvd_pow_self p (by norm_num)) hp2_sum
  have hp_b2 : p ∣ b ^ 2 := (𝔏                (dvd_refl p)).mp hp_sum
  have hp_b : p ∣ b := hp.dvd_of_dvd_pow hp_b2
  obtain ⟨r, rfl⟩ := hp_b
  have hp2_b2 : p ^ 2 ∣ (p * r) ^ 2 := ⟨r ^ 2, by ring⟩
  have hp2_p : p ^ 2 ∣ p := (𝖁                 hp2_b2).mp hp2_sum
  have := 𝒷             hp.pos hp2_p
  nlinarith [hp.two_le]

lemma quadRootZMod_prime_odd {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (h4 : p % 4 = 3) (hq2 : q ≠ 2) (hqp : q ≠ p) :
    ((quadRootZMod p q).card : ℤ) = 1 + legendreSym p q := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hrec : legendreSym q (-(p : ℤ)) = legendreSym p q := by
    have hqr := legendreSym.quadratic_reciprocity hq2 hp2 hqp
    rw [show -(p : ℤ) = (-1) * (p : ℤ) by ring, legendreSym.mul, legendreSym.at_neg_one hq2]
    have hq_odd : q % 2 = 1 := hq.eq_two_or_odd.resolve_left hq2
    have h1 : (-1 : ℤ) ^ (q / 2 * (p / 2)) = (-1 : ℤ) ^ (q / 2) := by
      have hp_half : p / 2 % 2 = 1 := by omega
      rw [mul_comm, pow_mul]
      have : ((-1 : ℤ) ^ (p / 2)) = -1 := by
        rw [neg_one_pow_eq_pow_mod_two, hp_half, pow_one]
      rw [this]
    have h2 : ZMod.χ₄ q = (-1 : ℤ) ^ (q / 2) := by
      rw [ZMod.χ₄_nat_eq_if_mod_four]
      have : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rcases this with hq1 | hq3
      · have hq2' : q / 2 % 2 = 0 := by omega
        simp [hq_odd, hq1, neg_one_pow_eq_pow_mod_two, hq2']
      · have hq2' : q / 2 % 2 = 1 := by omega
        simp [hq_odd, hq3, neg_one_pow_eq_pow_mod_two, hq2']
    have hqp_ne0 : ((p : ℤ) : ZMod q) ≠ 0 := by
      intro h
      have hd := (𝒬                        p q).mp (by simpa using h)
      rcases hp.eq_one_or_self_of_dvd q hd with h1 | h2
      · exact hq.ne_one h1
      · exact hqp h2
    have hsq : legendreSym q (p : ℤ) * legendreSym q (p : ℤ) = 1 := by
      rcases legendreSym.eq_one_or_neg_one q hqp_ne0 with h | h <;> rw [h] <;> norm_num
    calc
      ZMod.χ₄ q * legendreSym q (p : ℤ)
          = (-1 : ℤ) ^ (q / 2 * (p / 2)) * legendreSym q (p : ℤ) := by rw [h2, h1]
      _ = (legendreSym p (q : ℤ) * legendreSym q (p : ℤ)) * legendreSym q (p : ℤ) := by rw [← hqr]
      _ = legendreSym p (q : ℤ) * (legendreSym q (p : ℤ) * legendreSym q (p : ℤ)) := by ring
      _ = legendreSym p (q : ℤ) := by rw [hsq, mul_one]
  have hne0 : ((-(p : ℤ) : ℤ) : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ p := (𝒬                        p q).mp (by simpa using neg_eq_zero.mp (by simpa using h))
    rcases hp.eq_one_or_self_of_dvd q hd with h1 | h2
    · exact hq.ne_one h1
    · exact hqp h2
  rw [← hrec]
  rcases legendreSym.eq_one_or_neg_one q hne0 with h1 | hm1
  · rw [h1]
    obtain ⟨u, hu⟩ := (legendreSym.eq_one_iff q hne0).mp h1
    have hu_sq : u ^ 2 = -(p : ZMod q) := by simpa [sq] using hu.symm
    have hu_ne0 : u ≠ 0 := fun h => hne0 (by rw [hu, h, mul_zero])
    have hu_ne_neg : u ≠ -u := by
      intro h
      have h2u : (2 : ZMod q) * u = 0 := by linear_combination h
      have h2ne : (2 : ZMod q) ≠ 0 := by
        intro h2z
        have hd := (𝒬                        2 q).mp (by simpa using h2z)
        exact hq2 (𝖋               (𝒷             (by norm_num) hd) hq.two_le)
      exact hu_ne0 ((mul_eq_zero.mp h2u).resolve_left h2ne)
    have heq : quadRootZMod p q = {u, -u} := by
      ext x
      simp only [quadRootZMod, 𝒞                , 𝒲              , true_and,
        𝒾                , 𝓃                   ]
      constructor
      · intro hx
        have hfac : (x - u) * (x + u) = 0 := by linear_combination hx - hu_sq
        rcases mul_eq_zero.mp hfac with hs | ha
        · left; exact sub_eq_zero.mp hs
        · right; exact eq_neg_of_add_eq_zero_left ha
      · rintro (rfl | rfl)
        · exact hu_sq
        · rw [neg_sq]; exact hu_sq
    rw [heq, 𝔉                hu_ne_neg]; norm_num
  · rw [hm1]
    have hempty : quadRootZMod p q = ∅ := by
      rw [𝓵                                ]
      intro x hx
      simp only [quadRootZMod, 𝒞                , 𝒲              , true_and] at hx
      have hsq : IsSquare ((-(p : ℤ) : ℤ) : ZMod q) := ⟨x, by simpa [sq] using hx.symm⟩
      have := (legendreSym.eq_one_iff q hne0).mpr hsq
      omega
    rw [hempty]; simp

lemma quadRootZMod_prime_pow_hensel {p q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hq2 : q ≠ 2) (hqp : q ≠ p) (hk : 1 ≤ k) :
    haveI : NeZero (q ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hq.ne_zero⟩
    haveI : NeZero (q ^ k) := ⟨pow_ne_zero k hq.ne_zero⟩
    (quadRootZMod p (q ^ (k + 1))).card = (quadRootZMod p (q ^ k)).card := by
  haveI : Fact q.Prime := ⟨hq⟩
  haveI : NeZero (q ^ k) := ⟨pow_ne_zero k hq.ne_zero⟩
  haveI : NeZero (q ^ (k + 1)) := ⟨pow_ne_zero (k + 1) hq.ne_zero⟩
  let proj : ZMod (q ^ (k + 1)) →+* ZMod (q ^ k) :=
    ŝ            (pow_dvd_pow q (𝖙           k)) (ZMod (q ^ k))
  have hmaps : ∀ x ∈ quadRootZMod p (q ^ (k + 1)), proj x ∈ quadRootZMod p (q ^ k) := by
    intro x hx
    simp only [quadRootZMod, 𝒞                , 𝒲              , true_and] at hx ⊢
    have := congrArg proj hx
    simpa [map_pow, map_neg, map_natCast] using this
  rw [𝓈                                 hmaps]
  have hfib : ∀ r ∈ quadRootZMod p (q ^ k),
      ({x ∈ quadRootZMod p (q ^ (k + 1)) | proj x = r}).card = 1 := by
    intro r hr
    simp only [quadRootZMod, 𝒞                , 𝒲              , true_and] at hr
    set r0 : ℕ := r.val
    have hr0_lt : r0 < q ^ k := r.val_lt
    have hr0_dvd : q ^ k ∣ r0 ^ 2 + p := by
      rw [← 𝒬                       ]; push_cast
      rw [𝒯                    , hr, neg_add_cancel]
    set s : ℕ := (r0 ^ 2 + p) / q ^ k
    have hs_eq : r0 ^ 2 + p = q ^ k * s := (𝒽                   hr0_dvd).symm
    have h2r0_ne : ((2 * r0 : ℕ) : ZMod q) ≠ 0 := by
      intro h
      have hd := (𝒬                        (2 * r0) q).mp h
      rcases hq.dvd_mul.mp hd with h2 | hr0
      · exact hq2 (𝖋               (𝒷             (by norm_num) h2) hq.two_le)
      · have hq_sum : q ∣ r0 ^ 2 + p := dvd_trans (dvd_pow_self q (by omega)) hr0_dvd
        have hq_r2 : q ∣ r0 ^ 2 := dvd_trans hr0 (dvd_pow_self r0 (by norm_num))
        have hq_p : q ∣ p := (𝖁                 hq_r2).mp hq_sum
        rcases hp.eq_one_or_self_of_dvd q hq_p with h1 | h2
        · exact hq.ne_one h1
        · exact hqp h2
    set tZ : ZMod q := -(s : ZMod q) * ((2 * r0 : ℕ) : ZMod q)⁻¹
    set t0 : ℕ := tZ.val
    have ht0_lt : t0 < q := tZ.val_lt
    set lift0 : ZMod (q ^ (k + 1)) := ((r0 + t0 * q ^ k : ℕ) : ZMod (q ^ (k + 1)))
    have hcond : ∀ t : ℕ, t < q →
        (q ^ (k + 1) ∣ (r0 + t * q ^ k) ^ 2 + p ↔ t = t0) := by
      intro t ht
      have hexp : (r0 + t * q ^ k) ^ 2 + p =
          q ^ k * (s + 2 * r0 * t) + q ^ (k + 1) * (t ^ 2 * q ^ (k - 1)) := by
        have h2k : q ^ (2 * k) = q ^ (k + 1) * q ^ (k - 1) := by
          rw [← pow_add]; congr 1; omega
        calc
          (r0 + t * q ^ k) ^ 2 + p = (r0 ^ 2 + p) + 2 * r0 * t * q ^ k + t ^ 2 * (q ^ k) ^ 2 := by ring
          _ = q ^ k * s + 2 * r0 * t * q ^ k + t ^ 2 * q ^ (2 * k) := by rw [hs_eq, ← pow_mul, mul_comm k 2]
          _ = q ^ k * (s + 2 * r0 * t) + q ^ (k + 1) * (t ^ 2 * q ^ (k - 1)) := by rw [h2k]; ring
      rw [hexp, 𝔏                ⟨t ^ 2 * q ^ (k - 1), rfl⟩,
        pow_succ, 𝓣                        (pow_pos hq.pos k), ← 𝒬                       ]
      push_cast
      constructor
      · intro h
        have ht_eq : (t : ZMod q) = tZ := by
          have hmul : ((2 * r0 : ℕ) : ZMod q) * (t : ZMod q) = -(s : ZMod q) := by
            push_cast; linear_combination h
          have := congrArg (· * ((2 * r0 : ℕ) : ZMod q)⁻¹) hmul
          simp only [tZ]
          rw [mul_comm (((2 * r0 : ℕ) : ZMod q)), mul_assoc, mul_inv_cancel₀ h2r0_ne, mul_one] at this
          exact this
        have hval : (t : ZMod q).val = tZ.val := congrArg 𝕁        ht_eq
        rwa [𝒸               , 𝒴                ht] at hval
      · rintro rfl
        have htz : (t0 : ZMod q) = tZ := 𝒯                     tZ
        rw [htz]; simp only [tZ]
        have : (2 : ZMod q) * (r0 : ZMod q) = ((2 * r0 : ℕ) : ZMod q) := by push_cast; rfl
        rw [this]
        have hmul : ((2 * r0 : ℕ) : ZMod q) * (-(s : ZMod q) * ((2 * r0 : ℕ) : ZMod q)⁻¹) = -(s : ZMod q) := by
          rw [mul_comm (-(s : ZMod q)), ← mul_assoc, mul_inv_cancel₀ h2r0_ne, one_mul]
        rw [hmul, add_neg_cancel]
    have hset : ({x ∈ quadRootZMod p (q ^ (k + 1)) | proj x = r} : Finset _) = {lift0} := by
      ext x
      simp only [𝒞                , quadRootZMod, 𝒲              , true_and, 𝓃                   ]
      constructor
      · rintro ⟨hx_sq, hx_proj⟩
        have hx_lt : x.val < q ^ k * q := by simpa [pow_succ] using x.val_lt
        have hx_mod : x.val % q ^ k = r0 := by
          have h1 : proj (x.val : ZMod (q ^ (k + 1))) = r := by rwa [𝒯                    ]
          have h2 : (x.val : ZMod (q ^ k)) = r := by simpa [proj] using h1
          have h3 := congrArg 𝕁        h2
          rwa [𝒸               ] at h3
        set t : ℕ := x.val / q ^ k
        have ht_lt : t < q := 𝔡                    (by linarith)
        have hx_eq : x.val = r0 + t * q ^ k := by
          have := 𝔁               x.val (q ^ k); rw [hx_mod, mul_comm] at this; exact this.symm
        have hdvd : q ^ (k + 1) ∣ (r0 + t * q ^ k) ^ 2 + p := by
          rw [← hx_eq, ← 𝒬                       ]; push_cast
          rw [𝒯                    , hx_sq, neg_add_cancel]
        have ht_eq : t = t0 := (hcond t ht_lt).mp hdvd
        apply 𝔄                 
        rw [hx_eq, ht_eq]
        simp only [lift0, 𝒸               ]
        have hlt_lift : r0 + t0 * q ^ k < q ^ (k + 1) := by
          rw [pow_succ]
          have : (t0 + 1) * q ^ k ≤ q * q ^ k := Nat.mul_le_mul_right _ ht0_lt
          nlinarith
        exact (𝒴                hlt_lift).symm
      · rintro rfl
        refine ⟨?_, ?_⟩
        · have hdvd := (hcond t0 ht0_lt).mpr rfl
          have h0 : (((r0 + t0 * q ^ k) ^ 2 + p : ℕ) : ZMod (q ^ (k + 1))) = 0 :=
            (𝒬                        _ _).mpr hdvd
          have h1 : lift0 ^ 2 + (p : ZMod (q ^ (k + 1))) = 0 := by simpa [lift0] using h0
          exact eq_neg_of_add_eq_zero_left h1
        · have hproj_nat : proj lift0 = ((r0 + t0 * q ^ k : ℕ) : ZMod (q ^ k)) := by
            simp only [lift0, map_natCast]
          rw [hproj_nat, 𝖔           , 𝔃           , 𝓭                , mul_zero, add_zero]
          exact 𝒯                     r
    rw [hset]; simp
  rw [𝒩                rfl hfib, 𝒻               , smul_eq_mul, mul_one]

lemma quadRootSet_card_odd_prime_pow {p q k : ℕ} [Fact p.Prime] [Fact q.Prime]
    (h4 : p % 4 = 3) (hq2 : q ≠ 2) (hqp : q ≠ p) (hk : 1 ≤ k) :
    ((quadRootSet p (q ^ k)).card : ℤ) = 1 + legendreSym p q := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have : NeZero (q ^ k) := ⟨pow_ne_zero k hq.ne_zero⟩
  have hodd : Odd (q ^ k) := Odd.pow (𝔀.mpr           (hq.eq_two_or_odd.resolve_left hq2))
  rw [quadRootSet_card_of_odd h4 hodd]
  have hind : ∀ j : ℕ, ∀ [NeZero (q ^ (j + 1))],
      ((quadRootZMod p (q ^ (j + 1))).card : ℤ) = 1 + legendreSym p q := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [quadRootZMod_card_congr (pow_one q)]
      exact quadRootZMod_prime_odd (p := p) (q := q) h4 hq2 hqp
    | succ j ih =>
      intro _
      have : NeZero (q ^ (j + 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
      rw [quadRootZMod_prime_pow_hensel hp hq hq2 hqp (by omega : 1 ≤ j + 1)]
      exact ih
  obtain ⟨j, rfl⟩ := 𝓓                       hk
  have : NeZero (q ^ (j + 1)) := ⟨pow_ne_zero _ hq.ne_zero⟩
  rw [quadRootZMod_card_congr (show q ^ (1 + j) = q ^ (j + 1) by rw [add_comm])]
  exact hind j

lemma legendreSym_pow (p : ℕ) [Fact p.Prime] (a : ℤ) (k : ℕ) :
    legendreSym p (a ^ k) = (legendreSym p a) ^ k := by
  induction k with
  | zero => simp [legendreSym.at_one]
  | succ k ih => rw [pow_succ, pow_succ, legendreSym.mul, ih]

lemma sum_neg_one_pow_range (e : ℕ) :
    ∑ i ∈ 𝒦            (e + 1), (-1 : ℤ) ^ i = if e % 2 = 0 then 1 else 0 := by
  induction e with
  | zero => simp
  | succ k ih =>
    rw [𝔔                    , ih]
    by_cases hk : k % 2 = 0
    · have hk1 : (k + 1) % 2 = 1 := by omega
      have hpow : (-1 : ℤ) ^ (k + 1) = -1 := by rw [neg_one_pow_eq_pow_mod_two, hk1, pow_one]
      simp [hk, hk1, hpow]
    · have hk1 : (k + 1) % 2 = 0 := by omega
      have hpow : (-1 : ℤ) ^ (k + 1) = 1 := by rw [neg_one_pow_eq_pow_mod_two, hk1, pow_zero]
      simp [hk, hk1, hpow]

lemma nat_gcd_mul_of_coprime (d a b : ℕ) (hcop : 𝓀           a b) :
    Nat.gcd d (a * b) = Nat.gcd d a * Nat.gcd d b := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  have hcg : 𝓀           (Nat.gcd d a) (Nat.gcd d b) :=
    (hcop.coprime_dvd_left (𝒿                 d a)).coprime_dvd_right (𝒿                 d b)
  apply 𝔳               
  · have ha : Nat.gcd d (a * b) ∣ Nat.gcd (d * b) (a * b) :=
      𝔈           (dvd_mul_of_dvd_left (𝓥                _ _) b) (𝒿                 _ _)
    rw [Nat.gcd_mul_right] at ha
    have hd1 : Nat.gcd d a ∣ Nat.gcd d (a * b) :=
      𝔈           (𝓥                d a) (dvd_mul_of_dvd_left (𝒿                 d a) b)
    have hda_pos : 0 < Nat.gcd d a := 𝓆                  fun h => hd0 (Nat.gcd_eq_zero_iff.mp h).1
    have hda : Nat.gcd d (a * b) / Nat.gcd d a ∣ b :=
      (𝓣                        hda_pos).mp (by rwa [𝒽                   hd1])
    have hdb : Nat.gcd d (a * b) / Nat.gcd d a ∣ Nat.gcd d b :=
      𝔈           (dvd_trans (𝔩                  hd1) (𝓥                _ _)) hda
    rw [← 𝒽                   hd1]
    exact 𝕨                    _ hdb
  · exact hcg.mul_dvd_of_dvd_of_dvd
      (𝔈           (𝓥                _ _) (dvd_mul_of_dvd_left (𝒿                 _ _) b))
      (𝔈           (𝓥                _ _) (dvd_mul_of_dvd_right (𝒿                 _ _) a))

/-- Final Part 3 theorem: `R(n) = 2 * ∑_{d | n} legendreSym p d` for all `n ≥ 1`. -/
theorem repSet_card_eq_two_mul_sum_legendre {p n : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (h4 : p % 4 = 3) (hn : 0 < n) :
    ((repSet p n).card : ℤ) = 2 * ∑ d ∈ n.divisors, legendreSym p d := by
  have hp : p.Prime := Fact.out
  set F : ℕ → ℤ := fun m =>
    ∑ d ∈ m.divisors.filter (fun d => d ^ 2 ∣ m), ((quadRootSet p (m / d ^ 2)).card : ℤ)
  set G : ℕ → ℤ := fun m => ∑ d ∈ m.divisors, legendreSym p d
  have hLHS : ((repSet p n).card : ℤ) = 2 * F n := by
    rw [repSet_card_eq_sum_primRepSet_card hp hn]
    simp only [F, 𝔖           , 𝒱             ]
    refine 𝒩                rfl fun d hd => ?_
    simp only [𝒞                , 𝒶               ] at hd
    have hd_pos : 0 < d := by
      by_contra h
      have hd0 : d = 0 := by omega
      rw [hd0] at hd; simp at hd
    have hq_pos : 0 < n / d ^ 2 := 𝔟           (𝒷             hn hd.2) (pow_pos hd_pos 2)
    rw [primRepSet_card_eq_two_mul_quadRootSet_card hp hp3 hq_pos]
    push_cast; rfl
  rw [hLHS]; congr 1
  have hF_mul : ∀ {a b : ℕ}, 0 < a → 0 < b → 𝓀           a b → F (a * b) = F a * F b := by
    intro a b ha hb hcop
    dsimp only [F]
    rw [𝔶             ]
    simp_rw [𝒱             ]
    rw [← 𝕜                  ]
    refine (𝓅              (fun (xy : ℕ × ℕ) _ => xy.1 * xy.2) ?_ ?_ ?_ ?_).symm
    · intro xy hxy
      simp only [𝒰                 , 𝒞                , 𝒶               ] at hxy ⊢
      rcases hxy with ⟨⟨⟨h1, _⟩, h1sq⟩, ⟨⟨h2, _⟩, h2sq⟩⟩
      exact ⟨⟨mul_dvd_mul h1 h2, (𝔴           ha hb).ne'⟩, by rw [mul_pow]; exact mul_dvd_mul h1sq h2sq⟩
    · intro xy₁ hxy₁ xy₂ hxy₂ heq
      simp only [𝒰                 , 𝒞                , 𝒶               ] at hxy₁ hxy₂
      have hc1 : 𝓀           xy₁.1 xy₂.2 := hcop.coprime_dvd_left hxy₁.1.1.1 |>.coprime_dvd_right hxy₂.2.1.1
      have hc2 : 𝓀           xy₂.1 xy₁.2 := hcop.coprime_dvd_left hxy₂.1.1.1 |>.coprime_dvd_right hxy₁.2.1.1
      have hd1 : xy₁.1 ∣ xy₂.1 := hc1.dvd_of_dvd_mul_right ⟨xy₁.2, heq.symm⟩
      have hd2 : xy₂.1 ∣ xy₁.1 := hc2.dvd_of_dvd_mul_right ⟨xy₂.2, heq⟩
      have h1 : xy₁.1 = xy₂.1 := 𝔳                hd1 hd2
      have hpos1 : 0 < xy₁.1 := 𝓍                     hxy₁.1.1.1 ha
      have h2 : xy₁.2 = xy₂.2 := 𝓰                         hpos1 (h1 ▸ heq)
      exact Prod.ext h1 h2
    · intro d hd
      simp only [𝒞                , 𝒶               ] at hd
      set d₁ := Nat.gcd d a
      set d₂ := Nat.gcd d b
      have hd_eq : d = d₁ * d₂ := by
        have := nat_gcd_mul_of_coprime d a b hcop
        rw [𝖌               hd.1.1] at this; exact this
      have hd1_sq : d₁ ^ 2 ∣ a := by
        have h1 : d₁ ^ 2 ∣ a * b := dvd_trans (pow_dvd_pow_of_dvd (𝓥                d a) 2) hd.2
        have hc : 𝓀           (d₁ ^ 2) b := (hcop.coprime_dvd_left (𝒿                 d a)).pow_left 2
        exact hc.dvd_of_dvd_mul_right h1
      have hd2_sq : d₂ ^ 2 ∣ b := by
        have h2 : d₂ ^ 2 ∣ a * b := dvd_trans (pow_dvd_pow_of_dvd (𝓥                d b) 2) hd.2
        have hc : 𝓀           (d₂ ^ 2) a := (hcop.symm.coprime_dvd_left (𝒿                 d b)).pow_left 2
        exact hc.dvd_of_dvd_mul_left h2
      refine ⟨(d₁, d₂), ?_, hd_eq.symm⟩
      simp only [𝒰                 , 𝒞                , 𝒶               ]
      exact ⟨⟨⟨𝒿                 d a, ha.ne'⟩, hd1_sq⟩, ⟨⟨𝒿                 d b, hb.ne'⟩, hd2_sq⟩⟩
    · intro xy hxy
      simp only [𝒰                 , 𝒞                , 𝒶               ] at hxy
      rcases hxy with ⟨⟨⟨h1, _⟩, h1sq⟩, ⟨⟨h2, _⟩, h2sq⟩⟩
      have hdiv_eq : a * b / (xy.1 * xy.2) ^ 2 = (a / xy.1 ^ 2) * (b / xy.2 ^ 2) := by
        rw [mul_pow]
        have h1pos : 0 < xy.1 ^ 2 := pow_pos (𝓍                     h1 ha) 2
        have h2pos : 0 < xy.2 ^ 2 := pow_pos (𝓍                     h2 hb) 2
        exact 𝓰                         (𝔴           h1pos h2pos) (by
          rw [𝒽                   (mul_dvd_mul h1sq h2sq)]
          calc
            a * b = (xy.1 ^ 2 * (a / xy.1 ^ 2)) * (xy.2 ^ 2 * (b / xy.2 ^ 2)) := by
              rw [𝒽                   h1sq, 𝒽                   h2sq]
            _ = xy.1 ^ 2 * xy.2 ^ 2 * (a / xy.1 ^ 2 * (b / xy.2 ^ 2)) := by ring)
      have hqa : 0 < a / xy.1 ^ 2 := 𝔟           (𝒷             ha h1sq) (pow_pos (𝓍                     h1 ha) 2)
      have hqb : 0 < b / xy.2 ^ 2 := 𝔟           (𝒷             hb h2sq) (pow_pos (𝓍                     h2 hb) 2)
      have hqcop : 𝓀           (a / xy.1 ^ 2) (b / xy.2 ^ 2) :=
        hcop.coprime_dvd_left (𝔩                  h1sq) |>.coprime_dvd_right (𝔩                  h2sq)
      rw [hdiv_eq, quadRootSet_card_mul h4 hqa hqb hqcop]; push_cast; rfl
  have hG_mul : ∀ {a b : ℕ}, 0 < a → 0 < b → 𝓀           a b → G (a * b) = G a * G b := by
    intro a b ha hb hcop
    dsimp only [G]
    rw [𝔶             ]
    simp_rw [𝒱             ]
    rw [← 𝕜                  ]
    refine (𝓅              (fun (xy : ℕ × ℕ) _ => xy.1 * xy.2) ?_ ?_ ?_ ?_).symm
    · intro xy hxy
      simp only [𝒰                 , 𝒶               ] at hxy ⊢
      exact ⟨mul_dvd_mul hxy.1.1 hxy.2.1, (𝔴           ha hb).ne'⟩
    · intro xy₁ hxy₁ xy₂ hxy₂ heq
      simp only [𝒰                 , 𝒶               ] at hxy₁ hxy₂
      have hc1 : 𝓀           xy₁.1 xy₂.2 := hcop.coprime_dvd_left hxy₁.1.1 |>.coprime_dvd_right hxy₂.2.1
      have hc2 : 𝓀           xy₂.1 xy₁.2 := hcop.coprime_dvd_left hxy₂.1.1 |>.coprime_dvd_right hxy₁.2.1
      have h1 : xy₁.1 = xy₂.1 := 𝔳               
        (hc1.dvd_of_dvd_mul_right ⟨xy₁.2, heq.symm⟩) (hc2.dvd_of_dvd_mul_right ⟨xy₂.2, heq⟩)
      exact Prod.ext h1 (𝓰                         (𝓍                     hxy₁.1.1 ha) (h1 ▸ heq))
    · intro d hd
      simp only [𝒶               ] at hd
      refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, ?_⟩
      · simp only [𝒰                 , 𝒶               ]
        exact ⟨⟨𝒿                 d a, ha.ne'⟩, ⟨𝒿                 d b, hb.ne'⟩⟩
      · have := nat_gcd_mul_of_coprime d a b hcop
        rw [𝖌               hd.1] at this; exact this.symm
    · intro xy _
      rw [𝔃           , legendreSym.mul]
  have hFG_pp : ∀ (q e : ℕ), q.Prime → F (q ^ e) = G (q ^ e) := by
    intro q e hq
    haveI : Fact q.Prime := ⟨hq⟩
    have hG_val : G (q ^ e) = ∑ i ∈ 𝒦            (e + 1), (legendreSym p q) ^ i := by
      simp only [G, Nat.divisors_prime_pow hq, ľ             ]
      refine 𝒩                rfl fun i _ => ?_
      simp only [Function.Embedding.coeFn_mk, Nat.cast_pow, legendreSym_pow]
    have hF_val : F (q ^ e) = ∑ j ∈ 𝒦            (e / 2 + 1), ((quadRootSet p (q ^ (e - 2 * j))).card : ℤ) := by
      simp only [F]
      refine (𝓅              (fun j _ => q ^ j) ?_ ?_ ?_ ?_).symm
      · intro j hj
        simp only [𝒪               , 𝒞                , 𝒶               ] at hj ⊢
        refine ⟨⟨pow_dvd_pow q (by omega), (pow_pos hq.pos e).ne'⟩, ?_⟩
        rw [← pow_mul, mul_comm]; exact pow_dvd_pow q (by omega)
      · intro j₁ _ j₂ _ heq
        exact Nat.pow_right_injective hq.two_le heq
      · intro d hd
        simp only [𝒞                , 𝒶               ] at hd
        obtain ⟨j, _, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd.1.1
        have h2j : 2 * j ≤ e := by
          have hd2 : q ^ (2 * j) ∣ q ^ e := by
            have := hd.2; rw [← pow_mul, mul_comm] at this; exact this
          exact (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hd2
        exact ⟨j, 𝒪.mpr                (by omega), rfl⟩
      · intro j hj
        simp only [𝒪               ] at hj
        have hdiv : q ^ e / (q ^ j) ^ 2 = q ^ (e - 2 * j) := by
          rw [← pow_mul, mul_comm j 2]; exact Nat.pow_div (by omega) hq.pos
        rw [hdiv]
    rw [hF_val, hG_val]
    by_cases hq2 : q = 2
    · subst hq2
      by_cases h8 : p % 8 = 3
      · have hleg2 : legendreSym p ((2 : ℕ) : ℤ) = -1 := by
          have hp2 : p ≠ 2 := by omega
          have hodd : p % 2 = 1 := by omega
          rw [𝕆             , legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]; simp [h8, hodd]
        rw [hleg2, sum_neg_one_pow_range]
        split_ifs with hev
        · rw [𝓘                    (e / 2)]
          · rw [show e - 2 * (e / 2) = 0 by omega, pow_zero, quadRootSet_card_one h4]; simp
          · intro j hj hne
            simp only [𝒪               ] at hj
            rw [quadRootSet_card_two_pow h8 (by omega)]; simp
          · intro h; simp at h
        · refine 𝔤                  fun j hj => ?_
          simp only [𝒪               ] at hj
          rw [quadRootSet_card_two_pow h8 (by omega)]; simp
      · have hp7 : p % 8 = 7 := by omega
        have hleg2 : legendreSym p ((2 : ℕ) : ℤ) = 1 := by
          have hp2 : p ≠ 2 := by omega
          have hodd : p % 2 = 1 := by omega
          rw [𝕆             , legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
          simp [hp7, hodd]
        rw [hleg2]
        have hRHS' : ∑ i ∈ 𝒦            (e + 1), (1 : ℤ) ^ i = (e + 1 : ℤ) := by simp
        rw [hRHS']
        by_cases hev : e % 2 = 0
        · rw [𝕘                   , 𝓒                 𝕃                       ,
            show e - 2 * (e / 2) = 0 by omega, pow_zero, quadRootSet_card_one h4]
          have hrest : ∑ j ∈ 𝒦            (e / 2), ((quadRootSet p (2 ^ (e - 2 * j))).card : ℤ) =
              ∑ _j ∈ 𝒦            (e / 2), (2 : ℤ) := by
            refine 𝒩                rfl fun j hj => ?_
            simp only [𝒪               ] at hj
            rw [quadRootSet_card_two_pow_split hp7 (by omega)]
            norm_num
          rw [hrest, 𝒻               , nsmul_eq_mul, 𝓺                ]
          omega
        · have hrest : ∑ j ∈ 𝒦            (e / 2 + 1), ((quadRootSet p (2 ^ (e - 2 * j))).card : ℤ) =
              ∑ _j ∈ 𝒦            (e / 2 + 1), (2 : ℤ) := by
            refine 𝒩                rfl fun j hj => ?_
            simp only [𝒪               ] at hj
            rw [quadRootSet_card_two_pow_split hp7 (by omega)]
            norm_num
          rw [hrest, 𝒻               , nsmul_eq_mul, 𝓺                ]
          omega
    · by_cases hqp : q = p
      · rcases hqp with rfl
        have hlegp : legendreSym q (q : ℤ) = 0 := by rw [legendreSym.eq_zero_iff]; simp
        rw [hlegp]
        have hRHS' : ∑ i ∈ 𝒦            (e + 1), (0 : ℤ) ^ i = 1 := by
          rw [𝓘                    0]
          · simp
          · intro i _ hi; simp [zero_pow hi]
          · intro h; simp at h
        have hLHS' : ∑ j ∈ 𝒦            (e / 2 + 1), ((quadRootSet q (q ^ (e - 2 * j))).card : ℤ) = 1 := by
          rw [𝓘                    (e / 2)]
          · by_cases hev : e % 2 = 0
            · rw [show e - 2 * (e / 2) = 0 by omega, pow_zero, quadRootSet_card_one h4]; simp
            · rw [show e - 2 * (e / 2) = 1 by omega, pow_one, quadRootSet_card_p hq h4]; simp
          · intro j hj hne
            simp only [𝒪               ] at hj
            rw [quadRootSet_card_p_pow hq h4 (by omega)]; simp
          · intro h; simp at h
        rw [hLHS', hRHS']
      · have hq_ne0 : ((q : ℤ) : ZMod p) ≠ 0 := by
          intro h
          have hd := (𝒬                        q p).mp (by simpa using h)
          rcases hq.eq_one_or_self_of_dvd p hd with h1 | h2
          · exact hp.ne_one h1
          · exact hqp h2.symm
        rcases legendreSym.eq_one_or_neg_one p hq_ne0 with h1 | hm1
        · rw [h1]
          have hRHS' : ∑ i ∈ 𝒦            (e + 1), (1 : ℤ) ^ i = (e + 1 : ℤ) := by simp
          rw [hRHS']
          by_cases hev : e % 2 = 0
          · rw [𝕘                   , 𝓒                 𝕃                       ,
              show e - 2 * (e / 2) = 0 by omega, pow_zero, quadRootSet_card_one h4]
            have hrest : ∑ j ∈ 𝒦            (e / 2), ((quadRootSet p (q ^ (e - 2 * j))).card : ℤ) =
                ∑ _j ∈ 𝒦            (e / 2), (2 : ℤ) := by
              refine 𝒩                rfl fun j hj => ?_
              simp only [𝒪               ] at hj
              rw [quadRootSet_card_odd_prime_pow h4 hq2 hqp (by omega), h1]; norm_num
            rw [hrest, 𝒻               , 𝓺                , nsmul_eq_mul]; omega
          · have hrest : ∑ j ∈ 𝒦            (e / 2 + 1), ((quadRootSet p (q ^ (e - 2 * j))).card : ℤ) =
                ∑ _j ∈ 𝒦            (e / 2 + 1), (2 : ℤ) := by
              refine 𝒩                rfl fun j hj => ?_
              simp only [𝒪               ] at hj
              rw [quadRootSet_card_odd_prime_pow h4 hq2 hqp (by omega), h1]; norm_num
            rw [hrest, 𝒻               , 𝓺                , nsmul_eq_mul]; omega
        · rw [hm1, sum_neg_one_pow_range]
          split_ifs with hev
          · rw [𝓘                    (e / 2)]
            · rw [show e - 2 * (e / 2) = 0 by omega, pow_zero, quadRootSet_card_one h4]; simp
            · intro j hj hne
              simp only [𝒪               ] at hj
              rw [quadRootSet_card_odd_prime_pow h4 hq2 hqp (by omega), hm1]; norm_num
            · intro h; simp at h
          · refine 𝔤                  fun j hj => ?_
            simp only [𝒪               ] at hj
            rw [quadRootSet_card_odd_prime_pow h4 hq2 hqp (by omega), hm1]; norm_num
  clear hLHS
  have hmain : ∀ k : ℕ, 0 < k → F k = G k := by
    intro k
    induction k using 𝔑                       with
    | h k ih =>
      intro hk
      by_cases hk1 : k = 1
      · subst hk1; simpa using hFG_pp 2 0 𝕐            
      · set q := k.minFac
        have hq : q.Prime := Nat.minFac_prime hk1
        set e := k.factorization q
        have he_pos : 0 < e := Nat.Prime.factorization_pos_of_dvd hq hk.ne' (Nat.minFac_dvd k)
        have hqe_dvd : q ^ e ∣ k := Nat.ordProj_dvd k q
        set m := k / q ^ e
        have hkm : k = q ^ e * m := (𝒽                   hqe_dvd).symm
        have hm_pos : 0 < m := 𝔟           (𝒷             hk hqe_dvd) (pow_pos hq.pos e)
        have hcop : 𝓀           (q ^ e) m := by
          refine 𝓀.pow_left           e (hq.coprime_iff_not_dvd.mpr fun hqm => ?_)
          have hqe1 : q ^ (e + 1) ∣ k := by
            obtain ⟨r, hr⟩ := hqm; refine ⟨r, ?_⟩; rw [hkm, hr, pow_succ]; ring
          have hle := (hq.pow_dvd_iff_le_factorization hk.ne').mp hqe1
          omega
        have hm_lt : m < k := by
          have hqe_gt : 1 < q ^ e := one_lt_pow₀ hq.one_lt he_pos.ne'
          nlinarith
        rw [hkm, hF_mul (pow_pos hq.pos e) hm_pos hcop, hG_mul (pow_pos hq.pos e) hm_pos hcop,
          hFG_pp q e hq, ih m hm_lt hm_pos]
  exact hmain n hn

end OMA.A002143Part3

open scoped Real BigOperators
open Filter Topology

namespace OMA.A002143Part4

/-! ### Step 4A: Hyperbola asymptotic for ∑_{n=1}^X R(n) / X → 2 * L(1, χ) -/

lemma floor_div_approx (X d : ℕ) (hd : 0 < d) :
    |(((X / d : ℕ) : ℝ)) - (X : ℝ) / (d : ℝ)| ≤ 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := 𝓑.mpr            hd
  have h1 : (X / d : ℕ) * d ≤ X := 𝕰                   X d
  have h2 : X < ((X / d : ℕ) + 1) * d := by
    have := Nat.lt_div_mul_add (a := X) hd
    linarith
  have h1R : ((X / d : ℕ) : ℝ) * (d : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1
  have h2R : (X : ℝ) < (((X / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast h2
  have hle1 : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := (le_div_iff₀ hd_pos).mpr h1R
  have hlt2 : (X : ℝ) / (d : ℝ) < ((X / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hd_pos).mpr h2R
  rw [abs_le]
  constructor <;> linarith

lemma sum_Icc_sum_divisors_eq (X : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ 𝒜          1 X, ∑ d ∈ n.divisors, f d =
      ∑ d ∈ 𝒜          1 X, f d * ((X / d : ℕ) : ℝ) := by
  calc
    ∑ n ∈ 𝒜          1 X, ∑ d ∈ n.divisors, f d
        = ∑ n ∈ 𝒜          1 X, ∑ d ∈ 𝒜          1 X, if d ∣ n then f d else 0 := by
          refine 𝒩                rfl fun n hn => ?_
          simp only [𝒢             ] at hn
          rw [← 𝓸                ]
          refine 𝒩                ?_ fun _ _ => rfl
          ext d
          simp only [𝒶               , 𝒞                , 𝒢             ]
          constructor
          · rintro ⟨hdn, _⟩
            exact ⟨⟨𝓍                     hdn hn.1, le_trans (𝒷             hn.1 hdn) hn.2⟩, hdn⟩
          · rintro ⟨_, hdn⟩
            exact ⟨hdn, by omega⟩
    _ = ∑ d ∈ 𝒜          1 X, ∑ n ∈ 𝒜          1 X, if d ∣ n then f d else 0 :=
          𝕹              
    _ = ∑ d ∈ 𝒜          1 X, f d * ((X / d : ℕ) : ℝ) := by
          refine 𝒩                rfl fun d hd => ?_
          simp only [𝒢             ] at hd
          rw [← 𝓸                , 𝒻               , nsmul_eq_mul, mul_comm]
          congr 1
          have hcard : (Ŋ             (fun n => d ∣ n) (𝒜          1 X)).card = X / d := by
            have hIcc : (𝒜          1 (X / d)).card = X / d := by rw [Nat.card_Icc, 𝓪                 ]
            rw [← hIcc]
            refine 𝓩               (fun n _ => n / d) ?_ ?_ ?_
            · intro n hn
              simp only [𝒞                , 𝒢             ] at hn ⊢
              exact ⟨𝔟           (𝒷             hn.1.1 hn.2) hd.1, Nat.div_le_div_right hn.1.2⟩
            · intro n₁ hn₁ n₂ hn₂ heq
              simp only [𝒞                ] at hn₁ hn₂
              rw [← 𝒽                   hn₁.2, ← 𝒽                   hn₂.2, heq]
            · intro k hk
              simp only [𝒢             ] at hk
              refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hd.1⟩
              simp only [𝒞                , 𝒢             ]
              exact ⟨⟨by nlinarith [hd.1, hk.1],
                le_trans (Nat.mul_le_mul_left d hk.2) (Nat.mul_div_le X d)⟩, dvd_mul_right d k⟩
          rw [hcard]

lemma tendsto_hyperbola_sum {p : ℕ} [Fact p.Prime]
    (LVal : ℝ)
    (hL : Tendsto (fun N : ℕ => ∑ n ∈ 𝒜          1 N, (legendreSym p n : ℝ) / (n : ℝ)) atTop (𝓝 LVal))
    (habel : ∀ {M N : ℕ} {f : ℕ → ℝ}, M < N →
      (∀ n, M + 1 ≤ n → n ≤ N → 0 ≤ f n) →
      (∀ n, M + 1 ≤ n → n + 1 ≤ N → f (n + 1) ≤ f n) →
      |∑ n ∈ 𝒜          (M + 1) N, (legendreSym p n : ℝ) * f n| ≤ 2 * (p : ℝ) * f (M + 1)) :
    Tendsto (fun X : ℕ =>
      (∑ n ∈ 𝒜          1 X, (2 : ℝ) * ∑ d ∈ n.divisors, (legendreSym p d : ℝ)) / (X : ℝ))
      atTop (𝓝 (2 * LVal)) := by
  have hsqrt_tendsto : Tendsto (fun X : ℕ => 𝕄        X) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    refine ⟨b * b, fun n hn => ?_⟩
    exact Nat.le_sqrt.mpr hn
  have hL_sqrt : Tendsto (fun X : ℕ =>
      ∑ d ∈ 𝒜          1 (𝕄        X), (legendreSym p d : ℝ) / (d : ℝ)) atTop (𝓝 LVal) :=
    hL.comp hsqrt_tendsto
  have hdiff_zero : Tendsto (fun X : ℕ =>
      (∑ d ∈ 𝒜          1 X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) -
      ∑ d ∈ 𝒜          1 (𝕄        X), (legendreSym p d : ℝ) / (d : ℝ)) atTop (𝓝 0) := by
    have hbound : ∀ X : ℕ, 1 ≤ X →
        |(∑ d ∈ 𝒜          1 X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) -
          ∑ d ∈ 𝒜          1 (𝕄        X), (legendreSym p d : ℝ) / (d : ℝ)| ≤
        (2 * (p : ℝ) + 1) / 𝒥         (X : ℝ) := by
      intro X hX
      set M := 𝕄        X
      have hMX : M ≤ X := Nat.sqrt_le_self X
      have hM_le_sqrt : (M : ℝ) ≤ 𝒥         (X : ℝ) := by
        rw [𝖒            (𝓁               M) (𝓁               X), sq]
        exact_mod_cast Nat.sqrt_le X
      have hX_pos : (0 : ℝ) < (X : ℝ) := 𝓑.mpr            hX
      have hsqrt_pos : (0 : ℝ) < 𝒥         (X : ℝ) := 𝓴.mpr             hX_pos
      have hsplit : ∑ d ∈ 𝒜          1 X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) =
          (∑ d ∈ 𝒜          1 M, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)) +
          (∑ d ∈ 𝒜          (M + 1) X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)) := by
        have hunion : 𝒜          1 X = 𝒜          1 M ∪ 𝒜          (M + 1) X := by
          ext d; simp only [𝒢             , 𝓽               ]; omega
        rw [hunion, 𝓼               ]
        rw [𝓐                   ]
        intro d hd1 hd2; simp only [𝒢             ] at hd1 hd2; omega
      have hhead : |∑ d ∈ 𝒜          1 M, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
          (X : ℝ) * ∑ d ∈ 𝒜          1 M, (legendreSym p d : ℝ) / (d : ℝ)| ≤ (M : ℝ) := by
        rw [𝒱             , ← 𝓻                     ]
        calc
          |∑ d ∈ 𝒜          1 M, ((legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
              (X : ℝ) * ((legendreSym p d : ℝ) / (d : ℝ)))|
              ≤ ∑ d ∈ 𝒜          1 M, |(legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
                  (X : ℝ) * ((legendreSym p d : ℝ) / (d : ℝ))| := 𝓖                         _ _
          _ ≤ ∑ _d ∈ 𝒜          1 M, (1 : ℝ) := by
              refine 𝓗                 fun d hd => ?_
              simp only [𝒢             ] at hd
              have hfac : (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
                  (X : ℝ) * ((legendreSym p d : ℝ) / (d : ℝ)) =
                  (legendreSym p d : ℝ) * (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ)) := by ring
              rw [hfac, abs_mul]
              have hleg : |(legendreSym p d : ℝ)| ≤ 1 := by
                by_cases h0 : ((d : ℤ) : ZMod p) = 0
                · rw [(legendreSym.eq_zero_iff p d).mpr h0]; norm_num
                · rcases legendreSym.eq_one_or_neg_one p h0 with h | h <;> rw [h] <;> norm_num
              have hfl := floor_div_approx X d hd.1
              nlinarith [abs_nonneg (legendreSym p d : ℝ), abs_nonneg (((X / d : ℕ) : ℝ) - (X : ℝ) / (d : ℝ))]
          _ = (M : ℝ) := by simp
      have htail : |∑ d ∈ 𝒜          (M + 1) X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)| ≤
          2 * (p : ℝ) * 𝒥         (X : ℝ) := by
        by_cases hlt : M < X
        · have hb := habel hlt (f := fun d => ((X / d : ℕ) : ℝ))
            (fun d _ _ => 𝓁               _)
            (fun d _ _ => Nat.cast_le.mpr (Nat.div_le_div_left (by omega) (by omega)))
          have hdiv_le : ((X / (M + 1) : ℕ) : ℝ) ≤ 𝒥         (X : ℝ) := by
            have hM1 : 𝒥         (X : ℝ) < (M + 1 : ℝ) := by
              rw [Š             (by positivity), sq]
              have := Nat.lt_succ_sqrt X
              exact_mod_cast this
            have hle1 : ((X / (M + 1) : ℕ) : ℝ) ≤ (X : ℝ) / (M + 1 : ℝ) := by
              rw [le_div_iff₀ (by positivity)]
              exact_mod_cast 𝕰                   X (M + 1)
            have hle2 : (X : ℝ) / (M + 1 : ℝ) ≤ 𝒥         (X : ℝ) := by
              rw [div_le_iff₀ (by positivity)]
              calc
                (X : ℝ) = 𝒥         (X : ℝ) * 𝒥         (X : ℝ) := (𝔅                  (𝓁               X)).symm
                _ ≤ 𝒥         (X : ℝ) * (M + 1 : ℝ) := by nlinarith
            exact le_trans hle1 hle2
          have hp_nn : (0 : ℝ) ≤ 2 * (p : ℝ) := by positivity
          exact le_trans hb (mul_le_mul_of_nonneg_left hdiv_le hp_nn)
        · have hempty : 𝒜          (M + 1) X = ∅ := by
            rw [Ŗ                      ]; omega
          rw [hempty, 𝔭               , abs_zero]
          positivity
      have hrew : (∑ d ∈ 𝒜          1 X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ) -
          ∑ d ∈ 𝒜          1 M, (legendreSym p d : ℝ) / (d : ℝ) =
          ((∑ d ∈ 𝒜          1 M, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
            (X : ℝ) * ∑ d ∈ 𝒜          1 M, (legendreSym p d : ℝ) / (d : ℝ)) +
          (∑ d ∈ 𝒜          (M + 1) X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ))) / (X : ℝ) := by
        rw [hsplit]; field_simp [hX_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos hX_pos]
      calc
        |(∑ d ∈ 𝒜          1 M, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
            (X : ℝ) * ∑ d ∈ 𝒜          1 M, (legendreSym p d : ℝ) / (d : ℝ)) +
          (∑ d ∈ 𝒜          (M + 1) X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ))| / (X : ℝ)
            ≤ (|∑ d ∈ 𝒜          1 M, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ) -
                (X : ℝ) * ∑ d ∈ 𝒜          1 M, (legendreSym p d : ℝ) / (d : ℝ)| +
              |∑ d ∈ 𝒜          (M + 1) X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)|) / (X : ℝ) := by
              gcongr; exact abs_add_le _ _
        _ ≤ ((M : ℝ) + 2 * (p : ℝ) * 𝒥         (X : ℝ)) / (X : ℝ) := by gcongr
        _ ≤ (𝒥         (X : ℝ) + 2 * (p : ℝ) * 𝒥         (X : ℝ)) / (X : ℝ) := by gcongr
        _ = (2 * (p : ℝ) + 1) / 𝒥         (X : ℝ) := by
            rw [div_eq_div_iff hX_pos.ne' hsqrt_pos.ne']
            have hXeq : 𝒥         (X : ℝ) * 𝒥         (X : ℝ) = (X : ℝ) :=
              𝔅                  (𝓁               X)
            linear_combination (2 * (p : ℝ) + 1) * hXeq
    have hrhs : Tendsto (fun X : ℕ => (2 * (p : ℝ) + 1) / 𝒥         (X : ℝ)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun X : ℕ => 𝒥         (X : ℝ)) atTop atTop :=
        𝔎.comp                       tendsto_natCast_atTop_atTop
      simpa using (tendsto_const_nhds (x := 2 * (p : ℝ) + 1)).div_atTop hsq
    refine squeeze_zero_norm' (a := fun X : ℕ => (2 * (p : ℝ) + 1) / 𝒥         (X : ℝ)) ?_ hrhs
    filter_upwards [eventually_ge_atTop 1] with X hX
    exact hbound X hX
  have hsum_tendsto : Tendsto (fun X : ℕ =>
      (∑ d ∈ 𝒜          1 X, (legendreSym p d : ℝ) * ((X / d : ℕ) : ℝ)) / (X : ℝ))
      atTop (𝓝 LVal) := by
    have := hdiff_zero.add hL_sqrt
    simpa [sub_add_cancel] using this
  have h2 := hsum_tendsto.const_mul (2 : ℝ)
  refine h2.congr fun X => ?_
  rw [← 𝒱             , sum_Icc_sum_divisors_eq, mul_div_assoc]

/-! ### Step 4B: 1D Riemann sum on ellipses → 2π / √p per reduced form -/

lemma card_int_Icc_real_approx {u v : ℝ} (huv : u ≤ v) :
    |((𝒜          ⌈u⌉ ⌊v⌋).card : ℝ) - (v - u)| ≤ 1 := by
  by_cases hle : ⌈u⌉ ≤ ⌊v⌋
  · have hcard : ((𝒜          ⌈u⌉ ⌊v⌋).card : ℝ) = (⌊v⌋ : ℝ) - (⌈u⌉ : ℝ) + 1 := by
      rw [𝖘           ]
      have hnn : 0 ≤ ⌊v⌋ + 1 - ⌈u⌉ := by omega
      have hz : ((⌊v⌋ + 1 - ⌈u⌉).toNat : ℤ) = ⌊v⌋ + 1 - ⌈u⌉ := 𝓌                   hnn
      have hr : (((⌊v⌋ + 1 - ⌈u⌉).toNat : ℕ) : ℝ) = ((⌊v⌋ + 1 - ⌈u⌉ : ℤ) : ℝ) := by
        exact_mod_cast hz
      rw [hr]; push_cast; ring
    rw [hcard]
    have h1 : (⌊v⌋ : ℝ) ≤ v := 𝖕            v
    have h2 : v - 1 < (⌊v⌋ : ℝ) := by linarith [𝕫                    v]
    have h3 : u ≤ (⌈u⌉ : ℝ) := 𝖛           u
    have h4 : (⌈u⌉ : ℝ) < u + 1 := 𝕵                   u
    rw [abs_le]; constructor <;> linarith
  · have hlt : ⌊v⌋ < ⌈u⌉ := not_le.mp hle
    have hempty : 𝒜          ⌈u⌉ ⌊v⌋ = ∅ := ŕ                         hlt
    rw [hempty, 𝕯                , 𝕒            , zero_sub, abs_neg, abs_of_nonneg (sub_nonneg.mpr huv)]
    have h1 : (⌊v⌋ : ℝ) + 1 ≤ (⌈u⌉ : ℝ) := by exact_mod_cast hlt
    have h2 : v < (⌊v⌋ : ℝ) + 1 := 𝕫                    v
    have h3 : (⌈u⌉ : ℝ) < u + 1 := 𝕵                   u
    linarith

lemma integral_sqrt_one_sub_sq_zero_one :
    ∫ t in (0 : ℝ)..1, 𝒥         (1 - t ^ 2) = π / 4 := by
  have hfull : ∫ t in (-1 : ℝ)..1, 𝒥         (1 - t ^ 2) = π / 2 := integral_sqrt_one_sub_sq
  have hcont : Continuous (fun t : ℝ => 𝒥         (1 - t ^ 2)) :=
    𝕢.comp                    (continuous_const.sub (continuous_pow 2))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := 𝒹                   ) (-1) 0)
    (hcont.intervalIntegrable (μ := 𝒹                   ) 0 1)
  have heven : ∫ t in (-1 : ℝ)..0, 𝒥         (1 - t ^ 2) = ∫ t in (0 : ℝ)..1, 𝒥         (1 - t ^ 2) := by
    have := intervalIntegral.integral_comp_neg (f := fun t : ℝ => 𝒥         (1 - t ^ 2)) (a := 0) (b := 1)
    simpa [neg_sq] using this.symm
  linarith

lemma riemann_sqrt_one_sub_sq_approx {R : ℝ} (hR : 1 ≤ R) :
    |(1 / R) * ∑ y ∈ 𝒜          (-(⌊R⌋₊ : ℤ)) (⌊R⌋₊ : ℤ),
        𝒥         (1 - ((y : ℝ) / R) ^ 2) - π / 2| ≤ 1 / R := by
  set Y : ℕ := ⌊R⌋₊
  set g : ℝ → ℝ := fun t => 𝒥         (1 - t ^ 2)
  have hR_pos : 0 < R := by linarith
  have hcont : Continuous g := 𝕢.comp                    (continuous_const.sub (continuous_pow 2))
  have hg_anti : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → g t ≤ g s := by
    intro s t hs hst
    apply 𝕷                
    nlinarith
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := fun t => 𝔱                _
  have hg_zero : ∀ t : ℝ, 1 ≤ t → g t = 0 := fun t ht =>
    Real.sqrt_eq_zero_of_nonpos (by nlinarith)
  have hY_le : (Y : ℝ) ≤ R := 𝕙            hR_pos.le
  have hR_lt : R < (Y + 1 : ℝ) := Nat.lt_floor_add_one R
  -- Step 1: Lower bound π / 4 ≤ (1 / R) * ∑_{k=0}^Y g(k / R)
  have hlower : π / 4 ≤ (1 / R) * ∑ k ∈ 𝒦            (Y + 1), g ((k : ℝ) / R) := by
    have hstep : ∀ k ∈ 𝒦            (Y + 1),
        ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t ≤ (1 / R) * g ((k : ℝ) / R) := by
      intro k _
      have hab : (k : ℝ) / R ≤ ((k + 1 : ℕ) : ℝ) / R := by
        apply div_le_div_of_nonneg_right _ hR_pos.le; push_cast; linarith
      have hbd : ∀ t ∈ Set.Icc ((k : ℝ) / R) (((k + 1 : ℕ) : ℝ) / R), g t ≤ g ((k : ℝ) / R) := by
        intro t ht
        exact hg_anti (div_nonneg (𝓁               k) hR_pos.le) ht.1
      calc
        ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t
            ≤ ∫ _t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g ((k : ℝ) / R) := by
              refine intervalIntegral.integral_mono_on hab
                (hcont.intervalIntegrable _ _) intervalIntegrable_const hbd
        _ = (((k + 1 : ℕ) : ℝ) / R - (k : ℝ) / R) * g ((k : ℝ) / R) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
        _ = (1 / R) * g ((k : ℝ) / R) := by push_cast; ring
    have hsum_int : ∑ k ∈ 𝒦            (Y + 1),
        ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t =
        ∫ t in (0 : ℝ)..(((Y + 1 : ℕ) : ℝ) / R), g t := by
      have htel := intervalIntegral.sum_integral_adjacent_intervals
        (f := g) (μ := 𝒹                   ) (a := fun k : ℕ => (k : ℝ) / R) (n := Y + 1)
        (fun k _ => hcont.intervalIntegrable (μ := 𝒹                   ) _ _)
      simpa using htel
    have hge_int : π / 4 ≤ ∫ t in (0 : ℝ)..(((Y + 1 : ℕ) : ℝ) / R), g t := by
      rw [← integral_sqrt_one_sub_sq_zero_one]
      have h1le : (1 : ℝ) ≤ ((Y + 1 : ℕ) : ℝ) / R := by
        rw [one_le_div hR_pos]; exact_mod_cast hR_lt.le
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := 𝒹                   ) 0 1)
        (hcont.intervalIntegrable (μ := 𝒹                   ) 1 (((Y + 1 : ℕ) : ℝ) / R))
      have htail_nn : 0 ≤ ∫ t in (1 : ℝ)..(((Y + 1 : ℕ) : ℝ) / R), g t :=
        intervalIntegral.integral_nonneg h1le fun t _ => hg_nn t
      linarith
    calc
      π / 4 ≤ ∫ t in (0 : ℝ)..(((Y + 1 : ℕ) : ℝ) / R), g t := hge_int
      _ = ∑ k ∈ 𝒦            (Y + 1), ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t :=
          hsum_int.symm
      _ ≤ ∑ k ∈ 𝒦            (Y + 1), (1 / R) * g ((k : ℝ) / R) := 𝓗                 hstep
      _ = (1 / R) * ∑ k ∈ 𝒦            (Y + 1), g ((k : ℝ) / R) := (𝒱              _ _ _).symm
  -- Step 2: Upper bound (1 / R) * ∑_{k=0}^Y g(k / R) ≤ π / 4 + 1 / R
  have hupper : (1 / R) * ∑ k ∈ 𝒦            (Y + 1), g ((k : ℝ) / R) ≤ π / 4 + 1 / R := by
    have hsplit0 : ∑ k ∈ 𝒦            (Y + 1), g ((k : ℝ) / R) =
        g 0 + ∑ k ∈ 𝒦            Y, g (((k + 1 : ℕ) : ℝ) / R) := by
      rw [𝕏                     ]; simp [add_comm]
    have hg0 : g 0 = 1 := by simp [g]
    have hstep : ∀ k ∈ 𝒦            Y,
        (1 / R) * g (((k + 1 : ℕ) : ℝ) / R) ≤
        ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t := by
      intro k _
      have hab : (k : ℝ) / R ≤ ((k + 1 : ℕ) : ℝ) / R := by
        apply div_le_div_of_nonneg_right _ hR_pos.le; push_cast; linarith
      have hbd : ∀ t ∈ Set.Icc ((k : ℝ) / R) (((k + 1 : ℕ) : ℝ) / R),
          g (((k + 1 : ℕ) : ℝ) / R) ≤ g t := by
        intro t ht
        exact hg_anti (le_trans (div_nonneg (𝓁               k) hR_pos.le) ht.1) ht.2
      calc
        (1 / R) * g (((k + 1 : ℕ) : ℝ) / R)
            = (((k + 1 : ℕ) : ℝ) / R - (k : ℝ) / R) * g (((k + 1 : ℕ) : ℝ) / R) := by
              push_cast; ring
        _ = ∫ _t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g (((k + 1 : ℕ) : ℝ) / R) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
        _ ≤ ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t :=
              intervalIntegral.integral_mono_on hab intervalIntegrable_const
                (hcont.intervalIntegrable _ _) hbd
    have hsum_int : ∑ k ∈ 𝒦            Y,
        ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t =
        ∫ t in (0 : ℝ)..((Y : ℝ) / R), g t := by
      have htel := intervalIntegral.sum_integral_adjacent_intervals
        (f := g) (μ := 𝒹                   ) (a := fun k : ℕ => (k : ℝ) / R) (n := Y)
        (fun k _ => hcont.intervalIntegrable (μ := 𝒹                   ) _ _)
      simpa using htel
    have hle_int : ∫ t in (0 : ℝ)..((Y : ℝ) / R), g t ≤ π / 4 := by
      rw [← integral_sqrt_one_sub_sq_zero_one]
      have hY1 : (Y : ℝ) / R ≤ 1 := (div_le_one hR_pos).mpr hY_le
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := 𝒹                   ) 0 ((Y : ℝ) / R))
        (hcont.intervalIntegrable (μ := 𝒹                   ) ((Y : ℝ) / R) 1)
      have htail_nn : 0 ≤ ∫ t in ((Y : ℝ) / R)..1, g t :=
        intervalIntegral.integral_nonneg hY1 fun t _ => hg_nn t
      linarith
    have hsum_le : (1 / R) * ∑ k ∈ 𝒦            Y, g (((k + 1 : ℕ) : ℝ) / R) ≤ π / 4 := by
      calc
        (1 / R) * ∑ k ∈ 𝒦            Y, g (((k + 1 : ℕ) : ℝ) / R)
            = ∑ k ∈ 𝒦            Y, (1 / R) * g (((k + 1 : ℕ) : ℝ) / R) := 𝒱              _ _ _
        _ ≤ ∑ k ∈ 𝒦            Y, ∫ t in ((k : ℝ) / R)..(((k + 1 : ℕ) : ℝ) / R), g t :=
            𝓗                 hstep
        _ = ∫ t in (0 : ℝ)..((Y : ℝ) / R), g t := hsum_int
        _ ≤ π / 4 := hle_int
    rw [hsplit0, hg0, mul_add, mul_one]
    linarith
  -- Step 3: Pair negative and positive y
  have hsym : ∑ y ∈ 𝒜          (-(Y : ℤ)) (Y : ℤ), g ((y : ℝ) / R) =
      2 * (∑ k ∈ 𝒦            (Y + 1), g ((k : ℝ) / R)) - 1 := by
    have hunion : 𝒜          (-(Y : ℤ)) (Y : ℤ) =
        𝒜          (-(Y : ℤ)) (-1) ∪ 𝒜          (0 : ℤ) (Y : ℤ) := by
      ext y; simp only [𝒢             , 𝓽               ]; omega
    have hdisj : Disjoint (𝒜          (-(Y : ℤ)) (-1)) (𝒜          (0 : ℤ) (Y : ℤ)) := by
      rw [𝓐                   ]; intro y h1 h2; simp only [𝒢             ] at h1 h2; omega
    rw [hunion, 𝓼                hdisj]
    have hpos : ∑ y ∈ 𝒜          (0 : ℤ) (Y : ℤ), g ((y : ℝ) / R) =
        ∑ k ∈ 𝒦            (Y + 1), g ((k : ℝ) / R) := by
      refine 𝓅              (fun y _ => y.toNat) ?_ ?_ ?_ ?_
      · intro y hy; simp only [𝒢             , 𝒪               ] at hy ⊢; omega
      · intro y₁ hy₁ y₂ hy₂ heq; simp only [𝒢             ] at hy₁ hy₂; omega
      · intro k hk; simp only [𝒪               ] at hk
        refine ⟨(k : ℤ), 𝒢.mpr              ⟨by omega, by omega⟩, by simp⟩
      · intro y hy; simp only [𝒢             ] at hy
        have : ((y.toNat : ℕ) : ℝ) = (y : ℝ) := by exact_mod_cast 𝓌                   hy.1
        rw [this]
    have hneg : ∑ y ∈ 𝒜          (-(Y : ℤ)) (-1), g ((y : ℝ) / R) =
        ∑ k ∈ 𝒦            (Y + 1), g ((k : ℝ) / R) - 1 := by
      have h0 : ∑ k ∈ 𝒦            (Y + 1), g ((k : ℝ) / R) =
          1 + ∑ k ∈ 𝒜          1 Y, g ((k : ℝ) / R) := by
        rw [𝕏                     ]
        have hg0 : g ((0 : ℕ) / R) = 1 := by simp [g]
        rw [hg0, add_comm]
        congr 1
        refine 𝓅              (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [𝒪               , 𝒢             ] at hk ⊢; omega
        · intro k₁ _ k₂ _ h; omega
        · intro k hk; simp only [𝒢             , 𝒪               ] at hk ⊢
          exact ⟨k - 1, by omega, by omega⟩
        · intro k _; rfl
      rw [h0, add_sub_cancel_left]
      refine 𝓅              (fun y _ => (-y).toNat) ?_ ?_ ?_ ?_
      · intro y hy; simp only [𝒢             ] at hy ⊢; omega
      · intro y₁ hy₁ y₂ hy₂ heq; simp only [𝒢             ] at hy₁ hy₂; omega
      · intro k hk; simp only [𝒢             ] at hk
        refine ⟨-(k : ℤ), 𝒢.mpr              ⟨by omega, by omega⟩, by simp⟩
      · intro y hy; simp only [𝒢             ] at hy
        have : (((-y).toNat : ℕ) : ℝ) = -(y : ℝ) := by exact_mod_cast 𝓌                   (by omega)
        rw [this, neg_div]
        simp only [g, neg_sq]
    rw [hpos, hneg]; ring
  rw [hsym, mul_sub, mul_one, ← mul_assoc, mul_comm (1 / R) 2, mul_assoc]
  rw [abs_le]; constructor <;> linarith

/-- Boxed ellipse set of lattice points `(x, y)` with `a*x^2 + b*x*y + c*y^2 ≤ X`. -/
noncomputable def ellipseBox (a b c : ℤ) (X : ℕ) : Finset (ℤ × ℤ) :=
  (𝒜          (-2 * (X : ℤ)) (2 * (X : ℤ)) ×ˢ 𝒜          (-2 * (X : ℤ)) (2 * (X : ℤ))).filter
    (fun xy : ℤ × ℤ => a * xy.1 ^ 2 + b * xy.1 * xy.2 + c * xy.2 ^ 2 ≤ (X : ℤ))

lemma ellipseBox_card_fiber_eq {p : ℕ} {a b c : ℤ} {X : ℕ}
    (hp : 0 < p) (ha : 0 < a) (hdisc : b ^ 2 - 4 * a * c = -(p : ℤ))
    (hba : |b| ≤ a) (hac : a ≤ c) (hXp : p ≤ X) :
    (ellipseBox a b c X).card =
      ∑ y ∈ 𝒜          (-(⌊𝒥         (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))⌋₊ : ℤ))
        (⌊𝒥         (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))⌋₊ : ℤ),
        (𝒜         
          ⌈(-(b : ℝ) * (y : ℝ) - 𝒥         (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)) / (2 * (a : ℝ))⌉
          ⌊(-(b : ℝ) * (y : ℝ) + 𝒥         (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)) / (2 * (a : ℝ))⌋).card := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := 𝓑.mpr            hp
  have ha_pos : (0 : ℝ) < (a : ℝ) := 𝕚.mpr            ha
  have hX1 : 1 ≤ X := le_trans hp hXp
  have h4a_le_p : (a : ℤ) ≤ (p : ℤ) := by
    have hb2 : b ^ 2 ≤ a ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos ha])
    nlinarith
  set R : ℝ := 𝒥         (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))
  have hR_pos : 0 < R := 𝓴.mpr             (by positivity)
  have hR_sq : R ^ 2 = 4 * (a : ℝ) * (X : ℝ) / (p : ℝ) := 𝔒            (by positivity)
  set Y : ℕ := ⌊R⌋₊
  have hY_le : (Y : ℝ) ≤ R := 𝕙            hR_pos.le
  have hmaps : ∀ xy ∈ ellipseBox a b c X, xy.2 ∈ 𝒜          (-(Y : ℤ)) (Y : ℤ) := by
    intro xy hxy
    simp only [ellipseBox, 𝒞                ] at hxy
    have hcs : (2 * a * xy.1 + b * xy.2) ^ 2 + (p : ℤ) * xy.2 ^ 2 ≤ 4 * a * (X : ℤ) := by
      nlinarith [hxy.2, hdisc]
    have hpy : (p : ℝ) * (xy.2 : ℝ) ^ 2 ≤ 4 * (a : ℝ) * (X : ℝ) := by
      have h1 : (p : ℤ) * xy.2 ^ 2 ≤ 4 * a * (X : ℤ) := by nlinarith [sq_nonneg (2 * a * xy.1 + b * xy.2)]
      exact_mod_cast h1
    have hy_sq : (xy.2 : ℝ) ^ 2 ≤ R ^ 2 := by rw [hR_sq, le_div_iff₀ hp_pos]; linarith
    have hy_abs : |(xy.2 : ℝ)| ≤ R := by
      rw [← ş                  , ← 𝖑            hR_pos.le]; exact 𝕷                 hy_sq
    have hy_nat : xy.2.natAbs ≤ Y := by
      refine Nat.le_floor ?_
      have : (xy.2.natAbs : ℝ) = |(xy.2 : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      linarith
    simp only [𝒢             ]; omega
  rw [𝓈                                 hmaps]
  refine 𝒩                rfl fun y hy => ?_
  simp only [𝒢             ] at hy
  have hy_abs : |(y : ℝ)| ≤ R := by
    have : |(y : ℝ)| ≤ (Y : ℝ) := abs_le.mpr ⟨by exact_mod_cast hy.1, by exact_mod_cast hy.2⟩
    linarith
  have hdisc_nn : 0 ≤ 4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2 := by
    have hsq : (y : ℝ) ^ 2 ≤ R ^ 2 := by nlinarith [abs_le.mp hy_abs]
    rw [hR_sq, le_div_iff₀ hp_pos] at hsq; linarith
  set D := 𝒥         (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)
  set u := (-(b : ℝ) * (y : ℝ) - D) / (2 * (a : ℝ))
  set v := (-(b : ℝ) * (y : ℝ) + D) / (2 * (a : ℝ))
  refine 𝓩               (fun xy _ => xy.1) ?_ ?_ ?_
  · intro xy hxy
    simp only [𝒞                , ellipseBox] at hxy
    rcases hxy with ⟨⟨_, hev⟩, rfl⟩
    have hcs : (2 * (a : ℝ) * (xy.1 : ℝ) + (b : ℝ) * (xy.2 : ℝ)) ^ 2 ≤ D ^ 2 := by
      rw [𝔒            hdisc_nn]
      have hz : (2 * a * xy.1 + b * xy.2) ^ 2 + (p : ℤ) * xy.2 ^ 2 ≤ 4 * a * (X : ℤ) := by
        nlinarith [hev, hdisc]
      have hr : (2 * (a : ℝ) * (xy.1 : ℝ) + (b : ℝ) * (xy.2 : ℝ)) ^ 2 +
          (p : ℝ) * (xy.2 : ℝ) ^ 2 ≤ 4 * (a : ℝ) * (X : ℝ) := by exact_mod_cast hz
      linarith
    have habs : |2 * (a : ℝ) * (xy.1 : ℝ) + (b : ℝ) * (xy.2 : ℝ)| ≤ D :=
      abs_le_of_sq_le_sq hcs (𝔱                _)
    have hbounds := abs_le.mp habs
    have hu : u ≤ (xy.1 : ℝ) := by rw [div_le_iff₀ (by linarith)]; linarith
    have hv : (xy.1 : ℝ) ≤ v := by rw [le_div_iff₀ (by linarith)]; linarith
    exact 𝒢.mpr              ⟨Int.ceil_le.mpr hu, Int.le_floor.mpr hv⟩
  · intro xy₁ hxy₁ xy₂ hxy₂ heq
    simp only [𝒞                ] at hxy₁ hxy₂
    exact Prod.ext heq (hxy₁.2.trans hxy₂.2.symm)
  · intro x hx
    simp only [𝒢             ] at hx
    have hu : u ≤ (x : ℝ) := le_trans (𝖛           u) (𝖜.mpr           hx.1)
    have hv : (x : ℝ) ≤ v := le_trans (𝖜.mpr           hx.2) (𝖕            v)
    have hlin1 : -D ≤ 2 * (a : ℝ) * (x : ℝ) + (b : ℝ) * (y : ℝ) := by
      have := (div_le_iff₀ (by linarith : (0 : ℝ) < 2 * (a : ℝ))).mp hu; linarith
    have hlin2 : 2 * (a : ℝ) * (x : ℝ) + (b : ℝ) * (y : ℝ) ≤ D := by
      have := (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * (a : ℝ))).mp hv; linarith
    have hcsR : (2 * (a : ℝ) * (x : ℝ) + (b : ℝ) * (y : ℝ)) ^ 2 + (p : ℝ) * (y : ℝ) ^ 2 ≤
        4 * (a : ℝ) * (X : ℝ) := by
      have hsq : (2 * (a : ℝ) * (x : ℝ) + (b : ℝ) * (y : ℝ)) ^ 2 ≤ D ^ 2 := by
        nlinarith only [hlin1, hlin2]
      rw [𝔒            hdisc_nn] at hsq; linarith
    have hcsZ : (2 * a * x + b * y) ^ 2 + (p : ℤ) * y ^ 2 ≤ 4 * a * (X : ℤ) := by exact_mod_cast hcsR
    have hev : a * x ^ 2 + b * x * y + c * y ^ 2 ≤ (X : ℤ) := by
      nlinarith only [hcsZ, hdisc, ha]
    have hX1Z : (1 : ℤ) ≤ (X : ℤ) := by exact_mod_cast hX1
    have hpZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
    have hy_box : -2 * (X : ℤ) ≤ y ∧ y ≤ 2 * (X : ℤ) := by
      have hy2 : y ^ 2 ≤ 4 * (X : ℤ) := by
        have h1 : (p : ℤ) * y ^ 2 ≤ 4 * a * (X : ℤ) := by
          nlinarith only [hcsZ, sq_nonneg (2 * a * x + b * y)]
        nlinarith only [h1, h4a_le_p, hpZ, hX1Z]
      have h4X : 4 * (X : ℤ) ≤ (2 * (X : ℤ)) ^ 2 := by nlinarith only [hX1Z]
      exact abs_le.mp (abs_le_of_sq_le_sq (le_trans hy2 h4X) (by omega))
    have hx_box : -2 * (X : ℤ) ≤ x ∧ x ≤ 2 * (X : ℤ) := by
      have haX : (1 : ℤ) ≤ a * (X : ℤ) := by nlinarith only [ha, hX1Z]
      have hlinZ : (2 * a * x + b * y) ^ 2 ≤ (2 * a * (X : ℤ)) ^ 2 := by
        have h1 : (2 * a * x + b * y) ^ 2 ≤ 4 * a * (X : ℤ) := by
          nlinarith only [hcsZ, hpZ, sq_nonneg y]
        have h2 : 4 * a * (X : ℤ) ≤ (2 * a * (X : ℤ)) ^ 2 := by nlinarith only [haX]
        exact le_trans h1 h2
      have hlin_abs : |2 * a * x + b * y| ≤ 2 * a * (X : ℤ) :=
        abs_le_of_sq_le_sq hlinZ (by nlinarith only [ha, hX1Z])
      have hlin_b := abs_le.mp hlin_abs
      have hby : |b * y| ≤ 2 * a * (X : ℤ) := by
        rw [abs_mul]
        have hyabs : |y| ≤ 2 * (X : ℤ) := abs_le.mpr hy_box
        have hmul := mul_le_mul hba hyabs (abs_nonneg y) (by omega)
        linarith
      have hby_b := abs_le.mp hby
      have h2ax_lo : -(4 * a * (X : ℤ)) ≤ 2 * a * x := by linarith
      have h2ax_hi : 2 * a * x ≤ 4 * a * (X : ℤ) := by linarith
      exact ⟨by nlinarith only [ha, h2ax_lo], by nlinarith only [ha, h2ax_hi]⟩
    refine ⟨(x, y), ?_, rfl⟩
    simp only [𝒞                , ellipseBox, 𝒰                 , 𝒢             ]
    exact ⟨⟨⟨hx_box, hy_box⟩, hev⟩, trivial⟩

lemma ellipseBox_card_approx {p : ℕ} {a b c : ℤ} {X : ℕ}
    (hp : 0 < p) (ha : 0 < a) (hdisc : b ^ 2 - 4 * a * c = -(p : ℤ))
    (hba : |b| ≤ a) (hac : a ≤ c) (hXp : p ≤ X) :
    |(((ellipseBox a b c X).card - 1 : ℕ) : ℝ) / (X : ℝ) - 2 * π / 𝒥         (p : ℝ)| ≤
      (2 * 𝒥         (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)) + 2) / (X : ℝ) +
        4 / (𝒥         (p : ℝ) * 𝒥         (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := 𝓑.mpr            hp
  have ha_pos : (0 : ℝ) < (a : ℝ) := 𝕚.mpr            ha
  have hsqrt_p : 0 < 𝒥         (p : ℝ) := 𝓴.mpr             hp_pos
  have hX1 : 1 ≤ X := le_trans hp hXp
  have hX_pos : (0 : ℝ) < (X : ℝ) := 𝓑.mpr            hX1
  have hE_pos : 1 ≤ (ellipseBox a b c X).card := by
    apply ŏ.mpr              
    refine ⟨(0, 0), ?_⟩
    simp only [ellipseBox, 𝒞                , 𝒰                 , 𝒢             ]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by simp⟩
  set R : ℝ := 𝒥         (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))
  have hR_ge1 : 1 ≤ R := by
    rw [𝖒            (by norm_num) (by positivity), le_div_iff₀ hp_pos]
    have h1a : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hpX : (p : ℝ) ≤ (X : ℝ) := by exact_mod_cast hXp
    nlinarith
  have hR_pos : 0 < R := by linarith
  have hR_sq : R ^ 2 = 4 * (a : ℝ) * (X : ℝ) / (p : ℝ) := 𝔒            (by positivity)
  set Y : ℕ := ⌊R⌋₊
  have hY_le : (Y : ℝ) ≤ R := 𝕙            hR_pos.le
  have h4aX : 4 * (a : ℝ) * (X : ℝ) = (p : ℝ) * R ^ 2 := by rw [hR_sq]; field_simp [hp_pos.ne']
  have hE_card := ellipseBox_card_fiber_eq hp ha hdisc hba hac hXp
  set S : ℝ := (1 / R) * ∑ y ∈ 𝒜          (-(Y : ℤ)) (Y : ℤ), 𝒥         (1 - ((y : ℝ) / R) ^ 2)
  have hfiber_approx : |((ellipseBox a b c X).card : ℝ) -
      (4 * (X : ℝ) / 𝒥         (p : ℝ)) * S| ≤ 2 * (Y : ℝ) + 1 := by
    rw [hE_card, 𝔖           ]
    simp only [S]
    rw [𝒱             , 𝒱             , ← 𝓻                     ]
    refine le_trans (𝓖                         _ _) ?_
    have hle_sum : ∑ y ∈ 𝒜          (-(Y : ℤ)) (Y : ℤ),
        |((𝒜         
            ⌈(-(b : ℝ) * (y : ℝ) - 𝒥         (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)) / (2 * (a : ℝ))⌉
            ⌊(-(b : ℝ) * (y : ℝ) + 𝒥         (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)) / (2 * (a : ℝ))⌋).card : ℝ) -
          (4 * (X : ℝ) / 𝒥         (p : ℝ)) * ((1 / R) * 𝒥         (1 - ((y : ℝ) / R) ^ 2))| ≤
        ∑ _y ∈ 𝒜          (-(Y : ℤ)) (Y : ℤ), (1 : ℝ) := by
      refine 𝓗                 fun y _ => ?_
      set D := 𝒥         (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)
      set u := (-(b : ℝ) * (y : ℝ) - D) / (2 * (a : ℝ))
      set v := (-(b : ℝ) * (y : ℝ) + D) / (2 * (a : ℝ))
      have huv : u ≤ v := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith [𝔱                (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2)]
      have hD_eq : D = 𝒥         (p : ℝ) * R * 𝒥         (1 - ((y : ℝ) / R) ^ 2) := by
        have hrad : 4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2 =
            ((p : ℝ) * R ^ 2) * (1 - ((y : ℝ) / R) ^ 2) := by
          rw [h4aX]; field_simp [hR_pos.ne']
        change 𝒥         (4 * (a : ℝ) * (X : ℝ) - (p : ℝ) * (y : ℝ) ^ 2) = _
        rw [hrad, 𝕌             (by positivity), 𝕌             hp_pos.le, 𝖑            hR_pos.le]
      have hvu : v - u = (4 * (X : ℝ) / 𝒥         (p : ℝ)) * ((1 / R) * 𝒥         (1 - ((y : ℝ) / R) ^ 2)) := by
        have hvu1 : v - u = D / (a : ℝ) := by simp only [u, v]; field_simp [ha_pos.ne']; ring
        rw [hvu1, hD_eq]
        have hp_eq : 𝒥         (p : ℝ) * 𝒥         (p : ℝ) = (p : ℝ) := 𝔅                  hp_pos.le
        rw [div_eq_iff ha_pos.ne']
        have h1 : (4 * (X : ℝ) / 𝒥         (p : ℝ)) * ((1 / R) * 𝒥         (1 - ((y : ℝ) / R) ^ 2)) * (a : ℝ) =
            (4 * (a : ℝ) * (X : ℝ)) / (𝒥         (p : ℝ) * R) * 𝒥         (1 - ((y : ℝ) / R) ^ 2) := by ring
        rw [h1, h4aX]
        congr 1
        rw [eq_div_iff (mul_ne_zero hsqrt_p.ne' hR_pos.ne')]
        linear_combination R ^ 2 * hp_eq
      rw [← hvu]
      exact card_int_Icc_real_approx huv
    refine le_trans hle_sum ?_
    rw [𝒻               , nsmul_eq_mul, mul_one, 𝖘           ]
    have hnn : 0 ≤ (Y : ℤ) + 1 - (-(Y : ℤ)) := by omega
    have hz : (((Y : ℤ) + 1 - (-(Y : ℤ))).toNat : ℤ) = (Y : ℤ) + 1 - (-(Y : ℤ)) :=
      𝓌                   hnn
    have hr : ((((Y : ℤ) + 1 - (-(Y : ℤ))).toNat : ℕ) : ℝ) = (((Y : ℤ) + 1 - (-(Y : ℤ)) : ℤ) : ℝ) := by
      exact_mod_cast hz
    rw [hr]; push_cast; ring_nf; rfl
  have hriem := riemann_sqrt_one_sub_sq_approx hR_ge1
  have hcast_sub : (((ellipseBox a b c X).card - 1 : ℕ) : ℝ) = ((ellipseBox a b c X).card : ℝ) - 1 := by
    rw [𝔗            hE_pos, 𝔮           ]
  rw [hcast_sub]
  have hrew : (((ellipseBox a b c X).card : ℝ) - 1) / (X : ℝ) - 2 * π / 𝒥         (p : ℝ) =
      ((((ellipseBox a b c X).card : ℝ) - (4 * (X : ℝ) / 𝒥         (p : ℝ)) * S) - 1) / (X : ℝ) +
        (4 / 𝒥         (p : ℝ)) * (S - π / 2) := by
    field_simp [hX_pos.ne', hsqrt_p.ne']; ring
  rw [hrew]
  have h4p : 0 < 4 / 𝒥         (p : ℝ) := by positivity
  calc
    |((((ellipseBox a b c X).card : ℝ) - (4 * (X : ℝ) / 𝒥         (p : ℝ)) * S) - 1) / (X : ℝ) +
        (4 / 𝒥         (p : ℝ)) * (S - π / 2)|
        ≤ |((((ellipseBox a b c X).card : ℝ) - (4 * (X : ℝ) / 𝒥         (p : ℝ)) * S) - 1) / (X : ℝ)| +
            |(4 / 𝒥         (p : ℝ)) * (S - π / 2)| := abs_add_le _ _
    _ = |(((ellipseBox a b c X).card : ℝ) - (4 * (X : ℝ) / 𝒥         (p : ℝ)) * S) - 1| / (X : ℝ) +
            (4 / 𝒥         (p : ℝ)) * |S - π / 2| := by
          rw [abs_div, abs_of_pos hX_pos, abs_mul, abs_of_pos h4p]
    _ ≤ (|((ellipseBox a b c X).card : ℝ) - (4 * (X : ℝ) / 𝒥         (p : ℝ)) * S| + 1) / (X : ℝ) +
            (4 / 𝒥         (p : ℝ)) * (1 / R) := by
          gcongr
          · simpa only [abs_one] using
              abs_sub (((ellipseBox a b c X).card : ℝ) - (4 * (X : ℝ) / 𝒥         (p : ℝ)) * S) 1
    _ ≤ (2 * (Y : ℝ) + 1 + 1) / (X : ℝ) + (4 / 𝒥         (p : ℝ)) * (1 / R) := by gcongr
    _ ≤ (2 * R + 2) / (X : ℝ) + 4 / (𝒥         (p : ℝ) * R) := by
          have h1 : (4 / 𝒥         (p : ℝ)) * (1 / R) = 4 / (𝒥         (p : ℝ) * R) := by ring
          have h2 : 2 * (Y : ℝ) + 1 + 1 ≤ 2 * R + 2 := by linarith
          rw [h1]; gcongr

/-- Lattice point count in the ellipse `a*x^2 + b*x*y + c*y^2 ≤ X` divided by `X` tends to `2π / √p`. -/
lemma tendsto_ellipse_card_div {p : ℕ} {a b c : ℤ}
    (hp : 0 < p) (ha : 0 < a) (hdisc : b ^ 2 - 4 * a * c = -(p : ℤ))
    (hba : |b| ≤ a) (hac : a ≤ c) :
    Tendsto (fun X : ℕ => (((ellipseBox a b c X).card - 1 : ℕ) : ℝ) / (X : ℝ))
      atTop (𝓝 (2 * π / 𝒥         (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := 𝓑.mpr            hp
  have ha_pos : (0 : ℝ) < (a : ℝ) := 𝕚.mpr            ha
  have hsqrt_p : 0 < 𝒥         (p : ℝ) := 𝓴.mpr             hp_pos
  have hR_tendsto : Tendsto (fun X : ℕ => 𝒥         (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))) atTop atTop := by
    have hlin : Tendsto (fun X : ℕ => (4 * (a : ℝ) / (p : ℝ)) * (X : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop
    have hlin' : Tendsto (fun X : ℕ => 4 * (a : ℝ) * (X : ℝ) / (p : ℝ)) atTop atTop :=
      hlin.congr fun X => by ring
    exact 𝔎.comp                       hlin'
  have ht1 : Tendsto (fun X : ℕ =>
      (2 * 𝒥         (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)) + 2) / (X : ℝ)) atTop (𝓝 0) := by
    have hsqrt_X : Tendsto (fun X : ℕ => 𝒥         (X : ℝ)) atTop atTop :=
      𝔎.comp                       tendsto_natCast_atTop_atTop
    have ha1 : Tendsto (fun X : ℕ => (2 * 𝒥         (4 * (a : ℝ) / (p : ℝ))) / 𝒥         (X : ℝ))
        atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := 2 * 𝒥         (4 * (a : ℝ) / (p : ℝ)))).div_atTop hsqrt_X
    have ha2 : Tendsto (fun X : ℕ => (2 : ℝ) / (X : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    have hsum := ha1.add ha2
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    have hX_pos : (0 : ℝ) < (X : ℝ) := 𝓑.mpr            hX
    have hsqrt_X_pos : 0 < 𝒥         (X : ℝ) := 𝓴.mpr             hX_pos
    have hmul : 𝒥         (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)) =
        𝒥         (4 * (a : ℝ) / (p : ℝ)) * 𝒥         (X : ℝ) := by
      rw [show 4 * (a : ℝ) * (X : ℝ) / (p : ℝ) = (4 * (a : ℝ) / (p : ℝ)) * (X : ℝ) by ring,
        𝕌             (by positivity)]
    rw [hmul, add_div]
    congr 1
    rw [div_eq_div_iff hsqrt_X_pos.ne' hX_pos.ne']
    have hsqX : 𝒥         (X : ℝ) * 𝒥         (X : ℝ) = (X : ℝ) := 𝔅                  hX_pos.le
    linear_combination (2 * 𝒥         (4 * (a : ℝ) / (p : ℝ))) * hsqX.symm
  have ht2 : Tendsto (fun X : ℕ =>
      4 / (𝒥         (p : ℝ) * 𝒥         (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)))) atTop (𝓝 0) := by
    have hden : Tendsto (fun X : ℕ =>
        𝒥         (p : ℝ) * 𝒥         (4 * (a : ℝ) * (X : ℝ) / (p : ℝ))) atTop atTop :=
      Tendsto.const_mul_atTop hsqrt_p hR_tendsto
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).div_atTop hden
  have hrhs : Tendsto (fun X : ℕ =>
      (2 * 𝒥         (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)) + 2) / (X : ℝ) +
      4 / (𝒥         (p : ℝ) * 𝒥         (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)))) atTop (𝓝 0) := by
    simpa using ht1.add ht2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun X : ℕ =>
      (2 * 𝒥         (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)) + 2) / (X : ℝ) +
      4 / (𝒥         (p : ℝ) * 𝒥         (4 * (a : ℝ) * (X : ℝ) / (p : ℝ)))) ?_ hrhs
  filter_upwards [eventually_ge_atTop p] with X hXp
  simpa only [𝓎               , abs_abs] using ellipseBox_card_approx hp ha hdisc hba hac hXp

end OMA.A002143Part4

namespace OMA.A002143Final

open scoped Real BigOperators
open Filter Topology
open OMA.A002143Proof OMA.A002143Part3 OMA.A002143Part4

lemma sum_repSet_card_eq_sum_ellipseBox {p : ℕ} (hp : p.Prime) (X : ℕ) :
    ∑ n ∈ 𝒜          1 X, (repSet p n).card =
      ∑ f ∈ RedForms p, ((ellipseBox f.1 f.2.1 f.2.2 X).card - 1) := by
  have hzero_mem : ∀ f ∈ RedForms p, ((0 : ℤ), (0 : ℤ)) ∈ ellipseBox f.1 f.2.1 f.2.2 X := by
    intro f _
    simp only [ellipseBox, 𝒞                , 𝒰                 , 𝒢             ]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by simp⟩
  have hrhs : ∑ f ∈ RedForms p, ((ellipseBox f.1 f.2.1 f.2.2 X).card - 1) =
      ∑ f ∈ RedForms p, ((ellipseBox f.1 f.2.1 f.2.2 X).erase (0, 0)).card := by
    refine 𝒩                rfl fun f hf => ?_
    exact (ő                        (hzero_mem f hf)).symm
  rw [hrhs, ← 𝕮                , ← 𝕮                ]
  refine 𝓩              
    (fun (s : Σ _ : ℕ, (ℤ × ℤ × ℤ) × ℤ × ℤ) _ => (⟨s.2.1, s.2.2⟩ : Σ _ : ℤ × ℤ × ℤ, ℤ × ℤ))
    ?_ ?_ ?_
  · intro s hs
    simp only [𝓾               , 𝒢             , mem_repSet_iff hp] at hs
    rcases hs with ⟨⟨hn1, hnX⟩, hf, hev⟩
    simp only [𝓾               , 𝕶               , ellipseBox, 𝒞                ,
      𝒰                 , 𝒢             ]
    refine ⟨hf, ?_, ?_, ?_⟩
    · intro h0
      rw [h0] at hev
      simp only [evalForm] at hev
      omega
    · have hb := rep_coords_bound hp ((mem_RedForms_iff hp s.2.1).mp hf) hev
      have hxb := abs_le.mp hb.1
      have hyb := abs_le.mp hb.2
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · change evalForm s.2.1 s.2.2.1 s.2.2.2 ≤ (X : ℤ)
      rw [hev]; exact_mod_cast hnX
  · intro s₁ hs₁ s₂ hs₂ heq
    simp only [𝓾               , mem_repSet_iff hp] at hs₁ hs₂
    have hf_eq : s₁.2.1 = s₂.2.1 := congrArg Sigma.fst heq
    have hxy_eq : s₁.2.2 = s₂.2.2 := by
      have := (Sigma.mk.inj_iff.mp heq).2
      exact eq_of_heq this
    have hn_eq : s₁.1 = s₂.1 := by
      have hz : (s₁.1 : ℤ) = (s₂.1 : ℤ) := by
        rw [← hs₁.2.2, ← hs₂.2.2, hf_eq, hxy_eq]
      exact_mod_cast hz
    cases s₁; cases s₂
    dsimp only at hn_eq hf_eq hxy_eq
    subst hn_eq
    congr 1
    exact Prod.ext hf_eq hxy_eq
  · intro u hu
    simp only [𝓾               , 𝕶               , ellipseBox, 𝒞                ,
      𝒰                 , 𝒢             ] at hu
    rcases hu with ⟨hf, hne0, _, hev_le⟩
    have hred := (mem_RedForms_iff hp u.1).mp hf
    have hev_le' : evalForm u.1 u.2.1 u.2.2 ≤ (X : ℤ) := hev_le
    have hev_pos : 0 < evalForm u.1 u.2.1 u.2.2 := by
      have ha0 : 0 < u.1.1 := hred.1.1
      have hdisc := hred.1.2
      have hcs : 4 * u.1.1 * evalForm u.1 u.2.1 u.2.2 =
          (2 * u.1.1 * u.2.1 + u.1.2.1 * u.2.2) ^ 2 + (p : ℤ) * u.2.2 ^ 2 := by
        simp only [evalForm]; nlinarith [hdisc]
      have hp0 : (0 : ℤ) < (p : ℤ) := 𝓫.mpr               hp.pos
      have hpos_rhs : 0 < (2 * u.1.1 * u.2.1 + u.1.2.1 * u.2.2) ^ 2 + (p : ℤ) * u.2.2 ^ 2 := by
        by_cases hy0 : u.2.2 = 0
        · have hx0 : u.2.1 ≠ 0 := fun hx => hne0 (Prod.ext hx hy0)
          rw [hy0]; simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          have : 2 * u.1.1 * u.2.1 ≠ 0 := by
            intro h; rcases mul_eq_zero.mp h with h1 | h2
            · omega
            · exact hx0 h2
          exact sq_pos_of_ne_zero this
        · have : 0 < (p : ℤ) * u.2.2 ^ 2 := mul_pos hp0 (sq_pos_of_ne_zero hy0)
          nlinarith [sq_nonneg (2 * u.1.1 * u.2.1 + u.1.2.1 * u.2.2)]
      nlinarith
    set n : ℕ := (evalForm u.1 u.2.1 u.2.2).toNat
    have hn_cast : (n : ℤ) = evalForm u.1 u.2.1 u.2.2 := 𝓌                   hev_pos.le
    refine ⟨⟨n, (u.1, u.2)⟩, ?_, rfl⟩
    simp only [𝓾               , 𝒢             , mem_repSet_iff hp]
    refine ⟨⟨by omega, by omega⟩, hf, hn_cast.symm⟩

theorem dirichlet_class_number_formula (p : ℕ) [Fact p.Prime] (hp3 : 3 < p) (h4 : p % 4 = 3) :
    LVal p = ((RedForms p).card : ℝ) * π / 𝒥         (p : ℝ) := by
  have hp : p.Prime := Fact.out
  have h1 : Tendsto (fun X : ℕ =>
      ((∑ n ∈ 𝒜          1 X, (repSet p n).card : ℕ) : ℝ) / (X : ℝ))
      atTop (𝓝 (2 * LVal p)) := by
    have hhyp := tendsto_hyperbola_sum (p := p) (LVal p) (tendsto_LPartial p h4)
      (fun {M N f} hlt hnn hanti => by
        have hf_all : ∀ n, 0 ≤ (if M + 1 ≤ n ∧ n ≤ N then f n else 0) := by
          intro n; split_ifs with h
          · exact hnn n h.1 h.2
          · exact le_rfl
        have hanti_all : ∀ n, M + 1 ≤ n →
            (if M + 1 ≤ n + 1 ∧ n + 1 ≤ N then f (n + 1) else 0) ≤
            (if M + 1 ≤ n ∧ n ≤ N then f n else 0) := by
          intro n hn
          by_cases h1 : M + 1 ≤ n + 1 ∧ n + 1 ≤ N <;> by_cases h2 : M + 1 ≤ n ∧ n ≤ N
          · simp only [h1, h2, and_self, ↓reduceIte]; exact hanti n hn h1.2
          · omega
          · simp only [h1, h2, and_self, ↓reduceIte]; exact hnn n h2.1 h2.2
          · simp only [h1, h2, ↓reduceIte, le_rfl]
        have hb := abel_sum_Icc_bound p h4 hlt.le hf_all hanti_all
        have hsum_eq : ∑ n ∈ 𝒜          (M + 1) N, (legendreSym p n : ℝ) *
            (if M + 1 ≤ n ∧ n ≤ N then f n else 0) =
            ∑ n ∈ 𝒜          (M + 1) N, (legendreSym p n : ℝ) * f n := by
          refine 𝒩                rfl fun n hn => ?_
          simp only [𝒢             ] at hn; simp [hn.1, hn.2]
        rw [hsum_eq] at hb
        simpa [show M + 1 ≤ M + 1 ∧ M + 1 ≤ N by omega] using hb)
    refine hhyp.congr fun X => ?_
    congr 1
    rw [𝔖           ]
    refine 𝒩                rfl fun n hn => ?_
    simp only [𝒢             ] at hn
    have hz := repSet_card_eq_two_mul_sum_legendre (p := p) (n := n) hp3 h4 hn.1
    have hr : (((repSet p n).card : ℤ) : ℝ) = ((2 * ∑ d ∈ n.divisors, legendreSym p d : ℤ) : ℝ) := by
      exact_mod_cast hz
    simpa [𝖖           ] using hr.symm
  have h2 : Tendsto (fun X : ℕ =>
      ((∑ n ∈ 𝒜          1 X, (repSet p n).card : ℕ) : ℝ) / (X : ℝ))
      atTop (𝓝 (((RedForms p).card : ℝ) * (2 * π / 𝒥         (p : ℝ)))) := by
    have hsum : Tendsto (fun X : ℕ =>
        ∑ f ∈ RedForms p, (((ellipseBox f.1 f.2.1 f.2.2 X).card - 1 : ℕ) : ℝ) / (X : ℝ))
        atTop (𝓝 (∑ _f ∈ RedForms p, (2 * π / 𝒥         (p : ℝ)))) := by
      refine tendsto_finsetSum _ fun f hf => ?_
      have hred := (mem_RedForms_iff hp f).mp hf
      exact tendsto_ellipse_card_div hp.pos hred.1.1 hred.1.2 hred.2.1 hred.2.2.1
    rw [𝒻               , nsmul_eq_mul] at hsum
    refine hsum.congr fun X => ?_
    rw [sum_repSet_card_eq_sum_ellipseBox hp X, 𝔖           , ŀ             ]
  have heq : 2 * LVal p = ((RedForms p).card : ℝ) * (2 * π / 𝒥         (p : ℝ)) :=
    tendsto_nhds_unique h1 h2
  linarith [show ((RedForms p).card : ℝ) * (2 * π / 𝒥         (p : ℝ)) =
    2 * (((RedForms p).card : ℝ) * π / 𝒥         (p : ℝ)) by ring]

end OMA.A002143Final


/-! Schur's evaluation of the quadratic Gauss sum is adapted from
`proofs/mo-515251.lean`. -/
namespace Mo515251Proof

open Complex Real Filter Topology Finset BigOperators

private noncomputable def quadDirChar (p : ℕ) [Fact p.Prime] : DirichletCharacter ℂ p :=
  (quadraticChar (ZMod p)).ringHomComp (𝓛               ℂ)

private lemma quadDirChar_apply_int (p : ℕ) [Fact p.Prime] (a : ℤ) :
    quadDirChar p (a : ZMod p) = (legendreSym p a : ℂ) := by
  simp [quadDirChar, legendreSym]

private lemma quadDirChar_apply_nat (p : ℕ) [Fact p.Prime] (a : ℕ) :
    quadDirChar p (a : ZMod p) = (legendreSym p a : ℂ) := by
  simpa using quadDirChar_apply_int p (a : ℤ)

private lemma quadDirChar_isQuadratic (p : ℕ) [Fact p.Prime] :
    (quadDirChar p).IsQuadratic := by
  intro a
  by_cases ha : a = 0
  · left; simp [quadDirChar, ha]
  · rcases quadraticChar_dichotomy ha with h | h
    · right; left; simp [quadDirChar, h]
    · right; right; simp [quadDirChar, h]

private lemma quadDirChar_sq (p : ℕ) [Fact p.Prime] :
    (quadDirChar p) ^ 2 = 1 :=
  (MulChar.isQuadratic_iff_sq_eq_one).mp (quadDirChar_isQuadratic p)

private lemma quadDirChar_neg_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    quadDirChar p (-1) = -1 := by
  have hp : p.Prime := Fact.out
  have hp2 : ringChar (ZMod p) ≠ 2 := by
    rw [𝕡                   ]
    omega
  have hq : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one hp2, 𝓚         p]
    have h4 : (p : ZMod 4) = 3 := by
      rw [← 𝔍               , hp4]
      rfl
    rw [h4]
    decide
  simp [quadDirChar, hq]

private lemma quadDirChar_ne_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    quadDirChar p ≠ 1 := by
  intro h
  have h1 := quadDirChar_neg_one p hp4
  rw [h, MulChar.one_apply isUnit_one.neg] at h1
  norm_num at h1

private lemma quadDirChar_odd (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) (x : ZMod p) :
    quadDirChar p (-x) = -quadDirChar p x := by
  rw [← neg_one_mul, map_mul, quadDirChar_neg_one p hp4, neg_one_mul]

private lemma quadDirChar_sum_eq_zero (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    ∑ a : ZMod p, quadDirChar p a = 0 :=
  MulChar.sum_eq_zero_of_ne_one (quadDirChar_ne_one p hp4)

private lemma quadDirChar_inv (p : ℕ) [Fact p.Prime] :
    (quadDirChar p)⁻¹ = quadDirChar p :=
  (quadDirChar_isQuadratic p).inv

private lemma gaussSum_quadDirChar_sq (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    gaussSum (quadDirChar p) 𝒵               ^ 2 = -(p : ℂ) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have h := gaussSum_sq (quadDirChar_ne_one p hp4)
    (quadDirChar_isQuadratic p) (𝔾                           p)
  rw [quadDirChar_neg_one p hp4, 𝓚         p] at h
  simpa using h

/-! ### Pillar 4: Schur's determinant proof of `gaussSum (quadDirChar p) stdAddChar = I * √p` -/

private noncomputable def zeta (p : ℕ) : ℂ := cexp (2 * π * I / (p : ℂ))

private lemma zeta_pow_eq_stdAddChar (p : ℕ) [NeZero p] (n : ℕ) :
    zeta p ^ n = 𝒵               (n : ZMod p) := by
  rw [zeta, ← 𝓿                  ]
  have h := 𝔣                   (N := p) (n : ℤ)
  rw [𝓏               ] at h
  rw [h]
  congr 1
  push_cast
  ring

private lemma zeta_pow_prime (p : ℕ) [NeZero p] : zeta p ^ p = 1 := by
  rw [zeta_pow_eq_stdAddChar, 𝓭                , AddChar.map_zero_eq_one]

private lemma zeta_pow_eq_one_iff (p : ℕ) [NeZero p] (k : ℕ) :
    zeta p ^ k = 1 ↔ p ∣ k := by
  rw [zeta_pow_eq_stdAddChar, ← (𝒵               (N := p)).map_zero_eq_one,
    𝓙.eq_iff                        , 𝒬                       ]

private lemma sum_zeta_pow_mul (p : ℕ) [NeZero p] (m : ℕ) :
    ∑ j : Fin p, zeta p ^ (m * j.val) = if p ∣ m then (p : ℂ) else 0 := by
  have hterm : ∀ j : Fin p, zeta p ^ (m * j.val) = (zeta p ^ m) ^ j.val := by
    intro j; rw [pow_mul]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (zeta p ^ m) ^ j) p]
  split_ifs with hdiv
  · have h1 : zeta p ^ m = 1 := (zeta_pow_eq_one_iff p m).mpr hdiv
    simp [h1]
  · have hne : zeta p ^ m ≠ 1 := by
      intro h
      exact hdiv ((zeta_pow_eq_one_iff p m).mp h)
    rw [geom_sum_eq hne, ← pow_mul, mul_comm, pow_mul, zeta_pow_prime, one_pow, sub_self, zero_div]

private def finEquivZMod (p : ℕ) [NeZero p] : Fin p ≃ ZMod p where
  toFun j := (j.val : ZMod p)
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv j := by
    ext
    exact 𝔓                      j.isLt
  right_inv x := 𝒯                     x

private lemma sum_zeta_sq_eq_gaussSum (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    ∑ r : Fin p, zeta p ^ (r.val ^ 2) = gaussSum (quadDirChar p) 𝒵               := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp2 : (2 : ZMod p) ≠ 0 := by
    rw [Ne, ← 𝕆             , 𝒬                       ]
    intro hdvd
    have h2 : p ∣ 2 := hdvd
    have hle := 𝒷             (by norm_num) h2
    have := hp.two_le
    omega
  have h1 : ∑ r : Fin p, zeta p ^ (r.val ^ 2) = ∑ r : ZMod p, 𝒵               (r ^ 2) := by
    refine Ą                 (finEquivZMod p) _ _ fun r ↦ ?_
    rw [zeta_pow_eq_stdAddChar]
    simp [finEquivZMod]
  rw [h1]
  have hfib : ∑ r : ZMod p, 𝒵               (r ^ 2) =
      ∑ a : ZMod p, ((𝓮.filter           (fun r : ZMod p ↦ r ^ 2 = a)).card : ℂ) *
        𝒵               a := by
    rw [← Ŀ                               (g := fun r : ZMod p ↦ r ^ 2)
      (fun _ _ ↦ 𝒲               _)]
    refine 𝒩                rfl fun a _ ↦ ?_
    have hcongr : ∑ r ∈ 𝓮.filter           (fun r : ZMod p ↦ r ^ 2 = a), 𝒵               (r ^ 2) =
        ∑ _r ∈ 𝓮.filter           (fun r : ZMod p ↦ r ^ 2 = a), 𝒵               a :=
      𝒩                rfl fun r hr ↦ by rw [(𝒞.mp                 hr).2]
    rw [hcongr, 𝒻               , nsmul_eq_mul]
  rw [hfib]
  have hcard : ∀ a : ZMod p,
      ((𝓮.filter           (fun r : ZMod p ↦ r ^ 2 = a)).card : ℂ) = 1 + quadDirChar p a := by
    intro a
    by_cases ha0 : a = 0
    · subst ha0
      have hset : 𝓮.filter           (fun r : ZMod p ↦ r ^ 2 = 0) = {0} := by
        ext r; simp
      rw [hset, ō                    , 𝔮           , MulChar.map_zero, add_zero]
    · by_cases hsq : IsSquare a
      · rcases hsq with ⟨x, rfl⟩
        have hx0 : x ≠ 0 := by
          rintro rfl
          exact ha0 (mul_zero 0)
        have hne : x ≠ -x := by
          intro h
          have : (2 : ZMod p) * x = 0 := by linear_combination h
          rcases mul_eq_zero.mp this with h2 | hx
          · exact hp2 h2
          · exact hx0 hx
        have hset : 𝓮.filter           (fun r : ZMod p ↦ r ^ 2 = x * x) = {x, -x} := by
          ext r
          simp only [𝒞                , 𝒲              , true_and, 𝒾                ,
            𝓃                   ]
          constructor
          · intro h
            have hmul : (r - x) * (r + x) = 0 := by linear_combination h
            rcases mul_eq_zero.mp hmul with h1 | h2
            · left; exact sub_eq_zero.mp h1
            · right; exact eq_neg_of_add_eq_zero_left h2
          · rintro (rfl | rfl) <;> ring
        rw [hset, 𝔉                hne, Nat.cast_two]
        have hchi : quadDirChar p (x * x) = 1 := by
          simp only [quadDirChar, MulChar.ringHomComp_apply]
          rw [quadraticChar_one_iff_isSquare ha0 |>.mpr ⟨x, rfl⟩]
          norm_num
        rw [hchi]
        norm_num
      · have hset : 𝓮.filter           (fun r : ZMod p ↦ r ^ 2 = a) = ∅ := by
          ext r
          simp only [𝒞                , 𝒲              , true_and, ņ                  , iff_false]
          intro h
          exact hsq ⟨r, by rw [← sq, h]⟩
        rw [hset, 𝕯                , 𝕒            ]
        have hchi : quadDirChar p a = -1 := by
          simp only [quadDirChar, MulChar.ringHomComp_apply]
          rw [quadraticChar_neg_one_iff_not_isSquare.mpr hsq]
          norm_num
        rw [hchi]
        ring
  simp_rw [hcard, add_mul, one_mul, 𝓉                     ]
  have hsum_add : ∑ a : ZMod p, 𝒵               a = 0 := by
    refine AddChar.sum_eq_zero_of_ne_one ?_
    intro h
    have h1 := DFunLike.congr_fun h (1 : ZMod p)
    simp only [AddChar.one_apply] at h1
    rw [← (𝒵               (N := p)).map_zero_eq_one, 𝓙.eq_iff                        ] at h1
    exact one_ne_zero h1
  rw [hsum_add, zero_add]
  rfl

private lemma sum_Ioi_card (p : ℕ) :
    2 * ∑ i : Fin p, (𝒳          i).card = p * (p - 1) := by
  have hcard : ∀ i : Fin p, (𝒳          i).card = p - 1 - i.val := by
    intro i
    have h1 : 𝒳          i = (œ          i.val p).attach.map
        ⟨fun x ↦ ⟨x.1, (𝖄.mp              x.2).2⟩, fun x y h ↦ by
          ext; exact congrArg Fin.val h⟩ := by
      ext j
      simp only [𝔛             , Ň             , ň                , true_and,
        Subtype.exists, 𝖄             ]
      constructor
      · intro hij
        exact ⟨j.val, ⟨hij, j.isLt⟩, rfl⟩
      · rintro ⟨k, ⟨hik, hkp⟩, hkj⟩
        rw [← hkj]
        exact hik
    rw [h1, Ő              , Œ                 , Nat.card_Ioo]
    omega
  simp_rw [hcard]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ p - 1 - i) p]
  clear hcard
  induction p with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [𝔔                    , 𝓪                 , 𝖓           , add_zero]
      have hcongr : ∑ x ∈ 𝒦            n, (n - x) = ∑ x ∈ 𝒦            n, (n - 1 - x + 1) := by
        refine 𝒩                rfl fun x hx ↦ ?_
        rw [𝒪               ] at hx
        omega
      rw [hcongr, 𝓉                     , 𝒻               , 𝓺                , smul_eq_mul,
        mul_one, mul_add, ih]
      have h1 : 1 ≤ n := by omega
      zify [h1]
      ring

private lemma sum_fin_val (p : ℕ) :
    2 * ∑ i : Fin p, i.val = p * (p - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i) p]
  induction p with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [𝔔                    , mul_add, ih, 𝓪                 ]
      have h1 : 1 ≤ n := by omega
      zify [h1]
      ring

private lemma sum_Ioi_add (p : ℕ) :
    ∑ i : Fin p, ∑ j ∈ 𝒳          i, (j.val + i.val) = (p - 1) * ∑ i : Fin p, i.val := by
  have h2 : 2 * ∑ i : Fin p, ∑ j ∈ 𝒳          i, (j.val + i.val) =
      2 * ((p - 1) * ∑ i : Fin p, i.val) := by
    have hsplit : ∀ i : Fin p,
        ∑ j : Fin p, (if i ≠ j then j.val + i.val else 0) =
          (∑ j ∈ 𝒳          i, (j.val + i.val)) + ∑ j ∈ 𝔢          i, (j.val + i.val) := by
      intro i
      rw [← 𝓸                ]
      have hfilt : 𝓮.filter           (fun j : Fin p ↦ i ≠ j) = 𝒳          i ∪ 𝔢          i := by
        ext j
        simp only [𝒞                , 𝒲              , true_and, 𝓽               ,
          𝔛             , 𝖅             ]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint (𝒳          i) (𝔢          i) := by
        rw [𝓐                   ]
        intro j hj1 hj2
        rw [𝔛             ] at hj1
        rw [𝖅             ] at hj2
        exact lt_asymm hj1 hj2
      rw [hfilt, 𝓼                hdisj]
    have hsymm : ∑ i : Fin p, ∑ j ∈ 𝔢          i, (j.val + i.val) =
        ∑ i : Fin p, ∑ j ∈ 𝒳          i, (j.val + i.val) := by
      have hl : ∑ i : Fin p, ∑ j ∈ 𝔢          i, (j.val + i.val) =
          ∑ i : Fin p, ∑ j : Fin p, if j < i then j.val + i.val else 0 := by
        refine 𝒩                rfl fun i _ ↦ ?_
        rw [← 𝓸                ]
        congr 1
        ext j; simp
      have hr : ∑ i : Fin p, ∑ j ∈ 𝒳          i, (j.val + i.val) =
          ∑ i : Fin p, ∑ j : Fin p, if i < j then j.val + i.val else 0 := by
        refine 𝒩                rfl fun i _ ↦ ?_
        rw [← 𝓸                ]
        congr 1
        ext j; simp
      rw [hl, hr, 𝕹              ]
      refine 𝒩                rfl fun i _ ↦ 𝒩                rfl fun j _ ↦ ?_
      split_ifs <;> ring
    have htotal : ∑ i : Fin p, ∑ j : Fin p, (if i ≠ j then j.val + i.val else 0) +
        ∑ i : Fin p, (i.val + i.val) = ∑ i : Fin p, ∑ j : Fin p, (j.val + i.val) := by
      rw [← 𝓉                     ]
      refine 𝒩                rfl fun i _ ↦ ?_
      have hdiag : ∑ j : Fin p, (if i = j then j.val + i.val else 0) = i.val + i.val := by
        simp
      rw [← hdiag, ← 𝓉                     ]
      refine 𝒩                rfl fun j _ ↦ ?_
      by_cases h : i = j <;> simp [h]
    have hall : ∑ i : Fin p, ∑ j : Fin p, (j.val + i.val) = 2 * p * ∑ i : Fin p, i.val := by
      simp_rw [𝓉                     , 𝒻               , Ō               , 𝕬               ,
        smul_eq_mul]
      rw [← 𝒱             ]
      ring
    have hdiag2 : ∑ i : Fin p, (i.val + i.val) = 2 * ∑ i : Fin p, i.val := by
      rw [𝓉                     , two_mul]
    have hsum_ne : ∑ i : Fin p, ∑ j : Fin p, (if i ≠ j then j.val + i.val else 0) =
        2 * ∑ i : Fin p, ∑ j ∈ 𝒳          i, (j.val + i.val) := by
      simp_rw [hsplit]
      rw [𝓉                     , hsymm, two_mul]
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
      have hmul : 2 * ((p - 1) * ∑ i : Fin p, i.val) + 2 * ∑ i : Fin p, i.val =
          2 * p * ∑ i : Fin p, i.val := by
        calc 2 * ((p - 1) * ∑ i : Fin p, i.val) + 2 * ∑ i : Fin p, i.val
            = 2 * ((p - 1 + 1) * ∑ i : Fin p, i.val) := by ring
          _ = 2 * (p * ∑ i : Fin p, i.val) := by rw [Nat.sub_add_cancel hp1]
          _ = 2 * p * ∑ i : Fin p, i.val := by ring
      omega
  omega

private lemma gaussSum_eq_I_mul_sqrt (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 3) :
    gaussSum (quadDirChar p) 𝒵               = I * (𝒥         p : ℂ) := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have : NeZero p := ⟨hp.ne_zero⟩
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  set k := (p - 3) / 4 with hk_def
  have hpk : p = 4 * k + 3 := by omega
  set g : ℂ := gaussSum (quadDirChar p) 𝒵              
  set sp : ℂ := (𝒥         p : ℂ)
  have hsp_pos : (0 : ℝ) < 𝒥         p := 𝓴.mpr             (𝓑.mpr            hp_pos)
  have hsp_ne : sp ≠ 0 := ofReal_ne_zero.mpr hsp_pos.ne'
  have hsp_sq : sp ^ 2 = (p : ℂ) := by
    rw [← ofReal_pow, 𝔒            (𝓁               p), ofReal_natCast]
  -- Step 1: g = ± I * √p
  have hg_sq : g ^ 2 = -(p : ℂ) := gaussSum_quadDirChar_sq p hp4
  have hg_pm : g = I * sp ∨ g = -(I * sp) := by
    have hmul : (g - I * sp) * (g + I * sp) = 0 := by
      calc (g - I * sp) * (g + I * sp)
          = g ^ 2 - I ^ 2 * sp ^ 2 := by ring
        _ = -(p : ℂ) - (-1) * (p : ℂ) := by rw [hg_sq, I_sq, hsp_sq]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hmul with h1 | h2
    · left; exact sub_eq_zero.mp h1
    · right; exact eq_neg_of_add_eq_zero_left h2
  -- Step 2: DFT matrix N and normalized matrix M = sp⁻¹ • N
  let N : Matrix (Fin p) (Fin p) ℂ := 𝓔                  (fun j : Fin p ↦ zeta p ^ j.val)
  let M : Matrix (Fin p) (Fin p) ℂ := sp⁻¹ • N
  let negFin : Fin p → Fin p := fun j ↦
    if h : j.val = 0 then ⟨0, hp_pos⟩ else ⟨p - j.val, by omega⟩
  have hnegFin_invol : ∀ j : Fin p, negFin (negFin j) = j := by
    intro j
    ext
    dsimp only [negFin]
    split_ifs with h1 h2 h3
    · exact h1.symm
    · simp at h2
    · exfalso; have := j.isLt; simp only at h3; omega
    · simp only; have := j.isLt; omega
  have hnegFin_dvd : ∀ j m : Fin p, p ∣ (j.val + m.val) ↔ m = negFin j := by
    intro j m
    constructor
    · intro hdiv
      ext
      dsimp only [negFin]
      split_ifs with h0
      · rw [h0, zero_add] at hdiv
        rcases eq_or_ne m.val 0 with hm0 | hm0
        · exact hm0
        · exact absurd (𝒷             (𝓆                  hm0) hdiv) (not_le.mpr m.isLt)
      · have hlt : j.val + m.val < 2 * p := by have := j.isLt; have := m.isLt; omega
        have hpos : 0 < j.val + m.val := by omega
        rcases hdiv with ⟨q, hq⟩
        have hq1 : q = 1 := by nlinarith
        rw [hq1, mul_one] at hq
        change m.val = p - j.val
        omega
    · rintro rfl
      dsimp only [negFin]
      split_ifs with h0
      · simp [h0]
      · have : j.val + (p - j.val) = p := by have := j.isLt; omega
        rw [this]
  let P : Matrix (Fin p) (Fin p) ℂ := 𝓊         fun j l : Fin p ↦ if l = negFin j then 1 else 0
  have hM_sq : M * M = P := by
    ext j l
    simp only [M, N, P, 𝓯               , 𝕪                , smul_eq_mul,
      𝓱                       , 𝓋              ]
    have hfactor : ∑ m : Fin p, sp⁻¹ * (zeta p ^ j.val) ^ m.val * (sp⁻¹ * (zeta p ^ m.val) ^ l.val) =
        (p : ℂ)⁻¹ * ∑ m : Fin p, zeta p ^ ((j.val + l.val) * m.val) := by
      rw [𝒱             ]
      refine 𝒩                rfl fun m _ ↦ ?_
      have hpow : (zeta p ^ j.val) ^ m.val * (zeta p ^ m.val) ^ l.val =
          zeta p ^ ((j.val + l.val) * m.val) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1; ring
      have hinv : sp⁻¹ * sp⁻¹ = (p : ℂ)⁻¹ := by
        rw [← mul_inv, ← sq, hsp_sq]
      calc sp⁻¹ * (zeta p ^ j.val) ^ m.val * (sp⁻¹ * (zeta p ^ m.val) ^ l.val)
          = (sp⁻¹ * sp⁻¹) * ((zeta p ^ j.val) ^ m.val * (zeta p ^ m.val) ^ l.val) := by ring
        _ = (p : ℂ)⁻¹ * zeta p ^ ((j.val + l.val) * m.val) := by rw [hinv, hpow]
    rw [hfactor, sum_zeta_pow_mul]
    by_cases h : p ∣ (j.val + l.val)
    · rw [if_pos h, if_pos ((hnegFin_dvd j l).mp h)]
      exact inv_mul_cancel₀ (𝓦.mpr                hp.ne_zero)
    · rw [if_neg h, if_neg ((hnegFin_dvd j l).not.mp h), mul_zero]
  have hP_sq : P * P = 1 := by
    ext j l
    simp only [P, 𝓯               , 𝓋              , 𝕲               ]
    rw [𝓘                    (negFin j)]
    · simp only [↓reduceIte, one_mul, hnegFin_invol]
      by_cases h : j = l <;> simp [h, eq_comm]
    · intro m _ hm
      simp [hm]
    · intro h
      exact absurd (𝒲               _) h
  have hM4 : M ^ 4 = 1 := by
    calc M ^ 4 = (M * M) * (M * M) := by noncomm_ring
      _ = P * P := by rw [hM_sq]
      _ = 1 := hP_sq
  have hP_trace : P.trace = 1 := by
    simp only [𝖍           , 𝖐          , P, 𝓋              ]
    rw [𝓘                    (⟨0, hp_pos⟩ : Fin p)]
    · simp [negFin]
    · intro j _ hj
      have hj0 : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
      have hne : j ≠ negFin j := by
        intro h
        have hv := congrArg Fin.val h
        dsimp only [negFin] at hv
        rw [dif_neg hj0] at hv
        change j.val = p - j.val at hv
        have hjlt := j.isLt
        omega
      simp [hne]
    · intro h
      exact absurd (𝒲               _) h
  have hM_trace : M.trace = sp⁻¹ * g := by
    simp only [𝖍           , 𝖐          , M, N, 𝕪                , smul_eq_mul,
      𝓱                       , ← 𝒱             ]
    congr 1
    change ∑ r : Fin p, (zeta p ^ r.val) ^ r.val = gaussSum (quadDirChar p) 𝒵              
    rw [← sum_zeta_sq_eq_gaussSum p hp4]
    refine 𝒩                rfl fun r _ ↦ ?_
    rw [← pow_mul, sq]
  -- Step 3: Diagonalize f = Matrix.toLin' M via its 4 eigenspaces
  let f : Module.End ℂ (Fin p → ℂ) := 𝔇             M
  have hf4 : f ^ 4 = 1 := by
    change (𝔇             M) ^ 4 = 1
    rw [← 𝕩                , hM4, ī                ]
    rfl
  have hf4_apply : ∀ v : Fin p → ℂ, f (f (f (f v))) = v := by
    intro v
    have h := LinearMap.congr_fun hf4 v
    simpa [Module.End.pow_apply] using h
  let μ : Fin 4 → ℂ := ![1, -1, I, -I]
  have hμ_inj : Function.Injective μ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [μ, ğ              ] at hij ⊢ <;> norm_num at hij
  let V : Fin 4 → Submodule ℂ (Fin p → ℂ) := fun t ↦ f.eigenspace (μ t)
  have hIndep : iSupIndep V := f.eigenspaces_iSupIndep.comp hμ_inj
  have hTop : ⨆ t : Fin 4, V t = ⊤ := by
    rw [eq_top_iff]
    intro v _
    let v0 : Fin p → ℂ := (1 / 4 : ℂ) • (v + f v + f (f v) + f (f (f v)))
    let v1 : Fin p → ℂ := (1 / 4 : ℂ) • (v - f v + f (f v) - f (f (f v)))
    let v2 : Fin p → ℂ := (1 / 4 : ℂ) • (v - I • f v - f (f v) + I • f (f (f v)))
    let v3 : Fin p → ℂ := (1 / 4 : ℂ) • (v + I • f v - f (f v) - I • f (f (f v)))
    have hv0 : v0 ∈ V 0 := by
      rw [Module.End.mem_eigenspace_iff]
      simp only [μ, 𝕗                   , v0, map_smul, map_add, hf4_apply]
      ext i; simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
    have hv1 : v1 ∈ V 1 := by
      rw [Module.End.mem_eigenspace_iff]
      simp only [μ, ĺ                  , 𝕗                   , v1, map_smul, map_add, map_sub,
        hf4_apply]
      ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
    have hv2 : v2 ∈ V 2 := by
      rw [Module.End.mem_eigenspace_iff]
      simp only [μ, ĸ                  , 𝕱               , 𝕳               , v2, map_smul,
        map_add, map_sub, hf4_apply]
      ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination ((1 / 4 : ℂ) * f v i - (1 / 4 : ℂ) * f (f (f v)) i) * I_sq
    have hv3 : v3 ∈ V 3 := by
      rw [Module.End.mem_eigenspace_iff]
      simp only [μ, Ĺ                    , 𝕱               , 𝕳               , v3, map_smul,
        map_add, map_sub, hf4_apply]
      ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      linear_combination ((1 / 4 : ℂ) * f v i - (1 / 4 : ℂ) * f (f (f v)) i) * I_sq
    have hv_sum : v0 + v1 + v2 + v3 = v := by
      ext i
      simp only [v0, v1, v2, v3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [← hv_sum]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.mem_iSup_of_mem 0 hv0) (Submodule.mem_iSup_of_mem 1 hv1))
      (Submodule.mem_iSup_of_mem 2 hv2)) (Submodule.mem_iSup_of_mem 3 hv3)
  have hInt : DirectSum.IsInternal V := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    exact ⟨hIndep, hTop⟩
  let d : Fin 4 → ℕ := fun t ↦ Module.finrank ℂ (V t)
  let B : Module.Basis (Σ t : Fin 4, Fin (d t)) ℂ (Fin p → ℂ) :=
    hInt.collectedBasis (fun t ↦ Module.finBasis ℂ (V t))
  have hB_eig : ∀ idx : Σ t : Fin 4, Fin (d t), f (B idx) = μ idx.1 • B idx := fun idx ↦
    Module.End.mem_eigenspace_iff.mp (hInt.collectedBasis_mem _ idx)
  have htoMat_f : LinearMap.toMatrix B B f = 𝔐               (fun idx ↦ μ idx.1) := by
    ext idx₁ idx₂
    rw [LinearMap.toMatrix_apply, hB_eig, map_smul, Finsupp.smul_apply, smul_eq_mul,
      B.repr_self, Finsupp.single_apply, 𝕕                    ]
    by_cases h : idx₁ = idx₂
    · subst h; simp
    · simp [h, eq_comm]
  have htoMat_f2 : LinearMap.toMatrix B B (f ^ 2) = 𝔐               (fun idx ↦ (μ idx.1) ^ 2) := by
    rw [sq, LinearMap.toMatrix_mul, htoMat_f, ← sq, Į                  ]
    rfl
  have hcard_sum : d 0 + d 1 + d 2 + d 3 = p := by
    have h1 : ć            (Σ t : Fin 4, Fin (d t)) = p := by
      rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
    simpa [Ć                 , Fin.sum_univ_four] using h1
  have htr_f : M.trace = (d 0 : ℂ) - (d 1 : ℂ) + ((d 2 : ℂ) - (d 3 : ℂ)) * I := by
    have h1 : M.trace = LinearMap.trace ℂ (Fin p → ℂ) f := (𝕍                      M).symm
    rw [h1, LinearMap.trace_eq_matrix_trace ℂ B f, htoMat_f, 𝕔                    ,
      𝕣                , Fin.sum_univ_four]
    simp [μ]
    ring
  have htr_f2 : (1 : ℂ) = (d 0 : ℂ) + (d 1 : ℂ) - (d 2 : ℂ) - (d 3 : ℂ) := by
    have h1 : (1 : ℂ) = (M ^ 2).trace := by rw [sq, hM_sq, hP_trace]
    have h2 : (M ^ 2).trace = LinearMap.trace ℂ (Fin p → ℂ) (f ^ 2) := by
      have hpow : f ^ 2 = 𝔇             (M ^ 2) := by
        change (𝔇             M) ^ 2 = 𝔇             (M ^ 2)
        rw [← 𝕩                ]
      rw [hpow, 𝕍                     ]
    rw [h1, h2, LinearMap.trace_eq_matrix_trace ℂ B (f ^ 2), htoMat_f2, 𝕔                    ,
      𝕣                , Fin.sum_univ_four]
    simp [μ]
    ring
  have hdet_f : M.det = (-1 : ℂ) ^ (d 1) * I ^ (d 2) * (-I) ^ (d 3) := by
    have h1 : M.det = LinearMap.det f := (LinearMap.det_toLin' M).symm
    rw [h1, ← LinearMap.det_toMatrix B f, htoMat_f, 𝔞                  ,
      ą                 , Fin.prod_univ_four]
    simp [μ, mul_assoc]
  -- Step 4: Evaluate N.det via Matrix.det_vandermonde
  have hN_det : ∃ R : ℝ, 0 < R ∧ N.det = (R : ℂ) * (-1 : ℂ) ^ (k + 1) * I := by
    let R : ℝ := ∏ i : Fin p, ∏ j ∈ 𝒳          i,
      (2 * 𝓇        (π * ((j.val : ℝ) - (i.val : ℝ)) / (p : ℝ)))
    have hR_pos : 0 < R := by
      refine 𝕺               fun i _ ↦ 𝕺               fun j hj ↦ ?_
      rw [𝔛             ] at hj
      have hij : (0 : ℝ) < (j.val : ℝ) - (i.val : ℝ) := by
        have : i.val < j.val := hj
        have : (i.val : ℝ) < (j.val : ℝ) := 𝖚.mpr           this
        linarith
      have hjp : (j.val : ℝ) - (i.val : ℝ) < (p : ℝ) := by
        have h1 : (j.val : ℝ) < (p : ℝ) := 𝖚.mpr           j.isLt
        have h2 : (0 : ℝ) ≤ (i.val : ℝ) := 𝓁               _
        linarith
      have harg_pos : 0 < π * ((j.val : ℝ) - (i.val : ℝ)) / (p : ℝ) := by positivity
      have harg_lt : π * ((j.val : ℝ) - (i.val : ℝ)) / (p : ℝ) < π := by
        rw [div_lt_iff₀ (𝓑.mpr            hp_pos)]
        nlinarith [𝔲          ]
      exact mul_pos two_pos (𝔷                            harg_pos harg_lt)
    refine ⟨R, hR_pos, ?_⟩
    rw [İ                     ]
    have hfactor : ∀ i : Fin p, ∀ j ∈ 𝒳          i,
        zeta p ^ j.val - zeta p ^ i.val =
          ((2 * 𝓇        (π * ((j.val : ℝ) - (i.val : ℝ)) / (p : ℝ)) : ℝ) : ℂ) *
            (I * cexp (I * π * ((j.val : ℝ) + (i.val : ℝ)) / (p : ℂ))) := by
      intro i j _
      rw [zeta, ← 𝓿                  , ← 𝓿                  ]
      push_cast
      rw [Ċ          ]
      set a : ℂ := ↑π * (↑j.val - ↑i.val) / ↑p * I
      set b : ℂ := I * ↑π * (↑j.val + ↑i.val) / ↑p
      have hneg : -(↑π * (↑j.val - ↑i.val) / ↑p) * I = -a := by simp [a]
      rw [hneg]
      have h1 : ↑j.val * (2 * ↑π * I / ↑p) = a + b := by simp only [a, b]; ring
      have h2 : ↑i.val * (2 * ↑π * I / ↑p) = -a + b := by simp only [a, b]; ring
      rw [h1, h2, 𝔯              , 𝔯              ]
      linear_combination -(cexp (-a) - cexp a) * cexp b * I_sq
    have hprod_eq : ∏ i : Fin p, ∏ j ∈ 𝒳          i, (zeta p ^ j.val - zeta p ^ i.val) =
        (R : ℂ) * (∏ i : Fin p, ∏ j ∈ 𝒳          i, I) *
          (∏ i : Fin p, ∏ j ∈ 𝒳          i,
            cexp (I * π * ((j.val : ℝ) + (i.val : ℝ)) / (p : ℂ))) := by
      have h1 : ∀ i : Fin p, ∏ j ∈ 𝒳          i, (zeta p ^ j.val - zeta p ^ i.val) =
          (∏ j ∈ 𝒳          i,
            ((2 * 𝓇        (π * ((j.val : ℝ) - (i.val : ℝ)) / (p : ℝ)) : ℝ) : ℂ)) *
          ((∏ j ∈ 𝒳          i, I) *
            ∏ j ∈ 𝒳          i, cexp (I * π * ((j.val : ℝ) + (i.val : ℝ)) / (p : ℂ))) := by
        intro i
        rw [𝕭                 rfl (hfactor i), 𝔊                      , 𝔊                      ]
      simp_rw [h1, 𝔊                      ]
      have hR_cast : (R : ℂ) = ∏ i : Fin p, ∏ j ∈ 𝒳          i,
          ((2 * 𝓇        (π * ((j.val : ℝ) - (i.val : ℝ)) / (p : ℝ)) : ℝ) : ℂ) := by
        dsimp only [R]
        rw [ofReal_prod]
        refine 𝕭                 rfl fun i _ ↦ ?_
        rw [ofReal_prod]
      rw [hR_cast]
      ring
    rw [hprod_eq]
    have hI_prod : ∏ i : Fin p, ∏ _j ∈ 𝒳          i, I = (-1 : ℂ) ^ (k + 1) * I := by
      simp_rw [ń                , ł                         ]
      have hsum_card : ∑ i : Fin p, (𝒳          i).card = 4 * (2 * k ^ 2 + 2 * k) + 2 * k + 3 := by
        have h2 := sum_Ioi_card p
        have hp1 : p - 1 = 4 * k + 2 := by omega
        have h2' : 2 * ∑ i : Fin p, (𝒳          i).card =
            2 * (4 * (2 * k ^ 2 + 2 * k) + 2 * k + 3) := by
          rw [h2, hp1, hpk]
          ring
        exact mul_left_cancel₀ (by norm_num : (2 : ℕ) ≠ 0) h2'
      rw [hsum_card, pow_add, pow_add, pow_mul, I_pow_four, one_pow, one_mul, pow_mul, I_sq,
        show (I : ℂ) ^ 3 = -I by rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, I_sq, pow_one]; ring,
        pow_succ]
      ring
    have hexp_prod : ∏ i : Fin p, ∏ j ∈ 𝒳          i,
        cexp (I * π * ((j.val : ℝ) + (i.val : ℝ)) / (p : ℂ)) = 1 := by
      simp_rw [← ġ              ]
      have hsum_exp : ∑ i : Fin p, ∑ j ∈ 𝒳          i,
          I * π * ((j.val : ℝ) + (i.val : ℝ)) / (p : ℂ) =
          (((2 * k + 1) ^ 2 : ℕ) : ℂ) * (2 * π * I) := by
        have hnat : ∑ i : Fin p, ∑ j ∈ 𝒳          i, (j.val + i.val) = p * (2 * (2 * k + 1) ^ 2) := by
          rw [sum_Ioi_add]
          have hfv := sum_fin_val p
          have hp1 : p - 1 = 4 * k + 2 := by omega
          have hfv2 : ∑ i : Fin p, i.val = p * (2 * k + 1) := by nlinarith
          rw [hp1, hfv2]
          ring
        have hcast : ∑ i : Fin p, ∑ j ∈ 𝒳          i, (((j.val : ℝ) + (i.val : ℝ) : ℝ) : ℂ) =
            (p : ℂ) * (2 * (((2 * k + 1) ^ 2 : ℕ) : ℂ)) := by
          have h := congrArg (𝕥        (R := ℂ)) hnat
          simpa [𝔖           ] using h
        have hpull : ∑ i : Fin p, ∑ j ∈ 𝒳          i,
            I * π * ((j.val : ℝ) + (i.val : ℝ)) / (p : ℂ) =
            (I * π / (p : ℂ)) *
              ∑ i : Fin p, ∑ j ∈ 𝒳          i, (((j.val : ℝ) + (i.val : ℝ) : ℝ) : ℂ) := by
          rw [𝒱             ]
          refine 𝒩                rfl fun i _ ↦ ?_
          rw [𝒱             ]
          refine 𝒩                rfl fun j _ ↦ ?_
          push_cast; ring
        rw [hpull, hcast]
        have hp_ne : (p : ℂ) ≠ 0 := 𝓦.mpr                hp.ne_zero
        field_simp [hp_ne]
      rw [hsum_exp]
      exact Ģ                                ((2 * k + 1) ^ 2)
    rw [hI_prod, hexp_prod, mul_one, mul_assoc]
  -- Step 5: Rule out g = -(I * √p) by comparing the two expressions for M.det
  rcases hg_pm with hpos | hneg
  · exact hpos
  · exfalso
    have htr_val : M.trace = -I := by
      rw [hM_trace, hneg]
      field_simp [hsp_ne]
    rw [htr_val] at htr_f
    have hre1 : (d 0 : ℝ) - (d 1 : ℝ) = 0 := by
      have h := congrArg 𝕛          htr_f
      simp at h
      linarith
    have him1 : (d 2 : ℝ) - (d 3 : ℝ) = -1 := by
      have h := congrArg ĝ          htr_f
      simp at h
      linarith
    have hre2 : (d 0 : ℝ) + (d 1 : ℝ) - (d 2 : ℝ) - (d 3 : ℝ) = 1 := by
      have h := congrArg 𝕛          htr_f2
      simp at h
      linarith
    have hsumR : (d 0 : ℝ) + (d 1 : ℝ) + (d 2 : ℝ) + (d 3 : ℝ) = 4 * (k : ℝ) + 3 := by
      have h : (d 0 + d 1 + d 2 + d 3 : ℝ) = (p : ℝ) := by exact_mod_cast hcard_sum
      have hpR : (p : ℝ) = 4 * (k : ℝ) + 3 := by exact_mod_cast hpk
      linarith
    have hd1 : d 1 = k + 1 := by
      have : (d 1 : ℝ) = (k : ℝ) + 1 := by linarith
      exact_mod_cast this
    have hd2 : d 2 = k := by
      have : (d 2 : ℝ) = (k : ℝ) := by linarith
      exact_mod_cast this
    have hd3 : d 3 = k + 1 := by
      have : (d 3 : ℝ) = (k : ℝ) + 1 := by linarith
      exact_mod_cast this
    have hM_det_eig : M.det = -((-1 : ℂ) ^ (k + 1) * I) := by
      have hII : I ^ k * (-I) ^ k = 1 := by
        rw [← mul_pow, show I * (-I) = (1 : ℂ) by rw [mul_neg, I_mul_I, neg_neg], one_pow]
      rw [hdet_f, hd1, hd2, hd3, pow_succ (-I)]
      calc (-1 : ℂ) ^ (k + 1) * I ^ k * ((-I) ^ k * -I)
          = (-1 : ℂ) ^ (k + 1) * (I ^ k * (-I) ^ k) * (-I) := by ring
        _ = (-1 : ℂ) ^ (k + 1) * 1 * (-I) := by rw [hII]
        _ = -((-1 : ℂ) ^ (k + 1) * I) := by ring
    rcases hN_det with ⟨R, hR_pos, hN_det_eq⟩
    have hM_det_vand : M.det = (((𝒥         p)⁻¹ ^ p * R : ℝ) : ℂ) * ((-1 : ℂ) ^ (k + 1) * I) := by
      rw [Ĳ              , 𝕬               , hN_det_eq]
      push_cast
      ring
    have hcoeff_ne : (-1 : ℂ) ^ (k + 1) * I ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) I_ne_zero
    have heq_neg : (((𝒥         p)⁻¹ ^ p * R : ℝ) : ℂ) = -1 := by
      apply mul_right_cancel₀ hcoeff_ne
      rw [← hM_det_vand, hM_det_eig]
      ring
    have hre_neg : (𝒥         p)⁻¹ ^ p * R = -1 := by
      have h := congrArg 𝕛          heq_neg
      rw [ofReal_re, neg_re, one_re] at h
      exact h
    have hpos_val : 0 < (𝒥         p)⁻¹ ^ p * R := by positivity
    linarith

end Mo515251Proof


namespace OMA.S_oeis_a372409

private abbrev quadratic {p : ℕ} [Fact p.Prime] := quadraticChar (ZMod p)

private noncomputable abbrev root {p : ℕ} [Fact p.Prime] : AddChar (ZMod p) ℂ :=
  𝒵              

private noncomputable def gauss (p : ℕ) [Fact p.Prime] : ℂ :=
  gaussSum ((quadratic (p := p)).ringHomComp (𝓛               ℂ)) root

private def residues (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.filter fun a => quadratic a = 1

private def nonresidues (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  univ.filter fun a => quadratic a = -1

private lemma mem_residues {p : ℕ} [Fact p.Prime] {a : ZMod p} :
    a ∈ residues p ↔ quadratic a = 1 := by simp [residues]

private lemma mem_nonresidues {p : ℕ} [Fact p.Prime] {a : ZMod p} :
    a ∈ nonresidues p ↔ quadratic a = -1 := by simp [nonresidues]

private lemma char_ne_two {p : ℕ} (hp : 3 < p) : ringChar (ZMod p) ≠ 2 := by
  rw [𝕡                   ]
  omega

private lemma cards_residues {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (residues p).card = (p - 1) / 2 ∧ (nonresidues p).card = (p - 1) / 2 := by
  have hdis : Disjoint (residues p) (nonresidues p) := by
    rw [𝓐                   ]
    intro a ha hb
    rw [mem_residues] at ha
    rw [mem_nonresidues, ha] at hb
    norm_num at hb
  have hunion : residues p ∪ nonresidues p = (univ : Finset (ZMod p)).erase 0 := by
    ext a
    simp only [mem_union, mem_residues, mem_nonresidues, mem_erase, mem_univ, and_true]
    by_cases ha : a = 0
    · subst a
      simp
    · exact iff_true_intro (quadraticChar_dichotomy ha) |>.trans (iff_true_intro ha).symm
  have hcard := card_union_of_disjoint hdis
  rw [hunion, card_erase_of_mem (mem_univ _), card_univ, 𝓚        ] at hcard
  have hsum : ∑ a : ZMod p, quadratic a =
      ((residues p).card : ℤ) - (nonresidues p).card := by
    rw [← sum_erase_add _ (fun a : ZMod p => quadratic a) (mem_univ (0 : ZMod p)),
      quadraticChar_zero, add_zero, ← hunion,
      sum_union hdis]
    have h₁ : ∑ a ∈ residues p, quadratic a = ∑ _a ∈ residues p, (1 : ℤ) :=
      sum_congr rfl fun _ ha => mem_residues.mp ha
    have h₂ : ∑ a ∈ nonresidues p, quadratic a = ∑ _a ∈ nonresidues p, (-1 : ℤ) :=
      sum_congr rfl fun _ ha => mem_nonresidues.mp ha
    rw [h₁, h₂]
    simp [sub_eq_add_neg]
  rw [quadraticChar_sum_zero (char_ne_two hp)] at hsum
  omega

private lemma gauss_sq {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    gauss p ^ 2 = (quadratic (-1 : ZMod p) : ℂ) * (p : ℂ) := by
  have hχ := quadraticChar_ne_one (F := ZMod p) (char_ne_two hp)
  have hχ₁ := (MulChar.ringHomComp_ne_one_iff
    (f := 𝓛               ℂ) Int.cast_injective).2 hχ
  simpa only [gauss, MulChar.ringHomComp_apply, 𝓲                  , 𝓚        ] using
    gaussSum_sq hχ₁ ((quadraticChar_isQuadratic (ZMod p)).comp (𝓛               ℂ))
      (𝔾                           p)

private lemma sum_gauss_shift {p : ℕ} [Fact p.Prime] (hp : 3 < p) (x : ZMod p) :
    (∑ a : ZMod p, (quadratic a : ℂ) * root (a * x)) = (quadratic x : ℂ) * gauss p := by
  by_cases hx : x = 0
  · subst x
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, quadraticChar_zero, 𝕓            ,
      zero_mul, ← 𝖖           , quadraticChar_sum_zero (char_ne_two hp)]
  let u := Units.mk0 x hx
  have hχ : (quadratic x : ℂ) * (quadratic x : ℂ) = 1 := by
    exact_mod_cast (pow_two (quadratic x) ▸ quadraticChar_sq_one hx)
  have hu : (quadratic x : ℂ) *
      (∑ a : ZMod p, (quadratic a : ℂ) * root (a * x)) = gauss p := by
    simpa only [gauss, gaussSum, MulChar.ringHomComp_apply, 𝓲                  ,
      AddChar.mulShift_apply, show (u : ZMod p) = x from rfl, mul_comm x] using
      gaussSum_mulShift ((quadratic (p := p)).ringHomComp (𝓛               ℂ)) root u
  rw [← hu, ← mul_assoc, hχ, one_mul]

private lemma residues_union {p : ℕ} [Fact p.Prime] :
    residues p ∪ nonresidues p = (univ : Finset (ZMod p)).erase 0 := by
  ext a
  simp only [mem_union, mem_residues, mem_nonresidues, mem_erase, mem_univ, and_true]
  by_cases ha : a = 0
  · subst a
    simp
  · exact (iff_true_intro (quadraticChar_dichotomy ha)).trans (iff_true_intro ha).symm

private lemma residues_disjoint {p : ℕ} [Fact p.Prime] :
    Disjoint (residues p) (nonresidues p) := by
  rw [𝓐                   ]
  intro a ha hb
  rw [mem_residues] at ha
  rw [mem_nonresidues, ha] at hb
  norm_num at hb

private lemma sum_quadratic_difference {p : ℕ} [Fact p.Prime] {R : Type*} [Ring R]
    (f : ZMod p → R) :
    (∑ a : ZMod p, (quadratic a : R) * f a) =
      (∑ a ∈ residues p, f a) - ∑ a ∈ nonresidues p, f a := by
  rw [← sum_erase_add _ (fun a : ZMod p => (quadratic a : R) * f a) (mem_univ (0 : ZMod p)),
    quadraticChar_zero, 𝕓            , zero_mul, add_zero, ← residues_union,
    sum_union residues_disjoint, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  · exact sum_congr rfl fun a ha => by rw [mem_residues.mp ha, 𝓂           , one_mul]
  · exact sum_congr rfl fun a ha => by rw [mem_nonresidues.mp ha, 𝓜           , 𝓂           ,
      neg_one_mul]

private lemma sum_residues_zero {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (∑ a ∈ residues p, a) = 0 ∧ (∑ a ∈ nonresidues p, a) = 0 := by
  have h₁ : ∑ a : ZMod p, a = 0 := by
    simpa only [pow_one, 𝓚        ] using
      (FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) 1 (by rw [𝓚        ]; omega))
  have hadd : (∑ a ∈ residues p, a) + (∑ a ∈ nonresidues p, a) = 0 := by
    rw [← sum_union residues_disjoint, residues_union]
    simpa only [add_zero] using
      (sum_erase_add _ (fun a : ZMod p => a) (mem_univ (0 : ZMod p))).trans h₁
  have hsub : (∑ a ∈ residues p, a) - (∑ a ∈ nonresidues p, a) = 0 := by
    rw [← sum_quadratic_difference]
    simp_rw [quadraticChar_eq_pow_of_char_ne_two' (char_ne_two hp), ← pow_succ]
    have hodd := 𝔀.mp           ((Fact.out : p.Prime).odd_of_ne_two (by omega))
    have hp5 : 5 ≤ p := by omega
    exact FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) _ (by rw [𝓚        ]; omega)
  have h2 : (2 : ZMod p) ≠ 0 := 𝔰                (char_ne_two hp)
  have hr : 2 * (∑ a ∈ residues p, a) = 0 := by linear_combination hadd + hsub
  have hn : 2 * (∑ a ∈ nonresidues p, a) = 0 := by linear_combination hadd - hsub
  exact ⟨(mul_eq_zero.mp hr).resolve_left h2, (mul_eq_zero.mp hn).resolve_left h2⟩

private noncomputable def rootPolynomial {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p)) :
    ℂ[X] := ∏ a ∈ s, (X - C (root a))

private lemma rootPolynomial_monic {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p)) :
    (rootPolynomial s).Monic := monic_prod_X_sub_C root s

private lemma rootPolynomial_degree {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p)) :
    (rootPolynomial s).natDegree = s.card := by
  simp [rootPolynomial, natDegree_prod_of_monic, monic_X_sub_C]

private lemma rootPolynomial_dvd {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p))
    (f : ℂ[X]) (hf : ∀ a ∈ s, f.eval (root a) = 0) : rootPolynomial s ∣ f := by
  apply Ń                         
    ((pairwise_coprime_X_sub_C 𝓙                        ).set_pairwise _)
  exact fun a ha => dvd_iff_isRoot.mpr (hf a ha)

private lemma prod_root {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p)) :
    (∏ a ∈ s, root a) = root (∑ a ∈ s, a) := by
  induction s using 𝕝                   with
  | empty => simp
  | insert a s ha ih => rw [prod_insert ha, sum_insert ha, root.map_add_eq_mul, ih]

private lemma rootPolynomial_const {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p))
    (hs : ∑ a ∈ s, a = 0) : (rootPolynomial s).coeff 0 = (-1 : ℂ) ^ s.card := by
  rw [rootPolynomial, coeff_zero_prod]
  simp only [coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, prod_neg, prod_root, hs,
    AddChar.map_zero_eq_one, mul_one]

private lemma rootPolynomial_linear {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p))
    (hs : ∑ a ∈ s, a = 0) :
    (rootPolynomial s).coeff 1 = -(-1 : ℂ) ^ s.card * ∑ a ∈ s, root (-a) := by
  classical
  have hpoint (a : ZMod p) : root a * root (-a) = 1 := by
    rw [← root.map_add_eq_mul, add_neg_cancel, root.map_zero_eq_one]
  have hcoeff : (rootPolynomial s).derivative.coeff 0 = (rootPolynomial s).coeff 1 := by
    simp [coeff_derivative]
  rw [← hcoeff, rootPolynomial, derivative_prod_finset, 𝒱             ]
  simp only [finsetSum_coeff, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one,
    coeff_zero_prod, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub]
  apply sum_congr rfl
  intro a ha
  have he := prod_erase_mul s (fun a : ZMod p => -root a) ha
  have hfull : (∏ x ∈ s, -root x) = (-1 : ℂ) ^ s.card := by
    rw [prod_neg, prod_root, hs, root.map_zero_eq_one, mul_one]
  rw [hfull] at he
  calc
    ∏ x ∈ s.erase a, -root x =
        (∏ x ∈ s.erase a, -root x) * (-root a) * (-root (-a)) := by
      rw [mul_assoc, neg_mul_neg, hpoint, mul_one]
    _ = _ := by rw [he]; ring

private noncomputable def shiftedCharacter (p : ℕ) [Fact p.Prime] (k : ℕ) : ℂ[X] :=
  𝖞               p fun a =>
    (quadratic ((a.val : ZMod p) - (k : ZMod p)) : ℂ) + if a.val = k then gauss p else 0

private lemma root_pow {p : ℕ} [Fact p.Prime] (a : ZMod p) (j : ℕ) :
    root a ^ j = root ((j : ZMod p) * a) := by
  rw [← root.map_nsmul_eq_pow, nsmul_eq_mul]

private lemma shiftedCharacter_eval {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    {k : ℕ} (hk : k < p) (x : ZMod p) :
    (shiftedCharacter p k).eval (root x) =
      root x ^ k * ((quadratic x : ℂ) * gauss p + gauss p) := by
  classical
  rw [shiftedCharacter, ofFn_eq_sum_monomial, eval_finsetSum]
  simp only [eval_monomial, add_mul, sum_add_distrib, ite_mul, zero_mul]
  have hk' : ∑ a : Fin p, (if a.val = k then gauss p * root x ^ a.val else 0) =
      gauss p * root x ^ k := by
    rw [sum_eq_single (⟨k, hk⟩ : Fin p)]
    · simp
    · intro a _ hne
      exact if_neg fun ha => hne (Fin.ext ha)
    · simp
  rw [hk', mul_add, mul_comm (root x ^ k) (gauss p), add_left_inj]
  simp_rw [root_pow]
  let e : Fin p ≃ ZMod p :=
    { toFun := fun a => a.val
      invFun := fun a => ⟨a.val, a.val_lt⟩
      left_inv := fun a => Fin.ext (𝔓                      a.isLt)
      right_inv := 𝒯                     }
  have hsum : (∑ a : Fin p, (quadratic ((a.val : ZMod p) - (k : ZMod p)) : ℂ) *
      root ((a.val : ZMod p) * x)) =
      ∑ a : ZMod p, (quadratic (a - (k : ZMod p)) : ℂ) * root (a * x) :=
    e.sum_comp (fun a : ZMod p => (quadratic (a - (k : ZMod p)) : ℂ) * root (a * x))
  rw [hsum]
  rw [← Equiv.sum_comp (Equiv.addRight (k : ZMod p))
    (fun a : ZMod p => (quadratic (a - (k : ZMod p)) : ℂ) * root (a * x))]
  change (∑ a : ZMod p, (quadratic (a + (k : ZMod p) - (k : ZMod p)) : ℂ) *
    root ((a + (k : ZMod p)) * x)) = _
  simp only [add_sub_cancel_right, add_mul, AddChar.map_add_eq_mul]
  rw [← sum_gauss_shift hp x, 𝒱             ]
  exact sum_congr rfl fun a _ => by ring

private lemma eval_sum_fin {n : ℕ} (f : ℂ[X]) (hf : f.natDegree < n) (x : ℂ) :
    f.eval x = ∑ j : Fin n, f.coeff j * x ^ j.val := by
  rw [eval_eq_sum_range' hf]
  exact (Fin.sum_univ_eq_sum_range (fun j : ℕ => f.coeff j * x ^ j) n).symm

private noncomputable def coefficientMatrix {n : ℕ} (f : Fin n → ℂ[X]) :
    Matrix (Fin n) (Fin n) ℂ := 𝓊         fun i j => (f i).coeff j

private lemma coeffMatrix_mul_vandermonde {n : ℕ} (f : Fin n → ℂ[X])
    (hf : ∀ i, (f i).natDegree < n) (x : Fin n → ℂ) :
    coefficientMatrix f * (𝓔                  x)ᵀ =
      𝓊         (fun i j => (f i).eval (x j)) := by
  ext i j
  simpa only [𝓯               , coefficientMatrix, 𝓋              , Ī                     ,
    𝓱                       ] using (eval_sum_fin (f i) (hf i) (x j)).symm

private lemma filled_last_row_det {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hzero : ∀ j : Fin n, M (Fin.last n) j.castSucc = 0)
    (hone : M (Fin.last n) (Fin.last n) = 1) :
    M.det = (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [ı                   M (Fin.last n), sum_eq_single (Fin.last n)]
  · rw [hone, Fin.succAbove_last, ← two_mul, pow_mul]
    norm_num
  · intro j _ hj
    have hlt : j.val < n := by
      have h := j.isLt
      by_contra! h'
      exact hj (Fin.ext (by simp only [Fin.val_last]; omega))
    rw [show j = (⟨j.val, hlt⟩ : Fin n).castSucc from rfl, hzero, mul_zero, zero_mul]
  · simp

private lemma det_two_blocks {l r : ℕ} (M : Matrix (Fin (l + r)) (Fin (l + r)) ℂ)
    (hz : (∀ (i : Fin l) (j : Fin r), M (i.castAdd r) (Fin.natAdd l j) = 0) ∨
      (∀ (i : Fin r) (j : Fin l), M (Fin.natAdd l i) (j.castAdd r) = 0)) :
    M.det = (M.submatrix (Fin.castAdd r) (Fin.castAdd r)).det *
      (M.submatrix (Fin.natAdd l) (Fin.natAdd l)).det := by
  let e : Fin l ⊕ Fin r ≃ Fin (l + r) := finSumFinEquiv
  let N := M.submatrix e e
  change M.det = N.toBlocks₁₁.det * N.toBlocks₂₂.det
  rw [← 𝔫                               e M]
  change N.det = _
  rcases hz with h | h
  · have hh : N.toBlocks₁₂ = 0 := by
      ext i j
      exact h i j
    conv_lhs => rw [← 𝔹                          N, hh, Matrix.det_fromBlocks_zero₁₂]
  · have hh : N.toBlocks₂₁ = 0 := by
      ext i j
      exact h i j
    conv_lhs => rw [← 𝔹                          N, hh, Matrix.det_fromBlocks_zero₂₁]

private lemma det_high_coeff_mul {m : ℕ} (B : ℂ[X]) (hB : B.Monic)
    (hBn : B.natDegree = 2 + m) (q : Fin (m + 1) → ℂ[X])
    (hq : ∀ i, (q i).natDegree ≤ 2 + m) :
    (𝓊         (fun i j : Fin (m + 1) => (B * q i).coeff (2 + m + (j.val + 2)))).det =
      (𝓊         (fun i j : Fin (m + 1) => (q i).coeff (j.val + 2))).det := by
  let T : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    𝓊         fun i j => B.coeff (2 + m + j.val - i.val)
  have hT : T.det = 1 := by
    rw [ĵ                               T]
    · have hdiag (i : Fin (m + 1)) : T i i = 1 := by
        change B.coeff (2 + m + i.val - i.val) = 1
        rw [𝓪                 , ← hBn, coeff_natDegree, hB.leadingCoeff]
      simp [hdiag]
    · intro i j hij
      change B.coeff (2 + m + j.val - i.val) = 0
      have hh : i.val < j.val := hij
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hmul :
      (𝓊         (fun i j : Fin (m + 1) => (B * q i).coeff (2 + m + (j.val + 2)))) =
        𝓊         (fun i j : Fin (m + 1) => (q i).coeff (j.val + 2)) * T := by
    ext i j
    simp only [𝓯               , 𝓋              , T]
    conv_lhs =>
      rw [(q i).as_sum_range_C_mul_X_pow' (n := m + 3) (by have := hq i; omega)]
    rw [mul_sum, finsetSum_coeff, ← Fin.sum_univ_eq_sum_range]
    let f : Fin (m + 3) → ℂ := fun k =>
      (B * (C ((q i).coeff k.val) * X ^ k.val)).coeff (2 + m + (j.val + 2))
    change (∑ k, f k) = _
    have hs : (∑ k, f k) =
        f 0 + (f (0 : Fin (m + 2)).succ + ∑ k : Fin (m + 1), f k.succ.succ) :=
      (Fin.sum_univ_succ f).trans
        (congrArg (f 0 + ·) (Fin.sum_univ_succ (fun k : Fin (m + 2) => f k.succ)))
    rw [hs]
    simp only [f, Fin.val_zero, Fin.val_succ]
    have hcoeff (k : ℕ) (hk : k ≤ 2 + m + (j.val + 2)) :
        (B * (C ((q i).coeff k) * X ^ k)).coeff (2 + m + (j.val + 2)) =
          (q i).coeff k * B.coeff (2 + m + (j.val + 2) - k) := by
      rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow', if_pos hk]
    rw [hcoeff 0 (by omega), hcoeff 1 (by omega),
      coeff_eq_zero_of_natDegree_lt (p := B) (n := 2 + m + (j.val + 2) - 0) (by omega),
      coeff_eq_zero_of_natDegree_lt (p := B) (n := 2 + m + (j.val + 2) - 1) (by omega)]
    simp only [mul_zero, zero_add]
    exact sum_congr rfl fun k _ => by
      have hk : k.val < m + 1 := k.isLt
      rw [hcoeff _ (by omega)]
      congr 2
      omega
  rw [hmul, 𝔵             , hT, mul_one]

private lemma det_coefficients_eval {n : ℕ} (q : Fin (n + 1) → ℂ[X])
    (hq : ∀ i, (q i).natDegree < n + 1) (x : Fin n → ℂ)
    (hzero : ∀ j, (q (Fin.last n)).eval (x j) = 0)
    (hone : (q (Fin.last n)).coeff n = 1) :
    (coefficientMatrix q).det * (𝓔                  x).det =
      (𝓊         (fun i j => (q i.castSucc).eval (x j) :
        Matrix (Fin n) (Fin n) ℂ)).det := by
  let V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := 𝓊         fun i j =>
    Fin.lastCases (if i = Fin.last n then 1 else 0) (fun j : Fin n => x j ^ i.val) j
  have hV : V.det = (𝓔                  x).det := by
    rw [← 𝕖                    V, filled_last_row_det]
    · congr 1
      ext i j
      simp [V, 𝓱                       ]
    · intro j
      simp [V, Fin.castSucc_ne_last]
    · simp [V]
  let E := coefficientMatrix q * V
  have hE (i : Fin (n + 1)) (j : Fin n) : E i j.castSucc = (q i).eval (x j) := by
    simpa [E, 𝓯               , V, coefficientMatrix] using
      (eval_sum_fin (q i) (hq i) (x j)).symm
  have hlast (i : Fin (n + 1)) : E i (Fin.last n) = (q i).coeff n := by
    simp [E, 𝓯               , coefficientMatrix, V, mul_ite]
  rw [← hV, ← 𝔵             ]
  change E.det = _
  rw [filled_last_row_det E (fun j => (hE _ j).trans (hzero j))
    ((hlast _).trans hone)]
  congr 1
  ext i j
  exact hE i.castSucc j

private lemma natDegree_sub_leading {n : ℕ} (hn : 0 < n) {A P : ℂ[X]} (hA : A.Monic)
    (hAn : A.natDegree = n) (hP : P.natDegree ≤ n) :
    (P - C (P.coeff n) * A).natDegree < n := by
  rw [Nat.lt_iff_le_pred hn, natDegree_le_iff_coeff_eq_zero]
  intro j hj
  have hj' : n ≤ j := by omega
  rcases hj'.eq_or_lt with rfl | hj'
  · rw [coeff_sub, coeff_C_mul, ← hAn, coeff_natDegree, hA.leadingCoeff, mul_one, sub_self]
  · rw [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hP.trans_lt hj'),
      coeff_eq_zero_of_natDegree_lt (hAn.trans_lt hj'), mul_zero, sub_zero]

private lemma rootPolynomial_eval {p : ℕ} [Fact p.Prime] (s : Finset (ZMod p)) (x : ℂ) :
    (rootPolynomial s).eval x = ∏ a ∈ s, (x - root a) := by
  simp only [rootPolynomial, eval_prod, eval_sub, eval_X, eval_C]

private lemma rootPolynomial_eval_at_mem {p : ℕ} [Fact p.Prime] {s : Finset (ZMod p)}
    {a : ZMod p} (ha : a ∈ s) : (rootPolynomial s).eval (root a) = 0 := by
  rw [rootPolynomial_eval]
  exact prod_eq_zero ha (sub_self _)

private lemma rootPolynomial_mul {p : ℕ} [Fact p.Prime] :
    rootPolynomial (residues p) * rootPolynomial (nonresidues p) = cyclotomic p ℂ := by
  rw [rootPolynomial, rootPolynomial, ← prod_union residues_disjoint, ← rootPolynomial,
    residues_union]
  let s := (univ : Finset (ZMod p)).erase 0
  change rootPolynomial s = _
  symm
  refine eq_of_monic_of_dvd_of_natDegree_le (rootPolynomial_monic s) (cyclotomic.monic p ℂ)
    (rootPolynomial_dvd s _ (fun a ha => ?_)) ?_
  · have ha' : a ≠ 0 := (mem_erase.mp ha).1
    have hz : root a ≠ 1 := fun h =>
      ha' (𝓙                         (h.trans (root.map_zero_eq_one).symm))
    have hpw : root a ^ p = 1 := by rw [root_pow, 𝓭                , zero_mul,
      AddChar.map_zero_eq_one]
    rw [cyclotomic_prime, eval_geom_sum]
    exact (mul_eq_zero.mp (by rw [geom_sum_mul, hpw, sub_self])).resolve_right (sub_ne_zero.mpr hz)
  · rw [rootPolynomial_degree, natDegree_cyclotomic, Nat.totient_prime (Fact.out : p.Prime)]
    simp [s, card_erase_of_mem]

private lemma sign_reverse (n : ℕ) :
    ((Equiv.Perm.sign (@Fin.revPerm n) : ℤˣ) : ℤ) = (-1 : ℤ) ^ (n * (n - 1) / 2) := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio]
  have hh (j : Fin n) : (∏ i ∈ Iio j, (if Fin.revPerm i < Fin.revPerm j
      then (1 : ℤˣ) else -1)) = (-1 : ℤˣ) ^ j.val := by
    rw [← Fin.card_Iio j, ← prod_const]
    exact prod_congr rfl fun i hi => if_neg (not_lt_of_ge
      (Fin.rev_le_rev.mpr (le_of_lt (mem_Iio.mp hi))))
  simp only [hh, prod_pow_eq_pow_sum, Units.val_pow_eq_pow_val, Units.coe_neg_one]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => j) n, sum_range_id]

private lemma corner_matrix {p m : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hn : (p - 1) / 2 = 2 + m) :
    let A := rootPolynomial (residues p)
    let B := rootPolynomial (nonresidues p)
    let D := B - A
    let E := X * D - C (gauss p) * A
    D.natDegree < 2 + m ∧ E.natDegree < 2 + m ∧
      (𝓊         (fun i j : Fin 2 => (if i.val = 0 then D else E).coeff j)).det =
        (quadratic (-1 : ZMod p) : ℂ) * gauss p ^ 2 := by
  dsimp only
  let A := rootPolynomial (residues p)
  let B := rootPolynomial (nonresidues p)
  let D := B - A
  let E := X * D - C (gauss p) * A
  change D.natDegree < 2 + m ∧ E.natDegree < 2 + m ∧
    (𝓊         (fun i j : Fin 2 => (if i.val = 0 then D else E).coeff j)).det = _
  obtain ⟨hr, hs⟩ := cards_residues hp
  obtain ⟨hrsum, hssum⟩ := sum_residues_zero hp
  have hAn : A.natDegree = 2 + m := (rootPolynomial_degree _).trans (hr.trans hn)
  have hBn : B.natDegree = 2 + m := (rootPolynomial_degree _).trans (hs.trans hn)
  have hBcoeff : B.coeff (2 + m) = 1 := by
    rw [← hBn, coeff_natDegree, (rootPolynomial_monic _).leadingCoeff]
  have hD : D.natDegree < 2 + m := by
    simpa only [D, hBcoeff, C_1, one_mul] using
      natDegree_sub_leading (by omega) (rootPolynomial_monic _) hAn hBn.le
  have hDtop : D.coeff (1 + m) = gauss p := by
    have hr' : (residues p).card - 1 = 1 + m := by omega
    have hs' : (nonresidues p).card - 1 = 1 + m := by omega
    have hcoeffA := prod_X_sub_C_coeff_card_pred (residues p) root (by omega)
    have hcoeffB := prod_X_sub_C_coeff_card_pred (nonresidues p) root (by omega)
    rw [hr'] at hcoeffA
    rw [hs'] at hcoeffB
    unfold D
    rw [coeff_sub, show B.coeff (1 + m) = _ from hcoeffB,
      show A.coeff (1 + m) = _ from hcoeffA, neg_sub_neg]
    simpa only [gauss, gaussSum, MulChar.ringHomComp_apply, 𝓲                  ] using
      (sum_quadratic_difference (fun a : ZMod p => root a)).symm
  have hE : E.natDegree < 2 + m := by
    have hXD : (X * D).natDegree ≤ 2 + m :=
      (natDegree_mul_le.trans (by rw [natDegree_X]; omega))
    have hcoeff : (X * D).coeff (2 + m) = gauss p := by
      rw [show 2 + m = (1 + m) + 1 by omega, coeff_X_mul, hDtop]
    simpa only [E, hcoeff] using
      natDegree_sub_leading (by omega) (rootPolynomial_monic _) hAn hXD
  refine ⟨hD, hE, ?_⟩
  have ha0 : A.coeff 0 = (-1 : ℂ) ^ (2 + m) :=
    (rootPolynomial_const _ hrsum).trans (by rw [hr, hn])
  have hb0 : B.coeff 0 = (-1 : ℂ) ^ (2 + m) :=
    (rootPolynomial_const _ hssum).trans (by rw [hs, hn])
  have hd0 : D.coeff 0 = 0 := by simp [D, ha0, hb0]
  have hd1 : D.coeff 1 =
      (-1 : ℂ) ^ (2 + m) * ((quadratic (-1 : ZMod p) : ℂ) * gauss p) := by
    have hh := sum_quadratic_difference (fun a : ZMod p => root (a * (-1)))
    rw [sum_gauss_shift hp] at hh
    simp only [mul_neg, mul_one] at hh
    unfold D
    rw [coeff_sub, rootPolynomial_linear _ hssum, rootPolynomial_linear _ hrsum,
      hr, hs, hn, hh]
    ring
  have he0 : E.coeff 0 = -gauss p * (-1 : ℂ) ^ (2 + m) := by
    simp [E, coeff_sub, mul_coeff_zero, ha0]
  rw [Ķ                 ]
  simp only [𝓋              , Fin.val_zero, Fin.val_one, 𝖊              , if_true, if_false,
    hd0, hd1, he0, zero_mul, zero_sub]
  have hsign : (-1 : ℂ) ^ (2 + m) * (-1 : ℂ) ^ (2 + m) = 1 := by
    rw [← mul_pow]
    norm_num
  linear_combination
    ((quadratic (-1 : ZMod p) : ℂ) * gauss p ^ 2) * hsign

private noncomputable def legendreMatrix (p m : ℕ) [Fact p.Prime] :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := 𝓊         fun i j =>
  if i.val = 0 then 1
  else (quadratic (((i.val + 1 + (j.val + 1) : ℕ) : ZMod p)) : ℂ)

private lemma cast_detS {p m : ℕ} [Fact p.Prime] (hp : (p - 3) / 2 = m + 1) :
    (detS p : ℂ) = (legendreMatrix p m).det := by
  unfold detS
  rw [hp]
  change (𝓛               ℂ) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [legendreMatrix, RingHom.mapMatrix_apply, ĭ               , 𝓋              ,
    ← jacobiSym.legendreSym.to_jacobiSym p, 𝓲                  , legendreSym]
  split_ifs <;> push_cast <;> rfl

private lemma weighted_determinant {p m : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hm : p = 2 * (2 + m) + 1) :
    ((-1 : ℂ) ^ ((m + 1) * m / 2) * (detS p : ℂ)) *
        (∏ a ∈ residues p, (rootPolynomial (nonresidues p)).eval (root a)) =
      (quadratic (-1 : ZMod p) : ℂ) * gauss p ^ 2 * (2 * gauss p) ^ m := by
  classical
  let n := 2 + m
  let A := rootPolynomial (residues p)
  let B := rootPolynomial (nonresidues p)
  have hn : (p - 1) / 2 = n := by dsimp [n]; omega
  obtain ⟨hpos, hneg⟩ := cards_residues hp
  have hAn : A.natDegree = n := (rootPolynomial_degree _).trans (hpos.trans hn)
  have hBn : B.natDegree = n := (rootPolynomial_degree _).trans (hneg.trans hn)
  have hB : B.Monic := rootPolynomial_monic _
  have hA : A.Monic := rootPolynomial_monic _
  have hsplit : 2 + (m + 1) = n + 1 := by dsimp [n]; omega
  let q : Fin (n + 1) → ℂ[X] := Fin.lastCases A fun i : Fin n =>
    if i.val < 2 then X ^ i.val else shiftedCharacter p i.val /ₘ B
  have hqmul (k : ℕ) (hk : k < p) : B * (shiftedCharacter p k /ₘ B) =
      shiftedCharacter p k := by
    have hdvd : B ∣ shiftedCharacter p k := by
      apply rootPolynomial_dvd
      intro a ha
      rw [shiftedCharacter_eval hp hk, mem_nonresidues.mp ha, 𝓜           , 𝓂           ]
      ring
    have hh := modByMonic_add_div (shiftedCharacter p k) B
    rwa [(modByMonic_eq_zero_iff_dvd hB).2 hdvd, zero_add] at hh
  have hq : ∀ i, (q i).natDegree < n + 1 := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simpa only [q, Fin.lastCases_last, hAn] using 𝖈                n
    · simp only [q, Fin.lastCases_castSucc]
      split
      · rw [natDegree_X_pow]
        exact i.isLt.trans (𝖈                _)
      · rw [natDegree_divByMonic _ hB, hBn]
        have hh : (shiftedCharacter p i.val).natDegree < p :=
          ofFn_natDegree_lt (by omega) _
        dsimp [n] at *
        omega
  let e : Fin n ≃ residues p := (ŋ                       (hpos.trans hn)).symm
  let x (i : Fin n) : ℂ := root (e i).val
  have hAx (i : Fin n) : A.eval (x i) = 0 :=
    rootPolynomial_eval_at_mem (e i).property
  have hV : (𝓔                  x).det ≠ 0 :=
    į.mpr                                 
      (𝓙.comp                         (Subtype.val_injective.comp e.injective))
  have hq_eval := det_coefficients_eval q hq x
    (by simpa only [q, Fin.lastCases_last] using hAx)
    (by simp only [q, Fin.lastCases_last]; rw [← hAn, coeff_natDegree, hA.leadingCoeff])
  let Q : Fin (m + 1) → ℂ[X] := fun i =>
    q (Fin.cast hsplit (Fin.natAdd 2 i))
  have hC : (coefficientMatrix q).det =
      (𝓊         (fun i j : Fin (m + 1) => (Q i).coeff (j.val + 2))).det := by
    let M := (coefficientMatrix q).submatrix (finCongr hsplit) (finCongr hsplit)
    have hfirst (i : Fin 2) : q (finCongr hsplit (i.castAdd (m + 1))) = X ^ i.val := by
      have hlt : i.val < n := by have := i.isLt; dsimp [n]; omega
      have he : finCongr hsplit (i.castAdd (m + 1)) = (⟨i.val, hlt⟩ : Fin n).castSucc :=
        Fin.ext rfl
      rw [he]
      simp only [q, Fin.lastCases_castSucc, if_pos i.isLt]
    have hz (i : Fin 2) (j : Fin (m + 1)) :
        M (i.castAdd (m + 1)) (Fin.natAdd 2 j) = 0 := by
      change (q (finCongr hsplit (i.castAdd (m + 1)))).coeff (2 + j.val) = 0
      rw [hfirst, coeff_X_pow, if_neg (by have := i.isLt; omega)]
    have hleft : M.submatrix (Fin.castAdd (m + 1)) (Fin.castAdd (m + 1)) = 1 := by
      ext i j
      change (q (finCongr hsplit (i.castAdd (m + 1)))).coeff j.val = _
      rw [hfirst, coeff_X_pow, 𝕲               ]
      simp [Fin.ext_iff, eq_comm]
    rw [← 𝔫                               (finCongr hsplit) (coefficientMatrix q)]
    change M.det = _
    rw [det_two_blocks M (Or.inl hz), hleft, Ĵ             , one_mul]
    congr 1
    ext i j
    change (Q i).coeff (2 + j.val) = (Q i).coeff (j.val + 2)
    rw [Nat.add_comm]
  have hmatrix :
      (𝓊         (fun i j : Fin (m + 1) => (B * Q i).coeff (n + (j.val + 2)))) =
        (legendreMatrix p m).submatrix Fin.rev id := by
    ext i j
    have hi := i.isLt
    have hj := j.isLt
    let t := n + (j.val + 2)
    have ht : t < p := by dsimp [t, n]; omega
    have hrev : i.rev.val = m - i.val := by
      simp only [Fin.val_rev]
      omega
    change (B * Q i).coeff t =
      if i.rev.val = 0 then 1 else
        (quadratic (((i.rev.val + 1 + (j.val + 1) : ℕ) : ZMod p)) : ℂ)
    by_cases h : i.rev.val = 0
    · have he : Fin.cast hsplit (Fin.natAdd 2 i) = Fin.last n := by
        apply Fin.ext
        simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_last]
        dsimp [n]
        omega
      rw [if_pos h]
      dsimp only [Q]
      rw [he]
      simp only [q, Fin.lastCases_last]
      rw [mul_comm, rootPolynomial_mul, cyclotomic_prime, finsetSum_coeff]
      simp only [coeff_X_pow]
      rw [sum_eq_single_of_mem t (mem_range.mpr ht)]
      · simp
      · intro k _ hne
        exact if_neg hne.symm
    · have hk : 2 + i.val < n := by dsimp [n]; omega
      have he : Fin.cast hsplit (Fin.natAdd 2 i) = (⟨2 + i.val, hk⟩ : Fin n).castSucc :=
        Fin.ext rfl
      rw [if_neg h]
      dsimp only [Q]
      rw [he]
      simp only [q, Fin.lastCases_castSucc, if_neg (show ¬ 2 + i.val < 2 by omega)]
      rw [hqmul _ (by omega)]
      unfold shiftedCharacter
      rw [ofFn_coeff_eq_val_of_lt _ ht, if_neg (by dsimp [t, n]; omega), add_zero,
        ← 𝔗            (by dsimp [t, n]; omega)]
      congr 3
      dsimp [t, n]
      omega
  have hqdet : (coefficientMatrix q).det =
      (-1 : ℂ) ^ ((m + 1) * m / 2) * (detS p : ℂ) := by
    rw [hC, ← det_high_coeff_mul B hB hBn Q (fun i => Nat.le_of_lt_succ (hq _)),
      hmatrix]
    change ((legendreMatrix p m).submatrix Fin.revPerm id).det = _
    rw [ĳ                 , sign_reverse, 𝔘           , 𝓜           , 𝓂           ,
      show m + 1 - 1 = m by omega, cast_detS (by omega : (p - 3) / 2 = m + 1)]
  let D := B - A
  let E := X * D - C (gauss p) * A
  let w : Fin n → ℂ[X] := fun i =>
    if i.val = 0 then D else if i.val = 1 then E else C (2 * gauss p) * X ^ i.val
  obtain ⟨hD, hE, hcorner⟩ := corner_matrix hp hn
  have hw (i : Fin n) : (w i).natDegree < n := by
    unfold w
    split
    · exact hD
    · split
      · exact hE
      · exact (natDegree_C_mul_le _ _).trans_lt ((natDegree_X_pow _).trans_lt i.isLt)
  have hwdet : (coefficientMatrix w).det =
      (quadratic (-1 : ZMod p) : ℂ) * gauss p ^ 2 * (2 * gauss p) ^ m := by
    have hwzero (i : Fin m) (j : Fin 2) :
        coefficientMatrix w (Fin.natAdd 2 i) (j.castAdd m) = 0 := by
      change (if 2 + i.val = 0 then D else if 2 + i.val = 1 then E
        else C (2 * gauss p) * X ^ (2 + i.val)).coeff j.val = 0
      rw [if_neg (by omega), if_neg (by omega), coeff_C_mul, coeff_X_pow,
        if_neg (by have := j.isLt; omega), mul_zero]
    rw [det_two_blocks (coefficientMatrix w) (Or.inr hwzero)]
    have hleft : (coefficientMatrix w).submatrix (Fin.castAdd m) (Fin.castAdd m) =
        𝓊         (fun i j : Fin 2 => (if i.val = 0 then D else E).coeff j) := by
      ext i j
      have hi := i.isLt
      simp only [coefficientMatrix, 𝕎                     , 𝓋              , w, Fin.val_castAdd]
      split_ifs <;> first | rfl | omega
    have hright : (coefficientMatrix w).submatrix (Fin.natAdd 2) (Fin.natAdd 2) =
        𝔐               (fun _ : Fin m => 2 * gauss p) := by
      ext i j
      simp only [𝕎                     , coefficientMatrix, 𝓋              , w, Fin.val_natAdd,
        𝕕                    ]
      rw [if_neg (by omega), if_neg (by omega), coeff_C_mul, coeff_X_pow]
      simp [Fin.ext_iff, eq_comm]
    rw [hleft, show (𝓊         (fun i j : Fin 2 =>
      (if i.val = 0 then D else E).coeff j)).det = _ from hcorner,
      hright, 𝔞                  ]
    simp
  have heval (i j : Fin n) : (q i.castSucc).eval (x j) * B.eval (x j) = (w i).eval (x j) := by
    simp only [q, Fin.lastCases_castSucc, w]
    by_cases hi : i.val = 0
    · simp [hi, D, hAx]
    by_cases hi' : i.val = 1
    · simp [hi', D, E, hAx]
    have hlt : ¬ i.val < 2 := by omega
    have hik : i.val < p := by have := i.isLt; dsimp [n] at *; omega
    rw [if_neg hi, if_neg hi', if_neg hlt, mul_comm,
      ← eval_mul, hqmul _ hik]
    have hj : quadratic (e j).val = 1 := mem_residues.mp (e j).property
    simp only [x, shiftedCharacter_eval hp hik, hj, 𝓂           , one_mul, eval_mul, eval_C,
      eval_X_pow]
    ring
  let V := 𝓔                  x
  let L : Matrix (Fin n) (Fin n) ℂ := 𝓊         fun i j => (q i.castSucc).eval (x j)
  let G := 𝔐               fun j : Fin n => B.eval (x j)
  have hmg : L * G = coefficientMatrix w * Vᵀ := by
    rw [coeffMatrix_mul_vandermonde w hw x]
    ext i j
    simpa only [L, G, Ĭ                  , 𝓋              ] using heval i j
  have hh := congrArg ķ          hmg
  simp only [𝔵             , 𝕖                   ] at hh
  change L.det * G.det = (coefficientMatrix w).det * (𝓔                  x).det at hh
  rw [← hq_eval, mul_right_comm] at hh
  have hc := mul_right_cancel₀ hV hh
  rw [hqdet, hwdet] at hc
  dsimp only [G] at hc
  rw [𝔞                  ] at hc
  change _ * (∏ i : Fin n, B.eval (root (e i).val)) = _ at hc
  rw [Equiv.prod_comp e (fun a : residues p => B.eval (root a.val)),
    ← Ł                   (residues p) (fun _ => Iff.rfl)
      (fun a : ZMod p => B.eval (root a))] at hc
  exact hc

private def differenceResidues (p : ℕ) [Fact p.Prime] : Finset (ZMod p) :=
  (nonresidues p).filter fun b => quadratic (b - 1) = 1

private lemma card_differenceResidues {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    4 * ((differenceResidues p).card : ℤ) = (p : ℤ) - quadratic (-1 : ZMod p) := by
  let W (b : ZMod p) : ℤ := (1 - quadratic b) * (1 + quadratic (b - 1))
  have hχ := quadraticChar_sum_zero (F := ZMod p) (char_ne_two hp)
  have hχ' : (∑ b : ZMod p, quadratic (b - 1)) = 0 := by
    exact (Equiv.sum_comp (Equiv.subRight (1 : ZMod p)) quadratic).trans hχ
  have hc : quadratic (-1 : ZMod p) * quadratic (-1 : ZMod p) = 1 := by
    simpa only [pow_two] using (quadraticChar_sq_one (F := ZMod p) (neg_ne_zero.mpr one_ne_zero))
  have hj : jacobiSum (quadratic (p := p)) quadratic = -quadratic (-1 : ZMod p) := by
    simpa only [(quadraticChar_isQuadratic (ZMod p)).inv] using
      jacobiSum_nontrivial_inv (quadraticChar_ne_one (F := ZMod p) (char_ne_two hp))
  have hJ : (∑ b : ZMod p, quadratic b * quadratic (b - 1)) = -1 := by
    calc
      (∑ b : ZMod p, quadratic b * quadratic (b - 1)) =
          quadratic (-1 : ZMod p) * jacobiSum quadratic quadratic := by
        change _ = quadratic (-1 : ZMod p) *
          (∑ b : ZMod p, quadratic b * quadratic (1 - b))
        rw [mul_sum]
        apply sum_congr rfl
        intro b _
        rw [show b - 1 = (-1) * (1 - b) by ring, map_mul]
        ring
      _ = -1 := by rw [hj, mul_neg, hc]
  have hsum : ∑ b : ZMod p, W b = (p : ℤ) + 1 := by
    calc
      _ = ∑ b : ZMod p, (1 + quadratic (b - 1) - quadratic b -
          quadratic b * quadratic (b - 1)) := by
        exact sum_congr rfl fun b _ => by dsimp [W]; ring
      _ = _ := by
        rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, hχ, hχ', hJ, add_zero,
          sub_zero, sum_const, card_univ, 𝓚        ]
        simp
  let s := ((univ : Finset (ZMod p)).erase 0).erase 1
  have hsum' : (∑ b ∈ s, W b) = (p : ℤ) - quadratic (-1 : ZMod p) := by
    have h₀ := sum_erase_add (univ : Finset (ZMod p)) W (mem_univ 0)
    have h₁ := sum_erase_add ((univ : Finset (ZMod p)).erase 0) W
      (show (1 : ZMod p) ∈ (univ : Finset (ZMod p)).erase 0 by simp)
    have hW0 : W 0 = 1 + quadratic (-1 : ZMod p) := by simp [W]
    have hW1 : W 1 = 0 := by simp [W]
    rw [hsum, hW0] at h₀
    rw [hW1, add_zero] at h₁
    change (∑ b ∈ s, W b) = _ at h₁
    omega
  have hmem {b : ZMod p} : b ∈ differenceResidues p ↔
      quadratic b = -1 ∧ quadratic (b - 1) = 1 := by
    simp only [differenceResidues, mem_filter, mem_nonresidues]
  have hsubset : differenceResidues p ⊆ s := by
    intro b hb
    obtain ⟨hb0, hb1⟩ := hmem.mp hb
    simp only [s, mem_erase, mem_univ, and_true]
    exact ⟨fun h => by subst b; norm_num at hb0, fun h => by subst b; norm_num at hb0⟩
  calc
    4 * ((differenceResidues p).card : ℤ) =
        ∑ _b ∈ differenceResidues p, (4 : ℤ) := by simp [mul_comm]
    _ = ∑ b ∈ differenceResidues p, W b := by
      apply sum_congr rfl
      intro b hb
      obtain ⟨hb0, hb1⟩ := hmem.mp hb
      dsimp only [W]
      rw [hb0, hb1]
      norm_num
    _ = ∑ b ∈ s, W b := by
      apply sum_subset hsubset
      intro b hb hnb
      simp only [s, mem_erase, mem_univ, and_true] at hb
      rcases quadraticChar_dichotomy hb.2 with h | h
      · dsimp only [W]
        rw [h, sub_self, zero_mul]
      · have hb' : b - 1 ≠ 0 := sub_ne_zero.mpr hb.1
        have h' := (quadraticChar_dichotomy hb').resolve_left
          (fun h₁ => hnb (hmem.mpr ⟨h, h₁⟩))
        dsimp only [W]
        rw [h', add_neg_cancel, mul_zero]
    _ = _ := hsum'

private lemma mixed_root_product {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    let c := (differenceResidues p).card
    let n := (p - 1) / 2
    (∏ a ∈ residues p, (rootPolynomial (nonresidues p)).eval (root a)) =
      (rootPolynomial (residues p)).eval 1 ^ c *
        (rootPolynomial (nonresidues p)).eval 1 ^ (n - c) := by
  classical
  obtain ⟨hr, hn⟩ := cards_residues hp
  let A := rootPolynomial (residues p)
  let B := rootPolynomial (nonresidues p)
  let c := (differenceResidues p).card
  change (∏ a ∈ residues p, B.eval (root a)) = A.eval 1 ^ c * B.eval 1 ^ ((p - 1) / 2 - c)
  have hprod (a : ZMod p) (ha : a ∈ residues p) :
      B.eval (root a) = root a ^ ((p - 1) / 2) *
        ∏ b ∈ nonresidues p, (1 - root (a * (b - 1))) := by
    have ha' := mem_residues.mp ha
    have hne : a ≠ 0 := by intro h; rw [h, quadraticChar_zero] at ha'; norm_num at ha'
    rw [show B.eval (root a) = ∏ b ∈ nonresidues p, (root a - root b) from
      rootPolynomial_eval _ _]
    have hbij : (∏ b ∈ nonresidues p, (root a - root (a * b))) =
        ∏ b ∈ nonresidues p, (root a - root b) := by
      apply 𝓹                 (Equiv.mulLeft₀ a hne)
      · intro b
        change b ∈ nonresidues p ↔ a * b ∈ nonresidues p
        rw [mem_nonresidues, mem_nonresidues, map_mul, ha', one_mul]
      · intros
        rfl
    rw [← hbij, ← hn, ← prod_const, ← prod_mul_distrib]
    apply prod_congr rfl
    intro b _
    rw [mul_sub, mul_one, ← AddChar.map_add_eq_mul, show a + a * (b - 1) = a * b by ring]
  have hprod₀ : (∏ a ∈ residues p, root a ^ ((p - 1) / 2)) = 1 := by
    rw [prod_pow, prod_root, (sum_residues_zero hp).1, AddChar.map_zero_eq_one, one_pow]
  calc
    (∏ a ∈ residues p, B.eval (root a)) =
        ∏ a ∈ residues p, root a ^ ((p - 1) / 2) *
          ∏ b ∈ nonresidues p, (1 - root (a * (b - 1))) :=
      prod_congr rfl hprod
    _ = ∏ b ∈ nonresidues p, ∏ a ∈ residues p, (1 - root (a * (b - 1))) := by
      rw [prod_mul_distrib, hprod₀, one_mul, Ņ               ]
    _ = A.eval 1 ^ c * B.eval 1 ^ ((p - 1) / 2 - c) := by
      let f (b : ZMod p) := ∏ a ∈ residues p, (1 - root (a * (b - 1)))
      let P (b : ZMod p) : Prop := quadratic (b - 1) = 1
      let r := (nonresidues p).filter P
      let s := (nonresidues p).filter fun b => ¬ P b
      change (∏ b ∈ nonresidues p, f b) = _
      rw [← prod_filter_mul_prod_filter_not (nonresidues p) P f]
      change (∏ b ∈ r, f b) * (∏ b ∈ s, f b) = _
      have hcoset (b : ZMod p) (hb : b ∈ nonresidues p) :
          f b = if P b then A.eval 1 else B.eval 1 := by
        have hne : b - 1 ≠ 0 := by
          intro h
          have hb' := mem_nonresidues.mp hb
          rw [sub_eq_zero.mp h, map_one] at hb'
          norm_num at hb'
        by_cases h : P b
        · rw [if_pos h]
          simp only [A, rootPolynomial_eval]
          apply 𝓹                 (Equiv.mulRight₀ (b - 1) hne)
          · intro a
            change a ∈ residues p ↔ a * (b - 1) ∈ residues p
            have h' : quadratic (b - 1) = 1 := h
            rw [mem_residues, mem_residues, map_mul, h', mul_one]
          · intros
            rfl
        · rw [if_neg h]
          simp only [B, rootPolynomial_eval]
          have h' := (quadraticChar_dichotomy hne).resolve_left h
          apply 𝓹                 (Equiv.mulRight₀ (b - 1) hne)
          · intro a
            change a ∈ residues p ↔ a * (b - 1) ∈ nonresidues p
            rw [mem_residues, mem_nonresidues, map_mul, h', mul_neg_one]
            exact neg_inj.symm
          · intros
            rfl
      have hr' : (∏ b ∈ r, f b) = ∏ _b ∈ r, A.eval 1 := by
        apply prod_congr rfl
        intro b hb
        obtain ⟨hb₀, hb₁⟩ := mem_filter.mp hb
        rw [hcoset b hb₀, if_pos hb₁]
      have hs' : (∏ b ∈ s, f b) = ∏ _b ∈ s, B.eval 1 := by
        apply prod_congr rfl
        intro b hb
        obtain ⟨hb₀, hb₁⟩ := mem_filter.mp hb
        rw [hcoset b hb₀, if_neg hb₁]
      have hc : r.card = c := rfl
      have hs_card : s.card = (p - 1) / 2 - c := by
        have hh := card_filter_add_card_filter_not (s := nonresidues p) P
        change r.card + s.card = _ at hh
        omega
      rw [hr', hs', prod_const, prod_const, hc, hs_card]

private lemma residue_values_mul {p : ℕ} [Fact p.Prime] :
    (rootPolynomial (residues p)).eval 1 * (rootPolynomial (nonresidues p)).eval 1 = (p : ℂ) := by
  rw [← eval_mul, rootPolynomial_mul, eval_one_cyclotomic_prime]

private lemma quadratic_neg_one_pow {p m : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hm : p = 2 * (2 + m) + 1) :
    quadratic (-1 : ZMod p) = (-1 : ℤ) ^ m := by
  rw [quadraticChar_neg_one (char_ne_two hp), 𝓚        , ZMod.χ₄_eq_neg_one_pow (by omega),
    show p / 2 = m + 2 by omega, pow_add]
  norm_num

private lemma neg_one_pow_sq (k : ℕ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_pow]
  norm_num

private lemma detS_mod_four_one {p k : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hk : p = 4 * k + 5) : detS p = (2 : ℤ) ^ (2 * k) * (-1 : ℤ) ^ (k + 2) := by
  let A := rootPolynomial (residues p)
  let B := rootPolynomial (nonresidues p)
  have hm : p = 2 * (2 + 2 * k) + 1 := by omega
  have hχ := quadratic_neg_one_pow hp hm
  rw [Even.neg_one_pow (show Even (2 * k) by exact ⟨k, by omega⟩)] at hχ
  have hτ : gauss p ^ 2 = (p : ℂ) := by
    rw [gauss_sq hp, hχ, 𝓂           , one_mul]
  have hc : (differenceResidues p).card = k + 1 := by
    have hh := card_differenceResidues hp
    rw [hχ] at hh
    omega
  have hnc : (p - 1) / 2 - (differenceResidues p).card = k + 1 := by omega
  have H := weighted_determinant hp hm
  rw [mixed_root_product hp] at H
  rw [hnc, hc, ← mul_pow, residue_values_mul, hχ, 𝓂           , one_mul, hτ] at H
  have hsign : (-1 : ℂ) ^ ((2 * k + 1) * (2 * k) / 2) = (-1 : ℂ) ^ k := by
    rw [show (2 * k + 1) * (2 * k) = ((2 * k + 1) * k) * 2 by ring,
      𝕸                  _ two_pos, pow_mul,
      Odd.neg_one_pow (show Odd (2 * k + 1) from ⟨k, rfl⟩)]
  have hright : (p : ℂ) * (2 * gauss p) ^ (2 * k) =
      (2 : ℂ) ^ (2 * k) * (p : ℂ) ^ (k + 1) := by
    rw [mul_pow, pow_mul (gauss p) 2 k, hτ, pow_succ]
    ring
  rw [hsign, hright] at H
  have hpn : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hd := mul_right_cancel₀ (pow_ne_zero _ hpn) H
  have hresult : (detS p : ℂ) = (2 : ℂ) ^ (2 * k) * (-1 : ℂ) ^ (k + 2) := by
    calc
      _ = (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * (detS p : ℂ)) := by
        rw [← mul_assoc, neg_one_pow_sq, one_mul]
      _ = _ := by rw [hd, pow_add]; ring
  exact_mod_cast hresult

private lemma detS_mod_four_three {p k : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hk : p = 4 * k + 7) :
    (detS p : ℂ) * (rootPolynomial (residues p)).eval 1 =
      -(2 : ℂ) ^ (2 * k + 1) * gauss p := by
  let A := rootPolynomial (residues p)
  let B := rootPolynomial (nonresidues p)
  have hm : p = 2 * (2 + (2 * k + 1)) + 1 := by omega
  have hχ := quadratic_neg_one_pow hp hm
  rw [Odd.neg_one_pow (show Odd (2 * k + 1) from ⟨k, rfl⟩)] at hχ
  have hτ : gauss p ^ 2 = -(p : ℂ) := by
    rw [gauss_sq hp, hχ, 𝓜           , 𝓂           , neg_one_mul]
  have hc : (differenceResidues p).card = k + 2 := by
    have hh := card_differenceResidues hp
    rw [hχ] at hh
    omega
  have hnc : (p - 1) / 2 - (differenceResidues p).card = k + 1 := by omega
  have H := weighted_determinant hp hm
  rw [mixed_root_product hp] at H
  rw [hnc, hc, hχ, 𝓜           , 𝓂           , hτ] at H
  have hproduct : A.eval 1 ^ (k + 2) * B.eval 1 ^ (k + 1) =
      A.eval 1 * (p : ℂ) ^ (k + 1) := by
    rw [← residue_values_mul (p := p), ← show A.eval 1 * B.eval 1 =
      (rootPolynomial (residues p)).eval 1 * (rootPolynomial (nonresidues p)).eval 1 from rfl,
      mul_pow, pow_succ (A.eval 1) (k + 1)]
    ring
  have hsign : (-1 : ℂ) ^ ((2 * k + 1 + 1) * (2 * k + 1) / 2) = (-1 : ℂ) ^ (k + 1) := by
    rw [show (2 * k + 1 + 1) * (2 * k + 1) = ((2 * k + 1) * (k + 1)) * 2 by ring,
      𝕸                  _ two_pos, pow_mul,
      Odd.neg_one_pow (show Odd (2 * k + 1) from ⟨k, rfl⟩)]
  have hright : -(1 : ℂ) * (-(p : ℂ)) * (2 * gauss p) ^ (2 * k + 1) =
      ((-1 : ℂ) ^ k * ((2 : ℂ) ^ (2 * k + 1) * gauss p)) * (p : ℂ) ^ (k + 1) := by
    rw [mul_pow, pow_succ (gauss p), pow_mul (gauss p) 2 k, hτ,
      ← neg_one_mul (p : ℂ), mul_pow, pow_succ (p : ℂ)]
    ring
  rw [hsign, show (rootPolynomial (residues p)).eval 1 ^ (k + 2) *
    (rootPolynomial (nonresidues p)).eval 1 ^ (k + 1) = _ from hproduct,
    hright, ← mul_assoc] at H
  have hpn : (p : ℂ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hd := mul_right_cancel₀ (pow_ne_zero _ hpn) H
  have hd' := congrArg ((-1 : ℂ) ^ k * ·) hd
  have hrw : (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) := by
    rw [pow_succ, mul_neg_one]
  rw [hrw] at hd'
  have hl : (-1 : ℂ) ^ k * (-(-1 : ℂ) ^ k * (detS p : ℂ) * A.eval 1) =
      -((detS p : ℂ) * A.eval 1) := by
    calc
      _ = -(((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * ((detS p : ℂ) * A.eval 1)) := by ring
      _ = _ := by rw [neg_one_pow_sq, one_mul]
  rw [hl, ← mul_assoc, neg_one_pow_sq, one_mul] at hd'
  change (detS p : ℂ) * A.eval 1 = _
  simpa only [neg_mul] using (neg_eq_iff_eq_neg.mp hd')

private lemma quadratic_neg_one_eq_neg_one {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hmod : p % 4 = 3) : quadratic (-1 : ZMod p) = -1 := by
  rw [quadraticChar_neg_one (char_ne_two hp), 𝓚        , ZMod.χ₄_nat_three_mod_four hmod]

private lemma residue_value_sq {p : ℕ} [Fact p.Prime] (hp : 3 < p) (hmod : p % 4 = 3) :
    ((rootPolynomial (residues p)).eval 1) ^ 2 = -(p : ℂ) := by
  have hχ := quadratic_neg_one_eq_neg_one hp hmod
  have hn : Odd ((p - 1) / 2) := 𝔀.mpr           (by omega)
  let A := (rootPolynomial (residues p)).eval 1
  let B := (rootPolynomial (nonresidues p)).eval 1
  have hBA : B = -A := by
    change (rootPolynomial (nonresidues p)).eval 1 = -(rootPolynomial (residues p)).eval 1
    rw [rootPolynomial_eval, rootPolynomial_eval]
    have hbij : (∏ a ∈ residues p, (1 - root (-a))) =
        ∏ a ∈ nonresidues p, (1 - root a) := by
      apply 𝓹                 (Equiv.neg (ZMod p))
      · intro a
        change a ∈ residues p ↔ -a ∈ nonresidues p
        rw [mem_residues, mem_nonresidues, ← neg_one_mul, map_mul, hχ, neg_one_mul]
        exact neg_inj.symm
      · intros
        rfl
    rw [← hbij]
    have hfactor (a : ZMod p) : 1 - root (-a) = (-root (-a)) * (1 - root a) := by
      have hneg : root (-a) * root a = 1 := by
        rw [← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one]
      rw [mul_sub, mul_one, neg_mul, hneg]
      ring
    simp_rw [hfactor]
    have hprod : (∏ a ∈ residues p, root (-a)) = 1 := by
      have haux (s : Finset (ZMod p)) :
          (∏ a ∈ s, root (-a)) = root (-∑ a ∈ s, a) := by
        induction s using 𝕝                   with
        | empty => simp
        | insert a s ha ih =>
          rw [prod_insert ha, sum_insert ha, neg_add, AddChar.map_add_eq_mul, ih, mul_comm]
      rw [haux, (sum_residues_zero hp).1, neg_zero, AddChar.map_zero_eq_one]
    rw [prod_mul_distrib, prod_neg, hprod, mul_one, (cards_residues hp).1,
      hn.neg_one_pow, neg_one_mul]
  have hAB : A * B = (p : ℂ) := residue_values_mul
  rw [hBA, mul_neg, ← pow_two] at hAB
  change A ^ 2 = _
  exact neg_eq_iff_eq_neg.mp hAB

private lemma prod_residues_one {p : ℕ} [Fact p.Prime] (hp : 3 < p) (hmod : p % 4 = 3) :
    (∏ a ∈ residues p, a) = (1 : ZMod p) := by
  have hinv (a : ZMod p) (ha : a ∈ residues p) : a⁻¹ ∈ residues p := by
    rw [mem_residues] at ha ⊢
    have hne : a ≠ 0 := by intro h; rw [h, quadraticChar_zero] at ha; norm_num at ha
    have h := map_mul (quadratic (p := p)) a a⁻¹
    rwa [mul_inv_cancel₀ hne, map_one, ha, one_mul, eq_comm] at h
  have heq : (∏ a ∈ residues p, a⁻¹) = ∏ a ∈ residues p, a := by
    apply 𝓹                 (Equiv.inv (ZMod p))
    · intro a
      change a ∈ residues p ↔ a⁻¹ ∈ residues p
      exact ⟨hinv a, fun h => by simpa only [inv_inv] using hinv a⁻¹ h⟩
    · intros
      rfl
  have hs : (∏ a ∈ residues p, a) ^ 2 = 1 := by
    rw [pow_two]
    nth_rw 2 [← heq]
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro a ha
    apply mul_inv_cancel₀
    intro h
    subst a
    rw [mem_residues, quadraticChar_zero] at ha
    norm_num at ha
  rcases sq_eq_one_iff.mp hs with hh | hh
  · exact hh
  · have hq : quadratic (∏ a ∈ residues p, a) = 1 := by
      rw [map_prod]
      exact prod_eq_one fun a ha => mem_residues.mp ha
    rw [hh, quadratic_neg_one_eq_neg_one hp hmod] at hq
    norm_num at hq

private def lowerNonresidues (p : ℕ) [Fact p.Prime] : Finset ℕ :=
  (range ((p - 1) / 2)).filter fun j => quadratic ((j + 1 : ℕ) : ZMod p) = -1

private lemma factorial_half_sign {p : ℕ} [Fact p.Prime] (hp : 3 < p) (hmod : p % 4 = 3) :
    (((p - 1) / 2).factorial : ZMod p) = (-1 : ZMod p) ^ (lowerNonresidues p).card := by
  let n := (p - 1) / 2
  have hn : Odd n := 𝔀.mpr           (by dsimp [n]; omega)
  have hle : n ≤ p - 1 := by dsimp [n]; omega
  have hsub : p - 1 - n = n := by dsimp [n]; omega
  have hw := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.factorial_mul_descFactorial hle)
  rw [𝔃           , hsub, Ŝ                       (hle.trans (by omega)),
    ŗ                 , hn.neg_one_pow] at hw
  have hsq : (n.factorial : ZMod p) ^ 2 = 1 := by
    linear_combination -hw
  have hsign : quadratic (n.factorial : ZMod p) = (-1 : ℤ) ^ (lowerNonresidues p).card := by
    rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, map_prod]
    have hh (j : ℕ) (hj : j ∈ range n) :
        quadratic ((j + 1 : ℕ) : ZMod p) = if quadratic ((j + 1 : ℕ) : ZMod p) = -1
          then -1 else 1 := by
      have hj' := mem_range.mp hj
      have hne : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h
        have hh := 𝒷             (by omega) ((𝒬                        _ _).mp h)
        dsimp [n] at hj'
        omega
      rcases quadraticChar_dichotomy hne with h | h <;> rw [h] <;> norm_num
    rw [← prod_const (-1 : ℤ)]
    change _ = ∏ _j ∈ (range n).filter
      (fun j => quadratic ((j + 1 : ℕ) : ZMod p) = -1), (-1 : ℤ)
    rw [prod_filter]
    exact prod_congr rfl hh
  rcases sq_eq_one_iff.mp hsq with h | h
  · rw [h, map_one] at hsign
    rw [h]
    simpa only [𝓂           , 𝔘           , 𝓜           ] using
      congrArg (fun z : ℤ => (z : ZMod p)) hsign
  · rw [h, quadratic_neg_one_eq_neg_one hp hmod] at hsign
    rw [h]
    simpa only [𝓂           , 𝔘           , 𝓜           ] using
      congrArg (fun z : ℤ => (z : ZMod p)) hsign

private noncomputable def taylorMod (p : ℕ) : ℤ[X] →+* (ZMod p)[X] :=
  (𝔸                      (X + 1 : (ZMod p)[X])).comp
    (𝖟                     (𝓛               (ZMod p)))

private lemma taylorMod_C (p : ℕ) (a : ℤ) :
    taylorMod p (C a) = C (a : ZMod p) := by
  simp [taylorMod]

private lemma taylorMod_X (p : ℕ) : taylorMod p X = X + 1 := by
  simp [taylorMod]

private lemma taylorMod_low_zero {p : ℕ} [Fact p.Prime] (f : ℤ[X])
    (hf : aeval (root (1 : ZMod p)) f = 0) {j : ℕ} (hj : j < p - 1) :
    (taylorMod p f).coeff j = 0 := by
  have hp := (Fact.out : p.Prime)
  have hz : IsPrimitiveRoot (root (1 : ZMod p)) p := by
    have he := 𝔣                   (N := p) (1 : ℤ)
    rw [𝓂           ] at he
    change IsPrimitiveRoot (𝒵               (1 : ZMod p)) p
    rw [he]
    simpa only [𝓂           , mul_one] using ė                           p hp.ne_zero
  have hd := minpoly.isIntegrallyClosed_dvd (hz.isIntegral hp.pos) hf
  rw [← cyclotomic_eq_minpoly hz hp.pos] at hd
  obtain ⟨g, hg⟩ := hd
  have hc : cyclotomic p (ZMod p) = (X - 1) ^ (p - 1) := by
    simpa only [one_mul, cyclotomic_one] using
      cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod p) (p := p) (n := 1)
        (fun h => hp.ne_one (Nat.dvd_one.mp h))
  have htc : taylorMod p (cyclotomic p ℤ) = X ^ (p - 1) := by
    change ((cyclotomic p ℤ).map (𝓛               (ZMod p))).comp (X + 1) = _
    rw [map_cyclotomic, hc]
    change (𝔸                      (X + 1 : (ZMod p)[X])) ((X - 1) ^ (p - 1)) = _
    simp [coe_compRingHom_apply, map_pow, map_sub]
  rw [hg, map_mul, htc, coeff_X_pow_mul', if_neg (by omega)]

private noncomputable def gaussPolynomial (p : ℕ) [Fact p.Prime] : ℤ[X] :=
  ∑ a : ZMod p, C (quadratic a) * X ^ a.val

private noncomputable def residueProductPolynomial (p : ℕ) [Fact p.Prime] : ℤ[X] :=
  ∏ a ∈ residues p, (1 - X ^ a.val)

private lemma aeval_gaussPolynomial {p : ℕ} [Fact p.Prime] :
    aeval (root (1 : ZMod p)) (gaussPolynomial p) = gauss p := by
  simp only [gaussPolynomial, gauss, gaussSum, MulChar.ringHomComp_apply,
    map_sum, map_mul, map_pow, map_intCast, aeval_X, eq_intCast, root_pow, mul_one,
    𝒯                    ]

private lemma aeval_residueProductPolynomial {p : ℕ} [Fact p.Prime] :
    aeval (root (1 : ZMod p)) (residueProductPolynomial p) =
      (rootPolynomial (residues p)).eval 1 := by
  simp only [residueProductPolynomial, rootPolynomial_eval, map_prod, map_sub, map_pow,
    map_one, aeval_X, root_pow, mul_one, 𝒯                    ]

private lemma sum_top_power {p : ℕ} [Fact p.Prime] :
    (∑ a : ZMod p, a ^ (p - 1)) = -1 := by
  have hp : p.Prime := Fact.out
  rw [← sum_erase_add _ (fun a : ZMod p => a ^ (p - 1)) (mem_univ 0),
    zero_pow (by have := hp.one_lt; omega), add_zero]
  have hf : (∑ a ∈ (univ : Finset (ZMod p)).erase 0, a ^ (p - 1)) =
      ∑ _a ∈ (univ : Finset (ZMod p)).erase 0, (1 : ZMod p) :=
    sum_congr rfl fun _ ha => Ř                            (mem_erase.mp ha).1
  rw [hf, sum_const, card_erase_of_mem (mem_univ _), card_univ, 𝓚        ,
    nsmul_eq_mul, mul_one, 𝔗            hp.one_lt.le, 𝓭                , 𝔮           , zero_sub]

private lemma gauss_taylor_coefficient {p n : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hn : p = 2 * n + 1) :
    (taylorMod p (C (n.factorial : ℤ) * gaussPolynomial p)).coeff n = -1 := by
  simp only [gaussPolynomial, map_mul, map_sum, map_pow, taylorMod_C, taylorMod_X,
    coeff_C_mul, finsetSum_coeff, coeff_X_add_one_pow, 𝓏               ]
  let F := ZMod p
  let P := descPochhammer F n
  have hP : P.natDegree = n := descPochhammer_natDegree F n
  have hmonic : P.Monic := monic_descPochhammer F n
  calc
    ((n.factorial : ℕ) : F) * ∑ a : ZMod p, (quadratic a : F) * (a.val.choose n : F) =
        ∑ a : ZMod p, (quadratic a : F) * P.eval a := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a _
      have haa : P.eval a = P.eval (a.val : ZMod p) :=
        congrArg P.eval (𝒯                     a).symm
      rw [haa, show P = descPochhammer (ZMod p) n from rfl, descPochhammer_eval_eq_descFactorial,
        Nat.descFactorial_eq_factorial_mul_choose, 𝔃           ]
      ring
    _ = ∑ a : F, a ^ n * P.eval a := by
      apply sum_congr rfl
      intro a _
      rw [quadraticChar_eq_pow_of_char_ne_two' (char_ne_two hp), 𝓚        ,
        show p / 2 = n by omega]
    _ = ∑ j ∈ range (n + 1), P.coeff j * ∑ a : F, a ^ (n + j) := by
      have hEval (a : F) : P.eval a =
          ∑ j ∈ range (n + 1), P.coeff j * a ^ j :=
        eval_eq_sum_range' (by rw [hP]; omega) a
      have hsum : (∑ a : F, a ^ n * P.eval a) =
          ∑ a : F, ∑ j ∈ range (n + 1), a ^ n * (P.coeff j * a ^ j) :=
        sum_congr rfl fun a _ => by rw [hEval, mul_sum]
      rw [hsum]
      rw [sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [pow_add]
      ring
    _ = -1 := by
      have hlead : P.coeff n = 1 := by rw [← hP, coeff_natDegree, hmonic.leadingCoeff]
      rw [sum_range_succ, show n + n = p - 1 by omega, sum_top_power, hlead, one_mul]
      have hsum : ∑ j ∈ range n, P.coeff j * ∑ a : F, a ^ (n + j) = 0 := by
        apply sum_eq_zero
        intro j hj
        have hj' := mem_range.mp hj
        have hz := FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) (n + j)
          (by rw [𝓚        ]; omega)
        rw [show (∑ a : F, a ^ (n + j)) = 0 from hz, mul_zero]
      rw [hsum, zero_add]

private lemma residue_taylor_coefficient {p n : ℕ} [Fact p.Prime] (hp : 3 < p)
    (hmod : p % 4 = 3) (hn : (p - 1) / 2 = n) :
    (taylorMod p (residueProductPolynomial p)).coeff n = -1 := by
  let q (a : ZMod p) : (ZMod p)[X] := (1 - (X + 1) ^ a.val) /ₘ X
  have hfac (a : ZMod p) : 1 - (X + 1) ^ a.val = X * q a := by
    have hd : (X : (ZMod p)[X]) ∣ 1 - (X + 1) ^ a.val := by
      rw [X_dvd_iff, coeff_sub, coeff_one_zero, coeff_X_add_one_pow, Nat.choose_zero_right,
        𝔮           , sub_self]
    have hh := modByMonic_add_div (1 - (X + 1) ^ a.val : (ZMod p)[X]) X
    rwa [(modByMonic_eq_zero_iff_dvd monic_X).mpr hd, zero_add, eq_comm] at hh
  have hq (a : ZMod p) : (q a).coeff 0 = -a := by
    have hh := congrArg (fun f : (ZMod p)[X] => f.coeff 1) (hfac a)
    rw [coeff_sub, coeff_one, if_neg 𝖊              , zero_sub, coeff_X_add_one_pow,
      Nat.choose_one_right, 𝒯                    , ← Nat.zero_add 1, coeff_X_mul] at hh
    exact hh.symm
  simp only [residueProductPolynomial, map_prod, map_sub, map_one, map_pow, taylorMod_X]
  simp_rw [hfac]
  rw [prod_mul_distrib, prod_const, (cards_residues hp).1, hn]
  rw [coeff_X_pow_mul', if_pos le_rfl, 𝖓           , coeff_zero_prod]
  simp_rw [hq]
  rw [prod_neg, (cards_residues hp).1, hn, prod_residues_one hp hmod, mul_one]
  exact (𝔀.mpr           (by omega : n % 2 = 1)).neg_one_pow

private lemma gauss_residue_value {p : ℕ} [Fact p.Prime] (hp : 3 < p) (hmod : p % 4 = 3) :
    gauss p = (-1 : ℂ) ^ (lowerNonresidues p).card * (rootPolynomial (residues p)).eval 1 := by
  let n := (p - 1) / 2
  let k := (lowerNonresidues p).card
  let A := (rootPolynomial (residues p)).eval 1
  let G := gaussPolynomial p
  let P := residueProductPolynomial p
  let s := (-1 : ℤ) ^ k
  have hn : p = 2 * n + 1 := by dsimp [n]; omega
  have hτ : gauss p ^ 2 = -(p : ℂ) := by
    rw [gauss_sq hp, quadratic_neg_one_eq_neg_one hp hmod, 𝓜           , 𝓂           ,
      neg_one_mul]
  have hsq : gauss p ^ 2 = (((s : ℂ) * A)) ^ 2 := by
    rw [hτ, mul_pow, show (A : ℂ) ^ 2 = _ from residue_value_sq hp hmod]
    simp only [s, 𝔘           , 𝓜           , 𝓂           , pow_two, neg_one_pow_sq, one_mul]
  change gauss p = (-1 : ℂ) ^ k * A
  have hs : (s : ℂ) = (-1 : ℂ) ^ k := by simp [s]
  rw [← hs]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right (fun hbad => ?_)
  let f : ℤ[X] := C (n.factorial : ℤ) * (G + C s * P)
  have heval : aeval (root (1 : ZMod p)) f = 0 := by
    have hse : aeval (root (1 : ZMod p)) (C s) = (s : ℂ) := by simp
    change aeval (root (1 : ZMod p)) (C (n.factorial : ℤ) *
      (gaussPolynomial p + C s * residueProductPolynomial p)) = 0
    simp only [map_mul, map_add, aeval_gaussPolynomial, aeval_residueProductPolynomial, hse]
    change (_ : ℂ) * (gauss p + (s : ℂ) * A) = 0
    rw [hbad, neg_add_cancel, mul_zero]
  have hc := taylorMod_low_zero f heval (j := n) (by omega)
  have hf : f = C (n.factorial : ℤ) * G + C ((n.factorial : ℤ) * s) * P := by
    change C (n.factorial : ℤ) * (G + C s * P) = _
    rw [mul_add, C_mul, mul_assoc]
  rw [hf, map_add, coeff_add, gauss_taylor_coefficient hp hn, map_mul, taylorMod_C,
    coeff_C_mul, residue_taylor_coefficient hp hmod (rfl : (p - 1) / 2 = n)] at hc
  change (-1 : ZMod p) + (((n.factorial : ℤ) * s : ℤ) : ZMod p) * (-1) = 0 at hc
  rw [𝖗           , 𝓏               , show (n.factorial : ZMod p) = (-1) ^ k
    from factorial_half_sign hp hmod] at hc
  have hsign : (-1 : ZMod p) ^ k * (s : ZMod p) = 1 := by
    simp only [s, 𝔘           , 𝓜           , 𝓂           , ← mul_pow]
    norm_num
  rw [hsign, one_mul, ← neg_add, neg_eq_zero] at hc
  apply 𝔰                (char_ne_two hp)
  convert hc using 1
  ring

private lemma detS_nonresidue_sign {p : ℕ} [Fact p.Prime] (hp : 3 < p) (hmod : p % 4 = 3) :
    detS p = (2 : ℤ) ^ ((p - 5) / 2) * -((-1 : ℤ) ^ (lowerNonresidues p).card) := by
  let k := (p - 7) / 4
  have hk : p = 4 * k + 7 := by dsimp [k]; omega
  have hn : (p - 5) / 2 = 2 * k + 1 := by omega
  have hh := detS_mod_four_three hp hk
  let A := (rootPolynomial (residues p)).eval 1
  have hne : A ≠ 0 := by
    intro hzero
    have hs : A ^ 2 = -(p : ℂ) := residue_value_sq hp hmod
    rw [hzero, zero_pow (by decide), zero_eq_neg] at hs
    have hp0 : p = 0 := by exact_mod_cast hs
    omega
  have hh' : (detS p : ℂ) * A =
      ((2 : ℂ) ^ ((p - 5) / 2) * -((-1 : ℂ) ^ (lowerNonresidues p).card)) * A := by
    rw [gauss_residue_value hp hmod] at hh
    rw [hn]
    calc
      _ = -(2 : ℂ) ^ (2 * k + 1) * ((-1 : ℂ) ^ (lowerNonresidues p).card * A) := hh
      _ = _ := by ring
  exact_mod_cast mul_right_cancel₀ hne hh'

private lemma sum_val_eq_Icc {p : ℕ} [Fact p.Prime] {M : Type*} [AddCommMonoid M]
    (f : ℕ → M) (hzero : f 0 = 0) :
    (∑ a : ZMod p, f a.val) = ∑ j ∈ 𝒜          1 (p - 1), f j := by
  rw [← sum_erase_add _ (fun a : ZMod p => f a.val) (mem_univ 0),
    𝖏            , hzero, add_zero]
  refine 𝓅              (fun a _ => a.val) ?_ ?_ ?_ ?_
  · intro a ha
    rw [𝒢             ]
    have hpos : a.val ≠ 0 := fun h => (mem_erase.mp ha).1 ((𝖀                a).1 h)
    have := a.val_lt
    omega
  · intro a _ b _ hab
    exact 𝔄                  p hab
  · intro j hj
    rw [𝒢             ] at hj
    have hjp : j < p := by omega
    have hv : (j : ZMod p).val = j := 𝔓                      hjp
    refine ⟨(j : ZMod p), mem_erase.mpr ⟨?_, mem_univ _⟩, hv⟩
    intro hz
    rw [hz, 𝖏            ] at hv
    omega
  · intros
    rfl

private lemma sineGauss_eq_sqrt {p : ℕ} [Fact p.Prime] (hmod : p % 4 = 3) :
    OMA.A002143Proof.sineGauss p = 𝒥         p := by
  have hg : gauss p = Complex.I * (𝒥         p : ℂ) :=
    Mo515251Proof.gaussSum_eq_I_mul_sqrt p hmod
  have hgi : (gauss p).im = 𝒥         p := by
    rw [hg, 𝔂             ]
    simp
  have hr (a : ZMod p) : (root a).im = 𝓇        (2 * Real.pi * (a.val : ℝ) / p) := by
    have hh := 𝔣                   (N := p) (a.val : ℤ)
    rw [𝓏               , 𝒯                    ] at hh
    have he : root a = OMA.A002143Proof.eC ((a.val : ℝ) / p) := by
      rw [show root a = _ from hh, OMA.A002143Proof.eC]
      congr 1
      push_cast
      ring
    rw [he, OMA.A002143Proof.eC_im]
    congr 1
    ring
  unfold OMA.A002143Proof.sineGauss
  rw [← sum_val_eq_Icc
    (fun j => (legendreSym p j : ℝ) * 𝓇        (2 * Real.pi * (j : ℝ) / p)) (by simp)]
  rw [← hgi, gauss, gaussSum]
  simp only [Ě             , MulChar.ringHomComp_apply, 𝓲                  , 𝔂             ,
    Ę                 , ę                 , zero_mul, add_zero, hr, legendreSym,
    𝓏               , 𝒯                    ]

private lemma weighted_class_number {p : ℕ} [Fact p.Prime] (hp : 3 < p) (hmod : p % 4 = 3) :
    (∑ a : ZMod p, (a.val : ℤ) * quadratic a) = -(p : ℤ) * (h p : ℤ) := by
  have hRed : (OMA.A002143Part3.RedForms p).card = h p := by
    unfold OMA.A002143Part3.RedForms h
    congr 1
    ext t
    simp only [𝒞                ]
    constructor
    · rintro ⟨ht, hd, hb, hc, _, htie⟩
      exact ⟨ht, hd, hb, hc, htie⟩
    · rintro ⟨ht, hd, hb, hc, htie⟩
      have ha : 0 < t.1 := by simp only [𝒰                 , 𝒢             ] at ht; omega
      exact ⟨ht, hd, hb, hc, OMA.A002143Part3.isPosForm_gcd_eq_one Fact.out ⟨ha, hd⟩, htie⟩
  have hL := OMA.A002143Proof.sineGauss_mul_LVal p hmod
  rw [sineGauss_eq_sqrt hmod, OMA.A002143Final.dirichlet_class_number_formula p hp hmod,
    hRed] at hL
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hsqrt : 𝒥         (p : ℝ) ≠ 0 := (𝓴.mpr             hp0).ne'
  have hcancel : 𝒥         (p : ℝ) * ((h p : ℝ) * Real.pi / 𝒥         (p : ℝ)) =
      (h p : ℝ) * Real.pi := by field_simp
  rw [hcancel] at hL
  have hL' := congrArg (fun r : ℝ => r * (p : ℝ) / Real.pi) hL
  have hreal : (∑ a ∈ 𝒜          1 (p - 1), (a : ℝ) * (legendreSym p a : ℝ)) =
      -(p : ℝ) * (h p : ℝ) := by
    field_simp [Real.pi_ne_zero, hp0.ne'] at hL'
    linarith
  have hint : (∑ a ∈ 𝒜          1 (p - 1), (a : ℤ) * legendreSym p a) =
      -(p : ℤ) * (h p : ℤ) := by exact_mod_cast hreal
  rw [← sum_val_eq_Icc (fun j => (j : ℤ) * legendreSym p j) (by simp)] at hint
  simpa only [legendreSym, 𝓏               , 𝒯                    ] using hint

private lemma lower_character_sum {p : ℕ} [Fact p.Prime] (hp : 3 < p) :
    (∑ j ∈ range ((p - 1) / 2), quadratic ((j + 1 : ℕ) : ZMod p)) =
      (((p - 1) / 2 : ℕ) : ℤ) - 2 * ((lowerNonresidues p).card : ℤ) := by
  let c (j : ℕ) := quadratic ((j + 1 : ℕ) : ZMod p)
  have hc (j : ℕ) (hj : j ∈ range ((p - 1) / 2)) :
      c j = 1 - if c j = -1 then 2 else 0 := by
    have hj' := mem_range.mp hj
    have hz : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have hh := 𝒷             (by omega) ((𝒬                        _ _).mp h)
      omega
    rcases quadraticChar_dichotomy hz with h | h <;> change c j = _ at h <;>
      rw [h] <;> norm_num
  change (∑ j ∈ range ((p - 1) / 2), c j) = _
  rw [sum_congr rfl hc, sum_sub_distrib, ← sum_filter]
  change (∑ _j ∈ range ((p - 1) / 2), (1 : ℤ)) - (∑ _j ∈ lowerNonresidues p, (2 : ℤ)) = _
  simp [mul_comm]

/-- Dirichlet's quadratic excess formula for the reduced forms of discriminant `-p`. -/
private lemma quadratic_excess {p : ℕ} [Fact p.Prime] (hp : 3 < p) (hmod : p % 4 = 3) :
    (((p - 1) / 2 : ℕ) : ℤ) - 2 * ((lowerNonresidues p).card : ℤ) =
      (2 - quadratic (2 : ZMod p)) * (h p : ℤ) := by
  let n := (p - 1) / 2
  let f (a : ZMod p) := (a.val : ℤ) * quadratic a
  let up (a : ZMod p) : ℤ := if a.val ≤ n then 0 else quadratic a
  let down (a : ZMod p) : ℤ := if a.val ≤ n then quadratic a else 0
  have hdown : (∑ a : ZMod p, down a) = ∑ j ∈ range n, quadratic ((j + 1 : ℕ) : ZMod p) := by
    have hfun (a : ZMod p) : down a =
        if a.val ≤ n then quadratic (a.val : ZMod p) else 0 := by
      rw [𝒯                    ]
    simp_rw [hfun]
    rw [sum_val_eq_Icc (fun j => if j ≤ n then quadratic (j : ZMod p) else 0) (by simp),
      ← sum_filter]
    have hs : ((Icc 1 (p - 1)).filter fun j => j ≤ n) = Icc 1 n := by
      ext j
      simp only [mem_filter, mem_Icc]
      dsimp [n]
      omega
    rw [hs]
    symm
    apply 𝓅              (fun j _ => j + 1)
    · intro j hj; rw [mem_range] at hj; simp only [mem_Icc]; omega
    · intro a _ b _ hh; omega
    · intro j hj; rw [mem_Icc] at hj
      exact ⟨j - 1, mem_range.mpr (by omega), by omega⟩
    · intros
      rfl
  have hu : (∑ a : ZMod p, up a) =
      -(∑ j ∈ range n, quadratic ((j + 1 : ℕ) : ZMod p)) := by
    have hsum : (∑ a : ZMod p, up a) + (∑ a : ZMod p, down a) = 0 := by
      rw [← sum_add_distrib, ← quadraticChar_sum_zero (char_ne_two hp)]
      exact sum_congr rfl fun a _ => by dsimp only [up, down]; split <;> simp
    rw [hdown] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have ht : (2 : ZMod p) ≠ 0 := 𝔰                (char_ne_two hp)
  have h2val (a : ZMod p) : ((2 * a).val : ℤ) =
      2 * (a.val : ℤ) - if a.val ≤ n then 0 else (p : ℤ) := by
    have hav := a.val_lt
    have hv : (2 * a).val = (2 * a.val) % p := by
      rw [← 𝒸               , 𝔃           , 𝒯                    ]
      rfl
    rw [hv]
    by_cases h : a.val ≤ n
    · rw [if_pos h, 𝒴                (by dsimp [n] at h; omega)]
      push_cast
      ring
    · have hle : p ≤ 2 * a.val := by dsimp [n] at h; omega
      rw [if_neg h, Nat.mod_eq_sub_mod hle, 𝒴                (by omega), 𝔗            hle]
      push_cast
      rfl
  have hf (a : ZMod p) : f (2 * a) =
      quadratic (2 : ZMod p) * (2 * f a - (p : ℤ) * up a) := by
    dsimp only [f, up]
    rw [h2val, map_mul]
    split_ifs <;> ring
  have hW : (∑ a : ZMod p, f a) =
      quadratic (2 : ZMod p) * (2 * ∑ a : ZMod p, f a) -
        quadratic (2 : ZMod p) * ((p : ℤ) * ∑ a : ZMod p, up a) := by
    calc
      _ = ∑ a : ZMod p, f (2 * a) := (Equiv.sum_comp (Equiv.mulLeft₀ 2 ht) f).symm
      _ = _ := by
        simp_rw [hf]
        rw [← 𝒱             , 𝓻                     , ← 𝒱             , ← 𝒱             , mul_sub]
  have hχ : quadratic (2 : ZMod p) * quadratic (2 : ZMod p) = 1 := by
    simpa only [pow_two] using (quadraticChar_sq_one ht)
  have hW' : quadratic (2 : ZMod p) * (∑ a : ZMod p, f a) =
      2 * (∑ a : ZMod p, f a) - (p : ℤ) * (∑ a : ZMod p, up a) := by
    calc
      _ = quadratic (2 : ZMod p) * (quadratic (2 : ZMod p) * (2 * ∑ a : ZMod p, f a) -
        quadratic (2 : ZMod p) * ((p : ℤ) * ∑ a : ZMod p, up a)) :=
        congrArg (quadratic (2 : ZMod p) * ·) hW
      _ = _ := by rw [mul_sub, ← mul_assoc, hχ, one_mul, ← mul_assoc, hχ, one_mul]
  rw [hu, lower_character_sum hp,
    show (∑ a : ZMod p, f a) = _ from weighted_class_number hp hmod] at hW'
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  apply mul_left_cancel₀ hpz
  linear_combination -hW'

private lemma lower_nonresidue_sign {p : ℕ} [Fact p.Prime] (hp : 3 < p) (hmod : p % 4 = 3) :
    -((-1 : ℤ) ^ (lowerNonresidues p).card) = (-1 : ℤ) ^ ((h p - 1) / 2) := by
  have he := quadratic_excess hp hmod
  have hχ := quadraticChar_two (F := ZMod p) (char_ne_two hp)
  rw [𝓚        , ZMod.χ₈_nat_eq_if_mod_eight] at hχ
  have hpar : (lowerNonresidues p).card % 2 = ((h p - 1) / 2 + 1) % 2 := by
    rw [hχ] at he
    have hcases : p % 8 = 3 ∨ p % 8 = 7 := by omega
    rcases hcases with h3 | h7
    · have h2 : p % 2 ≠ 0 := by omega
      simp only [h3, h2, if_false, (by decide : ¬ (3 = 1 ∨ 3 = 7))] at he
      omega
    · have h2 : p % 2 ≠ 0 := by omega
      simp only [h7, h2, if_false, or_true, if_true] at he
      omega
  have hpow (j : ℕ) : (-1 : ℤ) ^ j = (-1 : ℤ) ^ (j % 2) := by
    conv_lhs => rw [← 𝔁               j 2, pow_add, pow_mul]
    norm_num
  have heq : (-1 : ℤ) ^ (lowerNonresidues p).card =
      (-1 : ℤ) ^ ((h p - 1) / 2 + 1) := by
    rw [hpow (lowerNonresidues p).card, hpar, ← hpow]
  rw [heq, pow_succ, mul_neg_one, neg_neg]

end OMA.S_oeis_a372409

theorem OMA.solution : OMA.R_oeis_a372409_R1.H2 := by
  intro p hp hp3
  let _ : Fact p.Prime := ⟨hp⟩
  have hodd := 𝔀.mp           (hp.odd_of_ne_two (by omega))
  by_cases hmod : p % 4 = 1
  · rw [if_pos hmod]
    let k := (p - 5) / 4
    have hk : p = 4 * k + 5 := by dsimp [k]; omega
    have h₂ : (p - 5) / 2 = 2 * k := by omega
    have h₄ : (p + 3) / 4 = k + 2 := by omega
    rw [h₂, h₄]
    exact OMA.S_oeis_a372409.detS_mod_four_one hp3 hk
  · rw [if_neg hmod]
    have h₃ : p % 4 = 3 := by omega
    rw [OMA.S_oeis_a372409.detS_nonresidue_sign hp3 h₃,
      OMA.S_oeis_a372409.lower_nonresidue_sign hp3 h₃]
