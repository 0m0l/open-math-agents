import OMAReductions.R_Green93_green_93_variants_bskk_small_R1_H1_R1
import Mathlib
open Algebra.IsAlgebraic renaming isAlgebraic → 𝓘
open Complex renaming norm_intCast → 𝓜,norm_natCast → 𝕏
open Finset renaming prod_congr → 𝒥,sum_le_sum → 𝒳,prod_pow → 𝒻,prod_pos → 𝒽,prod_eq_multiset_prod → 𝒾,mem_filter → 𝓀,univ → 𝓁,card_le_card → 𝓂,Iio → 𝓃,card_univ → 𝓉,prod_le_prod → 𝓎,prod_const → 𝓓,mem_insert_of_mem → 𝓔,prod_mul_distrib → 𝓗,prod_eq_zero → 𝓣,prod_filter → 𝓪,mem_product → 𝓫,sum_const → 𝓲,mem_univ → 𝓳,filter_subset_filter → 𝓷,prod_pow_eq_pow_sum → 𝓹,mem_insert_self → 𝔁,sum_eq_single → 𝔄,sum_coe_sort → 𝔎,subset_univ → 𝔑,prod_nonneg → 𝔒,sum_congr → 𝔚,sum_boole → 𝔛,prod_comm → 𝔜,mem_Iio → 𝔥,sum_sdiff_eq_sub → 𝕙,sum_mul → 𝕚,sum_le_sum_of_subset_of_nonneg → 𝕛,sum_filter_add_sum_filter_not → 𝕜,sum_eq_zero → 𝕝,single_le_sum → 𝕞,set_ncard_biUnion_le → 𝕟,range → 𝕠,prod_insert → 𝕡,prod_filter_mul_prod_filter_not → 𝕢,prod_coe_sort → 𝕣,mul_sum → 𝕤,mem_sdiff → 𝕥,mem_range → 𝕦,mem_insert → 𝕧,mem_image → 𝕨,mem_Icc → 𝕩,induction_on → 𝕪,filter_subset → 𝕫,card_singleton → 𝕬,card_range → 𝕭,card_product → 𝕮,card_insert_of_notMem → 𝕯,card_image_le → 𝕰,Icc → 𝕱
open Fintype renaming card → 𝒦,card_fin → 𝒩,card_le_of_injective → 𝓌,sum_option → 𝓨,card_coe → 𝓰,equivFinOfCardEq → 𝓻,prod_prod_type → 𝓾,prod_sum_type → 𝔀,sum_sum_type → 𝔃,prod_sigma → 𝔍,sum_sigma → 𝔏,card_prod → 𝔐,card_fun → 𝔗,sum_prod_type → 𝕃,prod_option → 𝕄,ofFinite → 𝕆,card_subtype_compl → 𝕊,card_sigma → 𝕌,card_perm → 𝕍,card_congr → 𝕎
open Function renaming Injective → 𝒢,comp_def → 𝓅,comp_apply → 𝓢
open Int renaming castRingHom → 𝒜,cast_injective → 𝒪,coe_castRingHom → 𝒱,cast_natCast → 𝓙,cast_ne_zero → 𝓶,natCast_natAbs → 𝔟,cast_zero → 𝔧,cast_abs → 𝔫
open Matrix renaming of → 𝓼,of_apply → 𝕒,mul_apply → 𝕓,det_of_isLowerTriangular → 𝕔,det_mul → 𝕕,det_matrixOfPolynomials → 𝕖,det_apply' → 𝕗,det → 𝕘
open Multiset renaming mem_toFinset → 𝒯,map_map → 𝒷,mem_map → 𝓮,toFinset_card_of_nodup → 𝔶,toFinset_card_le → 𝔷,prod_map_pow → 𝔸,prod_map_nonneg → 𝔹,prod_add → 𝔾,one_le_prod_map → 𝕀,map_add → 𝕁,le_iff_subset → 𝕂
open Nat renaming cast_nonneg → 𝒵,pow_le_pow_left → 𝒸,mul_le_mul → 𝒹,cast_mul → 𝓈,pow_le_pow_right → 𝓍,sqrt → 𝓑,cast_ofNat → 𝓒,mul_comm → 𝓛,cast_id → 𝓦,mul_le_mul_right → 𝓧,ceil_lt_add_one → 𝓭,sub_add_cancel → 𝓯,mem_primesLE → 𝓴,lt_succ_sqrt → 𝓵,cast_prod → 𝔂,primesLE → 𝔅,cast_pow → 𝔇,cast_pos → 𝔈,cast_one → 𝔉,cast_add → 𝔊,sqrt_le → 𝔓,odd_mul → 𝔔,le_ceil → 𝔖,add_le_add_left → 𝔙,succ_le_of_lt → 𝔣,add_sub_of_le → 𝔤,succ_le_succ → 𝔦,cast_sum → 𝔪
open Polynomial renaming map_map → 𝒰,isCoprime_iff_aeval_ne_zero_of_isAlgClosed → 𝓊,C → 𝓋,mapRingHom → 𝓖,map_pow → 𝓠,map_X → 𝓩,map_comp → 𝓽,map_sub → 𝓿,map_id → 𝔬,map_frobenius_expand → 𝔭,map_dvd → 𝔮,map_C → 𝔯,mahlerMeasure_eq_leadingCoeff_mul_prod_roots → 𝔰,expand_eq_comp_X_pow → 𝔱,eval_comp → 𝔲,coeff_zero → 𝔳,coeff_map → 𝔴,coe_mapRingHom → 𝔵
open Polynomial.SplittingField renaming instNormal → 𝒶
open Real renaming log → 𝒞,log_le_log → 𝒬,log_le_sub_one_of_pos → 𝒲,log_pow → 𝒴,exp → 𝒿,log_pos → 𝓇,log_nonneg → 𝓏,log_mul → 𝓐,tendsto_log_atTop → 𝓚,sqrt → 𝓥,log_prod → 𝓬,exp_log → 𝓱,exp_le_exp → 𝓸,isLittleO_log_id_atTop → 𝓺,norm_eq_abs → 𝔡,exp_nat_mul → 𝔢,tendsto_exp_neg_atTop_nhds_zero → 𝕵,sqrt_pos → 𝕶,sqrt_eq_rpow → 𝕷,sq_sqrt → 𝕸,one_sub_inv_le_log_of_pos → 𝕹,lt_pow_iff_log_lt → 𝕺,log_exp → 𝕻,le_log_iff_exp_le → 𝕼,isLittleO_pow_log_id_atTop → 𝕽,exp_pos → 𝕾,exp_one_lt_three → 𝕿,exp_lt_exp → 𝖀,exp_add → 𝖁,circleAverage_mono_on_of_le_circle → 𝖂
open Set renaming InjOn → 𝓆,ncard_le_ncard → 𝔞,toFinite → 𝔩


/-!
# The low-Mahler-measure branch for small divisors in Green93

This is the exact hypothesis `H1` of the merged Left to Solve reduction #31861,
credited to @treybeathard-jpg. Breuillard and Varjú, Acta Math. 223 (2019),
Proposition 38 gives a stronger estimate in this regime. We combine the
quantitative Mahler bound from @MrSeizy's accepted binary proof #6565 with
the coefficient height and alphabet-wide sparse count from the high-Mahler
branch of that reduction. These reused blocks are identified in the comments.
-/

open Polynomial Filter Asymptotics
open scoped Topology

namespace Green93LowMahler


/-
Extracted from the accepted Green93 proof by MrSeizy (PR #6565).
https://github.com/lefttosolve2/open-math-agents/pull/6565
Original file: proofs/Green93.green_93.lean (Apache-2.0).
Git blob: 70cda63cc338e7d190a7f6408d7e9d461aaab39c.
SHA-256: d1615033e5728a6acd3778d78db4984eec7aded07979886cb802588706c582b1.

The original header credits reuse from Steven Enamakel's Green93 Breuillard–Varju
sibling proof (5c57b0f), adapted there from ckkogler/odlyzko-poonen-lean at
e79540e23d591907eed55268f1ada10340d1de69, (c) 2026 Constantin Kogler, 0BSD.
-/

namespace OdlyzkoPoonen
open Polynomial
def HasCyclotomicDivisor (p : ℤ[X]) : Prop :=
  ∃ k : ℕ, 0 < k ∧ cyclotomic k ℤ ∣ p
lemma cyclotomic_dvd_iff_rational (k : ℕ) (p : ℤ[X]) :
    cyclotomic k ℤ ∣ p ↔ cyclotomic k ℚ ∣ p.map (𝒜               ℚ) := by
  rw [IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (cyclotomic.isPrimitive k ℤ),
    map_cyclotomic_int]
end OdlyzkoPoonen

section
open scoped Classical
namespace OdlyzkoPoonen
lemma mahler_log_lower_of_parameter_budget {L k n s S B m : ℝ}
    (hL : 1 ≤ L) (hlog : 3040 ≤ 𝒞        L)
    (hk : L ≤ k) (hkup : k ≤ 2 * L)
    (hn : L ^ 2 * 𝒞        L ≤ n)
    (hs : 0 ≤ s) (hsup : s ≤ 16 * L ^ 2)
    (hS : S ≤ 256 * L ^ 4 * 𝒞        L)
    (hB : 0 ≤ B) (hBup : B ≤ 20 * L) (hm : 0 ≤ m)
    (hmain : k * n / 2 ≤ (k ^ 2 + k + 2 * s) * B + (k + s) * (k + S) * m) :
    1 / (18576 * L ^ 3) ≤ m := by
  have hL0 : 0 < L := by linarith
  have hl1 : 1 ≤ 𝒞        L := by linarith
  have hk0 : 0 ≤ k := by linarith
  have hLsq : L ≤ L ^ 2 := by nlinarith
  have hA : k ^ 2 + k + 2 * s ≤ 38 * L ^ 2 := by
    have hk2 : k ^ 2 ≤ (2 * L) ^ 2 := pow_le_pow_left₀ hk0 hkup 2
    nlinarith
  have hks : k + s ≤ 18 * L ^ 2 := by linarith
  have hL4 : L ≤ L ^ 4 * 𝒞        L := by
    calc
      L = L ^ 1 := by simp
      _ ≤ L ^ 4 := pow_le_pow_right₀ hL (by norm_num)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hl1
  have hkS : k + S ≤ 258 * L ^ 4 * 𝒞        L := by linarith
  have hcost : (k ^ 2 + k + 2 * s) * B ≤ 760 * L ^ 3 := by
    calc
      _ ≤ (38 * L ^ 2) * (20 * L) := mul_le_mul hA hBup hB (by positivity)
      _ = _ := by ring
  have hcoeff : (k + s) * (k + S) ≤ 4644 * L ^ 6 * 𝒞        L := by
    calc
      _ ≤ (k + s) * (258 * L ^ 4 * 𝒞        L) :=
        mul_le_mul_of_nonneg_left hkS (by linarith)
      _ ≤ (18 * L ^ 2) * (258 * L ^ 4 * 𝒞        L) :=
        mul_le_mul_of_nonneg_right hks (by positivity)
      _ = _ := by ring
  have hlower : L ^ 3 * 𝒞        L / 2 ≤ k * n / 2 := by
    have hnn : 0 ≤ n := (by positivity : 0 ≤ L ^ 2 * 𝒞        L).trans hn
    have h := mul_le_mul hk hn (by positivity : 0 ≤ L ^ 2 * 𝒞        L) hk0
    nlinarith
  have hmain' : L ^ 3 * 𝒞        L / 2 ≤
      760 * L ^ 3 + (4644 * L ^ 6 * 𝒞        L) * m := by
    exact hlower.trans (hmain.trans (add_le_add hcost (mul_le_mul_of_nonneg_right hcoeff hm)))
  have hquarter : 760 * L ^ 3 ≤ L ^ 3 * 𝒞        L / 4 := by
    have h := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ L ^ 3)
    nlinarith
  apply (div_le_iff₀ (show 0 < 18576 * L ^ 3 by positivity)).mpr
  apply (mul_le_mul_iff_right₀ (show 0 < L ^ 3 * 𝒞        L by positivity)).mp
  nlinarith [hmain', hquarter]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
lemma mahler_parameter_ceil_bounds {L : ℝ} (hL : 1 ≤ L)
    (hlog : 3040 ≤ 𝒞        L) :
    L ≤ (⌈L⌉₊ : ℝ) ∧ (⌈L⌉₊ : ℝ) ≤ 2 * L ∧
      L ^ 2 * 𝒞        L ≤ (⌈L ^ 2 * 𝒞        L⌉₊ : ℝ) ∧
      (⌈L ^ 2 * 𝒞        L⌉₊ : ℝ) ≤ 2 * L ^ 2 * 𝒞        L ∧
      L ≤ (⌈L ^ 2 * 𝒞        L⌉₊ : ℝ) ∧
      1 < (⌈L ^ 2 * 𝒞        L⌉₊ : ℝ) := by
  have hL0 : 0 ≤ L := by linarith
  have hlog1 : 1 ≤ 𝒞        L := by linarith
  have hsq : L ≤ L ^ 2 := by nlinarith
  have hscale : L ≤ L ^ 2 * 𝒞        L :=
    hsq.trans (le_mul_of_one_le_right (sq_nonneg L) hlog1)
  have hn := 𝔖           (L ^ 2 * 𝒞        L)
  have hkupper := 𝓭                   hL0
  have hnupper := 𝓭                   (hL0.trans hscale)
  have hlarge : 2 ≤ L ^ 2 * 𝒞        L := by
    have := mul_le_mul_of_nonneg_left hlog (sq_nonneg L)
    nlinarith
  exact ⟨𝔖           L, by linarith, hn, by linarith,
    hscale.trans hn, by linarith⟩
lemma mahler_prime_scale_log_lower {L n : ℝ} (hL : 1 ≤ L)
    (hlog : 1 ≤ 𝒞        L) (hn : L ^ 2 * 𝒞        L ≤ n) :
    2 * 𝒞        L ≤ 𝒞        n := by
  have hL0 : 0 < L := by linarith
  have hsq : L ^ 2 ≤ n := (le_mul_of_one_le_right (sq_nonneg L) hlog).trans hn
  simpa only [𝒴           , 𝓒             ] using
    𝒬               (sq_pos_of_pos hL0) hsq
lemma mahler_prime_card_budget {L n s : ℝ} (hL : 1 ≤ L)
    (hlog : 1 ≤ 𝒞        L) (hn : L ^ 2 * 𝒞        L ≤ n)
    (hnup : n ≤ 2 * L ^ 2 * 𝒞        L)
    (hs : s ≤ 16 * n / 𝒞        n) : s ≤ 16 * L ^ 2 := by
  have hlogn := mahler_prime_scale_log_lower hL hlog hn
  have hpos : 0 < 𝒞        n := by linarith
  apply hs.trans
  apply (div_le_iff₀ hpos).mpr
  have h := mul_le_mul_of_nonneg_left hlogn (show 0 ≤ 16 * L ^ 2 by positivity)
  nlinarith
lemma mahler_prime_sum_budget {L n s S : ℝ} (hL : 1 ≤ L)
    (hlog : 1 ≤ 𝒞        L) (hnup : n ≤ 2 * L ^ 2 * 𝒞        L)
    (hs : 0 ≤ s) (hsup : s ≤ 16 * L ^ 2) (hS : S ≤ s * (8 * n)) :
    S ≤ 256 * L ^ 4 * 𝒞        L := by
  calc
    S ≤ s * (8 * n) := hS
    _ ≤ s * (8 * (2 * L ^ 2 * 𝒞        L)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnup (by norm_num)) hs
    _ ≤ (16 * L ^ 2) * (8 * (2 * L ^ 2 * 𝒞        L)) :=
      mul_le_mul_of_nonneg_right hsup (by positivity)
    _ = _ := by ring
lemma mahler_bad_prime_log_budget {d L n : ℝ} (hd : 0 < d)
    (hLd : 𝒞        d = L) (hL : 1 ≤ L) (hlog : 3040 ≤ 𝒞        L)
    (hn : L ^ 2 * 𝒞        L ≤ n) : 𝒞        (2 * d ^ 4) ≤ n / 2 := by
  rw [𝓐            (by norm_num) (pow_ne_zero _ hd.ne'), 𝒴           , hLd]
  have htwo := 𝒲                          (by norm_num : (0 : ℝ) < 2)
  have hsq : L ≤ L ^ 2 := by nlinarith
  have h := mul_le_mul_of_nonneg_left hlog (sq_nonneg L)
  norm_num at htwo ⊢
  nlinarith
lemma mahler_node_log_budget {d L k s : ℝ} (hd : 1 ≤ d)
    (hLd : 𝒞        d = L) (hL : 1 ≤ L) (hk : L ≤ k) (hkup : k ≤ 2 * L)
    (hs : 0 ≤ s) (hsup : s ≤ 16 * L ^ 2) :
    0 ≤ 𝒞        (d * (k + s)) ∧ 𝒞        (d * (k + s)) ≤ 20 * L := by
  have hd0 : 0 < d := by linarith
  have hL0 : 0 < L := by linarith
  have hks : 1 ≤ k + s := by linarith
  have hks0 : 0 < k + s := by linarith
  have hsq : L ≤ L ^ 2 := by nlinarith
  have hksup : k + s ≤ 18 * L ^ 2 := by linarith
  refine ⟨𝓏               (by nlinarith), ?_⟩
  rw [𝓐            hd0.ne' hks0.ne', hLd]
  have hb := 𝒬               hks0 hksup
  rw [𝓐            (by norm_num) (pow_ne_zero _ hL0.ne'), 𝒴           ] at hb
  have h18 := 𝒲                          (by norm_num : (0 : ℝ) < 18)
  have hl := 𝒲                          hL0
  norm_num at hb h18
  linarith
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma taylor_X_sub_C_self {R : Type*} [CommRing R] (a : R) :
    taylor a (X - C a) = X := by simp
lemma taylor_coeff_pow_X_sub_C_mul {R : Type*} [CommRing R]
    (a : R) (r k : ℕ) (Q : R[X]) :
    (taylor a ((X - C a) ^ r * Q)).coeff k =
      if r ≤ k then (taylor a Q).coeff (k - r) else 0 := by
  rw [taylor_mul, taylor_pow, taylor_X_sub_C_self, coeff_X_pow_mul']
lemma hasseDeriv_eval_pow_X_sub_C_mul {R : Type*} [CommRing R]
    (a : R) (r : ℕ) (Q : R[X]) :
    (hasseDeriv r ((X - C a) ^ r * Q)).eval a = Q.eval a := by
  rw [← taylor_coeff, taylor_coeff_pow_X_sub_C_mul]
  simp
lemma hasseDeriv_eval_pow_X_sub_C_mul_of_lt {R : Type*} [CommRing R]
    (a : R) {r k : ℕ} (hkr : k < r) (Q : R[X]) :
    (hasseDeriv k ((X - C a) ^ r * Q)).eval a = 0 := by
  rw [← taylor_coeff, taylor_coeff_pow_X_sub_C_mul, if_neg (not_le.mpr hkr)]
lemma prod_X_sub_C_factor_at {ι R : Type*} [CommRing R]
    (s : Finset ι) (x : ι → R) (a : R) :
    (∏ i ∈ s, (X - C (x i))) =
      (X - C a) ^ (s.filter (fun i ↦ x i = a)).card *
        ∏ i ∈ s.filter (fun i ↦ x i ≠ a), (X - C (x i)) := by
  conv_lhs => rw [← 𝕢                                      s (fun i ↦ x i = a)
    (fun i ↦ (X - C (x i) : R[X]))]
  congr 1
  calc
    _ = ∏ _i ∈ s.filter (fun i ↦ x i = a), (X - C a : R[X]) := by
      apply 𝒥                 rfl
      intro i hi
      rw [(𝓀.mp                 hi).2]
    _ = _ := by rw [𝓓                ]
lemma hasseDeriv_prod_X_sub_C_eval_multiplicity {ι R : Type*} [CommRing R]
    (s : Finset ι) (x : ι → R) (a : R) :
    (hasseDeriv (s.filter (fun i ↦ x i = a)).card
      (∏ i ∈ s, (X - C (x i)))).eval a =
      ∏ i ∈ s.filter (fun i ↦ x i ≠ a), (a - x i) := by
  rw [prod_X_sub_C_factor_at s x a, hasseDeriv_eval_pow_X_sub_C_mul]
  simp only [eval_prod, eval_sub, eval_X, eval_C]
lemma hasseDeriv_prod_X_sub_C_eval_eq_zero_of_lt {ι R : Type*} [CommRing R]
    (s : Finset ι) (x : ι → R) (a : R) {k : ℕ}
    (hk : k < (s.filter (fun i ↦ x i = a)).card) :
    (hasseDeriv k (∏ i ∈ s, (X - C (x i)))).eval a = 0 := by
  rw [prod_X_sub_C_factor_at s x a]
  exact hasseDeriv_eval_pow_X_sub_C_mul_of_lt a hk _
end OdlyzkoPoonen

noncomputable section
namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
def rootPrefixPolynomial {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (j : Fin n) : R[X] := ∏ i ∈ 𝓃          j, (X - C (x i))
def rootPrefixMultiplicity {R : Type*} {n : ℕ} (x : Fin n → R) (i : Fin n) : ℕ :=
  ((𝓃          i).filter (fun j ↦ x j = x i)).card
def confluentVandermonde {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  fun i j ↦ (j.val.choose (rootPrefixMultiplicity x i) : R) *
    x i ^ (j.val - rootPrefixMultiplicity x i)
lemma rootPrefixPolynomial_monic {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (j : Fin n) : (rootPrefixPolynomial x j).Monic := by
  exact monic_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C (x i))
lemma rootPrefixPolynomial_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (x : Fin n → R) (j : Fin n) : (rootPrefixPolynomial x j).natDegree = j.val := by
  rw [rootPrefixPolynomial, natDegree_finsetProd_X_sub_C_eq_card, Fin.card_Iio]
lemma rootPrefixMultiplicity_lt_later_count {R : Type*} {n : ℕ}
    (x : Fin n → R) {i j : Fin n} (hij : i < j) :
    rootPrefixMultiplicity x i < ((𝓃          j).filter (fun k ↦ x k = x i)).card := by
  have hi : i ∉ (𝓃          i).filter (fun k ↦ x k = x i) := by simp
  have hsub : insert i ((𝓃          i).filter (fun k ↦ x k = x i)) ⊆
      (𝓃          j).filter (fun k ↦ x k = x i) := by
    intro k hk
    rcases 𝕧.mp                 hk with rfl | hk
    · simp [hij]
    · obtain ⟨hk, he⟩ := 𝓀.mp                 hk
      exact 𝓀.mpr                 ⟨𝔥.mpr              ((𝔥.mp              hk).trans hij), he⟩
  have hc := 𝓂                   hsub
  rw [𝕯                            hi] at hc
  exact hc
lemma hasseDeriv_eval_eq_sum_fin {R : Type*} [CommRing R] (a : R) (k : ℕ)
    {n : ℕ} (P : R[X]) (hP : P.natDegree < n) :
    (hasseDeriv k P).eval a =
      ∑ j : Fin n, (j.val.choose k : R) * a ^ (j.val - k) * P.coeff j.val := by
  conv_lhs => rw [P.as_sum_range' n hP]
  rw [map_sum, eval_finsetSum, Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ (j.choose k : R) * a ^ (j - k) * P.coeff j)]
  apply 𝔚                rfl
  intro j hj
  simp only [hasseDeriv_monomial, eval_monomial]
  ring
lemma confluentVandermonde_mul_coefficients {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (P : Fin n → R[X]) (hP : ∀ j, (P j).natDegree < n) :
    confluentVandermonde x * 𝓼         (fun i j : Fin n ↦ (P j).coeff i.val) =
      𝓼         (fun i j ↦ (hasseDeriv (rootPrefixMultiplicity x i) (P j)).eval (x i)) := by
  ext i j
  simp only [𝕓               , 𝕒              ]
  rw [hasseDeriv_eval_eq_sum_fin _ _ _ (hP j)]
  rfl
lemma confluentVandermonde_newton_lowerTriangular {R : Type*} [CommRing R]
    {n : ℕ} (x : Fin n → R) :
    (𝓼         (fun i j : Fin n ↦ (hasseDeriv (rootPrefixMultiplicity x i)
      (rootPrefixPolynomial x j)).eval (x i))).IsLowerTriangular := by
  intro i j hij
  exact hasseDeriv_prod_X_sub_C_eval_eq_zero_of_lt _ _ _
    (rootPrefixMultiplicity_lt_later_count x hij)
lemma confluentVandermonde_newton_diagonal {R : Type*} [CommRing R]
    {n : ℕ} (x : Fin n → R) (i : Fin n) :
    (hasseDeriv (rootPrefixMultiplicity x i) (rootPrefixPolynomial x i)).eval (x i) =
      ∏ j ∈ (𝓃          i).filter (fun j ↦ x j ≠ x i), (x i - x j) := by
  exact hasseDeriv_prod_X_sub_C_eval_multiplicity _ _ _
lemma det_confluentVandermonde {R : Type*} [CommRing R] [Nontrivial R]
    {n : ℕ} (x : Fin n → R) :
    (confluentVandermonde x).det =
      ∏ i : Fin n, ∏ j ∈ (𝓃          i).filter (fun j ↦ x j ≠ x i), (x i - x j) := by
  have hc : (𝓼         (fun i j : Fin n ↦ (rootPrefixPolynomial x j).coeff i.val)).det = 1 :=
    𝕖                              _ (rootPrefixPolynomial_natDegree x) (rootPrefixPolynomial_monic x)
  have he := congrArg 𝕘          (confluentVandermonde_mul_coefficients x
    (rootPrefixPolynomial x) (fun j ↦ (rootPrefixPolynomial_natDegree x j).trans_lt j.isLt))
  rw [𝕕             , hc, mul_one,
    𝕔                               _ (confluentVandermonde_newton_lowerTriangular x)] at he
  rw [he]
  exact 𝒥                 rfl (fun i _ ↦ confluentVandermonde_newton_diagonal x i)
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open scoped BigOperators
lemma norm_det_le_factorial_mul_prod {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (b : Fin n → ℝ) (hA : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ (n.factorial : ℝ) * ∏ i, b i := by
  classical
  rw [𝕗                ]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin n), ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A (σ i) i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), ∏ i, b i := by
      apply 𝒳                
      intro σ hσ
      have hs : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
      rw [norm_mul, hs, one_mul, norm_prod]
      calc
        _ ≤ ∏ i, b (σ i) := 𝓎                   (fun i _ ↦ norm_nonneg _) (fun i _ ↦ hA _ _)
        _ = _ := Equiv.prod_comp σ b
    _ = _ := by simp [𝕍                ]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open scoped BigOperators
lemma norm_confluentVandermonde_entry_le {n : ℕ} (x : Fin n → ℂ) (i j : Fin n) :
    ‖confluentVandermonde x i j‖ ≤
      (n : ℝ) ^ rootPrefixMultiplicity x i * (max 1 ‖x i‖) ^ n := by
  have hc : ((j.val.choose (rootPrefixMultiplicity x i) : ℕ) : ℝ) ≤
      (n : ℝ) ^ rootPrefixMultiplicity x i := by
    exact_mod_cast (Nat.choose_le_pow j.val (rootPrefixMultiplicity x i)).trans
      (𝒸                   j.isLt.le _)
  have hm : ‖x i‖ ^ (j.val - rootPrefixMultiplicity x i) ≤ (max 1 ‖x i‖) ^ n := by
    calc
      _ ≤ (max 1 ‖x i‖) ^ (j.val - rootPrefixMultiplicity x i) :=
        pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
      _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) ((Nat.sub_le _ _).trans j.isLt.le)
  simp only [confluentVandermonde, norm_mul, 𝕏                   , norm_pow]
  exact mul_le_mul hc hm (by positivity) (by positivity)
lemma norm_det_confluentVandermonde_le {n : ℕ} (x : Fin n → ℂ) :
    ‖(confluentVandermonde x).det‖ ≤
      (n.factorial : ℝ) * (n : ℝ) ^ (∑ i, rootPrefixMultiplicity x i) *
        (∏ i, max 1 ‖x i‖) ^ n := by
  have h := norm_det_le_factorial_mul_prod (confluentVandermonde x)
    (fun i ↦ (n : ℝ) ^ rootPrefixMultiplicity x i * (max 1 ‖x i‖) ^ n)
    (norm_confluentVandermonde_entry_le x)
  simpa only [𝓗                      , ← 𝓹                         , ← 𝒻              , mul_assoc] using h
lemma norm_det_confluentVandermonde_le_power {n : ℕ} (x : Fin n → ℂ) :
    ‖(confluentVandermonde x).det‖ ≤
      (n : ℝ) ^ (n + ∑ i, rootPrefixMultiplicity x i) * (∏ i, max 1 ‖x i‖) ^ n := by
  have hf : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  calc
    _ ≤ (n.factorial : ℝ) * (n : ℝ) ^ (∑ i, rootPrefixMultiplicity x i) *
        (∏ i, max 1 ‖x i‖) ^ n := norm_det_confluentVandermonde_le x
    _ ≤ (n : ℝ) ^ n * (n : ℝ) ^ (∑ i, rootPrefixMultiplicity x i) *
        (∏ i, max 1 ‖x i‖) ^ n := by gcongr
    _ = _ := by rw [pow_add]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open scoped BigOperators Classical
lemma card_repeated_family {ι β : Type*} [Fintype ι] [Fintype β] (w : ι → ℕ) :
    𝒦            (Σ t, Fin (w t) × β) = 𝒦            β * ∑ t, w t := by
  simp only [𝕌                 , 𝔐                , 𝒩               ]
  rw [← 𝕚             , 𝓛           ]
lemma repeated_root_fiber_count {ι β R : Type*} [Fintype ι] [Fintype β]
    (w : ι → ℕ) (x : ι → β → R)
    (hx : 𝒢                  (fun z : ι × β ↦ x z.1 z.2)) (t : ι) (a : β) :
    (𝓁.filter           (fun j : (Σ t, Fin (w t) × β) ↦ x j.1 j.2.2 = x t a)).card = w t := by
  have hxy (u : ι) (b : β) : x u b = x t a ↔ u = t ∧ b = a := by
    constructor
    · intro he
      exact Prod.mk.inj (hx he)
    · rintro ⟨rfl, rfl⟩
      rfl
  have he := 𝔛                (R := ℕ)
    (fun j : (Σ t, Fin (w t) × β) ↦ x j.1 j.2.2 = x t a) 𝓁          
  simp only [𝓦          ] at he
  rw [← he]
  simp only [𝔏                , 𝕃                    , hxy]
  rw [𝔄                    t]
  · simp
  · intro u hu hut
    simp [hut]
  · simp
lemma rootPrefixMultiplicity_repeated_le {ι β R : Type*} [Fintype ι] [Fintype β]
    (w : ι → ℕ) (x : ι → β → R)
    (hx : 𝒢                  (fun z : ι × β ↦ x z.1 z.2))
    {n : ℕ} (e : Fin n ≃ (Σ t, Fin (w t) × β)) (i : Fin n) :
    rootPrefixMultiplicity (fun j ↦ x (e j).1 (e j).2.2) i ≤ w (e i).1 := by
  have he := e.sum_comp (fun j : (Σ t, Fin (w t) × β) ↦
    if x j.1 j.2.2 = x (e i).1 (e i).2.2 then (1 : ℕ) else 0)
  simp only [𝔛               , 𝓦          ] at he
  rw [repeated_root_fiber_count w x hx] at he
  calc
    _ ≤ (𝓁.filter           (fun j ↦ x (e j).1 (e j).2.2 = x (e i).1 (e i).2.2)).card :=
      𝓂                   (𝓷                           _ (𝔑                  _))
    _ = _ := he
lemma sum_rootPrefixMultiplicity_repeated_le {ι β R : Type*} [Fintype ι] [Fintype β]
    (w : ι → ℕ) (x : ι → β → R)
    (hx : 𝒢                  (fun z : ι × β ↦ x z.1 z.2))
    {n : ℕ} (e : Fin n ≃ (Σ t, Fin (w t) × β)) :
    (∑ i, rootPrefixMultiplicity (fun j ↦ x (e j).1 (e j).2.2) i) ≤
      𝒦            β * ∑ t, w t ^ 2 := by
  calc
    _ ≤ ∑ i : Fin n, w (e i).1 :=
      𝒳                 (fun i _ ↦ rootPrefixMultiplicity_repeated_le w x hx e i)
    _ = ∑ j : (Σ t, Fin (w t) × β), w j.1 := e.sum_comp (fun j ↦ w j.1)
    _ = _ := by
      simp only [𝔏                , 𝓲               ,
        𝓉               , 𝔐                , 𝒩               , nsmul_eq_mul, 𝓦          ]
      rw [𝕤             ]
      apply 𝔚                rfl
      intro t ht
      ring
lemma card_repeated_option_family {ι β : Type*} [Fintype ι] [Fintype β] (k : ℕ) :
    𝒦            (Σ t : Option ι, Fin (t.elim k (fun _ ↦ 1)) × β) =
      𝒦            β * (k + 𝒦            ι) := by
  rw [card_repeated_family]
  simp [𝓨                 ]
end OdlyzkoPoonen

open Polynomial
namespace OdlyzkoPoonen
noncomputable def polynomialRootPowers {R : Type*} [CommRing R]
    (p : R[X]) (k : ℕ) : R[X] :=
  (p.map (𝓋            : R →+* R[X])).resultant
    (𝓋            (X : R[X]) - X ^ k) p.natDegree k
theorem polynomialRootPowers_eq_prod_of_splits {R : Type*} [CommRing R] [IsDomain R]
    (p : R[X]) (hp : p.Splits) (k : ℕ) :
    polynomialRootPowers p k = C (p.leadingCoeff ^ k) *
      (p.roots.map (fun z ↦ X - C (z ^ k))).prod := by
  have hs := hp.map (𝓋            : R →+* R[X])
  have hd : (C (X : R[X]) - X ^ k).natDegree ≤ k := by
    exact (natDegree_sub_le _ _).trans (by simp)
  have h := resultant_eq_prod_eval (p.map (𝓋            : R →+* R[X]))
    (C (X : R[X]) - X ^ k) k hd hs
  rw [natDegree_map_eq_of_injective C_injective] at h
  rw [polynomialRootPowers, h]
  rw [leadingCoeff_map_of_injective C_injective,
    hp.roots_map_of_injective C_injective]
  simp only [← map_pow, 𝒷               , 𝓢                  ,
    eval_sub, eval_C, eval_pow, eval_X]
theorem polynomialRootPowers_eq_prod (p : ℂ[X]) (k : ℕ) :
    polynomialRootPowers p k = C (p.leadingCoeff ^ k) *
      (p.roots.map (fun z ↦ X - C (z ^ k))).prod :=
  polynomialRootPowers_eq_prod_of_splits p (IsAlgClosed.splits p) k
theorem polynomialRootPowers_leadingCoeff_of_splits {R : Type*}
    [CommRing R] [IsDomain R] (p : R[X]) (hp : p.Splits) (k : ℕ) :
    (polynomialRootPowers p k).leadingCoeff = p.leadingCoeff ^ k := by
  rw [polynomialRootPowers_eq_prod_of_splits p hp k, leadingCoeff_mul, leadingCoeff_C,
    (monic_multiset_prod_of_monic p.roots (fun z ↦ X - C (z ^ k))
      (fun z _ ↦ monic_X_sub_C (z ^ k))).leadingCoeff, mul_one]
theorem polynomialRootPowers_map {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : 𝒢                  φ) (p : R[X]) (k : ℕ) :
    (polynomialRootPowers p k).map φ = polynomialRootPowers (p.map φ) k := by
  unfold polynomialRootPowers
  change (𝓖                     φ)
    ((p.map C).resultant (C (X : R[X]) - X ^ k) p.natDegree k) = _
  rw [← resultant_map_map _ _ _ _ (𝓖                     φ),
    natDegree_map_eq_of_injective hφ]
  have hc : (𝓖                     φ).comp (𝓋            : R →+* R[X]) =
      (𝓋            : S →+* S[X]).comp φ := by
    ext a
    simp
  congr 1
  · rw [𝒰                 , 𝒰                 , hc]
  · simp only [𝓿                 , 𝓠                 ,
      𝔯               , 𝓩               , 𝔵                        ]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma max_one_norm_pow (z : ℂ) (q : ℕ) :
    max 1 ‖z ^ q‖ = (max 1 ‖z‖) ^ q := by
  rw [norm_pow]
  by_cases h : ‖z‖ ≤ 1
  · rw [max_eq_left h, max_eq_left (pow_le_one₀ (norm_nonneg z) h), one_pow]
  · have h' : 1 ≤ ‖z‖ := le_of_not_ge h
    rw [max_eq_right h', max_eq_right (one_le_pow₀ h')]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators
lemma prod_max_norm_root_powers {β : Type*} [Fintype β] (α : β → ℂ) (r : ℕ) :
    (∏ a, max 1 ‖α a ^ r‖) = (∏ a, max 1 ‖α a‖) ^ r := by
  simp only [max_one_norm_pow, 𝒻              ]
lemma prod_max_norm_eq_mahler_of_factorization {β : Type*} [Fintype β]
    (α : β → ℂ) {f : ℂ[X]} (hf : f = ∏ a, (X - C (α a))) :
    (∏ a, max 1 ‖α a‖) = f.mahlerMeasure := by
  rw [hf]
  simp only [𝒾                           ]
  rw [prod_mahlerMeasure_eq_mahlerMeasure_prod]
  simp only [𝒷               , 𝓅                , mahlerMeasure_X_sub_C]
lemma prod_max_norm_repeated_root_powers {ι β : Type*} [Fintype ι] [Fintype β]
    (w r : ι → ℕ) (α : β → ℂ) {f : ℂ[X]}
    (hf : f = ∏ a, (X - C (α a))) {n : ℕ}
    (e : Fin n ≃ (Σ t, Fin (w t) × β)) :
    (∏ i, max 1 ‖α (e i).2.2 ^ r (e i).1‖) =
      f.mahlerMeasure ^ (∑ t, r t * w t) := by
  calc
    _ = ∏ j : (Σ t, Fin (w t) × β), max 1 ‖α j.2.2 ^ r j.1‖ :=
      e.prod_comp (fun j ↦ max 1 ‖α j.2.2 ^ r j.1‖)
    _ = ∏ t, (∏ a, max 1 ‖α a ^ r t‖) ^ w t := by
      simp only [𝔍                 , 𝓾                     , 𝓓                ,
        𝓉               , 𝒩               ]
    _ = ∏ t, f.mahlerMeasure ^ (r t * w t) := by
      simp only [prod_max_norm_root_powers, prod_max_norm_eq_mahler_of_factorization α hf,
        ← pow_mul]
    _ = _ := 𝓹                          _ _ _
lemma prod_max_norm_option_root_powers {ι β : Type*} [Fintype ι] [Fintype β]
    (k : ℕ) (p : ι → ℕ) (α : β → ℂ) {f : ℂ[X]}
    (hf : f = ∏ a, (X - C (α a))) {n : ℕ}
    (e : Fin n ≃ (Σ t : Option ι, Fin (t.elim k (fun _ ↦ 1)) × β)) :
    (∏ i, max 1 ‖α (e i).2.2 ^ (e i).1.elim 1 p‖) =
      f.mahlerMeasure ^ (k + ∑ i, p i) := by
  rw [prod_max_norm_repeated_root_powers (fun t : Option ι ↦ t.elim k (fun _ ↦ 1))
    (fun t ↦ t.elim 1 p) α hf e]
  simp [𝓨                 ]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma exists_injective_complex_root_family {f : ℂ[X]} (hf : f.Monic)
    (hn : f.roots.Nodup) :
    ∃ x : Fin f.natDegree → ℂ, 𝒢                  x ∧
      (∀ i, x i ∈ f.roots) ∧ f = ∏ i, (X - C (x i)) := by
  let S := f.roots.toFinset
  have hc : 𝒦            S = f.natDegree := by
    rw [𝓰               , 𝔶                               hn,
      ← (IsAlgClosed.splits f).natDegree_eq_card_roots]
  let e : Fin f.natDegree ≃ S := (𝓻                        hc).symm
  refine ⟨(fun i ↦ (e i : ℂ)), Subtype.val_injective.comp e.injective, ?_, ?_⟩
  · intro i
    exact 𝒯.mp                     (e i).property
  · calc
      f = (f.roots.map (fun z ↦ X - C z)).prod :=
        (IsAlgClosed.splits f).eq_prod_roots_of_monic hf
      _ = ∏ z ∈ S, (X - C z) := by
        rw [𝒾                           ]
        dsimp [S]
        rw [hn.dedup]
      _ = ∏ z : S, (X - C (z : ℂ)) := (𝕣                    _ _).symm
      _ = ∏ i : Fin f.natDegree, (X - C (e i : ℂ)) :=
        (e.prod_comp (fun z : S ↦ (X - C (z : ℂ)))).symm
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma root_ne_zero_of_constant_ne_zero {F K : Type*} [Field F] [Field K]
    [Algebra F K] {P : F[X]} (hP : P.coeff 0 ≠ 0) {x : K}
    (hx : x ∈ P.rootSet K) : x ≠ 0 := by
  intro hx0
  have he := aeval_eq_zero_of_mem_rootSet hx
  rw [hx0] at he
  apply hP
  apply (algebraMap F K).injective
  rw [map_zero (algebraMap F K), coeff_zero_eq_aeval_zero']
  exact he
lemma exists_algEquiv_map_root {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Normal F K] {P : F[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) {x y : K} (hx : x ∈ P.rootSet K)
    (hy : y ∈ P.rootSet K) : ∃ σ : K ≃ₐ[F] K, σ x = y := by
  apply minpoly.exists_algEquiv_of_root (𝓘                               y)
  rw [← minpoly.eq_of_irreducible_of_monic hirr
    (aeval_eq_zero_of_mem_rootSet hy) hmonic]
  exact aeval_eq_zero_of_mem_rootSet hx
lemma algEquiv_map_mem_rootSet {F K : Type*} [Field F] [Field K]
    [Algebra F K] {P : F[X]} (σ : K ≃ₐ[F] K) {x : K}
    (hx : x ∈ P.rootSet K) : σ x ∈ P.rootSet K :=
  rootSet_mapsTo σ.toAlgHom hx
lemma exists_algEquiv_map_primitiveRoot {K : Type*} [Field K] [CharZero K]
    [Normal ℚ K] {r : ℕ} (hr : 0 < r) {x y : K}
    (hx : IsPrimitiveRoot x r) (hy : IsPrimitiveRoot y r) :
    ∃ σ : K ≃ₐ[ℚ] K, σ x = y := by
  apply minpoly.exists_algEquiv_of_root (𝓘                               y)
  rw [← cyclotomic_eq_minpoly_rat hy hr, cyclotomic_eq_minpoly_rat hx hr]
  exact minpoly.aeval ℚ x
lemma rootSet_nonempty_of_splits_of_irreducible {F K : Type*} [Field F] [Field K]
    [Algebra F K] {P : F[X]} (hmonic : P.Monic) (hirr : Irreducible P)
    (hsplit : (P.map (algebraMap F K)).Splits) : (P.rootSet K).Nonempty := by
  have hdegree : (P.map (algebraMap F K)).natDegree ≠ 0 := by
    rw [natDegree_map_eq_of_injective (algebraMap F K).injective]
    exact hirr.natDegree_pos.ne'
  obtain ⟨x, hx⟩ := hsplit.exists_eval_eq_zero (degree_ne_of_natDegree_ne hdegree)
  refine ⟨x, hmonic.mem_rootSet.mpr ?_⟩
  simpa only [eval_map, aeval_def] using hx
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma pow_injective_of_no_positive_power_eq_one {K : Type*} [Field K] {a : K}
    (ha : a ≠ 0) (hno : ∀ k : ℕ, 0 < k → a ^ k ≠ 1) :
    𝒢                  (fun k : ℕ ↦ a ^ k) := by
  intro m n he
  change a ^ m = a ^ n at he
  wlog hmn : m ≤ n generalizing m n
  · exact (this he.symm (le_of_not_ge hmn)).symm
  by_contra hne
  have hlt : m < n := lt_of_le_of_ne hmn hne
  have hpow : a ^ m * a ^ (n - m) = a ^ m * 1 := by
    rw [← pow_add, 𝔤                 hmn, ← he, mul_one]
  exact hno (n - m) (Nat.sub_pos_of_lt hlt) (mul_left_cancel₀ (pow_ne_zero _ ha) hpow)
lemma algEquiv_iterated_power_relation {F K : Type*} [Field F] [Field K]
    [Algebra F K] (σ : K ≃ₐ[F] K) {a : K} {r s : ℕ}
    (h : (σ a) ^ s = a ^ r) (m : ℕ) :
    ((σ ^ m) a) ^ (s ^ m) = a ^ (r ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc
      _ = (σ (((σ ^ m) a) ^ (s ^ m))) ^ s := by
        rw [pow_succ' σ, AlgEquiv.mul_apply, pow_succ s, pow_mul, map_pow]
      _ = (σ (a ^ (r ^ m))) ^ s := by rw [ih]
      _ = ((σ a) ^ s) ^ (r ^ m) := by rw [map_pow, pow_right_comm]
      _ = a ^ (r ^ (m + 1)) := by rw [h, ← pow_mul, pow_succ']
lemma exists_positive_algEquiv_power_fix_root {F K : Type*} [Field F] [Field K]
    [Algebra F K] {P : F[X]} (σ : K ≃ₐ[F] K) {a : K} (ha : a ∈ P.rootSet K) :
    ∃ m : ℕ, 0 < m ∧ (σ ^ m) a = a := by
  classical
  let ρ : (K ≃ₐ[F] K) →* Equiv.Perm (P.rootSet K) :=
    MulAction.toPermHom _ _
  refine ⟨orderOf (ρ σ), orderOf_pos _, ?_⟩
  have h : ρ (σ ^ orderOf (ρ σ)) = 1 := by rw [map_pow, pow_orderOf_eq_one]
  have hx := congrArg (fun τ : Equiv.Perm (P.rootSet K) ↦ (τ ⟨a, ha⟩).val) h
  exact hx
lemma eq_exponents_of_periodic_algEquiv_power_relation {F K : Type*} [Field F]
    [Field K] [Algebra F K] (σ : K ≃ₐ[F] K) {a : K} (ha : a ≠ 0)
    (hno : ∀ k : ℕ, 0 < k → a ^ k ≠ 1) {r s m : ℕ} (hm : 0 < m)
    (hperiod : (σ ^ m) a = a) (h : (σ a) ^ s = a ^ r) : r = s := by
  have he := algEquiv_iterated_power_relation σ h m
  rw [hperiod] at he
  have hnat := pow_injective_of_no_positive_power_eq_one ha hno he
  exact (Nat.pow_left_injective hm.ne' hnat).symm
lemma eq_exponents_of_conjugate_root_powers {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Normal F K] {P : F[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0) {a b : K}
    (ha : a ∈ P.rootSet K) (hb : b ∈ P.rootSet K)
    (hno : ∀ k : ℕ, 0 < k → a ^ k ≠ 1) {r s : ℕ} (he : a ^ r = b ^ s) : r = s := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_map_root hmonic hirr ha hb
  obtain ⟨m, hm, hperiod⟩ := exists_positive_algEquiv_power_fix_root σ ha
  exact eq_exponents_of_periodic_algEquiv_power_relation σ
    (root_ne_zero_of_constant_ne_zero hconst ha) hno hm hperiod (by rw [hσ]; exact he.symm)
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma root_pow_ne_one_of_no_cyclotomic {K : Type*} [Field K] [CharZero K]
    {J : ℤ[X]} (hmonic : J.Monic) (hirr : Irreducible (J.map (𝒜               ℚ)))
    (hcyc : ¬ HasCyclotomicDivisor J) {a : K}
    (ha : a ∈ (J.map (𝒜               ℚ)).rootSet K) {r : ℕ} (hr : 0 < r) :
    a ^ r ≠ 1 := by
  intro he
  have hfinite : IsOfFinOrder a := isOfFinOrder_iff_pow_eq_one.mpr ⟨r, hr, he⟩
  have horder := hfinite.orderOf_pos
  have hmin : J.map (𝒜               ℚ) = minpoly ℚ a :=
    minpoly.eq_of_irreducible_of_monic hirr (aeval_eq_zero_of_mem_rootSet ha) (hmonic.map _)
  have heq : cyclotomic (orderOf a) ℚ = J.map (𝒜               ℚ) :=
    (cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf a) horder).trans hmin.symm
  apply hcyc
  refine ⟨orderOf a, horder, (cyclotomic_dvd_iff_rational _ _).mpr ?_⟩
  rw [heq]
lemma eq_exponents_of_noncyclotomic_root_powers {K : Type*} [Field K] [CharZero K]
    [Normal ℚ K] {J : ℤ[X]} (hmonic : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (hcyc : ¬ HasCyclotomicDivisor J) {a b : K}
    (ha : a ∈ (J.map (𝒜               ℚ)).rootSet K)
    (hb : b ∈ (J.map (𝒜               ℚ)).rootSet K) {r s : ℕ}
    (he : a ^ r = b ^ s) : r = s := by
  apply eq_exponents_of_conjugate_root_powers (hmonic.map _) hirr ?_ ha hb
    (fun k hk ↦ root_pow_ne_one_of_no_cyclotomic hmonic hirr hcyc ha hk) he
  simpa only [coeff_map, 𝒱                  , 𝓶               ] using hconst
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma eq_exponents_of_noncyclotomic_complex_root_powers {J : ℤ[X]}
    (hmonic : J.Monic) (hirr : Irreducible (J.map (𝒜               ℚ)))
    (hconst : J.coeff 0 ≠ 0) (hcyc : ¬ HasCyclotomicDivisor J) {a b : ℂ}
    (ha : a ∈ (J.map (𝒜               ℂ)).roots)
    (hb : b ∈ (J.map (𝒜               ℂ)).roots) {r s : ℕ}
    (he : a ^ r = b ^ s) : r = s := by
  let P : ℚ[X] := J.map (𝒜               ℚ)
  have : Normal ℚ P.SplittingField := by
    convert (𝒶                                    P) using 1
    exact Subsingleton.elim _ _
  have hmap : P.map (algebraMap ℚ ℂ) = J.map (𝒜               ℂ) := by
    dsimp [P]
    rw [𝒰                 ]
    congr 1
  have ha' : a ∈ P.rootSet ℂ := by
    change a ∈ (P.map (algebraMap ℚ ℂ)).roots.toFinset
    rw [hmap]
    exact 𝒯.mpr                     ha
  have hb' : b ∈ P.rootSet ℂ := by
    change b ∈ (P.map (algebraMap ℚ ℂ)).roots.toFinset
    rw [hmap]
    exact 𝒯.mpr                     hb
  let j : P.SplittingField →ₐ[ℚ] ℂ := SplittingField.lift P (IsAlgClosed.splits _)
  have himage := (SplittingField.splits P).image_rootSet j
  rw [← himage] at ha' hb'
  obtain ⟨x, hx, rfl⟩ := ha'
  obtain ⟨y, hy, rfl⟩ := hb'
  apply eq_exponents_of_noncyclotomic_root_powers hmonic hirr hconst hcyc hx hy
  apply j.injective
  change j (x ^ r) = j (y ^ s)
  rw [map_pow, map_pow]
  exact he
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma polynomialRootPowers_complex_ne_zero {P : ℂ[X]} (hP : P ≠ 0) (r : ℕ) :
    polynomialRootPowers P r ≠ 0 := by
  intro hz
  have hl := polynomialRootPowers_leadingCoeff_of_splits P (IsAlgClosed.splits P) r
  rw [hz, leadingCoeff_zero] at hl
  exact (pow_ne_zero r (leadingCoeff_ne_zero.mpr hP)) hl.symm
lemma polynomialRootPowers_complex_roots {P : ℂ[X]} (hP : P ≠ 0) (r : ℕ) :
    (polynomialRootPowers P r).roots = P.roots.map (fun a ↦ a ^ r) := by
  rw [polynomialRootPowers_eq_prod, roots_C_mul _ (pow_ne_zero r (leadingCoeff_ne_zero.mpr hP))]
  have he : P.roots.map (fun a ↦ X - C (a ^ r)) =
      (P.roots.map (fun a ↦ a ^ r)).map (fun a ↦ X - C a) := by
    rw [𝒷               ]
    rfl
  rw [he, roots_multiset_prod_X_sub_C]
lemma rootPowers_isCoprime_of_distinct_exponents {J : ℤ[X]} (hmonic : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (hcyc : ¬ HasCyclotomicDivisor J) {r s : ℕ} (hrs : r ≠ s) :
    IsCoprime (polynomialRootPowers (J.map (𝒜               ℂ)) r)
      (polynomialRootPowers (J.map (𝒜               ℂ)) s) := by
  have hJ : J.map (𝒜               ℂ) ≠ 0 := (hmonic.map _).ne_zero
  rw [𝓊                                                     ℂ ℂ]
  intro z
  by_contra! h
  have hz₁ : z ∈ (polynomialRootPowers (J.map (𝒜               ℂ)) r).roots := by
    apply (mem_roots (polynomialRootPowers_complex_ne_zero hJ r)).mpr
    exact h.1
  have hz₂ : z ∈ (polynomialRootPowers (J.map (𝒜               ℂ)) s).roots := by
    apply (mem_roots (polynomialRootPowers_complex_ne_zero hJ s)).mpr
    exact h.2
  rw [polynomialRootPowers_complex_roots hJ] at hz₁ hz₂
  obtain ⟨a, ha, he₁⟩ := 𝓮.mp                hz₁
  obtain ⟨b, hb, he₂⟩ := 𝓮.mp                hz₂
  exact hrs (eq_exponents_of_noncyclotomic_complex_root_powers
    hmonic hirr hconst hcyc ha hb (he₁.trans he₂.symm))
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma comp_X_pow_eq_pow_zmod {p : ℕ} (hp : p.Prime) (f : (ZMod p)[X]) :
    f.comp (X ^ p) = f ^ p := by
  let : Fact p.Prime := ⟨hp⟩
  simpa only [ZMod.frobenius_zmod, 𝔬                ,
    𝔱                              ] using 𝔭                               p f
lemma prime_C_dvd_comp_X_pow_sub_pow (J : ℤ[X]) {p : ℕ} (hp : p.Prime) :
    C (p : ℤ) ∣ J.comp (X ^ p) - J ^ p := by
  apply (C_dvd_iff_dvd_coeff _ _).mpr
  intro i
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  have hz : (J.comp (X ^ p) - J ^ p).map (𝒜               (ZMod p)) = 0 := by
    simp only [𝓿                 , 𝓽                  , 𝓠                 ,
      𝓩               , comp_X_pow_eq_pow_zmod hp, sub_self]
  have hc := congrArg (fun f : (ZMod p)[X] ↦ f.coeff i) hz
  simpa only [𝔴                   , 𝔳                    , 𝒱                  ] using hc
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma resultant_map_injective {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hφ : 𝒢                  φ) (f g : R[X]) :
    resultant (f.map φ) (g.map φ) = φ (resultant f g) := by
  rw [natDegree_map_eq_of_injective hφ, natDegree_map_eq_of_injective hφ,
    resultant_map_map]
lemma monic_resultant_right_degree {R : Type*} [CommRing R] {f : R[X]}
    (hf : f.Monic) (g : R[X]) {n : ℕ} (hn : g.natDegree ≤ n) :
    resultant f g f.natDegree n = resultant f g := by
  have he : n = g.natDegree + (n - g.natDegree) := by omega
  rw [he, resultant_add_right_deg _ _ _ _ _ le_rfl]
  simp [hf.coeff_natDegree]
lemma pow_dvd_resultant_of_C_dvd_sub_mul {R : Type*} [CommRing R]
    {f g h : R[X]} (hf : f.Monic) {c : R} (hc : C c ∣ g - f * h) :
    c ^ f.natDegree ∣ resultant f g := by
  let N := g.natDegree + (h.natDegree + f.natDegree)
  have hpad := monic_resultant_right_degree hf g (n := N) (by dsimp [N]; omega)
  have he := resultant_add_mul_right f (g - f * h) h f.natDegree N
    (by dsimp [N]; omega) le_rfl
  rw [sub_add_cancel] at he
  rw [← hpad, he]
  obtain ⟨v, hv⟩ := hc
  rw [hv, resultant_C_mul_right]
  exact dvd_mul_right _ _
lemma prime_pow_degree_dvd_resultant_comp_X_pow {J : ℤ[X]} (hJ : J.Monic)
    {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ^ J.natDegree ∣ resultant J (J.comp (X ^ p)) := by
  apply pow_dvd_resultant_of_C_dvd_sub_mul (h := J ^ (p - 1)) hJ
  have he : J * J ^ (p - 1) = J ^ p := by
    rw [← pow_succ', 𝓯                  hp.one_le]
  rw [he]
  exact prime_C_dvd_comp_X_pow_sub_pow J hp
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma polynomialRootPowers_complex_monic {f : ℂ[X]} (hf : f.Monic) (r : ℕ) :
    (polynomialRootPowers f r).Monic := by
  rw [Monic, polynomialRootPowers_leadingCoeff_of_splits f (IsAlgClosed.splits f)]
  simp [hf.leadingCoeff]
lemma polynomialRootPowers_one_complex {f : ℂ[X]} (hf : f.Monic) :
    polynomialRootPowers f 1 = f := by
  rw [polynomialRootPowers_eq_prod]
  simp only [pow_one, hf.leadingCoeff, map_one, one_mul]
  exact ((IsAlgClosed.splits f).eq_prod_roots_of_monic hf).symm
lemma resultant_rootPowers_eq_comp_complex {f : ℂ[X]} (hf : f.Monic)
    (g : ℂ[X]) (r : ℕ) :
    resultant (polynomialRootPowers f r) g = resultant f (g.comp (X ^ r)) := by
  rw [resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _),
    resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _),
    (polynomialRootPowers_complex_monic hf r).leadingCoeff, hf.leadingCoeff,
    polynomialRootPowers_complex_roots hf.ne_zero]
  simp [𝒷               , 𝔲                   ]
lemma resultant_rootPowers_eq_comp_int {J : ℤ[X]} (hJ : J.Monic)
    (Q : ℤ[X]) (r : ℕ) :
    resultant (polynomialRootPowers J r) Q = resultant J (Q.comp (X ^ r)) := by
  have hinj : 𝒢                  (𝒜               ℂ) := 𝒪                 
  apply hinj
  rw [← resultant_map_injective _ hinj, ← resultant_map_injective _ hinj,
    polynomialRootPowers_map _ hinj, 𝓽                  ,
    𝓠                 , 𝓩               ]
  exact resultant_rootPowers_eq_comp_complex (hJ.map _) _ r
lemma prime_pow_degree_dvd_rootPower_resultant {J : ℤ[X]} (hJ : J.Monic)
    {p : ℕ} (hp : p.Prime) :
    (p : ℤ) ^ J.natDegree ∣ resultant (polynomialRootPowers J p) J := by
  rw [resultant_rootPowers_eq_comp_int hJ]
  exact prime_pow_degree_dvd_resultant_comp_X_pow hJ hp
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma complex_roots_nodup_of_rational_irreducible {J : ℤ[X]}
    (hJ : Irreducible (J.map (𝒜               ℚ))) :
    (J.map (𝒜               ℂ)).roots.Nodup := by
  have heq : (J.map (𝒜               ℚ)).map (algebraMap ℚ ℂ) =
      J.map (𝒜               ℂ) := by
    rw [𝒰                 ]
    congr 1
  rw [← heq]
  exact nodup_roots hJ.separable.map
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma polynomialRootPowers_prod_X_sub_C {ι : Type*} [Fintype ι]
    (x : ι → ℂ) (r : ℕ) :
    polynomialRootPowers (∏ i, (X - C (x i))) r = ∏ i, (X - C (x i ^ r)) := by
  have hm : (∏ i, (X - C (x i))).Monic :=
    monic_prod_of_monic _ _ (fun i _ ↦ monic_X_sub_C _)
  have hr : (∏ i, (X - C (x i))).roots = 𝓁.val.map           x := by
    convert roots_multiset_prod_X_sub_C (𝓁.val.map           x) using 1
    ·
      simp only [𝒷               , 𝓅                , 𝒾                           ]
  rw [polynomialRootPowers_eq_prod, hm.leadingCoeff, one_pow, map_one, one_mul, hr]
  simp only [𝒷               , 𝓅                , 𝒾                           ]
lemma exists_integer_root_family {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) :
    ∃ x : Fin J.natDegree → ℂ, 𝒢                  x ∧
      (∀ i, x i ∈ (J.map (𝒜               ℂ)).roots) ∧
      J.map (𝒜               ℂ) = ∏ i, (X - C (x i)) := by
  have h := exists_injective_complex_root_family (hJ.map (𝒜               ℂ))
    (complex_roots_nodup_of_rational_irreducible hirr)
  rwa [hJ.natDegree_map] at h
lemma root_power_family_factorization {ι : Type*} [Fintype ι]
    {J : ℤ[X]} (x : ι → ℂ)
    (hf : J.map (𝒜               ℂ) = ∏ i, (X - C (x i))) (r : ℕ) :
    (polynomialRootPowers J r).map (𝒜               ℂ) =
      ∏ i, (X - C (x i ^ r)) := by
  rw [polynomialRootPowers_map _ (show 𝒢                  (𝒜               ℂ)
    from 𝒪                 ), hf, polynomialRootPowers_prod_X_sub_C]
lemma root_power_family_injective {ι : Type*} {J : ℤ[X]} (x : ι → ℂ)
    (hx : 𝒢                  x) (hmem : ∀ i, x i ∈ (J.map (𝒜               ℂ)).roots)
    {r : ℕ} (hr : ∀ a ∈ (J.map (𝒜               ℂ)).roots,
      ∀ b ∈ (J.map (𝒜               ℂ)).roots, a ^ r = b ^ r → a = b) :
    𝒢                  (fun i ↦ x i ^ r) := by
  intro i j he
  exact hx (hr _ (hmem i) _ (hmem j) he)
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma option_prime_exponents_injective {ι : Type*} (p : ι → ℕ)
    (hpinj : 𝒢                  p) (hp : ∀ i, (p i).Prime) :
    𝒢                  (fun t : Option ι ↦ t.elim 1 p) := by
  intro t u he
  cases t with
  | none =>
    cases u with
    | none => rfl
    | some i => exact False.elim ((hp i).ne_one he.symm)
  | some i =>
    cases u with
    | none => exact False.elim ((hp i).ne_one he)
    | some j => exact congrArg some (hpinj he)
lemma root_power_pair_injective {ι β : Type*} {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (hcyc : ¬ HasCyclotomicDivisor J) (r : ι → ℕ) (hr : 𝒢                  r)
    (α : β → ℂ) (hα : 𝒢                  α)
    (hmem : ∀ a, α a ∈ (J.map (𝒜               ℂ)).roots)
    (hsep : ∀ t, ∀ a ∈ (J.map (𝒜               ℂ)).roots,
      ∀ b ∈ (J.map (𝒜               ℂ)).roots, a ^ r t = b ^ r t → a = b) :
    𝒢                  (fun z : ι × β ↦ α z.2 ^ r z.1) := by
  rintro ⟨t, a⟩ ⟨u, b⟩ he
  have htu : t = u := hr (eq_exponents_of_noncyclotomic_complex_root_powers
    hJ hirr hconst hcyc (hmem a) (hmem b) he)
  subst u
  have hab : a = b := hα (hsep t _ (hmem a) _ (hmem b) he)
  subst b
  rfl
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma root_power_determinant_upper_bound {ι : Type*} [Fintype ι]
    {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (hcyc : ¬ HasCyclotomicDivisor J)
    (p : ι → ℕ) (hpinj : 𝒢                  p) (hp : ∀ i, (p i).Prime)
    (α : Fin J.natDegree → ℂ) (hα : 𝒢                  α)
    (hmem : ∀ j, α j ∈ (J.map (𝒜               ℂ)).roots)
    (hfac : J.map (𝒜               ℂ) = ∏ j, (X - C (α j)))
    (hsep : ∀ i, ∀ a ∈ (J.map (𝒜               ℂ)).roots,
      ∀ b ∈ (J.map (𝒜               ℂ)).roots, a ^ p i = b ^ p i → a = b)
    (k : ℕ) {n : ℕ} (hn : 1 ≤ n)
    (e : Fin n ≃ (Σ t : Option ι, Fin (t.elim k (fun _ ↦ 1)) × Fin J.natDegree)) :
    ‖(confluentVandermonde (fun i ↦ α (e i).2.2 ^ ((e i).1.elim 1 p))).det‖ ≤
      (n : ℝ) ^ (J.natDegree * (k ^ 2 + k + 2 * 𝒦            ι)) *
        (J.map (𝒜               ℂ)).mahlerMeasure ^ (n * (k + ∑ i, p i)) := by
  let w (t : Option ι) := t.elim k (fun _ ↦ 1)
  let r (t : Option ι) := t.elim 1 p
  let x (t : Option ι) (a : Fin J.natDegree) := α a ^ r t
  have hx : 𝒢                  (fun z : Option ι × Fin J.natDegree ↦ x z.1 z.2) := by
    apply root_power_pair_injective hJ hirr hconst hcyc r
      (option_prime_exponents_injective p hpinj hp) α hα hmem
    intro t
    cases t with
    | none => simp [r]
    | some i => exact hsep i
  have hdim : n = J.natDegree * (k + 𝒦            ι) := by
    have h := (𝕎                  e).trans (card_repeated_option_family k)
    simpa only [𝒩               ] using h
  have hcount : (∑ i, rootPrefixMultiplicity (fun j ↦ x (e j).1 (e j).2.2) i) ≤
      J.natDegree * (k ^ 2 + 𝒦            ι) := by
    simpa only [w, 𝒩               , 𝓨                 , Option.elim_none,
      Option.elim_some, one_pow, 𝓲               , 𝓉               ,
      nsmul_eq_mul, mul_one, 𝓦          ] using sum_rootPrefixMultiplicity_repeated_le w x hx e
  have hexp : n + (∑ i, rootPrefixMultiplicity (fun j ↦ x (e j).1 (e j).2.2) i) ≤
      J.natDegree * (k ^ 2 + k + 2 * 𝒦            ι) := by
    calc
      _ ≤ n + J.natDegree * (k ^ 2 + 𝒦            ι) := 𝔙                   hcount n
      _ = _ := by rw [hdim]; ring
  have hupper := norm_det_confluentVandermonde_le_power
    (fun i ↦ α (e i).2.2 ^ (e i).1.elim 1 p)
  rw [prod_max_norm_option_root_powers k p α hfac e, ← pow_mul,
    𝓛            (k + ∑ i, p i) n] at hupper
  exact hupper.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by exact_mod_cast hn) hexp)
    (pow_nonneg (mahlerMeasure_nonneg _) _))
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open scoped BigOperators
lemma prod_symmetric_eq_lower_sq {ι M : Type*} [Fintype ι] [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [CommMonoid M] (f : ι → ι → M) (hsym : ∀ i j, f i j = f j i)
    (hdiag : ∀ i, f i i = 1) :
    (∏ i, ∏ j, f i j) = (∏ i, ∏ j ∈ 𝓃          i, f i j) ^ 2 := by
  classical
  have hf (i j : ι) : f i j =
      (if j < i then f i j else 1) * (if i < j then f i j else 1) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp [hdiag]
    · simp [h, not_lt_of_gt h]
  have he : (∏ i, ∏ j, if i < j then f i j else 1) =
      ∏ i, ∏ j, if j < i then f i j else 1 := by
    rw [𝔜               ]
    apply 𝒥                 rfl
    intro i hi
    apply 𝒥                 rfl
    intro j hj
    rw [hsym j i]
  calc
    (∏ i, ∏ j, f i j) = ∏ i, ∏ j,
        ((if j < i then f i j else 1) * (if i < j then f i j else 1)) := by
      exact 𝒥                 rfl (fun i _ ↦ 𝒥                 rfl (fun j _ ↦ hf i j))
    _ = (∏ i, ∏ j, if j < i then f i j else 1) *
        (∏ i, ∏ j, if i < j then f i j else 1) := by
      simp only [𝓗                      ]
    _ = (∏ i, ∏ j, if j < i then f i j else 1) ^ 2 := by rw [he, pow_two]
    _ = _ := by
      congr 1
      apply 𝒥                 rfl
      intro i hi
      simp only [← 𝓪                 ]
      congr 1
      ext j
      simp
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open scoped BigOperators Classical
lemma norm_det_confluentVandermonde_sq {n : ℕ} (x : Fin n → ℂ) :
    ‖(confluentVandermonde x).det‖ ^ 2 =
      ∏ i, ∏ j, if x i = x j then (1 : ℝ) else ‖x i - x j‖ := by
  rw [prod_symmetric_eq_lower_sq _
    (fun i j ↦ by
      by_cases h : x i = x j
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h), norm_sub_rev])
    (fun i ↦ by simp), det_confluentVandermonde, norm_prod]
  congr 1
  apply 𝒥                 rfl
  intro i hi
  rw [norm_prod, 𝓪                 ]
  apply 𝒥                 rfl
  intro j hj
  by_cases h : x j = x i
  · rw [if_neg (not_not_intro h), if_pos h.symm]
  · rw [if_pos h, if_neg (Ne.symm h)]
lemma norm_det_confluentVandermonde_sq_equiv {ι : Type*} [Fintype ι]
    {n : ℕ} (e : Fin n ≃ ι) (x : ι → ℂ) :
    ‖(confluentVandermonde (x ∘ e)).det‖ ^ 2 =
      ∏ i, ∏ j, if x i = x j then (1 : ℝ) else ‖x i - x j‖ := by
  rw [norm_det_confluentVandermonde_sq]
  simp only [𝓢                  ]
  calc
    _ = ∏ i : Fin n, ∏ j : ι,
        if x (e i) = x j then (1 : ℝ) else ‖x (e i) - x j‖ := by
      apply 𝒥                 rfl
      intro i hi
      exact e.prod_comp (fun j : ι ↦ if x (e i) = x j then (1 : ℝ) else ‖x (e i) - x j‖)
    _ = _ := e.prod_comp (fun i : ι ↦ ∏ j, if x i = x j then (1 : ℝ) else ‖x i - x j‖)
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open scoped BigOperators
lemma prod_repeated_pairs {ι M : Type*} [Fintype ι] [CommMonoid M]
    {β : ι → Type*} [∀ t, Fintype (β t)] (w : ι → ℕ)
    (F : ∀ t, β t → ∀ u, β u → M) :
    (∏ i : (Σ t, Fin (w t) × β t), ∏ j : (Σ t, Fin (w t) × β t),
      F i.1 i.2.2 j.1 j.2.2) =
      ∏ t, ∏ u, (∏ a, ∏ b, F t a u b) ^ (w t * w u) := by
  simp only [𝔍                 , 𝓾                     , 𝓓                ,
    𝓉               , 𝒩               ]
  apply 𝒥                 rfl
  intro t ht
  rw [𝔜               , ← 𝒻              ]
  apply 𝒥                 rfl
  intro u hu
  rw [𝒻              , ← pow_mul, 𝓛           ]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma nat_le_norm_intCast_of_dvd {a : ℕ} {z : ℤ} (hd : (a : ℤ) ∣ z) (hz : z ≠ 0) :
    (a : ℝ) ≤ ‖(z : ℂ)‖ := by
  have h := Int.natAbs_le_of_dvd_ne_zero hd hz
  have he : ‖(z : ℂ)‖ = (z.natAbs : ℝ) := by
    rw [𝓜                   , ← 𝔫           , ← 𝔟                 , 𝓙               ]
  rw [he]
  exact_mod_cast h
lemma one_le_norm_resultant_int {J Q : ℤ[X]}
    (hc : IsCoprime (J.map (𝒜               ℂ)) (Q.map (𝒜               ℂ))) :
    1 ≤ ‖resultant (J.map (𝒜               ℂ)) (Q.map (𝒜               ℂ))‖ := by
  have hinj : 𝒢                  (𝒜               ℂ) := 𝒪                 
  have hne := resultant_ne_zero _ _ hc
  rw [resultant_map_injective _ hinj] at hne ⊢
  have hz : resultant J Q ≠ 0 := by
    intro hz
    exact hne (by rw [hz, map_zero])
  simpa only [𝒱                  , 𝔉           ] using
    nat_le_norm_intCast_of_dvd (a := 1) (by simp) hz
lemma prime_pow_degree_le_norm_rootPower_resultant {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (hcyc : ¬ HasCyclotomicDivisor J) {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ J.natDegree ≤
      ‖resultant (polynomialRootPowers (J.map (𝒜               ℂ)) p)
        (J.map (𝒜               ℂ))‖ := by
  have hinj : 𝒢                  (𝒜               ℂ) := 𝒪                 
  have hc := rootPowers_isCoprime_of_distinct_exponents hJ hirr hconst hcyc hp.ne_one
  rw [polynomialRootPowers_one_complex (hJ.map _)] at hc
  have hne := resultant_ne_zero _ _ hc
  rw [← polynomialRootPowers_map _ hinj, resultant_map_injective _ hinj] at hne ⊢
  have hz : resultant (polynomialRootPowers J p) J ≠ 0 := by
    intro hz
    exact hne (by rw [hz, map_zero])
  have hd : ((p ^ J.natDegree : ℕ) : ℤ) ∣ resultant (polynomialRootPowers J p) J := by
    simpa only [𝔇           ] using prime_pow_degree_dvd_rootPower_resultant hJ hp
  simpa only [𝒱                  , 𝔇           ] using nat_le_norm_intCast_of_dvd hd hz
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma resultant_prod_X_sub_C {ι R : Type*} [Fintype ι] [CommRing R] [IsDomain R]
    (x : ι → R) (Q : R[X]) :
    resultant (∏ i, (X - C (x i))) Q = ∏ i, Q.eval (x i) := by
  rw [resultant_prod_left _ _ _ _ (by simp) le_rfl]
  simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ le_rfl]
lemma norm_resultant_eq_root_product {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℂ) (y : κ → ℂ) {f g : ℂ[X]}
    (hf : f = ∏ i, (X - C (x i))) (hg : g = ∏ j, (X - C (y j))) :
    ‖resultant f g‖ = ∏ i, ∏ j, ‖x i - y j‖ := by
  rw [hf, resultant_prod_X_sub_C, hg, norm_prod]
  simp only [eval_prod, eval_sub, eval_X, eval_C, norm_prod]
lemma eval_derivative_prod_X_sub_C {ι R : Type*} [Fintype ι] [CommRing R]
    (x : ι → R) (hx : 𝒢                  x) (i : ι) :
    (derivative (∏ j, (X - C (x j)))).eval (x i) =
      ∏ j, if x i = x j then (1 : R) else x i - x j := by
  have hc : (𝓁.filter           (fun j ↦ x j = x i)).card = 1 := by
    have he : 𝓁.filter           (fun j ↦ x j = x i) = {i} := by
      ext j
      simp [hx.eq_iff]
    rw [he, 𝕬                    ]
  have h := hasseDeriv_prod_X_sub_C_eval_multiplicity 𝓁           x (x i)
  rw [hc, hasseDeriv_one, 𝓪                 ] at h
  rw [h]
  apply 𝒥                 rfl
  intro j hj
  by_cases he : x j = x i
  · rw [if_neg (not_not_intro he), if_pos he.symm]
  · rw [if_pos he, if_neg (Ne.symm he)]
lemma norm_resultant_derivative_eq_root_product {ι : Type*} [Fintype ι]
    (x : ι → ℂ) (hx : 𝒢                  x) {f : ℂ[X]}
    (hf : f = ∏ i, (X - C (x i))) :
    ‖resultant f f.derivative‖ =
      ∏ i, ∏ j, if x i = x j then (1 : ℝ) else ‖x i - x j‖ := by
  rw [hf, resultant_prod_X_sub_C, norm_prod]
  apply 𝒥                 rfl
  intro i hi
  rw [eval_derivative_prod_X_sub_C x hx, norm_prod]
  apply 𝒥                 rfl
  intro j hj
  split_ifs <;> simp
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma norm_det_confluent_eq_resultant_product {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ t, Fintype (β t)] (w : ι → ℕ)
    (x : ∀ t, β t → ℂ) (f : ι → ℂ[X])
    (hf : ∀ t, f t = ∏ a, (X - C (x t a)))
    (hx : ∀ t, 𝒢                  (x t))
    (hdisj : ∀ t u, t ≠ u → ∀ a b, x t a ≠ x u b)
    {n : ℕ} (e : Fin n ≃ (Σ t, Fin (w t) × β t)) :
    ‖(confluentVandermonde (fun i ↦ x (e i).1 (e i).2.2)).det‖ ^ 2 =
      ∏ t, ∏ u, (if t = u then ‖resultant (f t) (f t).derivative‖
        else ‖resultant (f t) (f u)‖) ^ (w t * w u) := by
  have he := norm_det_confluentVandermonde_sq_equiv e (fun i ↦ x i.1 i.2.2)
  simp only [𝓅                ] at he
  rw [he, prod_repeated_pairs w (fun t a u b ↦
      if x t a = x u b then (1 : ℝ) else ‖x t a - x u b‖)]
  apply 𝒥                 rfl
  intro t ht
  apply 𝒥                 rfl
  intro u hu
  congr 1
  by_cases htu : t = u
  · subst u
    rw [if_pos rfl, norm_resultant_derivative_eq_root_product _ (hx t) (hf t)]
  · rw [if_neg htu, norm_resultant_eq_root_product _ _ (hf t) (hf u)]
    apply 𝒥                 rfl
    intro a ha
    apply 𝒥                 rfl
    intro b hb
    exact if_neg (hdisj t u htu a b)
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open scoped BigOperators
lemma option_symmetric_prod_lower {ι : Type*} [Fintype ι]
    (A : Option ι → Option ι → ℝ) (hA : ∀ t u, 1 ≤ A t u)
    (hsym : ∀ t u, A t u = A u t) (c : ι → ℝ)
    (hc0 : ∀ i, 0 ≤ c i) (hc : ∀ i, c i ≤ A (some i) none) :
    (∏ i, c i) ^ 2 ≤ ∏ t, ∏ u, A t u := by
  classical
  let B : Option ι → Option ι → ℝ := fun t u ↦
    match t, u with
    | none, some i => c i
    | some i, none => c i
    | _, _ => 1
  have hB0 (t u : Option ι) : 0 ≤ B t u := by
    cases t <;> cases u <;> simp [B, hc0]
  have hBA (t u : Option ι) : B t u ≤ A t u := by
    cases t with
    | none =>
      cases u with
      | none => exact hA _ _
      | some i => simpa only [B, hsym none (some i)] using hc i
    | some i =>
      cases u with
      | none => exact hc i
      | some j => exact hA _ _
  have h : (∏ t, ∏ u, B t u) ≤ ∏ t, ∏ u, A t u := 𝓎                   (fun t _ ↦ 𝔒                  (fun u _ ↦ hB0 t u))
    (fun t _ ↦ 𝓎                   (fun u _ ↦ hB0 t u) (fun u _ ↦ hBA t u))
  have he : (∏ t, ∏ u, B t u) = (∏ i, c i) ^ 2 := by
    simp [𝕄                  , B, pow_two]
  rwa [he] at h
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma one_le_norm_derivative_resultant_of_integer_root_family
    {ι : Type*} [Fintype ι] (J : ℤ[X]) (x : ι → ℂ)
    (hx : 𝒢                  x)
    (hJ : J.map (𝒜               ℂ) = ∏ i, (X - C (x i))) :
    1 ≤ ‖resultant (J.map (𝒜               ℂ))
      (J.map (𝒜               ℂ)).derivative‖ := by
  have hpos : 0 < ‖resultant (J.map (𝒜               ℂ))
      (J.map (𝒜               ℂ)).derivative‖ := by
    rw [norm_resultant_derivative_eq_root_product x hx hJ]
    apply 𝒽              
    intro i hi
    apply 𝒽              
    intro j hj
    split_ifs with he
    · exact zero_lt_one
    · exact norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hinj : 𝒢                  (𝒜               ℂ) := 𝒪                 
  have he : resultant (J.map (𝒜               ℂ))
      (J.map (𝒜               ℂ)).derivative = ((resultant J J.derivative : ℤ) : ℂ) := by
    rw [derivative_map, resultant_map_injective _ hinj]
    rfl
  rw [he] at hpos ⊢
  have hz : resultant J J.derivative ≠ 0 := by
    intro hz
    simp only [hz, 𝔧            , norm_zero, lt_self_iff_false] at hpos
  simpa only [𝔉           ] using nat_le_norm_intCast_of_dvd (a := 1) (by simp) hz
lemma root_families_disjoint_of_isCoprime {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℂ) (y : κ → ℂ) {f g : ℂ[X]}
    (hf : f = ∏ i, (X - C (x i))) (hg : g = ∏ j, (X - C (y j)))
    (hc : IsCoprime f g) (i : ι) (j : κ) : x i ≠ y j := by
  intro he
  have hfz : f.eval (x i) = 0 := by
    rw [hf, eval_prod]
    apply 𝓣                   (𝓳               i)
    simp
  have hgz : g.eval (x i) = 0 := by
    rw [hg, eval_prod]
    apply 𝓣                   (𝓳               j)
    simp [he]
  have h := (𝓊                                                     ℂ ℂ f g).mp hc (x i)
  exact h.elim (fun h ↦ h hfz) (fun h ↦ h hgz)
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma norm_resultant_comm (f g : ℂ[X]) : ‖resultant f g‖ = ‖resultant g f‖ := by
  rw [resultant_comm]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
lemma norm_det_confluent_ge_cross_product {ι : Type*} [Fintype ι]
    {β : Option ι → Type*} [∀ t, Fintype (β t)] (k : ℕ)
    (J : Option ι → ℤ[X]) (x : ∀ t, β t → ℂ)
    (hf : ∀ t, (J t).map (𝒜               ℂ) = ∏ a, (X - C (x t a)))
    (hx : ∀ t, 𝒢                  (x t))
    (hcop : ∀ t u, t ≠ u → IsCoprime ((J t).map (𝒜               ℂ))
      ((J u).map (𝒜               ℂ)))
    {n : ℕ} (e : Fin n ≃ (Σ t : Option ι, Fin (t.elim k (fun _ ↦ 1)) × β t)) :
    (∏ i : ι, ‖resultant ((J (some i)).map (𝒜               ℂ))
      ((J none).map (𝒜               ℂ))‖) ^ (2 * k) ≤
      ‖(confluentVandermonde (fun i ↦ x (e i).1 (e i).2.2)).det‖ ^ 2 := by
  let f (t : Option ι) := (J t).map (𝒜               ℂ)
  let w (t : Option ι) := t.elim k (fun _ ↦ 1)
  let A (t u : Option ι) : ℝ :=
    (if t = u then ‖resultant (f t) (f t).derivative‖
      else ‖resultant (f t) (f u)‖) ^ (w t * w u)
  have hA (t u : Option ι) : 1 ≤ A t u := by
    apply one_le_pow₀
    by_cases htu : t = u
    · subst u
      rw [if_pos rfl]
      exact one_le_norm_derivative_resultant_of_integer_root_family (J t) (x t) (hx t) (hf t)
    · rw [if_neg htu]
      exact one_le_norm_resultant_int (hcop t u htu)
  have hsym (t u : Option ι) : A t u = A u t := by
    by_cases htu : t = u
    · subst u; rfl
    · simp only [A, if_neg htu, if_neg (Ne.symm htu)]
      rw [norm_resultant_comm, 𝓛           ]
  have h := option_symmetric_prod_lower A hA hsym
    (fun i ↦ ‖resultant (f (some i)) (f none)‖ ^ k)
    (fun i ↦ pow_nonneg (norm_nonneg _) _)
    (fun i ↦ by simp [A, w])
  have he := norm_det_confluent_eq_resultant_product w x f hf hx
    (fun t u htu a b ↦ root_families_disjoint_of_isCoprime
      (x t) (x u) (hf t) (hf u) (hcop t u htu) a b) e
  rw [he]
  simpa only [𝒻              , ← pow_mul, 𝓛            k 2, A, f] using h
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma root_power_determinant_lower_bound {ι : Type*} [Fintype ι]
    {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (hcyc : ¬ HasCyclotomicDivisor J)
    (p : ι → ℕ) (hpinj : 𝒢                  p) (hp : ∀ i, (p i).Prime)
    (α : Fin J.natDegree → ℂ) (hα : 𝒢                  α)
    (hmem : ∀ j, α j ∈ (J.map (𝒜               ℂ)).roots)
    (hfac : J.map (𝒜               ℂ) = ∏ j, (X - C (α j)))
    (hsep : ∀ i, ∀ a ∈ (J.map (𝒜               ℂ)).roots,
      ∀ b ∈ (J.map (𝒜               ℂ)).roots, a ^ p i = b ^ p i → a = b)
    (k : ℕ) {n : ℕ}
    (e : Fin n ≃ (Σ t : Option ι, Fin (t.elim k (fun _ ↦ 1)) × Fin J.natDegree)) :
    (∏ i, (p i : ℝ)) ^ (2 * J.natDegree * k) ≤
      ‖(confluentVandermonde (fun i ↦
        α (e i).2.2 ^ ((e i).1.elim 1 p))).det‖ ^ 2 := by
  let r (t : Option ι) := t.elim 1 p
  let f (t : Option ι) := polynomialRootPowers J (r t)
  let x (t : Option ι) (a : Fin J.natDegree) := α a ^ r t
  have hr : 𝒢                  r := by
    intro t u he
    cases t with
    | none =>
      cases u with
      | none => rfl
      | some i => exact False.elim ((hp i).ne_one he.symm)
    | some i =>
      cases u with
      | none => exact False.elim ((hp i).ne_one he)
      | some j => exact congrArg some (hpinj he)
  have hf (t : Option ι) : (f t).map (𝒜               ℂ) =
      ∏ a, (X - C (x t a)) := root_power_family_factorization α hfac (r t)
  have hx (t : Option ι) : 𝒢                  (x t) := by
    cases t with
    | none => simpa only [x, r, Option.elim_none, pow_one] using hα
    | some i => exact root_power_family_injective α hα hmem (hsep i)
  have hcop (t u : Option ι) (htu : t ≠ u) :
      IsCoprime ((f t).map (𝒜               ℂ)) ((f u).map (𝒜               ℂ)) := by
    simp only [f, polynomialRootPowers_map _
      (show 𝒢                  (𝒜               ℂ) from 𝒪                 )]
    exact rootPowers_isCoprime_of_distinct_exponents hJ hirr hconst hcyc
      (fun he ↦ htu (hr he))
  have hdet := norm_det_confluent_ge_cross_product k f x hf hx hcop e
  have hpbound (i : ι) : (p i : ℝ) ^ J.natDegree ≤
      ‖resultant ((f (some i)).map (𝒜               ℂ))
        ((f none).map (𝒜               ℂ))‖ := by
    change (p i : ℝ) ^ J.natDegree ≤
      ‖resultant ((polynomialRootPowers J (p i)).map (𝒜               ℂ))
        ((polynomialRootPowers J 1).map (𝒜               ℂ))‖
    rw [polynomialRootPowers_map _ (show 𝒢                  (𝒜               ℂ)
      from 𝒪                 ), polynomialRootPowers_map _
      (show 𝒢                  (𝒜               ℂ) from 𝒪                 ),
      polynomialRootPowers_one_complex (hJ.map _)]
    exact prime_pow_degree_le_norm_rootPower_resultant hJ hirr hconst hcyc (hp i)
  have hprod : (∏ i, (p i : ℝ) ^ J.natDegree) ≤
      ∏ i, ‖resultant ((f (some i)).map (𝒜               ℂ))
        ((f none).map (𝒜               ℂ))‖ :=
    𝓎                   (fun i _ ↦ by positivity) (fun i _ ↦ hpbound i)
  have hpow := pow_le_pow_left₀ (𝔒                  (fun i _ ↦ by positivity)) hprod (2 * k)
  rw [𝒻              , ← pow_mul] at hpow
  have he : J.natDegree * (2 * k) = 2 * J.natDegree * k := by ring
  rw [he] at hpow
  exact hpow.trans hdet
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
lemma prime_family_mahler_power_inequality {ι : Type*} [Fintype ι]
    {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (hcyc : ¬ HasCyclotomicDivisor J)
    (p : ι → ℕ) (hpinj : 𝒢                  p) (hp : ∀ i, (p i).Prime)
    (hsep : ∀ i, ∀ a ∈ (J.map (𝒜               ℂ)).roots,
      ∀ b ∈ (J.map (𝒜               ℂ)).roots, a ^ p i = b ^ p i → a = b)
    {k : ℕ} (hk : 0 < k) :
    (∏ i, (p i : ℝ)) ^ (2 * J.natDegree * k) ≤
      (((J.natDegree * (k + 𝒦            ι) : ℕ) : ℝ) ^
          (J.natDegree * (k ^ 2 + k + 2 * 𝒦            ι)) *
        (J.map (𝒜               ℂ)).mahlerMeasure ^
          (J.natDegree * (k + 𝒦            ι) * (k + ∑ i, p i))) ^ 2 := by
  obtain ⟨α, hα, hmem, hfac⟩ := exists_integer_root_family hJ hirr
  let n := J.natDegree * (k + 𝒦            ι)
  have hd : 0 < J.natDegree := by
    have h := hirr.natDegree_pos
    rwa [hJ.natDegree_map] at h
  have hn : 1 ≤ n := Nat.mul_pos hd (Nat.add_pos_left hk _)
  have hc : 𝒦            (Σ t : Option ι,
      Fin (t.elim k (fun _ ↦ 1)) × Fin J.natDegree) = n := by
    simpa only [𝒩               ] using card_repeated_option_family (β := Fin J.natDegree) k
  let e : Fin n ≃ (Σ t : Option ι, Fin (t.elim k (fun _ ↦ 1)) × Fin J.natDegree) :=
    (𝓻                        hc).symm
  have hl := root_power_determinant_lower_bound hJ hirr hconst hcyc p hpinj hp
    α hα hmem hfac hsep k e
  have hu := root_power_determinant_upper_bound hJ hirr hconst hcyc p hpinj hp
    α hα hmem hfac hsep k hn e
  exact hl.trans (pow_le_pow_left₀ (norm_nonneg _) hu 2)
lemma prime_family_mahler_log_inequality {ι : Type*} [Fintype ι]
    {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (hcyc : ¬ HasCyclotomicDivisor J)
    (p : ι → ℕ) (hpinj : 𝒢                  p) (hp : ∀ i, (p i).Prime)
    (hsep : ∀ i, ∀ a ∈ (J.map (𝒜               ℂ)).roots,
      ∀ b ∈ (J.map (𝒜               ℂ)).roots, a ^ p i = b ^ p i → a = b)
    {k : ℕ} (hk : 0 < k) :
    (k : ℝ) * (∑ i, 𝒞        (p i : ℝ)) ≤
      ((k : ℝ) ^ 2 + k + 2 * (𝒦            ι : ℝ)) *
          𝒞        ((J.natDegree : ℝ) * (k + (𝒦            ι : ℝ))) +
        ((k : ℝ) + 𝒦            ι) * (k + ∑ i, (p i : ℝ)) *
          𝒞        (J.map (𝒜               ℂ)).mahlerMeasure := by
  have hd : 0 < (J.natDegree : ℝ) := by
    have h := hirr.natDegree_pos
    rw [hJ.natDegree_map] at h
    exact_mod_cast h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hprod : 0 < ∏ i, (p i : ℝ) :=
    𝒽               (fun i _ ↦ by exact_mod_cast (hp i).pos)
  have hM : 0 < (J.map (𝒜               ℂ)).mahlerMeasure :=
    mahlerMeasure_pos_of_ne_zero (hJ.map _).ne_zero
  have hN : 0 < (J.natDegree : ℝ) * (k + (𝒦            ι : ℝ)) := by positivity
  have hNcast : (0 : ℝ) < ((J.natDegree * (k + 𝒦            ι) : ℕ) : ℝ) := by
    simpa only [𝓈           , 𝔊           ] using hN
  have hbound := prime_family_mahler_power_inequality hJ hirr hconst hcyc p hpinj hp hsep hk
  have hlog := 𝒬               (pow_pos hprod _) hbound
  simp only [𝒴           ] at hlog
  rw [𝓐            (pow_ne_zero _ hNcast.ne') (pow_ne_zero _ hM.ne'), 𝒴           , 𝒴           ] at hlog
  rw [𝓬             (fun i _ ↦ by exact_mod_cast (hp i).ne_zero)] at hlog
  simp only [𝓈           , 𝔊           , 𝔇           , 𝓒             ,
    𝔪           ] at hlog
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * (J.natDegree : ℝ) by positivity)).mp
  convert! hlog using 1 <;> ring
end OdlyzkoPoonen

namespace OdlyzkoPoonen
lemma primitiveRoot_mul_of_coprime {M : Type*} [CommMonoid M]
    {x y : M} {r s : ℕ} (hx : IsPrimitiveRoot x r) (hy : IsPrimitiveRoot y s)
    (hrs : r.Coprime s) : IsPrimitiveRoot (x * y) (r * s) := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  have hc : (orderOf x).Coprime (orderOf y) := by
    rwa [← hx.eq_orderOf, ← hy.eq_orderOf]
  rw [(Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime hc,
    ← hx.eq_orderOf, ← hy.eq_orderOf]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
lemma coprime_odd_or_odd {a b : ℕ} (h : a.Coprime b) : Odd a ∨ Odd b := by
  by_cases ha : Odd a
  · exact Or.inl ha
  · right
    have he : 2 ∣ a := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ha)
    exact (h.of_dvd_left he).odd_of_left
lemma order_le_totient_sq_with_odd (n : ℕ) :
    n ≤ 2 * n.totient ^ 2 ∧ (Odd n → n ≤ n.totient ^ 2) := by
  refine Nat.recOnPrimeCoprime ?_ ?_ ?_ n
  · simp
  · intro p e hp
    cases e with
    | zero => simp
    | succ e =>
      rw [Nat.totient_prime_pow_succ hp]
      have hx : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.pos
      by_cases hp2 : p = 2
      · subst p
        simp only [Nat.reduceSub, mul_one, pow_succ]
        constructor
        · nlinarith
        · intro ho
          have ht := 𝔔.mp           ho
          norm_num at ht
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hs : p ≤ (p - 1) ^ 2 := by
          have he : p - 1 + 1 = p := 𝓯                  (by omega)
          nlinarith
        have hx2 : p ^ e ≤ (p ^ e) ^ 2 := by nlinarith
        have hstrong : p ^ (e + 1) ≤ (p ^ e * (p - 1)) ^ 2 := by
          rw [pow_succ, mul_pow]
          exact 𝒹              hx2 hs
        exact ⟨by omega, fun _ ↦ hstrong⟩
  · intro a b _ _ hab ha hb
    rw [Nat.totient_mul hab, mul_pow]
    constructor
    · rcases coprime_odd_or_odd hab with hoa | hob
      · have h := 𝒹              (ha.2 hoa) hb.1
        nlinarith
      · have h := 𝒹              ha.1 (hb.2 hob)
        nlinarith
    · intro ho
      exact 𝒹              (ha.2 (𝔔.mp           ho).1) (hb.2 (𝔔.mp           ho).2)
lemma order_le_two_totient_sq (n : ℕ) : n ≤ 2 * n.totient ^ 2 :=
  (order_le_totient_sq_with_odd n).1
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
def polynomialRootRatios {F K : Type*} [Field F] [Field K] [Algebra F K]
    (P : F[X]) : Finset K := by
  classical
  exact ((P.aroots K).toFinset ×ˢ (P.aroots K).toFinset).image (fun ab ↦ ab.1 / ab.2)
lemma mem_polynomialRootRatios {F K : Type*} [Field F] [Field K] [Algebra F K]
    {P : F[X]} {z : K} : z ∈ polynomialRootRatios P ↔
      ∃ a ∈ P.rootSet K, ∃ b ∈ P.rootSet K, a / b = z := by
  classical
  rw [polynomialRootRatios, 𝕨               ]
  constructor
  · rintro ⟨⟨a, b⟩, hab, he⟩
    exact ⟨a, (𝓫.mp                  hab).1, b, (𝓫.mp                  hab).2, he⟩
  · rintro ⟨a, ha, b, hb, he⟩
    exact ⟨(a, b), 𝓫.mpr                  ⟨ha, hb⟩, he⟩
lemma card_polynomialRootRatios_le {F K : Type*} [Field F] [Field K] [Algebra F K]
    (P : F[X]) : (polynomialRootRatios (K := K) P).card ≤ P.natDegree ^ 2 := by
  classical
  have hcard : (P.aroots K).toFinset.card ≤ P.natDegree :=
    (𝔷                         _).trans P.card_roots_map_le_natDegree
  calc
    _ ≤ ((P.aroots K).toFinset ×ˢ (P.aroots K).toFinset).card := 𝕰                   
    _ = ((P.aroots K).toFinset.card) ^ 2 := by rw [𝕮                  ]; ring
    _ ≤ _ := 𝒸                   hcard 2
lemma algEquiv_map_mem_polynomialRootRatios {F K : Type*} [Field F] [Field K]
    [Algebra F K] {P : F[X]} (σ : K ≃ₐ[F] K) {z : K}
    (hz : z ∈ polynomialRootRatios P) : σ z ∈ polynomialRootRatios P := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_polynomialRootRatios.mp hz
  exact mem_polynomialRootRatios.mpr ⟨σ a, algEquiv_map_mem_rootSet σ ha,
    σ b, algEquiv_map_mem_rootSet σ hb, (map_div₀ σ a b).symm⟩
lemma primitiveRoots_subset_polynomialRootRatios {K : Type*} [Field K] [CharZero K]
    [Normal ℚ K] {P : ℚ[X]} {r : ℕ} (hr : 0 < r) {z : K}
    (hz : z ∈ polynomialRootRatios P) (hprim : IsPrimitiveRoot z r) :
    primitiveRoots r K ⊆ polynomialRootRatios P := by
  intro y hy
  obtain ⟨σ, hσ⟩ := exists_algEquiv_map_primitiveRoot hr hprim
    ((mem_primitiveRoots hr).mp hy)
  rw [← hσ]
  exact algEquiv_map_mem_polynomialRootRatios σ hz
lemma totient_le_degree_sq_of_primitive_root_ratio {K : Type*} [Field K] [CharZero K]
    [Normal ℚ K] {P : ℚ[X]} {r : ℕ} (hr : 0 < r) {z : K}
    (hz : z ∈ polynomialRootRatios P) (hprim : IsPrimitiveRoot z r) :
    r.totient ≤ P.natDegree ^ 2 := by
  rw [← hprim.card_primitiveRoots]
  exact (𝓂                   (primitiveRoots_subset_polynomialRootRatios hr hz hprim)).trans
    (card_polynomialRootRatios_le P)
lemma order_le_two_degree_four_of_primitive_root_ratio {K : Type*} [Field K] [CharZero K]
    [Normal ℚ K] {P : ℚ[X]} {r : ℕ} (hr : 0 < r) {z : K}
    (hz : z ∈ polynomialRootRatios P) (hprim : IsPrimitiveRoot z r) :
    r ≤ 2 * P.natDegree ^ 4 := by
  have ht := totient_le_degree_sq_of_primitive_root_ratio hr hz hprim
  have hsq := 𝒸                   ht 2
  have ho := order_le_two_totient_sq r
  nlinarith
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators
def HasRootRatioOrder {F : Type*} [Field F] (P : F[X]) (K : Type*) [Field K]
    [Algebra F K] (r : ℕ) : Prop :=
  ∃ z ∈ polynomialRootRatios (K := K) P, IsPrimitiveRoot z r
lemma hasRootRatioOrder_one {F K : Type*} [Field F] [Field K] [Algebra F K]
    {P : F[X]} (hconst : P.coeff 0 ≠ 0) (hne : (P.rootSet K).Nonempty) :
    HasRootRatioOrder P K 1 := by
  obtain ⟨a, ha⟩ := hne
  refine ⟨1, mem_polynomialRootRatios.mpr ⟨a, ha, a, ha, ?_⟩, IsPrimitiveRoot.one⟩
  exact div_self (root_ne_zero_of_constant_ne_zero hconst ha)
lemma HasRootRatioOrder.mul_of_coprime {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Normal F K] {P : F[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0) {r s : ℕ}
    (hr : HasRootRatioOrder P K r) (hs : HasRootRatioOrder P K s)
    (hrs : r.Coprime s) : HasRootRatioOrder P K (r * s) := by
  obtain ⟨z, hz, hzr⟩ := hr
  obtain ⟨w, hw, hws⟩ := hs
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_polynomialRootRatios.mp hz
  obtain ⟨c, hc, d, hd, rfl⟩ := mem_polynomialRootRatios.mp hw
  obtain ⟨σ, hσ⟩ := exists_algEquiv_map_root hmonic hirr hc ha
  have hds := algEquiv_map_mem_rootSet σ hd
  have hs' : IsPrimitiveRoot (a / σ d) s := by
    simpa only [map_div₀, hσ] using hws.map_of_injective σ.injective
  have hm := primitiveRoot_mul_of_coprime hzr.inv hs' hrs
  have ha0 := root_ne_zero_of_constant_ne_zero hconst ha
  have hb0 := root_ne_zero_of_constant_ne_zero hconst hb
  have hd0 := root_ne_zero_of_constant_ne_zero hconst hds
  have he : (a / b)⁻¹ * (a / σ d) = b / σ d := by field_simp
  rw [he] at hm
  exact ⟨b / σ d, mem_polynomialRootRatios.mpr ⟨b, hb, σ d, hds, rfl⟩, hm⟩
lemma hasRootRatioOrder_prod_primes {F K : Type*} [Field F] [Field K]
    [Algebra F K] [Normal F K] {P : F[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0)
    (hne : (P.rootSet K).Nonempty) (t : Finset ℕ)
    (hprime : ∀ p ∈ t, p.Prime) (horder : ∀ p ∈ t, HasRootRatioOrder P K p) :
    HasRootRatioOrder P K (∏ p ∈ t, p) := by
  classical
  induction t using 𝕪                   with
  | empty => simpa using hasRootRatioOrder_one hconst hne
  | @insert p t hp ih =>
    rw [𝕡                  hp]
    apply HasRootRatioOrder.mul_of_coprime hmonic hirr hconst
      (horder p (𝔁                      _ _))
      (ih (fun q hq ↦ hprime q (𝓔                        hq))
        (fun q hq ↦ horder q (𝓔                        hq)))
    apply Nat.coprime_prod_right_iff.mpr
    intro q hq
    apply (Nat.coprime_primes (hprime p (𝔁                      _ _))
      (hprime q (𝓔                        hq))).mpr
    intro he
    exact hp (he ▸ hq)
lemma prime_bad_power_hasRootRatioOrder {F K : Type*} [Field F] [Field K]
    [Algebra F K] {P : F[X]} (hconst : P.coeff 0 ≠ 0) {p : ℕ}
    (hp : p.Prime) (hbad : ¬ 𝓆         (fun x : K ↦ x ^ p) (P.rootSet K)) :
    HasRootRatioOrder P K p := by
  classical
  simp only [𝓆        , not_forall] at hbad
  obtain ⟨a, ha, b, hb, he, hne⟩ := hbad
  have hb0 := root_ne_zero_of_constant_ne_zero hconst hb
  refine ⟨a / b, mem_polynomialRootRatios.mpr ⟨a, ha, b, hb, rfl⟩, ?_⟩
  apply isPrimitiveRoot_of_mem_nthRootsFinset hp
  · apply (mem_nthRootsFinset hp.pos 1).mpr
    rw [div_pow, he, div_self (pow_ne_zero _ hb0)]
  · intro h
    exact hne (((div_eq_iff hb0).mp h).trans (one_mul b))
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Filter
open scoped Topology
lemma tendsto_log_div_sqrt_atTop :
    Tendsto (fun x : ℝ ↦ 𝒞        x / 𝓥         x) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  simpa only [← 𝕷                ] using h
lemma eventually_theta_ge_half_log_two_mul :
    ∀ᶠ x : ℝ in atTop, (𝒞        2 / 2) * x ≤ Chebyshev.theta x := by
  have hlog2 : 0 < 𝒞        2 := 𝓇            (by norm_num)
  have hc : Tendsto (fun x : ℝ ↦ (𝒞        2 + 𝒞        3) / x) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (𝓝 0)).const_mul
        (𝒞        2 + 𝒞        3)
  have hl : Tendsto (fun x : ℝ ↦ 𝒞        x / x) atTop (𝓝 0) :=
    𝓺.tendsto_div_nhds_zero                          
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    hc.eventually_le_const (by positivity : 0 < 𝒞        2 / 6),
    hl.eventually_le_const (by positivity : 0 < 𝒞        2 / 6),
    tendsto_log_div_sqrt_atTop.eventually_le_const (by positivity : 0 < 𝒞        2 / 12)]
    with x hx hcx hlx hsx
  have hx0 : 0 < x := by linarith
  have hs0 : 0 < 𝓥         x := 𝕶.mpr             hx0
  have hc' := (div_le_iff₀ hx0).mp hcx
  have hl' := (div_le_iff₀ hx0).mp hlx
  have hs' := (div_le_iff₀ hs0).mp hsx
  have hsbound : 2 * 𝓥         x * 𝒞        x ≤ (𝒞        2 / 6) * x := by
    calc
      _ ≤ 2 * 𝓥         x * ((𝒞        2 / 12) * 𝓥         x) :=
        mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = (𝒞        2 / 6) * (𝓥         x) ^ 2 := by ring
      _ = _ := by rw [𝕸            hx0.le]
  have hshift : 𝒞        (x + 2) ≤ 𝒞        3 + 𝒞        x := by
    have h := 𝒬               (by linarith : 0 < x + 2)
      (by linarith : x + 2 ≤ 3 * x)
    rwa [𝓐            (by norm_num : (3 : ℝ) ≠ 0) hx0.ne'] at h
  have htheta := Chebyshev.theta_ge' hx
  nlinarith
lemma eventually_theta_eight_mul_sub_ge :
    ∀ᶠ x : ℝ in atTop, x ≤ Chebyshev.theta (8 * x) - Chebyshev.theta x := by
  have ht : Tendsto (fun x : ℝ ↦ 8 * x) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0 : ℝ) < 8)).mpr tendsto_id
  have hlog : (1 / 2 : ℝ) ≤ 𝒞        2 := by
    have h := 𝕹                              (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    linarith
  have hlog4 : 𝒞        4 = 2 * 𝒞        2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, 𝒴           ]
    norm_num
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    ht.eventually eventually_theta_ge_half_log_two_mul] with x hx hlower
  have hupper := Chebyshev.theta_le_log4_mul_x hx
  rw [hlog4] at hupper
  nlinarith [mul_nonneg (sub_nonneg.mpr hlog) hx]
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open scoped BigOperators
def primesInInterval (a b : ℕ) : Finset ℕ := 𝔅            b \ 𝔅            a
def primeIntervalProduct (a b : ℕ) : ℕ := ∏ p ∈ primesInInterval a b, p
lemma mem_primesInInterval {a b p : ℕ} :
    p ∈ primesInInterval a b ↔ p.Prime ∧ a < p ∧ p ≤ b := by
  simp only [primesInInterval, 𝕥               , 𝓴               ]
  constructor
  · rintro ⟨⟨hb, hp⟩, ha⟩
    exact ⟨hp, lt_of_not_ge (fun hpa ↦ ha ⟨hpa, hp⟩), hb⟩
  · rintro ⟨hp, ha, hb⟩
    exact ⟨⟨hb, hp⟩, by omega⟩
lemma primeIntervalProduct_pos (a b : ℕ) : 0 < primeIntervalProduct a b := by
  apply 𝒽              
  intro p hp
  exact (mem_primesInInterval.mp hp).1.pos
lemma log_primeIntervalProduct {a b : ℕ} (hab : a ≤ b) :
    𝒞        (primeIntervalProduct a b : ℝ) =
      Chebyshev.theta (b : ℝ) - Chebyshev.theta (a : ℝ) := by
  rw [primeIntervalProduct, 𝔂            , 𝓬            ]
  · rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log]
    exact 𝕙                       (Nat.primesLE_mono hab)
  · intro p hp
    exact_mod_cast (mem_primesInInterval.mp hp).1.ne_zero
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Filter
lemma eventually_exp_le_primeIntervalProduct :
    ∀ᶠ n : ℕ in atTop, 𝒿        (n : ℝ) ≤ (primeIntervalProduct n (8 * n) : ℝ) := by
  filter_upwards [eventually_theta_eight_mul_sub_ge.natCast_atTop] with n hn
  have hp : (0 : ℝ) < (primeIntervalProduct n (8 * n) : ℝ) :=
    𝔈.mpr            (primeIntervalProduct_pos _ _)
  apply (𝓸.mpr               ?_).trans_eq (𝓱            hp)
  rw [log_primeIntervalProduct (by omega : n ≤ 8 * n)]
  simpa only [𝓈           , 𝓒             ] using hn
lemma exists_threshold_exp_le_primeIntervalProduct :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
      𝒿        (n : ℝ) ≤ (primeIntervalProduct n (8 * n) : ℝ) := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp eventually_exp_le_primeIntervalProduct
  exact ⟨max 1 n₀, le_max_left _ _, fun n hn ↦ hn₀ n ((le_max_right _ _).trans hn)⟩
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators
lemma exists_prime_separating_root_powers_of_product_lt {K : Type*}
    [Field K] [CharZero K] [Normal ℚ K] {P : ℚ[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0)
    (hne : (P.rootSet K).Nonempty) (t : Finset ℕ) (hprime : ∀ p ∈ t, p.Prime)
    (hlarge : 2 * P.natDegree ^ 4 < ∏ p ∈ t, p) :
    ∃ p ∈ t, 𝓆         (fun x : K ↦ x ^ p) (P.rootSet K) := by
  classical
  by_contra! hbad
  have horder : HasRootRatioOrder P K (∏ p ∈ t, p) :=
    hasRootRatioOrder_prod_primes hmonic hirr hconst hne t hprime
      (fun p hp ↦ prime_bad_power_hasRootRatioOrder hconst (hprime p hp) (hbad p hp))
  obtain ⟨z, hz, hprim⟩ := horder
  have hpos : 0 < ∏ p ∈ t, p := 𝒽               (fun p hp ↦ (hprime p hp).pos)
  exact (not_lt_of_ge (order_le_two_degree_four_of_primitive_root_ratio hpos hz hprim)) hlarge
lemma exists_prime_in_interval_separating_root_powers {K : Type*}
    [Field K] [CharZero K] [Normal ℚ K] {P : ℚ[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0)
    (hne : (P.rootSet K).Nonempty) {a b : ℕ}
    (hlarge : 2 * P.natDegree ^ 4 < primeIntervalProduct a b) :
    ∃ p : ℕ, p.Prime ∧ a < p ∧ p ≤ b ∧
      𝓆         (fun x : K ↦ x ^ p) (P.rootSet K) := by
  obtain ⟨p, hp, hinj⟩ := exists_prime_separating_root_powers_of_product_lt
    hmonic hirr hconst hne (primesInInterval a b)
    (fun p hp ↦ (mem_primesInInterval.mp hp).1) hlarge
  exact ⟨p, (mem_primesInInterval.mp hp).1, (mem_primesInInterval.mp hp).2.1,
    (mem_primesInInterval.mp hp).2.2, hinj⟩
lemma exists_prime_separating_root_powers_of_log_lt {K : Type*}
    [Field K] [CharZero K] [Normal ℚ K] {P : ℚ[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0)
    (hsplit : (P.map (algebraMap ℚ K)).Splits) {n : ℕ}
    (hgrowth : 𝒿        (n : ℝ) ≤ (primeIntervalProduct n (8 * n) : ℝ))
    (hlog : 𝒞        (2 * (P.natDegree : ℝ) ^ 4) < (n : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 8 * n ∧
      𝓆         (fun x : K ↦ x ^ p) (P.rootSet K) := by
  apply exists_prime_in_interval_separating_root_powers hmonic hirr hconst
    (rootSet_nonempty_of_splits_of_irreducible hmonic hirr hsplit)
  have hd : (0 : ℝ) < (P.natDegree : ℝ) := 𝔈.mpr            hirr.natDegree_pos
  have hlt : 2 * (P.natDegree : ℝ) ^ 4 < (primeIntervalProduct n (8 * n) : ℝ) := by
    calc
      _ = 𝒿        (𝒞        (2 * (P.natDegree : ℝ) ^ 4)) :=
        (𝓱            (by positivity)).symm
      _ < 𝒿        (n : ℝ) := 𝖀.mpr               hlog
      _ ≤ _ := hgrowth
  exact_mod_cast hlt
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma exists_prime_separating_complex_roots_of_log_lt {P : ℚ[X]}
    (hmonic : P.Monic) (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0) {n : ℕ}
    (hgrowth : 𝒿        (n : ℝ) ≤ (primeIntervalProduct n (8 * n) : ℝ))
    (hlog : 𝒞        (2 * (P.natDegree : ℝ) ^ 4) < (n : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 8 * n ∧
      𝓆         (fun x : ℂ ↦ x ^ p) (P.rootSet ℂ) := by
  have : Normal ℚ P.SplittingField := by
    convert (𝒶                                    P) using 1
    exact Subsingleton.elim _ _
  obtain ⟨p, hp, hnp, hpn, hinj⟩ := exists_prime_separating_root_powers_of_log_lt
    (K := P.SplittingField) hmonic hirr hconst (SplittingField.splits P) hgrowth hlog
  refine ⟨p, hp, hnp, hpn, ?_⟩
  let j : P.SplittingField →ₐ[ℚ] ℂ := SplittingField.lift P (IsAlgClosed.splits _)
  have himage := (SplittingField.splits P).image_rootSet j
  intro z hz w hw he
  rw [← himage] at hz hw
  obtain ⟨a, ha, rfl⟩ := hz
  obtain ⟨b, hb, rfl⟩ := hw
  apply congrArg j
  apply hinj ha hb
  apply j.injective
  change j (a ^ p) = j (b ^ p)
  rw [map_pow, map_pow]
  exact he
lemma exists_prime_separating_integer_polynomial_roots_of_log_lt {J : ℤ[X]}
    (hmonic : J.Monic) (hirr : Irreducible (J.map (𝒜               ℚ)))
    (hconst : J.coeff 0 ≠ 0) {n : ℕ}
    (hgrowth : 𝒿        (n : ℝ) ≤ (primeIntervalProduct n (8 * n) : ℝ))
    (hlog : 𝒞        (2 * (J.natDegree : ℝ) ^ 4) < (n : ℝ)) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 8 * n ∧
      ∀ z ∈ (J.map (𝒜               ℂ)).roots,
      ∀ w ∈ (J.map (𝒜               ℂ)).roots, z ^ p = w ^ p → z = w := by
  have hconstQ : (J.map (𝒜               ℚ)).coeff 0 ≠ 0 := by
    simpa only [coeff_map, 𝒱                  , 𝓶               ] using hconst
  have hlogQ : 𝒞        (2 * ((J.map (𝒜               ℚ)).natDegree : ℝ) ^ 4) < n := by
    rwa [natDegree_map_eq_of_injective (𝒪                  : 𝒢                 
      (𝒜               ℚ))]
  obtain ⟨p, hp, hnp, hpn, hinj⟩ := exists_prime_separating_complex_roots_of_log_lt
    (hmonic.map _) hirr hconstQ hgrowth hlogQ
  have heq : (J.map (𝒜               ℚ)).map (algebraMap ℚ ℂ) =
      J.map (𝒜               ℂ) := by
    rw [𝒰                 ]
    congr 1
  refine ⟨p, hp, hnp, hpn, ?_⟩
  intro z hz w hw he
  apply hinj ?_ ?_ he
  · change z ∈ ((J.map (𝒜               ℚ)).map (algebraMap ℚ ℂ)).roots.toFinset
    rw [heq]
    exact 𝒯.mpr                     hz
  · change w ∈ ((J.map (𝒜               ℚ)).map (algebraMap ℚ ℂ)).roots.toFinset
    rw [heq]
    exact 𝒯.mpr                     hw
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators
def RootPowerSeparates (J : ℤ[X]) (p : ℕ) : Prop :=
  ∀ a ∈ (J.map (𝒜               ℂ)).roots,
    ∀ b ∈ (J.map (𝒜               ℂ)).roots, a ^ p = b ^ p → a = b
lemma prod_bad_root_power_primes_le {K : Type*} [Field K] [CharZero K]
    [Normal ℚ K] {P : ℚ[X]} (hmonic : P.Monic) (hirr : Irreducible P)
    (hconst : P.coeff 0 ≠ 0) (hne : (P.rootSet K).Nonempty)
    (t : Finset ℕ) (hprime : ∀ p ∈ t, p.Prime)
    (hbad : ∀ p ∈ t, ¬ 𝓆         (fun x : K ↦ x ^ p) (P.rootSet K)) :
    (∏ p ∈ t, p) ≤ 2 * P.natDegree ^ 4 := by
  have ho := hasRootRatioOrder_prod_primes hmonic hirr hconst hne t hprime
    (fun p hp ↦ prime_bad_power_hasRootRatioOrder hconst (hprime p hp) (hbad p hp))
  obtain ⟨z, hz, hprim⟩ := ho
  exact order_le_two_degree_four_of_primitive_root_ratio
    (𝒽               (fun p hp ↦ (hprime p hp).pos)) hz hprim
lemma root_power_injOn_transfer {F K L : Type*} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] {P : F[X]}
    (hs : (P.map (algebraMap F K)).Splits) (j : K →ₐ[F] L) {p : ℕ}
    (hinj : 𝓆         (fun x : K ↦ x ^ p) (P.rootSet K)) :
    𝓆         (fun x : L ↦ x ^ p) (P.rootSet L) := by
  have himage := hs.image_rootSet j
  intro z hz w hw he
  rw [← himage] at hz hw
  obtain ⟨a, ha, rfl⟩ := hz
  obtain ⟨b, hb, rfl⟩ := hw
  apply congrArg j
  apply hinj ha hb
  apply j.injective
  change j (a ^ p) = j (b ^ p)
  rw [map_pow, map_pow]
  exact he
lemma prod_bad_complex_root_power_primes_le {P : ℚ[X]} (hmonic : P.Monic)
    (hirr : Irreducible P) (hconst : P.coeff 0 ≠ 0)
    (t : Finset ℕ) (hprime : ∀ p ∈ t, p.Prime)
    (hbad : ∀ p ∈ t, ¬ 𝓆         (fun x : ℂ ↦ x ^ p) (P.rootSet ℂ)) :
    (∏ p ∈ t, p) ≤ 2 * P.natDegree ^ 4 := by
  have : Normal ℚ P.SplittingField := by
    convert (𝒶                                    P) using 1
    exact Subsingleton.elim _ _
  apply prod_bad_root_power_primes_le (K := P.SplittingField) hmonic hirr hconst
    (rootSet_nonempty_of_splits_of_irreducible hmonic hirr (SplittingField.splits P)) t hprime
  intro p hp hinj
  exact hbad p hp (root_power_injOn_transfer (SplittingField.splits P)
    (SplittingField.lift P (IsAlgClosed.splits _)) hinj)
lemma prod_bad_integer_root_power_primes_le {J : ℤ[X]} (hmonic : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (t : Finset ℕ) (hprime : ∀ p ∈ t, p.Prime)
    (hbad : ∀ p ∈ t, ¬ RootPowerSeparates J p) :
    (∏ p ∈ t, p) ≤ 2 * J.natDegree ^ 4 := by
  have hconstQ : (J.map (𝒜               ℚ)).coeff 0 ≠ 0 := by
    simpa only [coeff_map, 𝒱                  , 𝓶               ] using hconst
  have heq : (J.map (𝒜               ℚ)).map (algebraMap ℚ ℂ) =
      J.map (𝒜               ℂ) := by
    rw [𝒰                 ]
    congr 1
  have h := prod_bad_complex_root_power_primes_le (hmonic.map _) hirr hconstQ t hprime
    (fun p hp hinj ↦ hbad p hp (fun a ha b hb he ↦ hinj
      (by change a ∈ ((J.map (𝒜               ℚ)).map (algebraMap ℚ ℂ)).roots.toFinset
          rw [heq]; exact 𝒯.mpr                     ha)
      (by change b ∈ ((J.map (𝒜               ℚ)).map (algebraMap ℚ ℂ)).roots.toFinset
          rw [heq]; exact 𝒯.mpr                     hb) he))
  rwa [hmonic.natDegree_map] at h
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open scoped BigOperators
lemma card_mul_log_lower_le_prime_weight {a b : ℕ} (ha : 0 < a) {t : Finset ℕ}
    (ht : t ⊆ primesInInterval a b) :
    (t.card : ℝ) * 𝒞        (a : ℝ) ≤ ∑ p ∈ t, 𝒞        (p : ℝ) := by
  calc
    _ = ∑ _p ∈ t, 𝒞        (a : ℝ) := by simp
    _ ≤ _ := 𝒳                 (fun p hp ↦ 𝒬               (by exact_mod_cast ha)
      (by exact_mod_cast (mem_primesInInterval.mp (ht hp)).2.1.le))
lemma sum_primes_le_card_mul_upper {a b : ℕ} {t : Finset ℕ}
    (ht : t ⊆ primesInInterval a b) :
    (∑ p ∈ t, p) ≤ t.card * b := by
  calc
    _ ≤ ∑ _p ∈ t, b := 𝒳                 (fun p hp ↦ (mem_primesInInterval.mp (ht hp)).2.2)
    _ = _ := by simp
lemma prime_weight_le_sixteen_mul {n : ℕ} {t : Finset ℕ}
    (ht : t ⊆ primesInInterval n (8 * n)) :
    (∑ p ∈ t, 𝒞        (p : ℝ)) ≤ 16 * (n : ℝ) := by
  have hsub : t ⊆ 𝔅            (8 * n) := by
    intro p hp
    obtain ⟨hprime, hlo, hhi⟩ := mem_primesInInterval.mp (ht hp)
    exact 𝓴.mpr                ⟨hhi, hprime⟩
  have hweight : (∑ p ∈ t, 𝒞        (p : ℝ)) ≤ Chebyshev.theta (8 * n : ℕ) := by
    rw [Chebyshev.theta_eq_sum_primesLE_log]
    apply 𝕛                                     hsub
    intro p hp hpt
    exact 𝓏               (by exact_mod_cast (𝓴.mp                hp).2.one_le)
  have htheta := Chebyshev.theta_le_log4_mul_x (by positivity : (0 : ℝ) ≤ (8 * n : ℕ))
  have hlog4 : 𝒞        (4 : ℝ) ≤ 2 := by
    have hlog2 := 𝒲                          (by norm_num : (0 : ℝ) < 2)
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, 𝒴           ]
    norm_num at hlog2 ⊢
    linarith
  calc
    _ ≤ Chebyshev.theta (8 * n : ℕ) := hweight
    _ ≤ 𝒞        4 * (8 * n : ℕ) := htheta
    _ ≤ 2 * (8 * n : ℕ) := mul_le_mul_of_nonneg_right hlog4 (by positivity)
    _ = _ := by push_cast; ring
lemma card_prime_family_le {n : ℕ} (hn : 1 < n) {t : Finset ℕ}
    (ht : t ⊆ primesInInterval n (8 * n)) :
    (t.card : ℝ) ≤ 16 * (n : ℝ) / 𝒞        (n : ℝ) := by
  apply (le_div_iff₀ (𝓇            (by exact_mod_cast hn))).mpr
  exact (card_mul_log_lower_le_prime_weight (by omega) ht).trans (prime_weight_le_sixteen_mul ht)
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped BigOperators Classical
def goodRootPowerPrimes (J : ℤ[X]) (a b : ℕ) : Finset ℕ :=
  (primesInInterval a b).filter (RootPowerSeparates J)
lemma mem_goodRootPowerPrimes {J : ℤ[X]} {a b p : ℕ} :
    p ∈ goodRootPowerPrimes J a b ↔
      p.Prime ∧ a < p ∧ p ≤ b ∧ RootPowerSeparates J p := by
  simp only [goodRootPowerPrimes, 𝓀                , mem_primesInInterval]
  tauto
lemma goodRootPowerPrimes_subset (J : ℤ[X]) (a b : ℕ) :
    goodRootPowerPrimes J a b ⊆ primesInInterval a b := 𝕫                    _ _
lemma sum_log_bad_root_power_primes_le {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (t : Finset ℕ) (hprime : ∀ p ∈ t, p.Prime)
    (hbad : ∀ p ∈ t, ¬ RootPowerSeparates J p) :
    (∑ p ∈ t, 𝒞        (p : ℝ)) ≤ 𝒞        (2 * (J.natDegree : ℝ) ^ 4) := by
  have hpos : (0 : ℝ) < ((∏ p ∈ t, p : ℕ) : ℝ) := by
    exact_mod_cast 𝒽               (fun p hp ↦ (hprime p hp).pos)
  have hbound : ((∏ p ∈ t, p : ℕ) : ℝ) ≤ 2 * (J.natDegree : ℝ) ^ 4 := by
    exact_mod_cast prod_bad_integer_root_power_primes_le hJ hirr hconst t hprime hbad
  have h := 𝒬               hpos hbound
  rw [𝔂            , 𝓬             (fun p hp ↦ by exact_mod_cast (hprime p hp).ne_zero)] at h
  exact h
lemma good_root_power_prime_weight_lower {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    {n : ℕ} (hgrowth : 𝒿        (n : ℝ) ≤ (primeIntervalProduct n (8 * n) : ℝ)) :
    (n : ℝ) - 𝒞        (2 * (J.natDegree : ℝ) ^ 4) ≤
      ∑ p ∈ goodRootPowerPrimes J n (8 * n), 𝒞        (p : ℝ) := by
  have hfull : (n : ℝ) ≤ ∑ p ∈ primesInInterval n (8 * n), 𝒞        (p : ℝ) := by
    have h := 𝒬               (𝕾            _) hgrowth
    rw [𝕻           , primeIntervalProduct, 𝔂            ,
      𝓬             (fun p hp ↦ by exact_mod_cast (mem_primesInInterval.mp hp).1.ne_zero)] at h
    exact h
  have hbad := sum_log_bad_root_power_primes_le hJ hirr hconst
    ((primesInInterval n (8 * n)).filter (fun p ↦ ¬ RootPowerSeparates J p))
    (fun p hp ↦ (mem_primesInInterval.mp (𝓀.mp                 hp).1).1)
    (fun p hp ↦ (𝓀.mp                 hp).2)
  have he := 𝕜                                    (primesInInterval n (8 * n))
    (RootPowerSeparates J) (fun p ↦ 𝒞        (p : ℝ))
  change _ ≤ ∑ p ∈ (primesInInterval n (8 * n)).filter (RootPowerSeparates J), 𝒞        (p : ℝ)
  linarith
lemma card_goodRootPowerPrimes_le (J : ℤ[X]) {n : ℕ} (hn : 1 < n) :
    ((goodRootPowerPrimes J n (8 * n)).card : ℝ) ≤
      16 * (n : ℝ) / 𝒞        (n : ℝ) :=
  card_prime_family_le hn (goodRootPowerPrimes_subset J n (8 * n))
lemma sum_goodRootPowerPrimes_le (J : ℤ[X]) (n : ℕ) :
    (∑ p ∈ goodRootPowerPrimes J n (8 * n), p) ≤
      (goodRootPowerPrimes J n (8 * n)).card * (8 * n) :=
  sum_primes_le_card_mul_upper (goodRootPowerPrimes_subset J n (8 * n))
lemma exists_threshold_good_root_power_prime_weight :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ {J : ℤ[X]}, J.Monic →
      Irreducible (J.map (𝒜               ℚ)) → J.coeff 0 ≠ 0 →
      ∀ n : ℕ, N ≤ n → 𝒞        (2 * (J.natDegree : ℝ) ^ 4) ≤ (n : ℝ) / 2 →
        (n : ℝ) / 2 ≤ ∑ p ∈ goodRootPowerPrimes J n (8 * n), 𝒞        (p : ℝ) := by
  obtain ⟨N, hN, hgrowth⟩ := exists_threshold_exp_le_primeIntervalProduct
  refine ⟨max 2 N, le_max_left _ _, ?_⟩
  intro J hJ hirr hconst n hn hlog
  have h := good_root_power_prime_weight_lower hJ hirr hconst
    (hgrowth n ((le_max_right _ _).trans hn))
  linarith
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma one_lt_mahlerMeasure_of_no_cyclotomic {J : ℤ[X]}
    (hdegree : 0 < J.natDegree) (hX : ¬ X ∣ J)
    (hcyclotomic : ¬ HasCyclotomicDivisor J) :
    1 < (J.map (𝒜               ℂ)).mahlerMeasure := by
  have hJ : J ≠ 0 := by intro h; simp [h] at hdegree
  have hle := one_le_mahlerMeasure_of_ne_zero hJ
  apply lt_of_le_of_ne hle
  intro heq
  exact hcyclotomic (cyclotomic_dvd_of_mahlerMeasure_eq_one heq.symm hX
    (ne_of_gt (natDegree_pos_iff_degree_pos.mp hdegree)))
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial Filter
open scoped BigOperators Classical Topology
lemma quantitative_mahler_of_large_log_degree {N : ℕ}
    (hweight : ∀ {J : ℤ[X]}, J.Monic →
      Irreducible (J.map (𝒜               ℚ)) → J.coeff 0 ≠ 0 →
      ∀ n : ℕ, N ≤ n → 𝒞        (2 * (J.natDegree : ℝ) ^ 4) ≤ (n : ℝ) / 2 →
        (n : ℝ) / 2 ≤ ∑ p ∈ goodRootPowerPrimes J n (8 * n), 𝒞        (p : ℝ))
    {J : ℤ[X]} (hJ : J.Monic)
    (hirr : Irreducible (J.map (𝒜               ℚ))) (hconst : J.coeff 0 ≠ 0)
    (hcyc : ¬ HasCyclotomicDivisor J)
    (hL : 1 ≤ 𝒞        (J.natDegree : ℝ))
    (hlog : 3040 ≤ 𝒞        (𝒞        (J.natDegree : ℝ)))
    (hNL : (N : ℝ) ≤ 𝒞        (J.natDegree : ℝ)) :
    1 / (18576 * 𝒞        (J.natDegree : ℝ) ^ 3) ≤
      𝒞        (J.map (𝒜               ℂ)).mahlerMeasure := by
  let L := 𝒞        (J.natDegree : ℝ)
  let k : ℕ := ⌈L⌉₊
  let n : ℕ := ⌈L ^ 2 * 𝒞        L⌉₊
  let t := goodRootPowerPrimes J n (8 * n)
  obtain ⟨hklo, hkup, hnlo, hnup, hLn, hn1⟩ := mahler_parameter_ceil_bounds hL hlog
  have hk : 0 < k := by
    have : (0 : ℝ) < (k : ℝ) := by dsimp [k, L]; linarith
    exact_mod_cast this
  have hnN : N ≤ n := by
    have : (N : ℝ) ≤ (n : ℝ) := hNL.trans hLn
    exact_mod_cast this
  have hn : 1 < n := by exact_mod_cast hn1
  have hd : 0 < J.natDegree := by
    have h := hirr.natDegree_pos
    rwa [hJ.natDegree_map] at h
  have hdreal : 0 < (J.natDegree : ℝ) := by exact_mod_cast hd
  have hbad : 𝒞        (2 * (J.natDegree : ℝ) ^ 4) ≤ (n : ℝ) / 2 :=
    mahler_bad_prime_log_budget hdreal rfl hL hlog hnlo
  have hw : (n : ℝ) / 2 ≤ ∑ p ∈ t, 𝒞        (p : ℝ) :=
    hweight hJ hirr hconst n hnN hbad
  have hlog1 : 1 ≤ 𝒞        L := by dsimp [L]; linarith
  have hs : (t.card : ℝ) ≤ 16 * L ^ 2 :=
    mahler_prime_card_budget hL hlog1 hnlo hnup (card_goodRootPowerPrimes_le J hn)
  have hsum : (∑ p ∈ t, (p : ℝ)) ≤ (t.card : ℝ) * (8 * (n : ℝ)) := by
    have h : ((∑ p ∈ t, p : ℕ) : ℝ) ≤ ((t.card * (8 * n) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (sum_goodRootPowerPrimes_le J n)
    simpa only [𝔪           , 𝓈           , 𝓒             ] using h
  have hS : (∑ p ∈ t, (p : ℝ)) ≤ 256 * L ^ 4 * 𝒞        L :=
    mahler_prime_sum_budget hL hlog1 hnup (𝒵               _) hs hsum
  have hd1 : (1 : ℝ) ≤ J.natDegree := by exact_mod_cast hd
  obtain ⟨hB, hBup⟩ := mahler_node_log_budget hd1 rfl hL hklo hkup (𝒵               _) hs
  have hp : ∀ p : t, (p : ℕ).Prime :=
    fun p ↦ (mem_goodRootPowerPrimes.mp p.property).1
  have hsep : ∀ p : t, ∀ a ∈ (J.map (𝒜               ℂ)).roots,
      ∀ b ∈ (J.map (𝒜               ℂ)).roots, a ^ (p : ℕ) = b ^ (p : ℕ) → a = b :=
    fun p ↦ (mem_goodRootPowerPrimes.mp p.property).2.2.2
  have hmain := prime_family_mahler_log_inequality hJ hirr hconst hcyc
    (fun p : t ↦ (p : ℕ)) Subtype.val_injective hp hsep hk
  have hwcoe : (∑ p : t, 𝒞        ((p : ℕ) : ℝ)) = ∑ p ∈ t, 𝒞        (p : ℝ) := by
    exact 𝔎                   t (fun p : ℕ ↦ 𝒞        (p : ℝ))
  rw [hwcoe] at hmain
  simp only [𝓰               , 𝔎                  ] at hmain
  have hlower : (k : ℝ) * (n : ℝ) / 2 ≤ (k : ℝ) * ∑ p ∈ t, 𝒞        (p : ℝ) := by
    have := mul_le_mul_of_nonneg_left hw (𝒵               k : (0 : ℝ) ≤ k)
    linarith
  exact mahler_log_lower_of_parameter_budget hL hlog hklo hkup hnlo
    (𝒵               _) hs hS hB hBup
    (𝓏               (one_le_mahlerMeasure_of_ne_zero hJ.ne_zero)) (hlower.trans hmain)
lemma exists_threshold_quantitative_mahler_large_degree :
    ∃ D : ℕ, 2 ≤ D ∧ ∀ {J : ℤ[X]}, J.Monic →
      Irreducible (J.map (𝒜               ℚ)) → J.coeff 0 ≠ 0 →
      (¬ HasCyclotomicDivisor J) → D ≤ J.natDegree →
        1 / (18576 * 𝒞        (J.natDegree : ℝ) ^ 3) ≤
          𝒞        (J.map (𝒜               ℂ)).mahlerMeasure := by
  obtain ⟨N, _hN, hw⟩ := exists_threshold_good_root_power_prime_weight
  have ht : Tendsto (fun d : ℕ ↦ 𝒞        (d : ℝ)) atTop atTop :=
    𝓚.comp                      tendsto_natCast_atTop_atTop
  have htt : Tendsto (fun d : ℕ ↦ 𝒞        (𝒞        (d : ℝ))) atTop atTop :=
    𝓚.comp                      ht
  have he : ∀ᶠ d : ℕ in atTop, 2 ≤ d ∧ 1 ≤ 𝒞        (d : ℝ) ∧
      3040 ≤ 𝒞        (𝒞        (d : ℝ)) ∧ (N : ℝ) ≤ 𝒞        (d : ℝ) := by
    filter_upwards [eventually_ge_atTop 2, ht.eventually_ge_atTop 1,
      htt.eventually_ge_atTop 3040, ht.eventually_ge_atTop (N : ℝ)] with d hd hl hll hn
    exact ⟨hd, hl, hll, hn⟩
  obtain ⟨D, hD⟩ := eventually_atTop.mp he
  refine ⟨max 2 D, le_max_left _ _, ?_⟩
  intro J hJ hirr hconst hcyc hdeg
  obtain ⟨_, hl, hll, hn⟩ := hD J.natDegree ((le_max_right _ _).trans hdeg)
  exact quantitative_mahler_of_large_log_degree hw hJ hirr hconst hcyc hl hll hn
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
open scoped NNReal
lemma exists_pos_le_on_finite {α : Type*} {s : Set α} (hs : s.Finite)
    (f : α → ℝ) (hpos : ∀ a ∈ s, 0 < f a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ∈ s, ε ≤ f a := by
  by_cases hn : s.Nonempty
  · obtain ⟨a, ha, hmin⟩ := Set.exists_min_image s f hs hn
    exact ⟨f a, hpos a ha, hmin⟩
  · exact ⟨1, zero_lt_one, fun a ha ↦ (hn ⟨a, ha⟩).elim⟩
lemma exists_pos_log_mahler_gap_bounded_degree (d : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ J : ℤ[X], J.natDegree ≤ d →
      1 < (J.map (𝒜               ℂ)).mahlerMeasure →
      ε ≤ 𝒞        (J.map (𝒜               ℂ)).mahlerMeasure := by
  let s : Set ℤ[X] := {J | J.natDegree ≤ d ∧
    (J.map (𝒜               ℂ)).mahlerMeasure ≤ 2 ∧
      1 < (J.map (𝒜               ℂ)).mahlerMeasure}
  have hs : s.Finite := (finite_mahlerMeasure_le d (2 : ℝ≥0)).subset
    (fun J h ↦ ⟨h.1, h.2.1⟩)
  obtain ⟨δ, hδ, hδle⟩ := exists_pos_le_on_finite hs
    (fun J ↦ 𝒞        (J.map (𝒜               ℂ)).mahlerMeasure)
    (fun _ h ↦ 𝓇            h.2.2)
  refine ⟨min δ (𝒞        2), lt_min hδ (𝓇            (by norm_num)), ?_⟩
  intro J hdeg hM
  by_cases hsmall : (J.map (𝒜               ℂ)).mahlerMeasure ≤ 2
  · exact (min_le_left _ _).trans (hδle J ⟨hdeg, hsmall, hM⟩)
  · exact (min_le_right _ _).trans (𝒬               (by norm_num) (le_of_not_ge hsmall))
lemma exists_pos_noncyclotomic_log_mahler_gap_bounded_degree (d : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ J : ℤ[X], 0 < J.natDegree → J.natDegree ≤ d →
      (¬ X ∣ J) → (¬ HasCyclotomicDivisor J) →
      ε ≤ 𝒞        (J.map (𝒜               ℂ)).mahlerMeasure := by
  obtain ⟨ε, hε, hgap⟩ := exists_pos_log_mahler_gap_bounded_degree d
  exact ⟨ε, hε, fun J hpos hdeg hX hcyc ↦
    hgap J hdeg (one_lt_mahlerMeasure_of_no_cyclotomic hpos hX hcyc)⟩
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial Filter
open scoped Topology
lemma exists_uniform_quantitative_log_mahler_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ {J : ℤ[X]}, J.Monic →
      Irreducible (J.map (𝒜               ℚ)) → J.coeff 0 ≠ 0 →
      (¬ HasCyclotomicDivisor J) → ∀ n : ℕ, N ≤ n → J.natDegree ≤ n →
        c / 𝒞        (n : ℝ) ^ 3 ≤ 𝒞        (J.map (𝒜               ℂ)).mahlerMeasure := by
  obtain ⟨D, hD, hlarge⟩ := exists_threshold_quantitative_mahler_large_degree
  obtain ⟨ε, hε, hsmall⟩ := exists_pos_noncyclotomic_log_mahler_gap_bounded_degree D
  have ht : Tendsto (fun n : ℕ ↦ 𝒞        (n : ℝ)) atTop atTop :=
    𝓚.comp                      tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually_ge_atTop 1)
  refine ⟨min (1 / 18576) ε, lt_min (by norm_num) hε, max 2 N, le_max_left _ _, ?_⟩
  intro J hJ hirr hconst hcyc n hn hdn
  have hlogn : 1 ≤ 𝒞        (n : ℝ) := hN n ((le_max_right _ _).trans hn)
  have hlogn0 : 0 < 𝒞        (n : ℝ) := by linarith
  have hd : 0 < J.natDegree := by
    have h := hirr.natDegree_pos
    rwa [hJ.natDegree_map] at h
  by_cases hbig : D ≤ J.natDegree
  · have hd2 : 2 ≤ J.natDegree := hD.trans hbig
    have hlogd : 0 < 𝒞        (J.natDegree : ℝ) := 𝓇            (by exact_mod_cast hd2)
    have hlogs : 𝒞        (J.natDegree : ℝ) ≤ 𝒞        (n : ℝ) :=
      𝒬               (by exact_mod_cast hd) (by exact_mod_cast hdn)
    calc
      min (1 / 18576) ε / 𝒞        (n : ℝ) ^ 3 ≤
          (1 / 18576) / 𝒞        (n : ℝ) ^ 3 :=
        div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ (1 / 18576) / 𝒞        (J.natDegree : ℝ) ^ 3 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity)
          (pow_le_pow_left₀ hlogd.le hlogs 3)
      _ = 1 / (18576 * 𝒞        (J.natDegree : ℝ) ^ 3) := by rw [div_div]
      _ ≤ _ := hlarge hJ hirr hconst hcyc hbig
  · have hX : ¬ X ∣ J := fun h ↦ hconst (X_dvd_iff.mp h)
    have hgap := hsmall J hd (by omega) hX hcyc
    apply le_trans _ hgap
    apply (div_le_iff₀ (pow_pos hlogn0 3)).mpr
    exact (min_le_right _ _).trans
      (le_mul_of_one_le_right hε.le (one_le_pow₀ hlogn))
end OdlyzkoPoonen

namespace OdlyzkoPoonen
open Polynomial
lemma exists_uniform_logarithmic_root_power_prime :
    ∃ C : ℝ, 0 < C ∧ ∀ J : ℤ[X], J.Monic →
      Irreducible (J.map (𝒜               ℚ)) → J.coeff 0 ≠ 0 →
      ∀ s : ℝ, C * (1 + 𝒞        (J.natDegree : ℝ)) ≤ s →
      ∃ p : ℕ, p.Prime ∧ s < (p : ℝ) ∧ (p : ℝ) ≤ 16 * s ∧
        ∀ z ∈ (J.map (𝒜               ℂ)).roots,
        ∀ w ∈ (J.map (𝒜               ℂ)).roots, z ^ p = w ^ p → z = w := by
  obtain ⟨n₀, hn₀, hgrowth⟩ := exists_threshold_exp_le_primeIntervalProduct
  refine ⟨max 5 (n₀ : ℝ), by positivity, ?_⟩
  intro J hmonic hirr hconst s hs
  have hdegree : 0 < J.natDegree := by
    have h := hirr.natDegree_pos
    rw [natDegree_map_eq_of_injective (𝒪                  : 𝒢                 
      (𝒜               ℚ))] at h
    exact h
  have hd : (0 : ℝ) < (J.natDegree : ℝ) := 𝔈.mpr            hdegree
  have hlogd : 0 ≤ 𝒞        (J.natDegree : ℝ) :=
    𝓏               (by exact_mod_cast hdegree)
  have hC : (5 : ℝ) ≤ max 5 (n₀ : ℝ) := le_max_left _ _
  have hN : (n₀ : ℝ) ≤ max 5 (n₀ : ℝ) := le_max_right _ _
  have hsC : max 5 (n₀ : ℝ) ≤ s := by nlinarith
  have hs1 : 1 ≤ s := by linarith
  have hs0 : 0 ≤ s := by linarith
  have hceil : s ≤ (⌈s⌉₊ : ℝ) := 𝔖           s
  have hn : n₀ ≤ ⌈s⌉₊ := by exact_mod_cast hN.trans (hsC.trans hceil)
  have hlog2 : 𝒞        2 ≤ 1 := by
    have h := 𝒲                          (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlog : 𝒞        (2 * (J.natDegree : ℝ) ^ 4) < (⌈s⌉₊ : ℝ) := by
    rw [𝓐            (by norm_num : (2 : ℝ) ≠ 0) (pow_ne_zero _ hd.ne'), 𝒴           ]
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.mpr hC) (by linarith : 0 ≤ 1 + 𝒞        (J.natDegree : ℝ))]
  obtain ⟨p, hp, hnp, hpn, hsep⟩ :=
    exists_prime_separating_integer_polynomial_roots_of_log_lt
      hmonic hirr hconst (hgrowth _ hn) hlog
  refine ⟨p, hp, hceil.trans_lt (by exact_mod_cast hnp), ?_, hsep⟩
  have hceilupper := 𝓭                   hs0
  have hpn' : (p : ℝ) ≤ 8 * (⌈s⌉₊ : ℝ) := by exact_mod_cast hpn
  nlinarith
end OdlyzkoPoonen
end
end

/-
Code extracted and adapted from the Apache-2.0 Left to Solve repository.

The confluent Vandermonde, root-family, and integral resultant lemmas below
are extracted from @MrSeizy's accepted Green93 proof (PR #6565, blob
70cda63cc338e7d190a7f6408d7e9d461aaab39c).
Source: https://github.com/lefttosolve2/open-math-agents/pull/6565
Its header also credits Steven Enamakel's sibling proof at 5c57b0f and
Constantin Kogler's odlyzko-poonen-lean at e79540e23d591907eed55268f1ada10340d1de69
(copyright 2026 Constantin Kogler, 0BSD).

The coefficient bound specializes the repeated-node method to the height
estimate used in Bary-Soroker, Koukoulopoulos and Kozma, Lemma 3.4.
-/

noncomputable section
namespace Green93Height
open Polynomial OdlyzkoPoonen
open scoped BigOperators Classical

/- Specialization to the roots of a polynomial and one repeated test point. -/

private lemma multiplicity_sum_le {d k : ℕ} (x : Fin d → ℂ)
    (hx : 𝒢                  x) (z : ℂ) (hz : ∀ i, x i ≠ z)
    (e : Fin (d + k) ≃ Fin d ⊕ Fin k) :
    (∑ i, rootPrefixMultiplicity ((Sum.elim x (fun _ : Fin k ↦ z)) ∘ e) i) ≤ d + k ^ 2 := by
  let v := Sum.elim x (fun _ : Fin k ↦ z)
  let b : Fin d ⊕ Fin k → ℕ := Sum.elim (fun _ ↦ 1) (fun _ ↦ k)
  have hcount (t : Fin d ⊕ Fin k) :
      (𝓁.filter           (fun j : Fin (d + k) ↦ v (e j) = v t)).card = b t := by
    calc
      _ = ∑ j : Fin (d + k), if v (e j) = v t then 1 else 0 := by simp
      _ = ∑ j : Fin d ⊕ Fin k, if v j = v t then 1 else 0 :=
        e.sum_comp (fun j ↦ if v j = v t then 1 else 0)
      _ = _ := by
        cases t <;> simp [v, b, 𝔃                   , hx.eq_iff, hz, fun i ↦ (hz i).symm]
  calc
    _ ≤ ∑ i : Fin (d + k), b (e i) := by
      apply 𝒳                
      intro i _
      rw [← hcount]
      exact 𝓂                   (𝓷                           _ (𝔑                  _))
    _ = ∑ t : Fin d ⊕ Fin k, b t := e.sum_comp b
    _ = _ := by simp [b, 𝔃                   , pow_two]

private lemma norm_eval_pow_le_norm_det {d k : ℕ} (q : ℤ[X]) (x : Fin d → ℂ)
    (hx : 𝒢                  x) (hQ : q.map (𝒜               ℂ) = ∏ i, (X - C (x i)))
    (z : ℂ) (hz : ∀ i, x i ≠ z) (e : Fin (d + k) ≃ Fin d ⊕ Fin k) :
    ‖(q.map (𝒜               ℂ)).eval z‖ ^ k ≤
      ‖(confluentVandermonde ((Sum.elim x (fun _ : Fin k ↦ z)) ∘ e)).det‖ := by
  let Q := q.map (𝒜               ℂ)
  have he : (∏ i, ‖z - x i‖) = ‖Q.eval z‖ := by
    dsimp [Q]
    simp only [hQ, eval_prod, eval_sub, eval_X, eval_C, norm_prod]
  have her : (∏ i, ‖x i - z‖) = ‖Q.eval z‖ := by
    simpa only [norm_sub_rev z] using he
  have hdisc := one_le_norm_derivative_resultant_of_integer_root_family q x hx hQ
  have hd := norm_resultant_derivative_eq_root_product x hx hQ
  rw [hd] at hdisc
  have hs := norm_det_confluentVandermonde_sq_equiv e (Sum.elim x (fun _ : Fin k ↦ z))
  simp only [𝔀                    , Sum.elim_inl, Sum.elim_inr, hz, fun i ↦ (hz i).symm,
    if_false, if_true, 𝓓                , 𝓉               , 𝒩               , one_pow, mul_one,
    𝓗                      , 𝒻              , he, her] at hs
  apply (sq_le_sq₀ (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)).mp
  rw [hs]
  change (‖Q.eval z‖ ^ k) ^ 2 ≤ _
  rw [pow_two, mul_assoc]
  exact le_mul_of_one_le_left (by positivity) hdisc

private lemma eval_power_bound {q : ℤ[X]} (hq : q.Monic) (hirr : Irreducible q)
    {k : ℕ} (hk : 0 < k) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(q.map (𝒜               ℂ)).eval z‖ ^ k ≤
      ((q.natDegree + k : ℕ) : ℝ) ^ (q.natDegree + k + (q.natDegree + k ^ 2)) *
        (q.map (𝒜               ℂ)).mahlerMeasure ^ (q.natDegree + k) := by
  let Q := q.map (𝒜               ℂ)
  change ‖Q.eval z‖ ^ k ≤ _ * Q.mahlerMeasure ^ _
  by_cases hzero : Q.eval z = 0
  · rw [hzero, norm_zero, zero_pow hk.ne']
    exact mul_nonneg (by positivity) (pow_nonneg Q.mahlerMeasure_nonneg _)
  obtain ⟨x, hx, _, hfactor⟩ := exists_integer_root_family hq
    ((IsPrimitive.Int.irreducible_iff_irreducible_map_cast hq.isPrimitive).mp hirr)
  have hdisj (i) : x i ≠ z := by
    intro hi
    apply hzero
    dsimp [Q]
    rw [← hi, hfactor, eval_prod]
    exact 𝓣                   (𝓳               i) (by simp)
  let e : Fin (q.natDegree + k) ≃ Fin q.natDegree ⊕ Fin k := finSumFinEquiv.symm
  let v := Sum.elim x (fun _ : Fin k ↦ z)
  have hprod : (∏ i, max 1 ‖(v ∘ e) i‖) = Q.mahlerMeasure := by
    calc
      _ = ∏ t, max 1 ‖v t‖ := e.prod_comp (fun t ↦ max 1 ‖v t‖)
      _ = _ := by
        simpa [v, 𝔀                    , hz] using prod_max_norm_eq_mahler_of_factorization x hfactor
  have hupper := norm_det_confluentVandermonde_le_power (v ∘ e)
  rw [hprod] at hupper
  have hexponent := 𝔙                   (multiplicity_sum_le x hx z hdisj e) (q.natDegree + k)
  exact (norm_eval_pow_le_norm_det q x hx hfactor z hdisj e).trans
    (hupper.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ q.natDegree + k by omega)) hexponent)
      (pow_nonneg Q.mahlerMeasure_nonneg _)))

private lemma coeff_le_of_eval_bound (Q : ℂ[X]) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ ≤ B) (j : ℕ) : ‖Q.coeff j‖ ≤ B := by
  by_cases hj : j ∈ Q.support
  · apply (sq_le_sq₀ (norm_nonneg _) hB).mp
    calc
      _ ≤ ∑ i ∈ Q.support, ‖Q.coeff i‖ ^ 2 := 𝕞                    (fun i _ ↦ sq_nonneg _) hj
      _ = _ := Q.sum_sq_norm_coeff_eq_circleAverage
      _ ≤ _ := 𝖂                                      
        ((Q.continuous.norm.pow 2).continuousOn.circleIntegrable') (fun z hz ↦
          pow_le_pow_left₀ (norm_nonneg _) (h z (by simpa [Metric.mem_sphere] using hz)) 2)
  · simpa [notMem_support_iff.mp hj] using hB

private lemma budget {U d : ℕ} (hU : 1 ≤ U) (hd : d ≤ U ^ 4) {M H : ℝ}
    (hM : 0 ≤ M) (hle : M ≤ ((100 * U : ℕ) : ℝ) ^ 8)
    (h : H ^ (U ^ 2) ≤ ((d + U ^ 2 : ℕ) : ℝ) ^ (d + U ^ 2 + (d + (U ^ 2) ^ 2)) *
      M ^ (d + U ^ 2)) : H ≤ ((100 * U : ℕ) : ℝ) ^ (32 * U ^ 2) := by
  let B : ℝ := ((100 * U : ℕ) : ℝ)
  have hB : 1 ≤ B := by dsimp [B]; exact_mod_cast (show 1 ≤ 100 * U by omega)
  have h24 : U ^ 2 ≤ U ^ 4 := 𝓍                    hU (by decide)
  have hn : ((d + U ^ 2 : ℕ) : ℝ) ≤ B ^ 4 := by
    dsimp [B]
    exact_mod_cast (show d + U ^ 2 ≤ (100 * U) ^ 4 by rw [mul_pow]; omega)
  have he : 4 * (d + U ^ 2 + (d + (U ^ 2) ^ 2)) + 8 * (d + U ^ 2) ≤
      (32 * U ^ 2) * U ^ 2 := by nlinarith only [hd, h24]
  apply le_of_pow_le_pow_left₀ (n := U ^ 2) (by positivity) (by positivity)
  change H ^ (U ^ 2) ≤ (B ^ (32 * U ^ 2)) ^ (U ^ 2)
  refine h.trans <| le_trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hn _)
    (pow_le_pow_left₀ hM hle _) (pow_nonneg hM _) (by positivity)) ?_
  change (B ^ 4) ^ _ * (B ^ 8) ^ _ ≤ _
  rw [← pow_mul B 4, ← pow_mul B 8, ← pow_add, ← pow_mul B (32 * U ^ 2)]
  exact pow_le_pow_right₀ hB he

theorem exists_bound : ∃ C : ℕ, ∀ (U : ℕ) (q : ℤ[X]), 1 ≤ U → q.Monic →
    Irreducible q → q.natDegree ≤ U ^ 4 →
    (q.map (𝒜               ℂ)).mahlerMeasure ≤ ((100 * U : ℕ) : ℝ) ^ 8 →
    ∀ j : ℕ, (q.coeff j).natAbs ≤ (100 * U) ^ (C * U ^ 2) := by
  refine ⟨32, ?_⟩
  intro U q hU hq hirr hd hM j
  let Q := q.map (𝒜               ℂ)
  have he (z : ℂ) (hz : ‖z‖ = 1) : ‖Q.eval z‖ ≤ ((100 * U : ℕ) : ℝ) ^ (32 * U ^ 2) :=
    budget hU hd Q.mahlerMeasure_nonneg hM
      (eval_power_bound hq hirr (k := U ^ 2) (by positivity) hz)
  have hc := coeff_le_of_eval_bound Q (by positivity) he j
  dsimp only [Q] at hc
  rw [coeff_map, 𝒱                  , 𝓜                   , ← 𝔫           ,
    ← 𝔟                 , 𝓙               ] at hc
  exact_mod_cast hc

end Green93Height

end

/-
Copyright 2026 The Formal Conjectures Authors (definition Green93.monicPoly).

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Sparse divisibility argument from Bary-Soroker, Koukoulopoulos and Kozma,
"Irreducibility of random polynomials: general measures", Claim 7.4.
The root-power and contraction lemmas adapt @MrSeizy's Green93 proof,
https://github.com/lefttosolve2/open-math-agents/pull/6565 (Apache-2.0).
The proof reuses Steven Enamakel's sibling proof at 5c57b0f, which credits
Constantin Kogler's odlyzko-poonen-lean
at e79540e23d591907eed55268f1ada10340d1de69 (0BSD).
-/


namespace Green93Sparse

private lemma max_one_norm_pow (z : ℂ) (p : ℕ) :
    max 1 ‖z ^ p‖ = (max 1 ‖z‖) ^ p := by
  rw [norm_pow]
  by_cases h : ‖z‖ ≤ 1
  · rw [max_eq_left h, max_eq_left (pow_le_one₀ (norm_nonneg z) h), one_pow]
  · have h' : 1 ≤ ‖z‖ := le_of_not_ge h
    rw [max_eq_right h', max_eq_right (one_le_pow₀ h')]

private lemma prod_max_one_norm_mono {s t : Multiset ℂ} (hst : s ≤ t) :
    (s.map (fun z ↦ max 1 ‖z‖)).prod ≤ (t.map (fun z ↦ max 1 ‖z‖)).prod := by
  obtain ⟨u, rfl⟩ := exists_add_of_le hst
  rw [𝕁               , 𝔾                ]
  exact le_mul_of_one_le_right
    (𝔹                        (fun _ _ ↦ by positivity))
    (𝕀                        (fun z _ ↦ le_max_left 1 ‖z‖))

private lemma roots_pow_le_of_dvd_expand {Q R : ℂ[X]} {p : ℕ}
    (hQ : Q ≠ 0) (hR : R ≠ 0) (hsimple : Q.roots.Nodup)
    (hsep : ∀ z ∈ Q.roots, ∀ w ∈ Q.roots, z ^ p = w ^ p → z = w)
    (hdvd : Q ∣ expand ℂ p R) :
    Q.roots.map (fun z ↦ z ^ p) ≤ R.roots := by
  apply (𝕂                      (Multiset.Nodup.map_on hsep hsimple)).mpr
  intro a ha
  obtain ⟨z, hz, rfl⟩ := 𝓮.mp                ha
  apply (mem_roots hR).mpr
  have hzero := ((mem_roots hQ).mp hz).dvd hdvd
  simpa only [IsRoot.def, expand_eval] using hzero

private lemma mahlerMeasure_pow_le_of_dvd_expand {Q R : ℂ[X]} (p : ℕ)
    (hQ : Q.Monic) (hR : 1 ≤ ‖R.leadingCoeff‖) (hsimple : Q.roots.Nodup)
    (hsep : ∀ z ∈ Q.roots, ∀ w ∈ Q.roots, z ^ p = w ^ p → z = w)
    (hdvd : Q ∣ expand ℂ p R) :
    Q.mahlerMeasure ^ p ≤ R.mahlerMeasure := by
  have hR0 : R ≠ 0 := by intro h; norm_num [h] at hR
  have hle := roots_pow_le_of_dvd_expand hQ.ne_zero hR0 hsimple hsep hdvd
  calc
    Q.mahlerMeasure ^ p = (Q.roots.map (fun z ↦ max 1 ‖z ^ p‖)).prod := by
      rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hQ.leadingCoeff, norm_one, one_mul]
      simp_rw [max_one_norm_pow]
      exact 𝔸.symm                    
    _ = ((Q.roots.map (fun z ↦ z ^ p)).map (fun z ↦ max 1 ‖z‖)).prod := by
      simp only [𝒷               , 𝓅                ]
    _ ≤ (R.roots.map (fun z ↦ max 1 ‖z‖)).prod := prod_max_one_norm_mono hle
    _ ≤ R.mahlerMeasure :=
      prod_max_one_norm_roots_le_mahlerMeasure_of_one_le_leadingCoeff hR

private lemma complex_roots_nodup_of_rational_irreducible {Q : ℤ[X]}
    (hQ : Irreducible (Q.map (𝒜               ℚ))) :
    (Q.map (𝒜               ℂ)).roots.Nodup := by
  have heq : (Q.map (𝒜               ℚ)).map (algebraMap ℚ ℂ) =
      Q.map (𝒜               ℂ) := by
    rw [𝒰                 ]
    congr 1
  rw [← heq]
  exact nodup_roots hQ.separable.map

private lemma one_le_norm_leadingCoeff_int_map {P : ℤ[X]} (hP : P ≠ 0) :
    1 ≤ ‖(P.map (𝒜               ℂ)).leadingCoeff‖ := by
  rw [leadingCoeff_map_of_injective (𝒜               ℂ).injective_int, eq_intCast]
  norm_cast
  exact Int.one_le_abs (leadingCoeff_ne_zero.mpr hP)

private lemma expand_contract_of_coeff_eq_zero {R : Type*} [CommSemiring R]
    {p : ℕ} (hp : 0 < p) (P : R[X])
    (hs : ∀ k, ¬ p ∣ k → P.coeff k = 0) :
    expand R p (contract p P) = P := by
  ext k
  rw [coeff_expand hp, coeff_contract (ne_of_gt hp)]
  split_ifs with hk
  · rw [Nat.div_mul_cancel hk]
  · exact (hs k hk).symm

private lemma coeff_monicPoly {n : ℕ} (a : Fin n → ℕ) (k : ℕ) :
    (Green93.monicPoly a).coeff k =
      (X ^ n : ℤ[X]).coeff k + if h : k < n then (a ⟨k, h⟩ : ℤ) else 0 := by
  rw [Green93.monicPoly, coeff_add, finsetSum_coeff]
  congr 1
  split
  next hk =>
    rw [𝔄                    (⟨k, hk⟩ : Fin n)]
    · simp
    · intro i _ hi
      rw [coeff_C_mul_X_pow, if_neg (fun h => hi (Fin.ext h.symm))]
    · simp
  next hk =>
    exact 𝕝                  (fun i _ => by
      rw [coeff_C_mul_X_pow, if_neg (fun (h : k = (i : ℕ)) => hk (h.symm ▸ i.isLt))])

private lemma coeff_monicPoly_sub {M n : ℕ} (a b : Fin n → Fin (M + 1)) (k : ℕ) :
    (Green93.monicPoly (fun i => (a i : ℕ)) -
      Green93.monicPoly (fun i => (b i : ℕ))).coeff k =
    if h : k < n then ((a ⟨k, h⟩ : ℕ) : ℤ) - ((b ⟨k, h⟩ : ℕ) : ℤ) else 0 := by
  rw [coeff_sub, coeff_monicPoly, coeff_monicPoly, add_sub_add_left_eq_sub]
  split <;> simp [*]

private lemma mahlerMeasure_le_of_coeff_norm_le {P : ℂ[X]} {n : ℕ}
    (hcoeff : ∀ k, ‖P.coeff k‖ ≤ 34) (hzero : ∀ k, n ≤ k → P.coeff k = 0) :
    P.mahlerMeasure ≤ (34 : ℝ) * ((n : ℝ) + 1) := by
  have hs : P.support ⊆ 𝕠            n := by
    intro k hk
    exact 𝕦.mpr               
      (lt_of_not_ge (fun h => (mem_support_iff.mp hk) (hzero k h)))
  have hcard : P.support.card ≤ n := by
    simpa only [𝕭                ] using 𝓂                   hs
  calc
    _ ≤ ∑ k ∈ P.support, ‖P.coeff k‖ := P.mahlerMeasure_le_sum_norm_coeff
    _ ≤ ∑ _k ∈ P.support, (34 : ℝ) := 𝒳                 fun k _ => hcoeff k
    _ = 34 * (P.support.card : ℝ) := by simp [mul_comm]
    _ ≤ 34 * ((n : ℝ) + 1) := by
      have hcardR : (P.support.card : ℝ) ≤ n := by exact_mod_cast hcard
      linarith

private lemma eq_of_sparse_divisibility {M n p : ℕ} {q : ℤ[X]}
    (hM : M ≤ 33) (hp0 : 0 < p) (hq : q.Monic) (hqi : Irreducible q)
    (hsep : ∀ z ∈ (q.map (𝒜               ℂ)).roots,
      ∀ w ∈ (q.map (𝒜               ℂ)).roots, z ^ p = w ^ p → z = w)
    (hlarge : (34 : ℝ) * ((n : ℝ) + 1) < (q.map (𝒜               ℂ)).mahlerMeasure ^ p)
    (a b : Fin n → Fin (M + 1))
    (ha : q ∣ Green93.monicPoly (fun i => (a i : ℕ)))
    (hb : q ∣ Green93.monicPoly (fun i => (b i : ℕ)))
    (hfixed : ∀ i : Fin n, ¬ p ∣ i.val → a i = b i) : a = b := by
  by_contra hne
  let D := Green93.monicPoly (fun i => (a i : ℕ)) -
    Green93.monicPoly (fun i => (b i : ℕ))
  let R := contract p D
  have hcoeff (k : ℕ) :
      (R.map (𝒜               ℂ)).coeff k = (D.coeff (k * p) : ℂ) := by
    rw [coeff_map, coeff_contract hp0.ne', eq_intCast]
  have hexpand : expand ℤ p R = D := by
    apply expand_contract_of_coeff_eq_zero hp0
    intro k hk
    dsimp only [D]
    rw [coeff_monicPoly_sub]
    split
    next hkn => rw [hfixed ⟨k, hkn⟩ hk, sub_self]
    next => rfl
  have hR : R ≠ 0 := by
    intro hzero
    rw [hzero, map_zero] at hexpand
    apply hne
    funext i
    apply Fin.ext
    have hi := congrArg (fun P : ℤ[X] => P.coeff (i : ℕ)) hexpand.symm
    simp only [D, coeff_monicPoly_sub, dif_pos i.isLt, coeff_zero] at hi
    exact_mod_cast sub_eq_zero.mp hi
  have hdvd : q ∣ expand ℤ p R := by
    rw [hexpand]
    exact dvd_sub ha hb
  have hmap : q.map (𝒜               ℂ) ∣ expand ℂ p (R.map (𝒜               ℂ)) := by
    simpa only [map_expand] using 𝔮                  (𝒜               ℂ) hdvd
  have hqiQ : Irreducible (q.map (𝒜               ℚ)) :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hq.isPrimitive).mp hqi
  have hlow := mahlerMeasure_pow_le_of_dvd_expand p (hq.map _)
    (one_le_norm_leadingCoeff_int_map hR)
    (complex_roots_nodup_of_rational_irreducible hqiQ) hsep hmap
  have hupp : (R.map (𝒜               ℂ)).mahlerMeasure ≤ (34 : ℝ) * ((n : ℝ) + 1) := by
    apply mahlerMeasure_le_of_coeff_norm_le
    · intro k
      rw [hcoeff, 𝓜                   ]
      dsimp only [D]
      rw [coeff_monicPoly_sub]
      split
      next hk =>
        rw [Int.cast_sub, 𝓙               , 𝓙               , abs_le]
        have hbound (v : Fin (M + 1)) : (v : ℕ) ≤ 33 :=
          (Nat.lt_succ_iff.mp v.isLt).trans hM
        have ha33 : ((a ⟨k * p, hk⟩ : ℕ) : ℝ) ≤ 33 := by exact_mod_cast hbound (a _)
        have hb33 : ((b ⟨k * p, hk⟩ : ℕ) : ℝ) ≤ 33 := by exact_mod_cast hbound (b _)
        constructor <;> linarith [𝒵               (α := ℝ) (a ⟨k * p, hk⟩ : ℕ),
          𝒵               (α := ℝ) (b ⟨k * p, hk⟩ : ℕ)]
      next => norm_num
    · intro k hk
      rw [hcoeff]
      dsimp only [D]
      have hkp : n ≤ k * p := hk.trans (Nat.le_mul_of_pos_right k hp0)
      rw [coeff_monicPoly_sub, dif_neg (not_lt_of_ge hkp), 𝔧            ]
  exact (not_lt_of_ge (hlow.trans hupp)) hlarge

/-- A factor whose powered roots stay distinct and have sufficiently large Mahler
measure determines the coefficient vector from its coordinates outside the multiples
of the power. -/
theorem card_le {M n u p : ℕ} {q : ℤ[X]} (hM : M ≤ 33) (hu : u ^ 8 ≤ n)
    (hp0 : 0 < p) (hpu : p ≤ u) (hq : q.Monic) (hqi : Irreducible q)
    (hsep : ∀ z ∈ (q.map (𝒜               ℂ)).roots,
      ∀ w ∈ (q.map (𝒜               ℂ)).roots, z ^ p = w ^ p → z = w)
    (hlarge : (34 : ℝ) * ((n : ℝ) + 1) < (q.map (𝒜               ℂ)).mahlerMeasure ^ p) :
    {a : Fin n → Fin (M + 1) | q ∣ Green93.monicPoly (fun i => (a i : ℕ))}.ncard ≤
      (M + 1) ^ (n - u ^ 7) := by
  classical
  let S := {a : Fin n → Fin (M + 1) | q ∣ Green93.monicPoly (fun i => (a i : ℕ))}
  let Fixed := {i : Fin n // ¬ p ∣ i.val}
  have hr : 𝒢                  (fun (a : S) (i : Fixed) => a.val i.val) := by
    intro a b he
    apply Subtype.ext
    exact eq_of_sparse_divisibility hM hp0 hq hqi hsep hlarge _ _ a.property b.property
      (fun i hi => congrFun he ⟨i, hi⟩)
  have hvary : u ^ 7 ≤ 𝒦            {i : Fin n // p ∣ i.val} := by
    let e : Fin (u ^ 7) → {i : Fin n // p ∣ i.val} := fun i =>
      ⟨⟨p * i.val, calc
        p * i.val < p * u ^ 7 := Nat.mul_lt_mul_of_pos_left i.isLt hp0
        _ ≤ u * u ^ 7 := 𝓧                    _ hpu
        _ = u ^ 8 := (pow_succ' u 7).symm
        _ ≤ n := hu⟩, dvd_mul_right _ _⟩
    have he : 𝒢                  e := by
      intro i j hij
      apply Fin.ext
      exact Nat.eq_of_mul_eq_mul_left hp0 (congrArg (fun x => x.val.val) hij)
    simpa only [𝒩               ] using 𝓌                            e he
  change S.ncard ≤ _
  rw [← Set.fintypeCard_eq_ncard]
  calc
    _ ≤ 𝒦            (Fixed → Fin (M + 1)) := 𝓌                            _ hr
    _ = (M + 1) ^ (n - 𝒦            {i : Fin n // p ∣ i.val}) := by
      dsimp only [Fixed]
      rw [𝔗               , 𝕊                         , 𝒩               , 𝒩               ]
    _ ≤ _ := 𝓍                    (Nat.succ_pos M) (Nat.sub_le_sub_left hvary _)

end Green93Sparse

noncomputable abbrev measure (q : ℤ[X]) := (q.map (𝒜               ℂ)).mahlerMeasure

private theorem measure_monic {q : ℤ[X]} (hq : q.Monic) :
    measure q = ((q.map (𝒜               ℂ)).roots.map fun z : ℂ => max (1 : ℝ) ‖z‖).prod := by
  unfold measure
  rw [𝔰                                                      , (hq.map _).leadingCoeff,
    norm_one, one_mul]

private def factorGrid (D H : ℕ) : Set ℤ[X] :=
  {q | q.natDegree ≤ D ∧ ∀ j : ℕ, (q.coeff j).natAbs ≤ H}

private theorem factorGrid_card (D H : ℕ) :
    (factorGrid D H).Finite ∧ (factorGrid D H).ncard ≤ (2 * H + 1) ^ (D + 1) := by
  classical
  let enc (q : factorGrid D H) : Fin (D + 1) → (𝕱          (-(H : ℤ)) (H : ℤ)) :=
    fun j ↦ ⟨q.val.coeff j, by
      have hj := q.property.2 j
      exact 𝕩.mpr              (by omega)⟩
  have henc : 𝒢                  enc := by
    intro q p h
    apply Subtype.ext
    ext j
    by_cases hj : j < D + 1
    · exact congrArg Subtype.val (congrFun h ⟨j, hj⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (q.property.1.trans_lt (by omega)),
          coeff_eq_zero_of_natDegree_lt (p.property.1.trans_lt (by omega))]
  have hfinite : Finite (factorGrid D H) := Finite.of_injective _ henc
  let : Fintype (factorGrid D H) := 𝕆                _
  refine ⟨𝔩            _, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  refine (𝓌                            _ henc).trans_eq ?_
  simp only [𝔗               , 𝒩               , 𝓰               , Int.card_Icc]
  congr 1
  omega

/-- The logarithm grows more slowly than the natural parameter. -/
private theorem logLinear (A t : ℝ) (hA : 0 < A) (ht : 0 < t) :
    ∀ᶠ u : ℕ in atTop, 𝒞        (A * (u : ℝ)) ≤ t * u := by
  have h := 𝓺.comp_tendsto                          
    (tendsto_const_mul_atTop_of_pos hA |>.mpr tendsto_natCast_atTop_atTop)
  have hbound := h.bound (show 0 < t / A by positivity)
  filter_upwards [hbound] with u hu
  calc
    _ ≤ ‖𝒞        (A * (u : ℝ))‖ := le_abs_self _
    _ ≤ (t / A) * ‖A * (u : ℝ)‖ := hu
    _ = t * u := by
      rw [𝔡               , abs_of_nonneg (by positivity)]
      field_simp

private theorem grid_bound_eventually (C : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ u : ℕ in atTop,
      (((2 * (100 * (u + 1)) ^ (C * (u + 1) ^ 2) + 1) ^ ((u + 1) ^ 4 + 1) : ℕ) : ℝ) ≤
        (ε / 2) * (2 : ℝ) ^ (u ^ 7) := by
  let A : ℝ := 128 * ((C : ℝ) + 1)
  have hA : 0 < A := by positivity
  have hlog2 : 0 < 𝒞        2 := 𝓇            (by norm_num)
  have hb := logLinear 200 (𝒞        2 / (2 * A)) (by norm_num) (by positivity)
  have hexp : Tendsto (fun u : ℕ ↦ 𝒿        (-(𝒞        2 / 2 * (u : ℝ)))) atTop (𝓝 0) :=
    𝕵.comp                                   
      ((tendsto_const_mul_atTop_of_pos (by positivity : 0 < 𝒞        2 / 2)).mpr
        tendsto_natCast_atTop_atTop)
  have hsmall := (tendsto_order.mp hexp).2 _ (show 0 < ε / 2 by linarith)
  filter_upwards [hb, hsmall, eventually_ge_atTop 1] with u hu hsmallu hu1
  let U : ℕ := u + 1
  let B : ℝ := (100 * U : ℕ)
  let T : ℕ := C * U ^ 2
  let D : ℕ := U ^ 4 + 1
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu1
  have hU : (1 : ℝ) ≤ U := by exact_mod_cast 𝔦                (Nat.zero_le u)
  have hU2 : (U : ℝ) ≤ 2 * u := by dsimp [U]; push_cast; linarith
  have hB : 3 ≤ B := by dsimp [B, U]; push_cast; linarith
  have hBpos : 0 < B := by linarith
  have hstab : 2 * B ^ T + 1 ≤ B ^ (T + 1) := by
    rw [pow_succ]
    have hpow : (1 : ℝ) ≤ B ^ T := one_le_pow₀ (by linarith)
    nlinarith [mul_nonneg (show 0 ≤ B - 3 by linarith) (pow_nonneg hBpos.le T)]
  have hT : ((T + 1 : ℕ) : ℝ) ≤ ((C : ℝ) + 1) * (U : ℝ) ^ 2 := by
    dsimp [T]
    push_cast
    nlinarith
  have hD : (D : ℝ) ≤ 2 * (U : ℝ) ^ 4 := by
    dsimp [D]
    push_cast
    have hpow : (1 : ℝ) ≤ (U : ℝ) ^ 4 := one_le_pow₀ hU
    linarith
  have htD : ((T + 1 : ℕ) : ℝ) * D ≤ A * (u : ℝ) ^ 6 := by
    calc
      _ ≤ (((C : ℝ) + 1) * (U : ℝ) ^ 2) * (2 * (U : ℝ) ^ 4) :=
        mul_le_mul hT hD (by positivity) (by positivity)
      _ = (2 * ((C : ℝ) + 1)) * (U : ℝ) ^ 6 := by ring
      _ ≤ (2 * ((C : ℝ) + 1)) * (2 * (u : ℝ)) ^ 6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hU2 6) (by positivity)
      _ = A * (u : ℝ) ^ 6 := by dsimp [A]; ring
  have hlB : 𝒞        B ≤ (𝒞        2 / (2 * A)) * u := by
    apply le_trans _ hu
    apply 𝒬               hBpos
    dsimp [B]
    push_cast
    linarith
  have hExpo : ((T + 1 : ℕ) : ℝ) * D * 𝒞        B ≤ (𝒞        2 / 2) * (u : ℝ) ^ 7 := by
    calc
      _ ≤ (A * (u : ℝ) ^ 6) * ((𝒞        2 / (2 * A)) * u) :=
        mul_le_mul htD hlB (𝓏               (by linarith)) (by positivity)
      _ = (𝒞        2 / 2) * (u : ℝ) ^ 7 := by field_simp
  let E : ℝ := 𝒞        2 / 2 * (u : ℝ) ^ 7
  have hexpNeg : 𝒿        (-E) ≤ ε / 2 := by
    have hau : (u : ℝ) ≤ (u : ℝ) ^ 7 := by
      simpa using (pow_le_pow_right₀ huR (show 1 ≤ 7 by decide))
    refine le_trans (𝓸.mpr               ?_) hsmallu.le
    dsimp [E]
    exact neg_le_neg (mul_le_mul_of_nonneg_left hau (by positivity))
  push_cast
  have hfinal : (2 * B ^ T + 1) ^ D ≤ (ε / 2) * (2 : ℝ) ^ (u ^ 7) := by
    calc
      _ ≤ (B ^ (T + 1)) ^ D := pow_le_pow_left₀ (by positivity) hstab _
      _ = 𝒿        (((T + 1 : ℕ) : ℝ) * D * 𝒞        B) := by
        rw [← pow_mul, ← 𝓈           , 𝔢               , 𝓱            hBpos]
      _ ≤ 𝒿        E := 𝓸.mpr               hExpo
      _ = 𝒿        (-E) * (2 : ℝ) ^ (u ^ 7) := by
        have hpow2 : (2 : ℝ) ^ (u ^ 7) = 𝒿        (2 * E) := by
          rw [show 2 * E = (↑(u ^ 7) : ℝ) * 𝒞        2 by dsimp [E]; push_cast; ring,
            𝔢               , 𝓱            (by norm_num : (0 : ℝ) < 2)]
        rw [hpow2, ← 𝖁           , show -E + 2 * E = E by ring]
      _ ≤ (ε / 2) * (2 : ℝ) ^ (u ^ 7) :=
        mul_le_mul_of_nonneg_right hexpNeg (by positivity)
  simpa only [B, D, T, U, 𝓈           , 𝔊           , 𝓒             , 𝔉           ] using hfinal

/-- Eighth-root bounds from the accepted reduction #31861. -/
private lemma eighth_root_bounds (n : ℕ) :
    let u := 𝓑        (𝓑        (𝓑        n))
    u ^ 8 ≤ n ∧ n < (u + 1) ^ 8 := by
  let a := 𝓑        n
  let b := 𝓑        a
  let u := 𝓑        b
  have hu1 : u * u ≤ b := 𝔓           b
  have hu2 : b < (u + 1) * (u + 1) := 𝓵                b
  have hb1 : b * b ≤ a := 𝔓           a
  have hb2 : a < (b + 1) * (b + 1) := 𝓵                a
  have ha1 : a * a ≤ n := 𝔓           n
  have ha2 : n < (a + 1) * (a + 1) := 𝓵                n
  have h1 : u ^ 4 ≤ a := by
    calc u ^ 4 = (u * u) * (u * u) := by ring
      _ ≤ b * b := 𝒹              hu1 hu1
      _ ≤ a := hb1
  have h2 : a < (u + 1) ^ 4 := by
    have hb_le : b + 1 ≤ (u + 1) * (u + 1) := hu2
    calc a < (b + 1) * (b + 1) := hb2
      _ ≤ ((u + 1) * (u + 1)) * ((u + 1) * (u + 1)) := 𝒹              hb_le hb_le
      _ = (u + 1) ^ 4 := by ring
  refine ⟨?_, ?_⟩
  · calc u ^ 8 = u ^ 4 * u ^ 4 := by ring
      _ ≤ a * a := 𝒹              h1 h1
      _ ≤ n := ha1
  · have ha_le : a + 1 ≤ (u + 1) ^ 4 := h2
    calc n < (a + 1) * (a + 1) := ha2
      _ ≤ (u + 1) ^ 4 * (u + 1) ^ 4 := 𝒹              ha_le ha_le
      _ = (u + 1) ^ 8 := by ring

private theorem measure_bound_at_scale {u n : ℕ} (hn : n < (u + 1) ^ 8) :
    34 * ((n : ℝ) + 1) ≤ ((100 * (u + 1) : ℕ) : ℝ) ^ 8 := by
  have hn' : (n : ℝ) + 1 ≤ (↑(u + 1 : ℕ) : ℝ) ^ 8 := by exact_mod_cast 𝔣                 hn
  rw [𝓈           , mul_pow]
  exact mul_le_mul (by norm_num) hn' (by positivity) (by positivity)

/-- Combining the coefficient count and the count for a fixed factor. -/
private theorem exact_from_counts
    (hHeight : ∃ C : ℕ, ∀ (U : ℕ) (q : ℤ[X]), 1 ≤ U → q.Monic → Irreducible q →
      q.natDegree ≤ U ^ 4 → measure q ≤ ((100 * U : ℕ) : ℝ) ^ 8 →
      ∀ j, (q.coeff j).natAbs ≤ (100 * U) ^ (C * U ^ 2))
    (hSparse : ∃ u₀ : ℕ, ∀ u : ℕ, u₀ ≤ u → ∀ n : ℕ, u ^ 8 ≤ n → n < (u + 1) ^ 8 →
      ∀ M : ℕ, M ≤ 33 → ∀ q : ℤ[X], q.Monic → Irreducible q → q.natDegree ≤ (u + 1) ^ 4 →
      q.coeff 0 ≠ 0 → (∀ m : ℕ, 1 ≤ m → q ≠ cyclotomic m ℤ) →
      {a : Fin n → Fin (M + 1) | q ∣ Green93.monicPoly (fun j ↦ (a j : ℕ))}.ncard ≤
        (M + 1) ^ (n - u ^ 7)) : OMA.R_Green93_green_93_variants_bskk_small_R1_H1_R1.H1 := by
  classical
  intro M hM1 hM33 ε hε
  obtain ⟨C, hC⟩ := hHeight
  obtain ⟨uₛ, hsparse⟩ := hSparse
  obtain ⟨uₑ, he⟩ := eventually_atTop.mp (grid_bound_eventually C ε hε)
  let u₀ := max 1 (max uₛ uₑ)
  refine ⟨u₀ ^ 8, fun n hn ↦ ?_⟩
  let u := 𝓑        (𝓑        (𝓑        n))
  obtain ⟨hu8, hn8⟩ : u ^ 8 ≤ n ∧ n < (u + 1) ^ 8 := eighth_root_bounds n
  have hu₀ : u₀ ≤ u := by
    by_contra! hf
    exact (not_le_of_gt hn8) ((𝒸                   (𝔣                 hf) 8).trans hn)
  have hu : 1 ≤ u := (le_max_left _ _).trans hu₀
  have hun7 : u ^ 7 ≤ n := (pow_le_pow_right₀ hu (by decide : 7 ≤ 8)).trans hu8
  have hn1 : 1 ≤ n := (one_le_pow₀ (n := 8) hu).trans hu8
  have huₛ : uₛ ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu₀)
  have huₑ : uₑ ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu₀)
  let D := (u + 1) ^ 4
  let B := (100 * (u + 1)) ^ (C * (u + 1) ^ 2)
  let factors : Set ℤ[X] := {q ∈ factorGrid D B |
    q.Monic ∧ Irreducible q ∧ q.coeff 0 ≠ 0 ∧ (∀ m : ℕ, 1 ≤ m → q ≠ cyclotomic m ℤ)}
  have hfsub : factors ⊆ factorGrid D B := fun _ h ↦ h.1
  obtain ⟨hgf, hgc⟩ := factorGrid_card D B
  have hf : factors.Finite := hgf.subset hfsub
  let divides (q : ℤ[X]) : Set (Fin n → Fin (M + 1)) :=
    {a | q ∣ Green93.monicPoly (fun j ↦ (a j : ℕ))}
  have hdiv (q : ℤ[X]) (hq : q ∈ hf.toFinset) :
      (divides q).ncard ≤ (M + 1) ^ (n - u ^ 7) := by
    have hqf : q ∈ factors := hf.mem_toFinset.mp hq
    exact hsparse u huₛ n hu8 hn8 M hM33 q hqf.2.1 hqf.2.2.1 hqf.1.1 hqf.2.2.2.1 hqf.2.2.2.2
  have hcount : (⋃ q ∈ hf.toFinset, divides q).ncard ≤
      (2 * B + 1) ^ (D + 1) * (M + 1) ^ (n - u ^ 7) := by
    calc
      _ ≤ ∑ q ∈ hf.toFinset, (divides q).ncard := 𝕟                           _ _
      _ ≤ ∑ _q ∈ hf.toFinset, (M + 1) ^ (n - u ^ 7) :=
        𝒳                 fun q hq ↦ hdiv q hq
      _ = factors.ncard * (M + 1) ^ (n - u ^ 7) := by
        rw [𝓲               , nsmul_eq_mul, 𝓦          , Set.ncard_eq_toFinset_card factors hf]
      _ ≤ _ := 𝓧                    _ ((𝔞                  hfsub hgf).trans hgc)
  refine le_trans (b := ((⋃ q ∈ hf.toFinset, divides q).ncard : ℝ)) ?_ ?_
  · norm_cast
    refine 𝔞                  ?_ (𝔩            _)
    intro a
    rintro ⟨ha, q, hmq, hiq, -, hd, hcyclo, hsmall, hdv⟩
    have hdeg : q.natDegree ≤ D := by
      apply le_of_lt
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      calc
        q.natDegree ^ 2 ≤ n := hd
        _ < (u + 1) ^ 8 := hn8
        _ = D ^ 2 := by dsimp [D]; rw [← pow_mul]
    have hq0 : q.coeff 0 ≠ 0 := by
      obtain ⟨Q, hQ⟩ := hdv
      rw [hQ, mul_coeff_zero] at ha
      exact left_ne_zero_of_mul ha
    have hsmall' : measure q ≤ (101 : ℝ) / 100 := by rwa [measure_monic hmq]
    have hmq' : measure q ≤ ((100 * (u + 1) : ℕ) : ℝ) ^ 8 := by
      refine hsmall'.trans (le_trans (show (101 : ℝ) / 100 ≤ 34 * ((n : ℝ) + 1) by
        nlinarith [𝒵               (α := ℝ) n]) (measure_bound_at_scale hn8))
    have hq : q ∈ factors :=
      ⟨⟨hdeg, hC (u + 1) q (by omega) hmq hiq hdeg hmq'⟩, hmq, hiq, hq0, hcyclo⟩
    exact Set.mem_iUnion₂.mpr ⟨q, hf.mem_toFinset.mpr hq, hdv⟩
  have hbase : (2 : ℝ) ≤ (↑(M + 1 : ℕ) : ℝ) := by exact_mod_cast 𝔦                hM1
  let m : ℝ := (M + 1 : ℕ)
  have hcondition_nat : (M + 1) ^ n ≤ 2 * (M * (M + 1) ^ (n - 1)) := by
    calc
      _ = (M + 1) * (M + 1) ^ (n - 1) := by rw [← pow_succ', 𝓯                  hn1]
      _ ≤ (2 * M) * (M + 1) ^ (n - 1) := 𝓧                    _ (by omega)
      _ = _ := Nat.mul_assoc _ _ _
  have hcondition : m ^ n ≤ 2 * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ) := by
    dsimp [m]
    exact_mod_cast hcondition_nat
  have hpow : (2 : ℝ) ^ (u ^ 7) * m ^ (n - u ^ 7) ≤ m ^ n := by
    calc
      _ ≤ m ^ (u ^ 7) * m ^ (n - u ^ 7) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hbase _) (by positivity)
      _ = m ^ n := by rw [← pow_add, 𝔤                 hun7]
  calc
    _ ≤ (↑((2 * B + 1) ^ (D + 1)) : ℝ) * m ^ (n - u ^ 7) := by
      dsimp [m]
      exact_mod_cast hcount
    _ ≤ ((ε / 2) * (2 : ℝ) ^ (u ^ 7)) * m ^ (n - u ^ 7) :=
      mul_le_mul_of_nonneg_right (he u huₑ) (by positivity)
    _ ≤ (ε / 2) * m ^ n := by rw [mul_assoc]; gcongr
    _ ≤ (ε / 2) * (2 * ((M * (M + 1) ^ (n - 1) : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left hcondition (by positivity)
    _ = _ := by ring

theorem no_cyclotomic_divisor {q : ℤ[X]} (hq : q.Monic) (hirr : Irreducible q)
    (hneq : ∀ m : ℕ, 1 ≤ m → q ≠ cyclotomic m ℤ) :
    ¬ ∃ k : ℕ, 0 < k ∧ cyclotomic k ℤ ∣ q := by
  rintro ⟨k, hk, r, hqr⟩
  have hr := (cyclotomic.monic k ℤ).of_mul_monic_left (hqr ▸ hq)
  have hu := (hirr.isUnit_or_isUnit hqr).resolve_left (cyclotomic.irreducible hk).not_isUnit
  apply hneq k hk
  rw [hqr, hr.eq_one_of_isUnit hu, mul_one]

theorem log_four_small (A K : ℝ) (hA : 0 < A) (hK : 0 < K) :
    ∀ᶠ u : ℕ in atTop, K * 𝒞        (A * (u : ℝ)) ^ 4 ≤ (u : ℝ) := by
  have ht : Tendsto (fun u : ℕ ↦ A * (u : ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hA).mpr tendsto_natCast_atTop_atTop
  have ho := (𝕽                               (n := 4)).comp_tendsto ht
  filter_upwards [ho.bound (show 0 < 1 / (A * K) by positivity)] with u hu
  have hl : 0 ≤ 𝒞        (A * (u : ℝ)) ^ 4 := by positivity
  simp only [𝓢                  , id_eq,
    𝔡               , abs_of_nonneg hl,
    abs_of_nonneg (show 0 ≤ A * (u : ℝ) by positivity)] at hu
  calc
    _ ≤ K * (1 / (A * K) * (A * (u : ℝ))) := mul_le_mul_of_nonneg_left hu hK.le
    _ = _ := by field_simp

theorem gap_implies_power {B q c K : ℝ} {p : ℕ}
    (hB : 1 < B) (hq : 0 < q) (hc : 0 < c) (hK : 1 ≤ K * c)
    (hp : K * 𝒞        B ^ 4 < (p : ℝ))
    (hm : c / 𝒞        B ^ 3 ≤ 𝒞        q) : B < q ^ p := by
  have hL := 𝓇            hB
  apply (𝕺                      (by linarith) hq).mpr
  calc
    𝒞        B ≤ (K * c) * 𝒞        B :=
      le_mul_of_one_le_left hL.le hK
    _ = (K * 𝒞        B ^ 4) * (c / 𝒞        B ^ 3) := by
      field_simp
    _ < (p : ℝ) * (c / 𝒞        B ^ 3) := mul_lt_mul_of_pos_right hp (by positivity)
    _ ≤ (p : ℝ) * 𝒞        q := mul_le_mul_of_nonneg_left hm (𝒵               _)

/-- The accepted logarithmic Mahler gap gives a sparse restriction for the full alphabet. -/
private theorem sparse_at_scale
    (prime_exists : ∃ C : ℝ, 0 < C ∧ ∀ q : ℤ[X], q.Monic →
      Irreducible (q.map (𝒜               ℚ)) → q.coeff 0 ≠ 0 →
      ∀ s : ℝ, C * (1 + 𝒞        (q.natDegree : ℝ)) ≤ s →
      ∃ p : ℕ, p.Prime ∧ s < (p : ℝ) ∧ (p : ℝ) ≤ 16 * s ∧
        ∀ z ∈ (q.map (𝒜               ℂ)).roots,
        ∀ w ∈ (q.map (𝒜               ℂ)).roots, z ^ p = w ^ p → z = w)
    (gap_exists : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ {q : ℤ[X]}, q.Monic →
      Irreducible (q.map (𝒜               ℚ)) → q.coeff 0 ≠ 0 →
      (¬ ∃ k : ℕ, 0 < k ∧ cyclotomic k ℤ ∣ q) →
      ∀ B : ℕ, N ≤ B → q.natDegree ≤ B →
        c / 𝒞        (B : ℝ) ^ 3 ≤ 𝒞        (measure q)) :
    ∃ u₀ : ℕ, ∀ u : ℕ, u₀ ≤ u → ∀ n : ℕ, u ^ 8 ≤ n → n < (u + 1) ^ 8 →
      ∀ M : ℕ, M ≤ 33 → ∀ q : ℤ[X], q.Monic → Irreducible q → q.natDegree ≤ (u + 1) ^ 4 →
      q.coeff 0 ≠ 0 → (∀ m : ℕ, 1 ≤ m → q ≠ cyclotomic m ℤ) →
      {a : Fin n → Fin (M + 1) | q ∣ Green93.monicPoly (fun j ↦ (a j : ℕ))}.ncard ≤
        (M + 1) ^ (n - u ^ 7) := by
  obtain ⟨C, hC, hprime⟩ := prime_exists
  obtain ⟨c, hc, N₀, _, hgap⟩ := gap_exists
  let K := max (2 * C) (1 / c)
  have hK : 0 < K := (show 0 < 2 * C by positivity).trans_le (le_max_left _ _)
  have hKC : 2 * C ≤ K := le_max_left _ _
  have hKc : 1 ≤ K * c := (div_le_iff₀ hc).mp (le_max_right _ _)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (log_four_small 200 (16 * K * 8 ^ 4) (by norm_num) (by positivity))
  let u₀ := max 1 (max N N₀)
  refine ⟨u₀, fun u hu n hun hn M hM q hq hqi hdeg hq0 hcyc ↦ ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have huN : N ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have huN₀ : N₀ ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  let A : ℕ := 200 * u
  let B : ℕ := A ^ 8
  let L := 𝒞        (B : ℝ)
  have hA : 0 < A := by dsimp [A]; omega
  have hUA : u + 1 ≤ A := by dsimp [A]; omega
  have hAB : A ≤ B := by
    dsimp [B]
    simpa using 𝓍                    hA (show 1 ≤ 8 by decide)
  have hNB : N₀ ≤ B := huN₀.trans ((by omega : u ≤ u + 1).trans (hUA.trans hAB))
  have hB3 : (3 : ℝ) ≤ B := by
    exact_mod_cast (show 3 ≤ B from (by dsimp [A]; omega : 3 ≤ A).trans hAB)
  have hB1 : (1 : ℝ) < B := by linarith
  have hL1 : 1 ≤ L := (𝕼                      (by linarith : (0 : ℝ) < B)).mpr
    (𝕿.le.trans                     hB3)
  have hLlog : L = 8 * 𝒞        (200 * (u : ℝ)) := by
    dsimp [L, B, A]
    push_cast
    rw [𝒴           ]
    norm_num
  have hscale : 16 * K * L ^ 4 ≤ (u : ℝ) := by
    calc
      _ = (16 * K * 8 ^ 4) * 𝒞        (200 * (u : ℝ)) ^ 4 := by
        rw [hLlog, mul_pow]
        ring
      _ ≤ _ := hN u huN
  have hdegB : q.natDegree ≤ B := hdeg.trans
    ((𝒸                   hUA 4).trans (𝓍                    hA (by decide : 4 ≤ 8)))
  have hqiQ := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hq.isPrimitive).mp hqi
  have hd : 0 < q.natDegree := by
    have h := hqiQ.natDegree_pos
    rwa [hq.natDegree_map] at h
  have hlogs : 𝒞        (q.natDegree : ℝ) ≤ L :=
    𝒬               (by exact_mod_cast hd) (by exact_mod_cast hdegB)
  have hs : C * (1 + 𝒞        (q.natDegree : ℝ)) ≤ K * L ^ 4 := by
    calc
      _ ≤ C * (2 * L) := mul_le_mul_of_nonneg_left (by linarith) hC.le
      _ = (2 * C) * L := by ring
      _ ≤ K * L := mul_le_mul_of_nonneg_right hKC (by linarith)
      _ ≤ K * L ^ 4 := mul_le_mul_of_nonneg_left
        (by simpa using pow_le_pow_right₀ hL1 (show 1 ≤ 4 by decide)) hK.le
  obtain ⟨p, hp, hlo, hhi, hsep⟩ := hprime q hq hqiQ hq0 (K * L ^ 4) hs
  have hpuR : (p : ℝ) ≤ (u : ℝ) := hhi.trans (by simpa only [mul_assoc] using hscale)
  have hpu : p ≤ u := by exact_mod_cast hpuR
  have hbound := hgap hq hqiQ hq0 (no_cyclotomic_divisor hq hqi hcyc) B hNB hdegB
  have hBsize : ((100 * (u + 1) : ℕ) : ℝ) ^ 8 ≤ (B : ℝ) := by
    have hcoarse : (100 * (u + 1) : ℕ) ≤ A := by dsimp [A]; omega
    exact_mod_cast (show (100 * (u + 1)) ^ 8 ≤ B from 𝒸                   hcoarse 8)
  have hBpow : (B : ℝ) < measure q ^ p :=
    gap_implies_power hB1 (mahlerMeasure_pos_of_ne_zero (hq.map _).ne_zero) hc hKc hlo hbound
  have hlarge : 34 * ((n : ℝ) + 1) < measure q ^ p :=
    ((measure_bound_at_scale hn).trans hBsize).trans_lt hBpow
  exact Green93Sparse.card_le hM hun hp.pos hpu hq hqi hsep hlarge

theorem proof : OMA.R_Green93_green_93_variants_bskk_small_R1_H1_R1.H1 :=
  exact_from_counts Green93Height.exists_bound
    (sparse_at_scale OdlyzkoPoonen.exists_uniform_logarithmic_root_power_prime
      OdlyzkoPoonen.exists_uniform_quantitative_log_mahler_bound)

end Green93LowMahler

theorem OMA.solution : OMA.R_Green93_green_93_variants_bskk_small_R1_H1_R1.H1 :=
  Green93LowMahler.proof
