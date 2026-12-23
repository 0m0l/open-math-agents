import FormalConjectures.ErdosProblems.«240»
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Algebra.Polynomial.HasseDeriv
open Complex renaming norm_natCast → 𝒻,exp → 𝓌,norm_ratCast → 𝓶,norm_intCast → 𝔓,norm_real → 𝕂,ofReal_sum → 𝕽,ofReal_neg → 𝕾,ofReal → 𝖑,re_le_norm → ľ,ofReal_ratCast → Ŀ,ofReal_natCast → ŀ,ofReal_mul → Ł,ofReal_exp → ł,ofReal_add → Ń,norm_le_of_forall_mem_frontier_norm_le → ń,norm_exp_sub_one_le → Ņ,norm_exp → ņ,exp_sum → Ň,exp_add → ň,differentiableOn_dslope → ŉ
open Finset renaming range → 𝒢,sum_congr → 𝒩,mem_range → 𝒬,mem_filter → 𝒰,Icc → 𝒳,mem_Icc → 𝒴,mem_univ → 𝒸,sum_le_sum → 𝒽,mul_sum → 𝒿,mem_Ico → 𝓀,Ico → 𝓁,prod_insert → 𝓇,sum_eq_single → 𝓍,prod_le_prod → 𝓐,univ → 𝓑,prod_congr → 𝓒,sum_const → 𝓔,sum_subset → 𝓙,prod_pow_eq_pow_sum → 𝓚,sum_range_succ → 𝓜,ne_of_mem_erase → 𝓦,single_le_sum → 𝓩,prod_mul_distrib → 𝓫,sum_eq_zero → 𝓮,sum_sub_distrib → 𝓯,sum_add_distrib → 𝓰,mul_prod_erase → 𝓴,sum_mul → 𝓷,disjoint_left → 𝓸,mem_Ioc → 𝔃,sum_nonneg → 𝔄,mem_insert → 𝔅,card_univ → 𝔐,filter_subset → 𝔖,add_sum_erase → 𝔗,induction_on → 𝔘,mem_product → 𝔜,sum_attach → 𝔦,sum_neg_distrib → 𝔫,sum_const_zero → 𝔲,sum_div → 𝔶,Ioc → 𝕀,range_mono → 𝕆,prod_const → 𝕊,prod_pow → 𝕖,prod_pos → 𝕗,le_max' → 𝕠,abs_sum_le_sum_abs → 𝕣,mem_insert_of_mem → 𝕨,mem_of_mem_erase → 𝕫,mem_image_of_mem → 𝕬,exists_max_image → 𝕭,prod_range_succ → 𝕰,mem_insert_self → 𝕱,sum_range_zero → 𝕵,sum_product → 𝖃,sum_mul_sum → 𝖄,sum_biUnion → 𝖅,subset_univ → 𝖆,mem_biUnion → 𝖇,mem_union → 𝖋,mem_erase → 𝖌,sum_comm → 𝖏,prod_bij → 𝖐,union_subset → Ŋ,sum_union → ŋ,sum_singleton → Ō,sum_range_succ' → ō,sum_range_reflect → Ŏ,sum_filter → ŏ,sum_empty → Ő,sum_bij → ő,singleton_subset_iff → Œ,prod_union → œ,prod_nonneg → Ŕ,prod_inv_distrib → ŕ,prod_image → Ŗ,prod_div_distrib → ŗ,prod_const_one → Ř,not_nonempty_iff_eq_empty → ř,mem_singleton → Ś,mem_image → ś,max'_mem → Ŝ,fold_max_lt → ŝ,fold_max_le → Ş,exists_min_image → ş
open Finset.HasAntidiagonal renaming antidiagonal → 𝒪,mem_antidiagonal → 𝒷
open Fintype renaming card → 𝒲,card_fin → 𝔏,card_fun → 𝕍,mem_piFinset → 𝕴,sum_equiv → 𝖁,card_prod → 𝖂,sum_prod_type_right → Ĺ,piFinset → ĺ,exists_ne_map_eq_of_card_lt → Ļ,equivFinOfCardEq → ļ,card_subtype_le → Ľ
open Function renaming update → 𝒶,Injective → 𝓧,update_of_ne → 𝔇,update_self → 𝔱,comp_apply → ĸ
open Int renaming cast_natCast → 𝓠,natCast_natAbs → 𝔂,cast_abs → 𝕓,cast_zero → 𝕲,cast_sum → 𝕺,cast_mul → 𝕻,coe_castRingHom → 𝖊,one_le_abs → 𝖘,natAbs_pos → 𝖙,ofNat_sub → 𝖝,cast_prod → 𝖞
open Nat renaming cast_nonneg → 𝒦,lcmUpto → 𝒵,mul_le_mul_right → 𝓂,lt_succ_iff → 𝓅,pow_le_pow_right → 𝓢,factorial_succ → 𝓨,mul_le_mul_left → 𝓬,factorial_ne_zero → 𝓵,mul_pos → 𝓹,cast_mul → 𝓻,pow_le_pow_left → 𝓾,cast_prod → 𝔁,lcmUpto_pos → 𝔙,cast_sub → 𝔢,prime_dvd_prime_iff_eq → 𝔧,card_Icc → 𝔵,choose_eq_descFactorial_div_factorial → 𝔷,le_ceil → 𝔹,mul_le_mul → 𝔾,add_le_add_left → 𝕁,cast_div → 𝕒,factorial_dvd_descFactorial → 𝕙,succ_le_succ → 𝕚,lt_succ_self → 𝕛,zero_le → 𝕟,ceil → 𝕩,strong_induction_on → 𝕷,succ_pos → 𝕸,cast_pow → 𝕹,descFactorial_succ → 𝕼,factorization_pow → 𝕿,choose_le_two_pow → 𝖀,le_succ → 𝖈,eq_zero_or_pos → 𝖍,cast_injective → 𝖎,lt_succ_of_le → 𝖓,succ_ne_zero → 𝖕,one_le_pow → 𝖗,cast_zero → 𝖜,sub_zero → 𝖟,cast_one → Ā,add_mul → ă,sub_le → ą,mod_lt → Ć
open Polynomial renaming hasseDeriv → 𝒥,coeff_eq_zero_of_natDegree_lt → 𝒯,eval_eq_sum_range → 𝓃,eval_mul → 𝓈,eval_C → 𝓉,eval_sub → 𝓎,eval_X → 𝓏,finsetSum_coeff → 𝓖,eval_pow → 𝓗,natDegree_le_iff_coeff_eq_zero → 𝓘,eval_finsetSum → 𝓛,mul_comp → 𝓡,natDegree_mul_le → 𝓣,taylor_apply → 𝓪,coeff_C_mul_X_pow → 𝓭,natDegree_map_eq_of_injective → 𝓱,X_comp → 𝓲,natDegree_add_le → 𝓳,map → 𝓿,coeff_C_mul → 𝔀,eval_prod → 𝔉,coeff_mul → 𝔊,coeff_map → 𝔍,coeff_add → 𝔎,natDegree_X_sub_C → 𝔑,sub_comp → 𝔒,taylor → 𝔚,smul_eq_C_mul → 𝔞,taylor_coeff → 𝔤,prod_comp → 𝔨,eval_comp → 𝔩,coeff_sub → 𝔪,pow_comp → 𝔯,monomial → 𝔰,eq_C_of_natDegree_eq_zero → 𝔳,natDegree_monomial_le → 𝔸,natDegree_C_mul_le → 𝕃,natDegree_X_add_C → 𝕌,hasseDeriv_comp → 𝕏,coeff_natDegree → 𝕐,hasseDeriv_one → 𝕔,monic_X_sub_C → 𝕘,coeff_X_zero → 𝕜,coeff_C_zero → 𝕝,coeff_C_succ → 𝕞,coeff_X_one → 𝕡,eval_zero → 𝕥,eval_smul → 𝕦,coeff_one → 𝕧,map_prod → 𝕪,map_mul → 𝕯,C_comp → 𝕳,sum_comp → Ĉ,smul_comp → ĉ,one_comp → Ċ,natDegree_sum_le → ċ,natDegree_smul_le → Č,natDegree_prod_of_monic → č,natDegree_pow → Ď,natDegree_comp → ď,natDegree → Đ,monic_prod_of_monic → đ,monic_X_add_C → Ē,map_zero → ē,map_sub → Ĕ,map_smul → ĕ,map_pow → Ė,map_one → ė,map_injective → Ę,map_id → ę,map_X → Ě,map_C → ě,leadingCoeff_ne_zero → Ĝ,leadingCoeff_comp → ĝ,induction_on' → Ğ,hasseDeriv_zero → ğ,hasseDeriv_mul → Ġ,hasseDeriv_coeff → ġ,hasDerivAt_aeval → Ģ,eval_one → ģ,eval_add → Ĥ,eq_of_infinite_eval_eq → Ħ,derivative → ħ,comp_assoc → Ĩ,comp_X → ĩ,comp_C_mul_X_coeff → Ī,coeff_zero → ī,coeff_smul → Ĭ,coeff_mul_X_zero → ĭ,coeff_mul_X_pow' → Į,coeff_mul_X → į,coeff_monomial → İ,coeff_X_pow_mul' → ı,coeff_X_mul → Ĳ,aeval_def → ĳ,add_comp → Ĵ,C_mul_X_pow_eq_monomial → ĵ
open Rat renaming cast_natCast → 𝓼,cast_pow → 𝔟,cast_mul → 𝔡,cast_injective → 𝔥,cast → 𝔭,cast_sum → 𝔴,cast_zero → 𝖛
open Real renaming log → 𝒜,exp → 𝒞,exp_le_exp → 𝒹,log_nonneg → 𝒾,exp_add → 𝓆,exp_nat_mul → 𝓊,exp_log → 𝓋,log_pow → 𝓓,log_le_log → 𝓥,log_pos → 𝓺,add_one_le_exp → 𝓽,log_le_iff_le_exp → 𝔈,sqrt → 𝔔,exp_pos → 𝔛,log_two_lt_d9 → 𝔣,tendsto_pow_mul_exp_neg_atTop_nhds_zero → 𝔬,le_log_iff_exp_le → 𝔮,exp_one_lt_d9 → 𝕄,log_mul → 𝕎,norm_eq_abs → 𝕕,rpow_le_rpow_of_nonpos → 𝕢,log_le_sub_one_of_pos → 𝕤,rpow_neg → 𝕮,exp_neg → 𝕶,norm_of_nonneg → 𝖉,rpow_nonneg → 𝖒,one_le_exp → 𝖔,log_prod → 𝖖,exp_sum → 𝖚


/-!
# Tijdeman's gap theorem for `P`-smooth numbers via Baker–Feldman

We prove `Erdos240.erdos_240.variants.tijdeman_finite`: for any finite nonempty set `P` of primes,
there exists `C > 0` such that `a P i / (log (a P i)) ^ C = O(a P (i + 1) - a P i)`.

The proof combines:
1. Smooth-number enumeration and prime-factorization bookkeeping (inlined from reduction R1).
2. A self-contained Baker–Feldman lower bound `c * B ^ (-C) ≤ |∑_{p ∈ S} b_p * log p|` for any
   fixed finite set `S` of rational primes, using Feldman block polynomials, Siegel's lemma over
   `ℤ`, an explicit algebraic Hermite–Schwarz extrapolation lemma via `dslope` and the Maximum
   Modulus Principle (with no contour integrals and no Kummer theory), and a discrete shift-operator
   nonvanishing argument.
-/

namespace BakerFeldman

open Filter Asymptotics Polynomial

/- Section 1: Elementary arithmetic helpers & unique factorization nonvanishing -/

lemma pow_le_two_pow_eventually (d C : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ C * m ^ d ≤ 2 ^ m := by
  have hlim : Tendsto (fun m : ℕ => ((C : ℝ) * (m : ℝ) ^ d) / (2 : ℝ) ^ m) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ d * 𝒞        (-(𝒜        2) * x)) atTop (nhds 0) := by
      have hpos : (0 : ℝ) < 𝒜        2 := 𝓺            (by norm_num)
      have h2 := 𝔬                                            d
      have h3 : Tendsto (fun x : ℝ => (𝒜        2 * x) ^ d * 𝒞        (-(𝒜        2 * x)))
          atTop (nhds 0) :=
        h2.comp (tendsto_id.const_mul_atTop hpos)
      have h4 := h3.const_mul ((𝒜        2) ^ d)⁻¹
      simp only [mul_zero] at h4
      refine h4.congr (fun x => ?_)
      have hne : 𝒜        2 ^ d ≠ 0 := pow_ne_zero d hpos.ne'
      rw [mul_pow, neg_mul]
      field_simp [hne]
    have h5 : Tendsto (fun m : ℕ => (C : ℝ) * ((m : ℝ) ^ d * 𝒞        (-(𝒜        2) * (m : ℝ))))
        atTop (nhds 0) := by
      simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul (C : ℝ)
    refine h5.congr (fun m => ?_)
    have h2pow : (2 : ℝ) ^ m = 𝒞        ((m : ℝ) * 𝒜        2) := by
      rw [𝓊               , 𝓋            (by norm_num)]
    rw [h2pow, div_eq_mul_inv, ← 𝕶           , mul_assoc]
    ring_nf
  have hev := (tendsto_order.mp hlim).2 1 zero_lt_one
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨max N 1, le_max_right _ _, ?_⟩
  have hlt := hN (max N 1) (le_max_left _ _)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (max N 1) := by positivity
  rw [div_lt_one hpos] at hlt
  exact_mod_cast hlt.le

lemma sum_int_mul_log_ne_zero {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {b : ℕ → ℤ} (hne : ∃ p ∈ S, b p ≠ 0) :
    ∑ p ∈ S, (b p : ℝ) * 𝒜        (p : ℝ) ≠ 0 := by
  intro hzero
  set Spos := S.filter (fun p => 0 < b p)
  set Sneg := S.filter (fun p => b p < 0)
  have hdisj : Disjoint Spos Sneg := by
    rw [𝓸                   ]
    intro p hp1 hp2
    rw [𝒰                ] at hp1 hp2
    omega
  have hsplit : ∑ p ∈ S, (b p : ℝ) * 𝒜        (p : ℝ) =
      (∑ p ∈ Spos, ((b p).natAbs : ℝ) * 𝒜        (p : ℝ)) -
      (∑ p ∈ Sneg, ((b p).natAbs : ℝ) * 𝒜        (p : ℝ)) := by
    have hsub : Spos ∪ Sneg ⊆ S := Ŋ                   (𝔖                    _ _) (𝔖                    _ _)
    rw [← 𝓙                 hsub]
    · rw [ŋ                hdisj, sub_eq_add_neg, ← 𝔫                     ]
      congr 1
      · apply 𝒩                rfl
        intro p hp
        rw [𝒰                ] at hp
        have hnat : ((b p).natAbs : ℤ) = b p := Int.natAbs_of_nonneg hp.2.le
        have hcast : ((b p).natAbs : ℝ) = (b p : ℝ) := by
          rw [← 𝓠                (R := ℝ), hnat]
        rw [hcast]
      · apply 𝒩                rfl
        intro p hp
        rw [𝒰                ] at hp
        have hnat : -((b p).natAbs : ℤ) = b p := by
          have := Int.ofNat_natAbs_of_nonpos hp.2.le
          omega
        have hcast : -((b p).natAbs : ℝ) = (b p : ℝ) := by
          rw [← 𝓠                (R := ℝ), ← Int.cast_neg, hnat]
        rw [← neg_mul, hcast]
    · intro p hp hnot
      simp only [Spos, Sneg, 𝖋               , 𝒰                , not_or, not_and] at hnot
      have h0 : b p = 0 := by
        have h1 : ¬ (0 < b p) := hnot.1 hp
        have h2 : ¬ (b p < 0) := hnot.2 hp
        omega
      simp [h0]
  rw [hsplit, sub_eq_zero] at hzero
  set Ppos : ℕ := ∏ p ∈ Spos, p ^ (b p).natAbs
  set Pneg : ℕ := ∏ p ∈ Sneg, p ^ (b p).natAbs
  have hPpos_pos : 0 < Ppos :=
    𝕗               fun p hp => pow_pos (hS p (𝒰.mp                 hp).1).pos _
  have hPneg_pos : 0 < Pneg :=
    𝕗               fun p hp => pow_pos (hS p (𝒰.mp                 hp).1).pos _
  have hlog_eq : 𝒜        (Ppos : ℝ) = 𝒜        (Pneg : ℝ) := by
    have hL : 𝒜        (Ppos : ℝ) = ∑ p ∈ Spos, ((b p).natAbs : ℝ) * 𝒜        (p : ℝ) := by
      simp only [Ppos, 𝔁            , 𝕹           ]
      rw [𝖖            ]
      · apply 𝒩                rfl
        intro p _
        rw [𝓓           ]
      · intro p hp
        exact pow_ne_zero _ (by exact_mod_cast (hS p (𝒰.mp                 hp).1).ne_zero)
    have hR : 𝒜        (Pneg : ℝ) = ∑ p ∈ Sneg, ((b p).natAbs : ℝ) * 𝒜        (p : ℝ) := by
      simp only [Pneg, 𝔁            , 𝕹           ]
      rw [𝖖            ]
      · apply 𝒩                rfl
        intro p _
        rw [𝓓           ]
      · intro p hp
        exact pow_ne_zero _ (by exact_mod_cast (hS p (𝒰.mp                 hp).1).ne_zero)
    rw [hL, hR, hzero]
  have hPeq : Ppos = Pneg := by
    have hR : (Ppos : ℝ) = (Pneg : ℝ) :=
      Real.log_injOn_pos (Set.mem_Ioi.mpr (by exact_mod_cast hPpos_pos))
        (Set.mem_Ioi.mpr (by exact_mod_cast hPneg_pos)) hlog_eq
    exact_mod_cast hR
  obtain ⟨p₀, hp₀S, hp₀ne⟩ := hne
  have hp₀pr : p₀.Prime := hS p₀ hp₀S
  have hcontra : ∀ (A B : Finset ℕ), Disjoint A B → (∀ q ∈ B, q.Prime) →
      p₀ ∈ A → 0 < (b p₀).natAbs →
      ∏ p ∈ A, p ^ (b p).natAbs = ∏ p ∈ B, p ^ (b p).natAbs → False := by
    intro A B hAB hB hp₀A hexp heq
    have hdvdA : p₀ ∣ ∏ p ∈ A, p ^ (b p).natAbs :=
      dvd_trans (dvd_pow_self p₀ (by omega)) (Finset.dvd_prod_of_mem _ hp₀A)
    rw [heq] at hdvdA
    obtain ⟨q, hqB, hq_dvd⟩ := (Prime.dvd_finsetProd_iff hp₀pr.prime _).mp hdvdA
    have hq_eq : p₀ = q :=
      (𝔧                          hp₀pr (hB q hqB)).mp (hp₀pr.dvd_of_dvd_pow hq_dvd)
    subst hq_eq
    exact 𝓸.mp                    hAB hp₀A hqB
  rcases lt_or_gt_of_ne hp₀ne with hlt | hgt
  · exact hcontra Sneg Spos hdisj.symm (fun q hq => hS q (𝒰.mp                 hq).1)
      (𝒰.mpr                 ⟨hp₀S, hlt⟩) (𝖙.mpr              hp₀ne) hPeq.symm
  · exact hcontra Spos Sneg hdisj (fun q hq => hS q (𝒰.mp                 hq).1)
      (𝒰.mpr                 ⟨hp₀S, hgt⟩) (𝖙.mpr              hp₀ne) hPeq

/- Section 2: Siegel's Lemma over `ℤ` -/

lemma siegel_lemma {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : κ → ι → ℤ) (H : ℕ) (hH : ∀ j i, (A j i).natAbs ≤ H)
    (hcard : 0 < 𝒲            ι) (h2 : 2 * 𝒲            κ ≤ 𝒲            ι) :
    ∃ x : ι → ℤ, (∃ i, x i ≠ 0) ∧
      (∀ i, (x i).natAbs ≤ 2 * 𝒲            ι * H + 1) ∧
      (∀ j, ∑ i, A j i * x i = 0) := by
  classical
  set X := 𝒲            ι
  set Y := 𝒲            κ
  set M := 2 * X * H + 1
  have hMpos : 1 ≤ M := by omega
  set R := X * H * M
  let f : (ι → Fin (M + 1)) → (κ → Fin (2 * R + 1)) := fun v j =>
    let s : ℤ := ∑ i : ι, A j i * (v i : ℤ)
    ⟨(s + R).toNat, by
      have habs : |s| ≤ (R : ℤ) := by
        calc |s| = |∑ i : ι, A j i * (v i : ℤ)| := rfl
          _ ≤ ∑ i : ι, |A j i * (v i : ℤ)| := 𝕣                         _ _
          _ ≤ ∑ _i : ι, ((H : ℤ) * (M : ℤ)) := by
              apply 𝒽                
              intro i _
              rw [abs_mul]
              have h1 : |A j i| ≤ (H : ℤ) := by
                rw [← 𝔂                 ]
                exact_mod_cast hH j i
              have h2v : |(v i : ℤ)| ≤ (M : ℤ) := by
                rw [abs_of_nonneg (𝒦               _)]
                exact_mod_cast 𝓅.mp               (v i).isLt
              exact mul_le_mul h1 h2v (abs_nonneg _) (𝒦               _)
          _ = (R : ℤ) := by
              simp only [𝓔               , 𝔐               , nsmul_eq_mul, X, R]
              push_cast
              ring
      have hlo : -(R : ℤ) ≤ s := (abs_le.mp habs).1
      have hhi : s ≤ (R : ℤ) := (abs_le.mp habs).2
      omega⟩
  have hlt : 𝒲            (κ → Fin (2 * R + 1)) < 𝒲            (ι → Fin (M + 1)) := by
    simp only [𝕍               , 𝔏               ]
    have hstep : 2 * R + 1 < (M + 1) ^ 2 := by
      have h2R : 2 * R = 2 * X * H * M := by dsimp only [R]; ring
      have hM : 2 * X * H + 1 = M := rfl
      nlinarith
    by_cases hY : Y = 0
    · change (2 * R + 1) ^ Y < (M + 1) ^ X
      rw [hY, pow_zero]
      exact one_lt_pow₀ (by omega : 1 < M + 1) (by omega)
    · calc (2 * R + 1) ^ Y
          < ((M + 1) ^ 2) ^ Y := Nat.pow_lt_pow_left hstep hY
        _ = (M + 1) ^ (2 * Y) := by rw [← pow_mul]
        _ ≤ (M + 1) ^ X := 𝓢                    (by omega) h2
  obtain ⟨v₁, v₂, hne, hfeq⟩ := Ļ                                   f hlt
  refine ⟨fun i => (v₁ i : ℤ) - (v₂ i : ℤ), ?_, ?_, ?_⟩
  · by_contra hall
    push Not at hall
    apply hne
    funext i
    have hi := hall i
    ext
    omega
  · intro i
    have h1 := (v₁ i).isLt
    have h2i := (v₂ i).isLt
    have habs : |((v₁ i : ℤ) - (v₂ i : ℤ))| ≤ (M : ℤ) := by
      rw [abs_le]; constructor <;> omega
    exact Int.ofNat_le.mp (by rw [𝔂                 ]; exact habs)
  · intro j
    have hjeq := congr_fun hfeq j
    have hval := congr_arg Fin.val hjeq
    dsimp only [f] at hval
    have hbound : ∀ v : ι → Fin (M + 1), -(R : ℤ) ≤ ∑ i : ι, A j i * (v i : ℤ) := by
      intro v
      have habs : |∑ i : ι, A j i * (v i : ℤ)| ≤ (R : ℤ) := by
        calc |∑ i : ι, A j i * (v i : ℤ)|
            ≤ ∑ i : ι, |A j i * (v i : ℤ)| := 𝕣                         _ _
          _ ≤ ∑ _i : ι, ((H : ℤ) * (M : ℤ)) := by
              apply 𝒽                
              intro i _
              rw [abs_mul]
              have h1 : |A j i| ≤ (H : ℤ) := by
                rw [← 𝔂                 ]; exact_mod_cast hH j i
              have h2v : |(v i : ℤ)| ≤ (M : ℤ) := by
                rw [abs_of_nonneg (𝒦               _)]
                exact_mod_cast 𝓅.mp               (v i).isLt
              exact mul_le_mul h1 h2v (abs_nonneg _) (𝒦               _)
          _ = (R : ℤ) := by
              simp only [𝓔               , 𝔐               , nsmul_eq_mul, X, R]
              push_cast; ring
      exact (abs_le.mp habs).1
    have h1 := hbound v₁
    have h2v := hbound v₂
    have heqsum : ∑ i : ι, A j i * (v₁ i : ℤ) = ∑ i : ι, A j i * (v₂ i : ℤ) := by omega
    calc ∑ i : ι, A j i * ((v₁ i : ℤ) - (v₂ i : ℤ))
        = (∑ i : ι, A j i * (v₁ i : ℤ)) - (∑ i : ι, A j i * (v₂ i : ℤ)) := by
            rw [← 𝓯                     ]
            apply 𝒩                rfl; intro i _; ring
      _ = 0 := sub_eq_zero.mpr heqsum

/- Section 3: Feldman Block Polynomials, Denominators, and Algebraic Size Bounds -/

noncomputable def deltaPoly (a : ℕ) : Polynomial ℚ :=
  ((a.factorial : ℚ)⁻¹) • ∏ r ∈ 𝒢            a, (X + C ((r + 1 : ℕ) : ℚ))

noncomputable def binomPoly (j : ℕ) : Polynomial ℚ :=
  ((j.factorial : ℚ)⁻¹) • ∏ r ∈ 𝒢            j, (X - C (r : ℚ))

noncomputable def feldmanPoly (k l₀ : ℕ) : Polynomial ℚ :=
  (deltaPoly k) ^ (l₀ / k) * deltaPoly (l₀ % k)

lemma deltaPoly_zero : deltaPoly 0 = 1 := by
  simp [deltaPoly]

lemma binomPoly_zero : binomPoly 0 = 1 := by
  simp [binomPoly]

lemma natDegree_deltaPoly (a : ℕ) : (deltaPoly a).natDegree = a := by
  unfold deltaPoly
  have hfac : ((a.factorial : ℚ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast 𝓵                     a)
  rw [𝔞                       , natDegree_C_mul hfac]
  rw [natDegree_prod_of_monic _ _ fun r _ => monic_X_add_C _]
  simp only [natDegree_X_add_C, 𝓔               , Finset.card_range, smul_eq_mul, mul_one]

lemma deltaPoly_ne_zero (a : ℕ) : deltaPoly a ≠ 0 := by
  unfold deltaPoly
  have hfac : ((a.factorial : ℚ)⁻¹) ≠ 0 := inv_ne_zero (by exact_mod_cast 𝓵                     a)
  have hmon : (∏ r ∈ 𝒢            a, (X + C ((r + 1 : ℕ) : ℚ))).Monic :=
    monic_prod_of_monic _ _ fun r _ => monic_X_add_C _
  exact smul_ne_zero hfac hmon.ne_zero

lemma natDegree_feldmanPoly {k : ℕ} (_hk : 0 < k) (l₀ : ℕ) :
    (feldmanPoly k l₀).natDegree = l₀ := by
  unfold feldmanPoly
  rw [natDegree_mul (pow_ne_zero _ (deltaPoly_ne_zero k)) (deltaPoly_ne_zero _),
    natDegree_pow, natDegree_deltaPoly, natDegree_deltaPoly]
  rw [mul_comm]
  exact Nat.div_add_mod l₀ k

lemma feldmanPoly_ne_zero (k l₀ : ℕ) : feldmanPoly k l₀ ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (deltaPoly_ne_zero k)) (deltaPoly_ne_zero _)

lemma sum_feldmanPoly_ne_zero {k L₀ : ℕ} (hk : 0 < k) (c : Fin (L₀ + 1) → ℚ)
    (hne : ∃ i, c i ≠ 0) :
    ∑ i : Fin (L₀ + 1), C (c i) * feldmanPoly k i.val ≠ 0 := by
  classical
  set S := 𝓑.filter           (fun i : Fin (L₀ + 1) => c i ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨i, 𝒰.mpr                 ⟨𝒸               i, hi⟩⟩
  set imax := S.max' hSne
  have himax_mem : imax ∈ S := Ŝ               S hSne
  have himax_ne : c imax ≠ 0 := (𝒰.mp                 himax_mem).2
  have hterm_deg : (C (c imax) * feldmanPoly k imax.val).natDegree = imax.val := by
    rw [natDegree_C_mul himax_ne, natDegree_feldmanPoly hk]
  have hterm_ne : C (c imax) * feldmanPoly k imax.val ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr himax_ne) (feldmanPoly_ne_zero k _)
  have hsum_eq : ∑ i : Fin (L₀ + 1), C (c i) * feldmanPoly k i.val =
      C (c imax) * feldmanPoly k imax.val +
      ∑ i ∈ S.erase imax, C (c i) * feldmanPoly k i.val := by
    rw [← 𝓙                 (𝖆                  S)]
    · rw [← 𝔗                    _ _ himax_mem]
    · intro i _ hi
      have h0 : c i = 0 := by
        by_contra hc
        exact hi (𝒰.mpr                 ⟨𝒸               i, hc⟩)
      simp [h0]
  rw [hsum_eq]
  have hrest_deg : (∑ i ∈ S.erase imax, C (c i) * feldmanPoly k i.val).natDegree < imax.val ∨
      ∑ i ∈ S.erase imax, C (c i) * feldmanPoly k i.val = 0 := by
    by_cases h0 : ∑ i ∈ S.erase imax, C (c i) * feldmanPoly k i.val = 0
    · exact Or.inr h0
    · left
      have hlt : ∀ i ∈ S.erase imax, (C (c i) * feldmanPoly k i.val).natDegree < imax.val := by
        intro i hi
        have hiS : i ∈ S := 𝕫                       hi
        have hine : i ≠ imax := 𝓦                      hi
        have hle : i ≤ imax := 𝕠              S i hiS
        have hlt_i : i < imax := lt_of_le_of_ne hle hine
        have hci : c i ≠ 0 := (𝒰.mp                 hiS).2
        rw [natDegree_C_mul hci, natDegree_feldmanPoly hk]
        exact hlt_i
      have hle_max := natDegree_sum_le (S.erase imax) (fun i => C (c i) * feldmanPoly k i.val)
      have hfold : (S.erase imax).fold max 0 (fun i => (C (c i) * feldmanPoly k i.val).natDegree) <
          imax.val := by
        rw [ŝ                 ]
        refine ⟨?_, hlt⟩
        have hne_er : (S.erase imax).Nonempty := by
          by_contra hem
          rw [ř                               ] at hem
          rw [hem, Ő               ] at h0
          exact h0 rfl
        obtain ⟨j, hj⟩ := hne_er
        exact lt_of_le_of_lt (𝕟           _) (hlt j hj)
      exact lt_of_le_of_lt hle_max hfold
  rcases hrest_deg with hlt | h0
  · intro heq
    have hneg : C (c imax) * feldmanPoly k imax.val =
        -(∑ i ∈ S.erase imax, C (c i) * feldmanPoly k i.val) := eq_neg_of_add_eq_zero_left heq
    have hdeg := congr_arg Đ                    hneg
    rw [natDegree_neg, hterm_deg] at hdeg
    omega
  · rw [h0, add_zero]
    exact hterm_ne

lemma eval_binomPoly_nat (j n : ℕ) : (binomPoly j).eval (n : ℚ) = (n.choose j : ℚ) := by
  unfold binomPoly
  rw [eval_smul, smul_eq_mul, eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  have hprod : ∏ r ∈ 𝒢            j, ((n : ℚ) - (r : ℚ)) = (n.descFactorial j : ℚ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [𝕰                     , ih, 𝕼                     ]
      by_cases hjn : j ≤ n
      · rw [𝓻           , 𝔢            hjn, mul_comm]
      · have hzero : n.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [hzero]
  rw [hprod, inv_mul_eq_div, 𝔷                                        ]
  rw [𝕒            (𝕙                               n j) (by exact_mod_cast 𝓵                     j)]

lemma eval_deltaPoly_nat (a n : ℕ) : (deltaPoly a).eval (n : ℚ) = ((n + a).choose a : ℚ) := by
  unfold deltaPoly
  rw [eval_smul, smul_eq_mul, eval_prod]
  simp only [eval_add, eval_X, eval_C]
  have hprod : ∏ r ∈ 𝒢            a, ((n : ℚ) + ((r + 1 : ℕ) : ℚ)) =
      ((n + a).descFactorial a : ℚ) := by
    have hnat : ∏ r ∈ 𝒢            a, (n + (r + 1)) = (n + a).descFactorial a := by
      induction a with
      | zero => simp
      | succ a ih =>
        rw [𝕰                     , ih, ← add_assoc, Nat.succ_descFactorial_succ, mul_comm]
    have hcast : ∏ r ∈ 𝒢            a, ((n : ℚ) + ((r + 1 : ℕ) : ℚ)) =
        ((∏ r ∈ 𝒢            a, (n + (r + 1)) : ℕ) : ℚ) := by
      push_cast; rfl
    rw [hcast, hnat]
  rw [hprod, inv_mul_eq_div, 𝔷                                        ]
  rw [𝕒            (𝕙                               (n + a) a)
    (by exact_mod_cast 𝓵                     a)]

lemma taylor_deltaPoly_eq (a s : ℕ) :
    𝔚                 (s : ℚ) (deltaPoly a) =
      ∑ j ∈ 𝒢            (a + 1), C (((s + a).choose (a - j) : ℕ) : ℚ) * binomPoly j := by
  apply Ħ                                
  refine Set.Infinite.mono (s := Set.range (fun n : ℕ => (n : ℚ))) ?_ ?_
  · intro x hx
    obtain ⟨n, rfl⟩ := hx
    simp only [Set.mem_ofPred_eq, 𝓪                      , eval_comp, eval_add, eval_X, eval_C,
      eval_finsetSum, eval_mul]
    rw [show (n : ℚ) + (s : ℚ) = ((n + s : ℕ) : ℚ) by push_cast; ring]
    rw [eval_deltaPoly_nat]
    have hch : ((n + s + a).choose a : ℚ) =
        ∑ j ∈ 𝒢            (a + 1), (((s + a).choose (a - j) : ℕ) : ℚ) * (n.choose j : ℚ) := by
      have h1 : n + s + a = (s + a) + n := by omega
      rw [h1, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      push_cast
      rw [← Ŏ                       ]
      apply 𝒩                rfl
      intro j hj
      have hja : j ≤ a := 𝓅.mp               (𝒬.mp                hj)
      have hsub : a - (a - j) = j := by omega
      simp [hsub]
    rw [hch]
    apply 𝒩                rfl
    intro j _
    rw [eval_binomPoly_nat]
  · exact Set.infinite_range_of_injective 𝖎                 

lemma dvd_lcmUpto {r k : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) : r ∣ 𝒵           k := by
  unfold 𝒵          
  exact Finset.dvd_lcm (𝒴.mpr              ⟨hr1, hrk⟩)

lemma lcmUpto_pow_mul_coeff_binomPoly_int {k j m : ℕ} (hjk : j ≤ k) :
    ∃ z : ℤ, (z : ℚ) = ((𝒵           k : ℚ) ^ m) * (binomPoly j).coeff m := by
  set d := 𝒵           k
  have hcomp_coeff : ((binomPoly j).comp (C (d : ℚ) * X)).coeff m =
      (d : ℚ) ^ m * (binomPoly j).coeff m := by
    rw [Ī                            ]
    ring
  rw [← hcomp_coeff]
  suffices hmem : ∃ P : Polynomial ℤ, P.map (Int.castRingHom ℚ) =
      (binomPoly j).comp (C (d : ℚ) * X) by
    obtain ⟨P, hP⟩ := hmem
    refine ⟨P.coeff m, ?_⟩
    rw [← hP, 𝔍                   , 𝖊                  ]
  rcases 𝖍                  j with rfl | hjpos
  · refine ⟨1, ?_⟩
    simp [binomPoly_zero]
  · have hfac : (j.factorial : ℚ) = (j : ℚ) * ∏ r ∈ 𝓁          1 j, (r : ℚ) := by
      have hnat : j.factorial = j * ∏ r ∈ 𝓁          1 j, r := by
        cases j with
        | zero => omega
        | succ j' =>
          rw [𝓨                 ]
          congr 1
          clear hcomp_coeff hjpos hjk
          induction j' with
          | zero => simp
          | succ t ih =>
            rw [𝓨                 , ih]
            have hIco : 𝓁          1 (t + 2) = insert (t + 1) (𝓁          1 (t + 1)) := by
              ext x; simp only [𝓀             , 𝔅                ]; omega
            rw [hIco, 𝓇                  (by simp)]
      rw [← 𝔁            , ← 𝓻           ]
      exact_mod_cast hnat
    have hprod_split : ∏ r ∈ 𝒢            j, (X - C (r : ℚ)) =
        X * ∏ r ∈ 𝓁          1 j, (X - C (r : ℚ)) := by
      have hrg : 𝒢            j = insert 0 (𝓁          1 j) := by
        ext x; simp only [𝒬               , 𝔅                , 𝓀             ]; omega
      rw [hrg, 𝓇                  (by simp), 𝖜            , C_0, sub_zero]
    have hbinom_eq : binomPoly j =
        (C ((j : ℚ)⁻¹) * X) * ∏ r ∈ 𝓁          1 j, (C ((r : ℚ)⁻¹) * X - 1) := by
      unfold binomPoly
      rw [hprod_split, hfac, mul_inv, 𝔞                       , C_mul, ← ŕ                      ]
      have h1 : C (∏ r ∈ 𝓁          1 j, (r : ℚ)⁻¹) * (∏ r ∈ 𝓁          1 j, (X - C (r : ℚ))) =
          ∏ r ∈ 𝓁          1 j, (C ((r : ℚ)⁻¹) * X - 1) := by
        rw [map_prod, ← 𝓫                      ]
        apply 𝓒                 rfl
        intro r hr
        have hr0 : (r : ℚ) ≠ 0 := by
          have := (𝓀.mp              hr).1
          exact_mod_cast (by omega : r ≠ 0)
        rw [mul_sub, ← C_mul, inv_mul_cancel₀ hr0, C_1]
      calc (C (j : ℚ)⁻¹ * C (∏ r ∈ 𝓁          1 j, (r : ℚ)⁻¹)) *
            (X * ∏ r ∈ 𝓁          1 j, (X - C (r : ℚ)))
          = (C (j : ℚ)⁻¹ * X) *
            (C (∏ r ∈ 𝓁          1 j, (r : ℚ)⁻¹) * ∏ r ∈ 𝓁          1 j, (X - C (r : ℚ))) := by ring
        _ = (C (j : ℚ)⁻¹ * X) * ∏ r ∈ 𝓁          1 j, (C ((r : ℚ)⁻¹) * X - 1) := by rw [h1]
    have hdvd_j : j ∣ d := dvd_lcmUpto hjpos hjk
    refine ⟨(C ((d / j : ℕ) : ℤ) * X) * ∏ r ∈ 𝓁          1 j, (C ((d / r : ℕ) : ℤ) * X - 1), ?_⟩
    rw [hbinom_eq, 𝓡                  , 𝓡                  , 𝕳                , 𝓲                ,
      𝔨                   ]
    simp only [𝕯                 , 𝕪                  , Ĕ                 , ě               ,
      Ě               , ė                 , 𝖊                  , 𝓠               ]
    congr 1
    · rw [← mul_assoc, ← C_mul]
      have hj0 : (j : ℚ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
      have hq : ((d / j : ℕ) : ℚ) = (j : ℚ)⁻¹ * (d : ℚ) := by
        rw [𝕒            hdvd_j hj0, div_eq_inv_mul]
      rw [hq]
    · apply 𝓒                 rfl
      intro r hr
      rw [𝔒                  , 𝓡                  , 𝕳                , 𝓲                ,
        Ċ                  , ← mul_assoc, ← C_mul]
      have hr1 : 1 ≤ r := (𝓀.mp              hr).1
      have hrk : r ≤ k := le_trans (le_of_lt (𝓀.mp              hr).2) hjk
      have hr0 : (r : ℚ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      have hq : ((d / r : ℕ) : ℚ) = (r : ℚ)⁻¹ * (d : ℚ) := by
        rw [𝕒            (dvd_lcmUpto hr1 hrk) hr0, div_eq_inv_mul]
      rw [hq]

lemma lcmUpto_pow_mul_hasseDeriv_deltaPoly_int {k a m s : ℕ} (hak : a ≤ k) :
    ∃ z : ℤ, (z : ℚ) = ((𝒵           k : ℚ) ^ m) * (𝒥                     m (deltaPoly a)).eval (s : ℚ) := by
  rw [← 𝔤                      , taylor_deltaPoly_eq, 𝓖                         , 𝒿             ]
  have hterm : ∀ j ∈ 𝒢            (a + 1), ∃ z : ℤ,
      (z : ℚ) = (𝒵           k : ℚ) ^ m * (C (((s + a).choose (a - j) : ℕ) : ℚ) * binomPoly j).coeff m := by
    intro j hj
    have hjk : j ≤ k := le_trans (𝓅.mp               (𝒬.mp                hj)) hak
    obtain ⟨z, hz⟩ := lcmUpto_pow_mul_coeff_binomPoly_int (m := m) hjk
    refine ⟨(((s + a).choose (a - j) : ℕ) : ℤ) * z, ?_⟩
    rw [𝔀                     , 𝕻           , 𝓠               , hz]
    ring
  choose f hf using hterm
  refine ⟨∑ j ∈ (𝒢            (a + 1)).attach, f j.1 j.2, ?_⟩
  rw [𝕺           , ← 𝔦                 (𝒢            (a + 1))]
  apply 𝒩                rfl
  intro j _
  exact hf j.1 j.2

lemma lcmUpto_pow_mul_hasseDeriv_mul_int {k s : ℕ} {P Q : Polynomial ℚ}
    (hP : ∀ m, ∃ z : ℤ, (z : ℚ) = ((𝒵           k : ℚ) ^ m) * (𝒥                     m P).eval (s : ℚ))
    (hQ : ∀ m, ∃ z : ℤ, (z : ℚ) = ((𝒵           k : ℚ) ^ m) * (𝒥                     m Q).eval (s : ℚ))
    (m : ℕ) :
    ∃ z : ℤ, (z : ℚ) = ((𝒵           k : ℚ) ^ m) * (𝒥                     m (P * Q)).eval (s : ℚ) := by
  rw [Ġ                        , 𝓛                        , 𝒿             ]
  have hterm : ∀ ij ∈ 𝒪                                   m, ∃ z : ℤ,
      (z : ℚ) = (𝒵           k : ℚ) ^ m *
        ((𝒥                     ij.1 P * 𝒥                     ij.2 Q).eval (s : ℚ)) := by
    intro ij hij
    obtain ⟨z₁, hz₁⟩ := hP ij.1
    obtain ⟨z₂, hz₂⟩ := hQ ij.2
    refine ⟨z₁ * z₂, ?_⟩
    rw [𝕻           , hz₁, hz₂, 𝓈                  ]
    have hsum : ij.1 + ij.2 = m := 𝒷.mp                                       hij
    rw [← hsum, pow_add]
    ring
  choose f hf using hterm
  refine ⟨∑ ij ∈ (𝒪                                   m).attach, f ij.1 ij.2, ?_⟩
  rw [𝕺           , ← 𝔦                 (𝒪                                   m)]
  apply 𝒩                rfl
  intro ij _
  exact hf ij.1 ij.2

lemma lcmUpto_pow_mul_hasseDeriv_pow_int {k s : ℕ} {P : Polynomial ℚ}
    (hP : ∀ m, ∃ z : ℤ, (z : ℚ) = ((𝒵           k : ℚ) ^ m) * (𝒥                     m P).eval (s : ℚ))
    (q m : ℕ) :
    ∃ z : ℤ, (z : ℚ) = ((𝒵           k : ℚ) ^ m) * (𝒥                     m (P ^ q)).eval (s : ℚ) := by
  induction q generalizing m with
  | zero =>
    rw [pow_zero]
    cases m with
    | zero => exact ⟨1, by simp⟩
    | succ m =>
      refine ⟨0, ?_⟩
      have h0 : 𝒥                     (m + 1) (1 : Polynomial ℚ) = 0 := by
        ext j
        rw [ġ                          , ī                    ]
        have hlt : 1 ≤ j + (m + 1) := by omega
        rw [𝕧                   , if_neg (by omega), mul_zero]
      rw [h0, 𝕥                   , mul_zero, 𝕲            ]
  | succ q ih =>
    rw [pow_succ]
    exact lcmUpto_pow_mul_hasseDeriv_mul_int ih hP m

lemma lcmUpto_pow_mul_hasseDeriv_feldmanPoly_int {k : ℕ} (hk : 0 < k) (l₀ m s : ℕ) :
    ∃ z : ℤ, (z : ℚ) = ((𝒵           k : ℚ) ^ m) *
      (𝒥                     m (feldmanPoly k l₀)).eval (s : ℚ) := by
  unfold feldmanPoly
  apply lcmUpto_pow_mul_hasseDeriv_mul_int
  · exact lcmUpto_pow_mul_hasseDeriv_pow_int
      (fun r => lcmUpto_pow_mul_hasseDeriv_deltaPoly_int le_rfl) _
  · exact fun r => lcmUpto_pow_mul_hasseDeriv_deltaPoly_int (le_of_lt (Ć          l₀ hk))

lemma log_lcmUpto_le (k : ℕ) : 𝒜        (𝒵           k : ℝ) ≤ 6 * (k : ℝ) := by
  rw [← Chebyshev.psi_eq_log_lcmUpto]
  have h1 := Chebyshev.psi_le_const_mul_self (𝒦               k)
  have hlog4 : 𝒜        4 < 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, 𝓓           ]
    push_cast
    have := 𝔣                 
    linarith
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := 𝒦               k
  nlinarith

lemma lcmUpto_le_exp (k : ℕ) : (𝒵           k : ℝ) ≤ 𝒞        (6 * (k : ℝ)) := by
  have hpos : (0 : ℝ) < (𝒵           k : ℝ) := by exact_mod_cast 𝔙               k
  rw [← 𝔈                      hpos]
  exact log_lcmUpto_le k

/- Purely algebraic coefficient majorant `normSum` for `feldmanPoly` -/

noncomputable def normSum (P : Polynomial ℂ) : ℝ :=
  ∑ m ∈ 𝒢            (P.natDegree + 1), ‖P.coeff m‖

lemma normSum_nonneg (P : Polynomial ℂ) : 0 ≤ normSum P :=
  𝔄                 fun _ _ => norm_nonneg _

lemma normSum_eq_sum_of_natDegree_le {P : Polynomial ℂ} {N : ℕ} (hN : P.natDegree ≤ N) :
    normSum P = ∑ m ∈ 𝒢            (N + 1), ‖P.coeff m‖ := by
  unfold normSum
  apply 𝓙                 (𝕆                 (𝕚                hN))
  intro m _ hm
  rw [𝒬               ] at hm
  rw [𝒯                                        (by omega), norm_zero]

lemma norm_coeff_le_normSum (P : Polynomial ℂ) (m : ℕ) : ‖P.coeff m‖ ≤ normSum P := by
  by_cases hm : m ≤ P.natDegree
  · exact 𝓩                    (fun _ _ => norm_nonneg _)
      (𝒬.mpr                (𝖓                 hm))
  · rw [𝒯                                        (by omega), norm_zero]
    exact normSum_nonneg P

lemma normSum_smul (c : ℂ) (P : Polynomial ℂ) : normSum (c • P) = ‖c‖ * normSum P := by
  by_cases hc : c = 0
  · subst hc; simp [normSum]
  · rw [normSum_eq_sum_of_natDegree_le (Č                            c P)]
    unfold normSum
    rw [𝒿             ]
    apply 𝒩                rfl
    intro m _
    rw [Ĭ                    , smul_eq_mul, norm_mul]

lemma normSum_X_add_C (a : ℂ) : normSum (X + C a) ≤ 1 + ‖a‖ := by
  rw [normSum_eq_sum_of_natDegree_le (show (X + C a).natDegree ≤ 1 by
    exact le_trans (𝓳                           _ _) (by simp))]
  rw [𝓜                    , 𝓜                    , 𝕵                    ]
  simp only [zero_add, 𝔎                   , 𝕜                      , 𝕝                      ,
    𝕡                     , 𝕞                      , add_zero, norm_one]
  linarith

lemma normSum_mul_le (P Q : Polynomial ℂ) : normSum (P * Q) ≤ normSum P * normSum Q := by
  set N := P.natDegree + Q.natDegree
  rw [normSum_eq_sum_of_natDegree_le (𝓣                          )]
  calc ∑ m ∈ 𝒢            (N + 1), ‖(P * Q).coeff m‖
      ≤ ∑ m ∈ 𝒢            (N + 1),
          ∑ ij ∈ 𝒪                                   m, ‖P.coeff ij.1‖ * ‖Q.coeff ij.2‖ := by
        apply 𝒽                
        intro m _
        rw [𝔊                   ]
        calc ‖∑ ij ∈ 𝒪                                   m, P.coeff ij.1 * Q.coeff ij.2‖
            ≤ ∑ ij ∈ 𝒪                                   m, ‖P.coeff ij.1 * Q.coeff ij.2‖ :=
              norm_sum_le _ _
          _ = ∑ ij ∈ 𝒪                                   m, ‖P.coeff ij.1‖ * ‖Q.coeff ij.2‖ := by
              apply 𝒩                rfl; intro ij _; rw [norm_mul]
    _ = (∑ i ∈ 𝒢            (P.natDegree + 1), ‖P.coeff i‖) *
        (∑ j ∈ 𝒢            (Q.natDegree + 1), ‖Q.coeff j‖) := by
        rw [𝖄                 ]
        set S := (𝒢            (P.natDegree + 1)) ×ˢ (𝒢            (Q.natDegree + 1))
        calc ∑ m ∈ 𝒢            (N + 1),
              ∑ ij ∈ 𝒪                                   m, ‖P.coeff ij.1‖ * ‖Q.coeff ij.2‖
            = ∑ m ∈ 𝒢            (N + 1),
              ∑ ij ∈ (𝒪                                   m).filter (· ∈ S),
                ‖P.coeff ij.1‖ * ‖Q.coeff ij.2‖ := by
              apply 𝒩                rfl
              intro m _
              symm
              apply 𝓙                 (𝔖                    _ _)
              intro ij hij_mem hij
              have hnotS : ij ∉ S := fun hS => hij (𝒰.mpr                 ⟨hij_mem, hS⟩)
              simp only [S, 𝔜                 , 𝒬               , not_and] at hnotS
              by_cases h1 : ij.1 < P.natDegree + 1
              · have h2 : ¬ (ij.2 < Q.natDegree + 1) := hnotS h1
                rw [𝒯                                        (p := Q) (by omega), norm_zero, mul_zero]
              · rw [𝒯                                        (p := P) (by omega), norm_zero, zero_mul]
          _ = ∑ ij ∈ S, ‖P.coeff ij.1‖ * ‖Q.coeff ij.2‖ := by
              rw [← 𝖅                 ]
              · congr 1
                ext ij
                simp only [𝖇                 , 𝒬               , 𝒰                ,
                  𝒷                                      , S, 𝔜                 ]
                constructor
                · rintro ⟨_, _, _, hmem⟩; exact hmem
                · intro hmem
                  exact ⟨ij.1 + ij.2, by omega, rfl, hmem⟩
              · intro m₁ _ m₂ _ hne
                change Disjoint _ _
                rw [𝓸                   ]
                intro ij h1 h2
                rw [𝒰                , 𝒷                                      ] at h1 h2
                exact hne (h1.1.symm.trans h2.1)
          _ = ∑ i ∈ 𝒢            (P.natDegree + 1),
              ∑ j ∈ 𝒢            (Q.natDegree + 1), ‖P.coeff i‖ * ‖Q.coeff j‖ :=
              𝖃                  (𝒢            (P.natDegree + 1)) (𝒢            (Q.natDegree + 1))
                (fun ij => ‖P.coeff ij.1‖ * ‖Q.coeff ij.2‖)

lemma normSum_one : normSum 1 = 1 := by
  simp [normSum]

lemma normSum_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    normSum (∏ i ∈ s, f i) ≤ ∏ i ∈ s, normSum (f i) := by
  classical
  induction s using 𝔘                   with
  | empty => simp [normSum_one]
  | insert a s ha ih =>
    rw [𝓇                  ha, 𝓇                  ha]
    exact le_trans (normSum_mul_le _ _)
      (mul_le_mul_of_nonneg_left ih (normSum_nonneg _))

lemma normSum_pow_le (P : Polynomial ℂ) (q : ℕ) : normSum (P ^ q) ≤ (normSum P) ^ q := by
  induction q with
  | zero => simp [normSum_one]
  | succ q ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (normSum_mul_le _ _) (mul_le_mul_of_nonneg_right ih (normSum_nonneg _))

lemma pow_div_factorial_mono {X : ℝ} (hX : 0 ≤ X) {a k : ℕ} (hak : a ≤ k) :
    (X + (a : ℝ)) ^ a / (a.factorial : ℝ) ≤ (X + (k : ℝ)) ^ k / (k.factorial : ℝ) := by
  induction hak with
  | refl => exact le_rfl
  | @step m hm ih =>
    refine le_trans ih ?_
    have h1 : (1 : ℝ) ≤ (X + ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
      rw [one_le_div (by positivity)]
      push_cast; linarith
    have h2 : (X + (m : ℝ)) ^ m ≤ (X + ((m + 1 : ℕ) : ℝ)) ^ m := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast; linarith
    have hfac : (((m + 1).factorial : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [𝓨                 , 𝓻           ]
    calc (X + (m : ℝ)) ^ m / (m.factorial : ℝ)
        = (X + (m : ℝ)) ^ m / (m.factorial : ℝ) * 1 := (mul_one _).symm
      _ ≤ (X + ((m + 1 : ℕ) : ℝ)) ^ m / (m.factorial : ℝ) *
          ((X + ((m + 1 : ℕ) : ℝ)) / ((m + 1 : ℕ) : ℝ)) := by
          apply mul_le_mul (div_le_div_of_nonneg_right h2 (by positivity)) h1 zero_le_one
            (by positivity)
      _ = (X + ((m + 1 : ℕ) : ℝ)) ^ (m + 1) / (((m + 1).factorial : ℕ) : ℝ) := by
          rw [pow_succ, hfac]; ring

lemma pow_div_factorial_le_exp_pow {X : ℝ} (hX : 0 ≤ X) {k : ℕ} (hk : 0 < k) :
    (X + (k : ℝ)) ^ k / (k.factorial : ℝ) ≤ (𝒞        1 * (X + (k : ℝ)) / (k : ℝ)) ^ k := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hexp : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ 𝒞        (k : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg hkpos.le (k + 1)
    exact le_trans (𝓩                   
      (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => div_nonneg (pow_nonneg hkpos.le _) (𝒦               _))
      (𝒬.mpr                (𝕛                k))) h
  have hfac_inv : ((k.factorial : ℝ))⁻¹ ≤ (𝒞        1 / (k : ℝ)) ^ k := by
    rw [div_pow, ← 𝓊               , mul_one]
    rw [le_div_iff₀ (pow_pos hkpos k), inv_mul_eq_div]
    exact hexp
  calc (X + (k : ℝ)) ^ k / (k.factorial : ℝ)
      = (X + (k : ℝ)) ^ k * ((k.factorial : ℝ))⁻¹ := div_eq_mul_inv _ _
    _ ≤ (X + (k : ℝ)) ^ k * (𝒞        1 / (k : ℝ)) ^ k :=
        mul_le_mul_of_nonneg_left hfac_inv (by positivity)
    _ = (𝒞        1 * (X + (k : ℝ)) / (k : ℝ)) ^ k := by
        rw [← mul_pow]; ring_nf

lemma normSum_taylor_deltaPoly_le {a k : ℕ} (hk : 0 < k) (hak : a ≤ k) (z : ℂ) {R : ℝ}
    (hR : ‖z‖ ≤ R) :
    normSum (𝔚                 z ((deltaPoly a).map (algebraMap ℚ ℂ))) ≤
      (𝒞        1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ k := by
  have hR0 : 0 ≤ R := le_trans (norm_nonneg z) hR
  unfold deltaPoly
  rw [ĕ                  , 𝕪                  , 𝓪                      ,
    ĉ                   , 𝔨                   , normSum_smul]
  have hnorm_smul : ‖(algebraMap ℚ ℂ) ((a.factorial : ℚ)⁻¹)‖ = ((a.factorial : ℝ))⁻¹ := by
    simp
  have hprod : normSum (∏ r ∈ 𝒢            a,
      (𝓿              (algebraMap ℚ ℂ) (X + C ((r + 1 : ℕ) : ℚ))).comp (X + C z)) ≤
      (R + 1 + (a : ℝ)) ^ a := by
    calc normSum (∏ r ∈ 𝒢            a,
            (𝓿              (algebraMap ℚ ℂ) (X + C ((r + 1 : ℕ) : ℚ))).comp (X + C z))
        ≤ ∏ r ∈ 𝒢            a,
            normSum ((𝓿              (algebraMap ℚ ℂ) (X + C ((r + 1 : ℕ) : ℚ))).comp (X + C z)) :=
          normSum_prod_le _ _
      _ ≤ ∏ _r ∈ 𝒢            a, (R + 1 + (a : ℝ)) := by
          apply 𝓐                   (fun _ _ => normSum_nonneg _)
          intro r hr
          have hra : r + 1 ≤ a := 𝒬.mp                hr
          have heq : (𝓿              (algebraMap ℚ ℂ) (X + C ((r + 1 : ℕ) : ℚ))).comp (X + C z) =
              X + C (z + ((r + 1 : ℕ) : ℂ)) := by
            simp [Ĵ                  , 𝓲                , add_assoc]
          rw [heq]
          calc normSum (X + C (z + ((r + 1 : ℕ) : ℂ)))
              ≤ 1 + ‖z + ((r + 1 : ℕ) : ℂ)‖ := normSum_X_add_C _
            _ ≤ 1 + (‖z‖ + ‖((r + 1 : ℕ) : ℂ)‖) := by
                linarith [norm_add_le z ((r + 1 : ℕ) : ℂ)]
            _ ≤ R + 1 + (a : ℝ) := by
                rw [𝒻                   ]
                have hle : ((r + 1 : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast hra
                linarith
      _ = (R + 1 + (a : ℝ)) ^ a := by simp
  have hstep : ‖(algebraMap ℚ ℂ) ((a.factorial : ℚ)⁻¹)‖ *
      normSum (∏ r ∈ 𝒢            a,
        (𝓿              (algebraMap ℚ ℂ) (X + C ((r + 1 : ℕ) : ℚ))).comp (X + C z)) ≤
      (R + 1 + (a : ℝ)) ^ a / (a.factorial : ℝ) := by
    rw [hnorm_smul, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hprod (by positivity)
  calc ‖(algebraMap ℚ ℂ) ((a.factorial : ℚ)⁻¹)‖ *
        normSum (∏ r ∈ 𝒢            a,
          (𝓿              (algebraMap ℚ ℂ) (X + C ((r + 1 : ℕ) : ℚ))).comp (X + C z))
      ≤ (R + 1 + (a : ℝ)) ^ a / (a.factorial : ℝ) := hstep
    _ ≤ (R + 1 + (k : ℝ)) ^ k / (k.factorial : ℝ) :=
          pow_div_factorial_mono (by linarith) hak
    _ ≤ (𝒞        1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ k :=
          pow_div_factorial_le_exp_pow (by linarith) hk

lemma norm_eval_hasseDeriv_feldmanPoly_le {k L₀ l₀ m : ℕ} (hk : 0 < k) (hl : l₀ ≤ L₀)
    (z : ℂ) {R : ℝ} (hR : ‖z‖ ≤ R) :
    ‖((𝒥                     m (feldmanPoly k l₀)).map (algebraMap ℚ ℂ)).eval z‖ ≤
      (𝒞        1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k) := by
  have hR0 : 0 ≤ R := le_trans (norm_nonneg z) hR
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hbase_ge1 : (1 : ℝ) ≤ 𝒞        1 * (R + 1 + (k : ℝ)) / (k : ℝ) := by
    rw [one_le_div hkpos]
    have he1 : (1 : ℝ) ≤ 𝒞        1 := by
      have := 𝓽                   (1 : ℝ); linarith
    nlinarith
  rw [← Polynomial.hasseDeriv_map, ← 𝔤                      ]
  refine le_trans (norm_coeff_le_normSum _ m) ?_
  unfold feldmanPoly
  rw [𝕯                 , Ė                 , 𝓪                      ,
    𝓡                  , 𝔯                  ]
  have h1 := normSum_taylor_deltaPoly_le hk le_rfl z hR
  have h2 := normSum_taylor_deltaPoly_le hk (le_of_lt (Ć          l₀ hk)) z hR
  rw [𝓪                      ] at h1 h2
  calc normSum (((deltaPoly k).map (algebraMap ℚ ℂ)).comp (X + C z) ^ (l₀ / k) *
          ((deltaPoly (l₀ % k)).map (algebraMap ℚ ℂ)).comp (X + C z))
      ≤ normSum (((deltaPoly k).map (algebraMap ℚ ℂ)).comp (X + C z) ^ (l₀ / k)) *
        normSum (((deltaPoly (l₀ % k)).map (algebraMap ℚ ℂ)).comp (X + C z)) :=
          normSum_mul_le _ _
    _ ≤ (normSum (((deltaPoly k).map (algebraMap ℚ ℂ)).comp (X + C z))) ^ (l₀ / k) *
        normSum (((deltaPoly (l₀ % k)).map (algebraMap ℚ ℂ)).comp (X + C z)) :=
          mul_le_mul_of_nonneg_right (normSum_pow_le _ _) (normSum_nonneg _)
    _ ≤ ((𝒞        1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ k) ^ (l₀ / k) *
        (𝒞        1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ k := by
          exact mul_le_mul (pow_le_pow_left₀ (normSum_nonneg _) h1 _) h2 (normSum_nonneg _)
            (by positivity)
    _ = (𝒞        1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ (k * (l₀ / k) + k) := by
          rw [← pow_mul, ← pow_add]
    _ ≤ (𝒞        1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k) := by
          apply pow_le_pow_right₀ hbase_ge1
          have hdiv : k * (l₀ / k) ≤ l₀ := Nat.mul_div_le l₀ k
          omega

/- Section 4: Zero-Contour-Integral Hermite–Schwarz Extrapolation Lemma -/

noncomputable def normSumHalf (P : Polynomial ℂ) : ℝ :=
  ∑ m ∈ 𝒢            (P.natDegree + 1), ‖P.coeff m‖ * ((1 / 2 : ℝ) ^ m)

lemma normSumHalf_nonneg (P : Polynomial ℂ) : 0 ≤ normSumHalf P :=
  𝔄                 fun _ _ => mul_nonneg (norm_nonneg _) (by positivity)

lemma normSumHalf_eq_sum_of_natDegree_le {P : Polynomial ℂ} {N : ℕ} (hN : P.natDegree ≤ N) :
    normSumHalf P = ∑ m ∈ 𝒢            (N + 1), ‖P.coeff m‖ * ((1 / 2 : ℝ) ^ m) := by
  unfold normSumHalf
  apply 𝓙                 (𝕆                 (𝕚                hN))
  intro m _ hm
  rw [𝒬               ] at hm
  rw [𝒯                                        (by omega), norm_zero, zero_mul]

lemma norm_coeff_le_two_pow_mul_normSumHalf (P : Polynomial ℂ) (m : ℕ) :
    ‖P.coeff m‖ ≤ (2 : ℝ) ^ m * normSumHalf P := by
  have hterm : ‖P.coeff m‖ * ((1 / 2 : ℝ) ^ m) ≤ normSumHalf P := by
    by_cases hm : m ≤ P.natDegree
    · exact 𝓩                    (fun _ _ => mul_nonneg (norm_nonneg _) (by positivity))
        (𝒬.mpr                (𝖓                 hm))
    · rw [𝒯                                        (by omega), norm_zero, zero_mul]
      exact normSumHalf_nonneg P
  have hmul := mul_le_mul_of_nonneg_left hterm (show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity)
  have hcancel : (2 : ℝ) ^ m * (‖P.coeff m‖ * (1 / 2 : ℝ) ^ m) = ‖P.coeff m‖ := by
    rw [mul_left_comm, ← mul_pow]
    norm_num
  linarith

lemma normSumHalf_one : normSumHalf 1 = 1 := by
  simp [normSumHalf]

lemma normSumHalf_mul_le (P Q : Polynomial ℂ) :
    normSumHalf (P * Q) ≤ normSumHalf P * normSumHalf Q := by
  set N := P.natDegree + Q.natDegree
  rw [normSumHalf_eq_sum_of_natDegree_le 𝓣                          ]
  calc ∑ m ∈ 𝒢            (N + 1), ‖(P * Q).coeff m‖ * (1 / 2 : ℝ) ^ m
      ≤ ∑ m ∈ 𝒢            (N + 1),
          ∑ ij ∈ 𝒪                                   m,
            (‖P.coeff ij.1‖ * (1 / 2 : ℝ) ^ ij.1) * (‖Q.coeff ij.2‖ * (1 / 2 : ℝ) ^ ij.2) := by
        apply 𝒽                
        intro m _
        rw [𝔊                   ]
        calc ‖∑ ij ∈ 𝒪                                   m, P.coeff ij.1 * Q.coeff ij.2‖ * (1 / 2 : ℝ) ^ m
            ≤ (∑ ij ∈ 𝒪                                   m, ‖P.coeff ij.1 * Q.coeff ij.2‖) * (1 / 2 : ℝ) ^ m :=
              mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
          _ = ∑ ij ∈ 𝒪                                   m,
                (‖P.coeff ij.1‖ * (1 / 2 : ℝ) ^ ij.1) * (‖Q.coeff ij.2‖ * (1 / 2 : ℝ) ^ ij.2) := by
              rw [𝓷             ]
              apply 𝒩                rfl
              intro ij hij
              have hsum : ij.1 + ij.2 = m := 𝒷.mp                                       hij
              rw [norm_mul, ← hsum, pow_add]; ring
    _ = normSumHalf P * normSumHalf Q := by
        unfold normSumHalf
        rw [𝖄                 ]
        set S := (𝒢            (P.natDegree + 1)) ×ˢ (𝒢            (Q.natDegree + 1))
        calc ∑ m ∈ 𝒢            (N + 1),
              ∑ ij ∈ 𝒪                                   m,
                (‖P.coeff ij.1‖ * (1 / 2 : ℝ) ^ ij.1) * (‖Q.coeff ij.2‖ * (1 / 2 : ℝ) ^ ij.2)
            = ∑ m ∈ 𝒢            (N + 1),
              ∑ ij ∈ (𝒪                                   m).filter (· ∈ S),
                (‖P.coeff ij.1‖ * (1 / 2 : ℝ) ^ ij.1) * (‖Q.coeff ij.2‖ * (1 / 2 : ℝ) ^ ij.2) := by
              apply 𝒩                rfl
              intro m _
              symm
              apply 𝓙                 (𝔖                    _ _)
              intro ij hij_mem hij
              have hnotS : ij ∉ S := fun hS => hij (𝒰.mpr                 ⟨hij_mem, hS⟩)
              simp only [S, 𝔜                 , 𝒬               , not_and] at hnotS
              by_cases h1 : ij.1 < P.natDegree + 1
              · have h2 : ¬ (ij.2 < Q.natDegree + 1) := hnotS h1
                rw [𝒯                                        (p := Q) (by omega), norm_zero, zero_mul, mul_zero]
              · rw [𝒯                                        (p := P) (by omega), norm_zero, zero_mul, zero_mul]
          _ = ∑ ij ∈ S,
                (‖P.coeff ij.1‖ * (1 / 2 : ℝ) ^ ij.1) * (‖Q.coeff ij.2‖ * (1 / 2 : ℝ) ^ ij.2) := by
              rw [← 𝖅                 ]
              · congr 1
                ext ij
                simp only [𝖇                 , 𝒬               , 𝒰                ,
                  𝒷                                      , S, 𝔜                 ]
                constructor
                · rintro ⟨_, _, _, hmem⟩; exact hmem
                · intro hmem; exact ⟨ij.1 + ij.2, by omega, rfl, hmem⟩
              · intro m₁ _ m₂ _ hne
                change Disjoint _ _
                rw [𝓸                   ]
                intro ij h1 h2
                rw [𝒰                , 𝒷                                      ] at h1 h2
                exact hne (h1.1.symm.trans h2.1)
          _ = ∑ i ∈ 𝒢            (P.natDegree + 1),
              ∑ j ∈ 𝒢            (Q.natDegree + 1),
                (‖P.coeff i‖ * (1 / 2 : ℝ) ^ i) * (‖Q.coeff j‖ * (1 / 2 : ℝ) ^ j) :=
              𝖃                  (𝒢            (P.natDegree + 1)) (𝒢            (Q.natDegree + 1))
                (fun ij => (‖P.coeff ij.1‖ * (1 / 2 : ℝ) ^ ij.1) * (‖Q.coeff ij.2‖ * (1 / 2 : ℝ) ^ ij.2))

lemma normSumHalf_prod_le {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    normSumHalf (∏ i ∈ s, f i) ≤ ∏ i ∈ s, normSumHalf (f i) := by
  classical
  induction s using 𝔘                   with
  | empty => simp [normSumHalf_one]
  | insert a s ha ih =>
    rw [𝓇                  ha, 𝓇                  ha]
    exact le_trans (normSumHalf_mul_le _ _)
      (mul_le_mul_of_nonneg_left ih (normSumHalf_nonneg _))

lemma normSumHalf_pow_le (P : Polynomial ℂ) (q : ℕ) :
    normSumHalf (P ^ q) ≤ (normSumHalf P) ^ q := by
  induction q with
  | zero => simp [normSumHalf_one]
  | succ q ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (normSumHalf_mul_le _ _) (mul_le_mul_of_nonneg_right ih (normSumHalf_nonneg _))

noncomputable def truncPoly (S : ℕ) (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ m ∈ 𝒢            S, C (P.coeff m) * X ^ m

lemma coeff_truncPoly (S : ℕ) (P : Polynomial ℂ) (m : ℕ) :
    (truncPoly S P).coeff m = if m < S then P.coeff m else 0 := by
  unfold truncPoly
  rw [𝓖                         ]
  simp only [𝓭                           ]
  by_cases hm : m < S
  · rw [if_pos hm, 𝓍                    m]
    · simp
    · intro b _ hne; exact if_neg (Ne.symm hne)
    · intro hnot; exact False.elim (hnot (𝒬.mpr                hm))
  · rw [if_neg hm]
    apply 𝓮                 
    intro b hb
    have hlt : b < S := 𝒬.mp                hb
    exact if_neg (by omega)

lemma natDegree_truncPoly_le (S : ℕ) (P : Polynomial ℂ) :
    (truncPoly S P).natDegree ≤ S := by
  rw [𝓘                                        ]
  intro m hm
  rw [coeff_truncPoly, if_neg (by omega)]

lemma normSumHalf_truncPoly_le (S : ℕ) (P : Polynomial ℂ) :
    normSumHalf (truncPoly S P) ≤ normSumHalf P := by
  set N := max S P.natDegree
  rw [normSumHalf_eq_sum_of_natDegree_le (le_trans (natDegree_truncPoly_le S P) (le_max_left _ _)),
    normSumHalf_eq_sum_of_natDegree_le (le_max_right S P.natDegree)]
  apply 𝒽                
  intro m _
  rw [coeff_truncPoly]
  split_ifs
  · exact le_rfl
  · rw [norm_zero, zero_mul]
    exact mul_nonneg (norm_nonneg _) (by positivity)

lemma coeff_mul_eq_of_coeff_eq_lt {S : ℕ} {A B B' : Polynomial ℂ}
    (hB : ∀ m < S, B.coeff m = B'.coeff m) {m : ℕ} (hm : m < S) :
    (A * B).coeff m = (A * B').coeff m := by
  rw [𝔊                   , 𝔊                   ]
  apply 𝒩                rfl
  intro ij hij
  have hsum : ij.1 + ij.2 = m := 𝒷.mp                                       hij
  rw [hB ij.2 (by omega)]

lemma coeff_mul_eq_of_coeff_eq_lt_left {S : ℕ} {A A' B : Polynomial ℂ}
    (hA : ∀ m < S, A.coeff m = A'.coeff m) {m : ℕ} (hm : m < S) :
    (A * B).coeff m = (A' * B).coeff m := by
  rw [mul_comm A B, mul_comm A' B]
  exact coeff_mul_eq_of_coeff_eq_lt hA hm

lemma coeff_pow_eq_one_of_coeff_eq_one {S : ℕ} {P : Polynomial ℂ}
    (hP : ∀ m < S, P.coeff m = (1 : Polynomial ℂ).coeff m) (q : ℕ) :
    ∀ m < S, (P ^ q).coeff m = (1 : Polynomial ℂ).coeff m := by
  induction q with
  | zero => intro m _; simp
  | succ q ih =>
    intro m hm
    rw [pow_succ]
    calc (P ^ q * P).coeff m
        = (1 * P).coeff m := coeff_mul_eq_of_coeff_eq_lt_left ih hm
      _ = P.coeff m := by rw [one_mul]
      _ = (1 : Polynomial ℂ).coeff m := hP m hm

lemma coeff_prod_eq_one_of_coeff_eq_one {ι : Type*} (s : Finset ι) (S : ℕ) (f : ι → Polynomial ℂ)
    (hf : ∀ i ∈ s, ∀ m < S, (f i).coeff m = (1 : Polynomial ℂ).coeff m) :
    ∀ m < S, (∏ i ∈ s, f i).coeff m = (1 : Polynomial ℂ).coeff m := by
  classical
  induction s using 𝔘                   with
  | empty => intro m _; simp
  | insert a s ha ih =>
    intro m hm
    rw [𝓇                  ha]
    have h1 := hf a (𝕱                      a s)
    have h2 := ih (fun i hi => hf i (𝕨                        hi))
    calc (f a * ∏ i ∈ s, f i).coeff m
        = (1 * ∏ i ∈ s, f i).coeff m := coeff_mul_eq_of_coeff_eq_lt_left h1 hm
      _ = (∏ i ∈ s, f i).coeff m := by rw [one_mul]
      _ = (1 : Polynomial ℂ).coeff m := h2 m hm

noncomputable def invTrunc (S : ℕ) (c : ℂ) : Polynomial ℂ :=
  ∑ a ∈ 𝒢            S, C (c⁻¹ * (-c⁻¹) ^ a) * X ^ a

lemma coeff_invTrunc (S : ℕ) (c : ℂ) (m : ℕ) :
    (invTrunc S c).coeff m = if m < S then c⁻¹ * (-c⁻¹) ^ m else 0 := by
  unfold invTrunc
  rw [𝓖                         ]
  simp only [𝓭                           ]
  by_cases hm : m < S
  · rw [if_pos hm, 𝓍                    m]
    · simp
    · intro b _ hne; exact if_neg (Ne.symm hne)
    · intro hnot; exact False.elim (hnot (𝒬.mpr                hm))
  · rw [if_neg hm]
    apply 𝓮                 
    intro b hb
    have hlt : b < S := 𝒬.mp                hb
    exact if_neg (by omega)

lemma mul_invTrunc_coeff {S : ℕ} {c : ℂ} (hc : c ≠ 0) {m : ℕ} (hm : m < S) :
    ((C c + X) * invTrunc S c).coeff m = (1 : Polynomial ℂ).coeff m := by
  rw [add_mul, 𝔎                   , 𝔀                     , coeff_invTrunc, if_pos hm]
  cases m with
  | zero =>
    simp [mul_inv_cancel₀ hc]
  | succ m =>
    rw [Ĳ                     , coeff_invTrunc, if_pos (by omega)]
    rw [pow_succ, 𝕧                   ]
    simp only [𝖕               , ↓reduceIte]
    have h1 : c * (c⁻¹ * ((-c⁻¹) ^ m * (-c⁻¹))) = (-c⁻¹) ^ m * (-c⁻¹) := by
      rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    rw [h1]
    ring

lemma normSumHalf_invTrunc_le {S : ℕ} {c : ℂ} (hc : 1 ≤ ‖c‖) :
    normSumHalf (invTrunc S c) ≤ 2 / ‖c‖ := by
  have hcpos : 0 < ‖c‖ := lt_of_lt_of_le zero_lt_one hc
  have hdeg : (invTrunc S c).natDegree ≤ S := by
    rw [𝓘                                        ]
    intro m hm; rw [coeff_invTrunc, if_neg (by omega)]
  rw [normSumHalf_eq_sum_of_natDegree_le hdeg]
  calc ∑ m ∈ 𝒢            (S + 1), ‖(invTrunc S c).coeff m‖ * (1 / 2 : ℝ) ^ m
      ≤ ∑ m ∈ 𝒢            (S + 1), ‖c‖⁻¹ * (1 / 2 : ℝ) ^ m := by
        apply 𝒽                
        intro m _
        rw [coeff_invTrunc]
        split_ifs
        · rw [norm_mul, norm_inv, norm_pow, norm_neg, norm_inv]
          have hpow : (‖c‖⁻¹) ^ m ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hc)
          have hmul : ‖c‖⁻¹ * (‖c‖⁻¹) ^ m ≤ ‖c‖⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          rw [mul_one] at hmul
          exact mul_le_mul_of_nonneg_right hmul (by positivity)
        · rw [norm_zero, zero_mul]; positivity
    _ = ‖c‖⁻¹ * ∑ m ∈ 𝒢            (S + 1), (1 / 2 : ℝ) ^ m := by rw [← 𝒿             ]
    _ ≤ ‖c‖⁻¹ * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [geom_sum_eq (by norm_num)]
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (S + 1) := by positivity
        have hrew : ((1 / 2 : ℝ) ^ (S + 1) - 1) / ((1 / 2 : ℝ) - 1) =
            2 * (1 - (1 / 2 : ℝ) ^ (S + 1)) := by ring
        rw [hrew]; linarith
    _ = 2 / ‖c‖ := by ring

/- Polynomial derivatives & iteratedDeriv -/

lemma derivative_hasseDeriv_eq (m : ℕ) (P : Polynomial ℂ) :
    ħ                     (𝒥                     m P) =
      ((m + 1 : ℕ) : ℂ) • 𝒥                     (m + 1) P := by
  have h := LinearMap.congr_fun (𝕏                          (R := ℂ) 1 m) P
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, 𝕔                        ] at h
  rw [h, add_comm 1 m, Nat.choose_one_right, nsmul_eq_mul, 𝔞                       ]
  simp

lemma hasDerivAt_eval_poly (P : Polynomial ℂ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => P.eval w) (P.derivative.eval z) z := by
  simpa [ĳ                   , Polynomial.eval₂_eq_eval_map, ę                ] using
    Ģ                           P z

lemma iteratedDeriv_eval_poly (s : ℕ) (P : Polynomial ℂ) (z : ℂ) :
    iteratedDeriv s (fun w : ℂ => P.eval w) z =
      (s.factorial : ℂ) * (𝒥                     s P).eval z := by
  induction s generalizing P z with
  | zero => simp
  | succ s ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun w : ℂ => P.eval w) = fun w : ℂ => P.derivative.eval w := by
      funext w; exact (hasDerivAt_eval_poly P w).deriv
    rw [hd, ih P.derivative z, ← 𝕔                        ]
    have hcomp := LinearMap.congr_fun (𝕏                          (R := ℂ) s 1) P
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
    rw [hcomp, 𝕦                   , nsmul_eq_mul, Nat.choose_succ_self_right,
      𝓨                 ]
    push_cast; ring

lemma iteratedDeriv_eval_poly_eq_factorial_mul_taylor_coeff (s : ℕ) (P : Polynomial ℂ) (a : ℂ) :
    iteratedDeriv s (fun w : ℂ => P.eval w) a =
      (s.factorial : ℂ) * (𝔚                 a P).coeff s := by
  rw [iteratedDeriv_eval_poly, 𝔤                      ]

/- Entire factorization via `dslope` -/

lemma iteratedDeriv_mul_linear (a : ℂ) {q : ℂ → ℂ} (hq : Differentiable ℂ q) (s : ℕ) :
    iteratedDeriv (s + 1) (fun z => (z - a) * q z) a =
      ((s + 1 : ℕ) : ℂ) * iteratedDeriv s q a := by
  have h1 : ContDiffAt ℂ (s + 1 : ℕ) (fun z : ℂ => z - a) a :=
    (differentiable_id.sub (differentiable_const a)).contDiff.contDiffAt
  have h2 : ContDiffAt ℂ (s + 1 : ℕ) q a := hq.contDiff.contDiffAt
  change iteratedDeriv (s + 1) ((fun z : ℂ => z - a) * q) a = _
  rw [iteratedDeriv_mul h1 h2]
  rw [𝓍                    1]
  · have hd1 : iteratedDeriv 1 (fun z : ℂ => z - a) a = 1 := by
      rw [iteratedDeriv_one]
      exact ((hasDerivAt_id a).sub_const a).deriv
    simp [hd1]
  · intro i hi hne
    have hle : i ≤ s + 1 := 𝓅.mp               (𝒬.mp                hi)
    rcases i with _ | i'
    · simp
    · rcases i' with _ | i''
      · exact False.elim (hne rfl)
      · have hzero : iteratedDeriv (i'' + 2) (fun z : ℂ => z - a) a = 0 := by
          rw [iteratedDeriv_succ', iteratedDeriv_succ']
          have hd1 : deriv (fun z : ℂ => z - a) = fun _ => (1 : ℂ) := by
            funext w; exact ((hasDerivAt_id w).sub_const a).deriv
          rw [hd1]
          have hd2 : deriv (fun _ : ℂ => (1 : ℂ)) = (0 : ℂ → ℂ) := by
            funext w; exact deriv_const w (1 : ℂ)
          rw [hd2]; simp
        rw [hzero, mul_zero, zero_mul]
  · intro hnot
    exact False.elim (hnot (𝒬.mpr                (by omega)))

lemma exists_entire_mul_sub_pow_eq (a : ℂ) (S : ℕ) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hvan : ∀ s < S, iteratedDeriv s g a = 0) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z, g z = (z - a) ^ S * q z := by
  induction S generalizing g with
  | zero => exact ⟨g, hg, fun z => by simp⟩
  | succ S ih =>
    have hga : g a = 0 := by simpa using hvan 0 (𝕸            S)
    have hq1_diff : Differentiable ℂ (dslope g a) := by
      rw [← differentiableOn_univ]
      exact (ŉ                               Filter.univ_mem).mpr hg.differentiableOn
    have hfac : ∀ z, g z = (z - a) * dslope g a z := by
      intro z
      have h := sub_smul_dslope g a z
      rw [smul_eq_mul, hga, sub_zero] at h
      exact h.symm
    have hvan1 : ∀ s < S, iteratedDeriv s (dslope g a) a = 0 := by
      intro s hs
      have h0 : iteratedDeriv (s + 1) g a = 0 := hvan (s + 1) (Nat.succ_lt_succ hs)
      have heq : g = fun z => (z - a) * dslope g a z := funext hfac
      rw [heq, iteratedDeriv_mul_linear a hq1_diff s] at h0
      have hne : ((s + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast 𝖕                s
      exact (mul_eq_zero.mp h0).resolve_left hne
    obtain ⟨q, hq_diff, hq_eq⟩ := ih hq1_diff hvan1
    refine ⟨q, hq_diff, fun z => ?_⟩
    rw [hfac z, hq_eq z, pow_succ', mul_assoc]

lemma iteratedDeriv_mul_eq_zero_of_left_ne_zero {a : ℂ} {S : ℕ} {u v : ℂ → ℂ}
    (hu : Differentiable ℂ u) (hv : Differentiable ℂ v) (hua : u a ≠ 0)
    (hvan : ∀ s < S, iteratedDeriv s (fun z => u z * v z) a = 0) :
    ∀ s < S, iteratedDeriv s v a = 0 := by
  intro s hs
  induction s using 𝕷                       with
  | h s ih =>
    have h0 : iteratedDeriv s (u * v) a = 0 := hvan s hs
    rw [iteratedDeriv_mul hu.contDiff.contDiffAt hv.contDiff.contDiffAt] at h0
    rw [𝓍                    0] at h0
    · simp only [Nat.choose_zero_right, Ā           , one_mul, iteratedDeriv_zero, 𝖟           ] at h0
      exact (mul_eq_zero.mp h0).resolve_left hua
    · intro i hi hne
      have hle : i ≤ s := 𝓅.mp               (𝒬.mp                hi)
      have hlt : s - i < s := by omega
      rw [ih (s - i) hlt (lt_trans hlt hs), mul_zero]
    · intro hnot; exact False.elim (hnot (𝒬.mpr                (𝕸            s)))

lemma exists_entire_mul_prod_pow_eq (I : Finset ℂ) (S : ℕ) {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hvan : ∀ a ∈ I, ∀ s < S, iteratedDeriv s g a = 0) :
    ∃ q : ℂ → ℂ, Differentiable ℂ q ∧ ∀ z, g z = (∏ a ∈ I, (z - a) ^ S) * q z := by
  classical
  induction I using 𝔘                   generalizing g with
  | empty => exact ⟨g, hg, fun z => by simp⟩
  | insert a I ha ih =>
    obtain ⟨q₁, hq₁_diff, hq₁_eq⟩ := exists_entire_mul_sub_pow_eq a S hg
      (hvan a (𝕱                      a I))
    have hvan₁ : ∀ b ∈ I, ∀ s < S, iteratedDeriv s q₁ b = 0 := by
      intro b hb
      have hne : b - a ≠ 0 := sub_ne_zero.mpr (fun hba => ha (hba ▸ hb))
      have hpow_diff : Differentiable ℂ (fun z : ℂ => (z - a) ^ S) :=
        (differentiable_id.sub (differentiable_const a)).pow S
      have hvan_b : ∀ s < S, iteratedDeriv s (fun z => (z - a) ^ S * q₁ z) b = 0 := by
        intro s hs
        have heq : (fun z => (z - a) ^ S * q₁ z) = g := funext fun z => (hq₁_eq z).symm
        rw [heq]
        exact hvan b (𝕨                        hb) s hs
      exact iteratedDeriv_mul_eq_zero_of_left_ne_zero hpow_diff hq₁_diff (pow_ne_zero S hne) hvan_b
    obtain ⟨q, hq_diff, hq_eq⟩ := ih hq₁_diff hvan₁
    refine ⟨q, hq_diff, fun z => ?_⟩
    rw [𝓇                  ha, mul_assoc, ← hq_eq z, ← hq₁_eq z]

/- Combinatorial factorial/binomial ratio bound for Hermite interpolation -/

lemma prod_Icc_sub_eq_descFactorial {h l' : ℕ} (hl' : h < l') :
    ∏ u ∈ 𝒳          1 h, (l' - u) = (l' - 1).descFactorial h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hIcc : 𝒳          1 (h + 1) = insert (h + 1) (𝒳          1 h) := by
      ext x; simp only [𝒴             , 𝔅                ]; omega
    rw [hIcc, 𝓇                  (by simp), ih (by omega), 𝕼                     ]
    have hsub : l' - 1 - h = l' - (h + 1) := by omega
    rw [hsub]

lemma prod_Icc_erase_abs_sub_eq {h l : ℕ} (hl1 : 1 ≤ l) (hlh : l ≤ h) :
    (∏ u ∈ (𝒳          1 h).erase l, |(l : ℤ) - (u : ℤ)|) =
      (((l - 1).factorial * (h - l).factorial : ℕ) : ℤ) := by
  have hpart : (𝒳          1 h).erase l = 𝓁          1 l ∪ 𝕀          l h := by
    ext x; simp only [𝖌               , 𝒴             , 𝖋               ,
      𝓀             , 𝔃             ]; omega
  have hdisj : Disjoint (𝓁          1 l) (𝕀          l h) := by
    rw [𝓸                   ]
    intro x h1 h2
    simp only [𝓀             , 𝔃             ] at h1 h2; omega
  rw [hpart, œ                 hdisj, 𝓻           ]
  congr 1
  · have hleft : ∏ u ∈ 𝓁          1 l, |(l : ℤ) - (u : ℤ)| =
        ((∏ u ∈ 𝓁          1 l, (l - u) : ℕ) : ℤ) := by
      rw [𝔁            ]
      apply 𝓒                 rfl
      intro u hu
      have hul : u < l := (𝓀.mp              hu).2
      rw [abs_of_nonneg (by omega : (0 : ℤ) ≤ (l : ℤ) - (u : ℤ)), 𝖝             hul.le]
    rw [hleft]
    congr 1
    clear hpart hdisj hleft hlh
    induction l with
    | zero => omega
    | succ l' ih =>
      rcases 𝖍                  l' with rfl | hl'pos
      · simp
      · have hIco : 𝓁          1 (l' + 1) = insert 1 (𝓁          2 (l' + 1)) := by
          ext x; simp only [𝓀             , 𝔅                ]; omega
        have hbij : ∏ u ∈ 𝓁          2 (l' + 1), (l' + 1 - u) =
            ∏ u ∈ 𝓁          1 l', (l' - u) := by
          refine 𝖐               (fun u _ => u - 1) ?_ ?_ ?_ ?_
          · intro u hu; simp only [𝓀             ] at hu ⊢; omega
          · intro u₁ hu₁ u₂ hu₂ heq; simp only [𝓀             ] at hu₁ hu₂; omega
          · intro b hb; refine ⟨b + 1, ?_, by omega⟩; simp only [𝓀             ] at hb ⊢; omega
          · intro u hu; simp only [𝓀             ] at hu; omega
        rw [hIco, 𝓇                  (by simp), hbij, ih hl'pos]
        have hsub : l' + 1 - 1 = l' := by omega
        rw [hsub]
        cases l' with
        | zero => omega
        | succ m => rw [𝓨                 ]; simp
  · have hright : ∏ u ∈ 𝕀          l h, |(l : ℤ) - (u : ℤ)| =
        ((∏ u ∈ 𝕀          l h, (u - l) : ℕ) : ℤ) := by
      rw [𝔁            ]
      apply 𝓒                 rfl
      intro u hu
      have hlu : l < u := (𝔃.mp              hu).1
      rw [abs_of_nonpos (by omega : (l : ℤ) - (u : ℤ) ≤ 0), neg_sub, 𝖝             hlu.le]
    rw [hright]
    congr 1
    have hbij : ∏ u ∈ 𝕀          l h, (u - l) = ∏ r ∈ 𝒳          1 (h - l), r := by
      refine 𝖐               (fun u _ => u - l) ?_ ?_ ?_ ?_
      · intro u hu; simp only [𝔃             , 𝒴             ] at hu ⊢; omega
      · intro u₁ hu₁ u₂ hu₂ heq; simp only [𝔃             ] at hu₁ hu₂; omega
      · intro b hb; refine ⟨b + l, ?_, by omega⟩; simp only [𝔃             , 𝒴             ] at hb ⊢; omega
      · intro u _; rfl
    rw [hbij]
    set m := h - l
    clear hpart hdisj hright hbij hl1 hlh
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : 𝒳          1 (m + 1) = insert (m + 1) (𝒳          1 m) := by
        ext x; simp only [𝒴             , 𝔅                ]; omega
      rw [hIcc, 𝓇                  (by simp), ih, 𝓨                 ]

lemma factorial_ratio_le {h l l' : ℕ} (hl1 : 1 ≤ l) (hlh : l ≤ h) (hl'lo : h < l')
    (hl'hi : l' ≤ 2 * h) :
    ((l' - 1).descFactorial h : ℝ) / (((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ≤
      (h : ℝ) * (2 : ℝ) ^ (3 * h) := by
  have h1 : (l' - 1).descFactorial h = h.factorial * (l' - 1).choose h := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
  have h2 : h.factorial = h * (h - 1).factorial := by
    cases h with
    | zero => omega
    | succ h' => simp [𝓨                 ]
  have h3 : (h - 1).factorial = (h - 1).choose (l - 1) * ((l - 1).factorial * (h - l).factorial) := by
    have hsub : h - 1 - (l - 1) = h - l := by omega
    have hmul := Nat.choose_mul_factorial_mul_factorial (show l - 1 ≤ h - 1 by omega)
    rw [hsub] at hmul
    rw [← hmul, mul_assoc]
  have hden_pos : (0 : ℝ) < (((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) := by positivity
  have hnum_eq : ((l' - 1).descFactorial h : ℝ) =
      ((h * (h - 1).choose (l - 1) * (l' - 1).choose h : ℕ) : ℝ) *
      (((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) := by
    have hnat : (l' - 1).descFactorial h =
        h * (h - 1).choose (l - 1) * (l' - 1).choose h * ((l - 1).factorial * (h - l).factorial) := by
      rw [h1, h2, h3]; ring
    rw [← 𝓻           , hnat]
  rw [hnum_eq, mul_div_cancel_right₀ _ hden_pos.ne']
  have hc1 : (h - 1).choose (l - 1) ≤ 2 ^ h :=
    le_trans (𝖀                     _ _) (𝓢                    (by norm_num) (by omega))
  have hc2 : (l' - 1).choose h ≤ 2 ^ (2 * h) :=
    le_trans (𝖀                     _ _) (𝓢                    (by norm_num) (by omega))
  have hprod : h * (h - 1).choose (l - 1) * (l' - 1).choose h ≤ h * 2 ^ (3 * h) := by
    calc h * (h - 1).choose (l - 1) * (l' - 1).choose h
        ≤ h * 2 ^ h * 2 ^ (2 * h) :=
          𝔾              (𝓬                   h hc1) hc2
      _ = h * 2 ^ (3 * h) := by rw [mul_assoc, ← pow_add]; congr 2; omega
  exact_mod_cast hprod

/- Main Hermite–Schwarz Extrapolation Theorem (ZERO contour integrals) -/

theorem hermite_schwarz_bound {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {h S l' : ℕ} (hh : 1 ≤ h) (hS : 1 ≤ S) (hl'lo : h < l') (hl'hi : l' ≤ 2 * h)
    {Mf eps : ℝ} (_hMf : 0 ≤ Mf) (heps : 0 ≤ eps)
    (hcircle : ∀ w : ℂ, ‖w‖ = 32 * (h : ℝ) → ‖f w‖ ≤ Mf)
    (hderiv : ∀ l ∈ 𝒳          1 h, ∀ s < S,
      ‖iteratedDeriv s f (l : ℂ) / (s.factorial : ℂ)‖ ≤ eps) :
    ‖f (l' : ℂ)‖ ≤
      ((2 / 31 : ℝ) ^ (h * S)) * Mf +
      4 * (h : ℝ) * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
  classical
  set R : ℝ := 32 * (h : ℝ)
  have hRpos : 0 < R := by positivity
  -- Define nodal polynomials E and E_l in ℂ[X]
  let E : Polynomial ℂ := ∏ u ∈ 𝒳          1 h, (X - C (u : ℂ)) ^ S
  let El : ℕ → Polynomial ℂ := fun l => ∏ u ∈ (𝒳          1 h).erase l, (X - C (u : ℂ)) ^ S
  have hE_split : ∀ l ∈ 𝒳          1 h, E = (X - C (l : ℂ)) ^ S * El l := by
    intro l hl
    dsimp only [E, El]
    exact (𝓴                     (𝒳          1 h) (fun u => (X - C (u : ℂ)) ^ S) hl).symm
  -- Truncated inverse H_l(Y) of E_l(l + Y) mod Y^S
  let Hl : ℕ → Polynomial ℂ := fun l =>
    truncPoly S (∏ u ∈ (𝒳          1 h).erase l, invTrunc S ((l : ℂ) - (u : ℂ)) ^ S)
  -- Taylor polynomial T_l(Y) of f at l
  let Tl : ℕ → Polynomial ℂ := fun l =>
    ∑ s ∈ 𝒢            S, C (iteratedDeriv s f (l : ℂ) / (s.factorial : ℂ)) * X ^ s
  -- Gl(Y) = truncPoly S (Tl l * Hl l)
  let Gl : ℕ → Polynomial ℂ := fun l => truncPoly S (Tl l * Hl l)
  -- Hermite interpolating polynomial Q(X) = ∑_{l=1}^h E_l(X) * G_l(X - l)
  let Q : Polynomial ℂ := ∑ l ∈ 𝒳          1 h, El l * (Gl l).comp (X - C (l : ℂ))
  -- Step 1: Coefficient bounds on Hl, Tl, Gl
  have hHl_bound : ∀ l ∈ 𝒳          1 h,
      normSumHalf (Hl l) ≤
        ((2 : ℝ) ^ ((h - 1) * S)) / ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S) := by
    intro l hl
    have hl1 : 1 ≤ l := (𝒴.mp              hl).1
    have hlh : l ≤ h := (𝒴.mp              hl).2
    refine le_trans (normSumHalf_truncPoly_le S _) ?_
    refine le_trans (normSumHalf_prod_le _ _) ?_
    calc ∏ u ∈ (𝒳          1 h).erase l, normSumHalf (invTrunc S ((l : ℂ) - (u : ℂ)) ^ S)
        ≤ ∏ u ∈ (𝒳          1 h).erase l, (2 / ‖(l : ℂ) - (u : ℂ)‖) ^ S := by
          apply 𝓐                   (fun _ _ => normSumHalf_nonneg _)
          intro u hu
          have hne : u ≠ l := 𝓦                      hu
          have hge1 : (1 : ℝ) ≤ ‖(l : ℂ) - (u : ℂ)‖ := by
            have hcast : ((l : ℂ) - (u : ℂ)) = (((l : ℤ) - (u : ℤ) : ℤ) : ℂ) := by push_cast; ring
            rw [hcast, 𝔓                   ]
            have h1 : (1 : ℤ) ≤ |(l : ℤ) - (u : ℤ)| := by
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · rw [abs_of_pos (by omega : (0 : ℤ) < (l : ℤ) - (u : ℤ))]; omega
              · rw [abs_of_neg (by omega : (l : ℤ) - (u : ℤ) < 0)]; omega
            exact_mod_cast h1
          exact le_trans (normSumHalf_pow_le _ S)
            (pow_le_pow_left₀ (normSumHalf_nonneg _) (normSumHalf_invTrunc_le hge1) S)
      _ = ((2 : ℝ) ^ ((h - 1) * S)) / ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S) := by
          simp only [div_pow, ŗ                      ]
          rw [𝕊                , Finset.card_erase_of_mem hl, 𝔵           ,
            show h + 1 - 1 = h by omega, ← pow_mul, mul_comm S (h - 1)]
          congr 1
          rw [𝕖              ]
          congr 1
          have hprod := prod_Icc_erase_abs_sub_eq hl1 hlh
          have hcast : ∏ u ∈ (𝒳          1 h).erase l, ‖(l : ℂ) - (u : ℂ)‖ =
              ((∏ u ∈ (𝒳          1 h).erase l, |(l : ℤ) - (u : ℤ)| : ℤ) : ℝ) := by
            rw [𝖞            ]
            apply 𝓒                 rfl
            intro u _
            have hc : ((l : ℂ) - (u : ℂ)) = (((l : ℤ) - (u : ℤ) : ℤ) : ℂ) := by push_cast; ring
            rw [hc, 𝔓                   , 𝕓           ]
          rw [hcast, hprod, 𝓠               ]
  have hTl_bound : ∀ l ∈ 𝒳          1 h, normSumHalf (Tl l) ≤ 2 * eps := by
    intro l hl
    have hcoeff : ∀ m, (Tl l).coeff m =
        if m < S then iteratedDeriv m f (l : ℂ) / (m.factorial : ℂ) else 0 := by
      intro m
      dsimp only [Tl]
      rw [𝓖                         ]
      simp only [𝓭                           ]
      by_cases hm : m < S
      · rw [if_pos hm, 𝓍                    m]
        · simp
        · intro b _ hne; exact if_neg (Ne.symm hne)
        · intro hnot; exact False.elim (hnot (𝒬.mpr                hm))
      · rw [if_neg hm]
        apply 𝓮                 
        intro b hb
        have hlt : b < S := 𝒬.mp                hb
        exact if_neg (by omega)
    have hdeg : (Tl l).natDegree ≤ S := by
      rw [𝓘                                        ]
      intro m hm; rw [hcoeff m, if_neg (by omega)]
    rw [normSumHalf_eq_sum_of_natDegree_le hdeg]
    calc ∑ m ∈ 𝒢            (S + 1), ‖(Tl l).coeff m‖ * (1 / 2 : ℝ) ^ m
        ≤ ∑ m ∈ 𝒢            (S + 1), eps * (1 / 2 : ℝ) ^ m := by
          apply 𝒽                
          intro m _
          rw [hcoeff m]
          split_ifs with hm
          · exact mul_le_mul_of_nonneg_right (hderiv l hl m hm) (by positivity)
          · rw [norm_zero, zero_mul]; positivity
      _ = eps * ∑ m ∈ 𝒢            (S + 1), (1 / 2 : ℝ) ^ m := by rw [← 𝒿             ]
      _ ≤ eps * 2 := by
          apply mul_le_mul_of_nonneg_left _ heps
          rw [geom_sum_eq (by norm_num)]
          have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (S + 1) := by positivity
          have hrew : ((1 / 2 : ℝ) ^ (S + 1) - 1) / ((1 / 2 : ℝ) - 1) =
              2 * (1 - (1 / 2 : ℝ) ^ (S + 1)) := by ring
          rw [hrew]; linarith
      _ = 2 * eps := by ring
  have hGl_coeff : ∀ l ∈ 𝒳          1 h, ∀ k < S,
      ‖(Gl l).coeff k‖ ≤
        ((2 : ℝ) ^ (h * S + 1)) * eps / ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S) := by
    intro l hl k hk
    have hnh : normSumHalf (Gl l) ≤
        2 * eps * (((2 : ℝ) ^ ((h - 1) * S)) /
          ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S)) := by
      refine le_trans (normSumHalf_truncPoly_le S _) ?_
      refine le_trans (normSumHalf_mul_le _ _) ?_
      exact mul_le_mul (hTl_bound l hl) (hHl_bound l hl) (normSumHalf_nonneg _) (by positivity)
    refine le_trans (norm_coeff_le_two_pow_mul_normSumHalf (Gl l) k) ?_
    have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ S :=
      pow_le_pow_right₀ (by norm_num) (le_of_lt hk)
    calc (2 : ℝ) ^ k * normSumHalf (Gl l)
        ≤ (2 : ℝ) ^ S * (2 * eps * (((2 : ℝ) ^ ((h - 1) * S)) /
            ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S))) :=
          mul_le_mul h2k hnh (normSumHalf_nonneg _) (by positivity)
      _ = ((2 : ℝ) ^ (h * S + 1)) * eps / ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S) := by
          have hexp : S + 1 + (h - 1) * S = h * S + 1 := by
            have : (h - 1) * S + S = h * S := by
              cases h with
              | zero => omega
              | succ h' => simp [ă          ]
            omega
          have hpow : (2 : ℝ) ^ S * 2 * (2 : ℝ) ^ ((h - 1) * S) = (2 : ℝ) ^ (h * S + 1) := by
            rw [← hexp, pow_add, pow_add, pow_one]
          calc (2 : ℝ) ^ S * (2 * eps * ((2 : ℝ) ^ ((h - 1) * S) /
                ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S)))
              = ((2 : ℝ) ^ S * 2 * (2 : ℝ) ^ ((h - 1) * S)) * eps /
                  ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S) := by ring
            _ = (2 : ℝ) ^ (h * S + 1) * eps /
                  ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S) := by rw [hpow]
  -- Step 2: Exact vanishing of f - Q to order S at every l ∈ Icc 1 h
  have hQ_van : ∀ l ∈ 𝒳          1 h, ∀ s < S,
      iteratedDeriv s (fun z => f z - Q.eval z) (l : ℂ) = 0 := by
    intro l hl s hs
    have hQdiff : Differentiable ℂ (fun z : ℂ => Q.eval z) :=
      fun z => (hasDerivAt_eval_poly Q z).differentiableAt
    have hsub_deriv : iteratedDeriv s (fun z => f z - Q.eval z) (l : ℂ) =
        iteratedDeriv s f (l : ℂ) - iteratedDeriv s (fun z => Q.eval z) (l : ℂ) := by
      have h1 : ContDiffAt ℂ (s : ℕ) f (l : ℂ) := hf.contDiff.contDiffAt
      have h2 : ContDiffAt ℂ (s : ℕ) (fun z : ℂ => Q.eval z) (l : ℂ) := hQdiff.contDiff.contDiffAt
      exact iteratedDeriv_fun_sub h1 h2
    rw [hsub_deriv, sub_eq_zero, iteratedDeriv_eval_poly_eq_factorial_mul_taylor_coeff]
    -- Compute (taylor (l : ℂ) Q).coeff s
    have htaylor_Q : (𝔚                 (l : ℂ) Q).coeff s =
        iteratedDeriv s f (l : ℂ) / (s.factorial : ℂ) := by
      rw [𝓪                      ]
      dsimp only [Q]
      rw [Ĉ                  , 𝓖                         ]
      rw [𝓍                    l]
      · rw [𝓡                  , Ĩ                    ]
        have hcompX : (X - C (l : ℂ)).comp (X + C (l : ℂ)) = X := by
          simp [𝔒                  , 𝓲                ]
        rw [hcompX, ĩ                ]
        -- (El l).comp (X + C l) * Gl l has same s-th coeff as Tl l!
        have hEl_Hl : ∀ m < S,
            (((El l).comp (X + C (l : ℂ))) * Hl l).coeff m = (1 : Polynomial ℂ).coeff m := by
          intro m hm
          have h1 : (((El l).comp (X + C (l : ℂ))) * Hl l).coeff m =
              (((El l).comp (X + C (l : ℂ))) *
                (∏ u ∈ (𝒳          1 h).erase l, invTrunc S ((l : ℂ) - (u : ℂ)) ^ S)).coeff m := by
            apply coeff_mul_eq_of_coeff_eq_lt _ hm
            intro k hk; exact (coeff_truncPoly S _ k).trans (if_pos hk)
          rw [h1]
          dsimp only [El]
          rw [𝔨                   , ← 𝓫                      ]
          apply coeff_prod_eq_one_of_coeff_eq_one _ S _ _ m hm
          intro u hu k hk
          rw [𝔯                  , ← mul_pow]
          apply coeff_pow_eq_one_of_coeff_eq_one _ S k hk
          intro j hj
          have hlin : (X - C (u : ℂ)).comp (X + C (l : ℂ)) = C ((l : ℂ) - (u : ℂ)) + X := by
            simp [𝔒                  , 𝓲                ]; ring
          rw [hlin]
          have hne : (l : ℂ) - (u : ℂ) ≠ 0 := by
            have hu_ne : u ≠ l := 𝓦                      hu
            exact sub_ne_zero.mpr (by exact_mod_cast hu_ne.symm)
          exact mul_invTrunc_coeff hne hj
        have hstep1 : (((El l).comp (X + C (l : ℂ))) * Gl l).coeff s =
            (((El l).comp (X + C (l : ℂ))) * (Tl l * Hl l)).coeff s := by
          apply coeff_mul_eq_of_coeff_eq_lt _ hs
          intro k hk; exact (coeff_truncPoly S _ k).trans (if_pos hk)
        rw [hstep1]
        have hrearr : ((El l).comp (X + C (l : ℂ))) * (Tl l * Hl l) =
            Tl l * (((El l).comp (X + C (l : ℂ))) * Hl l) := by ring
        rw [hrearr]
        calc (Tl l * (((El l).comp (X + C (l : ℂ))) * Hl l)).coeff s
            = (Tl l * 1).coeff s := coeff_mul_eq_of_coeff_eq_lt hEl_Hl hs
          _ = (Tl l).coeff s := by rw [mul_one]
          _ = iteratedDeriv s f (l : ℂ) / (s.factorial : ℂ) := by
              dsimp only [Tl]
              rw [𝓖                         ]
              simp only [𝓭                           ]
              rw [𝓍                    s]
              · simp
              · intro b _ hne; exact if_neg (Ne.symm hne)
              · intro hnot; exact False.elim (hnot (𝒬.mpr                hs))
      · intro u hu hul
        -- El u contains factor (X - C l)^S, so (El u).comp (X + C l) is divisible by X^S
        have hl_mem : l ∈ (𝒳          1 h).erase u := 𝖌.mpr                ⟨hul.symm, hl⟩
        have hEl_u : El u = (X - C (l : ℂ)) ^ S *
            ∏ v ∈ ((𝒳          1 h).erase u).erase l, (X - C (v : ℂ)) ^ S :=
          (𝓴                     ((𝒳          1 h).erase u)
            (fun v : ℕ => (X - C (v : ℂ)) ^ S) hl_mem).symm
        rw [hEl_u, 𝓡                  , 𝓡                  , 𝔯                  ]
        have hsub : (X - C (l : ℂ)).comp (X + C (l : ℂ)) = X := by
          simp [𝔒                  , 𝓲                ]
        rw [hsub, mul_assoc, ı                          ]
        exact if_neg (by omega)
      · intro hnot; exact False.elim (hnot hl)
    rw [htaylor_Q]
    have hfac_ne : (s.factorial : ℂ) ≠ 0 := by exact_mod_cast 𝓵                     s
    field_simp [hfac_ne]
  -- Step 3: Entire factorization (f - Q) = E * q
  have hdiff_sub : Differentiable ℂ (fun z => f z - Q.eval z) :=
    hf.sub (fun z => (hasDerivAt_eval_poly Q z).differentiableAt)
  let I : Finset ℂ := (𝒳          1 h).image (fun u : ℕ => (u : ℂ))
  have hE_eq_prod : ∀ z : ℂ, E.eval z = ∏ a ∈ I, (z - a) ^ S := by
    intro z
    dsimp only [E, I]
    rw [𝔉                   , Ŗ                 (fun x _ y _ hxy => 𝖎                  hxy)]
    simp [𝓗                  , 𝓎                  ]
  have hvan_I : ∀ a ∈ I, ∀ s < S, iteratedDeriv s (fun z => f z - Q.eval z) a = 0 := by
    intro a ha s hs
    obtain ⟨l, hl, rfl⟩ := ś.mp                ha
    exact hQ_van l hl s hs
  obtain ⟨q, hq_diff, hq_eq⟩ := exists_entire_mul_prod_pow_eq I S hdiff_sub hvan_I
  have hq_E : ∀ z, f z - Q.eval z = E.eval z * q z := fun z => by
    rw [hE_eq_prod z]; exact hq_eq z
  -- Step 4: Bounds on E(l'), E(w), Q(l'), Q(w)/E(w)
  have hEl'_norm : ‖E.eval (l' : ℂ)‖ = (((l' - 1).descFactorial h : ℕ) : ℝ) ^ S := by
    dsimp only [E]
    rw [𝔉                   , norm_prod]
    have h1 : ∏ u ∈ 𝒳          1 h, ‖((X - C (u : ℂ)) ^ S).eval (l' : ℂ)‖ =
        (∏ u ∈ 𝒳          1 h, ((l' - u : ℕ) : ℝ)) ^ S := by
      rw [← 𝕖              ]
      apply 𝓒                 rfl
      intro u hu
      have hul' : u ≤ l' := le_trans (𝒴.mp              hu).2 (le_of_lt hl'lo)
      simp only [𝓗                  , 𝓎                  , 𝓏                , 𝓉                ,
        norm_pow]
      congr 1
      rw [← 𝔢            hul', 𝒻                   ]
    rw [h1, ← 𝔁            , prod_Icc_sub_eq_descFactorial hl'lo]
  have hEl'_upper : ‖E.eval (l' : ℂ)‖ ≤ (2 * (h : ℝ)) ^ (h * S) := by
    dsimp only [E]
    rw [𝔉                   , norm_prod]
    calc ∏ u ∈ 𝒳          1 h, ‖((X - C (u : ℂ)) ^ S).eval (l' : ℂ)‖
        ≤ ∏ _u ∈ 𝒳          1 h, (2 * (h : ℝ)) ^ S := by
          apply 𝓐                   (fun _ _ => norm_nonneg _)
          intro u hu
          have hu1 : 1 ≤ u := (𝒴.mp              hu).1
          have hul' : u ≤ l' := le_trans (𝒴.mp              hu).2 (le_of_lt hl'lo)
          simp only [𝓗                  , 𝓎                  , 𝓏                , 𝓉                ,
            norm_pow]
          apply pow_le_pow_left₀ (norm_nonneg _)
          rw [← 𝔢            hul', 𝒻                   ]
          have hle : l' - u ≤ 2 * h := by omega
          exact_mod_cast hle
      _ = (2 * (h : ℝ)) ^ (h * S) := by
          rw [𝕊                , 𝔵           , show h + 1 - 1 = h by omega, ← pow_mul, mul_comm S h]
  have hEw_lower : ∀ w : ℂ, ‖w‖ = R → (31 * (h : ℝ)) ^ (h * S) ≤ ‖E.eval w‖ := by
    intro w hw
    dsimp only [E]
    rw [𝔉                   , norm_prod]
    have hconst : (31 * (h : ℝ)) ^ (h * S) = ∏ _u ∈ 𝒳          1 h, (31 * (h : ℝ)) ^ S := by
      rw [𝕊                , 𝔵           , show h + 1 - 1 = h by omega, ← pow_mul, mul_comm h S]
    rw [hconst]
    apply 𝓐                   (fun _ _ => by positivity)
    intro u hu
    have huh : u ≤ h := (𝒴.mp              hu).2
    simp only [𝓗                  , 𝓎                  , 𝓏                , 𝓉                ,
      norm_pow]
    apply pow_le_pow_left₀ (by positivity)
    have hrev := norm_sub_norm_le w (u : ℂ)
    rw [hw, 𝒻                   ] at hrev
    have huR : (u : ℝ) ≤ (h : ℝ) := by exact_mod_cast huh
    dsimp only [R] at hrev
    linarith
  have hQ_eval_l' : ‖Q.eval (l' : ℂ)‖ ≤
      2 * (h : ℝ) * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
    dsimp only [Q]
    rw [𝓛                        ]
    refine le_trans (norm_sum_le _ _) ?_
    calc ∑ l ∈ 𝒳          1 h, ‖(El l * (Gl l).comp (X - C (l : ℂ))).eval (l' : ℂ)‖
        ≤ ∑ _l ∈ 𝒳          1 h,
            2 * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
          apply 𝒽                
          intro l hl
          have hl1 : 1 ≤ l := (𝒴.mp              hl).1
          have hlh : l ≤ h := (𝒴.mp              hl).2
          rw [𝓈                  , 𝔩                   , 𝓎                  ,
            𝓏                , 𝓉                , norm_mul]
          -- ‖(El l).eval l'‖ ≤ ‖E.eval l'‖ because |l' - l| ≥ 1
          have hEl_le : ‖(El l).eval (l' : ℂ)‖ ≤ ‖E.eval (l' : ℂ)‖ := by
            rw [hE_split l hl, 𝓈                  , norm_mul]
            have hge1 : (1 : ℝ) ≤ ‖((X - C (l : ℂ)) ^ S).eval (l' : ℂ)‖ := by
              simp only [𝓗                  , 𝓎                  , 𝓏                ,
                𝓉                , norm_pow]
              apply one_le_pow₀
              rw [← 𝔢            (le_of_lt (lt_of_le_of_lt hlh hl'lo)), 𝒻                   ]
              have : 1 ≤ l' - l := by omega
              exact_mod_cast this
            have h1mul := mul_le_mul_of_nonneg_right hge1 (norm_nonneg ((El l).eval (l' : ℂ)))
            rwa [one_mul] at h1mul
          -- Bound ‖(Gl l).eval (l' - l)‖
          have hGl_val : ‖(Gl l).eval ((l' : ℂ) - (l : ℂ))‖ ≤
              (S : ℝ) * ((2 * (h : ℝ)) ^ S) *
              (((2 : ℝ) ^ (h * S + 1)) * eps /
                ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S)) := by
            dsimp only [Gl, truncPoly]
            rw [𝓛                        ]
            refine le_trans (norm_sum_le _ _) ?_
            calc ∑ k ∈ 𝒢            S, ‖(C ((Tl l * Hl l).coeff k) * X ^ k).eval ((l' : ℂ) - (l : ℂ))‖
                ≤ ∑ _k ∈ 𝒢            S, ((2 * (h : ℝ)) ^ S) *
                    (((2 : ℝ) ^ (h * S + 1)) * eps /
                      ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S)) := by
                  apply 𝒽                
                  intro k hk
                  have hkS : k < S := 𝒬.mp                hk
                  rw [𝓈                  , 𝓉                , 𝓗                  ,
                    𝓏                , norm_mul, norm_pow]
                  have hc : ‖(Tl l * Hl l).coeff k‖ ≤
                      ((2 : ℝ) ^ (h * S + 1)) * eps /
                        ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S) := by
                    have heq : (Tl l * Hl l).coeff k = (Gl l).coeff k := by
                      rw [coeff_truncPoly, if_pos hkS]
                    rw [heq]; exact hGl_coeff l hl k hkS
                  have hpow : ‖(l' : ℂ) - (l : ℂ)‖ ^ k ≤ (2 * (h : ℝ)) ^ S := by
                    have hnorm : ‖(l' : ℂ) - (l : ℂ)‖ ≤ 2 * (h : ℝ) := by
                      rw [← 𝔢            (le_of_lt (lt_of_le_of_lt hlh hl'lo)), 𝒻                   ]
                      have : l' - l ≤ 2 * h := by omega
                      exact_mod_cast this
                    have h2h1 : (1 : ℝ) ≤ 2 * (h : ℝ) := by
                      have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
                      linarith
                    exact le_trans (pow_le_pow_left₀ (norm_nonneg _) hnorm k)
                      (pow_le_pow_right₀ h2h1 (le_of_lt hkS))
                  rw [mul_comm]
                  exact mul_le_mul hpow hc (norm_nonneg _) (by positivity)
              _ = (S : ℝ) * ((2 * (h : ℝ)) ^ S) *
                    (((2 : ℝ) ^ (h * S + 1)) * eps /
                      ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S)) := by
                  simp [𝓔               , nsmul_eq_mul, mul_assoc]
          calc ‖(El l).eval (l' : ℂ)‖ * ‖(Gl l).eval ((l' : ℂ) - (l : ℂ))‖
              ≤ ‖E.eval (l' : ℂ)‖ * ((S : ℝ) * ((2 * (h : ℝ)) ^ S) *
                  (((2 : ℝ) ^ (h * S + 1)) * eps /
                    ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S))) :=
                mul_le_mul hEl_le hGl_val (norm_nonneg _) (norm_nonneg _)
            _ = (S : ℝ) * ((2 * (h : ℝ)) ^ S) * ((2 : ℝ) ^ (h * S + 1)) *
                  (((l' - 1).descFactorial h : ℝ) /
                    (((l - 1).factorial * (h - l).factorial : ℕ) : ℝ)) ^ S * eps := by
                rw [hEl'_norm, div_pow]; ring
            _ ≤ (S : ℝ) * ((2 * (h : ℝ)) ^ S) * ((2 : ℝ) ^ (h * S + 1)) *
                  ((h : ℝ) * (2 : ℝ) ^ (3 * h)) ^ S * eps := by
                have hrat := factorial_ratio_le hl1 hlh hl'lo hl'hi
                have hpow := pow_le_pow_left₀ (by positivity) hrat S
                gcongr
            _ = 2 * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
                have hsplit : ((h : ℝ) * (2 : ℝ) ^ (3 * h)) ^ S =
                    (h : ℝ) ^ S * (2 : ℝ) ^ (3 * h * S) := by rw [mul_pow, ← pow_mul]
                have h16 : (2 : ℝ) ^ (h * S) * (2 : ℝ) ^ (3 * h * S) = (16 : ℝ) ^ (h * S) := by
                  rw [← pow_add, show h * S + 3 * h * S = 4 * (h * S) by ring, pow_mul]
                  norm_num
                have h2h : (2 * (h : ℝ)) ^ S * (h : ℝ) ^ S = (2 * (h : ℝ) ^ 2) ^ S := by
                  rw [← mul_pow]; congr 1; ring
                rw [hsplit, pow_succ]
                calc (S : ℝ) * (2 * (h : ℝ)) ^ S * ((2 : ℝ) ^ (h * S) * 2) *
                      ((h : ℝ) ^ S * (2 : ℝ) ^ (3 * h * S)) * eps
                    = 2 * (S : ℝ) * ((2 * (h : ℝ)) ^ S * (h : ℝ) ^ S) *
                        ((2 : ℝ) ^ (h * S) * (2 : ℝ) ^ (3 * h * S)) * eps := by ring
                  _ = 2 * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
                        rw [h2h, h16]
      _ = 2 * (h : ℝ) * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
          rw [𝓔               , 𝔵           , show h + 1 - 1 = h by omega, nsmul_eq_mul]; ring
  -- Step 5: Bound ‖E(l')‖ * ‖q(w)‖ on the circle ‖w‖ = R
  have hq_circle : ∀ w : ℂ, ‖w‖ = R →
      ‖E.eval (l' : ℂ)‖ * ‖q w‖ ≤
        ((2 / 31 : ℝ) ^ (h * S)) * Mf +
        2 * (h : ℝ) * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
    intro w hw
    have hEw_pos : 0 < ‖E.eval w‖ := lt_of_lt_of_le (by positivity) (hEw_lower w hw)
    have hEw_ne : E.eval w ≠ 0 := norm_pos_iff.mp hEw_pos
    have hqw : q w = f w / E.eval w - Q.eval w / E.eval w := by
      have h := hq_E w
      rw [← sub_div]
      exact eq_div_of_mul_eq hEw_ne (by rw [mul_comm]; exact h.symm)
    rw [hqw]
    have htri : ‖f w / E.eval w - Q.eval w / E.eval w‖ ≤
        ‖f w‖ / ‖E.eval w‖ + ‖Q.eval w / E.eval w‖ := by
      calc ‖f w / E.eval w - Q.eval w / E.eval w‖
          ≤ ‖f w / E.eval w‖ + ‖Q.eval w / E.eval w‖ := norm_sub_le _ _
        _ = ‖f w‖ / ‖E.eval w‖ + ‖Q.eval w / E.eval w‖ := by rw [norm_div]
    have hterm1 : ‖E.eval (l' : ℂ)‖ * (‖f w‖ / ‖E.eval w‖) ≤ ((2 / 31 : ℝ) ^ (h * S)) * Mf := by
      have hrat : ‖E.eval (l' : ℂ)‖ / ‖E.eval w‖ ≤ (2 / 31 : ℝ) ^ (h * S) := by
        rw [div_le_iff₀ hEw_pos]
        calc ‖E.eval (l' : ℂ)‖
            ≤ (2 * (h : ℝ)) ^ (h * S) := hEl'_upper
          _ = (2 / 31 : ℝ) ^ (h * S) * (31 * (h : ℝ)) ^ (h * S) := by
              rw [← mul_pow]; congr 1; ring
          _ ≤ (2 / 31 : ℝ) ^ (h * S) * ‖E.eval w‖ :=
              mul_le_mul_of_nonneg_left (hEw_lower w hw) (by positivity)
      calc ‖E.eval (l' : ℂ)‖ * (‖f w‖ / ‖E.eval w‖)
          = (‖E.eval (l' : ℂ)‖ / ‖E.eval w‖) * ‖f w‖ := by ring
        _ ≤ ((2 / 31 : ℝ) ^ (h * S)) * Mf :=
            mul_le_mul hrat (hcircle w hw) (norm_nonneg _) (by positivity)
    have hterm2 : ‖E.eval (l' : ℂ)‖ * ‖Q.eval w / E.eval w‖ ≤
        2 * (h : ℝ) * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
      have hQdiv : Q.eval w / E.eval w =
          ∑ l ∈ 𝒳          1 h, (Gl l).eval (w - (l : ℂ)) / (w - (l : ℂ)) ^ S := by
        dsimp only [Q]
        rw [𝓛                        , 𝔶             ]
        apply 𝒩                rfl
        intro l hl
        rw [𝓈                  , 𝔩                   , 𝓎                  ,
          𝓏                , 𝓉                , hE_split l hl, 𝓈                  ]
        have hEl_ne : (El l).eval w ≠ 0 := by
          intro h0; rw [hE_split l hl, 𝓈                  , h0, mul_zero] at hEw_ne; exact hEw_ne rfl
        simp only [𝓗                  , 𝓎                  , 𝓏                , 𝓉                ]
        rw [mul_comm ((El l).eval w), mul_div_mul_right _ _ hEl_ne]
      rw [hQdiv]
      refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)) ?_
      rw [𝒿             ]
      calc ∑ l ∈ 𝒳          1 h, ‖E.eval (l' : ℂ)‖ * ‖(Gl l).eval (w - (l : ℂ)) / (w - (l : ℂ)) ^ S‖
          ≤ ∑ _l ∈ 𝒳          1 h,
              2 * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
            apply 𝒽                
            intro l hl
            have hl1 : 1 ≤ l := (𝒴.mp              hl).1
            have hlh : l ≤ h := (𝒴.mp              hl).2
            have hwl : (1 : ℝ) ≤ ‖w - (l : ℂ)‖ := by
              have hrev := norm_sub_norm_le w (l : ℂ)
              rw [hw, 𝒻                   ] at hrev
              have hlR : (l : ℝ) ≤ (h : ℝ) := by exact_mod_cast hlh
              have hh1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
              dsimp only [R] at hrev; linarith
            have hGl_div : ‖(Gl l).eval (w - (l : ℂ)) / (w - (l : ℂ)) ^ S‖ ≤
                (S : ℝ) * (((2 : ℝ) ^ (h * S + 1)) * eps /
                  ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S)) := by
              rw [norm_div, norm_pow, div_le_iff₀ (pow_pos (lt_of_lt_of_le zero_lt_one hwl) S)]
              dsimp only [Gl, truncPoly]
              rw [𝓛                        ]
              refine le_trans (norm_sum_le _ _) ?_
              calc ∑ k ∈ 𝒢            S, ‖(C ((Tl l * Hl l).coeff k) * X ^ k).eval (w - (l : ℂ))‖
                  ≤ ∑ _k ∈ 𝒢            S,
                      (((2 : ℝ) ^ (h * S + 1)) * eps /
                        ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S)) *
                      ‖w - (l : ℂ)‖ ^ S := by
                    apply 𝒽                
                    intro k hk
                    have hkS : k < S := 𝒬.mp                hk
                    rw [𝓈                  , 𝓉                , 𝓗                  ,
                      𝓏                , norm_mul, norm_pow]
                    have hc : ‖(Tl l * Hl l).coeff k‖ ≤
                        ((2 : ℝ) ^ (h * S + 1)) * eps /
                          ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S) := by
                      have heq : (Tl l * Hl l).coeff k = (Gl l).coeff k := by
                        rw [coeff_truncPoly, if_pos hkS]
                      rw [heq]; exact hGl_coeff l hl k hkS
                    exact mul_le_mul hc (pow_le_pow_right₀ hwl (le_of_lt hkS))
                      (pow_nonneg (norm_nonneg _) k) (by positivity)
                _ = (S : ℝ) * (((2 : ℝ) ^ (h * S + 1)) * eps /
                      ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S)) *
                    ‖w - (l : ℂ)‖ ^ S := by
                    simp [𝓔               , nsmul_eq_mul, mul_assoc]
            have h2hS : (1 : ℝ) ≤ (2 * (h : ℝ)) ^ S := by
              apply one_le_pow₀
              have : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
              linarith
            calc ‖E.eval (l' : ℂ)‖ * ‖(Gl l).eval (w - (l : ℂ)) / (w - (l : ℂ)) ^ S‖
                ≤ ‖E.eval (l' : ℂ)‖ * ((S : ℝ) * (((2 : ℝ) ^ (h * S + 1)) * eps /
                    ((((l - 1).factorial * (h - l).factorial : ℕ) : ℝ) ^ S))) :=
                  mul_le_mul_of_nonneg_left hGl_div (norm_nonneg _)
              _ = (S : ℝ) * ((2 : ℝ) ^ (h * S + 1)) *
                    (((l' - 1).descFactorial h : ℝ) /
                      (((l - 1).factorial * (h - l).factorial : ℕ) : ℝ)) ^ S * eps := by
                  rw [hEl'_norm, div_pow]; ring
              _ ≤ (S : ℝ) * ((2 : ℝ) ^ (h * S + 1)) *
                    ((h : ℝ) * (2 : ℝ) ^ (3 * h)) ^ S * eps := by
                  have hrat := factorial_ratio_le hl1 hlh hl'lo hl'hi
                  have hpow := pow_le_pow_left₀ (by positivity) hrat S
                  gcongr
              _ ≤ (S : ℝ) * ((2 * (h : ℝ)) ^ S) * ((2 : ℝ) ^ (h * S + 1)) *
                    ((h : ℝ) * (2 : ℝ) ^ (3 * h)) ^ S * eps := by
                  have hnn : 0 ≤ (S : ℝ) * ((2 : ℝ) ^ (h * S + 1)) *
                      ((h : ℝ) * (2 : ℝ) ^ (3 * h)) ^ S * eps := by positivity
                  calc (S : ℝ) * ((2 : ℝ) ^ (h * S + 1)) * ((h : ℝ) * (2 : ℝ) ^ (3 * h)) ^ S * eps
                      = 1 * ((S : ℝ) * ((2 : ℝ) ^ (h * S + 1)) *
                          ((h : ℝ) * (2 : ℝ) ^ (3 * h)) ^ S * eps) := (one_mul _).symm
                    _ ≤ (2 * (h : ℝ)) ^ S * ((S : ℝ) * ((2 : ℝ) ^ (h * S + 1)) *
                          ((h : ℝ) * (2 : ℝ) ^ (3 * h)) ^ S * eps) :=
                        mul_le_mul_of_nonneg_right h2hS hnn
                    _ = _ := by ring
              _ = 2 * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
                  have hsplit : ((h : ℝ) * (2 : ℝ) ^ (3 * h)) ^ S =
                      (h : ℝ) ^ S * (2 : ℝ) ^ (3 * h * S) := by rw [mul_pow, ← pow_mul]
                  have h16 : (2 : ℝ) ^ (h * S) * (2 : ℝ) ^ (3 * h * S) = (16 : ℝ) ^ (h * S) := by
                    rw [← pow_add, show h * S + 3 * h * S = 4 * (h * S) by ring, pow_mul]
                    norm_num
                  have h2h : (2 * (h : ℝ)) ^ S * (h : ℝ) ^ S = (2 * (h : ℝ) ^ 2) ^ S := by
                    rw [← mul_pow]; congr 1; ring
                  rw [hsplit, pow_succ]
                  calc (S : ℝ) * (2 * (h : ℝ)) ^ S * ((2 : ℝ) ^ (h * S) * 2) *
                        ((h : ℝ) ^ S * (2 : ℝ) ^ (3 * h * S)) * eps
                      = 2 * (S : ℝ) * ((2 * (h : ℝ)) ^ S * (h : ℝ) ^ S) *
                          ((2 : ℝ) ^ (h * S) * (2 : ℝ) ^ (3 * h * S)) * eps := by ring
                    _ = 2 * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
                          rw [h2h, h16]
        _ = 2 * (h : ℝ) * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
            rw [𝓔               , 𝔵           , show h + 1 - 1 = h by omega, nsmul_eq_mul]; ring
    calc ‖E.eval (l' : ℂ)‖ * ‖f w / E.eval w - Q.eval w / E.eval w‖
        ≤ ‖E.eval (l' : ℂ)‖ * (‖f w‖ / ‖E.eval w‖ + ‖Q.eval w / E.eval w‖) :=
          mul_le_mul_of_nonneg_left htri (norm_nonneg _)
      _ = ‖E.eval (l' : ℂ)‖ * (‖f w‖ / ‖E.eval w‖) + ‖E.eval (l' : ℂ)‖ * ‖Q.eval w / E.eval w‖ :=
          mul_add _ _ _
      _ ≤ _ := add_le_add hterm1 hterm2
  -- Step 6: Apply Maximum Modulus Principle to `fun w => E.eval l' * q w` on `Metric.ball 0 R`
  set Bnd : ℝ := ((2 / 31 : ℝ) ^ (h * S)) * Mf +
      2 * (h : ℝ) * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps
  have hmax : ‖E.eval (l' : ℂ) * q (l' : ℂ)‖ ≤ Bnd := by
    have hdiff_mul : DiffContOnCl ℂ (fun w => E.eval (l' : ℂ) * q w) (Metric.ball (0 : ℂ) R) :=
      ((differentiable_const _).mul hq_diff).diffContOnCl
    have hfront : ∀ w ∈ frontier (Metric.ball (0 : ℂ) R), ‖E.eval (l' : ℂ) * q w‖ ≤ Bnd := by
      intro w hw
      rw [frontier_ball (0 : ℂ) hRpos.ne', Metric.mem_sphere, dist_zero_right] at hw
      rw [norm_mul]
      exact hq_circle w hw
    have hmem : (l' : ℂ) ∈ closure (Metric.ball (0 : ℂ) R) := by
      rw [closure_ball (0 : ℂ) hRpos.ne', Metric.mem_closedBall, dist_zero_right,
        𝒻                   ]
      have : (l' : ℝ) ≤ 2 * (h : ℝ) := by exact_mod_cast hl'hi
      dsimp only [R]; linarith
    exact ń                                              Metric.isBounded_ball hdiff_mul hfront hmem
  have hfl' : f (l' : ℂ) = Q.eval (l' : ℂ) + E.eval (l' : ℂ) * q (l' : ℂ) := by
    have h := hq_E (l' : ℂ); linear_combination h
  rw [hfl']
  calc ‖Q.eval (l' : ℂ) + E.eval (l' : ℂ) * q (l' : ℂ)‖
      ≤ ‖Q.eval (l' : ℂ)‖ + ‖E.eval (l' : ℂ) * q (l' : ℂ)‖ := norm_add_le _ _
    _ ≤ 2 * (h : ℝ) * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps + Bnd :=
        add_le_add hQ_eval_l' hmax
    _ = ((2 / 31 : ℝ) ^ (h * S)) * Mf +
        4 * (h : ℝ) * (S : ℝ) * ((2 * (h : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (h * S)) * eps := by
        dsimp only [Bnd]; ring

/- Section 5: Purely Discrete Shift-Operator Nonvanishing -/

def shiftAction (P : Polynomial ℚ) (u : ℕ → ℚ) (s : ℕ) : ℚ :=
  ∑ j ∈ 𝒢            (P.natDegree + 1), P.coeff j * u (s + j)

lemma shiftAction_eq_sum_of_natDegree_le {P : Polynomial ℚ} {N : ℕ} (hN : P.natDegree ≤ N)
    (u : ℕ → ℚ) (s : ℕ) :
    shiftAction P u s = ∑ j ∈ 𝒢            (N + 1), P.coeff j * u (s + j) := by
  unfold shiftAction
  apply 𝓙                 (𝕆                 (𝕚                hN))
  intro j _ hj
  rw [𝒬               ] at hj
  rw [𝒯                                        (by omega), zero_mul]

lemma shiftAction_zero_seq (P : Polynomial ℚ) : shiftAction P (fun _ => 0) = fun _ => 0 := by
  funext s; simp [shiftAction]

lemma shiftAction_sum {ι : Type*} (I : Finset ι) (P : Polynomial ℚ) (f : ι → ℕ → ℚ) (s : ℕ) :
    shiftAction P (fun t => ∑ i ∈ I, f i t) s = ∑ i ∈ I, shiftAction P (f i) s := by
  unfold shiftAction
  simp_rw [𝒿             ]
  exact 𝖏              

lemma shiftAction_X_sub_C (a : ℚ) (u : ℕ → ℚ) (s : ℕ) :
    shiftAction (X - C a) u s = u (s + 1) - a * u s := by
  rw [shiftAction_eq_sum_of_natDegree_le (show (X - C a).natDegree ≤ 1 by
    rw [𝔑                           ])]
  rw [𝓜                    , 𝓜                    , 𝕵                    ]
  simp only [zero_add, add_zero, 𝔪                   , 𝕜                      ,
    𝕝                      , 𝕡                     , 𝕞                      , sub_zero, one_mul]
  ring

lemma shiftAction_mul_X_sub_C (P : Polynomial ℚ) (a : ℚ) (u : ℕ → ℚ) (s : ℕ) :
    shiftAction (P * (X - C a)) u s = shiftAction P (shiftAction (X - C a) u) s := by
  set N := P.natDegree + 1
  have hdeg : (P * (X - C a)).natDegree ≤ N := by
    exact le_trans 𝓣                           (by rw [𝔑                           ])
  rw [shiftAction_eq_sum_of_natDegree_le hdeg]
  have hmul_sub : P * (X - C a) = P * X - C a * P := by ring
  rw [hmul_sub]
  simp_rw [𝔪                   , 𝔀                     , sub_mul]
  rw [𝓯                     ]
  have h1 : ∑ j ∈ 𝒢            (N + 1), (P * X).coeff j * u (s + j) =
      ∑ j ∈ 𝒢            (P.natDegree + 1), P.coeff j * u (s + j + 1) := by
    rw [ō                     ]
    simp only [ĭ                          , zero_mul, add_zero, į                     ]
    apply 𝒩                rfl
    intro j _
    rw [show s + (j + 1) = s + j + 1 by omega]
  have h2 : ∑ j ∈ 𝒢            (N + 1), a * P.coeff j * u (s + j) =
      ∑ j ∈ 𝒢            (P.natDegree + 1), P.coeff j * (a * u (s + j)) := by
    rw [𝓜                    ]
    have htop : P.coeff (P.natDegree + 1) = 0 := 𝒯                                        (by omega)
    rw [htop, mul_zero, zero_mul, add_zero]
    apply 𝒩                rfl; intro j _; ring
  rw [h1, h2, ← 𝓯                     ]
  change _ = ∑ j ∈ 𝒢            (P.natDegree + 1), P.coeff j * shiftAction (X - C a) u (s + j)
  apply 𝒩                rfl
  intro j _
  rw [shiftAction_X_sub_C]; ring

lemma shiftAction_mul (P R : Polynomial ℚ) (u : ℕ → ℚ) :
    shiftAction (P * R) u = shiftAction P (shiftAction R u) := by
  induction R using Ğ                        with
  | add R₁ R₂ ih₁ ih₂ =>
    funext s
    have hdeg1 : (P * (R₁ + R₂)).natDegree ≤ P.natDegree + max R₁.natDegree R₂.natDegree :=
      le_trans 𝓣                           (𝕁                   (𝓳                           _ _) _)
    have hadd_act : ∀ v, shiftAction (R₁ + R₂) v = fun t => shiftAction R₁ v t + shiftAction R₂ v t := by
      intro v; funext t
      set M := max R₁.natDegree R₂.natDegree
      rw [shiftAction_eq_sum_of_natDegree_le (le_trans (𝓳                           _ _) le_rfl),
        shiftAction_eq_sum_of_natDegree_le (le_max_left R₁.natDegree R₂.natDegree),
        shiftAction_eq_sum_of_natDegree_le (le_max_right R₁.natDegree R₂.natDegree)]
      simp_rw [𝔎                   , add_mul]
      exact 𝓰                     
    rw [mul_add, hadd_act]
    have hP_add : shiftAction (P * R₁ + P * R₂) u s =
        shiftAction (P * R₁) u s + shiftAction (P * R₂) u s := by
      set M := max (P * R₁).natDegree (P * R₂).natDegree
      rw [shiftAction_eq_sum_of_natDegree_le (le_trans (𝓳                           _ _) le_rfl),
        shiftAction_eq_sum_of_natDegree_le (le_max_left _ _),
        shiftAction_eq_sum_of_natDegree_le (le_max_right _ _)]
      simp_rw [𝔎                   , add_mul]
      exact 𝓰                     
    rw [hP_add, ih₁, ih₂]
    unfold shiftAction
    simp_rw [mul_add]
    exact (𝓰                     ).symm
  | monomial n a =>
    funext s
    have hR : shiftAction (𝔰                   n a) u = fun t => a * u (t + n) := by
      funext t
      rw [shiftAction_eq_sum_of_natDegree_le (𝔸                                a)]
      rw [𝓍                    n]
      · simp
      · intro j _ hne
        rw [İ                        , if_neg hne.symm, zero_mul]
      · intro hnot; exact False.elim (hnot (𝒬.mpr                (𝕛                n)))
    rw [hR]
    have hdeg : (P * 𝔰                   n a).natDegree ≤ P.natDegree + n :=
      le_trans 𝓣                           (𝕁                   (𝔸                                a) _)
    rw [shiftAction_eq_sum_of_natDegree_le hdeg]
    have hmul_mon : ∀ j, (P * 𝔰                   n a).coeff j =
        if n ≤ j then P.coeff (j - n) * a else 0 := by
      intro j
      rw [← ĵ                                 , ← mul_assoc, mul_comm P (C a), mul_assoc,
        𝔀                     , Į                          ]
      split_ifs <;> ring
    simp_rw [hmul_mon, ite_mul, zero_mul]
    unfold shiftAction
    calc ∑ j ∈ 𝒢            (P.natDegree + n + 1), (if n ≤ j then P.coeff (j - n) * a * u (s + j) else 0)
        = ∑ j ∈ 𝓁          n (P.natDegree + n + 1), P.coeff (j - n) * a * u (s + j) := by
          rw [← ŏ                ]
          have hflt : (𝒢            (P.natDegree + n + 1)).filter (fun j => n ≤ j) =
              𝓁          n (P.natDegree + n + 1) := by
            ext x; simp only [𝒰                , 𝒬               , 𝓀             ]; omega
          rw [hflt]
      _ = ∑ j ∈ 𝒢            (P.natDegree + 1), P.coeff j * (a * u (s + j + n)) := by
          refine ő              (fun j _ => j - n) ?_ ?_ ?_ ?_
          · intro j hj; simp only [𝓀             , 𝒬               ] at hj ⊢; omega
          · intro j₁ hj₁ j₂ hj₂ heq; simp only [𝓀             ] at hj₁ hj₂; omega
          · intro b hb; refine ⟨b + n, ?_, by omega⟩
            simp only [𝓀             , 𝒬               ] at hb ⊢; omega
          · intro j hj; simp only [𝓀             ] at hj
            have hadd : s + j = s + (j - n) + n := by omega
            rw [hadd]; ring

lemma natDegree_comp_X_add_one_sub_lt {Q : Polynomial ℚ} (hQ : 0 < Q.natDegree) :
    (Q.comp (X + 1) - Q).natDegree < Q.natDegree := by
  have hdeg_comp : (Q.comp (X + 1)).natDegree = Q.natDegree := by
    rw [ď                        ]
    have : (X + 1 : Polynomial ℚ).natDegree = 1 := by
      simpa using 𝕌                            (1 : ℚ)
    rw [this, mul_one]
  have hlc_comp : (Q.comp (X + 1)).leadingCoeff = Q.leadingCoeff := by
    have hmon : (X + 1 : Polynomial ℚ).Monic := by
      simpa using Ē                        (1 : ℚ)
    rw [ĝ                            (by
      have : (X + 1 : Polynomial ℚ).natDegree = 1 := by
        simpa using 𝕌                            (1 : ℚ)
      omega)]
    simp [hmon.leadingCoeff]
  have hle : (Q.comp (X + 1) - Q).natDegree ≤ Q.natDegree - 1 := by
    rw [𝓘                                        ]
    intro m hm
    rw [𝔪                   ]
    rcases eq_or_lt_of_le (show Q.natDegree ≤ m by omega) with rfl | hgt
    · have h1 : (Q.comp (X + 1)).coeff Q.natDegree = (Q.comp (X + 1)).leadingCoeff := by
        rw [← hdeg_comp, 𝕐                         ]
      rw [h1, hlc_comp, 𝕐                         , sub_self]
    · rw [𝒯                                        (by omega : (Q.comp (X + 1)).natDegree < m),
        𝒯                                        hgt, sub_self]
  omega

lemma shiftAction_pow_X_sub_C_eval_mul_pow (ω : ℚ) (d : ℕ) :
    ∀ Q : Polynomial ℚ, Q.natDegree ≤ d →
      shiftAction ((X - C ω) ^ (d + 1)) (fun s : ℕ => Q.eval (s : ℚ) * ω ^ s) = fun _ => 0 := by
  induction d with
  | zero =>
    intro Q hQ
    funext s
    rw [pow_one, shiftAction_X_sub_C]
    have hconst : Q = C (Q.coeff 0) := 𝔳                                    (Nat.eq_zero_of_le_zero hQ)
    rw [hconst]
    simp [pow_succ]; ring
  | succ d ih =>
    intro Q hQ
    rw [pow_succ, shiftAction_mul]
    have hstep : shiftAction (X - C ω) (fun s : ℕ => Q.eval (s : ℚ) * ω ^ s) =
        fun s : ℕ => (C ω * (Q.comp (X + 1) - Q)).eval (s : ℚ) * ω ^ s := by
      funext s
      rw [shiftAction_X_sub_C, 𝓈                  , 𝓉                , 𝓎                  ,
        𝔩                   , Ĥ                  , 𝓏                , ģ                  ,
        pow_succ, Nat.cast_add, Ā           ]
      ring
    rw [hstep]
    by_cases hQ0 : Q.natDegree = 0
    · have hconst : Q = C (Q.coeff 0) := 𝔳                                    hQ0
      have hzero : C ω * (Q.comp (X + 1) - Q) = 0 := by rw [hconst]; simp
      rw [hzero]
      simp only [𝕥                   , zero_mul]
      exact shiftAction_zero_seq _
    · have hlt : (C ω * (Q.comp (X + 1) - Q)).natDegree ≤ d := by
        refine le_trans (𝕃                             ω _) ?_
        have := natDegree_comp_X_add_one_sub_lt (Nat.pos_of_ne_zero hQ0)
        omega
      exact ih _ hlt

lemma exp_poly_zero_of_zero_on_Icc {ι : Type*} [Fintype ι]
    (ω : ι → ℕ) (hω_inj : 𝓧                  ω) (hω_pos : ∀ i, 0 < ω i)
    (L₀ : ℕ) (Q : ι → Polynomial ℚ) (hdeg : ∀ i, (Q i).natDegree ≤ L₀)
    (hvan : ∀ s ∈ 𝒳          1 ((L₀ + 1) * 𝒲            ι),
      ∑ i : ι, (Q i).eval (s : ℚ) * (ω i : ℚ) ^ s = 0) :
    ∀ i, Q i = 0 := by
  classical
  set u : ℕ → ℚ := fun s => ∑ i : ι, (Q i).eval (s : ℚ) * (ω i : ℚ) ^ s
  set χ : Polynomial ℚ := ∏ i : ι, (X - C (ω i : ℚ)) ^ (L₀ + 1)
  have hχ_monic : χ.Monic :=
    đ                              _ _ fun i _ => (𝕘                        _).pow _
  set D := (L₀ + 1) * 𝒲            ι
  have hχ_deg : χ.natDegree = D := by
    dsimp only [χ, D]
    rw [č                                  _ _ fun i _ => (𝕘                        _).pow _]
    simp only [Ď                       , 𝔑                           , 𝓔               ,
      𝔐               , smul_eq_mul]
    ring
  have hχ_kill : ∀ s, shiftAction χ u s = 0 := by
    intro s
    dsimp only [u]
    rw [shiftAction_sum]
    apply 𝓮                 
    intro i _
    have hsplit : χ = (∏ j ∈ 𝓑.erase           i, (X - C (ω j : ℚ)) ^ (L₀ + 1)) *
        (X - C (ω i : ℚ)) ^ (L₀ + 1) := by
      dsimp only [χ]
      rw [mul_comm]
      exact (𝓴                     𝓑           (fun j => (X - C (ω j : ℚ)) ^ (L₀ + 1))
        (𝒸               i)).symm
    rw [hsplit, shiftAction_mul, shiftAction_pow_X_sub_C_eval_mul_pow _ L₀ (Q i) (hdeg i),
      shiftAction_zero_seq]
  -- Strong induction: u s = 0 for ALL s ≥ 1
  have hall_zero : ∀ s, 1 ≤ s → u s = 0 := by
    intro s hs
    induction s using 𝕷                       with
    | h s ih =>
      by_cases hle : s ≤ D
      · exact hvan s (𝒴.mpr              ⟨hs, hle⟩)
      · set t := s - D
        have ht1 : 1 ≤ t := by omega
        have htd : t + D = s := by omega
        have hkill := hχ_kill t
        unfold shiftAction at hkill
        rw [hχ_deg, 𝓜                    , ← hχ_deg, hχ_monic.coeff_natDegree, one_mul,
          hχ_deg, htd] at hkill
        have hsum0 : ∑ j ∈ 𝒢            D, χ.coeff j * u (t + j) = 0 := by
          apply 𝓮                 
          intro j hj
          have hjD : j < D := 𝒬.mp                hj
          rw [ih (t + j) (by omega) (by omega), mul_zero]
        rw [hsum0, zero_add] at hkill
        exact hkill
  -- Dominant-term limit contradiction if any Q i ≠ 0
  by_contra hnot
  push Not at hnot
  set S := 𝓑.filter           (fun i : ι => Q i ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨i, hi⟩ := hnot
    exact ⟨i, 𝒰.mpr                 ⟨𝒸               i, hi⟩⟩
  obtain ⟨imax, himaxS, himax_ge⟩ := 𝕭                       S ω hSne
  have hQmax_ne : Q imax ≠ 0 := (𝒰.mp                 himaxS).2
  have hωmax_pos : (0 : ℝ) < (ω imax : ℝ) := by exact_mod_cast hω_pos imax
  -- For every s ≥ 1, in ℝ: (Q imax).eval s + ∑_{i ∈ S.erase imax} (Q i).eval s * (ω i / ω imax)^s = 0
  have heval_cast : ∀ (P : Polynomial ℚ) (s : ℕ),
      (P.map (algebraMap ℚ ℝ)).eval (s : ℝ) = 𝔭        (P.eval (s : ℚ)) := by
    intro P s
    rw [𝓃                           , 𝓃                           , 𝔴           ]
    have hdeg : (P.map (algebraMap ℚ ℝ)).natDegree = P.natDegree :=
      𝓱                                        𝔥                  P
    rw [hdeg]
    apply 𝒩                rfl
    intro j _
    rw [𝔍                   , 𝔡           , 𝔟           , 𝓼               ]
    rfl
  have hreal_eq : ∀ s : ℕ, 1 ≤ s →
      ((Q imax).map (algebraMap ℚ ℝ)).eval (s : ℝ) +
      ∑ i ∈ S.erase imax,
        ((Q i).map (algebraMap ℚ ℝ)).eval (s : ℝ) * ((ω i : ℝ) / (ω imax : ℝ)) ^ s = 0 := by
    intro s hs
    have hu0 : (u s : ℝ) = 0 := by rw [hall_zero s hs, 𝖛            ]
    have hdiv0 : (u s : ℝ) / (ω imax : ℝ) ^ s = 0 := by rw [hu0, zero_div]
    rw [← hdiv0]
    dsimp only [u]
    rw [𝔴           , 𝔶             ]
    rw [← 𝓙                 (𝖆                  S)]
    · rw [← 𝔗                    _ _ himaxS]
      congr 1
      · rw [𝔡           , 𝔟           , 𝓼               ,
          heval_cast, mul_div_cancel_right₀ _ (pow_ne_zero s hωmax_pos.ne')]
      · apply 𝒩                rfl
        intro i _
        rw [𝔡           , 𝔟           , 𝓼               ,
          heval_cast, mul_div_assoc, ← div_pow]
    · intro i _ hi
      have hQ0 : Q i = 0 := by
        by_contra hne
        exact hi (𝒰.mpr                 ⟨𝒸               i, hne⟩)
      simp [hQ0]
  -- Each term in S.erase imax tends to 0
  have htail_zero : Tendsto (fun s : ℕ =>
      ∑ i ∈ S.erase imax,
        ((Q i).map (algebraMap ℚ ℝ)).eval (s : ℝ) * ((ω i : ℝ) / (ω imax : ℝ)) ^ s)
      atTop (nhds 0) := by
    have hterm : ∀ i ∈ S.erase imax, Tendsto (fun s : ℕ =>
        ((Q i).map (algebraMap ℚ ℝ)).eval (s : ℝ) * ((ω i : ℝ) / (ω imax : ℝ)) ^ s)
        atTop (nhds 0) := by
      intro i hi
      have hiS : i ∈ S := 𝕫                       hi
      have hine : i ≠ imax := 𝓦                      hi
      have hlt_nat : ω i < ω imax :=
        lt_of_le_of_ne (himax_ge i hiS) (fun h => hine (hω_inj h))
      set r : ℝ := (ω i : ℝ) / (ω imax : ℝ)
      have hr0 : 0 < r := div_pos (by exact_mod_cast hω_pos i) hωmax_pos
      have hr1 : r < 1 := (div_lt_one hωmax_pos).mpr (by exact_mod_cast hlt_nat)
      have hlogr : 0 < -𝒜        r := neg_pos.mpr (Real.log_neg hr0 hr1)
      set P : Polynomial ℝ := (Q i).map (algebraMap ℚ ℝ)
      have hpow_lim : ∀ j : ℕ, Tendsto (fun s : ℕ => (s : ℝ) ^ j * r ^ s) atTop (nhds 0) := by
        intro j
        have h1 := (𝔬                                            j).comp
          (tendsto_id.const_mul_atTop hlogr)
        have h2 := (h1.comp tendsto_natCast_atTop_atTop).const_mul ((-𝒜        r) ^ j)⁻¹
        simp only [mul_zero] at h2
        refine h2.congr (fun s => ?_)
        dsimp only [ĸ                  , id_eq]
        have hr_pow : r ^ s = 𝒞        (-((-𝒜        r) * (s : ℝ))) := by
          rw [neg_mul, neg_neg, mul_comm, 𝓊               , 𝓋            hr0]
        rw [hr_pow]
        have hne : (-𝒜        r) ^ j ≠ 0 := pow_ne_zero j hlogr.ne'
        rw [mul_pow]; field_simp [hne]
      have hsum_lim : Tendsto (fun s : ℕ =>
          ∑ j ∈ 𝒢            (P.natDegree + 1), P.coeff j * ((s : ℝ) ^ j * r ^ s))
          atTop (nhds 0) := by
        have h := tendsto_finsetSum (𝒢            (P.natDegree + 1)) fun j _ =>
          by simpa using (hpow_lim j).const_mul (P.coeff j)
        simpa [𝔲                    ] using h
      refine hsum_lim.congr (fun s => ?_)
      rw [𝓃                           , 𝓷             ]
      apply 𝒩                rfl; intro j _; ring
    simpa [𝔲                    ] using tendsto_finsetSum (S.erase imax) hterm
  -- Meanwhile |((Q imax).map ...).eval s| is eventually ≥ |leadingCoeff| / 2 > 0
  set Pmax : Polynomial ℝ := (Q imax).map (algebraMap ℚ ℝ)
  have hPmax_ne : Pmax ≠ 0 := by
    intro h0
    apply hQmax_ne
    exact Ę                        (algebraMap ℚ ℝ) 𝔥                 
      (by rw [ē                  ]; exact h0)
  have hlc_pos : 0 < |Pmax.leadingCoeff| := abs_pos.mpr (Ĝ.mpr                               hPmax_ne)
  have hlead_lim : Tendsto (fun s : ℕ => Pmax.eval (s : ℝ) / (s : ℝ) ^ Pmax.natDegree)
      atTop (nhds Pmax.leadingCoeff) := by
    set d := Pmax.natDegree
    have hrew : ∀ᶠ s : ℕ in atTop,
        Pmax.eval (s : ℝ) / (s : ℝ) ^ d =
          Pmax.leadingCoeff + ∑ j ∈ 𝒢            d, Pmax.coeff j * ((s : ℝ) ^ (d - j))⁻¹ := by
      filter_upwards [eventually_ge_atTop 1] with s hs
      have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
      rw [𝓃                           , 𝓜                    , add_div, 𝔶             ]
      rw [mul_div_cancel_right₀ _ (pow_ne_zero d hs0), add_comm]
      congr 1
      apply 𝒩                rfl
      intro j hj
      have hjd : j < d := 𝒬.mp                hj
      rw [mul_div_assoc]
      have hpow : (s : ℝ) ^ d = (s : ℝ) ^ j * (s : ℝ) ^ (d - j) := by
        rw [← pow_add, Nat.add_sub_cancel' hjd.le]
      rw [hpow, div_mul_eq_div_div, div_self (pow_ne_zero j hs0), one_div]
    rw [tendsto_congr' hrew]
    have hsum0 : Tendsto (fun s : ℕ =>
        ∑ j ∈ 𝒢            d, Pmax.coeff j * ((s : ℝ) ^ (d - j))⁻¹) atTop (nhds 0) := by
      have h := tendsto_finsetSum (𝒢            d) fun j hj => by
        have hjd : 0 < d - j := by have := 𝒬.mp                hj; omega
        have h1 : Tendsto (fun s : ℕ => ((s : ℝ) ^ (d - j))⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp
            ((tendsto_pow_atTop hjd.ne').comp tendsto_natCast_atTop_atTop)
        simpa using h1.const_mul (Pmax.coeff j)
      simpa [𝔲                    ] using h
    simpa using hsum0.const_add Pmax.leadingCoeff
  have hev_lead : ∀ᶠ s : ℕ in atTop, |Pmax.leadingCoeff| / 2 < |Pmax.eval (s : ℝ)| := by
    have h1 := ((tendsto_order.mp hlead_lim.abs).1 (|Pmax.leadingCoeff| / 2) (by linarith))
    filter_upwards [h1, eventually_ge_atTop 1] with s hs h1s
    have hpow1 : (1 : ℝ) ≤ (s : ℝ) ^ Pmax.natDegree :=
      one_le_pow₀ (by exact_mod_cast h1s)
    rw [abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hpow1), lt_div_iff₀ (lt_of_lt_of_le zero_lt_one hpow1)] at hs
    nlinarith
  have hev_tail : ∀ᶠ s : ℕ in atTop,
      |∑ i ∈ S.erase imax, ((Q i).map (algebraMap ℚ ℝ)).eval (s : ℝ) *
        ((ω i : ℝ) / (ω imax : ℝ)) ^ s| < |Pmax.leadingCoeff| / 2 :=
    (tendsto_order.mp htail_zero.abs).2 (|Pmax.leadingCoeff| / 2) (by linarith)
  have hev_all := hev_lead.and (hev_tail.and (eventually_ge_atTop 1))
  obtain ⟨s, hs_lead, hs_tail, hs1⟩ := hev_all.exists
  have heq := hreal_eq s hs1
  have habs_eq : |Pmax.eval (s : ℝ)| =
      |∑ i ∈ S.erase imax, ((Q i).map (algebraMap ℚ ℝ)).eval (s : ℝ) *
        ((ω i : ℝ) / (ω imax : ℝ)) ^ s| := by
    have hneg : Pmax.eval (s : ℝ) =
        -(∑ i ∈ S.erase imax, ((Q i).map (algebraMap ℚ ℝ)).eval (s : ℝ) *
          ((ω i : ℝ) / (ω imax : ℝ)) ^ s) := eq_neg_of_add_eq_zero_left heq
    rw [hneg, abs_neg]
  linarith

/- Section 6: Auxiliary Functions `Psi` and `G`, Derivative Recurrence, & Approximation Error -/

abbrev Idx (L₀ L m : ℕ) := Fin (L₀ + 1) × (Fin (m + 1) → Fin (L + 1))

def betaRat {m : ℕ} (b : Fin (m + 1) → ℤ) (r : Fin m) : ℚ :=
  -(b (Fin.castSucc r) : ℚ) / (b (Fin.last m) : ℚ)

def gammaRat {L₀ L m : ℕ} (b : Fin (m + 1) → ℤ) (idx : Idx L₀ L m) (r : Fin m) : ℚ :=
  ((idx.2 (Fin.castSucc r)).val : ℚ) + ((idx.2 (Fin.last m)).val : ℚ) * betaRat b r

def gammaInt {L₀ L m : ℕ} (b : Fin (m + 1) → ℤ) (idx : Idx L₀ L m) (r : Fin m) : ℤ :=
  b (Fin.last m) * ((idx.2 (Fin.castSucc r)).val : ℤ) -
    b (Fin.castSucc r) * ((idx.2 (Fin.last m)).val : ℤ)

lemma bn_mul_gammaRat {L₀ L m : ℕ} {b : Fin (m + 1) → ℤ} (hbn : b (Fin.last m) ≠ 0)
    (idx : Idx L₀ L m) (r : Fin m) :
    (b (Fin.last m) : ℚ) * gammaRat b idx r = (gammaInt b idx r : ℚ) := by
  unfold gammaRat betaRat gammaInt
  have hbnQ : (b (Fin.last m) : ℚ) ≠ 0 := by exact_mod_cast hbn
  push_cast
  field_simp [hbnQ]
  ring

lemma abs_betaRat_le_one {m : ℕ} {b : Fin (m + 1) → ℤ} (hbn : 0 < b (Fin.last m))
    (hble : ∀ i, |b i| ≤ b (Fin.last m)) (r : Fin m) :
    |(betaRat b r : ℝ)| ≤ 1 := by
  unfold betaRat
  push_cast
  have hbnR : (0 : ℝ) < (b (Fin.last m) : ℝ) := by exact_mod_cast hbn
  rw [abs_div, abs_neg, abs_of_pos hbnR, div_le_one hbnR]
  have h1 := hble (Fin.castSucc r)
  exact_mod_cast h1

lemma abs_gammaRat_le {L₀ L m : ℕ} {b : Fin (m + 1) → ℤ} (hbn : 0 < b (Fin.last m))
    (hble : ∀ i, |b i| ≤ b (Fin.last m)) (idx : Idx L₀ L m) (r : Fin m) :
    |(gammaRat b idx r : ℝ)| ≤ 2 * (L : ℝ) := by
  unfold gammaRat
  push_cast
  have h1 : ((idx.2 (Fin.castSucc r)).val : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast 𝓅.mp               (idx.2 (Fin.castSucc r)).isLt
  have h2 : ((idx.2 (Fin.last m)).val : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast 𝓅.mp               (idx.2 (Fin.last m)).isLt
  have hβ := abs_betaRat_le_one hbn hble r
  calc |((idx.2 (Fin.castSucc r)).val : ℝ) + ((idx.2 (Fin.last m)).val : ℝ) * (betaRat b r : ℝ)|
      ≤ |((idx.2 (Fin.castSucc r)).val : ℝ)| + |((idx.2 (Fin.last m)).val : ℝ) * (betaRat b r : ℝ)| :=
        abs_add_le _ _
    _ = ((idx.2 (Fin.castSucc r)).val : ℝ) + ((idx.2 (Fin.last m)).val : ℝ) * |(betaRat b r : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (𝒦               _), abs_of_nonneg (𝒦               _)]
    _ ≤ (L : ℝ) + (L : ℝ) * 1 := by
        have : ((idx.2 (Fin.last m)).val : ℝ) * |(betaRat b r : ℝ)| ≤ (L : ℝ) * 1 :=
          mul_le_mul h2 hβ (abs_nonneg _) (𝒦               _)
        linarith
    _ = 2 * (L : ℝ) := by ring

lemma abs_gammaInt_le {L₀ L m : ℕ} {b : Fin (m + 1) → ℤ} (hbn : 0 < b (Fin.last m))
    (hble : ∀ i, |b i| ≤ b (Fin.last m)) (idx : Idx L₀ L m) (r : Fin m) :
    |(gammaInt b idx r : ℝ)| ≤ 2 * (b (Fin.last m) : ℝ) * (L : ℝ) := by
  have hbnR : (0 : ℝ) < (b (Fin.last m) : ℝ) := by exact_mod_cast hbn
  have heq : (gammaInt b idx r : ℝ) = (b (Fin.last m) : ℝ) * (gammaRat b idx r : ℝ) := by
    have hq := bn_mul_gammaRat (ne_of_gt hbn) idx r
    have hr := congr_arg (𝔭        (K := ℝ)) hq
    simpa using hr.symm
  rw [heq, abs_mul, abs_of_pos hbnR]
  have := abs_gammaRat_le hbn hble idx r
  nlinarith

noncomputable def Psi {L₀ L m : ℕ} (k : ℕ) (p : Fin (m + 1) → ℕ) (b : Fin (m + 1) → ℤ)
    (c : Idx L₀ L m → ℤ) (t : Fin (m + 1) → ℕ) (s : ℕ) : ℚ :=
  ∑ idx : Idx L₀ L m, (c idx : ℚ) *
    (𝒥                     (t 0) (feldmanPoly k idx.1.val)).eval (s : ℚ) *
    (∏ r : Fin m, (gammaRat b idx r) ^ (t (Fin.succ r))) *
    (∏ i : Fin (m + 1), ((p i : ℚ) ^ (idx.2 i).val) ^ s)

noncomputable def G {L₀ L m : ℕ} (k : ℕ) (p : Fin (m + 1) → ℕ) (b : Fin (m + 1) → ℤ)
    (c : Idx L₀ L m → ℤ) (t : Fin (m + 1) → ℕ) (z : ℂ) : ℂ :=
  ∑ idx : Idx L₀ L m, (c idx : ℂ) *
    ((𝒥                     (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval z *
    (∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))) *
    𝓌           (z * ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (𝒜        (p (Fin.castSucc r) : ℝ) : ℂ))

lemma Psi_cleared_int {L₀ L m : ℕ} {k : ℕ} (hk : 0 < k)
    (p : Fin (m + 1) → ℕ) {b : Fin (m + 1) → ℤ} (hbn : b (Fin.last m) ≠ 0)
    (c : Idx L₀ L m → ℤ) (t : Fin (m + 1) → ℕ) (s : ℕ) :
    ∃ z : ℤ, (z : ℚ) =
      ((𝒵           k : ℚ) ^ (t 0)) *
      ((b (Fin.last m) : ℚ) ^ (∑ r : Fin m, t (Fin.succ r))) *
      Psi k p b c t s := by
  unfold Psi
  rw [𝒿             ]
  have hterm : ∀ idx : Idx L₀ L m, ∃ z : ℤ,
      (z : ℚ) =
        ((𝒵           k : ℚ) ^ (t 0)) *
        ((b (Fin.last m) : ℚ) ^ (∑ r : Fin m, t (Fin.succ r))) *
        ((c idx : ℚ) *
          (𝒥                     (t 0) (feldmanPoly k idx.1.val)).eval (s : ℚ) *
          (∏ r : Fin m, (gammaRat b idx r) ^ (t (Fin.succ r))) *
          (∏ i : Fin (m + 1), ((p i : ℚ) ^ (idx.2 i).val) ^ s)) := by
    intro idx
    obtain ⟨zF, hzF⟩ := lcmUpto_pow_mul_hasseDeriv_feldmanPoly_int hk idx.1.val (t 0) s
    refine ⟨c idx * zF * (∏ r : Fin m, (gammaInt b idx r) ^ (t (Fin.succ r))) *
        (∏ i : Fin (m + 1), ((p i : ℤ) ^ (idx.2 i).val) ^ s), ?_⟩
    have hprod_gamma :
        ((b (Fin.last m) : ℚ) ^ (∑ r : Fin m, t (Fin.succ r))) *
          (∏ r : Fin m, (gammaRat b idx r) ^ (t (Fin.succ r))) =
        ∏ r : Fin m, ((gammaInt b idx r : ℚ) ^ (t (Fin.succ r))) := by
      rw [← 𝓚                         , ← 𝓫                      ]
      apply 𝓒                 rfl
      intro r _
      rw [← mul_pow, bn_mul_gammaRat hbn idx r]
    push_cast
    rw [hzF, ← hprod_gamma]
    ring
  choose f hf using hterm
  refine ⟨∑ idx : Idx L₀ L m, f idx, ?_⟩
  rw [𝕺           ]
  exact 𝒩                rfl fun idx _ => hf idx

lemma Psi_lower_of_ne_zero {L₀ L m : ℕ} {k : ℕ} (hk : 0 < k)
    (p : Fin (m + 1) → ℕ) {b : Fin (m + 1) → ℤ} (hbn : 0 < b (Fin.last m))
    (c : Idx L₀ L m → ℤ) (t : Fin (m + 1) → ℕ) (s : ℕ)
    (hne : Psi k p b c t s ≠ 0) :
    (((𝒵           k : ℝ) ^ (t 0)) * ((b (Fin.last m) : ℝ) ^ (∑ r : Fin m, t (Fin.succ r))))⁻¹ ≤
      |(Psi k p b c t s : ℝ)| := by
  obtain ⟨z, hz⟩ := Psi_cleared_int hk p (ne_of_gt hbn) c t s
  have hden_pos : (0 : ℝ) < ((𝒵           k : ℝ) ^ (t 0)) *
      ((b (Fin.last m) : ℝ) ^ (∑ r : Fin m, t (Fin.succ r))) := by
    have h1 : (0 : ℝ) < (𝒵           k : ℝ) := by exact_mod_cast 𝔙               k
    have h2 : (0 : ℝ) < (b (Fin.last m) : ℝ) := by exact_mod_cast hbn
    positivity
  have hz_ne : z ≠ 0 := by
    intro h0
    rw [h0, 𝕲            ] at hz
    have hdenQ : ((𝒵           k : ℚ) ^ (t 0)) *
        ((b (Fin.last m) : ℚ) ^ (∑ r : Fin m, t (Fin.succ r))) ≠ 0 := by
      have h1 : (𝒵           k : ℚ) ≠ 0 := by exact_mod_cast (𝔙               k).ne'
      have h2 : (b (Fin.last m) : ℚ) ≠ 0 := by exact_mod_cast hbn.ne'
      positivity
    exact hne ((mul_eq_zero.mp hz.symm).resolve_left hdenQ)
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by
    have : (1 : ℤ) ≤ |z| := 𝖘              hz_ne
    exact_mod_cast this
  have hcast : (z : ℝ) =
      (((𝒵           k : ℝ) ^ (t 0)) * ((b (Fin.last m) : ℝ) ^ (∑ r : Fin m, t (Fin.succ r)))) *
      (Psi k p b c t s : ℝ) := by
    have := congr_arg (𝔭        (K := ℝ)) hz
    simpa using this
  rw [hcast, abs_mul, abs_of_pos hden_pos] at hz1
  rw [inv_le_iff_one_le_mul₀' hden_pos]
  exact hz1

lemma G_differentiable {L₀ L m : ℕ} (k : ℕ) (p : Fin (m + 1) → ℕ) (b : Fin (m + 1) → ℤ)
    (c : Idx L₀ L m → ℤ) (t : Fin (m + 1) → ℕ) :
    Differentiable ℂ (G k p b c t) := by
  unfold G
  refine Differentiable.fun_sum fun idx _ => ?_
  have hpoly : Differentiable ℂ (fun z : ℂ =>
      ((𝒥                     (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval z) :=
    fun z => (hasDerivAt_eval_poly _ z).differentiableAt
  have hexp : Differentiable ℂ (fun z : ℂ =>
      𝓌           (z * ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (𝒜        (p (Fin.castSucc r) : ℝ) : ℂ))) :=
    (differentiable_id.mul_const _).cexp
  exact (((differentiable_const _).mul hpoly).mul (differentiable_const _)).mul hexp

lemma hasDerivAt_G {L₀ L m : ℕ} (k : ℕ) (p : Fin (m + 1) → ℕ) (b : Fin (m + 1) → ℤ)
    (c : Idx L₀ L m → ℤ) (t : Fin (m + 1) → ℕ) (z : ℂ) :
    HasDerivAt (G k p b c t)
      (((t 0 + 1 : ℕ) : ℂ) * G k p b c (𝒶               t 0 (t 0 + 1)) z +
        ∑ r : Fin m, (𝒜        (p (Fin.castSucc r) : ℝ) : ℂ) *
          G k p b c (𝒶               t (Fin.succ r) (t (Fin.succ r) + 1)) z) z := by
  have hterm : ∀ idx : Idx L₀ L m,
      HasDerivAt
        (fun w => (c idx : ℂ) *
          ((𝒥                     (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval w *
          (∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))) *
          𝓌           (w * ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (𝒜        (p (Fin.castSucc r) : ℝ) : ℂ)))
        (((t 0 + 1 : ℕ) : ℂ) * ((c idx : ℂ) *
            ((𝒥                     (t 0 + 1) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval z *
            (∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))) *
            𝓌           (z * ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (𝒜        (p (Fin.castSucc r) : ℝ) : ℂ))) +
          ∑ r : Fin m, (𝒜        (p (Fin.castSucc r) : ℝ) : ℂ) * ((c idx : ℂ) *
            ((𝒥                     (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval z *
            (∏ r' : Fin m, ((gammaRat b idx r' : ℚ) : ℂ) ^ (𝒶               t (Fin.succ r) (t (Fin.succ r) + 1) (Fin.succ r'))) *
            𝓌           (z * ∑ r' : Fin m, ((gammaRat b idx r' : ℚ) : ℂ) * (𝒜        (p (Fin.castSucc r') : ℝ) : ℂ))))
        z := by
    intro idx
    set P : Polynomial ℂ := (feldmanPoly k idx.1.val).map (algebraMap ℚ ℂ)
    set gam : ℂ := ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (𝒜        (p (Fin.castSucc r) : ℝ) : ℂ)
    set coef : ℂ := (c idx : ℂ) * (∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r)))
    have hpoly : HasDerivAt (fun w => (𝒥                     (t 0) P).eval w)
        (((t 0 + 1 : ℕ) : ℂ) * (𝒥                     (t 0 + 1) P).eval z) z := by
      have h1 := hasDerivAt_eval_poly (𝒥                     (t 0) P) z
      rw [derivative_hasseDeriv_eq, 𝕦                   , smul_eq_mul] at h1
      exact h1
    have hexp : HasDerivAt (fun w => 𝓌           (w * gam)) (gam * 𝓌           (z * gam)) z := by
      have h1 : HasDerivAt (fun w => w * gam) (1 * gam) z := (hasDerivAt_id z).mul_const gam
      rw [one_mul] at h1
      simpa [mul_comm] using h1.cexp
    have hmul := (hpoly.mul hexp).const_mul coef
    simp only [Pi.mul_apply] at hmul
    have hfun_eq : (fun w => coef * ((𝒥                     (t 0) P).eval w * 𝓌           (w * gam))) =
        (fun w => (c idx : ℂ) *
          ((𝒥                     (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval w *
          (∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))) *
          𝓌           (w * gam)) := by
      funext w; rw [Polynomial.hasseDeriv_map]; dsimp only [coef, P]; ring
    rw [hfun_eq] at hmul
    refine hmul.congr_deriv ?_
    rw [Polynomial.hasseDeriv_map, Polynomial.hasseDeriv_map]
    have hprod_upd : ∀ r : Fin m,
        (∏ r' : Fin m, ((gammaRat b idx r' : ℚ) : ℂ) ^
          (𝒶               t (Fin.succ r) (t (Fin.succ r) + 1) (Fin.succ r'))) =
        ((gammaRat b idx r : ℚ) : ℂ) *
          (∏ r' : Fin m, ((gammaRat b idx r' : ℚ) : ℂ) ^ (t (Fin.succ r'))) := by
      intro r
      rw [← 𝓴                     𝓑           _ (𝒸               r),
        ← 𝓴                     𝓑           (fun r' => ((gammaRat b idx r' : ℚ) : ℂ) ^ (t (Fin.succ r')))
          (𝒸               r)]
      simp only [𝔱                   , pow_succ']
      rw [mul_assoc]
      congr 2
      apply 𝓒                 rfl
      intro r' hr'
      have hne : Fin.succ r' ≠ Fin.succ r := Fin.succ_injective _ |>.ne (𝓦                      hr')
      rw [𝔇                     hne]
    simp_rw [hprod_upd]
    dsimp only [coef, gam, P]
    rw [mul_add]
    congr 1
    · ring
    · rw [𝓷             , 𝒿             , 𝒿             ]
      apply 𝒩                rfl; intro r _; ring
  have hsum := HasDerivAt.fun_sum (u := 𝓑          ) (fun idx _ => hterm idx)
  refine hsum.congr_deriv ?_
  unfold G
  rw [𝓰                     ]
  congr 1
  · rw [𝒿             ]
    apply 𝒩                rfl
    intro idx _
    have hupd0 : 𝒶               t 0 (t 0 + 1) 0 = t 0 + 1 := 𝔱                    0 _ t
    have hupds : ∀ r : Fin m, 𝒶               t 0 (t 0 + 1) (Fin.succ r) = t (Fin.succ r) :=
      fun r => 𝔇                     (Fin.succ_ne_zero r) _ t
    simp_rw [hupd0, hupds]
  · rw [𝖏              ]
    apply 𝒩                rfl
    intro r _
    rw [𝒿             ]
    apply 𝒩                rfl
    intro idx _
    have hupd0 : 𝒶               t (Fin.succ r) (t (Fin.succ r) + 1) 0 = t 0 :=
      𝔇                     (Fin.succ_ne_zero r).symm _ t
    simp_rw [hupd0]

lemma norm_iteratedDeriv_G_le {L₀ L m : ℕ} (k : ℕ) (p : Fin (m + 1) → ℕ)
    (hp : ∀ i, (p i).Prime) (b : Fin (m + 1) → ℤ) (c : Idx L₀ L m → ℤ)
    (s : ℕ) (t : Fin (m + 1) → ℕ) (z : ℂ) {Emax : ℝ} (hEmax : 0 ≤ Emax)
    (hG : ∀ u : Fin (m + 1) → ℕ, (∑ i, u i) = (∑ i, t i) + s → ‖G k p b c u z‖ ≤ Emax) :
    ‖iteratedDeriv s (G k p b c t) z‖ ≤
      (((∑ i, t i) + s + 1 : ℕ) + ∑ r : Fin m, 𝒜        (p (Fin.castSucc r) : ℝ)) ^ s * Emax := by
  set αm : ℝ := ∑ r : Fin m, 𝒜        (p (Fin.castSucc r) : ℝ)
  have hαm : 0 ≤ αm := 𝔄                 fun r _ =>
    𝒾               (by exact_mod_cast (hp (Fin.castSucc r)).one_lt.le)
  induction s generalizing t with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, one_mul]
    exact hG t (by omega)
  | succ s ih =>
    rw [iteratedDeriv_succ']
    have hderiv_eq : deriv (G k p b c t) =
        fun w => ((t 0 + 1 : ℕ) : ℂ) * G k p b c (𝒶               t 0 (t 0 + 1)) w +
          ∑ r : Fin m, (𝒜        (p (Fin.castSucc r) : ℝ) : ℂ) *
            G k p b c (𝒶               t (Fin.succ r) (t (Fin.succ r) + 1)) w := by
      funext w; exact (hasDerivAt_G k p b c t w).deriv
    rw [hderiv_eq]
    have hcd0 : ContDiffAt ℂ (s : ℕ) (fun w => ((t 0 + 1 : ℕ) : ℂ) * G k p b c (𝒶               t 0 (t 0 + 1)) w) z :=
      ((differentiable_const _).mul (G_differentiable k p b c _)).contDiff.contDiffAt
    have hcd_r : ∀ r : Fin m, ContDiffAt ℂ (s : ℕ)
        (fun w => (𝒜        (p (Fin.castSucc r) : ℝ) : ℂ) *
          G k p b c (𝒶               t (Fin.succ r) (t (Fin.succ r) + 1)) w) z := fun r =>
      ((differentiable_const _).mul (G_differentiable k p b c _)).contDiff.contDiffAt
    have hcd_sum : ContDiffAt ℂ (s : ℕ)
        (fun w => ∑ r : Fin m, (𝒜        (p (Fin.castSucc r) : ℝ) : ℂ) *
          G k p b c (𝒶               t (Fin.succ r) (t (Fin.succ r) + 1)) w) z :=
      ContDiffAt.sum fun r _ => hcd_r r
    rw [iteratedDeriv_fun_add hcd0 hcd_sum, iteratedDeriv_const_mul_field,
      iteratedDeriv_fun_sum (fun r _ => hcd_r r)]
    simp_rw [iteratedDeriv_const_mul_field]
    have hsum_upd : ∀ j : Fin (m + 1), (∑ i, 𝒶               t j (t j + 1) i) = (∑ i, t i) + 1 := by
      intro j
      rw [← 𝔗                    𝓑           _ (𝒸               j),
        ← 𝔗                    𝓑           t (𝒸               j)]
      simp only [𝔱                   ]
      have hrest : ∑ i ∈ 𝓑.erase           j, 𝒶               t j (t j + 1) i =
          ∑ i ∈ 𝓑.erase           j, t i :=
        𝒩                rfl fun i hi => 𝔇                     (𝓦                      hi) _ t
      rw [hrest]; omega
    have hbase_eq : ∀ j : Fin (m + 1),
        (((∑ i, 𝒶               t j (t j + 1) i) + s + 1 : ℕ) : ℝ) + αm =
        (((∑ i, t i) + (s + 1) + 1 : ℕ) : ℝ) + αm := by
      intro j; rw [hsum_upd j]; push_cast; ring
    have hih_j : ∀ j : Fin (m + 1),
        ‖iteratedDeriv s (G k p b c (𝒶               t j (t j + 1))) z‖ ≤
        ((((∑ i, t i) + (s + 1) + 1 : ℕ) : ℝ) + αm) ^ s * Emax := by
      intro j
      rw [← hbase_eq j]
      exact ih (𝒶               t j (t j + 1)) (fun u hu => hG u (by rw [hu, hsum_upd j]; omega))
    have ht0_le : (t 0 : ℝ) ≤ ∑ i : Fin (m + 1), (t i : ℝ) :=
      𝓩                    (fun _ _ => 𝒦               _) (𝒸               (0 : Fin (m + 1)))
    calc ‖((t 0 + 1 : ℕ) : ℂ) * iteratedDeriv s (G k p b c (𝒶               t 0 (t 0 + 1))) z +
            ∑ r : Fin m, (𝒜        (p (Fin.castSucc r) : ℝ) : ℂ) *
              iteratedDeriv s (G k p b c (𝒶               t (Fin.succ r) (t (Fin.succ r) + 1))) z‖
        ≤ ‖((t 0 + 1 : ℕ) : ℂ) * iteratedDeriv s (G k p b c (𝒶               t 0 (t 0 + 1))) z‖ +
            ∑ r : Fin m, ‖(𝒜        (p (Fin.castSucc r) : ℝ) : ℂ) *
              iteratedDeriv s (G k p b c (𝒶               t (Fin.succ r) (t (Fin.succ r) + 1))) z‖ :=
          le_trans (norm_add_le _ _) (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ ((t 0 + 1 : ℕ) : ℝ) * (((((∑ i, t i) + (s + 1) + 1 : ℕ) : ℝ) + αm) ^ s * Emax) +
            ∑ r : Fin m, 𝒜        (p (Fin.castSucc r) : ℝ) *
              (((((∑ i, t i) + (s + 1) + 1 : ℕ) : ℝ) + αm) ^ s * Emax) := by
          apply add_le_add
          · rw [norm_mul, 𝒻                   ]
            exact mul_le_mul_of_nonneg_left (hih_j 0) (𝒦               _)
          · apply 𝒽                
            intro r _
            have hlog0 : 0 ≤ 𝒜        (p (Fin.castSucc r) : ℝ) :=
              𝒾               (by exact_mod_cast (hp (Fin.castSucc r)).one_lt.le)
            rw [norm_mul, 𝕂                , 𝖉                   hlog0]
            exact mul_le_mul_of_nonneg_left (hih_j (Fin.succ r)) hlog0
      _ = (((t 0 + 1 : ℕ) : ℝ) + αm) * (((((∑ i, t i) + (s + 1) + 1 : ℕ) : ℝ) + αm) ^ s * Emax) := by
          rw [← 𝓷             ]; ring
      _ ≤ ((((∑ i, t i) + (s + 1) + 1 : ℕ) : ℝ) + αm) *
            (((((∑ i, t i) + (s + 1) + 1 : ℕ) : ℝ) + αm) ^ s * Emax) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          push_cast; linarith
      _ = ((((∑ i, t i) + (s + 1) + 1 : ℕ) : ℝ) + αm) ^ (s + 1) * Emax := by
          rw [pow_succ']; ring

lemma norm_G_le {L₀ L m k T₀ : ℕ} (hk : 0 < k)
    (p : Fin (m + 1) → ℕ) (hp : ∀ i, (p i).Prime)
    {b : Fin (m + 1) → ℤ} (hbn : 0 < b (Fin.last m)) (hble : ∀ i, |b i| ≤ b (Fin.last m))
    (c : Idx L₀ L m → ℤ) {Cmax : ℝ} (hCmax : ∀ idx, |(c idx : ℝ)| ≤ Cmax) (hC0 : 0 ≤ Cmax)
    {t : Fin (m + 1) → ℕ} (ht : ∑ i, t i ≤ T₀)
    {z : ℂ} {R : ℝ} (hR : ‖z‖ ≤ R) :
    ‖G k p b c t z‖ ≤
      (𝒲            (Idx L₀ L m) : ℝ) * Cmax *
      ((𝒞        1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)) *
      ((2 * (L : ℝ) + 1) ^ T₀) *
      𝒞        (2 * (L : ℝ) * (∑ r : Fin m, 𝒜        (p (Fin.castSucc r) : ℝ)) * R) := by
  have hR0 : 0 ≤ R := le_trans (norm_nonneg z) hR
  unfold G
  refine le_trans (norm_sum_le _ _) ?_
  calc ∑ idx : Idx L₀ L m,
        ‖(c idx : ℂ) *
          ((𝒥                     (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval z *
          (∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))) *
          𝓌           (z * ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (𝒜        (p (Fin.castSucc r) : ℝ) : ℂ))‖
      ≤ ∑ _idx : Idx L₀ L m,
          Cmax * ((𝒞        1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)) *
          ((2 * (L : ℝ) + 1) ^ T₀) *
          𝒞        (2 * (L : ℝ) * (∑ r : Fin m, 𝒜        (p (Fin.castSucc r) : ℝ)) * R) := by
        apply 𝒽                
        intro idx _
        rw [norm_mul, norm_mul, norm_mul]
        have h1 : ‖(c idx : ℂ)‖ ≤ Cmax := by
          rw [𝔓                   ]; exact hCmax idx
        have h2 : ‖((𝒥                     (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval z‖ ≤
            (𝒞        1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k) :=
          norm_eval_hasseDeriv_feldmanPoly_le hk (𝓅.mp               idx.1.isLt) z hR
        have h3 : ‖∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))‖ ≤
            (2 * (L : ℝ) + 1) ^ T₀ := by
          rw [norm_prod]
          calc ∏ r : Fin m, ‖((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))‖
              ≤ ∏ r : Fin m, (2 * (L : ℝ) + 1) ^ (t (Fin.succ r)) := by
                apply 𝓐                   (fun _ _ => norm_nonneg _)
                intro r _
                rw [norm_pow, 𝓶                   ]
                apply pow_le_pow_left₀ (abs_nonneg _)
                linarith [abs_gammaRat_le hbn hble idx r]
            _ = (2 * (L : ℝ) + 1) ^ (∑ r : Fin m, t (Fin.succ r)) := by
                rw [𝓚                         ]
            _ ≤ (2 * (L : ℝ) + 1) ^ T₀ := by
                apply pow_le_pow_right₀ (by have : (0 : ℝ) ≤ (L : ℝ) := 𝒦               L; linarith)
                have hsum_split : ∑ i : Fin (m + 1), t i = t 0 + ∑ r : Fin m, t (Fin.succ r) :=
                  Fin.sum_univ_succ t
                omega
        have h4 : ‖𝓌           (z * ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (𝒜        (p (Fin.castSucc r) : ℝ) : ℂ))‖ ≤
            𝒞        (2 * (L : ℝ) * (∑ r : Fin m, 𝒜        (p (Fin.castSucc r) : ℝ)) * R) := by
          rw [ņ               ]
          apply 𝒹.mpr              
          refine le_trans (ľ                  _) ?_
          rw [norm_mul]
          have hsum_norm : ‖∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (𝒜        (p (Fin.castSucc r) : ℝ) : ℂ)‖ ≤
              2 * (L : ℝ) * ∑ r : Fin m, 𝒜        (p (Fin.castSucc r) : ℝ) := by
            refine le_trans (norm_sum_le _ _) ?_
            rw [𝒿             ]
            apply 𝒽                
            intro r _
            have hlog0 : 0 ≤ 𝒜        (p (Fin.castSucc r) : ℝ) :=
              𝒾               (by exact_mod_cast (hp (Fin.castSucc r)).one_lt.le)
            rw [norm_mul, 𝓶                   , 𝕂                , 𝖉                   hlog0]
            exact mul_le_mul_of_nonneg_right (abs_gammaRat_le hbn hble idx r) hlog0
          calc ‖z‖ * ‖∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (𝒜        (p (Fin.castSucc r) : ℝ) : ℂ)‖
              ≤ R * (2 * (L : ℝ) * ∑ r : Fin m, 𝒜        (p (Fin.castSucc r) : ℝ)) :=
                mul_le_mul hR hsum_norm (norm_nonneg _) hR0
            _ = 2 * (L : ℝ) * (∑ r : Fin m, 𝒜        (p (Fin.castSucc r) : ℝ)) * R := by ring
        have h12 := mul_le_mul h1 h2 (norm_nonneg _) hC0
        have h123 := mul_le_mul h12 h3 (norm_nonneg _) (by positivity)
        exact mul_le_mul h123 h4 (norm_nonneg _) (by positivity)
    _ = (𝒲            (Idx L₀ L m) : ℝ) * Cmax *
        ((𝒞        1 * (R + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)) *
        ((2 * (L : ℝ) + 1) ^ T₀) *
        𝒞        (2 * (L : ℝ) * (∑ r : Fin m, 𝒜        (p (Fin.castSucc r) : ℝ)) * R) := by
        rw [𝓔               , 𝔐               , nsmul_eq_mul]; ring

lemma norm_G_sub_Psi_le {L₀ L m k T₀ : ℕ} (hk : 0 < k)
    (p : Fin (m + 1) → ℕ) (hp : ∀ i, (p i).Prime)
    {b : Fin (m + 1) → ℤ} (hbn : 0 < b (Fin.last m)) (hble : ∀ i, |b i| ≤ b (Fin.last m))
    (c : Idx L₀ L m → ℤ) {Cmax : ℝ} (hCmax : ∀ idx, |(c idx : ℝ)| ≤ Cmax) (hC0 : 0 ≤ Cmax)
    {t : Fin (m + 1) → ℕ} (ht : ∑ i, t i ≤ T₀) (s : ℕ)
    (hsmall : (s : ℝ) * (L : ℝ) *
      (|∑ i : Fin (m + 1), (b i : ℝ) * 𝒜        (p i : ℝ)| / (b (Fin.last m) : ℝ)) ≤ 1) :
    ‖G k p b c t (s : ℂ) - ((Psi k p b c t s : ℚ) : ℂ)‖ ≤
      2 * (s : ℝ) * (L : ℝ) *
      (|∑ i : Fin (m + 1), (b i : ℝ) * 𝒜        (p i : ℝ)| / (b (Fin.last m) : ℝ)) *
      (𝒲            (Idx L₀ L m) : ℝ) * Cmax *
      ((𝒞        1 * ((s : ℝ) + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)) *
      ((2 * (L : ℝ) + 1) ^ T₀) *
      𝒞        ((L : ℝ) * (∑ i : Fin (m + 1), 𝒜        (p i : ℝ)) * (s : ℝ)) := by
  set Λ : ℝ := ∑ i : Fin (m + 1), (b i : ℝ) * 𝒜        (p i : ℝ)
  set Λ' : ℝ := Λ / (b (Fin.last m) : ℝ)
  have hbnR : (0 : ℝ) < (b (Fin.last m) : ℝ) := by exact_mod_cast hbn
  have hΛ'abs : |Λ'| = |Λ| / (b (Fin.last m) : ℝ) := by
    rw [abs_div, abs_of_pos hbnR]
  have hlin : ∑ r : Fin m, (betaRat b r : ℝ) * 𝒜        (p (Fin.castSucc r) : ℝ) =
      𝒜        (p (Fin.last m) : ℝ) - Λ' := by
    have hsplit : Λ = (∑ r : Fin m, (b (Fin.castSucc r) : ℝ) * 𝒜        (p (Fin.castSucc r) : ℝ)) +
        (b (Fin.last m) : ℝ) * 𝒜        (p (Fin.last m) : ℝ) := Fin.sum_univ_castSucc _
    have h1 : Λ' = (∑ r : Fin m, (b (Fin.castSucc r) : ℝ) / (b (Fin.last m) : ℝ) *
          𝒜        (p (Fin.castSucc r) : ℝ)) + 𝒜        (p (Fin.last m) : ℝ) := by
      dsimp only [Λ']
      rw [hsplit, add_div, 𝔶             , mul_div_cancel_left₀ _ hbnR.ne']
      congr 1; apply 𝒩                rfl; intro r _; ring
    have h2 : ∑ r : Fin m, (betaRat b r : ℝ) * 𝒜        (p (Fin.castSucc r) : ℝ) =
        -(∑ r : Fin m, (b (Fin.castSucc r) : ℝ) / (b (Fin.last m) : ℝ) *
          𝒜        (p (Fin.castSucc r) : ℝ)) := by
      rw [← 𝔫                     ]
      apply 𝒩                rfl
      intro r _; unfold betaRat; push_cast; ring
    linarith
  have heval_C : ∀ (P : Polynomial ℚ),
      (P.map (algebraMap ℚ ℂ)).eval (s : ℂ) = ((P.eval (s : ℚ) : ℚ) : ℂ) := by
    intro P
    rw [𝓃                           , 𝓃                           , 𝔴           ]
    have hdeg : (P.map (algebraMap ℚ ℂ)).natDegree = P.natDegree :=
      𝓱                                        𝔥                  P
    rw [hdeg]
    apply 𝒩                rfl
    intro j _
    rw [𝔍                   , 𝔡           , 𝔟           , 𝓼               ]
    rfl
  unfold G Psi
  rw [𝔴           , ← 𝓯                     ]
  refine le_trans (norm_sum_le _ _) ?_
  calc ∑ idx : Idx L₀ L m,
        ‖(c idx : ℂ) *
            ((𝒥                     (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval (s : ℂ) *
            (∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))) *
            𝓌           ((s : ℂ) * ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (𝒜        (p (Fin.castSucc r) : ℝ) : ℂ)) -
          (((c idx : ℚ) *
            (𝒥                     (t 0) (feldmanPoly k idx.1.val)).eval (s : ℚ) *
            (∏ r : Fin m, (gammaRat b idx r) ^ (t (Fin.succ r))) *
            (∏ i : Fin (m + 1), ((p i : ℚ) ^ (idx.2 i).val) ^ s) : ℚ) : ℂ)‖
      ≤ ∑ _idx : Idx L₀ L m,
          2 * (s : ℝ) * (L : ℝ) * |Λ'| * Cmax *
          ((𝒞        1 * ((s : ℝ) + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)) *
          ((2 * (L : ℝ) + 1) ^ T₀) *
          𝒞        ((L : ℝ) * (∑ i : Fin (m + 1), 𝒜        (p i : ℝ)) * (s : ℝ)) := by
        apply 𝒽                
        intro idx _
        have hcast_term :
            (((c idx : ℚ) *
              (𝒥                     (t 0) (feldmanPoly k idx.1.val)).eval (s : ℚ) *
              (∏ r : Fin m, (gammaRat b idx r) ^ (t (Fin.succ r))) *
              (∏ i : Fin (m + 1), ((p i : ℚ) ^ (idx.2 i).val) ^ s) : ℚ) : ℂ) =
            (c idx : ℂ) *
              ((𝒥                     (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval (s : ℂ) *
              (∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))) *
              (∏ i : Fin (m + 1), ((p i : ℂ) ^ (idx.2 i).val) ^ s) := by
          rw [heval_C]
          push_cast
          rfl
        rw [hcast_term, ← mul_sub]
        have hexp_split :
            𝓌           ((s : ℂ) * ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (𝒜        (p (Fin.castSucc r) : ℝ) : ℂ)) =
            (∏ i : Fin (m + 1), ((p i : ℂ) ^ (idx.2 i).val) ^ s) *
              𝓌           (-((s : ℝ) * ((idx.2 (Fin.last m)).val : ℝ) * Λ' : ℝ)) := by
          have hsum_real :
              (s : ℝ) * (∑ r : Fin m, (gammaRat b idx r : ℝ) * 𝒜        (p (Fin.castSucc r) : ℝ)) =
              (∑ i : Fin (m + 1), ((s : ℝ) * ((idx.2 i).val : ℝ) * 𝒜        (p i : ℝ))) +
                (-((s : ℝ) * ((idx.2 (Fin.last m)).val : ℝ) * Λ')) := by
            have h1 : ∑ r : Fin m, (gammaRat b idx r : ℝ) * 𝒜        (p (Fin.castSucc r) : ℝ) =
                (∑ r : Fin m, ((idx.2 (Fin.castSucc r)).val : ℝ) * 𝒜        (p (Fin.castSucc r) : ℝ)) +
                ((idx.2 (Fin.last m)).val : ℝ) * (𝒜        (p (Fin.last m) : ℝ) - Λ') := by
              rw [← hlin, 𝒿             , ← 𝓰                     ]
              apply 𝒩                rfl
              intro r _; unfold gammaRat; push_cast; ring
            rw [h1, Fin.sum_univ_castSucc, mul_add, 𝒿             ]
            have h2 : ∑ r : Fin m, (s : ℝ) * (((idx.2 (Fin.castSucc r)).val : ℝ) * 𝒜        (p (Fin.castSucc r) : ℝ)) =
                ∑ r : Fin m, (s : ℝ) * ((idx.2 (Fin.castSucc r)).val : ℝ) * 𝒜        (p (Fin.castSucc r) : ℝ) :=
              𝒩                rfl fun r _ => by ring
            rw [h2]; ring
          have hsum_C :
              (s : ℂ) * ∑ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) * (𝒜        (p (Fin.castSucc r) : ℝ) : ℂ) =
              ((∑ i : Fin (m + 1), ((s : ℝ) * ((idx.2 i).val : ℝ) * 𝒜        (p i : ℝ)) : ℝ) : ℂ) +
                ((-((s : ℝ) * ((idx.2 (Fin.last m)).val : ℝ) * Λ') : ℝ) : ℂ) := by
            have hcast1 : ((s : ℝ) * (∑ r : Fin m, (gammaRat b idx r : ℝ) * 𝒜        (p (Fin.castSucc r) : ℝ)) : ℝ) =
                (∑ i : Fin (m + 1), ((s : ℝ) * ((idx.2 i).val : ℝ) * 𝒜        (p i : ℝ))) +
                  (-((s : ℝ) * ((idx.2 (Fin.last m)).val : ℝ) * Λ')) := hsum_real
            have hcastC := congr_arg (𝖑             ) hcast1
            simpa [𝕽                 , Ł                 , Ń                 , 𝕾                 ,
              ŀ                     , Ŀ                     ] using hcastC
          rw [hsum_C, ň              ]
          congr 1
          · rw [𝕽                 , Ň              ]
            apply 𝓒                 rfl
            intro i _
            have hpi : (0 : ℝ) < (p i : ℝ) := by exact_mod_cast (hp i).pos
            have hreal_pow : 𝒞        ((s : ℝ) * ((idx.2 i).val : ℝ) * 𝒜        (p i : ℝ)) =
                ((p i : ℝ) ^ (idx.2 i).val) ^ s := by
              rw [← pow_mul, mul_comm (idx.2 i).val s, ← 𝓻           ,
                𝓊               , 𝓋            hpi]
            have hC := congr_arg 𝖑              hreal_pow
            simpa [ł                 ] using hC
          · rw [𝕾                 ]
        rw [hexp_split, show (∏ i : Fin (m + 1), ((p i : ℂ) ^ (idx.2 i).val) ^ s) *
              𝓌           (-((s : ℝ) * ((idx.2 (Fin.last m)).val : ℝ) * Λ' : ℝ)) -
              (∏ i : Fin (m + 1), ((p i : ℂ) ^ (idx.2 i).val) ^ s) =
            (∏ i : Fin (m + 1), ((p i : ℂ) ^ (idx.2 i).val) ^ s) *
              (𝓌           (-((s : ℝ) * ((idx.2 (Fin.last m)).val : ℝ) * Λ' : ℝ)) - 1) by ring]
        rw [norm_mul, norm_mul, norm_mul, norm_mul]
        have h1 : ‖(c idx : ℂ)‖ ≤ Cmax := by rw [𝔓                   ]; exact hCmax idx
        have h2 : ‖((𝒥                     (t 0) (feldmanPoly k idx.1.val)).map (algebraMap ℚ ℂ)).eval (s : ℂ)‖ ≤
            (𝒞        1 * ((s : ℝ) + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k) :=
          norm_eval_hasseDeriv_feldmanPoly_le hk (𝓅.mp               idx.1.isLt) (s : ℂ)
            (by rw [𝒻                   ])
        have h3 : ‖∏ r : Fin m, ((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))‖ ≤
            (2 * (L : ℝ) + 1) ^ T₀ := by
          rw [norm_prod]
          calc ∏ r : Fin m, ‖((gammaRat b idx r : ℚ) : ℂ) ^ (t (Fin.succ r))‖
              ≤ ∏ r : Fin m, (2 * (L : ℝ) + 1) ^ (t (Fin.succ r)) := by
                apply 𝓐                   (fun _ _ => norm_nonneg _)
                intro r _
                rw [norm_pow, 𝓶                   ]
                apply pow_le_pow_left₀ (abs_nonneg _)
                linarith [abs_gammaRat_le hbn hble idx r]
            _ = (2 * (L : ℝ) + 1) ^ (∑ r : Fin m, t (Fin.succ r)) := by
                rw [𝓚                         ]
            _ ≤ (2 * (L : ℝ) + 1) ^ T₀ := by
                apply pow_le_pow_right₀ (by have : (0 : ℝ) ≤ (L : ℝ) := 𝒦               L; linarith)
                have hsum_split : ∑ i : Fin (m + 1), t i = t 0 + ∑ r : Fin m, t (Fin.succ r) :=
                  Fin.sum_univ_succ t
                omega
        have h4 : ‖∏ i : Fin (m + 1), ((p i : ℂ) ^ (idx.2 i).val) ^ s‖ ≤
            𝒞        ((L : ℝ) * (∑ i : Fin (m + 1), 𝒜        (p i : ℝ)) * (s : ℝ)) := by
          rw [norm_prod, 𝒿             , 𝓷             , 𝖚           ]
          apply 𝓐                   (fun _ _ => norm_nonneg _)
          intro i _
          have hpi : (0 : ℝ) < (p i : ℝ) := by exact_mod_cast (hp i).pos
          have hlog0 : 0 ≤ 𝒜        (p i : ℝ) := 𝒾               (by exact_mod_cast (hp i).one_lt.le)
          have hli : ((idx.2 i).val : ℝ) ≤ (L : ℝ) := by
            exact_mod_cast 𝓅.mp               (idx.2 i).isLt
          rw [norm_pow, norm_pow, 𝒻                   ]
          calc ((p i : ℝ) ^ (idx.2 i).val) ^ s
              = 𝒞        (((idx.2 i).val : ℝ) * 𝒜        (p i : ℝ) * (s : ℝ)) := by
                rw [← pow_mul, mul_comm (idx.2 i).val s, mul_comm _ (s : ℝ), ← mul_assoc,
                  ← 𝓻           , 𝓊               , 𝓋            hpi]
            _ ≤ 𝒞        ((L : ℝ) * 𝒜        (p i : ℝ) * (s : ℝ)) := by
                apply 𝒹.mpr              
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hli hlog0) (𝒦               _)
        have h5 : ‖𝓌           (-((s : ℝ) * ((idx.2 (Fin.last m)).val : ℝ) * Λ' : ℝ)) - 1‖ ≤
            2 * (s : ℝ) * (L : ℝ) * |Λ'| := by
          have hln : ((idx.2 (Fin.last m)).val : ℝ) ≤ (L : ℝ) := by
            exact_mod_cast 𝓅.mp               (idx.2 (Fin.last m)).isLt
          have hnorm_arg : ‖(-((s : ℝ) * ((idx.2 (Fin.last m)).val : ℝ) * Λ' : ℝ) : ℂ)‖ ≤
              (s : ℝ) * (L : ℝ) * |Λ'| := by
            rw [norm_neg, 𝕂                , 𝕕               , abs_mul, abs_mul,
              abs_of_nonneg (𝒦               _), abs_of_nonneg (𝒦               _)]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hln (𝒦               _)) (abs_nonneg _)
          have hle1 : ‖(-((s : ℝ) * ((idx.2 (Fin.last m)).val : ℝ) * Λ' : ℝ) : ℂ)‖ ≤ 1 := by
            refine le_trans hnorm_arg ?_
            rw [hΛ'abs]; exact hsmall
          have hexp_err := Ņ                           hle1
          have h2mul := mul_le_mul_of_nonneg_left hnorm_arg (by norm_num : (0 : ℝ) ≤ 2)
          linarith
        have ha := mul_le_mul h1 h2 (norm_nonneg _) hC0
        have hb := mul_le_mul ha h3 (norm_nonneg _) (by positivity)
        have hc := mul_le_mul hb h4 (norm_nonneg _) (by positivity)
        have hd := mul_le_mul hc h5 (norm_nonneg _) (by positivity)
        linarith
    _ = 2 * (s : ℝ) * (L : ℝ) * (|Λ| / (b (Fin.last m) : ℝ)) *
        (𝒲            (Idx L₀ L m) : ℝ) * Cmax *
        ((𝒞        1 * ((s : ℝ) + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)) *
        ((2 * (L : ℝ) + 1) ^ T₀) *
        𝒞        ((L : ℝ) * (∑ i : Fin (m + 1), 𝒜        (p i : ℝ)) * (s : ℝ)) := by
        rw [𝓔               , 𝔐               , nsmul_eq_mul, hΛ'abs]; ring

lemma prime_pow_prod_injective {n L : ℕ} {p : Fin n → ℕ} (hp_pr : ∀ i, (p i).Prime)
    (hp_inj : 𝓧                  p) :
    𝓧                  (fun μ : Fin n → Fin (L + 1) => ∏ i : Fin n, p i ^ (μ i).val) := by
  intro μ₁ μ₂ heq
  funext i
  ext
  have h1 := congr_arg (fun x => x.factorization (p i)) heq
  have hfac : ∀ μ : Fin n → Fin (L + 1),
      (∏ j : Fin n, p j ^ (μ j).val).factorization (p i) = (μ i).val := by
    intro μ
    rw [Nat.factorization_prod (fun j _ => pow_ne_zero _ (hp_pr j).ne_zero), Finsupp.finsetSum_apply]
    rw [𝓍                    i]
    · rw [𝕿                    , Finsupp.smul_apply, smul_eq_mul,
        (hp_pr i).factorization_self, mul_one]
    · intro j _ hji
      rw [𝕿                    , Finsupp.smul_apply, smul_eq_mul]
      have hne : p i ≠ p j := fun h => hji (hp_inj h).symm
      rw [(hp_pr j).factorization, Finsupp.single_eq_of_ne hne, mul_zero]
    · intro hnot; exact False.elim (hnot (𝒸               i))
  rw [hfac μ₁, hfac μ₂] at h1
  exact h1

/- Section 7: Core Baker–Feldman Lower Bound for Fixed Ordered Primes -/

lemma real_log_thirty_one_div_two_ge_two : (2 : ℝ) ≤ 𝒜        (31 / 2 : ℝ) := by
  rw [𝔮                      (by norm_num)]
  have hexp1 : 𝒞        1 < 2.72 := lt_trans 𝕄                  (by norm_num)
  have hexp2 : 𝒞        2 = 𝒞        1 * 𝒞        1 := by
    rw [← 𝓆           ]; norm_num
  have hexp_pos : 0 < 𝒞        1 := 𝔛            1
  rw [hexp2]
  nlinarith

lemma real_log_le_self_of_pos {x : ℝ} (hx : 0 < x) : 𝒜        x ≤ x := by
  have := 𝕤                          hx
  linarith

lemma real_log_le_two_sqrt {x : ℝ} (hx : 0 < x) : 𝒜        x ≤ 2 * 𝔔         x := by
  have hs_pos : 0 < 𝔔         x := Real.sqrt_pos.mpr hx
  have hsq : 𝔔         x ^ 2 = x := Real.sq_sqrt hx.le
  have hlog : 𝒜        x = 𝒜        (𝔔         x ^ 2) := by rw [hsq]
  rw [hlog, 𝓓           ]
  push_cast
  linarith [real_log_le_self_of_pos hs_pos]

/- Modular helpers for `baker_feldman_core` -/

lemma baker_matrix_entry_bound {m L₀ L k T₀ c_h c₀ : ℕ}
    (hk_pos : 0 < k) (hL₀_eq : L₀ = c₀ * k)
    (p : Fin (m + 1) → ℕ) (hp_pr : ∀ i, (p i).Prime)
    {b : Fin (m + 1) → ℤ} (hbn_pos : 0 < b (Fin.last m)) (hb_le : ∀ i, |b i| ≤ b (Fin.last m))
    {α : ℝ} (hα_ge : ∑ i : Fin (m + 1), 𝒜        (p i : ℝ) ≤ α)
    (hlog2L : 𝒜        (2 * (L : ℝ) + 1) + 1 ≤ (0.5 : ℝ) * (k : ℝ))
    (hD_lt_k1 : 𝒜        (b (Fin.last m) : ℝ) < (k : ℝ) + 1)
    {s : ℕ} (hs_le : s ≤ c_h * k)
    {t : Fin (m + 1) → ℕ} (ht_sum : ∑ i : Fin (m + 1), t i ≤ T₀)
    (idx : Idx L₀ L m) (z : ℤ)
    (hz : (z : ℚ) =
      ((𝒵           k : ℚ) ^ (t 0)) *
      ((b (Fin.last m) : ℚ) ^ (∑ r : Fin m, t (Fin.succ r))) *
      ((𝒥                     (t 0) (feldmanPoly k idx.1.val)).eval (s : ℚ) *
        (∏ r : Fin m, (gammaRat b idx r) ^ (t (Fin.succ r))) *
        (∏ i : Fin (m + 1), ((p i : ℚ) ^ (idx.2 i).val) ^ s))) :
    |(z : ℝ)| ≤ 𝒞        ((7.5 * (T₀ : ℝ) +
      ((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * ((c_h : ℝ) + 2)) +
      α * (L : ℝ) * (c_h : ℝ)) * (k : ℝ)) := by
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hbnR_pos : (0 : ℝ) < (b (Fin.last m) : ℝ) := by exact_mod_cast hbn_pos
  have hbnR_ge1 : (1 : ℝ) ≤ (b (Fin.last m) : ℝ) := by exact_mod_cast hbn_pos
  have hcast := congr_arg (𝔭        (K := ℝ)) hz
  simp only [Rat.cast_intCast, 𝔡           , 𝔟           , 𝓼               , Rat.cast_prod] at hcast
  rw [hcast, abs_mul, abs_mul, abs_mul, abs_mul]
  have ht_split : t 0 + ∑ r : Fin m, t (Fin.succ r) ≤ T₀ := by
    rwa [Fin.sum_univ_succ] at ht_sum
  have ht0_le : t 0 ≤ T₀ := by omega
  have htr_le : ∑ r : Fin m, t (Fin.succ r) ≤ T₀ := by omega
  have hb1 : |((𝒵           k : ℝ) ^ (t 0))| ≤ 𝒞        (6 * (T₀ : ℝ) * (k : ℝ)) := by
    rw [abs_of_nonneg (by positivity)]
    calc (𝒵           k : ℝ) ^ (t 0)
        ≤ (𝒞        (6 * (k : ℝ))) ^ (t 0) :=
          pow_le_pow_left₀ (𝒦               _) (lcmUpto_le_exp k) _
      _ = 𝒞        ((t 0 : ℝ) * (6 * (k : ℝ))) := by rw [← 𝓊               ]
      _ ≤ 𝒞        (6 * (T₀ : ℝ) * (k : ℝ)) := by
          apply 𝒹.mpr              
          have : (t 0 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast ht0_le
          nlinarith
  have hb2 : |𝔭        ((𝒥                     (t 0) (feldmanPoly k idx.1.val)).eval (s : ℚ))| ≤
      𝒞        (((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * ((c_h : ℝ) + 2)) * (k : ℝ)) := by
    set P := 𝒥                     (t 0) (feldmanPoly k idx.1.val)
    have heval_C : (P.map (algebraMap ℚ ℂ)).eval (s : ℂ) = ((P.eval (s : ℚ) : ℚ) : ℂ) := by
      rw [𝓃                           , 𝓃                           , 𝔴           ]
      have hdeg : (P.map (algebraMap ℚ ℂ)).natDegree = P.natDegree :=
        𝓱                                        𝔥                  P
      rw [hdeg]
      apply 𝒩                rfl; intro j _
      rw [𝔍                   , 𝔡           , 𝔟           , 𝓼               ]; rfl
    have hnorm_eq : |𝔭        (P.eval (s : ℚ))| = ‖(P.map (algebraMap ℚ ℂ)).eval (s : ℂ)‖ := by
      rw [heval_C, 𝓶                   ]
    rw [hnorm_eq]
    have hsR : ‖(s : ℂ)‖ ≤ ((c_h * k : ℕ) : ℝ) := by
      rw [𝒻                   ]; exact_mod_cast hs_le
    refine le_trans (norm_eval_hasseDeriv_feldmanPoly_le hk_pos (𝓅.mp               idx.1.isLt) _ hsR) ?_
    have hbase_le : 𝒞        1 * (((c_h * k : ℕ) : ℝ) + 1 + (k : ℝ)) / (k : ℝ) ≤
        𝒞        1 * ((c_h : ℝ) + 2) := by
      rw [div_le_iff₀ hkR_pos]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have he0 : 0 < 𝒞        1 := 𝔛            1
      push_cast; nlinarith
    have hpos_b : 0 < 𝒞        1 * ((c_h : ℝ) + 2) := by positivity
    calc (𝒞        1 * (((c_h * k : ℕ) : ℝ) + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)
        ≤ (𝒞        1 * ((c_h : ℝ) + 2)) ^ (L₀ + k) :=
          pow_le_pow_left₀ (by positivity) hbase_le _
      _ = 𝒞        (((L₀ + k : ℕ) : ℝ) * 𝒜        (𝒞        1 * ((c_h : ℝ) + 2))) := by
          rw [𝓊               , 𝓋            hpos_b]
      _ = 𝒞        (((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * ((c_h : ℝ) + 2)) * (k : ℝ)) := by
          rw [hL₀_eq]; push_cast; ring_nf
  have hb3 : |((b (Fin.last m) : ℝ) ^ (∑ r : Fin m, t (Fin.succ r)))| *
      |∏ r : Fin m, ((gammaRat b idx r : ℝ) ^ (t (Fin.succ r)))| ≤
      𝒞        ((1.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
    rw [← abs_mul, ← 𝓚                         , ← 𝓫                      , Finset.abs_prod]
    calc ∏ r : Fin m, |(b (Fin.last m) : ℝ) ^ (t (Fin.succ r)) *
            (gammaRat b idx r : ℝ) ^ (t (Fin.succ r))|
        ≤ ∏ r : Fin m, (2 * (b (Fin.last m) : ℝ) * (L : ℝ) + 1) ^ (t (Fin.succ r)) := by
          apply 𝓐                   (fun _ _ => abs_nonneg _)
          intro r _
          rw [← mul_pow, abs_pow, abs_mul, abs_of_pos hbnR_pos]
          apply pow_le_pow_left₀ (by positivity)
          have := abs_gammaRat_le hbn_pos hb_le idx r
          nlinarith
      _ = (2 * (b (Fin.last m) : ℝ) * (L : ℝ) + 1) ^ (∑ r : Fin m, t (Fin.succ r)) :=
          𝓚                          _ _ _
      _ ≤ (2 * (b (Fin.last m) : ℝ) * (L : ℝ) + 1) ^ T₀ := by
          apply pow_le_pow_right₀ _ htr_le
          have : 0 ≤ 2 * (b (Fin.last m) : ℝ) * (L : ℝ) := by positivity
          linarith
      _ ≤ ((b (Fin.last m) : ℝ) * (2 * (L : ℝ) + 1)) ^ T₀ := by
          apply pow_le_pow_left₀ (by positivity); nlinarith
      _ = 𝒞        ((T₀ : ℝ) * (𝒜        (b (Fin.last m) : ℝ) + 𝒜        (2 * (L : ℝ) + 1))) := by
          rw [𝓊               , 𝓆           , 𝓋            hbnR_pos,
            𝓋            (by positivity : (0 : ℝ) < 2 * (L : ℝ) + 1)]
      _ ≤ 𝒞        ((1.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
          apply 𝒹.mpr              
          have hsum : 𝒜        (b (Fin.last m) : ℝ) + 𝒜        (2 * (L : ℝ) + 1) ≤ (1.5 : ℝ) * (k : ℝ) := by
            linarith
          have := mul_le_mul_of_nonneg_left hsum (𝒦               T₀)
          linarith
  have hb4 : |∏ i : Fin (m + 1), (((p i : ℝ) ^ (idx.2 i).val) ^ s)| ≤
      𝒞        (α * (L : ℝ) * (c_h : ℝ) * (k : ℝ)) := by
    rw [abs_of_nonneg (Ŕ                  fun _ _ => by positivity)]
    have hs_leR : (s : ℝ) ≤ (c_h : ℝ) * (k : ℝ) := by exact_mod_cast hs_le
    calc ∏ i : Fin (m + 1), (((p i : ℝ) ^ (idx.2 i).val) ^ s)
        ≤ ∏ i : Fin (m + 1), 𝒞        ((L : ℝ) * 𝒜        (p i : ℝ) * ((c_h : ℝ) * (k : ℝ))) := by
          apply 𝓐                   (fun _ _ => by positivity)
          intro i _
          have hpi : (0 : ℝ) < (p i : ℝ) := by exact_mod_cast (hp_pr i).pos
          have hlog0 : 0 ≤ 𝒜        (p i : ℝ) := 𝒾               (by exact_mod_cast (hp_pr i).one_lt.le)
          have hli : ((idx.2 i).val : ℝ) ≤ (L : ℝ) := by
            exact_mod_cast 𝓅.mp               (idx.2 i).isLt
          rw [← pow_mul, ← 𝓋            (pow_pos hpi _), 𝓓           , 𝓻           ]
          apply 𝒹.mpr              
          have h1 : ((idx.2 i).val : ℝ) * (s : ℝ) ≤ (L : ℝ) * ((c_h : ℝ) * (k : ℝ)) :=
            mul_le_mul hli hs_leR (𝒦               _) (𝒦               _)
          have h2 := mul_le_mul_of_nonneg_right h1 hlog0
          linarith
      _ = 𝒞        ((L : ℝ) * (∑ i : Fin (m + 1), 𝒜        (p i : ℝ)) * ((c_h : ℝ) * (k : ℝ))) := by
          rw [← 𝖚           , 𝒿             , 𝓷             ]
      _ ≤ 𝒞        (α * (L : ℝ) * (c_h : ℝ) * (k : ℝ)) := by
          apply 𝒹.mpr              
          have hnn : 0 ≤ (L : ℝ) * ((c_h : ℝ) * (k : ℝ)) := by positivity
          nlinarith
  have hrearr :
      |((𝒵           k : ℝ) ^ (t 0))| *
        |((b (Fin.last m) : ℝ) ^ (∑ r : Fin m, t (Fin.succ r)))| *
        (|𝔭        ((𝒥                     (t 0) (feldmanPoly k idx.1.val)).eval (s : ℚ))| *
          |∏ r : Fin m, ((gammaRat b idx r : ℝ) ^ (t (Fin.succ r)))| *
          |∏ i : Fin (m + 1), (((p i : ℝ) ^ (idx.2 i).val) ^ s)|) =
      |((𝒵           k : ℝ) ^ (t 0))| *
        (|((b (Fin.last m) : ℝ) ^ (∑ r : Fin m, t (Fin.succ r)))| *
          |∏ r : Fin m, ((gammaRat b idx r : ℝ) ^ (t (Fin.succ r)))|) *
        |𝔭        ((𝒥                     (t 0) (feldmanPoly k idx.1.val)).eval (s : ℚ))| *
        |∏ i : Fin (m + 1), (((p i : ℝ) ^ (idx.2 i).val) ^ s)| := by ring
  rw [hrearr]
  have h13 := mul_le_mul hb1 hb3 (by positivity) (by positivity)
  have h132 := mul_le_mul h13 hb2 (abs_nonneg _) (by positivity)
  have h1324 := mul_le_mul h132 hb4 (abs_nonneg _) (by positivity)
  refine le_trans h1324 ?_
  rw [← 𝓆           , ← 𝓆           , ← 𝓆           ]
  apply 𝒹.mpr              
  ring_nf; linarith

set_option maxHeartbeats 800000 in
lemma baker_extrap_step {m L₀ L k K S T₀ c_h c₀ j : ℕ}
    (hk_pos : 0 < k) (hL1 : 1 ≤ L) (hS1 : 1 ≤ S) (hc_h1 : 1 ≤ c_h) (hjK : j + 1 ≤ K)
    (hL₀_eq : L₀ = c₀ * k) (hT₀_eq : T₀ = K * S) (hc_h_eq : c_h = 32 * K)
    (p : Fin (m + 1) → ℕ) (hp_pr : ∀ i, (p i).Prime)
    {b : Fin (m + 1) → ℤ} (hbn_pos : 0 < b (Fin.last m)) (hb_le : ∀ i, |b i| ≤ b (Fin.last m))
    (hD_le_15k : 𝒜        (b (Fin.last m) : ℝ) ≤ (1.5 : ℝ) * (k : ℝ))
    {α M₀ C_tot Cmax : ℝ} (hα_ge1 : 1 ≤ α)
    (hα_sum : ∑ i : Fin (m + 1), 𝒜        (p i : ℝ) ≤ α)
    (hαm_le : ∑ r : Fin m, 𝒜        (p (Fin.castSucc r) : ℝ) ≤ α)
    (h65α : 65 * α * (L : ℝ) ≤ (0.55 : ℝ) * (S : ℝ))
    (hM₀_eq : M₀ = 7.5 * (T₀ : ℝ) + ((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * ((c_h : ℝ) + 2)) +
        α * (L : ℝ) * (c_h : ℝ))
    (hC_tot_eq : C_tot = M₀ + 10 * (T₀ : ℝ) +
        2 * ((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) +
        α * (L : ℝ) * (2 : ℝ) ^ K * (c_h : ℝ) + 3 * (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) + 20)
    (hCtot_pos : 0 < C_tot)
    (hpoly_S_dom :
      2 * ((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) + 10 * (c_h : ℝ) ≤
        (0.8 : ℝ) * (c_h : ℝ) * (S : ℝ))
    (hT0log2L : (T₀ : ℝ) * 𝒜        (2 * (L : ℝ) + 1) ≤ (0.5 : ℝ) * (T₀ : ℝ) * (k : ℝ))
    (hlogErr :
      𝒜        (32 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (S : ℝ) *
        ((2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S) *
        (((T₀ : ℝ) + α + 1) ^ S) * (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ))) ≤ 2 * (k : ℝ))
    (hΛ'_lt : |∑ i : Fin (m + 1), (b i : ℝ) * 𝒜        (p i : ℝ)| / (b (Fin.last m) : ℝ) <
        𝒞        (-(C_tot + 2) * (k : ℝ)))
    (c : Idx L₀ L m → ℤ) (hCmax_nn : 0 ≤ Cmax) (hc_abs : ∀ idx, |(c idx : ℝ)| ≤ Cmax)
    (hUCmax : (𝒲            (Idx L₀ L m) : ℝ) * Cmax ≤ 𝒞        ((M₀ + 1) * (k : ℝ)))
    (hIH : ∀ s ∈ 𝒳          1 (2 ^ j * (c_h * k)), ∀ t : Fin (m + 1) → ℕ,
        (∑ i, t i) ≤ (K - j) * S → Psi k p b c t s = 0) :
    ∀ s ∈ 𝒳          1 (2 ^ (j + 1) * (c_h * k)), ∀ t : Fin (m + 1) → ℕ,
      (∑ i, t i) ≤ (K - (j + 1)) * S → Psi k p b c t s = 0 := by
  intro s hs t ht
  have hj_le : j ≤ K := by omega
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hLR_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
  have hbnR_pos : (0 : ℝ) < (b (Fin.last m) : ℝ) := by exact_mod_cast hbn_pos
  set h₀ : ℕ := c_h * k
  have hh₀1 : 1 ≤ h₀ := 𝓹           hc_h1 hk_pos
  set hj : ℕ := 2 ^ j * h₀
  have hhj1 : 1 ≤ hj := 𝓹           (𝖗              j 2 (by norm_num)) hh₀1
  have hs1 : 1 ≤ s := (𝒴.mp              hs).1
  have hs_hi : s ≤ 2 * hj := by
    have hmem : s ≤ 2 ^ (j + 1) * (c_h * k) := (𝒴.mp              hs).2
    have hmul : 2 ^ (j + 1) * (c_h * k) = 2 * hj := by
      dsimp only [hj, h₀]; rw [pow_succ']; ring
    exact hmul ▸ hmem
  by_cases hle_hj : s ≤ hj
  · exact hIH s (𝒴.mpr              ⟨hs1, hle_hj⟩) t
      (le_trans ht (𝓂                    S (by omega)))
  · have hs_lo : hj < s := by omega
    by_contra hPsi_ne
    have ht_le_T0 : ∑ i, t i ≤ T₀ := by
      rw [hT₀_eq]; exact le_trans ht (𝓂                    S (ą          K (j + 1)))
    set Λ'abs : ℝ := |∑ i : Fin (m + 1), (b i : ℝ) * 𝒜        (p i : ℝ)| / (b (Fin.last m) : ℝ)
    have hΛ'abs_nn : 0 ≤ Λ'abs := div_nonneg (abs_nonneg _) hbnR_pos.le
    -- 1. Liouville lower bound
    have hliouv : 𝒞        (-(7.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) ≤ |(Psi k p b c t s : ℝ)| := by
      refine le_trans ?_ (Psi_lower_of_ne_zero hk_pos p hbn_pos c t s hPsi_ne)
      rw [show -(7.5 : ℝ) * (T₀ : ℝ) * (k : ℝ) = -((7.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) by ring, 𝕶           ]
      have hlcm_pos : (0 : ℝ) < (𝒵           k : ℝ) := by exact_mod_cast 𝔙               k
      apply inv_anti₀ (by positivity)
      have ht0_le : t 0 ≤ T₀ := le_trans (𝓩                    (fun _ _ => 𝕟           _) (𝒸               0)) ht_le_T0
      have htr_le : ∑ r : Fin m, t (Fin.succ r) ≤ T₀ := by
        have := Fin.sum_univ_succ t; omega
      have h1 : (𝒵           k : ℝ) ^ (t 0) ≤ 𝒞        (6 * (T₀ : ℝ) * (k : ℝ)) := by
        calc (𝒵           k : ℝ) ^ (t 0)
            ≤ (𝒞        (6 * (k : ℝ))) ^ (t 0) :=
              pow_le_pow_left₀ (𝒦               _) (lcmUpto_le_exp k) _
          _ = 𝒞        ((t 0 : ℝ) * (6 * (k : ℝ))) := by rw [← 𝓊               ]
          _ ≤ 𝒞        (6 * (T₀ : ℝ) * (k : ℝ)) := by
              apply 𝒹.mpr              
              have hle : (t 0 : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast ht0_le
              nlinarith only [hle, hkR_pos]
      have h2 : (b (Fin.last m) : ℝ) ^ (∑ r : Fin m, t (Fin.succ r)) ≤
          𝒞        ((1.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
        calc (b (Fin.last m) : ℝ) ^ (∑ r : Fin m, t (Fin.succ r))
            = 𝒞        (((∑ r : Fin m, t (Fin.succ r) : ℕ) : ℝ) * 𝒜        (b (Fin.last m) : ℝ)) := by
              rw [𝓊               , 𝓋            hbnR_pos]
          _ ≤ 𝒞        ((1.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
              apply 𝒹.mpr              
              have htrR : ((∑ r : Fin m, t (Fin.succ r) : ℕ) : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast htr_le
              have hD0 : 0 ≤ 𝒜        (b (Fin.last m) : ℝ) :=
                𝒾               (by exact_mod_cast hbn_pos)
              have hT0nn : (0 : ℝ) ≤ (T₀ : ℝ) := 𝒦               T₀
              nlinarith only [htrR, hD0, hD_le_15k, hT0nn, hkR_pos]
      calc (𝒵           k : ℝ) ^ (t 0) * (b (Fin.last m) : ℝ) ^ (∑ r : Fin m, t (Fin.succ r))
          ≤ 𝒞        (6 * (T₀ : ℝ) * (k : ℝ)) * 𝒞        ((1.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 𝒞        ((7.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
            rw [← 𝓆           ]; congr 1; ring
    -- 2. Smallness check at any l ≤ 2^K * h₀
    have hsmall_any : ∀ l : ℕ, l ≤ 2 ^ K * h₀ → (l : ℝ) * (L : ℝ) * Λ'abs ≤ 1 := by
      intro l hl
      have hlR : (l : ℝ) ≤ (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) := by
        have : l ≤ 2 ^ K * (c_h * k) := hl
        simpa [mul_assoc] using (show (l : ℝ) ≤ ((2 ^ K * (c_h * k) : ℕ) : ℝ) by exact_mod_cast this)
      have hlog_lL : 𝒜        ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ)) ≤ 2 * (k : ℝ) := by
        refine le_trans ?_ hlogErr
        apply 𝓥               (by positivity)
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) := by
          have ha : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
          have hb : (1 : ℝ) ≤ (c_h : ℝ) := by exact_mod_cast hc_h1
          have hc : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ha hb) hc
        have h2 : (1 : ℝ) ≤ (2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S := by
          apply one_le_pow₀
          have hsq : (1 : ℝ) ≤ ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2 := one_le_pow₀ h1
          linarith
        have h3 : (1 : ℝ) ≤ ((T₀ : ℝ) + α + 1) ^ S := by
          apply one_le_pow₀
          have : (0 : ℝ) ≤ (T₀ : ℝ) := 𝒦               T₀
          linarith
        have h4 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS1
        have hge1 : (1 : ℝ) ≤ 32 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (S : ℝ) *
            ((2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S) *
            (((T₀ : ℝ) + α + 1) ^ S) * 2 := by
          have ha : (1 : ℝ) ≤ 32 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) := by linarith
          have hb : (1 : ℝ) ≤ 32 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) * (S : ℝ) :=
            one_le_mul_of_one_le_of_one_le ha h4
          have hc : (1 : ℝ) ≤ 32 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) * (S : ℝ) *
              ((2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S) :=
            one_le_mul_of_one_le_of_one_le hb h2
          have hd : (1 : ℝ) ≤ 32 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) * (S : ℝ) *
              ((2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S) * (((T₀ : ℝ) + α + 1) ^ S) :=
            one_le_mul_of_one_le_of_one_le hc h3
          linarith
        have hnn : 0 ≤ (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ) := by positivity
        calc (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ)
            = 1 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ)) := (one_mul _).symm
          _ ≤ (32 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (S : ℝ) *
                ((2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S) *
                (((T₀ : ℝ) + α + 1) ^ S) * 2) *
              ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ)) :=
              mul_le_mul_of_nonneg_right hge1 hnn
          _ = _ := by ring
      have hlL_exp : (l : ℝ) * (L : ℝ) ≤ 𝒞        (2 * (k : ℝ)) := by
        calc (l : ℝ) * (L : ℝ)
            ≤ (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ) :=
              mul_le_mul_of_nonneg_right hlR (𝒦               L)
          _ ≤ 𝒞        (2 * (k : ℝ)) := by
              rw [← 𝔈                      (by positivity)]; exact hlog_lL
      calc (l : ℝ) * (L : ℝ) * Λ'abs
          ≤ 𝒞        (2 * (k : ℝ)) * 𝒞        (-(C_tot + 2) * (k : ℝ)) :=
            mul_le_mul hlL_exp hΛ'_lt.le hΛ'abs_nn (by positivity)
        _ = 𝒞        (-C_tot * (k : ℝ)) := by rw [← 𝓆           ]; congr 1; ring
        _ ≤ 𝒞        0 := 𝒹.mpr               (by nlinarith only [hCtot_pos, hkR_pos])
        _ = 1 := Real.exp_zero
    -- 3. Common upper bound on `‖G u l - Psi u l‖`
    set E_diff : ℝ :=
      2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ) * Λ'abs *
      𝒞        ((M₀ + 1 + ((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) +
        (0.5 : ℝ) * (T₀ : ℝ) + α * (L : ℝ) * (2 : ℝ) ^ K * (c_h : ℝ)) * (k : ℝ))
    have hdiff_bound : ∀ l : ℕ, l ≤ 2 ^ K * h₀ → ∀ u : Fin (m + 1) → ℕ, (∑ i, u i) ≤ T₀ →
        ‖G k p b c u (l : ℂ) - ((Psi k p b c u l : ℚ) : ℂ)‖ ≤ E_diff := by
      intro l hl u hu
      refine le_trans (norm_G_sub_Psi_le hk_pos p hp_pr hbn_pos hb_le c hc_abs hCmax_nn hu l (hsmall_any l hl)) ?_
      have hlR : (l : ℝ) ≤ (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) := by
        have : l ≤ 2 ^ K * (c_h * k) := hl
        simpa [mul_assoc] using (show (l : ℝ) ≤ ((2 ^ K * (c_h * k) : ℕ) : ℝ) by exact_mod_cast this)
      have hP_le : (𝒞        1 * ((l : ℝ) + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k) ≤
          𝒞        (((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) * (k : ℝ)) := by
        have hbase : 𝒞        1 * ((l : ℝ) + 1 + (k : ℝ)) / (k : ℝ) ≤
            𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2) := by
          rw [div_le_iff₀ hkR_pos]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          have he0 : 0 < 𝒞        1 := 𝔛            1
          have h2Kc : 0 ≤ (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) := by positivity
          nlinarith only [hlR, hk1, he0, h2Kc]
        calc (𝒞        1 * ((l : ℝ) + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)
            ≤ (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) ^ (L₀ + k) :=
              pow_le_pow_left₀ (by positivity) hbase _
          _ = 𝒞        (((L₀ + k : ℕ) : ℝ) * 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2))) := by
              rw [𝓊               , 𝓋            (by positivity)]
          _ = 𝒞        (((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) * (k : ℝ)) := by
              rw [hL₀_eq]; push_cast; ring_nf
      have h2L_le : (2 * (L : ℝ) + 1) ^ T₀ ≤ 𝒞        ((0.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
        rw [← 𝓋            (by positivity : (0 : ℝ) < (2 * (L : ℝ) + 1) ^ T₀), 𝓓           ]
        exact 𝒹.mpr               hT0log2L
      have hexp_le : 𝒞        ((L : ℝ) * (∑ i : Fin (m + 1), 𝒜        (p i : ℝ)) * (l : ℝ)) ≤
          𝒞        (α * (L : ℝ) * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) := by
        apply 𝒹.mpr              
        have hsum_nn : 0 ≤ ∑ i : Fin (m + 1), 𝒜        (p i : ℝ) :=
          𝔄                 fun i _ => 𝒾               (by exact_mod_cast (hp_pr i).one_lt.le)
        have h1 := mul_le_mul hα_sum hlR (𝒦               l) (by linarith)
        have h2 := mul_le_mul_of_nonneg_left h1 (𝒦               L)
        linarith
      have hfront : 2 * (l : ℝ) * (L : ℝ) * Λ'abs ≤ 2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ) * Λ'abs := by
        have hnn : 0 ≤ 2 * (L : ℝ) * Λ'abs := by positivity
        nlinarith only [hlR, hnn]
      have hprod1 := mul_le_mul hUCmax hP_le (by positivity) (by positivity)
      have hprod2 := mul_le_mul hprod1 h2L_le (by positivity) (by positivity)
      have hprod3 := mul_le_mul hprod2 hexp_le (by positivity) (by positivity)
      have hprod4 := mul_le_mul hfront hprod3 (by positivity) (by positivity)
      refine le_trans ?_ (le_trans hprod4 ?_)
      · apply le_of_eq; ring
      · apply le_of_eq
        dsimp only [E_diff]
        rw [← 𝓆           , ← 𝓆           , ← 𝓆           ]
        congr 1; congr 1; ring
    -- 4. Circle bound Mf on ‖w‖ = 32 * hj
    set Mf : ℝ := 𝒞        ((M₀ + 1 + ((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) +
        (0.5 : ℝ) * (T₀ : ℝ) + 64 * α * (L : ℝ) * (2 : ℝ) ^ j * (c_h : ℝ)) * (k : ℝ))
    have hcircle : ∀ w : ℂ, ‖w‖ = 32 * (hj : ℝ) → ‖G k p b c t w‖ ≤ Mf := by
      intro w hw
      refine le_trans (norm_G_le hk_pos p hp_pr hbn_pos hb_le c hc_abs hCmax_nn ht_le_T0 hw.le) ?_
      have h2j_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hj_le
      have hP_le : (𝒞        1 * (32 * (hj : ℝ) + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k) ≤
          𝒞        (((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) * (k : ℝ)) := by
        have hbase : 𝒞        1 * (32 * (hj : ℝ) + 1 + (k : ℝ)) / (k : ℝ) ≤
            𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2) := by
          rw [div_le_iff₀ hkR_pos]
          have hhj_eq : (hj : ℝ) = (2 : ℝ) ^ j * (c_h : ℝ) * (k : ℝ) := by
            dsimp only [hj, h₀]; push_cast; ring
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
          have he0 : 0 < 𝒞        1 := 𝔛            1
          have hck : 0 ≤ (c_h : ℝ) * (k : ℝ) := by positivity
          have h2j_mul : (2 : ℝ) ^ j * ((c_h : ℝ) * (k : ℝ)) ≤ (2 : ℝ) ^ K * ((c_h : ℝ) * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right h2j_le hck
          rw [hhj_eq]; nlinarith only [h2j_mul, hk1, he0]
        calc (𝒞        1 * (32 * (hj : ℝ) + 1 + (k : ℝ)) / (k : ℝ)) ^ (L₀ + k)
            ≤ (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) ^ (L₀ + k) :=
              pow_le_pow_left₀ (by positivity) hbase _
          _ = 𝒞        (((L₀ + k : ℕ) : ℝ) * 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2))) := by
              rw [𝓊               , 𝓋            (by positivity)]
          _ = 𝒞        (((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) * (k : ℝ)) := by
              rw [hL₀_eq]; push_cast; ring_nf
      have h2L_le : (2 * (L : ℝ) + 1) ^ T₀ ≤ 𝒞        ((0.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
        rw [← 𝓋            (by positivity : (0 : ℝ) < (2 * (L : ℝ) + 1) ^ T₀), 𝓓           ]
        exact 𝒹.mpr               hT0log2L
      have hexp_le : 𝒞        (2 * (L : ℝ) * (∑ r : Fin m, 𝒜        (p (Fin.castSucc r) : ℝ)) * (32 * (hj : ℝ))) ≤
          𝒞        (64 * α * (L : ℝ) * (2 : ℝ) ^ j * (c_h : ℝ) * (k : ℝ)) := by
        apply 𝒹.mpr              
        have hhj_eq : (hj : ℝ) = (2 : ℝ) ^ j * (c_h : ℝ) * (k : ℝ) := by
          dsimp only [hj, h₀]; push_cast; ring
        rw [hhj_eq]
        have hnn : 0 ≤ 2 * (L : ℝ) * (32 * ((2 : ℝ) ^ j * (c_h : ℝ) * (k : ℝ))) := by positivity
        nlinarith only [hαm_le, hnn]
      have h1 := mul_le_mul hUCmax hP_le (by positivity) (by positivity)
      have h2 := mul_le_mul h1 h2L_le (by positivity) (by positivity)
      have h3 := mul_le_mul h2 hexp_le (by positivity) (by positivity)
      refine le_trans h3 (le_of_eq ?_)
      dsimp only [Mf]
      rw [← 𝓆           , ← 𝓆           , ← 𝓆           ]
      congr 1; ring
    -- 5. Derivative bound eps at l ∈ Icc 1 hj and s' < S
    set eps : ℝ := (((T₀ : ℝ) + α + 1) ^ S) * E_diff
    have heps_nn : 0 ≤ eps := by positivity
    have hderiv : ∀ l ∈ 𝒳          1 hj, ∀ s' < S,
        ‖iteratedDeriv s' (G k p b c t) (l : ℂ) / (s'.factorial : ℂ)‖ ≤ eps := by
      intro l hl s' hs'
      have hl_hi : l ≤ 2 ^ K * h₀ :=
        le_trans (𝒴.mp              hl).2 (𝓂                    h₀ (𝓢                    (by norm_num) hj_le))
      have hfac1 : (1 : ℝ) ≤ (s'.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos s'
      rw [norm_div, 𝒻                   ]
      refine le_trans (div_le_self (norm_nonneg _) hfac1) ?_
      have hG_at_l : ∀ u : Fin (m + 1) → ℕ, (∑ i, u i) = (∑ i, t i) + s' →
          ‖G k p b c u (l : ℂ)‖ ≤ E_diff := by
        intro u hu
        have hu_le : ∑ i, u i ≤ (K - j) * S := by
          have h1 : (K - (j + 1)) * S + S = (K - j) * S := by
            have : K - j = K - (j + 1) + 1 := by omega
            rw [this, ă          , one_mul]
          omega
        have hPsi0 : Psi k p b c u l = 0 := hIH l hl u hu_le
        have hsub := hdiff_bound l hl_hi u (by rw [hT₀_eq]; exact le_trans hu_le (𝓂                    S (ą          K j)))
        rwa [hPsi0, 𝖛            , sub_zero] at hsub
      refine le_trans (norm_iteratedDeriv_G_le k p hp_pr b c s' t (l : ℂ) (by positivity) hG_at_l) ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hbase1 : (((∑ i, t i) + s' + 1 : ℕ) : ℝ) + ∑ r : Fin m, 𝒜        (p (Fin.castSucc r) : ℝ) ≤
          (T₀ : ℝ) + α + 1 := by
        have hts : ∑ i, t i + s' ≤ T₀ := by
          rw [hT₀_eq]
          have h1 : (K - (j + 1)) * S + S ≤ K * S := by
            have : K - (j + 1) + 1 ≤ K := by omega
            calc (K - (j + 1)) * S + S = (K - (j + 1) + 1) * S := by ring
              _ ≤ K * S := 𝓂                    S this
          omega
        have htsR : ((∑ i, t i + s' : ℕ) : ℝ) ≤ (T₀ : ℝ) := by exact_mod_cast hts
        push_cast at htsR ⊢; linarith
      have hge1 : (1 : ℝ) ≤ (T₀ : ℝ) + α + 1 := by
        have : (0 : ℝ) ≤ (T₀ : ℝ) := 𝒦               T₀
        linarith
      calc ((((∑ i, t i) + s' + 1 : ℕ) : ℝ) + ∑ r : Fin m, 𝒜        (p (Fin.castSucc r) : ℝ)) ^ s'
          ≤ ((T₀ : ℝ) + α + 1) ^ s' := pow_le_pow_left₀ (by positivity) hbase1 s'
        _ ≤ ((T₀ : ℝ) + α + 1) ^ S := pow_le_pow_right₀ hge1 (le_of_lt hs')
    -- 6. Apply Hermite-Schwarz
    have hHS := hermite_schwarz_bound (G_differentiable k p b c t) hhj1 hS1 hs_lo hs_hi
      (by positivity) heps_nn hcircle hderiv
    -- 7. Compare all three terms to Liouville lower bound
    have hterm1_lt : ((2 / 31 : ℝ) ^ (hj * S)) * Mf < (1 / 2 : ℝ) * 𝒞        (-(7.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
      have hpow_le : (2 / 31 : ℝ) ^ (hj * S) ≤ 𝒞        (-2 * (hj : ℝ) * (S : ℝ)) := by
        have hpos : (0 : ℝ) < 2 / 31 := by norm_num
        rw [← 𝓋            (pow_pos hpos _), 𝓓           ]
        apply 𝒹.mpr              
        have hlog : 𝒜        (2 / 31 : ℝ) ≤ -2 := by
          have hinv : 𝒜        (2 / 31 : ℝ) = -𝒜        (31 / 2 : ℝ) := by
            rw [← Real.log_inv]; norm_num
          linarith [real_log_thirty_one_div_two_ge_two]
        have hnn : (0 : ℝ) ≤ ((hj * S : ℕ) : ℝ) := 𝒦               _
        push_cast at hnn ⊢; nlinarith only [hlog, hnn]
      have h12 : (1 / 2 : ℝ) = 𝒞        (-𝒜        2) := by
        rw [𝕶           , 𝓋            (by norm_num)]; norm_num
      rw [h12, ← 𝓆           ]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hpow_le (by positivity)) ?_
      dsimp only [Mf]
      rw [← 𝓆           ]
      apply Real.exp_lt_exp.mpr
      have h2j1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have hhj_eq : (hj : ℝ) = (2 : ℝ) ^ j * (c_h : ℝ) * (k : ℝ) := by
        dsimp only [hj, h₀]; push_cast; ring
      have hlog2 : 𝒜        2 < 1 := lt_trans 𝔣                  (by norm_num)
      have hlog_mono : 𝒜        (𝒞        1 * ((c_h : ℝ) + 2)) ≤
          𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) := by
        apply 𝓥               (by positivity)
        have h2K1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
        have he0 : 0 < 𝒞        1 := 𝔛            1
        have hch0 : (0 : ℝ) ≤ (c_h : ℝ) := 𝒦               _
        have h32 : (c_h : ℝ) + 2 ≤ 32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2 := by nlinarith only [h2K1, hch0]
        exact mul_le_mul_of_nonneg_left h32 he0.le
      have hT0R : (T₀ : ℝ) = (K : ℝ) * (S : ℝ) := by rw [hT₀_eq]; push_cast; rfl
      have hchR : (c_h : ℝ) = 32 * (K : ℝ) := by rw [hc_h_eq]; push_cast; rfl
      have h16T0 : (15.5 : ℝ) * (T₀ : ℝ) ≤ (0.5 : ℝ) * (c_h : ℝ) * (S : ℝ) := by
        rw [hT0R, hchR]
        have hKS : (0 : ℝ) ≤ (K : ℝ) * (S : ℝ) := by positivity
        linarith
      have hch1R : (1 : ℝ) ≤ (c_h : ℝ) := by exact_mod_cast hc_h1
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      have hS1R : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS1
      have hchS_nn : (0 : ℝ) ≤ (c_h : ℝ) * (S : ℝ) := by positivity
      have h2j_mul : (0.5 : ℝ) * (c_h : ℝ) * (S : ℝ) + (0.8 : ℝ) * (c_h : ℝ) * (S : ℝ) ≤
          (1.3 : ℝ) * ((2 : ℝ) ^ j * (c_h : ℝ) * (S : ℝ)) := by
        have := mul_le_mul_of_nonneg_right h2j1 hchS_nn
        linarith
      have h65_mul : α * (L : ℝ) * (c_h : ℝ) + 64 * α * (L : ℝ) * (2 : ℝ) ^ j * (c_h : ℝ) ≤
          65 * α * (L : ℝ) * ((2 : ℝ) ^ j * (c_h : ℝ)) := by
        have hnn : 0 ≤ α * (L : ℝ) * (c_h : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_left h2j1 hnn
        linarith
      have h65_bnd : 65 * α * (L : ℝ) * ((2 : ℝ) ^ j * (c_h : ℝ)) ≤
          (0.55 : ℝ) * ((2 : ℝ) ^ j * (c_h : ℝ) * (S : ℝ)) := by
        have hnn : 0 ≤ (2 : ℝ) ^ j * (c_h : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_right h65α hnn
        linarith
      have hmain_per_k :
          M₀ + 1 + ((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) +
            (0.5 : ℝ) * (T₀ : ℝ) + 64 * α * (L : ℝ) * (2 : ℝ) ^ j * (c_h : ℝ) +
            (7.5 : ℝ) * (T₀ : ℝ) + 1 <
          2 * ((2 : ℝ) ^ j * (c_h : ℝ) * (S : ℝ)) := by
        rw [hM₀_eq]
        have h2c0 : ((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * ((c_h : ℝ) + 2)) ≤
            ((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) :=
          mul_le_mul_of_nonneg_left hlog_mono (by positivity)
        have h015 : (0.15 : ℝ) * ((2 : ℝ) ^ j * (c_h : ℝ) * (S : ℝ)) > 0 := by positivity
        linarith
      rw [hhj_eq]
      have hmulk := mul_lt_mul_of_pos_right hmain_per_k hkR_pos
      linarith
    have hterm2_lt :
        4 * (hj : ℝ) * (S : ℝ) * ((2 * (hj : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (hj * S)) * eps <
          (1 / 4 : ℝ) * 𝒞        (-(7.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
      have h2j_le : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ K := pow_le_pow_right₀ (by norm_num) hj_le
      have hhj_le : (hj : ℝ) ≤ (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) := by
        have : (hj : ℝ) = (2 : ℝ) ^ j * (c_h : ℝ) * (k : ℝ) := by dsimp only [hj, h₀]; push_cast; ring
        rw [this]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2j_le (𝒦               _)) (𝒦               _)
      have hpoly_part :
          4 * (hj : ℝ) * (S : ℝ) * ((2 * (hj : ℝ) ^ 2) ^ S) * (((T₀ : ℝ) + α + 1) ^ S) *
            (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ)) ≤
          (1 / 4 : ℝ) * 𝒞        (2 * (k : ℝ)) := by
        have hle :
            16 * (hj : ℝ) * (S : ℝ) * ((2 * (hj : ℝ) ^ 2) ^ S) * (((T₀ : ℝ) + α + 1) ^ S) *
              (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ)) ≤
            32 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (S : ℝ) *
              ((2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S) *
              (((T₀ : ℝ) + α + 1) ^ S) * (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ)) := by
          have hsq : (hj : ℝ) ^ 2 ≤ ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (𝒦               _) hhj_le 2
          have hpow : (2 * (hj : ℝ) ^ 2) ^ S ≤ (2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S :=
            pow_le_pow_left₀ (by positivity) (by linarith) S
          have h16_32 : 16 * (hj : ℝ) ≤ 32 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) := by linarith
          have h1 := mul_le_mul_of_nonneg_right h16_32 (𝒦               S)
          have h2 := mul_le_mul h1 hpow (by positivity) (by positivity)
          have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ (((T₀ : ℝ) + α + 1) ^ S) *
              (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ)) by positivity)
          linarith
        have hexp := (𝔈                      (by positivity)).mp hlogErr
        linarith
      have h16_le : (16 : ℝ) ^ (hj * S) ≤ 𝒞        (3 * (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) * (k : ℝ)) := by
        rw [← 𝓋            (by positivity : (0 : ℝ) < (16 : ℝ) ^ (hj * S)), 𝓓           ]
        apply 𝒹.mpr              
        have hlog16 : 𝒜        16 ≤ 3 := by
          have h16 : (16 : ℝ) = 2 ^ 4 := by norm_num
          rw [h16, 𝓓           ]; push_cast
          linarith [𝔣                 ]
        have hprod_le : ((hj * S : ℕ) : ℝ) ≤ (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) * (k : ℝ) := by
          push_cast
          have := mul_le_mul_of_nonneg_right hhj_le (𝒦               S)
          linarith
        have hnn : (0 : ℝ) ≤ ((hj * S : ℕ) : ℝ) := 𝒦               _
        nlinarith only [hlog16, hprod_le, hnn]
      have hrearr :
          4 * (hj : ℝ) * (S : ℝ) * ((2 * (hj : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (hj * S)) * eps =
          (4 * (hj : ℝ) * (S : ℝ) * ((2 * (hj : ℝ) ^ 2) ^ S) * (((T₀ : ℝ) + α + 1) ^ S) *
            (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ))) *
          ((16 : ℝ) ^ (hj * S)) * Λ'abs *
          𝒞        ((M₀ + 1 + ((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) +
            (0.5 : ℝ) * (T₀ : ℝ) + α * (L : ℝ) * (2 : ℝ) ^ K * (c_h : ℝ)) * (k : ℝ)) := by
        dsimp only [eps, E_diff]; ring
      rw [hrearr]
      have h1 := mul_le_mul hpoly_part h16_le (by positivity) (by positivity)
      have h2 : (4 * (hj : ℝ) * (S : ℝ) * ((2 * (hj : ℝ) ^ 2) ^ S) * (((T₀ : ℝ) + α + 1) ^ S) *
            (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ))) * ((16 : ℝ) ^ (hj * S)) * Λ'abs <
          ((1 / 4 : ℝ) * 𝒞        (2 * (k : ℝ)) * 𝒞        (3 * (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) * (k : ℝ))) *
            𝒞        (-(C_tot + 2) * (k : ℝ)) := by
        have hpos_lhs : 0 < (1 / 4 : ℝ) * 𝒞        (2 * (k : ℝ)) *
            𝒞        (3 * (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) * (k : ℝ)) := by positivity
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 hΛ'abs_nn)
          (mul_lt_mul_of_pos_left hΛ'_lt hpos_lhs)
      refine lt_of_lt_of_le (mul_lt_mul_of_pos_right h2 (𝔛            _)) ?_
      rw [mul_assoc, mul_assoc, mul_assoc, ← 𝓆           , ← 𝓆           , ← 𝓆           ]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply 𝒹.mpr              
      have hlog0 : 0 ≤ 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) := by
        apply 𝒾              
        have he1 : (1 : ℝ) ≤ 𝒞        1 := by have := 𝓽                   (1 : ℝ); linarith
        have h2K1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
        have hch1 : (1 : ℝ) ≤ (c_h : ℝ) := by exact_mod_cast hc_h1
        have h32 : (1 : ℝ) ≤ 32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2 := by
          have := one_le_mul_of_one_le_of_one_le h2K1 hch1; linarith
        exact one_le_mul_of_one_le_of_one_le he1 h32
      have hT0nn : (0 : ℝ) ≤ (T₀ : ℝ) := 𝒦               T₀
      have hc0nn : (0 : ℝ) ≤ (c₀ : ℝ) + 1 := by positivity
      have hexp_per_k :
          2 + 3 * (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) - (C_tot + 2) +
            (M₀ + 1 + ((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) +
              (0.5 : ℝ) * (T₀ : ℝ) + α * (L : ℝ) * (2 : ℝ) ^ K * (c_h : ℝ)) ≤
          -(7.5 : ℝ) * (T₀ : ℝ) := by
        rw [hC_tot_eq]
        have hmul_log : 0 ≤ ((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) :=
          mul_nonneg hc0nn hlog0
        linarith
      have hmulk := mul_le_mul_of_nonneg_right hexp_per_k hkR_pos.le
      linarith
    have hterm3_lt : ‖G k p b c t (s : ℂ) - ((Psi k p b c t s : ℚ) : ℂ)‖ <
        (1 / 4 : ℝ) * 𝒞        (-(7.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) := by
      have hs_le_max : s ≤ 2 ^ K * h₀ := by
        have h1 : 2 ^ (j + 1) ≤ 2 ^ K := 𝓢                    (by norm_num) hjK
        exact le_trans (𝒴.mp              hs).2 (𝓂                    h₀ h1)
      refine lt_of_le_of_lt (hdiff_bound s hs_le_max t ht_le_T0) ?_
      refine lt_of_le_of_lt ?_ hterm2_lt
      have hhjR : (1 : ℝ) ≤ (hj : ℝ) := by exact_mod_cast hhj1
      have hSR : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS1
      have h1 : (1 : ℝ) ≤ (2 * (hj : ℝ) ^ 2) ^ S := by
        apply one_le_pow₀
        have : (1 : ℝ) ≤ (hj : ℝ) ^ 2 := one_le_pow₀ hhjR
        linarith
      have h2 : (1 : ℝ) ≤ (16 : ℝ) ^ (hj * S) := one_le_pow₀ (by norm_num)
      have h3 : (1 : ℝ) ≤ ((T₀ : ℝ) + α + 1) ^ S := by
        apply one_le_pow₀
        have : (0 : ℝ) ≤ (T₀ : ℝ) := 𝒦               T₀
        linarith
      have hge1 : (1 : ℝ) ≤ 4 * (hj : ℝ) * (S : ℝ) * ((2 * (hj : ℝ) ^ 2) ^ S) *
          ((16 : ℝ) ^ (hj * S)) * (((T₀ : ℝ) + α + 1) ^ S) := by
        have ha : (1 : ℝ) ≤ 4 * (hj : ℝ) := by linarith
        have hb := one_le_mul_of_one_le_of_one_le ha hSR
        have hc := one_le_mul_of_one_le_of_one_le hb h1
        have hd := one_le_mul_of_one_le_of_one_le hc h2
        exact one_le_mul_of_one_le_of_one_le hd h3
      have hEd0 : 0 ≤ E_diff := by positivity
      calc E_diff = 1 * E_diff := (one_mul _).symm
        _ ≤ (4 * (hj : ℝ) * (S : ℝ) * ((2 * (hj : ℝ) ^ 2) ^ S) *
              ((16 : ℝ) ^ (hj * S)) * (((T₀ : ℝ) + α + 1) ^ S)) * E_diff :=
            mul_le_mul_of_nonneg_right hge1 hEd0
        _ = 4 * (hj : ℝ) * (S : ℝ) * ((2 * (hj : ℝ) ^ 2) ^ S) * ((16 : ℝ) ^ (hj * S)) * eps := by
            dsimp only [eps]; ring
    have hPsi_norm : |(Psi k p b c t s : ℝ)| = ‖((Psi k p b c t s : ℚ) : ℂ)‖ := by
      rw [𝓶                   ]
    have htri : ‖((Psi k p b c t s : ℚ) : ℂ)‖ ≤
        ‖G k p b c t (s : ℂ) - ((Psi k p b c t s : ℚ) : ℂ)‖ + ‖G k p b c t (s : ℂ)‖ := by
      have heq : ((Psi k p b c t s : ℚ) : ℂ) =
          G k p b c t (s : ℂ) - (G k p b c t (s : ℂ) - ((Psi k p b c t s : ℚ) : ℂ)) := by ring
      calc ‖((Psi k p b c t s : ℚ) : ℂ)‖
          = ‖G k p b c t (s : ℂ) - (G k p b c t (s : ℂ) - ((Psi k p b c t s : ℚ) : ℂ))‖ := by
              congr 1
        _ ≤ ‖G k p b c t (s : ℂ)‖ + ‖G k p b c t (s : ℂ) - ((Psi k p b c t s : ℚ) : ℂ)‖ :=
            norm_sub_le _ _
        _ = _ := add_comm _ _
    linarith

set_option maxHeartbeats 800000 in
theorem baker_feldman_core {m : ℕ} (hm : 1 ≤ m)
    (p : Fin (m + 1) → ℕ) (hp_pr : ∀ i, (p i).Prime) (hp_inj : 𝓧                  p) :
    ∃ C B₀ : ℝ, 0 < C ∧ 2 ≤ B₀ ∧
      ∀ b : Fin (m + 1) → ℤ,
        B₀ ≤ (b (Fin.last m) : ℝ) →
        (∀ i, |b i| ≤ b (Fin.last m)) →
        ((b (Fin.last m) : ℝ)) ^ (-C) ≤ |∑ i : Fin (m + 1), (b i : ℝ) * 𝒜        (p i : ℝ)| := by
  classical
  let n : ℕ := m + 1
  have hn2 : 2 ≤ n := by dsimp only [n]; omega
  set α : ℝ := (∑ i : Fin (m + 1), 𝒜        (p i : ℝ)) + 1
  have hα_ge1 : 1 ≤ α := by
    have hsum : 0 ≤ ∑ i : Fin (m + 1), 𝒜        (p i : ℝ) :=
      𝔄                 fun i _ => 𝒾               (by exact_mod_cast (hp_pr i).one_lt.le)
    linarith
  have hαm_le : ∑ r : Fin m, 𝒜        (p (Fin.castSucc r) : ℝ) ≤ α := by
    have hsplit : ∑ i : Fin (m + 1), 𝒜        (p i : ℝ) =
        (∑ r : Fin m, 𝒜        (p (Fin.castSucc r) : ℝ)) + 𝒜        (p (Fin.last m) : ℝ) :=
      Fin.sum_univ_castSucc _
    have hlast : 0 ≤ 𝒜        (p (Fin.last m) : ℝ) :=
      𝒾               (by exact_mod_cast (hp_pr (Fin.last m)).one_lt.le)
    linarith
  set s_ratio : ℕ := 𝕩        (128 * α) + 1
  have hs_ratio_pos : 1 ≤ s_ratio := by omega
  have hs_ratio_ge : 128 * α ≤ (s_ratio : ℝ) := by
    have h1 := 𝔹           (128 * α)
    push_cast [s_ratio]; linarith
  -- Choose single parameter `u ≥ 1` beating both polynomial bounds via `pow_le_two_pow_eventually`
  set C_poly : ℕ :=
    max (8 * 2 ^ n * (2 * n * s_ratio + 1) ^ n)
        (200000 * n * (2 * n * s_ratio + 1) ^ n) + 100
  obtain ⟨u, hu1, hu_dom⟩ := pow_le_two_pow_eventually (n + 1) C_poly
  set L : ℕ := 2 ^ u
  have hL1 : 1 ≤ L := 𝖗              u 2 (by norm_num)
  set K : ℕ := 2 * n * u
  have hK1 : 1 ≤ K := by dsimp only [K]; nlinarith
  set S : ℕ := s_ratio * L
  have hS1 : 1 ≤ S := 𝓹           hs_ratio_pos hL1
  set T₀ : ℕ := K * S
  have hT₀1 : 1 ≤ T₀ := 𝓹           hK1 hS1
  set c_h : ℕ := 32 * K
  have hc_h1 : 1 ≤ c_h := by omega
  set c₀ : ℕ := 4 * c_h * (K * s_ratio + 1) ^ n
  have hc₀1 : 1 ≤ c₀ := by
    dsimp only [c₀]
    exact 𝓹           (𝓹           (by norm_num) hc_h1) (pow_pos (𝕸            _) _)
  -- Verify key parameter inequalities from `hu_dom`
  have hK_dom : 8 * (K * s_ratio + 1) ^ n * (L + 1) ^ n ≤ 2 ^ K := by
    have hL_le : L + 1 ≤ 2 * 2 ^ u := by dsimp only [L]; omega
    have hKsr : K * s_ratio + 1 ≤ (2 * n * s_ratio + 1) * u := by
      dsimp only [K]; nlinarith
    have hu_n : u ^ n ≤ u ^ (n + 1) := 𝓢                    hu1 (𝖈           n)
    have h1 : 8 * 2 ^ n * (2 * n * s_ratio + 1) ^ n * u ^ n ≤ 2 ^ u := by
      calc 8 * 2 ^ n * (2 * n * s_ratio + 1) ^ n * u ^ n
          ≤ C_poly * u ^ (n + 1) := by
            apply 𝔾              _ hu_n
            dsimp only [C_poly]; omega
        _ ≤ 2 ^ u := hu_dom
    have h2 : (2 ^ u) * (2 ^ (n * u)) ≤ 2 ^ K := by
      rw [← pow_add]
      apply 𝓢                    (by norm_num)
      dsimp only [K]; nlinarith
    calc 8 * (K * s_ratio + 1) ^ n * (L + 1) ^ n
        ≤ 8 * ((2 * n * s_ratio + 1) * u) ^ n * (2 * 2 ^ u) ^ n := by
          apply 𝔾              (𝓬                   8 (𝓾                   hKsr n))
            (𝓾                   hL_le n)
      _ = (8 * 2 ^ n * (2 * n * s_ratio + 1) ^ n * u ^ n) * 2 ^ (n * u) := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm u n]; ring
      _ ≤ 2 ^ u * 2 ^ (n * u) := 𝓂                    _ h1
      _ ≤ 2 ^ K := h2
  have hpoly_S_dom :
      2 * ((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) + 10 * (c_h : ℝ) ≤
        (0.8 : ℝ) * (c_h : ℝ) * (S : ℝ) := by
    have hlog_bnd : 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) ≤ 14000 * (n : ℝ) * (u : ℝ) := by
      have harg_le : 𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2) ≤
          (192 * (c_h : ℝ)) * (2 : ℝ) ^ K := by
        have he3 : 𝒞        1 ≤ 3 := le_trans 𝕄.le                  (by norm_num)
        have h2K1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
        have hch1 : (1 : ℝ) ≤ (c_h : ℝ) := by exact_mod_cast hc_h1
        have h1 : 32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2 ≤ 64 * (c_h : ℝ) * (2 : ℝ) ^ K := by nlinarith
        nlinarith
      have hpos : 0 < 𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2) := by positivity
      calc 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2))
          ≤ 𝒜        ((192 * (c_h : ℝ)) * (2 : ℝ) ^ K) := 𝓥               hpos harg_le
        _ = 𝒜        (192 * (c_h : ℝ)) + (K : ℝ) * 𝒜        2 := by
            rw [𝕎            (by positivity) (by positivity), 𝓓           ]
        _ ≤ 192 * (c_h : ℝ) + (K : ℝ) * 1 := by
            have h1 := real_log_le_self_of_pos (show (0 : ℝ) < 192 * (c_h : ℝ) by positivity)
            have h2 : 𝒜        2 ≤ 1 := le_trans 𝔣.le                  (by norm_num)
            have hK0 : (0 : ℝ) ≤ (K : ℝ) := 𝒦               K
            nlinarith
        _ ≤ 14000 * (n : ℝ) * (u : ℝ) := by
            have hch_eq : (c_h : ℝ) = 64 * (n : ℝ) * (u : ℝ) := by
              dsimp only [c_h, K]; push_cast; ring
            have hK_eq : (K : ℝ) = 2 * (n : ℝ) * (u : ℝ) := by
              dsimp only [K]; push_cast; ring
            rw [hch_eq, hK_eq]
            have hnu : (0 : ℝ) ≤ (n : ℝ) * (u : ℝ) := by positivity
            nlinarith
    have hc0_le : ((c₀ : ℝ) + 1) ≤ 5 * (c_h : ℝ) * ((2 * (n : ℝ) * (s_ratio : ℝ) + 1) * (u : ℝ)) ^ n := by
      have hKsr : (K : ℝ) * (s_ratio : ℝ) + 1 ≤ (2 * (n : ℝ) * (s_ratio : ℝ) + 1) * (u : ℝ) := by
        have hKeq : (K : ℝ) = 2 * (n : ℝ) * (u : ℝ) := by dsimp only [K]; push_cast; ring
        have hu1R : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
        rw [hKeq]; nlinarith
      have hpow : ((K : ℝ) * (s_ratio : ℝ) + 1) ^ n ≤
          ((2 * (n : ℝ) * (s_ratio : ℝ) + 1) * (u : ℝ)) ^ n :=
        pow_le_pow_left₀ (by positivity) hKsr n
      have hc0_eq : (c₀ : ℝ) = 4 * (c_h : ℝ) * ((K : ℝ) * (s_ratio : ℝ) + 1) ^ n := by
        dsimp only [c₀]; push_cast; rfl
      have hch1 : (1 : ℝ) ≤ (c_h : ℝ) := by exact_mod_cast hc_h1
      have hpow1 : (1 : ℝ) ≤ ((2 * (n : ℝ) * (s_ratio : ℝ) + 1) * (u : ℝ)) ^ n := by
        apply one_le_pow₀
        have hu1R : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
        have hns : (0 : ℝ) ≤ 2 * (n : ℝ) * (s_ratio : ℝ) := by positivity
        nlinarith
      rw [hc0_eq]; nlinarith
    have hlog_pos : 0 ≤ 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) := by
      apply 𝒾              
      have he1 : (1 : ℝ) ≤ 𝒞        1 := by have := 𝓽                   (1 : ℝ); linarith
      have h2K1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      have hch1 : (1 : ℝ) ≤ (c_h : ℝ) := by exact_mod_cast hc_h1
      have h32 : (1 : ℝ) ≤ 32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2 := by nlinarith
      nlinarith
    have hu_domR : (C_poly : ℝ) * (u : ℝ) ^ (n + 1) ≤ (L : ℝ) := by
      have : (C_poly * u ^ (n + 1) : ℕ) ≤ 2 ^ u := hu_dom
      dsimp only [L]
      exact_mod_cast this
    have hCpoly_ge : (200000 * (n : ℝ) * (2 * (n : ℝ) * (s_ratio : ℝ) + 1) ^ n + 100 : ℝ) ≤ (C_poly : ℝ) := by
      have hnat : 200000 * n * (2 * n * s_ratio + 1) ^ n + 100 ≤ C_poly := by
        dsimp only [C_poly]; omega
      exact_mod_cast hnat
    have hu1R : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
    have hch1R : (0 : ℝ) ≤ (c_h : ℝ) := 𝒦               _
    have hs1R : (1 : ℝ) ≤ (s_ratio : ℝ) := by exact_mod_cast hs_ratio_pos
    have hS_eq : (S : ℝ) = (s_ratio : ℝ) * (L : ℝ) := by dsimp only [S]; push_cast; rfl
    have hprod_bound :
        2 * (5 * (c_h : ℝ) * ((2 * (n : ℝ) * (s_ratio : ℝ) + 1) * (u : ℝ)) ^ n) *
          (14000 * (n : ℝ) * (u : ℝ)) + 10 * (c_h : ℝ) ≤
        (0.8 : ℝ) * (c_h : ℝ) * (S : ℝ) := by
      rw [mul_pow, hS_eq]
      have h1 : 140000 * (n : ℝ) * (2 * (n : ℝ) * (s_ratio : ℝ) + 1) ^ n * (u : ℝ) ^ (n + 1) + 10 ≤
          (0.8 : ℝ) * (C_poly : ℝ) * (u : ℝ) ^ (n + 1) := by
        have hup : (1 : ℝ) ≤ (u : ℝ) ^ (n + 1) := one_le_pow₀ hu1R
        have hpos_t : 0 ≤ (n : ℝ) * (2 * (n : ℝ) * (s_ratio : ℝ) + 1) ^ n * (u : ℝ) ^ (n + 1) := by positivity
        nlinarith
      have h2 : (0.8 : ℝ) * (C_poly : ℝ) * (u : ℝ) ^ (n + 1) ≤ (0.8 : ℝ) * (s_ratio : ℝ) * (L : ℝ) := by
        have hL0 : (0 : ℝ) ≤ (L : ℝ) := 𝒦               L
        nlinarith
      calc 2 * (5 * (c_h : ℝ) * ((2 * (n : ℝ) * (s_ratio : ℝ) + 1) ^ n * (u : ℝ) ^ n)) *
              (14000 * (n : ℝ) * (u : ℝ)) + 10 * (c_h : ℝ)
          = (c_h : ℝ) * (140000 * (n : ℝ) * (2 * (n : ℝ) * (s_ratio : ℝ) + 1) ^ n *
              (u : ℝ) ^ (n + 1) + 10) := by rw [pow_succ]; ring
        _ ≤ (c_h : ℝ) * ((0.8 : ℝ) * (s_ratio : ℝ) * (L : ℝ)) :=
            mul_le_mul_of_nonneg_left (le_trans h1 h2) hch1R
        _ = (0.8 : ℝ) * (c_h : ℝ) * ((s_ratio : ℝ) * (L : ℝ)) := by ring
    have hmul_le : 2 * ((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) ≤
        2 * (5 * (c_h : ℝ) * ((2 * (n : ℝ) * (s_ratio : ℝ) + 1) * (u : ℝ)) ^ n) *
          (14000 * (n : ℝ) * (u : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hc0_le (by norm_num : (0 : ℝ) ≤ 2)
      exact mul_le_mul h1 hlog_bnd hlog_pos (by positivity)
    linarith
  -- Choose fixed exponent `C_tot` and threshold `k₀` (depending ONLY on `n, α, u`)
  set M₀ : ℝ :=
    7.5 * (T₀ : ℝ) + ((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * ((c_h : ℝ) + 2)) + α * (L : ℝ) * (c_h : ℝ)
  have hM₀_nn : 0 ≤ M₀ := by
    have hlog0 : 0 ≤ 𝒜        (𝒞        1 * ((c_h : ℝ) + 2)) := by
      apply 𝒾              
      have he1 : (1 : ℝ) ≤ 𝒞        1 := by have := 𝓽                   (1 : ℝ); linarith only [this]
      have hch0 : (0 : ℝ) ≤ (c_h : ℝ) := 𝒦               c_h
      nlinarith only [he1, hch0]
    positivity
  set C_tot : ℝ :=
    M₀ + 10 * (T₀ : ℝ) + 2 * ((c₀ : ℝ) + 1) * 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) +
      α * (L : ℝ) * (2 : ℝ) ^ K * (c_h : ℝ) + 3 * (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) + 20
  have hCtot_pos : 0 < C_tot := by
    have hlog0 : 0 ≤ 𝒜        (𝒞        1 * (32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2)) := by
      apply 𝒾              
      have he1 : (1 : ℝ) ≤ 𝒞        1 := by have := 𝓽                   (1 : ℝ); linarith only [this]
      have h2K1 : (1 : ℝ) ≤ (2 : ℝ) ^ K := one_le_pow₀ (by norm_num)
      have hch1 : (1 : ℝ) ≤ (c_h : ℝ) := by exact_mod_cast hc_h1
      have h32 : (1 : ℝ) ≤ 32 * (2 : ℝ) ^ K * (c_h : ℝ) + 2 := by nlinarith only [h2K1, hch1]
      nlinarith only [he1, h32]
    positivity
  -- Pick `k₀ ≥ 10` large enough so all small-order log(poly(k)) terms are absorbed by `k`
  have hk₀_exists : ∃ k₀ : ℕ, 10 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      (𝒜        (2 * (L : ℝ) + 1) + 1 ≤ (0.5 : ℝ) * (k : ℝ)) ∧
      (𝒜        (20 * ((c₀ : ℝ) * (k : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n)) ≤ (k : ℝ)) ∧
      ((T₀ : ℝ) * 𝒜        (2 * (L : ℝ) + 1) ≤ (0.5 : ℝ) * (T₀ : ℝ) * (k : ℝ)) ∧
      (𝒜        (32 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (S : ℝ) *
        ((2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S) *
        (((T₀ : ℝ) + α + 1) ^ S) * (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ))) ≤ 2 * (k : ℝ)) := by
    set A1 : ℝ := 𝒜        (2 * (L : ℝ) + 1) + 1
    set A2 : ℝ := 𝒜        (20 * ((c₀ : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n))
    set A3 : ℝ := 𝒜        (32 * (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) *
        ((2 * ((2 : ℝ) ^ K * (c_h : ℝ)) ^ 2) ^ S) *
        (((T₀ : ℝ) + α + 1) ^ S) * (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (L : ℝ)))
    set D_deg : ℕ := 2 * S + 4
    set N₁ : ℕ := (4 * D_deg + 1) ^ 2
    set k₀ : ℕ := max 10 (max N₁ (𝕩        (2 * max 0 A1 + 2 * max 0 A2 + 2 * max 0 A3 + 10)))
    refine ⟨k₀, le_max_left _ _, fun k hk => ?_⟩
    have hk10 : 10 ≤ k := le_trans (le_max_left _ _) hk
    have hkN₁ : N₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
    have hkA : 2 * max 0 A1 + 2 * max 0 A2 + 2 * max 0 A3 + 10 ≤ (k : ℝ) := by
      have h1 : 𝕩        (2 * max 0 A1 + 2 * max 0 A2 + 2 * max 0 A3 + 10) ≤ k :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
      exact le_trans (𝔹           _) (by exact_mod_cast h1)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hlogk : (D_deg : ℝ) * 𝒜        (k : ℝ) ≤ (0.5 : ℝ) * (k : ℝ) := by
      have hsq : 4 * (D_deg : ℝ) ≤ 𝔔         (k : ℝ) := by
        have h1 : ((4 * D_deg + 1 : ℕ) : ℝ) ^ 2 ≤ (k : ℝ) := by
          have : (4 * D_deg + 1) ^ 2 ≤ k := hkN₁
          exact_mod_cast this
        have h2 : ((4 * D_deg + 1 : ℕ) : ℝ) ≤ 𝔔         (k : ℝ) := by
          rw [← Real.sqrt_sq (𝒦               _)]
          exact Real.sqrt_le_sqrt h1
        push_cast at h2; linarith
      have hlog_sq := real_log_le_two_sqrt hk_pos
      have hsqrt_sq : 𝔔         (k : ℝ) * 𝔔         (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt hk_pos.le
      have hsqrt_nn : 0 ≤ 𝔔         (k : ℝ) := Real.sqrt_nonneg _
      have hDnn : (0 : ℝ) ≤ (D_deg : ℝ) := 𝒦               D_deg
      nlinarith only [hsq, hlog_sq, hsqrt_sq, hsqrt_nn, hDnn]
    have hA1 : A1 ≤ (0.5 : ℝ) * (k : ℝ) := by
      have h1 := le_max_right (0 : ℝ) A1
      have h2 := le_max_left (0 : ℝ) A2
      have h3 := le_max_left (0 : ℝ) A3
      linarith only [hkA, h1, h2, h3]
    have hA2 : A2 ≤ (0.5 : ℝ) * (k : ℝ) := by
      have h1 := le_max_left (0 : ℝ) A1
      have h2 := le_max_right (0 : ℝ) A2
      have h3 := le_max_left (0 : ℝ) A3
      linarith only [hkA, h1, h2, h3]
    have hA3 : A3 ≤ (0.5 : ℝ) * (k : ℝ) := by
      have h1 := le_max_left (0 : ℝ) A1
      have h2 := le_max_left (0 : ℝ) A2
      have h3 := le_max_right (0 : ℝ) A3
      linarith only [hkA, h1, h2, h3]
    have hlogk_nn : 0 ≤ 𝒜        (k : ℝ) := 𝒾               (by exact_mod_cast (by omega : 1 ≤ k))
    refine ⟨hA1, ?_, ?_, ?_⟩
    · have hle : 20 * ((c₀ : ℝ) * (k : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n) ≤
          (20 * ((c₀ : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n)) * (k : ℝ) ^ 2 := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
        have h1 : (c₀ : ℝ) * (k : ℝ) + 1 ≤ ((c₀ : ℝ) + 1) * (k : ℝ) := by
          have : (0 : ℝ) ≤ (c₀ : ℝ) := 𝒦               c₀
          nlinarith only [hk1, this]
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        rw [mul_pow] at h2
        have h3 : 0 ≤ 20 * ((L : ℝ) + 1) ^ (2 * n) := by positivity
        nlinarith only [h2, h3]
      calc 𝒜        (20 * ((c₀ : ℝ) * (k : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n))
          ≤ 𝒜        ((20 * ((c₀ : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n)) * (k : ℝ) ^ 2) :=
            𝓥               (by positivity) hle
        _ = A2 + 2 * 𝒜        (k : ℝ) := by
            rw [𝕎            (by positivity) (by positivity), 𝓓           ]; push_cast; rfl
        _ ≤ (0.5 : ℝ) * (k : ℝ) + (D_deg : ℝ) * 𝒜        (k : ℝ) := by
            have h2D : (2 : ℝ) ≤ (D_deg : ℝ) := by dsimp only [D_deg]; exact_mod_cast (by omega : 2 ≤ 2 * S + 4)
            nlinarith only [hA2, h2D, hlogk_nn]
        _ ≤ (k : ℝ) := by linarith only [hlogk]
    · rw [show (0.5 : ℝ) * (T₀ : ℝ) * (k : ℝ) = (T₀ : ℝ) * ((0.5 : ℝ) * (k : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left (by dsimp only [A1] at hA1; linarith only [hA1]) (𝒦               T₀)
    · have hfact :
          32 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (S : ℝ) *
            ((2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S) *
            (((T₀ : ℝ) + α + 1) ^ S) * (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ) * (L : ℝ)) =
          (32 * (2 : ℝ) ^ K * (c_h : ℝ) * (S : ℝ) *
            ((2 * ((2 : ℝ) ^ K * (c_h : ℝ)) ^ 2) ^ S) *
            (((T₀ : ℝ) + α + 1) ^ S) * (2 * (2 : ℝ) ^ K * (c_h : ℝ) * (L : ℝ))) *
            (k : ℝ) ^ (2 * S + 2) := by
        have h1 : (2 * ((2 : ℝ) ^ K * (c_h : ℝ) * (k : ℝ)) ^ 2) ^ S =
            (2 * ((2 : ℝ) ^ K * (c_h : ℝ)) ^ 2) ^ S * (k : ℝ) ^ (2 * S) := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul]
          ring
        rw [h1, show 2 * S + 2 = 2 * S + 1 + 1 by omega, pow_succ, pow_succ]
        ring
      rw [hfact, 𝕎            (by positivity) (by positivity), 𝓓           ]
      have hdeg_le : ((2 * S + 2 : ℕ) : ℝ) ≤ (D_deg : ℝ) := by
        dsimp only [D_deg]; exact_mod_cast (by omega : 2 * S + 2 ≤ 2 * S + 4)
      have hmul := mul_le_mul_of_nonneg_right hdeg_le hlogk_nn
      dsimp only [A3] at hA3
      linarith only [hA3, hmul, hlogk]
  obtain ⟨k₀, hk₀10, hk₀_prop⟩ := hk₀_exists
  -- Return `C := C_tot + 2` and `B₀ := max 2 (Real.exp ((k₀ : ℝ) + 1))`
  refine ⟨C_tot + 2, max 2 (𝒞        ((k₀ : ℝ) + 1)), by linarith only [hCtot_pos], le_max_left _ _, ?_⟩
  intro b hbn_ge hb_le
  set b_n : ℤ := b (Fin.last m)
  have hbnR_ge2 : (2 : ℝ) ≤ (b_n : ℝ) := le_trans (le_max_left _ _) hbn_ge
  have hbn_pos : 0 < b_n := by
    have : (0 : ℝ) < (b_n : ℝ) := by linarith only [hbnR_ge2]
    exact_mod_cast this
  have hbnR_pos : (0 : ℝ) < (b_n : ℝ) := by exact_mod_cast hbn_pos
  set D : ℝ := 𝒜        (b_n : ℝ)
  have hD_ge : (k₀ : ℝ) + 1 ≤ D := by
    rw [𝔮                      hbnR_pos]
    exact le_trans (le_max_right _ _) hbn_ge
  set k : ℕ := Nat.floor D
  have hk_ge : k₀ ≤ k := by
    have h1 : (k₀ : ℝ) ≤ D := by linarith only [hD_ge]
    exact Nat.le_floor h1
  have hk10 : 10 ≤ k := le_trans hk₀10 hk_ge
  have hk_pos : 0 < k := by omega
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hk_le_D : (k : ℝ) ≤ D := Nat.floor_le (by have := 𝒦               (α := ℝ) k₀; linarith only [hD_ge, this])
  have hD_lt_k1 : D < (k : ℝ) + 1 := Nat.lt_floor_add_one D
  have hD_le_15k : D ≤ (1.5 : ℝ) * (k : ℝ) := by
    have : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
    linarith only [hD_lt_k1, this]
  obtain ⟨hlog2L, hlogU2, hT0log2L, hlogErr⟩ := hk₀_prop k hk_ge
  set Λ : ℝ := ∑ i : Fin n, (b i : ℝ) * 𝒜        (p i : ℝ)
  set Λ' : ℝ := Λ / (b_n : ℝ)
  have hΛ'abs : |Λ'| = |Λ| / (b_n : ℝ) := by rw [abs_div, abs_of_pos hbnR_pos]
  -- Proof by contradiction: assume |Λ| < b_n ^ (-(C_tot + 2))
  by_contra hlt_contra
  push Not at hlt_contra
  have hΛ_lt_exp : |Λ| < 𝒞        (-(C_tot + 2) * D) := by
    rwa [Real.rpow_def_of_pos hbnR_pos, mul_comm D] at hlt_contra
  have hΛ'_lt : |Λ'| < 𝒞        (-(C_tot + 2) * (k : ℝ)) := by
    have h1 : |Λ'| ≤ |Λ| := by
      rw [hΛ'abs]; exact div_le_self (abs_nonneg _) (by linarith only [hbnR_ge2])
    have h2 : 𝒞        (-(C_tot + 2) * D) ≤ 𝒞        (-(C_tot + 2) * (k : ℝ)) := by
      apply 𝒹.mpr              ; nlinarith only [hCtot_pos, hk_le_D]
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hΛ_lt_exp h2)
  -- Define `h₀`, `L₀` and construct coefficients `c : Idx L₀ L m → ℤ` via Siegel's Lemma
  set h₀ : ℕ := c_h * k
  have hh₀1 : 1 ≤ h₀ := 𝓹           hc_h1 hk_pos
  set L₀ : ℕ := c₀ * k
  have hL₀1 : 1 ≤ L₀ := 𝓹           hc₀1 hk_pos
  -- Equation index type: `(s_idx : Fin h₀)` representing `s = s_idx.val + 1 ∈ 1..h₀`,
  -- and `t : {t : Fin n → Fin (T₀ + 1) // ∑ i, (t i).val ≤ T₀}`
  let EqIdx := Fin h₀ × {t : Fin n → Fin (T₀ + 1) // ∑ i : Fin n, (t i).val ≤ T₀}
  have hcard_Eq : 𝒲            EqIdx ≤ h₀ * (T₀ + 1) ^ n := by
    dsimp only [EqIdx]
    rw [𝖂                , 𝔏               ]
    apply 𝓬                   h₀
    have hsub := Ľ                       (fun t : Fin n → Fin (T₀ + 1) => ∑ i : Fin n, (t i).val ≤ T₀)
    simpa [𝕍               , 𝔏               ] using hsub
  have hcard_Idx : 𝒲            (Idx L₀ L m) = (L₀ + 1) * (L + 1) ^ n := by
    simp [Idx, 𝖂                , 𝔏               , n]
  have hcard_pos : 0 < 𝒲            (Idx L₀ L m) := by rw [hcard_Idx]; positivity
  have h2card : 2 * 𝒲            EqIdx ≤ 𝒲            (Idx L₀ L m) := by
    have hT0L : T₀ + 1 ≤ (K * s_ratio + 1) * L := by
      have : T₀ = K * s_ratio * L := by dsimp only [T₀, S]; ring
      rw [this, add_mul, one_mul]
      exact 𝕁                   hL1 _
    have hc0_ge : 2 * c_h * (K * s_ratio + 1) ^ n ≤ c₀ := by
      dsimp only [c₀]
      exact 𝓂                    ((K * s_ratio + 1) ^ n) (𝓂                    c_h (by norm_num : 2 ≤ 4))
    calc 2 * 𝒲            EqIdx
        ≤ 2 * (h₀ * (T₀ + 1) ^ n) := 𝓬                   2 hcard_Eq
      _ ≤ 2 * (h₀ * ((K * s_ratio + 1) * L) ^ n) :=
          𝓬                   2 (𝓬                   h₀ (𝓾                   hT0L n))
      _ = (2 * c_h * (K * s_ratio + 1) ^ n) * (k * L ^ n) := by
          dsimp only [h₀]; rw [mul_pow]; ring
      _ ≤ c₀ * (k * L ^ n) := 𝓂                    _ hc0_ge
      _ = L₀ * L ^ n := by dsimp only [L₀]; ring
      _ ≤ (L₀ + 1) * (L + 1) ^ n :=
          𝔾              (𝖈           _) (𝓾                   (𝖈           L) n)
      _ = 𝒲            (Idx L₀ L m) := hcard_Idx.symm
  -- Build integer matrix A : EqIdx → Idx L₀ L m → ℤ
  have hmat_exists : ∀ (eq : EqIdx) (idx : Idx L₀ L m), ∃ z : ℤ,
      (z : ℚ) =
        ((𝒵           k : ℚ) ^ (eq.2.1 0).val) *
        ((b_n : ℚ) ^ (∑ r : Fin m, (eq.2.1 (Fin.succ r)).val)) *
        ((𝒥                     (eq.2.1 0).val (feldmanPoly k idx.1.val)).eval ((eq.1.val + 1 : ℕ) : ℚ) *
          (∏ r : Fin m, (gammaRat b idx r) ^ (eq.2.1 (Fin.succ r)).val) *
          (∏ i : Fin n, ((p i : ℚ) ^ (idx.2 i).val) ^ (eq.1.val + 1))) := by
    intro eq idx
    obtain ⟨zF, hzF⟩ := lcmUpto_pow_mul_hasseDeriv_feldmanPoly_int hk_pos idx.1.val (eq.2.1 0).val (eq.1.val + 1)
    refine ⟨zF * (∏ r : Fin m, (gammaInt b idx r) ^ (eq.2.1 (Fin.succ r)).val) *
        (∏ i : Fin n, ((p i : ℤ) ^ (idx.2 i).val) ^ (eq.1.val + 1)), ?_⟩
    have hpg : ((b_n : ℚ) ^ (∑ r : Fin m, (eq.2.1 (Fin.succ r)).val)) *
        (∏ r : Fin m, (gammaRat b idx r) ^ (eq.2.1 (Fin.succ r)).val) =
        ∏ r : Fin m, ((gammaInt b idx r : ℚ) ^ (eq.2.1 (Fin.succ r)).val) := by
      rw [← 𝓚                         , ← 𝓫                      ]
      apply 𝓒                 rfl; intro r _
      rw [← mul_pow, bn_mul_gammaRat (ne_of_gt hbn_pos) idx r]
    simp only [𝕻           , 𝖞            , Int.cast_pow, 𝓠               ]
    rw [hzF, ← hpg]
    ring
  choose Amat hAmat using hmat_exists
  -- Bound |Amat eq idx| ≤ Hmat using `baker_matrix_entry_bound`
  set Hmat : ℕ := 𝕩        (𝒞        (M₀ * (k : ℝ)))
  have hAmat_bound : ∀ eq idx, (Amat eq idx).natAbs ≤ Hmat := by
    intro eq idx
    have hreal : |(Amat eq idx : ℝ)| ≤ 𝒞        (M₀ * (k : ℝ)) := by
      have hα_sum : ∑ i : Fin (m + 1), 𝒜        (p i : ℝ) ≤ α := by dsimp only [α]; linarith
      exact baker_matrix_entry_bound hk_pos rfl p hp_pr hbn_pos hb_le hα_sum hlog2L hD_lt_k1
        (show eq.1.val + 1 ≤ c_h * k from eq.1.isLt) eq.2.2 idx (Amat eq idx) (hAmat eq idx)
    have hnatR : ((Amat eq idx).natAbs : ℝ) ≤ (Hmat : ℝ) := by
      rw [← 𝓠                (R := ℝ), 𝔂                 , 𝕓           ]
      exact le_trans hreal (𝔹           _)
    exact_mod_cast hnatR
  -- Apply Siegel's Lemma!
  obtain ⟨c, hc_ne, hc_bound, hc_zero⟩ := siegel_lemma Amat Hmat hAmat_bound hcard_pos h2card
  set Cmax : ℝ := ((2 * 𝒲            (Idx L₀ L m) * Hmat + 1 : ℕ) : ℝ)
  have hCmax_nn : 0 ≤ Cmax := 𝒦               _
  have hc_abs : ∀ idx, |(c idx : ℝ)| ≤ Cmax := by
    intro idx
    have hnat : ((c idx).natAbs : ℝ) ≤ Cmax := by
      dsimp only [Cmax]; exact_mod_cast hc_bound idx
    rwa [← 𝓠                (R := ℝ), 𝔂                 , 𝕓           ] at hnat
  have hUCmax : (𝒲            (Idx L₀ L m) : ℝ) * Cmax ≤ 𝒞        ((M₀ + 1) * (k : ℝ)) := by
    have hHmat_le : (Hmat : ℝ) ≤ 2 * 𝒞        (M₀ * (k : ℝ)) := by
      have h1 : (Hmat : ℝ) < 𝒞        (M₀ * (k : ℝ)) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (1 : ℝ) ≤ 𝒞        (M₀ * (k : ℝ)) := 𝖔               (by positivity)
      linarith only [h1, h2]
    have hcardR : (𝒲            (Idx L₀ L m) : ℝ) = ((c₀ : ℝ) * (k : ℝ) + 1) * ((L : ℝ) + 1) ^ n := by
      rw [hcard_Idx]; dsimp only [L₀]; push_cast; rfl
    have hcard_ge1 : (1 : ℝ) ≤ (𝒲            (Idx L₀ L m) : ℝ) := by exact_mod_cast hcard_pos
    have hpoly_le : (𝒲            (Idx L₀ L m) : ℝ) * Cmax ≤
        (20 * ((c₀ : ℝ) * (k : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n)) * 𝒞        (M₀ * (k : ℝ)) := by
      have hexp1 : (1 : ℝ) ≤ 𝒞        (M₀ * (k : ℝ)) := 𝖔               (by positivity)
      have hC : Cmax ≤ 5 * (𝒲            (Idx L₀ L m) : ℝ) * 𝒞        (M₀ * (k : ℝ)) := by
        dsimp only [Cmax]; push_cast
        have h1 : (1 : ℝ) ≤ (𝒲            (Idx L₀ L m) : ℝ) * 𝒞        (M₀ * (k : ℝ)) :=
          one_le_mul_of_one_le_of_one_le hcard_ge1 hexp1
        have h2 := mul_le_mul_of_nonneg_left hHmat_le (show (0 : ℝ) ≤ 2 * (𝒲            (Idx L₀ L m) : ℝ) by positivity)
        linarith only [h1, h2]
      have hsq : (𝒲            (Idx L₀ L m) : ℝ) * (𝒲            (Idx L₀ L m) : ℝ) =
          ((c₀ : ℝ) * (k : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n) := by
        rw [hcardR, two_mul, pow_add]; ring
      calc (𝒲            (Idx L₀ L m) : ℝ) * Cmax
          ≤ (𝒲            (Idx L₀ L m) : ℝ) * (5 * (𝒲            (Idx L₀ L m) : ℝ) * 𝒞        (M₀ * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hC (by positivity)
        _ = 5 * (((c₀ : ℝ) * (k : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n)) * 𝒞        (M₀ * (k : ℝ)) := by
            rw [← hsq]; ring
        _ ≤ 20 * ((c₀ : ℝ) * (k : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n) * 𝒞        (M₀ * (k : ℝ)) := by
            have hnn : 0 ≤ ((c₀ : ℝ) * (k : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n) * 𝒞        (M₀ * (k : ℝ)) := by
              positivity
            linarith only [hnn]
    have h20 : 20 * ((c₀ : ℝ) * (k : ℝ) + 1) ^ 2 * ((L : ℝ) + 1) ^ (2 * n) ≤ 𝒞        (k : ℝ) := by
      rw [← 𝔈                      (by positivity)]; exact hlogU2
    calc (𝒲            (Idx L₀ L m) : ℝ) * Cmax
        ≤ 𝒞        (k : ℝ) * 𝒞        (M₀ * (k : ℝ)) :=
          le_trans hpoly_le (mul_le_mul_of_nonneg_right h20 (by positivity))
      _ = 𝒞        ((M₀ + 1) * (k : ℝ)) := by rw [← 𝓆           ]; congr 1; ring
  -- Base case j = 0: Psi c t s = 0 for all 1 ≤ s ≤ h₀ and ∑ i, t i ≤ T₀
  have hbase : ∀ s ∈ 𝒳          1 h₀, ∀ t : Fin n → ℕ, (∑ i, t i) ≤ T₀ →
      Psi k p b c t s = 0 := by
    intro s hs t ht
    have hs1 : 1 ≤ s := (𝒴.mp              hs).1
    have hsh : s ≤ h₀ := (𝒴.mp              hs).2
    let eq : EqIdx :=
      (⟨s - 1, by omega⟩,
       ⟨fun i => ⟨t i, by
          have := 𝓩                    (f := t) (fun _ _ => 𝕟           _) (𝒸               i)
          omega⟩,
        by simpa using ht⟩)
    have hz : ∑ idx : Idx L₀ L m, Amat eq idx * c idx = 0 := hc_zero eq
    have hq : ((𝒵           k : ℚ) ^ (t 0)) * ((b_n : ℚ) ^ (∑ r : Fin m, t (Fin.succ r))) *
        Psi k p b c t s = 0 := by
      unfold Psi
      rw [𝒿             ]
      have hsum_eq : ∑ idx : Idx L₀ L m,
            ((𝒵           k : ℚ) ^ (t 0)) * ((b_n : ℚ) ^ (∑ r : Fin m, t (Fin.succ r))) *
            ((c idx : ℚ) *
              (𝒥                     (t 0) (feldmanPoly k idx.1.val)).eval (s : ℚ) *
              (∏ r : Fin m, (gammaRat b idx r) ^ (t (Fin.succ r))) *
              (∏ i : Fin n, ((p i : ℚ) ^ (idx.2 i).val) ^ s)) =
          ∑ idx : Idx L₀ L m, (Amat eq idx : ℚ) * (c idx : ℚ) := by
        apply 𝒩                rfl
        intro idx _
        have hA := hAmat eq idx
        have hs_eq : eq.1.val + 1 = s := by dsimp only [eq]; omega
        have ht_eq : ∀ i, (eq.2.1 i).val = t i := fun _ => rfl
        simp only [hs_eq, ht_eq] at hA
        rw [hA]; ring
      rw [hsum_eq]
      have hzQ : (∑ idx : Idx L₀ L m, (Amat eq idx : ℚ) * (c idx : ℚ)) =
          ((∑ idx : Idx L₀ L m, Amat eq idx * c idx : ℤ) : ℚ) := by push_cast; rfl
      rw [hzQ, hz, 𝕲            ]
    have hdenQ : ((𝒵           k : ℚ) ^ (t 0)) * ((b_n : ℚ) ^ (∑ r : Fin m, t (Fin.succ r))) ≠ 0 := by
      have h1 : (𝒵           k : ℚ) ≠ 0 := by exact_mod_cast (𝔙               k).ne'
      have h2 : (b_n : ℚ) ≠ 0 := by exact_mod_cast hbn_pos.ne'
      positivity
    exact (mul_eq_zero.mp hq).resolve_left hdenQ
  -- Extrapolation induction over j = 0..K using `baker_extrap_step`!
  have h65α : 65 * α * (L : ℝ) ≤ (0.55 : ℝ) * (S : ℝ) := by
    have hS_eq : (S : ℝ) = (s_ratio : ℝ) * (L : ℝ) := by dsimp only [S]; push_cast; rfl
    rw [hS_eq]
    have hL0 : (0 : ℝ) ≤ (L : ℝ) := 𝒦               L
    nlinarith only [hs_ratio_ge, hL0, hα_ge1]
  have hα_sum : ∑ i : Fin (m + 1), 𝒜        (p i : ℝ) ≤ α := by dsimp only [α]; linarith only []
  have hextrap : ∀ j : ℕ, j ≤ K →
      ∀ s ∈ 𝒳          1 (2 ^ j * h₀), ∀ t : Fin n → ℕ, (∑ i, t i) ≤ (K - j) * S →
      Psi k p b c t s = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ s hs t ht
      simp only [pow_zero, one_mul, 𝖟           ] at hs ht
      exact hbase s hs t ht
    | succ j ih =>
      intro hjK
      exact baker_extrap_step hk_pos hL1 hS1 hc_h1 hjK rfl rfl rfl p hp_pr hbn_pos hb_le hD_le_15k
        hα_ge1 hα_sum hαm_le h65α rfl rfl hCtot_pos hpoly_S_dom hT0log2L hlogErr
        (by rw [← hΛ'abs]; exact hΛ'_lt) c hCmax_nn hc_abs hUCmax (ih (by omega))
  -- Step K: Psi c 0 s = 0 for all 1 ≤ s ≤ 2^K * h₀ ≥ (L₀ + 1) * (L + 1)^n
  have hvan_K : ∀ s ∈ 𝒳          1 ((L₀ + 1) * 𝒲            (Fin n → Fin (L + 1))),
      Psi k p b c (fun _ => 0) s = 0 := by
    intro s hs
    have hs1 : 1 ≤ s := (𝒴.mp              hs).1
    have hs_hi : s ≤ 2 ^ K * h₀ := by
      have h1 := (𝒴.mp              hs).2
      simp only [𝕍               , 𝔏               ] at h1
      have hL0_le : L₀ + 1 ≤ 2 * c₀ * k := by
        have h2L : L₀ + 1 ≤ 2 * L₀ := by omega
        calc L₀ + 1 ≤ 2 * L₀ := h2L
          _ = 2 * c₀ * k := by dsimp only [L₀]; ring
      have hdom : (L₀ + 1) * (L + 1) ^ n ≤ 2 ^ K * h₀ := by
        calc (L₀ + 1) * (L + 1) ^ n
            ≤ (2 * c₀ * k) * (L + 1) ^ n := 𝓂                    _ hL0_le
          _ = (8 * (K * s_ratio + 1) ^ n * (L + 1) ^ n) * h₀ := by
              dsimp only [c₀, h₀]; ring
          _ ≤ 2 ^ K * h₀ := 𝓂                    h₀ hK_dom
      exact le_trans h1 hdom
    exact hextrap K le_rfl s (𝒴.mpr              ⟨hs1, hs_hi⟩) (fun _ => 0) (by simp)
  -- Apply discrete shift-operator nonvanishing (Section 5)!
  let ω : (Fin n → Fin (L + 1)) → ℕ := fun μ => ∏ i : Fin n, p i ^ (μ i).val
  have hω_inj : 𝓧                  ω := prime_pow_prod_injective hp_pr hp_inj
  have hω_pos : ∀ μ, 0 < ω μ := fun μ => 𝕗               fun i _ => pow_pos (hp_pr i).pos _
  let Q : (Fin n → Fin (L + 1)) → Polynomial ℚ :=
    fun μ => ∑ l₀ : Fin (L₀ + 1), C (c (l₀, μ) : ℚ) * feldmanPoly k l₀.val
  have hQ_deg : ∀ μ, (Q μ).natDegree ≤ L₀ := by
    intro μ
    refine le_trans (ċ                           𝓑           _) ?_
    rw [Ş                 ]
    refine ⟨𝕟           L₀, fun l₀ _ => ?_⟩
    refine le_trans (𝕃                             _ _) ?_
    rw [natDegree_feldmanPoly hk_pos]
    exact 𝓅.mp               l₀.isLt
  have hvan_Q : ∀ s ∈ 𝒳          1 ((L₀ + 1) * 𝒲            (Fin n → Fin (L + 1))),
      ∑ μ : Fin n → Fin (L + 1), (Q μ).eval (s : ℚ) * (ω μ : ℚ) ^ s = 0 := by
    intro s hs
    have hPsi0 := hvan_K s hs
    rw [← hPsi0]
    unfold Psi
    simp only [ğ                         , LinearMap.id_apply, pow_zero, Ř                    , mul_one]
    rw [Ĺ                          ]
    apply 𝒩                rfl
    intro μ _
    dsimp only [Q, ω]
    rw [𝓛                        , 𝓷             ]
    apply 𝒩                rfl
    intro l₀ _
    rw [𝓈                  , 𝓉                , 𝔁            , 𝕖              ]
    simp only [𝕹           ]; rfl
  have hQ_all_zero := exp_poly_zero_of_zero_on_Icc ω hω_inj hω_pos L₀ Q hQ_deg hvan_Q
  obtain ⟨⟨l₀_ne, μ_ne⟩, hne⟩ := hc_ne
  have hQne : Q μ_ne ≠ 0 :=
    sum_feldmanPoly_ne_zero hk_pos (fun l₀ => (c (l₀, μ_ne) : ℚ)) ⟨l₀_ne, by exact_mod_cast hne⟩
  exact hQne (hQ_all_zero μ_ne)

/- Section 8: Reduction from `H1` + Inlined `R1.H2`, `R1.H3`, `R1.main` -/

theorem baker_feldman_H1 :
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (b : ℕ → ℤ) (B : ℝ), 2 ≤ B → (∀ p ∈ S, |(b p : ℝ)| ≤ B) → (∃ p ∈ S, b p ≠ 0) →
        c * B ^ (-C) ≤ |∑ p ∈ S, (b p : ℝ) * 𝒜        (p : ℝ)| := by
  classical
  intro S hS
  by_cases hcard : S.card ≤ 1
  · refine ⟨1, 𝒜        2, zero_lt_one, 𝓺            (by norm_num), ?_⟩
    intro b B hB _ hne
    obtain ⟨p₀, hp₀S, hp₀ne⟩ := hne
    have hSeq : S = {p₀} := by
      rw [Finset.card_le_one_iff_subset_singleton] at hcard
      obtain ⟨a, ha⟩ := hcard
      have hp0a : p₀ = a := Ś.mp                    (ha hp₀S)
      subst hp0a
      exact Finset.Subset.antisymm ha (Œ.mpr                           hp₀S)
    rw [hSeq, Ō                   , abs_mul]
    have hb1 : (1 : ℝ) ≤ |(b p₀ : ℝ)| := by
      have : (1 : ℤ) ≤ |b p₀| := 𝖘              hp₀ne
      exact_mod_cast this
    have hlp : 𝒜        2 ≤ |𝒜        (p₀ : ℝ)| := by
      have hp2 : (2 : ℝ) ≤ (p₀ : ℝ) := by exact_mod_cast (hS p₀ hp₀S).two_le
      have h1 : 𝒜        2 ≤ 𝒜        (p₀ : ℝ) := 𝓥               (by norm_num) hp2
      rw [abs_of_nonneg (le_trans (𝓺            (by norm_num)).le h1)]
      exact h1
    have hB1 : B ^ (-(1 : ℝ)) ≤ 1 := by
      rw [𝕮             (by linarith), Real.rpow_one]
      exact inv_le_one_of_one_le₀ (by linarith)
    calc 𝒜        2 * B ^ (-(1 : ℝ))
        ≤ 𝒜        2 * 1 := mul_le_mul_of_nonneg_left hB1 (𝓺            (by norm_num)).le
      _ = 1 * 𝒜        2 := by ring
      _ ≤ |(b p₀ : ℝ)| * |𝒜        (p₀ : ℝ)| :=
          mul_le_mul hb1 hlp (𝓺            (by norm_num)).le (abs_nonneg _)
  · have hn2 : 2 ≤ S.card := by omega
    set n := S.card
    set m := n - 1
    have hmn : m + 1 = n := by omega
    have hm1 : 1 ≤ m := by omega
    let e : Fin (m + 1) ≃ S := (ļ                        (by simp [hmn, n])).symm
    -- For each `pivot : Fin (m + 1)`, permute `pivot` to `Fin.last m` and apply `baker_feldman_core`
    have hpivot_bound : ∀ pivot : Fin (m + 1), ∃ C B₀ : ℝ, 0 < C ∧ 2 ≤ B₀ ∧
        ∀ b : Fin (m + 1) → ℤ, B₀ ≤ (b pivot : ℝ) → (∀ i, |b i| ≤ b pivot) →
          ((b pivot : ℝ)) ^ (-C) ≤ |∑ i : Fin (m + 1), (b i : ℝ) * 𝒜        ((e i : ℕ) : ℝ)| := by
      intro pivot
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap pivot (Fin.last m)
      let p' : Fin (m + 1) → ℕ := fun i => (e (σ i) : ℕ)
      have hp'_pr : ∀ i, (p' i).Prime := fun i => hS (e (σ i)) (e (σ i)).2
      have hp'_inj : 𝓧                  p' := fun i j hij =>
        σ.injective (e.injective (Subtype.ext hij))
      obtain ⟨C, B₀, hC, hB₀, hcore⟩ := baker_feldman_core hm1 p' hp'_pr hp'_inj
      refine ⟨C, B₀, hC, hB₀, fun b hge hle => ?_⟩
      let b' : Fin (m + 1) → ℤ := fun i => b (σ i)
      have hlast : b' (Fin.last m) = b pivot := by
        dsimp only [b', σ]; rw [Equiv.swap_apply_right]
      have h1 := hcore b' (by rwa [hlast]) (fun i => by rw [hlast]; exact hle (σ i))
      rw [hlast] at h1
      have hsum_eq : ∑ i : Fin (m + 1), (b' i : ℝ) * 𝒜        (p' i : ℝ) =
          ∑ i : Fin (m + 1), (b i : ℝ) * 𝒜        ((e i : ℕ) : ℝ) :=
        Equiv.sum_comp σ (fun i => (b i : ℝ) * 𝒜        ((e i : ℕ) : ℝ))
      rwa [hsum_eq] at h1
    choose C_piv B₀_piv hC_piv hB₀_piv hcore_piv using hpivot_bound
    have huniv_ne : (𝓑           : Finset (Fin (m + 1))).Nonempty := ⟨0, 𝒸               0⟩
    set C : ℝ := (𝓑.image           C_piv).max' (huniv_ne.image _)
    set B₀ : ℝ := (𝓑.image           B₀_piv).max' (huniv_ne.image _)
    have hC_ge : ∀ pivot, C_piv pivot ≤ C := fun pivot =>
      𝕠              _ _ (𝕬                       C_piv (𝒸               pivot))
    have hB₀_ge : ∀ pivot, B₀_piv pivot ≤ B₀ := fun pivot =>
      𝕠              _ _ (𝕬                       B₀_piv (𝒸               pivot))
    have hC_pos : 0 < C := lt_of_lt_of_le (hC_piv 0) (hC_ge 0)
    have hB₀_ge2 : 2 ≤ B₀ := le_trans (hB₀_piv 0) (hB₀_ge 0)
    -- Handle small bounded integer vectors `|b_i| ≤ ⌈B₀⌉` via finiteness + `sum_int_mul_log_ne_zero`
    set K_fin : ℕ := 𝕩        B₀
    let SmallSet : Finset (Fin (m + 1) → ℤ) :=
      (ĺ                fun _ : Fin (m + 1) => 𝒳          (-(K_fin : ℤ)) (K_fin : ℤ)).filter
        (fun v => ∃ i, v i ≠ 0)
    have hSmall_ne : SmallSet.Nonempty := by
      refine ⟨fun _ => 1, 𝒰.mpr                 ⟨?_, ⟨0, one_ne_zero⟩⟩⟩
      rw [𝕴                   ]
      intro _; rw [𝒴             ]
      have hK1 : 1 ≤ K_fin := by
        have : (1 : ℝ) ≤ (K_fin : ℝ) := le_trans (by linarith) (𝔹           B₀)
        exact_mod_cast this
      omega
    let valFn : (Fin (m + 1) → ℤ) → ℝ :=
      fun v => |∑ i : Fin (m + 1), (v i : ℝ) * 𝒜        ((e i : ℕ) : ℝ)|
    obtain ⟨vmin, hvmin_mem, hvmin_le⟩ := ş                       SmallSet valFn hSmall_ne
    have hvmin_pos : 0 < valFn vmin := by
      dsimp only [valFn]
      rw [abs_pos]
      have hne_v : ∃ i, vmin i ≠ 0 := (𝒰.mp                 hvmin_mem).2
      let b_nat : ℕ → ℤ := fun q => if hq : q ∈ S then vmin (e.symm ⟨q, hq⟩) else 0
      have hsum_eq : ∑ i : Fin (m + 1), (vmin i : ℝ) * 𝒜        ((e i : ℕ) : ℝ) =
          ∑ q ∈ S, (b_nat q : ℝ) * 𝒜        (q : ℝ) := by
        rw [← 𝔦                 S]
        refine 𝖁                 e _ _ fun i => ?_
        dsimp only [b_nat]
        rw [dif_pos (e i).2, Equiv.symm_apply_apply]
      rw [hsum_eq]
      apply sum_int_mul_log_ne_zero hS
      obtain ⟨i₀, hi₀⟩ := hne_v
      refine ⟨(e i₀ : ℕ), (e i₀).2, ?_⟩
      dsimp only [b_nat]
      rw [dif_pos (e i₀).2, Equiv.symm_apply_apply]
      exact hi₀
    set c_const : ℝ := min 1 (valFn vmin)
    have hc_pos : 0 < c_const := lt_min zero_lt_one hvmin_pos
    refine ⟨C, c_const, hC_pos, hc_pos, ?_⟩
    intro b B hB hbB hne
    let v : Fin (m + 1) → ℤ := fun i => b (e i : ℕ)
    have hsum_v : ∑ p ∈ S, (b p : ℝ) * 𝒜        (p : ℝ) =
        ∑ i : Fin (m + 1), (v i : ℝ) * 𝒜        ((e i : ℕ) : ℝ) := by
      rw [← 𝔦                 S]
      exact (𝖁                 e _ _ fun _ => rfl).symm
    rw [hsum_v]
    have hne_v : ∃ i, v i ≠ 0 := by
      obtain ⟨q, hqS, hqne⟩ := hne
      refine ⟨e.symm ⟨q, hqS⟩, ?_⟩
      dsimp only [v]; simpa using hqne
    -- Pick pivot maximizing `|v i|`
    obtain ⟨pivot, _, hpivot_max⟩ := 𝕭                       𝓑           (fun i => |v i|) huniv_ne
    have hpivot_ne : v pivot ≠ 0 := by
      obtain ⟨i₀, hi₀⟩ := hne_v
      have h1 : 0 < |v i₀| := abs_pos.mpr hi₀
      have h2 := hpivot_max i₀ (𝒸               i₀)
      exact abs_pos.mp (lt_of_lt_of_le h1 h2)
    -- Replace `v` by `w := if 0 < v pivot then v else -v` so `0 < w pivot` and `|∑ w| = |∑ v|`
    let w : Fin (m + 1) → ℤ := fun i => if 0 < v pivot then v i else -v i
    have hw_sum : |∑ i : Fin (m + 1), (w i : ℝ) * 𝒜        ((e i : ℕ) : ℝ)| =
        |∑ i : Fin (m + 1), (v i : ℝ) * 𝒜        ((e i : ℕ) : ℝ)| := by
      dsimp only [w]
      split_ifs with hpos
      · rfl
      · have hneg : ∑ i : Fin (m + 1), ((-v i : ℤ) : ℝ) * 𝒜        ((e i : ℕ) : ℝ) =
            -(∑ i : Fin (m + 1), (v i : ℝ) * 𝒜        ((e i : ℕ) : ℝ)) := by
          rw [← 𝔫                     ]
          apply 𝒩                rfl; intro i _; push_cast; ring
        rw [hneg, abs_neg]
    rw [← hw_sum]
    have hw_piv_eq : w pivot = |v pivot| := by
      dsimp only [w]
      split_ifs with hpos
      · exact (abs_of_pos hpos).symm
      · have hlt : v pivot < 0 := lt_of_le_of_ne (not_lt.mp hpos) hpivot_ne
        exact (abs_of_neg hlt).symm
    have hw_max : ∀ i, |w i| ≤ w pivot := by
      intro i
      rw [hw_piv_eq]
      dsimp only [w]
      split_ifs
      · exact hpivot_max i (𝒸               i)
      · rw [abs_neg]; exact hpivot_max i (𝒸               i)
    have hw_piv_le_B : (w pivot : ℝ) ≤ B := by
      rw [hw_piv_eq, 𝕓           ]
      exact hbB (e pivot : ℕ) (e pivot).2
    by_cases hbig : B₀ ≤ (w pivot : ℝ)
    · have h1 := hcore_piv pivot w (le_trans (hB₀_ge pivot) hbig) hw_max
      have hwp_pos : (0 : ℝ) < (w pivot : ℝ) := by linarith
      have hB_pos : (0 : ℝ) < B := by linarith
      have hpow1 : B ^ (-C) ≤ (w pivot : ℝ) ^ (-C) :=
        𝕢                           hwp_pos hw_piv_le_B (by linarith)
      have hpow2 : (w pivot : ℝ) ^ (-C) ≤ (w pivot : ℝ) ^ (-C_piv pivot) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (neg_le_neg (hC_ge pivot))
      have hc1 : c_const ≤ 1 := min_le_left _ _
      calc c_const * B ^ (-C)
          ≤ 1 * B ^ (-C) := mul_le_mul_of_nonneg_right hc1 (𝖒                hB_pos.le _)
        _ = B ^ (-C) := one_mul _
        _ ≤ (w pivot : ℝ) ^ (-C_piv pivot) := le_trans hpow1 hpow2
        _ ≤ |∑ i : Fin (m + 1), (w i : ℝ) * 𝒜        ((e i : ℕ) : ℝ)| := h1
    · push Not at hbig
      have hw_mem : w ∈ SmallSet := by
        rw [𝒰                ]
        refine ⟨?_, ⟨pivot, by rw [hw_piv_eq]; exact abs_ne_zero.mpr hpivot_ne⟩⟩
        rw [𝕴                   ]
        intro i
        rw [𝒴             ]
        have hi_le : |(w i : ℝ)| ≤ (K_fin : ℝ) := by
          have h1 : |(w i : ℝ)| ≤ (w pivot : ℝ) := by exact_mod_cast hw_max i
          exact le_trans h1 (le_trans hbig.le (𝔹           B₀))
        have hiZ : |w i| ≤ (K_fin : ℤ) := by exact_mod_cast hi_le
        exact abs_le.mp hiZ
      have hmin := hvmin_le w hw_mem
      have hBpow : B ^ (-C) ≤ 1 := by
        rw [𝕮             (by linarith)]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by linarith) hC_pos.le)
      calc c_const * B ^ (-C)
          ≤ valFn vmin * 1 := mul_le_mul (min_le_right _ _) hBpow (𝖒                (by linarith) _) hvmin_pos.le
        _ = valFn vmin := mul_one _
        _ ≤ valFn w := hmin

/- Inlined R1.H2, R1.H3, and R1.main -/

lemma smooth_pow_mem {P : Set ℕ} {p : ℕ} (hp : p ∈ P) (hpp : p.Prime) (k : ℕ) :
    p ^ k ∈ Erdos675.composedOf P := by
  refine ⟨pow_pos hpp.pos k, fun q hq hqd => ?_⟩
  have := (𝔧                          hq hpp).1 (hq.dvd_of_dvd_pow hqd)
  rw [this]; exact hp

lemma smooth_mul_mem {P : Set ℕ} {p m : ℕ} (hp : p ∈ P) (hpp : p.Prime)
    (hm : m ∈ Erdos675.composedOf P) : p * m ∈ Erdos675.composedOf P := by
  refine ⟨𝓹           hpp.pos hm.1, fun q hq hqd => ?_⟩
  rcases (Nat.Prime.dvd_mul hq).1 hqd with h | h
  · rw [(𝔧                          hq hpp).1 h]; exact hp
  · exact hm.2 q hq h

lemma smooth_infinite {P : Set ℕ} {p : ℕ} (hp : p ∈ P) (hpp : p.Prime) :
    (Set.ofPred (· ∈ Erdos675.composedOf P)).Infinite := by
  have hinj : 𝓧                  (fun k : ℕ => p ^ k) := Nat.pow_right_injective hpp.two_le
  exact Set.infinite_of_injective_forall_mem hinj fun k => smooth_pow_mem hp hpp k

lemma smooth_H2 :
    ∀ P : Set ℕ, P.Finite → P.Nonempty → P ⊆ {p : ℕ | p.Prime} →
      StrictMono (Erdos240.a P) ∧ (∀ i, Erdos240.a P i ∈ Erdos675.composedOf P) ∧
        ∀ p ∈ P, ∀ i, Erdos240.a P (i + 1) ≤ p * Erdos240.a P i := by
  classical
  intro P _ hne hsub
  obtain ⟨p₀, hp₀⟩ := hne
  have hinf := smooth_infinite hp₀ (hsub hp₀)
  have hmem : ∀ i, Erdos240.a P i ∈ Erdos675.composedOf P := fun i =>
    Nat.nth_mem_of_infinite hinf i
  refine ⟨Nat.nth_strictMono hinf, hmem, fun p hp i => ?_⟩
  have hpp : p.Prime := hsub hp
  have hpm := smooth_mul_mem hp hpp (hmem i)
  have hpos := (hmem i).1
  obtain ⟨k, hk⟩ : ∃ k, Nat.nth (· ∈ Erdos675.composedOf P) k = p * Erdos240.a P i :=
    ⟨_, Nat.nth_count hpm⟩
  have hlt : Erdos240.a P i < Nat.nth (· ∈ Erdos675.composedOf P) k := by
    rw [hk]
    have := hpp.two_le
    nlinarith
  have hik : i < k := (Nat.nth_lt_nth hinf).1 hlt
  have : Erdos240.a P (i + 1) ≤ Nat.nth (· ∈ Erdos675.composedOf P) k :=
    (Nat.nth_le_nth hinf).2 hik
  rwa [hk] at this

lemma smooth_logsum (S : Finset ℕ) (n : ℕ) (hS : ∀ p : ℕ, p.Prime → p ∣ n → p ∈ S) :
    𝒜        (n : ℝ) = ∑ p ∈ S, (n.factorization p : ℝ) * 𝒜        (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
  apply 𝓙                
  · intro p hp
    rw [Nat.support_factorization] at hp
    exact hS p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
  · intro p _ hp
    rw [Finsupp.notMem_support_iff] at hp
    rw [hp]; simp

lemma smooth_fact_le (n p : ℕ) (hn : 0 < n) :
    (n.factorization p : ℝ) ≤ 𝒜        (n : ℝ) / 𝒜        2 := by
  have hl2 : 0 < 𝒜        2 := 𝓺            (by norm_num)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  by_cases hp : p.Prime
  · have h1 : p ^ n.factorization p ≤ n := Nat.le_of_dvd hn (Nat.ordProj_dvd n p)
    have h2 : 2 ^ n.factorization p ≤ p ^ n.factorization p := 𝓾                   hp.two_le _
    have h3 : ((2 : ℝ)) ^ n.factorization p ≤ (n : ℝ) := by exact_mod_cast le_trans h2 h1
    have h4 := 𝓥               (by positivity) h3
    rw [𝓓           ] at h4
    rwa [le_div_iff₀ hl2]
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]
    simp only [𝖜            ]
    exact div_nonneg (𝒾               hn1) hl2.le

lemma smooth_H3 :
    ∀ (S : Finset ℕ) (x y : ℕ), 0 < x → 0 < y →
      (∀ p : ℕ, p.Prime → p ∣ x → p ∈ S) → (∀ p : ℕ, p.Prime → p ∣ y → p ∈ S) →
      ∃ b : ℕ → ℤ, 𝒜        (y : ℝ) - 𝒜        (x : ℝ) = ∑ p ∈ S, (b p : ℝ) * 𝒜        p ∧
        ∀ p ∈ S, |(b p : ℝ)| ≤ 𝒜        ((max x y : ℕ) : ℝ) / 𝒜        2 := by
  intro S x y hx hy hSx hSy
  refine ⟨fun p => (y.factorization p : ℤ) - (x.factorization p : ℤ), ?_, ?_⟩
  · rw [smooth_logsum S y hSy, smooth_logsum S x hSx, ← 𝓯                     ]
    apply 𝒩                rfl; intro p _; push_cast; ring
  · intro p _
    have hl2 : 0 < 𝒜        2 := 𝓺            (by norm_num)
    have hx1 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
    have hy1 : (0 : ℝ) < (y : ℝ) := by exact_mod_cast hy
    have hxm : (x : ℝ) ≤ ((max x y : ℕ) : ℝ) := by exact_mod_cast le_max_left x y
    have hym : (y : ℝ) ≤ ((max x y : ℕ) : ℝ) := by exact_mod_cast le_max_right x y
    have a1 := smooth_fact_le x p hx
    have a2 := smooth_fact_le y p hy
    have b1 : 𝒜        (x : ℝ) / 𝒜        2 ≤ 𝒜        ((max x y : ℕ) : ℝ) / 𝒜        2 :=
      div_le_div_of_nonneg_right (𝓥               hx1 hxm) hl2.le
    have b2 : 𝒜        (y : ℝ) / 𝒜        2 ≤ 𝒜        ((max x y : ℕ) : ℝ) / 𝒜        2 :=
      div_le_div_of_nonneg_right (𝓥               hy1 hym) hl2.le
    have c1 : (0 : ℝ) ≤ (x.factorization p : ℝ) := 𝒦               _
    have c2 : (0 : ℝ) ≤ (y.factorization p : ℝ) := 𝒦               _
    simp only [Int.cast_sub, 𝓠               ]
    rw [abs_le]; constructor <;> linarith

end BakerFeldman

theorem OMA.solution : type_of% @Erdos240.erdos_240.variants.tijdeman_finite := by
  open Filter Asymptotics BakerFeldman in
  intro P hP hne hpr
  obtain ⟨hmono, hmem, hstep⟩ := smooth_H2 P hP hne hpr
  obtain ⟨p0, hp0⟩ := hne
  have hp0prime : p0.Prime := hpr hp0
  set S := hP.toFinset with hS
  have hSP : ∀ p, p ∈ S ↔ p ∈ P := fun p => Set.Finite.mem_toFinset hP
  obtain ⟨C, c, hC, hc, hbaker⟩ := baker_feldman_H1 S (fun p hp => hpr ((hSP p).1 hp))
  refine ⟨C, hC, ?_⟩
  have hl2 : 0 < 𝒜        2 := 𝓺            (by norm_num)
  have hlp0 : 0 ≤ 𝒜        (p0 : ℝ) := 𝒾               (by exact_mod_cast hp0prime.one_lt.le)
  set K0 : ℝ := (𝒜        (p0 : ℝ) + 1) / 𝒜        2 + 2 with hK0
  have hK0pos : 0 < K0 := by positivity
  set κ : ℝ := c * K0 ^ (-C) with hκ
  have hκpos : 0 < κ := by positivity
  refine IsBigO.of_bound κ⁻¹ ?_
  have hev : ∀ᶠ i in atTop, 3 ≤ Erdos240.a P i :=
    hmono.tendsto_atTop.eventually (eventually_ge_atTop 3)
  filter_upwards [hev] with i hi
  set x := Erdos240.a P i with hx
  set y := Erdos240.a P (i + 1) with hy
  have hxy : x < y := hmono (𝕛                i)
  have hyx : y ≤ p0 * x := hstep p0 hp0 i
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hypos : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hxyR : (x : ℝ) < y := by exact_mod_cast hxy
  have hmx := hmem i
  have hmy := hmem (i + 1)
  obtain ⟨b, hlog, hb⟩ := smooth_H3 S x y (by omega) (by omega)
    (fun p hp hd => (hSP p).2 (hmx.2 p hp hd)) (fun p hp hd => (hSP p).2 (hmy.2 p hp hd))
  rw [max_eq_right hxy.le] at hb
  have hΛpos : 0 < 𝒜        (y : ℝ) - 𝒜        (x : ℝ) := by
    have := Real.log_lt_log hxpos hxyR
    linarith
  have hlogy : 0 ≤ 𝒜        (y : ℝ) := 𝒾               (by exact_mod_cast (show 1 ≤ y by omega))
  set B : ℝ := 𝒜        (y : ℝ) / 𝒜        2 + 2 with hB
  have hB2 : 2 ≤ B := by
    have : 0 ≤ 𝒜        (y : ℝ) / 𝒜        2 := div_nonneg hlogy hl2.le
    linarith
  have hbB : ∀ p ∈ S, |(b p : ℝ)| ≤ B := by
    intro p hp
    have := hb p hp
    linarith
  have hnz : ∃ p ∈ S, b p ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ p ∈ S, (b p : ℝ) * 𝒜        p = 0 :=
      𝓮                  fun p hp => by rw [hall p hp]; simp
    linarith
  have hbak := hbaker b B hB2 hbB hnz
  rw [← hlog, abs_of_pos hΛpos] at hbak
  have hlogx1 : 1 ≤ 𝒜        (x : ℝ) := by
    rw [𝔮                      hxpos]
    have h3x : (3 : ℝ) ≤ x := by exact_mod_cast hi
    have := 𝕄                 
    linarith
  have hlogyx : 𝒜        (y : ℝ) ≤ 𝒜        (p0 : ℝ) + 𝒜        (x : ℝ) := by
    rw [← 𝕎            (by exact_mod_cast hp0prime.ne_zero) hxpos.ne']
    exact 𝓥               hypos (by exact_mod_cast hyx)
  have hBK : B ≤ K0 * 𝒜        (x : ℝ) := by
    have e1 : 𝒜        (y : ℝ) / 𝒜        2 ≤
        (𝒜        (p0 : ℝ) + 1) / 𝒜        2 * 𝒜        (x : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hl2]
      nlinarith
    rw [hB, hK0]
    nlinarith
  have hBpos : 0 < B := by linarith
  have hpow : (K0 * 𝒜        (x : ℝ)) ^ (-C) ≤ B ^ (-C) :=
    𝕢                           hBpos hBK (by linarith)
  rw [Real.mul_rpow hK0pos.le (by linarith)] at hpow
  have hgap : (x : ℝ) * (𝒜        (y : ℝ) - 𝒜        (x : ℝ)) ≤ (y : ℝ) - x := by
    rw [← Real.log_div hypos.ne' hxpos.ne']
    have := 𝕤                          (div_pos hypos hxpos)
    have e : (x : ℝ) * ((y : ℝ) / x - 1) = y - x := by field_simp
    nlinarith
  have hlx : 0 < 𝒜        (x : ℝ) := by linarith
  have hfx : (x : ℝ) / 𝒜        (x : ℝ) ^ C = (x : ℝ) * 𝒜        (x : ℝ) ^ (-C) := by
    rw [𝕮             hlx.le, div_eq_mul_inv]
  have hrp : 0 < 𝒜        (x : ℝ) ^ (-C) := Real.rpow_pos_of_pos hlx _
  have hcast : (((y - x : ℕ)) : ℝ) = (y : ℝ) - x := by rw [𝔢            hxy.le]
  rw [𝕕               , 𝕕               , hcast, hfx,
    abs_of_pos (mul_pos hxpos hrp), abs_of_pos (by linarith)]
  rw [inv_mul_eq_div, le_div_iff₀ hκpos]
  calc (x : ℝ) * 𝒜        (x : ℝ) ^ (-C) * κ
      = (x : ℝ) * (c * (K0 ^ (-C) * 𝒜        (x : ℝ) ^ (-C))) := by rw [hκ]; ring
    _ ≤ (x : ℝ) * (c * B ^ (-C)) := by gcongr
    _ ≤ (x : ℝ) * (𝒜        (y : ℝ) - 𝒜        (x : ℝ)) := by gcongr
    _ ≤ (y : ℝ) - x := hgap
