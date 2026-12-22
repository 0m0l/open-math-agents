import OMAReductions.R_arxiv_2502_17274_R1
open Complex renaming exp → 𝒪,continuous_ofReal → 𝓊,continuous_exp → 𝓸,exp_add → 𝓹,ofRealCLM → 𝔂,norm_real → 𝔃,norm_exp → 𝔊,ofReal_injective → 𝔘,ofReal_zero → 𝔦,ofReal_one → 𝔨,ofReal_exp → 𝔩,exp_zero → 𝔮,sq_norm → 𝕮,ofReal_sin → 𝕯,ofReal_natCast → 𝕱,ofReal_im → 𝕲,ofReal_cos → 𝕳,normSq_apply → 𝕴,ext → 𝕵,exp_mul_I → 𝕶,coe_algebraMap → 𝕷
open Filter renaming Tendsto → 𝓦
open Filter.Eventually renaming of_forall → 𝓐
open Finset renaming sum_range_succ → 𝒞,range → 𝒦,sum_congr → 𝒳,mem_range → 𝒴,sum_range_zero → 𝒸,sum_range_succ' → 𝒽,univ → 𝓇,mem_univ → 𝓉,mul_sum → 𝓑,mul_prod_erase → 𝓖,mem_image → 𝓙,card_image_of_injective → 𝓫,sum_range_add → 𝓭,sum_eq_single → 𝓮,mem_erase → 𝓷,prod_congr → 𝔈,mem_filter → 𝔉,prod_pos → 𝔑,mem_insert_of_mem → 𝔚,prod_mul_distrib → 𝔛,mem_image_of_mem → 𝔜,sum_sub_distrib → 𝔟,sum_neg_distrib → 𝔡,mem_insert_self → 𝔢,univ_nonempty → 𝔥,induction_on → 𝔧,sum_eq_zero → 𝔪,prod_insert → 𝔫,sum_nonneg → 𝔭,min'_mem → 𝔱,card_fin → 𝔲,min'_le → 𝔵,sum_range_reflect → 𝕺,sum_mul → 𝕻,sum_le_sum → 𝕼,sum_const → 𝕽,subset_univ → 𝕾,prod_sdiff → 𝕿,prod_image → 𝖀,prod_eq_zero_iff → 𝖁,prod_eq_one → 𝖂,prod_empty → 𝖃,prod_const → 𝖄,mem_sdiff → 𝖅,card_range → 𝖆,abs_sum_le_sum_abs → 𝖇
open Finset.Nat renaming sum_antidiagonal_eq_sum_range_succ_mk → 𝓱
open Function renaming Injective → 𝔁
open MeasureTheory renaming volume → 𝓥
open Multiset renaming count_eq_one_of_mem → 𝔍,one_le_count_iff_mem → 𝕪,le_iff_count → 𝕫,eq_of_le_of_card_le → 𝕬,count_eq_zero → 𝕭
open Nat renaming cast_ne_zero → 𝒢,factorial_ne_zero → 𝒥,cast_pos → 𝒰,factorial_pos → 𝒱,factorial → 𝒷,mul_factorial_pred → 𝒾,cast_sub → 𝓀,sub_zero → 𝓋,factorial_succ → 𝓣,sub_self → 𝓪,le_induction → 𝓯,sub_lt → 𝓾,cast_one → 𝓿,cast_nonneg → 𝔀,cast_mul → 𝔎,zero_le → 𝔔,cast_zero → 𝔣,strong_induction_on → 𝔤,factorial_zero → 𝔯,add_sub_cancel → 𝔰,factorial_one → 𝔴,succ_ne_zero → 𝔸,sub_le → 𝕁
open Polynomial renaming C → 𝒩,X → 𝒯,eval_mul → 𝒶,eval_C → 𝒻,coeff_add → 𝒿,eval_X → 𝓁,IsRoot → 𝓂,coeff_C_mul_X_pow → 𝓅,le_natDegree_of_ne_zero → 𝓆,natDegree_le_iff_coeff_eq_zero → 𝓈,continuous → 𝓍,coeff_sub → 𝓓,coeff_one → 𝓔,finsetSum_coeff → 𝓗,eval_add → 𝓘,coeff_C_mul_X → 𝓚,coeff_zero_eq_eval_zero → 𝓛,C_mul → 𝓧,eval_sub → 𝓬,dvd_iff_isRoot → 𝓰,C_add → 𝓴,eval_prod → 𝓺,coeff_mul → 𝓻,eval_pow → 𝓼,eq_C_of_natDegree_eq_zero → 𝓽,coeff_C_of_ne_zero → 𝔄,eval_finsetSum → 𝔐,leadingCoeff → 𝔓,coeff_X_mul → 𝔖,coeff_C_mul → 𝔗,mem_roots → 𝔙,natDegree_sub_le → 𝕂,natDegree_prod → 𝕃,natDegree_mul → 𝕄,natDegree_map_eq_of_injective → 𝕆,natDegree_X_sub_C → 𝕊,natDegree_C → 𝕌,monic_prod_of_monic → 𝕍,monic_X_sub_C → 𝕎,map_sum → 𝕏,map_sub → 𝕐,map_pow → 𝕒,map_ne_zero → 𝕓,map_mul → 𝕔,map_add → 𝕕,map_X → 𝕖,map_C → 𝕗,leadingCoeff_mul → 𝕘,le_rootMultiplicity_iff → 𝕙,isRoot_map_iff → 𝕚,funext → 𝕛,eval_zero → 𝕜,eval_map → 𝕝,eval_eq_sum_range → 𝕞,derivative_sub → 𝕠,derivative_mul → 𝕡,derivative_X → 𝕢,derivative_C → 𝕣,count_roots → 𝕤,coeff_zero → 𝕥,card_roots' → 𝕦,X_sub_C_ne_zero → 𝕧,C_0 → 𝕨
open Real renaming exp → 𝒜,sin → 𝒬,cos → 𝒲,exp_nat_mul → 𝒵,sin_pos_of_pos_of_lt_pi → 𝒹,exp_pos → 𝓃,add_one_le_exp → 𝓌,exp_le_exp → 𝓎,pi_pos → 𝓏,continuous_sin → 𝓒,hasDerivAt_sin → 𝓜,continuous_exp → 𝓠,sqrt → 𝓢,dist_eq → 𝓨,sin_sq_add_cos_sq → 𝓩,continuous_cos → 𝓲,exp_add → 𝓳,exp_one_lt_d9 → 𝔅,exp_one_gt_d9 → 𝔇,pi_lt_d4 → 𝔞,hasDerivAt_cos → 𝔬,norm_eq_abs → 𝔳,sin_pi_sub → 𝔶,cos_pi_sub → 𝔷,pi_gt_d4 → 𝔹,cos_zero → 𝔾,exp_neg → 𝕀,sum_le_exp_of_nonneg → 𝖈,sqrt_pos → 𝖉,sqrt_lt' → 𝖊,sin_zero → 𝖋,sin_pi_div_two → 𝖌,sin_pi_div_four → 𝖍,sin_le → 𝖎,one_le_exp → 𝖏,norm_of_nonneg → 𝖐,exp_zero → 𝖑,cos_pos_of_mem_Ioo → 𝖒,cos_pi_div_four → 𝖓,cos_nonpos_of_pi_div_two_le_of_le → 𝖔,cos_nonneg_of_mem_Icc → 𝖕
open Set renaming right_mem_Icc → 𝔏,left_mem_Icc → 𝔒,uIcc → 𝕩


-- Step arxiv-2502.17274.R1.H1: hypothesis H1 of reduction arxiv-2502.17274.R1
-- Credit: @YevhenDiachenko0 for this wrapper. The mathematics is the merged proof file
-- proofs/arxiv-2502.17274.lean of this repository (submitted by @Vaskrokodile per the site receipt log),
-- reused unchanged below except that its final theorem is renamed to OMA.reusedParent.
-- This step follows from that theorem: H1 (every root is real) is the first part of the first conjunct of the proved main statement.

open scoped BigOperators

namespace Arxiv250217274

noncomputable def scaledPowerR (k : ℕ) (a : ℝ) : Polynomial ℝ :=
  𝒩            (a ^ k / (k.factorial : ℝ)) * 𝒯            ^ k

noncomputable def fPoly (n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ 𝒦            (n + 1), scaledPowerR (n - j) ((j : ℝ) + 1)

noncomputable def negUnitPolyR (n : ℕ) : Polynomial ℝ :=
  fPoly n + fPoly (n - 1) - scaledPowerR n (-1)

lemma map_scaledPowerR (k : ℕ) (a : ℝ) :
    (scaledPowerR k a).map (algebraMap ℝ ℂ) =
      OMA.S_arxiv_2502_17274.scaledPower k (a : ℂ) := by
  simp only [scaledPowerR, OMA.S_arxiv_2502_17274.scaledPower, 𝕔                 ,
    𝕗               , 𝕒                 , 𝕖               , 𝕷                     ]
  congr 2
  push_cast
  rfl

lemma map_fPoly (n : ℕ) :
    (fPoly n).map (algebraMap ℝ ℂ) =
      ∑ j ∈ 𝒦            (n + 1),
        OMA.S_arxiv_2502_17274.scaledPower (n - j) ((j : ℂ) + 1) := by
  simp only [fPoly, 𝕏                 ]
  refine 𝒳                rfl fun j _ => ?_
  simpa using map_scaledPowerR (n - j) ((j : ℝ) + 1)

lemma map_negUnitPolyR {n : ℕ} (hn : 1 ≤ n) :
    (negUnitPolyR n).map (algebraMap ℝ ℂ) =
      OMA.S_arxiv_2502_17274.negativeUnitPolynomial n := by
  simp only [negUnitPolyR, OMA.S_arxiv_2502_17274.negativeUnitPolynomial,
    𝕐                 , 𝕕                 , map_fPoly]
  have hsub : (scaledPowerR n (-1)).map (algebraMap ℝ ℂ) =
      OMA.S_arxiv_2502_17274.scaledPower n (-1) := by
    simpa using map_scaledPowerR n (-1)
  rw [hsub]
  have hrange : n - 1 + 1 = n := by omega
  rw [hrange]

lemma coeff_scaledPowerR (k : ℕ) (a : ℝ) (m : ℕ) :
    (scaledPowerR k a).coeff m = if m = k then a ^ k / (k.factorial : ℝ) else 0 := by
  simp [scaledPowerR]

lemma coeff_fPoly (n k : ℕ) :
    (fPoly n).coeff k =
      if k ≤ n then ((n - k : ℕ) + 1 : ℝ) ^ k / (k.factorial : ℝ) else 0 := by
  simp only [fPoly, 𝓗                         , coeff_scaledPowerR]
  by_cases hk : k ≤ n
  · rw [if_pos hk]
    rw [𝓮                    (n - k)]
    · have hsub : n - (n - k) = k := Nat.sub_sub_self hk
      simp [hsub]
    · intro j hj hne
      rw [𝒴               ] at hj
      have : ¬ (k = n - j) := by omega
      simp [this]
    · intro hmem
      rw [𝒴               ] at hmem
      omega
  · rw [if_neg hk]
    refine 𝔪                  fun j hj => ?_
    rw [𝒴               ] at hj
    have : ¬ (k = n - j) := by omega
    simp [this]

lemma eval_zero_fPoly (n : ℕ) : (fPoly n).eval 0 = 1 := by
  rw [← 𝓛                                 , coeff_fPoly]
  simp

lemma eval_zero_negUnitPolyR {n : ℕ} (hn : 1 ≤ n) :
    (negUnitPolyR n).eval 0 = 2 := by
  simp only [negUnitPolyR, 𝓬                  , 𝓘                  , eval_zero_fPoly]
  have hz : (scaledPowerR n (-1)).eval 0 = 0 := by
    simp only [scaledPowerR, 𝒶                  , 𝒻                , 𝓼                  ,
      𝓁                ]
    have hn0 : n ≠ 0 := by omega
    simp [zero_pow hn0]
  rw [hz]
  norm_num

lemma coeff_negUnitPolyR_eq_zero_of_gt {n k : ℕ} (hk : n < k) :
    (negUnitPolyR n).coeff k = 0 := by
  simp only [negUnitPolyR, 𝓓                   , 𝒿                   , coeff_fPoly,
    coeff_scaledPowerR]
  have h1 : ¬ k ≤ n := by omega
  have h2 : ¬ k ≤ n - 1 := by omega
  have h3 : ¬ k = n := by omega
  simp [h1, h2, h3]

lemma coeff_negUnitPolyR_self (n : ℕ) (hn : 1 ≤ n) :
    (negUnitPolyR n).coeff n = (1 - (-1 : ℝ) ^ n) / (n.factorial : ℝ) := by
  simp only [negUnitPolyR, 𝓓                   , 𝒿                   , coeff_fPoly,
    coeff_scaledPowerR]
  have h2 : ¬ n ≤ n - 1 := by omega
  simp [h2]
  ring

lemma coeff_negUnitPolyR_pred {n : ℕ} (hn : 2 ≤ n) :
    (negUnitPolyR n).coeff (n - 1) =
      ((2 : ℝ) ^ (n - 1) + 1) / ((n - 1).factorial : ℝ) := by
  simp only [negUnitPolyR, 𝓓                   , 𝒿                   , coeff_fPoly,
    coeff_scaledPowerR]
  have h1 : n - 1 ≤ n := by omega
  have h2 : n - 1 ≤ n - 1 := le_rfl
  have h3 : ¬ (n - 1 = n) := by omega
  rw [if_pos h1, if_pos h2, if_neg h3]
  have hsub1 : n - (n - 1) = 1 := by omega
  have hsub2 : n - 1 - (n - 1) = 0 := 𝓪            _
  rw [hsub1, hsub2]
  norm_num
  ring

lemma natDegree_negUnitPolyR_odd {n : ℕ} (hn : Odd n) :
    (negUnitPolyR n).natDegree = n := by
  have hn1 : 1 ≤ n := by
    rcases hn with ⟨k, rfl⟩
    omega
  refine le_antisymm ?_ (𝓆                                  ?_)
  · exact 𝓈.mpr                                         fun k hk =>
      coeff_negUnitPolyR_eq_zero_of_gt hk
  · rw [coeff_negUnitPolyR_self n hn1, hn.neg_one_pow]
    have hfac : (n.factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     n)
    positivity

lemma natDegree_negUnitPolyR_even {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    (negUnitPolyR n).natDegree = n - 1 := by
  refine le_antisymm ?_ (𝓆                                  ?_)
  · refine 𝓈.mpr                                         fun k hk => ?_
    by_cases hkn : k = n
    · subst hkn
      rw [coeff_negUnitPolyR_self k (by omega), he.neg_one_pow]
      simp
    · exact coeff_negUnitPolyR_eq_zero_of_gt (by omega)
  · rw [coeff_negUnitPolyR_pred hn]
    have hfac : ((n - 1).factorial : ℝ) ≠ 0 :=
      𝒢.mpr                (𝒥                     (n - 1))
    positivity

lemma negUnitPolyR_ne_zero {n : ℕ} (hn : 1 ≤ n) : negUnitPolyR n ≠ 0 := by
  intro h
  have := eval_zero_negUnitPolyR hn
  rw [h, 𝕜                   ] at this
  norm_num at this

lemma second_conjunct :
    ∀ N : ℕ, ∃ r : ℝ, 0 < r ∧
      ∀ n : ℕ, 1 ≤ n → n < N → ∀ x : ℝ, -r < x → x ≤ 0 →
        ¬ (OMA.S_arxiv_2502_17274.negativeUnitPolynomial n).IsRoot (x : ℂ) := by
  intro N
  induction N with
  | zero =>
    refine ⟨1, one_pos, fun n _ hn => by omega⟩
  | succ N ih =>
    rcases ih with ⟨r₁, hr₁, hprev⟩
    by_cases hN0 : N = 0
    · subst hN0
      refine ⟨1, one_pos, fun n hn1 hn => by omega⟩
    · have hN1 : 1 ≤ N := by omega
      have heval0 : (OMA.S_arxiv_2502_17274.negativeUnitPolynomial N).eval (0 : ℂ) = 2 := by
        rw [← map_negUnitPolyR hN1, 𝕝                  , Polynomial.eval₂_at_zero,
          𝓛                                 , eval_zero_negUnitPolyR hN1]
        norm_num
      have hcont : Continuous fun x : ℝ =>
          (OMA.S_arxiv_2502_17274.negativeUnitPolynomial N).eval (x : ℂ) :=
        (𝓍                     _).comp 𝓊                        
      have hne : (OMA.S_arxiv_2502_17274.negativeUnitPolynomial N).eval ((0 : ℝ) : ℂ) ≠ 0 := by
        rw [𝔦                  , heval0]
        norm_num
      have hev : ∀ᶠ x : ℝ in nhds (0 : ℝ),
          (OMA.S_arxiv_2502_17274.negativeUnitPolynomial N).eval (x : ℂ) ≠ 0 :=
        hcont.continuousAt.eventually_ne hne
      rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
      refine ⟨min r₁ δ, lt_min hr₁ hδ, fun n hn1 hnN x hrx hx0 hroot => ?_⟩
      by_cases hn_lt : n < N
      · exact hprev n hn1 hn_lt x (lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hrx) hx0 hroot
      · have hn_eq : n = N := by omega
        subst hn_eq
        have hdist : dist x (0 : ℝ) < δ := by
          rw [𝓨           , sub_zero, abs_of_nonpos hx0]
          have : -δ < x := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) hrx
          linarith
        exact hball hdist hroot

lemma all_complex_roots_neg_real_simple {p : Polynomial ℝ} (hp : p ≠ 0)
    (r : Fin p.natDegree → ℝ)
    (hr_inj : 𝔁                  r)
    (hr_neg : ∀ i, r i < 0)
    (hr_root : ∀ i, p.IsRoot (r i)) :
    ∀ z : ℂ, (p.map (algebraMap ℝ ℂ)).IsRoot z →
      z.im = 0 ∧ z.re < 0 ∧ (p.map (algebraMap ℝ ℂ)).derivative.eval z ≠ 0 := by
  let q := p.map (algebraMap ℝ ℂ)
  have hq0 : q ≠ 0 := 𝕓                      hp
  have hqdeg : q.natDegree = p.natDegree :=
    𝕆                                        𝔘                        p
  let S : Finset ℂ := 𝓇.image           (fun i => (r i : ℂ))
  have hinjC : 𝔁                  (fun i => (r i : ℂ)) :=
    𝔘.comp                        hr_inj
  have hScard : S.card = p.natDegree := by
    rw [𝓫                              _ hinjC, 𝔲              ]
  have hS_le : S.val ≤ q.roots := by
    rw [𝕫                    ]
    intro c
    by_cases hc : c ∈ S
    · rw [𝔍                            S.nodup hc]
      rcases 𝓙.mp                hc with ⟨i, _, rfl⟩
      have hqr : q.IsRoot (r i : ℂ) := by
        simpa [q] using (𝕚                         (algebraMap ℝ ℂ).injective).mpr (hr_root i)
      exact 𝕪.mpr                             ((𝔙                    hq0).mpr hqr)
    · have hc0 : S.val.count c = 0 := 𝕭.mpr                      hc
      rw [hc0]
      exact 𝔔           _
  have hcard_le : q.roots.card ≤ S.val.card := by
    have h1 := 𝕦                      q
    have h2 : S.val.card = S.card := rfl
    omega
  have hroots_eq : q.roots = S.val :=
    (𝕬                            hS_le hcard_le).symm
  intro z hz
  have hz_mem : z ∈ q.roots := (𝔙                    hq0).mpr hz
  rw [hroots_eq] at hz_mem
  have hzS : z ∈ S := hz_mem
  rcases 𝓙.mp                hzS with ⟨i, _, rfl⟩
  refine ⟨𝕲                 _, hr_neg i, ?_⟩
  have hmult : q.rootMultiplicity (r i : ℂ) = 1 := by
    rw [← 𝕤                     , hroots_eq]
    exact 𝔍                            S.nodup hzS
  have hdvd : 𝒯            - 𝒩            (r i : ℂ) ∣ q :=
    𝓰.mpr                         hz
  rcases hdvd with ⟨g, hg⟩
  have hg_nroot : ¬ g.IsRoot (r i : ℂ) := by
    intro hgr
    have hdvd2 : (𝒯            - 𝒩            (r i : ℂ)) ^ 2 ∣ q := by
      rcases 𝓰.mpr                         hgr with ⟨h, hh⟩
      refine ⟨h, ?_⟩
      rw [hg, hh]
      ring
    have hle : 2 ≤ q.rootMultiplicity (r i : ℂ) :=
      (𝕙                                  hq0).mpr hdvd2
    omega
  have hderiv : q.derivative = g + (𝒯            - 𝒩            (r i : ℂ)) * g.derivative := by
    rw [hg, 𝕡                        , 𝕠                        , 𝕢                      ,
      𝕣                      , sub_zero, one_mul]
  rw [hderiv, 𝓘                  , 𝒶                  , 𝓬                  , 𝓁                ,
    𝒻                , sub_self, zero_mul, add_zero]
  exact hg_nroot

lemma negUnitPolyR_one_eq :
    negUnitPolyR 1 = 𝒩            2 * 𝒯            + 𝒩            2 := by
  ext k
  rcases k with _ | _ | k
  · simp [negUnitPolyR, coeff_fPoly, coeff_scaledPowerR]; norm_num
  · simp [negUnitPolyR, coeff_fPoly, coeff_scaledPowerR]; norm_num
  · have hk : 1 < k + 2 := by omega
    rw [coeff_negUnitPolyR_eq_zero_of_gt hk]
    simp

lemma negUnitPolyR_two_eq :
    negUnitPolyR 2 = 𝒩            3 * 𝒯            + 𝒩            2 := by
  ext k
  rcases k with _ | _ | _ | k
  · simp [negUnitPolyR, coeff_fPoly, coeff_scaledPowerR]; norm_num
  · simp [negUnitPolyR, coeff_fPoly, coeff_scaledPowerR]; norm_num
  · simp [negUnitPolyR, coeff_fPoly, coeff_scaledPowerR]
  · have hk : 2 < k + 3 := by omega
    rw [coeff_negUnitPolyR_eq_zero_of_gt hk]
    simp

lemma first_conjunct_one :
    ∀ z : ℂ, (OMA.S_arxiv_2502_17274.negativeUnitPolynomial 1).IsRoot z →
      z.im = 0 ∧ z.re < 0 ∧
        (OMA.S_arxiv_2502_17274.negativeUnitPolynomial 1).derivative.eval z ≠ 0 := by
  rw [← map_negUnitPolyR (le_refl 1)]
  have hdeg : (negUnitPolyR 1).natDegree = 1 :=
    natDegree_negUnitPolyR_odd (by decide : Odd 1)
  have : Subsingleton (Fin (negUnitPolyR 1).natDegree) := by
    rw [hdeg]; infer_instance
  let r : Fin (negUnitPolyR 1).natDegree → ℝ := fun _ => -1
  refine all_complex_roots_neg_real_simple (negUnitPolyR_ne_zero (le_refl 1)) r
    (fun i j _ => Subsingleton.elim i j) (fun _ => by norm_num) ?_
  intro i
  rw [𝓂                , negUnitPolyR_one_eq]
  simp [r]

lemma first_conjunct_two :
    ∀ z : ℂ, (OMA.S_arxiv_2502_17274.negativeUnitPolynomial 2).IsRoot z →
      z.im = 0 ∧ z.re < 0 ∧
        (OMA.S_arxiv_2502_17274.negativeUnitPolynomial 2).derivative.eval z ≠ 0 := by
  rw [← map_negUnitPolyR (by decide : 1 ≤ 2)]
  have hdeg : (negUnitPolyR 2).natDegree = 1 :=
    natDegree_negUnitPolyR_even (le_refl 2) (by decide : Even 2)
  have : Subsingleton (Fin (negUnitPolyR 2).natDegree) := by
    rw [hdeg]; infer_instance
  let r : Fin (negUnitPolyR 2).natDegree → ℝ := fun _ => -(2 / 3 : ℝ)
  refine all_complex_roots_neg_real_simple (negUnitPolyR_ne_zero (by decide : 1 ≤ 2)) r
    (fun i j _ => Subsingleton.elim i j) (fun _ => by norm_num) ?_
  intro i
  rw [𝓂                , negUnitPolyR_two_eq]
  simp [r]
  norm_num

noncomputable def pTilde (n : ℕ) (s : ℝ) : Polynomial ℝ :=
  ∑ j ∈ 𝒦            (n + 1),
    𝒩            ((n.factorial : ℝ) / ((n - j).factorial : ℝ) * (s + j) ^ (n - j)) *
      𝒯            ^ j

noncomputable def pPoly (n : ℕ) : Polynomial ℝ := pTilde n 1

noncomputable def SPoly (n : ℕ) : Polynomial ℝ :=
  pPoly n + 𝒩            (n : ℝ) * 𝒯            * pPoly (n - 1)

lemma eval_pTilde (n : ℕ) (s y : ℝ) :
    (pTilde n s).eval y =
      ∑ j ∈ 𝒦            (n + 1),
        (n.factorial : ℝ) / ((n - j).factorial : ℝ) * (s + j) ^ (n - j) * y ^ j := by
  simp only [pTilde, 𝔐                        , 𝒶                  , 𝒻                ,
    𝓼                  , 𝓁                ]

lemma eval_pPoly_inv (n : ℕ) {y : ℝ} (hy : y ≠ 0) :
    (pPoly n).eval y = (n.factorial : ℝ) * y ^ n * (fPoly n).eval y⁻¹ := by
  rw [pPoly, eval_pTilde]
  simp only [fPoly, 𝔐                        , scaledPowerR, 𝒶                  ,
    𝒻                , 𝓼                  , 𝓁                ]
  rw [𝓑             ]
  refine 𝒳                rfl fun j hj => ?_
  rw [𝒴               ] at hj
  have hjn : j ≤ n := by omega
  have hpow : y ^ n * (y⁻¹) ^ (n - j) = y ^ j := by
    rw [inv_pow]
    have hsplit : y ^ n = y ^ j * y ^ (n - j) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsplit]
    have hynj : y ^ (n - j) ≠ 0 := pow_ne_zero _ hy
    field_simp [hynj]
  have hadd : (1 : ℝ) + (j : ℝ) = ((j : ℝ) + 1) := add_comm _ _
  rw [hadd]
  calc
    (n.factorial : ℝ) / ((n - j).factorial : ℝ) * ((j : ℝ) + 1) ^ (n - j) * y ^ j
      = (n.factorial : ℝ) * (y ^ n * (y⁻¹) ^ (n - j)) *
          (((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ)) := by
          rw [hpow]; ring
    _ = (n.factorial : ℝ) * y ^ n *
          (((j : ℝ) + 1) ^ (n - j) / ((n - j).factorial : ℝ) * (y⁻¹) ^ (n - j)) := by ring

lemma eval_SPoly_sub_eq {n : ℕ} (hn : 1 ≤ n) {y : ℝ} (hy : y ≠ 0) :
    (SPoly n).eval y - (-1 : ℝ) ^ n =
      (n.factorial : ℝ) * y ^ n * (negUnitPolyR n).eval y⁻¹ := by
  simp only [SPoly, negUnitPolyR, 𝓬                  , 𝓘                  , 𝒶                  ,
    𝒻                , 𝓁                ]
  rw [eval_pPoly_inv n hy, eval_pPoly_inv (n - 1) hy]
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (𝒾                      (by omega : n ≠ 0)).symm
  have hpow : y ^ n = y * y ^ (n - 1) := by
    have : n = 1 + (n - 1) := by omega
    conv_lhs => rw [this, pow_add, pow_one]
  have hsc : (scaledPowerR n (-1)).eval y⁻¹ = (-1 : ℝ) ^ n / (n.factorial : ℝ) * (y⁻¹) ^ n := by
    simp [scaledPowerR]
  rw [hsc]
  have hfac0 : (n.factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     n)
  have hyn0 : y ^ n ≠ 0 := pow_ne_zero n hy
  calc
    (n.factorial : ℝ) * y ^ n * (fPoly n).eval y⁻¹ +
        (n : ℝ) * y * (((n - 1).factorial : ℝ) * y ^ (n - 1) * (fPoly (n - 1)).eval y⁻¹) -
        (-1 : ℝ) ^ n
      = (n.factorial : ℝ) * y ^ n * (fPoly n).eval y⁻¹ +
          (n.factorial : ℝ) * y ^ n * (fPoly (n - 1)).eval y⁻¹ -
          (n.factorial : ℝ) * y ^ n * ((-1 : ℝ) ^ n / (n.factorial : ℝ) * (y⁻¹) ^ n) := by
        congr 1
        · congr 1
          rw [hfac, hpow]
          ring
        · rw [inv_pow]
          field_simp [hfac0, hyn0]
    _ = (n.factorial : ℝ) * y ^ n *
          ((fPoly n).eval y⁻¹ + (fPoly (n - 1)).eval y⁻¹ -
            (-1 : ℝ) ^ n / (n.factorial : ℝ) * (y⁻¹) ^ n) := by ring

lemma eval_pTilde_zero_y (n : ℕ) (s : ℝ) : (pTilde n s).eval 0 = s ^ n := by
  rw [eval_pTilde, 𝓮                    0]
  · have hfac : (n.factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     n)
    simp [div_self hfac]
  · intro j _ hj0
    simp [zero_pow hj0]
  · intro hmem
    simp at hmem

lemma pTilde_zero_s {n : ℕ} (hn : 1 ≤ n) :
    pTilde n 0 = 𝒩            (n : ℝ) * 𝒯            * pPoly (n - 1) := by
  simp only [pTilde, pPoly]
  have hn0 : n ≠ 0 := by omega
  conv_lhs => rw [𝒽                     ]
  simp only [𝓋           , zero_add, 𝔣            , zero_pow hn0, mul_zero,
    𝕨             , zero_mul, add_zero]
  have hr : (n - 1) + 1 = n := by omega
  conv_rhs => rw [hr]
  rw [𝓑             ]
  refine 𝒳                rfl fun j hj => ?_
  rw [𝒴               ] at hj
  have hsub1 : n - (j + 1) = (n - 1) - j := by omega
  rw [hsub1]
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (𝒾                      hn0).symm
  have hpow : (𝒯            : Polynomial ℝ) ^ (j + 1) =
      (𝒯            : Polynomial ℝ) * (𝒯            : Polynomial ℝ) ^ j := by
    rw [pow_succ']
  have hadd : ((j + 1 : ℕ) : ℝ) = 1 + (j : ℝ) := by
    push_cast
    ring
  rw [hfac, hpow, hadd]
  have hcoef : (n : ℝ) * ((n - 1).factorial : ℝ) / ((n - 1 - j).factorial : ℝ) *
      (1 + (j : ℝ)) ^ (n - 1 - j) =
    (n : ℝ) * (((n - 1).factorial : ℝ) / ((n - 1 - j).factorial : ℝ) *
      (1 + (j : ℝ)) ^ (n - 1 - j)) := by ring
  rw [hcoef, 𝓧               ]
  ring

lemma hasDerivAt_eval_pTilde_s {n : ℕ} (hn : 1 ≤ n) (y s : ℝ) :
    HasDerivAt (fun t => (pTilde n t).eval y) ((n : ℝ) * (pTilde (n - 1) s).eval y) s := by
  have hfun : (fun t => (pTilde n t).eval y) = fun t =>
      ∑ j ∈ 𝒦            (n + 1),
        (n.factorial : ℝ) / ((n - j).factorial : ℝ) * (t + j) ^ (n - j) * y ^ j := by
    ext t
    exact eval_pTilde n t y
  rw [hfun]
  have hsum : HasDerivAt
      (fun t => ∑ j ∈ 𝒦            (n + 1),
        (n.factorial : ℝ) / ((n - j).factorial : ℝ) * (t + j) ^ (n - j) * y ^ j)
      (∑ j ∈ 𝒦            (n + 1),
        if j = n then 0 else
          (n : ℝ) * (((n - 1).factorial : ℝ) / (((n - 1) - j).factorial : ℝ) *
            (s + j) ^ ((n - 1) - j) * y ^ j)) s := by
    refine HasDerivAt.fun_sum fun j hj => ?_
    rw [𝒴               ] at hj
    by_cases hjn : j = n
    · subst hjn
      simp only [𝓪           , pow_zero, mul_one]
      exact hasDerivAt_const s _
    · rw [if_neg hjn]
      have hjn_lt : j < n := by omega
      have hlin : HasDerivAt (fun t : ℝ => t + (j : ℝ)) 1 s :=
        (hasDerivAt_id s).add_const (j : ℝ)
      have hpow0 := hlin.fun_pow (n - j)
      rw [mul_one] at hpow0
      have hconst := (hpow0.const_mul ((n.factorial : ℝ) / ((n - j).factorial : ℝ))).mul_const (y ^ j)
      have hfac1 : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
        exact_mod_cast (𝒾                      (by omega : n ≠ 0)).symm
      have hfac2 : ((n - j).factorial : ℝ) =
          ((n - j : ℕ) : ℝ) * (((n - 1) - j).factorial : ℝ) := by
        have hsub : n - j - 1 = (n - 1) - j := by omega
        rw [← hsub]
        exact_mod_cast (𝒾                      (by omega : n - j ≠ 0)).symm
      have hnj0 : ((n - j : ℕ) : ℝ) ≠ 0 := 𝒢.mpr                (by omega)
      have hsub : n - j - 1 = (n - 1) - j := by omega
      have heq : (n.factorial : ℝ) / ((n - j).factorial : ℝ) *
            (((n - j : ℕ) : ℝ) * (s + (j : ℝ)) ^ (n - j - 1)) * y ^ j =
          (n : ℝ) * (((n - 1).factorial : ℝ) / (((n - 1) - j).factorial : ℝ) *
            (s + (j : ℝ)) ^ ((n - 1) - j) * y ^ j) := by
        rw [hsub, hfac1, hfac2]
        field_simp [hnj0]
      rwa [heq] at hconst
  convert hsum using 1
  rw [𝒞                    , if_pos rfl, add_zero]
  have hcongr : ∑ j ∈ 𝒦            n,
      (if j = n then (0 : ℝ) else
        (n : ℝ) * (((n - 1).factorial : ℝ) / (((n - 1) - j).factorial : ℝ) *
          (s + j) ^ ((n - 1) - j) * y ^ j)) =
      ∑ j ∈ 𝒦            n,
        (n : ℝ) * (((n - 1).factorial : ℝ) / (((n - 1) - j).factorial : ℝ) *
          (s + j) ^ ((n - 1) - j) * y ^ j) := by
    refine 𝒳                rfl fun j hj => ?_
    rw [𝒴               ] at hj
    rw [if_neg (by omega)]
  rw [hcongr, ← 𝓑             , eval_pTilde]
  have hr : (n - 1) + 1 = n := by omega
  rw [hr]

lemma coeff_pTilde_eq_zero_of_gt {n k : ℕ} (s : ℝ) (hk : n < k) :
    (pTilde n s).coeff k = 0 := by
  simp only [pTilde, 𝓗                         , 𝓅                           ]
  refine 𝔪                  fun j hj => ?_
  rw [𝒴               ] at hj
  have : k ≠ j := by omega
  simp [this]

lemma coeff_pTilde_self (n : ℕ) (s : ℝ) :
    (pTilde n s).coeff n = (n.factorial : ℝ) := by
  simp only [pTilde, 𝓗                         , 𝓅                           ]
  rw [𝓮                    n]
  · simp
  · intro j hj hne
    simp [hne.symm]
  · intro hmem
    simp at hmem

lemma natDegree_pTilde (n : ℕ) (s : ℝ) : (pTilde n s).natDegree = n := by
  refine le_antisymm ?_ (𝓆                                  ?_)
  · exact 𝓈.mpr                                         fun k hk =>
      coeff_pTilde_eq_zero_of_gt s hk
  · rw [coeff_pTilde_self]
    exact 𝒢.mpr                (𝒥                     n)

lemma coeff_SPoly_eq_zero_of_gt {n k : ℕ} (hn : 1 ≤ n) (hk : n < k) :
    (SPoly n).coeff k = 0 := by
  simp only [SPoly, 𝒿                   , pPoly]
  rw [coeff_pTilde_eq_zero_of_gt 1 hk]
  have hmul : (𝒩            (n : ℝ) * 𝒯            * pTilde (n - 1) 1).coeff k = 0 := by
    rw [mul_assoc, 𝔗                     ]
    rcases k with _ | k
    · omega
    · rw [𝔖                     ]
      rw [coeff_pTilde_eq_zero_of_gt 1 (by omega)]
      simp
  rw [hmul, add_zero]

lemma coeff_SPoly_self {n : ℕ} (hn : 1 ≤ n) :
    (SPoly n).coeff n = 2 * (n.factorial : ℝ) := by
  simp only [SPoly, 𝒿                   , pPoly, coeff_pTilde_self]
  rw [mul_assoc, 𝔗                     ]
  have hsplit : n = (n - 1) + 1 := by omega
  have hcoeff : (𝒯            * pTilde (n - 1) 1).coeff n = (pTilde (n - 1) 1).coeff (n - 1) := by
    conv_lhs => rw [hsplit]
    exact 𝔖                      _ _
  rw [hcoeff, coeff_pTilde_self]
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (𝒾                      (by omega : n ≠ 0)).symm
  rw [hfac]
  ring

lemma natDegree_SPoly {n : ℕ} (hn : 1 ≤ n) : (SPoly n).natDegree = n := by
  refine le_antisymm ?_ (𝓆                                  ?_)
  · exact 𝓈.mpr                                         fun k hk =>
      coeff_SPoly_eq_zero_of_gt hn hk
  · rw [coeff_SPoly_self hn]
    have hfac : (n.factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     n)
    positivity

lemma pos_neg_one_pow_eval_of_le {p : Polynomial ℝ} {n : ℕ} (hdeg : p.natDegree = n)
    (hlead : 0 < p.coeff n) :
    ∃ M < 0, ∀ y ≤ M, 0 < (-1 : ℝ) ^ n * p.eval y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨-1, by norm_num, fun y _ => ?_⟩
    have hp : p = 𝒩            (p.coeff 0) := 𝓽                                    hdeg
    rw [hp, 𝒻                ]
    simpa using hlead
  · let B : ℝ := ∑ k ∈ 𝒦            n, |p.coeff k|
    have hB : 0 ≤ B := 𝔭                 fun _ _ => abs_nonneg _
    have hM : -(1 + B / p.coeff n) < 0 := by
      have : 0 < 1 + B / p.coeff n := by positivity
      linarith
    refine ⟨-(1 + B / p.coeff n), hM, fun y hy => ?_⟩
    have hy_neg : 1 + B / p.coeff n ≤ -y := by linarith
    have hmy_pos : 0 < -y := by
      have : 0 ≤ B / p.coeff n := div_nonneg hB hlead.le
      linarith
    have hmy_ge1 : 1 ≤ -y := by
      have : 0 ≤ B / p.coeff n := div_nonneg hB hlead.le
      linarith
    have heval : p.eval y = p.coeff n * y ^ n + ∑ k ∈ 𝒦            n, p.coeff k * y ^ k := by
      rw [𝕞                           , hdeg, 𝒞                    , add_comm]
    rw [heval, mul_add]
    have hlead_term : (-1 : ℝ) ^ n * (p.coeff n * y ^ n) = p.coeff n * (-y) ^ n := by
      calc
        (-1 : ℝ) ^ n * (p.coeff n * y ^ n) = p.coeff n * ((-1 : ℝ) * y) ^ n := by
          rw [mul_pow]; ring
        _ = p.coeff n * (-y) ^ n := by ring_nf
    rw [hlead_term]
    have htail_bound : |(-1 : ℝ) ^ n * ∑ k ∈ 𝒦            n, p.coeff k * y ^ k| ≤
        B * (-y) ^ (n - 1) := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      calc
        |∑ k ∈ 𝒦            n, p.coeff k * y ^ k|
          ≤ ∑ k ∈ 𝒦            n, |p.coeff k * y ^ k| := 𝖇                         _ _
        _ = ∑ k ∈ 𝒦            n, |p.coeff k| * (-y) ^ k := by
          refine 𝒳                rfl fun k _ => ?_
          rw [abs_mul, abs_pow, ← abs_neg y, abs_of_pos hmy_pos]
        _ ≤ ∑ k ∈ 𝒦            n, |p.coeff k| * (-y) ^ (n - 1) := by
          refine 𝕼                 fun k hk => ?_
          rw [𝒴               ] at hk
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hmy_ge1 (by omega)) (abs_nonneg _)
        _ = B * (-y) ^ (n - 1) := by rw [← 𝕻             ]
    have hlt : B * (-y) ^ (n - 1) < p.coeff n * (-y) ^ n := by
      have h1 : B < p.coeff n * (-y) := by
        calc
          B < p.coeff n * 1 + B := by linarith
          _ = p.coeff n * (1 + B / p.coeff n) := by field_simp [hlead.ne']
          _ ≤ p.coeff n * (-y) := mul_le_mul_of_nonneg_left hy_neg hlead.le
      have hpow_pos : 0 < (-y) ^ (n - 1) := pow_pos hmy_pos _
      have hsplit : (-y) ^ n = (-y) * (-y) ^ (n - 1) := by
        have : n = 1 + (n - 1) := by omega
        conv_lhs => rw [this, pow_add, pow_one]
      rw [hsplit]
      calc
        B * (-y) ^ (n - 1) < (p.coeff n * (-y)) * (-y) ^ (n - 1) :=
          mul_lt_mul_of_pos_right h1 hpow_pos
        _ = p.coeff n * ((-y) * (-y) ^ (n - 1)) := by ring
    have hab := (abs_le.mp htail_bound).1
    linarith

lemma prod_X_sub_C_dvd_of_roots {p : Polynomial ℝ} (S : Finset ℝ)
    (hS : ∀ a ∈ S, p.IsRoot a) :
    (∏ a ∈ S, (𝒯            - 𝒩            a)) ∣ p := by
  classical
  induction S using 𝔧                   generalizing p with
  | empty => simp
  | @insert a S ha ih =>
    have ha_root : p.IsRoot a := hS a (𝔢                      a S)
    rcases 𝓰.mpr                         ha_root with ⟨g, hg⟩
    have hg_roots : ∀ b ∈ S, g.IsRoot b := by
      intro b hb
      have hb_root : p.IsRoot b := hS b (𝔚                        hb)
      rw [𝓂                , hg, 𝒶                  , 𝓬                  ,
        𝓁                , 𝒻                ] at hb_root
      have hba : b - a ≠ 0 := sub_ne_zero.mpr (fun h => ha (h ▸ hb))
      exact (mul_eq_zero.mp hb_root).resolve_left hba
    rcases ih hg_roots with ⟨h, hh⟩
    refine ⟨h, ?_⟩
    rw [𝔫                  ha, hg, hh]
    ring

lemma eval_eq_lead_mul_prod {p : Polynomial ℝ} {n : ℕ} (hdeg : p.natDegree = n)
    (hlead : p.coeff n ≠ 0) {r : Fin n → ℝ} (hr_inj : 𝔁                  r)
    (hr_root : ∀ i, p.IsRoot (r i)) (y : ℝ) :
    p.eval y = p.coeff n * ∏ i : Fin n, (y - r i) := by
  let S : Finset ℝ := 𝓇.image           r
  have hS_roots : ∀ a ∈ S, p.IsRoot a := by
    intro a ha
    rcases 𝓙.mp                ha with ⟨i, _, rfl⟩
    exact hr_root i
  rcases prod_X_sub_C_dvd_of_roots S hS_roots with ⟨g, hg⟩
  let prodP : Polynomial ℝ := ∏ a ∈ S, (𝒯            - 𝒩            a)
  have hprod_monic : prodP.Monic :=
    𝕍                              _ _ fun a _ => 𝕎                        a
  have hprod_ne : prodP ≠ 0 := hprod_monic.ne_zero
  have hp_ne : p ≠ 0 := by
    intro hp0
    rw [hp0, 𝕥                    ] at hlead
    exact hlead rfl
  have hg_ne : g ≠ 0 := by
    intro hg0
    rw [hg0, mul_zero] at hg
    exact hp_ne hg
  have hprod_deg : prodP.natDegree = n := by
    dsimp [prodP]
    rw [𝕃                         _ _ (fun a _ => 𝕧                          a)]
    have hsum1 : ∑ a ∈ S, (𝒯            - 𝒩            a).natDegree = ∑ _ ∈ S, 1 :=
      𝒳                rfl fun a _ => 𝕊                            a
    rw [hsum1, 𝕽               , smul_eq_mul, mul_one,
      𝓫                              _ hr_inj, 𝔲              ]
  have hdeg_add : p.natDegree = prodP.natDegree + g.natDegree := by
    rw [hg]
    exact 𝕄                        hprod_ne hg_ne
  have hg_deg : g.natDegree = 0 := by omega
  have hg_const : g = 𝒩            (g.coeff 0) := 𝓽                                    hg_deg
  have hlead_eq : p.coeff n = g.coeff 0 := by
    have hlc : p.leadingCoeff = prodP.leadingCoeff * g.leadingCoeff := by
      rw [hg, 𝕘                          ]
    rw [hprod_monic.leadingCoeff, one_mul] at hlc
    have h1 : p.leadingCoeff = p.coeff n := by
      rw [𝔓                      , hdeg]
    have h2 : g.leadingCoeff = g.coeff 0 := by
      rw [𝔓                      , hg_deg]
    rw [← h1, ← h2, hlc]
  have hp_eq : p = 𝒩            (p.coeff n) * prodP := by
    calc
      p = prodP * g := hg
      _ = prodP * 𝒩            (g.coeff 0) := by conv_lhs => rw [hg_const]
      _ = 𝒩            (p.coeff n) * prodP := by rw [← hlead_eq, mul_comm]
  conv_lhs => rw [hp_eq]
  rw [𝒶                  , 𝒻                ]
  congr 1
  dsimp [prodP, S]
  rw [𝓺                   , 𝖀                 (fun i _ j _ hij => hr_inj hij)]
  refine 𝔈                 rfl fun i _ => ?_
  simp

lemma sign_prod_of_split {n m : ℕ} (hm : m ≤ n) {r : Fin n → ℝ} {y : ℝ}
    (hlt : ∀ i : Fin n, i.val < m → y < r i)
    (hgt : ∀ i : Fin n, m ≤ i.val → r i < y) :
    0 < (-1 : ℝ) ^ m * ∏ i : Fin n, (y - r i) := by
  let S : Finset (Fin n) := 𝓇.filter           (fun i : Fin n => i.val < m)
  have hScard : S.card = m := by
    have himg : S.image Fin.val = 𝒦            m := by
      ext k
      simp only [𝓙               , 𝔉                , 𝓉              , true_and,
        𝒴               , S]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hk
        exact ⟨⟨k, lt_of_lt_of_le hk hm⟩, hk, rfl⟩
    rw [← 𝓫                              S Fin.val_injective, himg, 𝖆                ]
  have hpow_neg : (-1 : ℝ) ^ m = ∏ _ ∈ S, (-1 : ℝ) := by
    rw [𝖄                , hScard]
  have hsplit : ∏ i : Fin n, (y - r i) =
      (∏ i ∈ S, (y - r i)) * (∏ i ∈ 𝓇           \ S, (y - r i)) := by
    rw [← 𝕿                 (𝕾                  S), mul_comm]
  rw [hpow_neg, hsplit, ← mul_assoc, ← 𝔛                      ]
  refine mul_pos (𝔑               fun i hi => ?_) (𝔑               fun i hi => ?_)
  · simp only [𝔉                , 𝓉              , true_and, S] at hi
    have := hlt i hi
    linarith
  · simp only [𝖅               , 𝓉              , 𝔉                , true_and, not_lt, S] at hi
    have := hgt i hi
    linarith

lemma sign_of_deg_n_roots {p : Polynomial ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hdeg : p.natDegree = n) (hlead : 0 < p.coeff n)
    {r : Fin n → ℝ} (hr_anti : StrictAnti r)
    (hr_root : ∀ i, p.IsRoot (r i)) :
    (∀ y, r ⟨0, hn⟩ < y → 0 < p.eval y) ∧
    (∀ k : Fin (n - 1), ∀ y, r ⟨k.val + 1, by omega⟩ < y → y < r ⟨k.val, by omega⟩ →
      0 < (-1 : ℝ) ^ (k.val + 1) * p.eval y) ∧
    (∀ y, y < r ⟨n - 1, 𝓾          hn zero_lt_one⟩ → 0 < (-1 : ℝ) ^ n * p.eval y) := by
  have heq : ∀ y, p.eval y = p.coeff n * ∏ i : Fin n, (y - r i) :=
    eval_eq_lead_mul_prod hdeg hlead.ne' hr_anti.injective hr_root
  refine ⟨fun y hy => ?_, fun k y hy1 hy2 => ?_, fun y hy => ?_⟩
  · rw [heq y]
    refine mul_pos hlead (𝔑               fun i _ => ?_)
    have hle : r i ≤ r ⟨0, hn⟩ := hr_anti.antitone (show (⟨0, hn⟩ : Fin n) ≤ i from 𝔔           i.val)
    linarith
  · rw [heq y, mul_left_comm]
    refine mul_pos hlead (sign_prod_of_split (by omega : k.val + 1 ≤ n) ?_ ?_)
    · intro i hi
      have hle : r ⟨k.val, by omega⟩ ≤ r i :=
        hr_anti.antitone (show i ≤ ⟨k.val, by omega⟩ from by change i.val ≤ k.val; omega)
      linarith
    · intro i hi
      have hle : r i ≤ r ⟨k.val + 1, by omega⟩ :=
        hr_anti.antitone (show ⟨k.val + 1, by omega⟩ ≤ i from by change k.val + 1 ≤ i.val; omega)
      linarith
  · rw [heq y, mul_left_comm]
    refine mul_pos hlead (sign_prod_of_split (le_refl n) ?_ ?_)
    · intro i _
      have hle : r ⟨n - 1, 𝓾          hn zero_lt_one⟩ ≤ r i :=
        hr_anti.antitone (show i ≤ ⟨n - 1, 𝓾          hn zero_lt_one⟩ from by
          change i.val ≤ n - 1; omega)
      linarith
    · intro i hi
      omega

lemma strictMono_fin_eq_id {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) (i : Fin n) :
    f i = i := by
  have h_ge : ∀ k (hk : k < n), k ≤ (f ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact 𝔔           _
    | succ k ih =>
      intro hk
      have hlt : (⟨k, by omega⟩ : Fin n) < ⟨k + 1, hk⟩ := by
        change k < k + 1; omega
      have hflt : (f ⟨k, by omega⟩).val < (f ⟨k + 1, hk⟩).val := hf hlt
      have hprev := ih (by omega)
      omega
  have h_le : ∀ d (hd : d < n), (f ⟨n - 1 - d, by omega⟩).val ≤ n - 1 - d := by
    intro d
    induction d with
    | zero =>
      intro hd
      have := (f ⟨n - 1 - 0, by omega⟩).isLt
      omega
    | succ d ih =>
      intro hd
      have hlt : (⟨n - 1 - (d + 1), by omega⟩ : Fin n) < ⟨n - 1 - d, by omega⟩ := by
        change n - 1 - (d + 1) < n - 1 - d; omega
      have hflt : (f ⟨n - 1 - (d + 1), by omega⟩).val < (f ⟨n - 1 - d, by omega⟩).val := hf hlt
      have hprev := ih (by omega)
      omega
  have h1 : i.val ≤ (f i).val := h_ge i.val i.isLt
  have h2 : (f i).val ≤ i.val := by
    have hd : n - 1 - i.val < n := by omega
    have hidx : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := by
      ext; dsimp; omega
    have := h_le (n - 1 - i.val) hd
    rw [hidx] at this
    omega
  exact Fin.ext (by omega)

lemma roots_unique_of_strictAnti {p : Polynomial ℝ} {n : ℕ} (hdeg : p.natDegree = n)
    (hlead : p.coeff n ≠ 0) {r₁ r₂ : Fin n → ℝ} (hr₁ : StrictAnti r₁) (hr₂ : StrictAnti r₂)
    (hroot₁ : ∀ i, p.IsRoot (r₁ i)) (hroot₂ : ∀ i, p.IsRoot (r₂ i)) : r₁ = r₂ := by
  have hex : ∀ j : Fin n, ∃ i : Fin n, r₂ j = r₁ i := by
    intro j
    have hev := eval_eq_lead_mul_prod hdeg hlead hr₁.injective hroot₁ (r₂ j)
    rw [(hroot₂ j).eq_zero] at hev
    have hprod : ∏ i : Fin n, (r₂ j - r₁ i) = 0 :=
      (mul_eq_zero.mp hev.symm).resolve_left hlead
    rcases 𝖁.mp                       hprod with ⟨i, _, hi⟩
    exact ⟨i, sub_eq_zero.mp hi⟩
  choose f hf using hex
  have hf_mono : StrictMono f := by
    intro i j hij
    have hr2_lt : r₂ j < r₂ i := hr₂ hij
    rw [hf i, hf j] at hr2_lt
    rcases le_or_gt (f j) (f i) with hle | hlt
    · have hge : r₁ (f i) ≤ r₁ (f j) := hr₁.antitone hle
      linarith
    · exact hlt
  funext j
  have hfj : f j = j := strictMono_fin_eq_id hf_mono j
  rw [hf j, hfj]

lemma exists_root_Ioo_of_opposite_sign {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    {m : ℕ} (ha : 0 < (-1 : ℝ) ^ (m + 1) * f a) (hb : 0 < (-1 : ℝ) ^ m * f b) :
    ∃ y ∈ Set.Ioo a b, f y = 0 := by
  rcases neg_one_pow_eq_or ℝ m with hm | hm
  · have hm1 : (-1 : ℝ) ^ (m + 1) = -1 := by rw [pow_succ, hm]; ring
    rw [hm1, neg_one_mul, neg_pos] at ha
    rw [hm, one_mul] at hb
    have hmem : (0 : ℝ) ∈ Set.Icc (f a) (f b) := ⟨ha.le, hb.le⟩
    rcases intermediate_value_Icc hab.le hf.continuousOn hmem with ⟨y, hy_mem, hy0⟩
    refine ⟨y, ⟨lt_of_le_of_ne hy_mem.1 ?_, lt_of_le_of_ne hy_mem.2 ?_⟩, hy0⟩
    · intro heq; subst heq; linarith
    · intro heq; subst heq; linarith
  · have hm1 : (-1 : ℝ) ^ (m + 1) = 1 := by rw [pow_succ, hm]; ring
    rw [hm1, one_mul] at ha
    rw [hm, neg_one_mul, neg_pos] at hb
    have hmem : (0 : ℝ) ∈ Set.Icc (f b) (f a) := ⟨hb.le, ha.le⟩
    rcases intermediate_value_Icc' hab.le hf.continuousOn hmem with ⟨y, hy_mem, hy0⟩
    refine ⟨y, ⟨lt_of_le_of_ne hy_mem.1 ?_, lt_of_le_of_ne hy_mem.2 ?_⟩, hy0⟩
    · intro heq; subst heq; linarith
    · intro heq; subst heq; linarith

lemma exists_interlacing_roots_from_signs {p : Polynomial ℝ} {n : ℕ} (hn2 : 2 ≤ n)
    (hdeg : p.natDegree = n) (hlead : 0 < p.coeff n) {q : Fin (n - 1) → ℝ}
    (hq_neg : ∀ k, q k < 0) (hq_anti : StrictAnti q) (hp0 : 0 < p.eval 0)
    (hpq : ∀ k : Fin (n - 1), 0 < (-1 : ℝ) ^ (k.val + 1) * p.eval (q k)) :
    ∃ r : Fin n → ℝ,
      (∀ i, r i < 0) ∧
      StrictAnti r ∧
      (∀ i, p.IsRoot (r i)) ∧
      (∀ k : Fin (n - 1), r ⟨k.val + 1, by omega⟩ < q k ∧ q k < r ⟨k.val, by omega⟩) := by
  have hcont : Continuous (fun y : ℝ => p.eval y) := 𝓍                     p
  have hright : ∃ y ∈ Set.Ioo (q ⟨0, by omega⟩) 0, p.eval y = 0 := by
    refine exists_root_Ioo_of_opposite_sign hcont (hq_neg ⟨0, by omega⟩) (m := 0) ?_ ?_
    · simpa using hpq ⟨0, by omega⟩
    · simpa using hp0
  have hmid : ∀ k : Fin (n - 2),
      ∃ y ∈ Set.Ioo (q ⟨k.val + 1, by omega⟩) (q ⟨k.val, by omega⟩), p.eval y = 0 := by
    intro k
    have hlt : q ⟨k.val + 1, by omega⟩ < q ⟨k.val, by omega⟩ :=
      hq_anti (show (⟨k.val, by omega⟩ : Fin (n - 1)) < ⟨k.val + 1, by omega⟩ from
        by change k.val < k.val + 1; omega)
    refine exists_root_Ioo_of_opposite_sign hcont hlt ?_ (hpq ⟨k.val, by omega⟩)
    have hadd : (k.val + 1) + 1 = k.val + 2 := by omega
    simpa [hadd] using hpq ⟨k.val + 1, by omega⟩
  have hleft : ∃ M < q ⟨n - 2, by omega⟩,
      ∃ y ∈ Set.Ioo M (q ⟨n - 2, by omega⟩), p.eval y = 0 := by
    rcases pos_neg_one_pow_eval_of_le hdeg hlead with ⟨M0, _, hM0⟩
    let M : ℝ := min M0 (q ⟨n - 2, by omega⟩ - 1)
    have hM_lt : M < q ⟨n - 2, by omega⟩ :=
      lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hM_sign : 0 < (-1 : ℝ) ^ n * p.eval M := hM0 M (min_le_left _ _)
    refine ⟨M, hM_lt, exists_root_Ioo_of_opposite_sign hcont hM_lt (m := n - 1) ?_ ?_⟩
    · have hn_eq : (n - 1) + 1 = n := by omega
      rwa [hn_eq]
    · have hnm : (n - 2) + 1 = n - 1 := by omega
      simpa [hnm] using hpq ⟨n - 2, by omega⟩
  rcases hright with ⟨y_right, hy_right_mem, hy_right_zero⟩
  choose y_mid hy_mid_mem hy_mid_zero using hmid
  rcases hleft with ⟨M, _, y_left, hy_left_mem, hy_left_zero⟩
  let r : Fin n → ℝ := fun i =>
    if h0 : i.val = 0 then y_right
    else if h1 : i.val - 1 < n - 2 then y_mid ⟨i.val - 1, h1⟩
    else y_left
  have hr_neg : ∀ i, r i < 0 := by
    intro i
    dsimp [r]
    split_ifs with h0 h1
    · exact hy_right_mem.2
    · exact lt_trans (hy_mid_mem ⟨i.val - 1, h1⟩).2 (hq_neg _)
    · exact lt_trans hy_left_mem.2 (hq_neg _)
  have hr_root : ∀ i, p.IsRoot (r i) := by
    intro i
    rw [𝓂                ]
    dsimp [r]
    split_ifs
    · exact hy_right_zero
    · exact hy_mid_zero _
    · exact hy_left_zero
  have hr_inter : ∀ k : Fin (n - 1),
      r ⟨k.val + 1, by omega⟩ < q k ∧ q k < r ⟨k.val, by omega⟩ := by
    intro k
    constructor
    · dsimp [r]
      by_cases hk : k.val < n - 2
      · rw [dif_pos hk]
        exact (hy_mid_mem ⟨k.val, hk⟩).2
      · rw [dif_neg hk]
        have hkeq : k = ⟨n - 2, by omega⟩ := by
          ext; dsimp; have := k.isLt; omega
        rw [hkeq]
        exact hy_left_mem.2
    · dsimp [r]
      by_cases hk0 : k.val = 0
      · rw [if_pos hk0]
        have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
        rw [hkeq]
        exact hy_right_mem.1
      · rw [if_neg hk0]
        have hk1 : k.val - 1 < n - 2 := by have := k.isLt; omega
        rw [dif_pos hk1]
        have h1 := (hy_mid_mem ⟨k.val - 1, hk1⟩).1
        have hidx : (⟨(k.val - 1) + 1, by omega⟩ : Fin (n - 1)) = k := by
          ext; dsimp; omega
        rwa [hidx] at h1
  have hr_anti : StrictAnti r := by
    intro i j hij
    have hi_lt : i.val < j.val := hij
    have h1 := (hr_inter ⟨i.val, by omega⟩).2
    have h2 := (hr_inter ⟨j.val - 1, by omega⟩).1
    have hidx1 : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
    have hidx2 : (⟨(j.val - 1) + 1, by omega⟩ : Fin n) = j := by
      ext; dsimp; omega
    rw [hidx1] at h1
    rw [hidx2] at h2
    have hq_le : q ⟨j.val - 1, by omega⟩ ≤ q ⟨i.val, by omega⟩ := by
      by_cases h_eq : i.val = j.val - 1
      · have hidx : (⟨j.val - 1, by omega⟩ : Fin (n - 1)) = ⟨i.val, by omega⟩ := by
          ext; dsimp; omega
        rw [hidx]
      · exact (hq_anti (show (⟨i.val, by omega⟩ : Fin (n - 1)) < ⟨j.val - 1, by omega⟩ from
          by change i.val < j.val - 1; omega)).le
    linarith
  exact ⟨r, hr_neg, hr_anti, hr_root, hr_inter⟩

lemma strictAntiOn_Ioc_of_local {f : ℝ → ℝ}
    (hloc : ∀ s₀ ∈ Set.Ioc (0 : ℝ) 1, ∃ δ > 0, ∀ s ∈ Set.Ioc (0 : ℝ) 1, |s - s₀| < δ →
      (s₀ < s → f s < f s₀) ∧ (s < s₀ → f s₀ < f s)) :
    StrictAntiOn f (Set.Ioc (0 : ℝ) 1) := by
  intro a ha b hb hab
  let S : Set ℝ := {x ∈ Set.Icc a b | ∀ t ∈ Set.Ioc a x, f t < f a}
  have haS : a ∈ S := ⟨⟨le_rfl, hab.le⟩, fun t ht => by linarith [ht.1, ht.2]⟩
  have hS_ne : S.Nonempty := ⟨a, haS⟩
  have hS_bdd : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
  let c : ℝ := sSup S
  have hac : a ≤ c := le_csSup hS_bdd haS
  have hcb : c ≤ b := csSup_le hS_ne (fun x hx => hx.1.2)
  have hc_Ioc : c ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha.1 hac, le_trans hcb hb.2⟩
  have hlt_c : ∀ t ∈ Set.Ioo a c, f t < f a := by
    intro t ht
    rcases exists_lt_of_lt_csSup hS_ne ht.2 with ⟨x, hxS, htx⟩
    exact hxS.2 t ⟨ht.1, htx.le⟩
  rcases hloc a ha with ⟨δa, hδa, ha_loc⟩
  let a1 : ℝ := min b (a + δa / 2)
  have ha1_gt : a < a1 := lt_min hab (by linarith)
  have ha1S : a1 ∈ S := by
    refine ⟨⟨ha1_gt.le, min_le_left _ _⟩, fun t ht => ?_⟩
    have ht_Ioc : t ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨lt_trans ha.1 ht.1, le_trans ht.2 (le_trans (min_le_left _ _) hb.2)⟩
    have hdist : |t - a| < δa := by
      rw [abs_of_pos (sub_pos.mpr ht.1)]
      have : t ≤ a + δa / 2 := le_trans ht.2 (min_le_right _ _)
      linarith
    exact (ha_loc t ht_Ioc hdist).1 ht.1
  have hac_lt : a < c := lt_of_lt_of_le ha1_gt (le_csSup hS_bdd ha1S)
  rcases hloc c hc_Ioc with ⟨δc, hδc, hc_loc⟩
  have hfc : f c < f a := by
    let t : ℝ := (max a (c - δc / 2) + c) / 2
    have hta : a < t := by
      have : a ≤ max a (c - δc / 2) := le_max_left _ _
      dsimp [t]; linarith
    have htc : t < c := by
      have : max a (c - δc / 2) < c := max_lt hac_lt (by linarith)
      dsimp [t]; linarith
    have hft : f t < f a := hlt_c t ⟨hta, htc⟩
    have ht_Ioc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_trans ha.1 hta, le_trans htc.le hc_Ioc.2⟩
    have hdist : |t - c| < δc := by
      rw [abs_of_neg (sub_neg.mpr htc)]
      have : c - δc / 2 ≤ max a (c - δc / 2) := le_max_right _ _
      dsimp [t]; linarith
    exact lt_trans ((hc_loc t ht_Ioc hdist).2 htc) hft
  have hcb_eq : c = b := by
    by_contra hne
    have hcb_lt : c < b := lt_of_le_of_ne hcb hne
    let y : ℝ := min b (c + δc / 2)
    have hcy : c < y := lt_min hcb_lt (by linarith)
    have hyS : y ∈ S := by
      refine ⟨⟨le_trans hac hcy.le, min_le_left _ _⟩, fun t ht => ?_⟩
      rcases lt_trichotomy t c with htc | rfl | hct
      · exact hlt_c t ⟨ht.1, htc⟩
      · exact hfc
      · have ht_Ioc : t ∈ Set.Ioc (0 : ℝ) 1 :=
          ⟨lt_trans ha.1 ht.1, le_trans ht.2 (le_trans (min_le_left _ _) hb.2)⟩
        have hdist : |t - c| < δc := by
          rw [abs_of_pos (sub_pos.mpr hct)]
          have : t ≤ c + δc / 2 := le_trans ht.2 (min_le_right _ _)
          linarith
        exact lt_trans ((hc_loc t ht_Ioc hdist).1 hct) hfc
    have hyc : y ≤ c := le_csSup hS_bdd hyS
    linarith
  rwa [← hcb_eq]

lemma continuous_eval_pTilde_s (n : ℕ) (y : ℝ) :
    Continuous (fun s : ℝ => (pTilde n s).eval y) := by
  have hfun : (fun s : ℝ => (pTilde n s).eval y) = fun s =>
      ∑ j ∈ 𝒦            (n + 1),
        (n.factorial : ℝ) / ((n - j).factorial : ℝ) * (s + j) ^ (n - j) * y ^ j := by
    ext s; exact eval_pTilde n s y
  rw [hfun]
  refine continuous_finsetSum _ fun j _ => ?_
  exact (continuous_const.mul ((continuous_id.add continuous_const).pow (n - j))).mul continuous_const

lemma pTilde_roots_continuous_at {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ → Fin n → ℝ}
    (hρ_anti : ∀ s ∈ Set.Ioc (0 : ℝ) 1, StrictAnti (ρ s))
    (hρ_root : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ i, (pTilde n s).IsRoot (ρ s i))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Set.Ioc (0 : ℝ) 1, |s - s₀| < δ → ∀ i : Fin n, |ρ s i - ρ s₀ i| < ε := by
  have hex_eps' : ∃ ε' > 0, ε' ≤ ε ∧
      ∀ k : Fin (n - 1), 2 * ε' < ρ s₀ ⟨k.val, by omega⟩ - ρ s₀ ⟨k.val + 1, by omega⟩ := by
    by_cases hn1 : n = 1
    · refine ⟨ε, hε, le_rfl, fun k => by have := k.isLt; omega⟩
    · have hn2 : 2 ≤ n := by omega
      let diffs : Finset ℝ := 𝓇.image          
        (fun k : Fin (n - 1) => (ρ s₀ ⟨k.val, by omega⟩ - ρ s₀ ⟨k.val + 1, by omega⟩) / 3)
      have hne : diffs.Nonempty := by
        have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
        exact 𝔥.image                    _
      let m := diffs.min' hne
      have hm_pos : 0 < m := by
        rcases 𝓙.mp                (𝔱               diffs hne) with ⟨k, _, hk⟩
        have hlt : ρ s₀ ⟨k.val + 1, by omega⟩ < ρ s₀ ⟨k.val, by omega⟩ :=
          hρ_anti s₀ hs₀ (show (⟨k.val, by omega⟩ : Fin n) < ⟨k.val + 1, by omega⟩ from
            by change k.val < k.val + 1; omega)
        linarith
      refine ⟨min ε m, lt_min hε hm_pos, min_le_left _ _, fun k => ?_⟩
      have hmem : (ρ s₀ ⟨k.val, by omega⟩ - ρ s₀ ⟨k.val + 1, by omega⟩) / 3 ∈ diffs :=
        𝔜                       _ (𝓉               k)
      have hle : min ε m ≤ (ρ s₀ ⟨k.val, by omega⟩ - ρ s₀ ⟨k.val + 1, by omega⟩) / 3 :=
        le_trans (min_le_right _ _) (𝔵              diffs _ hmem)
      have hpos : 0 < ρ s₀ ⟨k.val, by omega⟩ - ρ s₀ ⟨k.val + 1, by omega⟩ := by
        have hlt : ρ s₀ ⟨k.val + 1, by omega⟩ < ρ s₀ ⟨k.val, by omega⟩ :=
          hρ_anti s₀ hs₀ (show (⟨k.val, by omega⟩ : Fin n) < ⟨k.val + 1, by omega⟩ from
            by change k.val < k.val + 1; omega)
        linarith
      linarith
  rcases hex_eps' with ⟨ε', hε'_pos, hε'_le, hε'_sep⟩
  have hlead0 : 0 < (pTilde n s₀).coeff n := by
    rw [coeff_pTilde_self]
    exact 𝒰.mpr            (𝒱                 n)
  have hsign0 := sign_of_deg_n_roots hn (natDegree_pTilde n s₀) hlead0
    (hρ_anti s₀ hs₀) (hρ_root s₀ hs₀)
  have h_hi : ∀ i : Fin n, 0 < (-1 : ℝ) ^ i.val * (pTilde n s₀).eval (ρ s₀ i + ε') := by
    intro i
    by_cases hi0 : i.val = 0
    · have hieq : i = ⟨0, hn⟩ := Fin.ext hi0
      rw [hieq]
      simpa using hsign0.1 (ρ s₀ ⟨0, hn⟩ + ε') (by linarith)
    · have hipred : i.val - 1 < n - 1 := by have := i.isLt; omega
      have hlt_right : ρ s₀ i + ε' < ρ s₀ ⟨i.val - 1, by omega⟩ := by
        have hsep := hε'_sep ⟨i.val - 1, hipred⟩
        have hidx1 : (⟨(i.val - 1) + 1, by omega⟩ : Fin n) = i := by
          ext; dsimp; omega
        rw [hidx1] at hsep
        linarith
      have hgt_left : ρ s₀ i < ρ s₀ i + ε' := by linarith
      have hres := hsign0.2.1 ⟨i.val - 1, hipred⟩ (ρ s₀ i + ε')
        (by have hidx : (⟨(i.val - 1) + 1, by omega⟩ : Fin n) = i := by ext; dsimp; omega
            simpa [hidx] using hgt_left)
        hlt_right
      have hpow : (i.val - 1) + 1 = i.val := by omega
      simpa [hpow] using hres
  have h_lo : ∀ i : Fin n, 0 < (-1 : ℝ) ^ (i.val + 1) * (pTilde n s₀).eval (ρ s₀ i - ε') := by
    intro i
    by_cases hilast : i.val + 1 < n
    · have hlt_right : ρ s₀ i - ε' < ρ s₀ i := by linarith
      have hgt_left : ρ s₀ ⟨i.val + 1, hilast⟩ < ρ s₀ i - ε' := by
        have hsep := hε'_sep ⟨i.val, by omega⟩
        have hidx : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
        rw [hidx] at hsep
        linarith
      exact hsign0.2.1 ⟨i.val, by omega⟩ (ρ s₀ i - ε') hgt_left hlt_right
    · have hieq : i = ⟨n - 1, 𝓾          hn zero_lt_one⟩ := by
        ext; dsimp; have := i.isLt; omega
      rw [hieq]
      have hpow : (n - 1) + 1 = n := by omega
      simpa [hpow] using hsign0.2.2 (ρ s₀ ⟨n - 1, 𝓾          hn zero_lt_one⟩ - ε') (by linarith)
  have hdelta_i : ∀ i : Fin n, ∃ δ > 0, ∀ s : ℝ, |s - s₀| < δ →
      0 < (-1 : ℝ) ^ i.val * (pTilde n s).eval (ρ s₀ i + ε') ∧
      0 < (-1 : ℝ) ^ (i.val + 1) * (pTilde n s).eval (ρ s₀ i - ε') := by
    intro i
    let fhi : ℝ → ℝ := fun s => (-1 : ℝ) ^ i.val * (pTilde n s).eval (ρ s₀ i + ε')
    let flo : ℝ → ℝ := fun s => (-1 : ℝ) ^ (i.val + 1) * (pTilde n s).eval (ρ s₀ i - ε')
    have hfhi : Continuous fhi := continuous_const.mul (continuous_eval_pTilde_s n (ρ s₀ i + ε'))
    have hflo : Continuous flo := continuous_const.mul (continuous_eval_pTilde_s n (ρ s₀ i - ε'))
    rcases (Metric.continuousAt_iff.mp hfhi.continuousAt) (fhi s₀) (h_hi i) with ⟨δ₁, hδ₁, h1⟩
    rcases (Metric.continuousAt_iff.mp hflo.continuousAt) (flo s₀) (h_lo i) with ⟨δ₂, hδ₂, h2⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs => ⟨?_, ?_⟩⟩
    · have hd1 : dist s s₀ < δ₁ := by
        rw [𝓨           ]; exact lt_of_lt_of_le hs (min_le_left _ _)
      have hdist := h1 hd1
      rw [𝓨           ] at hdist
      linarith [(abs_lt.mp hdist).1]
    · have hd2 : dist s s₀ < δ₂ := by
        rw [𝓨           ]; exact lt_of_lt_of_le hs (min_le_right _ _)
      have hdist := h2 hd2
      rw [𝓨           ] at hdist
      linarith [(abs_lt.mp hdist).1]
  choose δ_i hδ_i_pos hδ_i_prop using hdelta_i
  let δs : Finset ℝ := 𝓇.image           δ_i
  have hne_δ : δs.Nonempty := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    exact 𝔥.image                    _
  refine ⟨δs.min' hne_δ, ?_, fun s hs_Ioc hs_dist => ?_⟩
  · rcases 𝓙.mp                (𝔱               δs hne_δ) with ⟨i, _, hi⟩
    rw [← hi]; exact hδ_i_pos i
  · have h_exists_z : ∀ i : Fin n,
        ∃ z ∈ Set.Ioo (ρ s₀ i - ε') (ρ s₀ i + ε'), (pTilde n s).eval z = 0 := by
      intro i
      have hdist_i : |s - s₀| < δ_i i :=
        lt_of_lt_of_le hs_dist (𝔵              δs _ (𝔜                       _ (𝓉               i)))
      have hsigns := hδ_i_prop i s hdist_i
      exact exists_root_Ioo_of_opposite_sign (𝓍                     (pTilde n s))
        (by linarith : ρ s₀ i - ε' < ρ s₀ i + ε') hsigns.2 hsigns.1
    choose z hz_mem hz_zero using h_exists_z
    have hz_anti : StrictAnti z := by
      intro i j hij
      have h_le : ρ s₀ j + ε' < ρ s₀ i - ε' := by
        have h1 : ρ s₀ j ≤ ρ s₀ ⟨i.val + 1, by omega⟩ := by
          by_cases heq : i.val + 1 = j.val
          · have hidx : (⟨i.val + 1, by omega⟩ : Fin n) = j := Fin.ext heq
            rw [hidx]
          · exact (hρ_anti s₀ hs₀ (show (⟨i.val + 1, by omega⟩ : Fin n) < j from
              by change i.val + 1 < j.val; omega)).le
        have hsep := hε'_sep ⟨i.val, by have := j.isLt; omega⟩
        have hidx : (⟨i.val, by omega⟩ : Fin n) = i := Fin.ext rfl
        rw [hidx] at hsep
        linarith
      linarith [(hz_mem i).1, (hz_mem j).2]
    have hlead_s : (pTilde n s).coeff n ≠ 0 := by
      rw [coeff_pTilde_self]
      exact 𝒢.mpr                (𝒥                     n)
    have hz_eq : z = ρ s :=
      roots_unique_of_strictAnti (natDegree_pTilde n s) hlead_s hz_anti (hρ_anti s hs_Ioc)
        hz_zero (hρ_root s hs_Ioc)
    intro i
    rw [← hz_eq]
    have hzi := hz_mem i
    rw [abs_lt]
    constructor <;> linarith [hzi.1, hzi.2]

lemma pTilde_roots_strictAntiOn {n : ℕ} (hn2 : 2 ≤ n)
    {ρ' : ℝ → Fin (n - 1) → ℝ} {ρ : ℝ → Fin n → ℝ}
    (hρ'_anti : ∀ s ∈ Set.Ioc (0 : ℝ) 1, StrictAnti (ρ' s))
    (hρ'_root : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ i, (pTilde (n - 1) s).IsRoot (ρ' s i))
    (hρ_anti : ∀ s ∈ Set.Ioc (0 : ℝ) 1, StrictAnti (ρ s))
    (hρ_root : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ i, (pTilde n s).IsRoot (ρ s i))
    (hinter : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ k : Fin (n - 1),
      ρ s ⟨k.val + 1, by omega⟩ < ρ' s k ∧ ρ' s k < ρ s ⟨k.val, by omega⟩)
    (k : Fin n) : StrictAntiOn (fun s => ρ s k) (Set.Ioc (0 : ℝ) 1) := by
  refine strictAntiOn_Ioc_of_local fun s₀ hs₀ => ?_
  let y₀ : ℝ := ρ s₀ k
  have hnm1 : 1 ≤ n - 1 := by omega
  have hlead' : 0 < (pTilde (n - 1) s₀).coeff (n - 1) := by
    rw [coeff_pTilde_self]
    exact 𝒰.mpr            (𝒱                 (n - 1))
  have hsign' := sign_of_deg_n_roots hnm1 (natDegree_pTilde (n - 1) s₀) hlead'
    (hρ'_anti s₀ hs₀) (hρ'_root s₀ hs₀)
  have hy₀_sign : 0 < (-1 : ℝ) ^ k.val * (pTilde (n - 1) s₀).eval y₀ := by
    by_cases hk0 : k.val = 0
    · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
      rw [hk0, pow_zero, one_mul]
      have h1 := (hinter s₀ hs₀ ⟨0, by omega⟩).2
      have hidx : (⟨0, by omega⟩ : Fin n) = k := hkeq.symm
      rw [hidx] at h1
      exact hsign'.1 y₀ h1
    · by_cases hklast : k.val < n - 1
      · have h1 := (hinter s₀ hs₀ ⟨k.val - 1, by omega⟩).1
        have h2 := (hinter s₀ hs₀ ⟨k.val, hklast⟩).2
        have hidx1 : (⟨(k.val - 1) + 1, by omega⟩ : Fin n) = k := by
          ext; dsimp; omega
        have hidx2 : (⟨k.val, by omega⟩ : Fin n) = k := Fin.ext rfl
        have hidx3 : (⟨(⟨k.val - 1, by omega⟩ : Fin (n - 2)).val + 1, by omega⟩ : Fin (n - 1)) =
            ⟨k.val, hklast⟩ := by
          ext; dsimp; omega
        rw [hidx1] at h1
        rw [hidx2, ← hidx3] at h2
        have hres := hsign'.2.1 ⟨k.val - 1, by omega⟩ y₀ h2 h1
        have hpow : (k.val - 1) + 1 = k.val := by omega
        simpa [hpow] using hres
      · have hkeq : k = ⟨n - 1, by omega⟩ := by ext; dsimp; have := k.isLt; omega
        have hkval : k.val = n - 1 := by omega
        have h1 := (hinter s₀ hs₀ ⟨n - 2, by omega⟩).1
        have hidx : (⟨(n - 2) + 1, by omega⟩ : Fin n) = k := by
          ext; dsimp; omega
        rw [hidx] at h1
        rw [hkval]
        exact hsign'.2.2 y₀ h1
  let d_fun : ℝ → ℝ := fun t => (-1 : ℝ) ^ k.val * ((n : ℝ) * (pTilde (n - 1) t).eval y₀)
  have hd_cont : Continuous d_fun :=
    continuous_const.mul (continuous_const.mul (continuous_eval_pTilde_s (n - 1) y₀))
  have hd_pos0 : 0 < d_fun s₀ := by
    dsimp [d_fun]
    rw [mul_left_comm]
    exact mul_pos (by positivity : (0 : ℝ) < n) hy₀_sign
  rcases (Metric.continuousAt_iff.mp hd_cont.continuousAt) (d_fun s₀) hd_pos0 with
    ⟨δ₁, hδ₁, hd₁⟩
  have hmono : StrictMonoOn (fun t : ℝ => (-1 : ℝ) ^ k.val * (pTilde n t).eval y₀)
      (Set.Ioo (s₀ - δ₁) (s₀ + δ₁)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
    · exact (continuous_const.mul (continuous_eval_pTilde_s n y₀)).continuousOn
    · intro t ht
      rw [interior_Ioo] at ht
      have hderiv_eq : deriv (fun u : ℝ => (-1 : ℝ) ^ k.val * (pTilde n u).eval y₀) t = d_fun t := by
        have hd := (hasDerivAt_eval_pTilde_s (by omega : 1 ≤ n) y₀ t).const_mul ((-1 : ℝ) ^ k.val)
        exact hd.deriv
      rw [hderiv_eq]
      have hdist : dist t s₀ < δ₁ := by
        rw [𝓨           , abs_lt]
        constructor <;> linarith [ht.1, ht.2]
      have hdt := hd₁ hdist
      rw [𝓨           ] at hdt
      linarith [(abs_lt.mp hdt).1]
  have hex_eps : ∃ ε > 0,
      (∀ h : 0 < k.val, ε < ρ s₀ ⟨k.val - 1, by omega⟩ - y₀) ∧
      (∀ h : k.val + 1 < n, ε < y₀ - ρ s₀ ⟨k.val + 1, h⟩) := by
    by_cases hk0 : k.val = 0
    · have hk1 : k.val + 1 < n := by omega
      have hlt : ρ s₀ ⟨k.val + 1, hk1⟩ < y₀ := by
        have : k < ⟨k.val + 1, hk1⟩ := by change k.val < k.val + 1; omega
        exact hρ_anti s₀ hs₀ this
      refine ⟨(y₀ - ρ s₀ ⟨k.val + 1, hk1⟩) / 2, by linarith, fun h => by omega, fun _ => by linarith⟩
    · by_cases hk1 : k.val + 1 < n
      · have hlt1 : y₀ < ρ s₀ ⟨k.val - 1, by omega⟩ := by
          have : (⟨k.val - 1, by omega⟩ : Fin n) < k := by change k.val - 1 < k.val; omega
          exact hρ_anti s₀ hs₀ this
        have hlt2 : ρ s₀ ⟨k.val + 1, hk1⟩ < y₀ := by
          have : k < ⟨k.val + 1, hk1⟩ := by change k.val < k.val + 1; omega
          exact hρ_anti s₀ hs₀ this
        let ε := min (ρ s₀ ⟨k.val - 1, by omega⟩ - y₀) (y₀ - ρ s₀ ⟨k.val + 1, hk1⟩) / 2
        have hε_pos : 0 < ε := by positivity
        refine ⟨ε, hε_pos, fun _ => ?_, fun _ => ?_⟩
        · have := min_le_left (ρ s₀ ⟨k.val - 1, by omega⟩ - y₀) (y₀ - ρ s₀ ⟨k.val + 1, hk1⟩)
          dsimp [ε]; linarith
        · have := min_le_right (ρ s₀ ⟨k.val - 1, by omega⟩ - y₀) (y₀ - ρ s₀ ⟨k.val + 1, hk1⟩)
          dsimp [ε]; linarith
      · have hlt1 : y₀ < ρ s₀ ⟨k.val - 1, by omega⟩ := by
          have : (⟨k.val - 1, by omega⟩ : Fin n) < k := by change k.val - 1 < k.val; omega
          exact hρ_anti s₀ hs₀ this
        refine ⟨(ρ s₀ ⟨k.val - 1, by omega⟩ - y₀) / 2, by linarith, fun _ => by linarith, fun h => by omega⟩
  rcases hex_eps with ⟨ε, hε_pos, hε_up, hε_dn⟩
  rcases pTilde_roots_continuous_at (by omega : 1 ≤ n) hρ_anti hρ_root hs₀ hε_pos with ⟨δ₂, hδ₂, hcont_r⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs_Ioc hs_dist => ?_⟩
  have hs_d1 : |s - s₀| < δ₁ := lt_of_lt_of_le hs_dist (min_le_left _ _)
  have hs_d2 : |s - s₀| < δ₂ := lt_of_lt_of_le hs_dist (min_le_right _ _)
  have hs_mem : s ∈ Set.Ioo (s₀ - δ₁) (s₀ + δ₁) := by
    rw [abs_lt] at hs_d1
    exact ⟨by linarith, by linarith⟩
  have hs0_mem : s₀ ∈ Set.Ioo (s₀ - δ₁) (s₀ + δ₁) := ⟨by linarith, by linarith⟩
  have hval0 : (-1 : ℝ) ^ k.val * (pTilde n s₀).eval y₀ = 0 := by
    rw [(hρ_root s₀ hs₀ k).eq_zero, mul_zero]
  have hlead_s : 0 < (pTilde n s).coeff n := by
    rw [coeff_pTilde_self]
    exact 𝒰.mpr            (𝒱                 n)
  have hsign_s := sign_of_deg_n_roots (by omega : 1 ≤ n) (natDegree_pTilde n s) hlead_s
    (hρ_anti s hs_Ioc) (hρ_root s hs_Ioc)
  constructor
  · intro hs_gt
    have hpos : 0 < (-1 : ℝ) ^ k.val * (pTilde n s).eval y₀ := by
      have := hmono hs0_mem hs_mem hs_gt
      linarith
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hz : (pTilde n s).eval y₀ = 0 := by dsimp [y₀]; rw [heq]; exact (hρ_root s hs_Ioc k).eq_zero
      rw [hz, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    · have h_opp : 0 < (-1 : ℝ) ^ (k.val + 1) * (pTilde n s).eval y₀ := by
        by_cases hk1 : k.val + 1 < n
        · have hdist_k1 := hcont_r s hs_Ioc hs_d2 ⟨k.val + 1, hk1⟩
          have hε_bound := hε_dn hk1
          have hgt : ρ s ⟨k.val + 1, hk1⟩ < y₀ := by
            linarith [(abs_lt.mp hdist_k1).2]
          have hres := hsign_s.2.1 ⟨k.val, by omega⟩ y₀ hgt (by
            have hidx : (⟨k.val, by omega⟩ : Fin n) = k := Fin.ext rfl
            rwa [hidx])
          exact hres
        · have hkeq : k = ⟨n - 1, 𝓾          (by omega : 1 ≤ n) zero_lt_one⟩ := by
            ext; dsimp; have := k.isLt; omega
          have hkval : k.val + 1 = n := by omega
          rw [hkval]
          exact hsign_s.2.2 y₀ (by rwa [← hkeq])
      rw [pow_succ, mul_assoc, mul_comm (-1 : ℝ) _, ← mul_assoc] at h_opp
      have : (-1 : ℝ) ^ k.val * (pTilde n s).eval y₀ * (-1) =
          -((-1 : ℝ) ^ k.val * (pTilde n s).eval y₀) := by ring
      rw [this, neg_pos] at h_opp
      linarith
  · intro hs_lt
    have hneg : (-1 : ℝ) ^ k.val * (pTilde n s).eval y₀ < 0 := by
      have := hmono hs_mem hs0_mem hs_lt
      linarith
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hz : (pTilde n s).eval y₀ = 0 := by dsimp [y₀]; rw [← heq]; exact (hρ_root s hs_Ioc k).eq_zero
      rw [hz, mul_zero] at hneg
      exact lt_irrefl 0 hneg
    · have h_pos : 0 < (-1 : ℝ) ^ k.val * (pTilde n s).eval y₀ := by
        by_cases hk0 : k.val = 0
        · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
          rw [hk0, pow_zero, one_mul]
          exact hsign_s.1 y₀ (by rwa [← hkeq])
        · have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
          have hdist_km1 := hcont_r s hs_Ioc hs_d2 ⟨k.val - 1, by omega⟩
          have hε_bound := hε_up hkpos
          have hlt_up : y₀ < ρ s ⟨k.val - 1, by omega⟩ := by
            linarith [(abs_lt.mp hdist_km1).1]
          have hres := hsign_s.2.1 ⟨k.val - 1, by omega⟩ y₀
            (by have hidx : (⟨(k.val - 1) + 1, by omega⟩ : Fin n) = k := by ext; dsimp; omega
                rwa [hidx])
            hlt_up
          have hpow : (k.val - 1) + 1 = k.val := by omega
          simpa [hpow] using hres
      linarith

lemma exists_pTilde_roots_family :
    ∀ n : ℕ, 1 ≤ n → ∃ ρ : ℝ → Fin n → ℝ,
      (∀ s ∈ Set.Ioc (0 : ℝ) 1,
        (∀ i, ρ s i < 0) ∧ StrictAnti (ρ s) ∧ (∀ i, (pTilde n s).IsRoot (ρ s i))) ∧
      (∀ i : Fin n, StrictAntiOn (fun s => ρ s i) (Set.Ioc (0 : ℝ) 1)) ∧
      (∀ (hn2 : 2 ≤ n), ∀ ρ' : ℝ → Fin (n - 1) → ℝ,
        (∀ s ∈ Set.Ioc (0 : ℝ) 1,
          (∀ i, ρ' s i < 0) ∧ StrictAnti (ρ' s) ∧ (∀ i, (pTilde (n - 1) s).IsRoot (ρ' s i))) →
        (∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ k : Fin (n - 1),
          ρ s ⟨k.val + 1, by omega⟩ < ρ' 1 k ∧ ρ' 1 k < ρ s ⟨k.val, by omega⟩) ∧
        (∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ k : Fin (n - 1),
          ρ s ⟨k.val + 1, by omega⟩ < ρ' s k ∧ ρ' s k < ρ s ⟨k.val, by omega⟩)) := by
  intro n
  induction n using 𝔤                       with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1
      let ρ : ℝ → Fin 1 → ℝ := fun s _ => -s
      refine ⟨ρ, fun s hs => ?_, fun i s₁ hs₁ s₂ hs₂ hlt => ?_, fun hn2 => by omega⟩
      · refine ⟨fun _ => neg_lt_zero.mpr hs.1, fun i j hij => by
          exfalso; have := i.isLt; have := j.isLt; omega, fun _ => ?_⟩
        rw [𝓂                , eval_pTilde, 𝒞                    , 𝒞                    ,
          𝒸                    ]
        simp [ρ]
      · dsimp [ρ]; linarith
    · have hn2 : 2 ≤ n := by omega
      have hnm1 : 1 ≤ n - 1 := by omega
      rcases ih (n - 1) (by omega) hnm1 with ⟨ρ', hρ'_props, hρ'_dec, hρ'_inter⟩
      have h1_Ioc : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
      have hsign_at_1 : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ k : Fin (n - 1),
          0 < (-1 : ℝ) ^ (k.val + 1) * (pTilde n s).eval (ρ' 1 k) := by
        intro s hs k
        let y : ℝ := ρ' 1 k
        let g : ℝ → ℝ := fun t => (-1 : ℝ) ^ (k.val + 1) * (pTilde n t).eval y
        have hg0 : g 0 = 0 := by
          dsimp [g]
          rw [pTilde_zero_s hn, 𝒶                  , 𝒶                  , 𝒻                ,
            𝓁                ]
          have hr0 : (pPoly (n - 1)).IsRoot y := (hρ'_props 1 h1_Ioc).2.2 k
          rw [hr0.eq_zero, mul_zero, mul_zero]
        have hg_cont : Continuous g :=
          continuous_const.mul (continuous_eval_pTilde_s n y)
        have hg_mono : StrictMonoOn g (Set.Icc 0 s) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc 0 s) hg_cont.continuousOn fun t ht => ?_
          rw [interior_Icc] at ht
          have ht_Ioc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2.le hs.2⟩
          have hd : deriv g t = (-1 : ℝ) ^ (k.val + 1) * ((n : ℝ) * (pTilde (n - 1) t).eval y) :=
            ((hasDerivAt_eval_pTilde_s hn y t).const_mul ((-1 : ℝ) ^ (k.val + 1))).deriv
          rw [hd, mul_left_comm]
          refine mul_pos (by positivity : (0 : ℝ) < n) ?_
          have hlead_t : 0 < (pTilde (n - 1) t).coeff (n - 1) := by
            rw [coeff_pTilde_self]
            exact 𝒰.mpr            (𝒱                 (n - 1))
          have hev_t := eval_eq_lead_mul_prod (natDegree_pTilde (n - 1) t) hlead_t.ne'
            (hρ'_props t ht_Ioc).2.1.injective (hρ'_props t ht_Ioc).2.2 y
          rw [hev_t, mul_left_comm]
          refine mul_pos hlead_t (sign_prod_of_split (by omega : k.val + 1 ≤ n - 1) ?_ ?_)
          · intro i hi
            have hle : ρ' t k ≤ ρ' t i :=
              (hρ'_props t ht_Ioc).2.1.antitone (show i ≤ k from by change i.val ≤ k.val; omega)
            have hts : t < 1 := lt_of_lt_of_le ht.2 hs.2
            have hlt_s : ρ' 1 k < ρ' t k := hρ'_dec k ht_Ioc h1_Ioc hts
            linarith
          · intro i hi
            have hn3 : 3 ≤ n := by have := i.isLt; omega
            have hnm2 : 1 ≤ n - 2 := by omega
            rcases ih (n - 2) (by omega) hnm2 with ⟨ρ'', hρ''_props, _, _⟩
            have hinter_t := (hρ'_inter (by omega : 2 ≤ n - 1) ρ'' hρ''_props).1 t ht_Ioc ⟨k.val, by omega⟩
            have hinter_1 := (hρ'_inter (by omega : 2 ≤ n - 1) ρ'' hρ''_props).1 1 h1_Ioc ⟨k.val, by omega⟩
            have hle : ρ' t i ≤ ρ' t ⟨k.val + 1, by omega⟩ :=
              (hρ'_props t ht_Ioc).2.1.antitone
                (show (⟨k.val + 1, by omega⟩ : Fin (n - 1)) ≤ i from by change k.val + 1 ≤ i.val; omega)
            linarith [hinter_t.1, hinter_1.2]
        have hgt : g 0 < g s := hg_mono (𝔒.mpr                hs.1.le) (𝔏.mpr                 hs.1.le) hs.1
        rwa [hg0] at hgt
      have hex_rho : ∀ s : ℝ, s ∈ Set.Ioc (0 : ℝ) 1 → ∃ r : Fin n → ℝ,
          (∀ i, r i < 0) ∧ StrictAnti r ∧ (∀ i, (pTilde n s).IsRoot (r i)) ∧
          (∀ k : Fin (n - 1), r ⟨k.val + 1, by omega⟩ < ρ' 1 k ∧ ρ' 1 k < r ⟨k.val, by omega⟩) := by
        intro s hs
        have hlead_s : 0 < (pTilde n s).coeff n := by
          rw [coeff_pTilde_self]
          exact 𝒰.mpr            (𝒱                 n)
        have hp0 : 0 < (pTilde n s).eval 0 := by
          rw [eval_pTilde_zero_y]
          exact pow_pos hs.1 n
        exact exists_interlacing_roots_from_signs hn2 (natDegree_pTilde n s) hlead_s
          (hρ'_props 1 h1_Ioc).1 (hρ'_props 1 h1_Ioc).2.1 hp0 (hsign_at_1 s hs)
      classical
      let ρ : ℝ → Fin n → ℝ := fun s =>
        if hs : s ∈ Set.Ioc (0 : ℝ) 1 then Classical.choose (hex_rho s hs) else 0
      have hρ_props : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
          (∀ i, ρ s i < 0) ∧ StrictAnti (ρ s) ∧ (∀ i, (pTilde n s).IsRoot (ρ s i)) := by
        intro s hs
        have hspec := Classical.choose_spec (hex_rho s hs)
        dsimp [ρ]
        rw [dif_pos hs]
        exact ⟨hspec.1, hspec.2.1, hspec.2.2.1⟩
      have hρ_inter1 : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ k : Fin (n - 1),
          ρ s ⟨k.val + 1, by omega⟩ < ρ' 1 k ∧ ρ' 1 k < ρ s ⟨k.val, by omega⟩ := by
        intro s hs k
        have hspec := Classical.choose_spec (hex_rho s hs)
        dsimp [ρ]
        rw [dif_pos hs]
        exact hspec.2.2.2 k
      have hsign_at_s : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ k : Fin (n - 1),
          0 < (-1 : ℝ) ^ (k.val + 1) * (pTilde n s).eval (ρ' s k) := by
        intro s hs k
        let y : ℝ := ρ' s k
        let g : ℝ → ℝ := fun t => (-1 : ℝ) ^ (k.val + 1) * (pTilde n t).eval y
        have hg0_nonneg : 0 ≤ g 0 := by
          dsimp [g]
          rw [pTilde_zero_s hn, 𝒶                  , 𝒶                  , 𝒻                ,
            𝓁                ]
          by_cases hs1 : s = 1
          · subst hs1
            have hr0 : (pPoly (n - 1)).IsRoot y := (hρ'_props 1 h1_Ioc).2.2 k
            rw [hr0.eq_zero, mul_zero, mul_zero]
          · have hs_lt : s < 1 := lt_of_le_of_ne hs.2 hs1
            have hy_neg : y < 0 := (hρ'_props s hs).1 k
            have heq : (-1 : ℝ) ^ (k.val + 1) * ((n : ℝ) * y * (pPoly (n - 1)).eval y) =
                ((n : ℝ) * (-y)) * ((-1 : ℝ) ^ k.val * (pPoly (n - 1)).eval y) := by
              rw [pow_succ]; ring
            rw [heq]
            have hny_pos : 0 < (n : ℝ) * (-y) := mul_pos (by positivity) (neg_pos.mpr hy_neg)
            refine (mul_pos hny_pos ?_).le
            have hlead_1 : 0 < (pPoly (n - 1)).coeff (n - 1) := by
              rw [pPoly, coeff_pTilde_self]
              exact 𝒰.mpr            (𝒱                 (n - 1))
            have hev_1 := eval_eq_lead_mul_prod (natDegree_pTilde (n - 1) 1) hlead_1.ne'
              (hρ'_props 1 h1_Ioc).2.1.injective (hρ'_props 1 h1_Ioc).2.2 y
            rw [pPoly] at hlead_1 ⊢
            rw [hev_1, mul_left_comm]
            refine mul_pos hlead_1 (sign_prod_of_split (by omega : k.val ≤ n - 1) ?_ ?_)
            · intro i hi
              have hn3 : 3 ≤ n := by have := k.isLt; omega
              have hnm2 : 1 ≤ n - 2 := by omega
              rcases ih (n - 2) (by omega) hnm2 with ⟨ρ'', hρ''_props, _, _⟩
              have hinter_s := (hρ'_inter (by omega : 2 ≤ n - 1) ρ'' hρ''_props).1 s hs ⟨k.val - 1, by omega⟩
              have hinter_1 := (hρ'_inter (by omega : 2 ≤ n - 1) ρ'' hρ''_props).1 1 h1_Ioc ⟨k.val - 1, by omega⟩
              have hle : ρ' 1 ⟨k.val - 1, by omega⟩ ≤ ρ' 1 i :=
                (hρ'_props 1 h1_Ioc).2.1.antitone
                  (show i ≤ ⟨k.val - 1, by omega⟩ from by change i.val ≤ k.val - 1; omega)
              have hidx_s : (⟨(k.val - 1) + 1, by omega⟩ : Fin (n - 1)) = k := by
                ext; dsimp; omega
              rw [hidx_s] at hinter_s
              linarith [hinter_s.1, hinter_1.2]
            · intro i hi
              have hle : ρ' 1 i ≤ ρ' 1 k :=
                (hρ'_props 1 h1_Ioc).2.1.antitone (show k ≤ i from by change k.val ≤ i.val; omega)
              have hlt_s : ρ' 1 k < y := hρ'_dec k hs h1_Ioc hs_lt
              linarith
        have hg_cont : Continuous g :=
          continuous_const.mul (continuous_eval_pTilde_s n y)
        have hg_mono : StrictMonoOn g (Set.Icc 0 s) := by
          refine strictMonoOn_of_deriv_pos (convex_Icc 0 s) hg_cont.continuousOn fun t ht => ?_
          rw [interior_Icc] at ht
          have ht_Ioc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, le_trans ht.2.le hs.2⟩
          have hd : deriv g t = (-1 : ℝ) ^ (k.val + 1) * ((n : ℝ) * (pTilde (n - 1) t).eval y) :=
            ((hasDerivAt_eval_pTilde_s hn y t).const_mul ((-1 : ℝ) ^ (k.val + 1))).deriv
          rw [hd, mul_left_comm]
          refine mul_pos (by positivity : (0 : ℝ) < n) ?_
          have hlead_t : 0 < (pTilde (n - 1) t).coeff (n - 1) := by
            rw [coeff_pTilde_self]
            exact 𝒰.mpr            (𝒱                 (n - 1))
          have hev_t := eval_eq_lead_mul_prod (natDegree_pTilde (n - 1) t) hlead_t.ne'
            (hρ'_props t ht_Ioc).2.1.injective (hρ'_props t ht_Ioc).2.2 y
          rw [hev_t, mul_left_comm]
          refine mul_pos hlead_t (sign_prod_of_split (by omega : k.val + 1 ≤ n - 1) ?_ ?_)
          · intro i hi
            have hle : ρ' t k ≤ ρ' t i :=
              (hρ'_props t ht_Ioc).2.1.antitone (show i ≤ k from by change i.val ≤ k.val; omega)
            have hlt_s : y < ρ' t k := hρ'_dec k ht_Ioc hs ht.2
            linarith
          · intro i hi
            have hn3 : 3 ≤ n := by have := i.isLt; omega
            have hnm2 : 1 ≤ n - 2 := by omega
            rcases ih (n - 2) (by omega) hnm2 with ⟨ρ'', hρ''_props, _, _⟩
            have hinter_t := (hρ'_inter (by omega : 2 ≤ n - 1) ρ'' hρ''_props).1 t ht_Ioc ⟨k.val, by omega⟩
            have hinter_s := (hρ'_inter (by omega : 2 ≤ n - 1) ρ'' hρ''_props).1 s hs ⟨k.val, by omega⟩
            have hle : ρ' t i ≤ ρ' t ⟨k.val + 1, by omega⟩ :=
              (hρ'_props t ht_Ioc).2.1.antitone
                (show (⟨k.val + 1, by omega⟩ : Fin (n - 1)) ≤ i from by change k.val + 1 ≤ i.val; omega)
            linarith [hinter_t.1, hinter_s.2]
        have hgt : g 0 < g s := hg_mono (𝔒.mpr                hs.1.le) (𝔏.mpr                 hs.1.le) hs.1
        linarith
      have hρ_inter_s : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ k : Fin (n - 1),
          ρ s ⟨k.val + 1, by omega⟩ < ρ' s k ∧ ρ' s k < ρ s ⟨k.val, by omega⟩ := by
        intro s hs
        have hlead_s : 0 < (pTilde n s).coeff n := by
          rw [coeff_pTilde_self]
          exact 𝒰.mpr            (𝒱                 n)
        have hp0 : 0 < (pTilde n s).eval 0 := by
          rw [eval_pTilde_zero_y]
          exact pow_pos hs.1 n
        rcases exists_interlacing_roots_from_signs hn2 (natDegree_pTilde n s) hlead_s
            (hρ'_props s hs).1 (hρ'_props s hs).2.1 hp0 (hsign_at_s s hs) with
          ⟨z, _, hz_anti, hz_root, hz_inter⟩
        have hz_eq : z = ρ s :=
          roots_unique_of_strictAnti (natDegree_pTilde n s) hlead_s.ne' hz_anti
            (hρ_props s hs).2.1 hz_root (hρ_props s hs).2.2
        rwa [← hz_eq]
      have hρ_dec : ∀ i : Fin n, StrictAntiOn (fun s => ρ s i) (Set.Ioc (0 : ℝ) 1) :=
        pTilde_roots_strictAntiOn hn2 (fun s hs => (hρ'_props s hs).2.1)
          (fun s hs => (hρ'_props s hs).2.2) (fun s hs => (hρ_props s hs).2.1)
          (fun s hs => (hρ_props s hs).2.2) hρ_inter_s
      refine ⟨ρ, hρ_props, hρ_dec, fun _ ρ_any hρ_any_props => ?_⟩
      have h_eq : ∀ s ∈ Set.Ioc (0 : ℝ) 1, ρ_any s = ρ' s := by
        intro s hs
        have hlead_s : (pTilde (n - 1) s).coeff (n - 1) ≠ 0 := by
          rw [coeff_pTilde_self]
          exact 𝒢.mpr                (𝒥                     (n - 1))
        exact roots_unique_of_strictAnti (natDegree_pTilde (n - 1) s) hlead_s
          (hρ_any_props s hs).2.1 (hρ'_props s hs).2.1
          (hρ_any_props s hs).2.2 (hρ'_props s hs).2.2
      refine ⟨fun s hs k => ?_, fun s hs k => ?_⟩
      · rw [h_eq 1 h1_Ioc]
        exact hρ_inter1 s hs k
      · rw [h_eq s hs]
        exact hρ_inter_s s hs k

lemma exists_pPoly_interlacing_roots :
    ∀ n : ℕ, 1 ≤ n → ∃ r : Fin n → ℝ,
      (∀ i, r i < 0) ∧
      StrictAnti r ∧
      (∀ i, (pPoly n).IsRoot (r i)) ∧
      (∀ (hn2 : 2 ≤ n),
        ∀ r' : Fin (n - 1) → ℝ,
          (∀ i, r' i < 0) → StrictAnti r' → (∀ i, (pPoly (n - 1)).IsRoot (r' i)) →
          ∀ k : Fin (n - 1), r ⟨k.val + 1, by omega⟩ < r' k ∧ r' k < r ⟨k.val, by omega⟩) := by
  intro n hn
  have h1_Ioc : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  rcases exists_pTilde_roots_family n hn with ⟨ρ, hρ_props, _, hρ_inter⟩
  refine ⟨ρ 1, (hρ_props 1 h1_Ioc).1, (hρ_props 1 h1_Ioc).2.1, (hρ_props 1 h1_Ioc).2.2, ?_⟩
  intro hn2 r' hr'_neg hr'_anti hr'_root k
  rcases exists_pTilde_roots_family (n - 1) (by omega) with ⟨ρ', hρ'_props, _, _⟩
  have hlead_1 : (pPoly (n - 1)).coeff (n - 1) ≠ 0 := by
    rw [pPoly, coeff_pTilde_self]
    exact 𝒢.mpr                (𝒥                     (n - 1))
  have hr'_eq : r' = ρ' 1 :=
    roots_unique_of_strictAnti (natDegree_pTilde (n - 1) 1) hlead_1 hr'_anti
      (hρ'_props 1 h1_Ioc).2.1 hr'_root (hρ'_props 1 h1_Ioc).2.2
  rw [hr'_eq]
  exact (hρ_inter hn2 ρ' hρ'_props).1 1 h1_Ioc k



lemma pTilde_eval_shift {n : ℕ} (hn : 1 ≤ n) (s y : ℝ) :
    (pTilde n s).eval y = s ^ n + (n : ℝ) * y * (pTilde (n - 1) (s + 1)).eval y := by
  rw [eval_pTilde, 𝒽                     ]
  have hfac0 : (n.factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     n)
  have h0 : (n.factorial : ℝ) / ((n - 0).factorial : ℝ) * (s + (0 : ℕ)) ^ (n - 0) * y ^ 0 =
      s ^ n := by
    simp [div_self hfac0]
  rw [h0, add_comm]
  congr 1
  rw [eval_pTilde, 𝓑             ]
  have hr : (n - 1) + 1 = n := by omega
  conv_rhs => rw [hr]
  refine 𝒳                rfl fun j hj => ?_
  rw [𝒴               ] at hj
  have hsub : n - (j + 1) = (n - 1) - j := by omega
  have hfac : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (𝒾                      (by omega : n ≠ 0)).symm
  have hadd : s + ((j + 1 : ℕ) : ℝ) = (s + 1) + (j : ℝ) := by
    push_cast; ring
  have hpow : y ^ (j + 1) = y * y ^ j := by rw [pow_succ']
  rw [hsub, hfac, hadd, hpow]
  ring

lemma eval_pPoly_two (y : ℝ) : (pPoly 2).eval y = 1 + 4 * y + 2 * y ^ 2 := by
  rw [pPoly, eval_pTilde, 𝒞                    , 𝒞                    ,
    𝒞                    , 𝒸                    ]
  norm_num [𝒷            ]

lemma eval_pPoly_three (y : ℝ) :
    (pPoly 3).eval y = 1 + 12 * y + 18 * y ^ 2 + 6 * y ^ 3 := by
  rw [pPoly, eval_pTilde, 𝒞                    , 𝒞                    ,
    𝒞                    , 𝒞                    , 𝒸                    ]
  norm_num [𝒷            ]

lemma eval_pTilde_three_two (y : ℝ) :
    (pTilde 3 2).eval y = 8 + 27 * y + 24 * y ^ 2 + 6 * y ^ 3 := by
  rw [eval_pTilde, 𝒞                    , 𝒞                    ,
    𝒞                    , 𝒞                    , 𝒸                    ]
  norm_num [𝒷            ]

lemma pPoly_eval_root_gt_one_three (r' : Fin 2 → ℝ)
    (hr'_anti : StrictAnti r') (hr'_root : ∀ i, (pPoly 2).IsRoot (r' i))
    (k : Fin 2) (hpar : (-1 : ℝ) ^ (k.val + 1) = (-1 : ℝ) ^ 3) :
    1 < (-1 : ℝ) ^ (k.val + 1) * (pPoly 3).eval (r' k) := by
  have hk0 : k = ⟨0, by decide⟩ := by
    ext
    have hk_lt := k.isLt
    interval_cases hk : k.val
    · rfl
    · norm_num at hpar
  rw [hk0]
  have hr0 : (pPoly 2).eval (r' ⟨0, by decide⟩) = 0 := (hr'_root ⟨0, by decide⟩).eq_zero
  have hr1 : (pPoly 2).eval (r' ⟨1, by decide⟩) = 0 := (hr'_root ⟨1, by decide⟩).eq_zero
  rw [eval_pPoly_two] at hr0 hr1
  have hlt : r' ⟨1, by decide⟩ < r' ⟨0, by decide⟩ :=
    hr'_anti (show (⟨0, by decide⟩ : Fin 2) < ⟨1, by decide⟩ by decide)
  have hdiff : (r' ⟨0, by decide⟩ - r' ⟨1, by decide⟩) *
      (4 + 2 * (r' ⟨0, by decide⟩ + r' ⟨1, by decide⟩)) = 0 := by
    linarith [show (1 + 4 * r' ⟨0, by decide⟩ + 2 * r' ⟨0, by decide⟩ ^ 2) -
        (1 + 4 * r' ⟨1, by decide⟩ + 2 * r' ⟨1, by decide⟩ ^ 2) =
      (r' ⟨0, by decide⟩ - r' ⟨1, by decide⟩) *
        (4 + 2 * (r' ⟨0, by decide⟩ + r' ⟨1, by decide⟩)) by ring]
  have hsum : r' ⟨0, by decide⟩ + r' ⟨1, by decide⟩ = -2 := by
    have hpos : r' ⟨0, by decide⟩ - r' ⟨1, by decide⟩ ≠ 0 := by linarith
    linarith [(mul_eq_zero.mp hdiff).resolve_left hpos]
  have hgt_neg1 : -1 < r' ⟨0, by decide⟩ := by linarith
  have hsq : (r' ⟨0, by decide⟩ + 1) ^ 2 = 1 / 2 := by linarith
  have hgt : -1 / 3 < r' ⟨0, by decide⟩ := by nlinarith
  have hid : (pPoly 3).eval (r' ⟨0, by decide⟩) =
      (3 * r' ⟨0, by decide⟩ + 3) * (1 + 4 * r' ⟨0, by decide⟩ + 2 * r' ⟨0, by decide⟩ ^ 2) -
        2 - 3 * r' ⟨0, by decide⟩ := by
    rw [eval_pPoly_three]; ring
  rw [hid, hr0, mul_zero, zero_sub]
  simp only [zero_add, pow_one, neg_one_mul]
  linarith

lemma pPoly_eval_root_gt_one_four (r' : Fin 3 → ℝ)
    (hr'_anti : StrictAnti r') (hr'_root : ∀ i, (pPoly 3).IsRoot (r' i))
    (k : Fin 3) (hpar : (-1 : ℝ) ^ (k.val + 1) = (-1 : ℝ) ^ 4) :
    1 < (-1 : ℝ) ^ (k.val + 1) * (pPoly 4).eval (r' k) := by
  have hk1 : k = ⟨1, by decide⟩ := by
    ext
    have hk_lt := k.isLt
    interval_cases hk : k.val
    · norm_num at hpar
    · rfl
    · norm_num at hpar
  rw [hk1]
  have hcont : Continuous (fun y : ℝ => (pPoly 3).eval y) := 𝓍                     (pPoly 3)
  have hm3 : (pPoly 3).eval (-3) = -35 := by rw [eval_pPoly_three]; norm_num
  have hm1 : (pPoly 3).eval (-1) = 1 := by rw [eval_pPoly_three]; norm_num
  have hm7 : (pPoly 3).eval (-7 / 10 : ℝ) = -319 / 500 := by rw [eval_pPoly_three]; norm_num
  have h0 : (pPoly 3).eval 0 = 1 := by rw [eval_pPoly_three]; norm_num
  have hz2 : ∃ y ∈ Set.Ioo (-3 : ℝ) (-1), (pPoly 3).eval y = 0 :=
    exists_root_Ioo_of_opposite_sign hcont (by norm_num) (m := 2) (by rw [hm3]; norm_num)
      (by rw [hm1]; norm_num)
  have hz1 : ∃ y ∈ Set.Ioo (-1 : ℝ) (-7 / 10), (pPoly 3).eval y = 0 :=
    exists_root_Ioo_of_opposite_sign hcont (by norm_num) (m := 1) (by rw [hm1]; norm_num)
      (by rw [hm7]; norm_num)
  have hz0 : ∃ y ∈ Set.Ioo (-7 / 10 : ℝ) 0, (pPoly 3).eval y = 0 :=
    exists_root_Ioo_of_opposite_sign hcont (by norm_num) (m := 0) (by rw [hm7]; norm_num)
      (by rw [h0]; norm_num)
  rcases hz2 with ⟨z2, hz2_mem, hz2_root⟩
  rcases hz1 with ⟨z1, hz1_mem, hz1_root⟩
  rcases hz0 with ⟨z0, hz0_mem, hz0_root⟩
  let z : Fin 3 → ℝ := ![z0, z1, z2]
  have hz_anti : StrictAnti z := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [z] at hij ⊢ <;>
      linarith [hz2_mem.1, hz2_mem.2, hz1_mem.1, hz1_mem.2, hz0_mem.1, hz0_mem.2]
  have hz_root : ∀ i, (pPoly 3).IsRoot (z i) := by
    intro i
    fin_cases i
    · simpa [z, 𝓂                ] using hz0_root
    · simpa [z, 𝓂                ] using hz1_root
    · simpa [z, 𝓂                ] using hz2_root
  have hlead3 : (pPoly 3).coeff 3 ≠ 0 := by
    rw [pPoly, coeff_pTilde_self]
    exact 𝒢.mpr                (𝒥                     3)
  have hr_eq : r' = z :=
    roots_unique_of_strictAnti (natDegree_pTilde 3 1) hlead3 hr'_anti hz_anti hr'_root hz_root
  have hr1_mem : r' ⟨1, by decide⟩ ∈ Set.Ioo (-1 : ℝ) (-7 / 10) := by
    rw [hr_eq]; exact hz1_mem
  have hshift := pTilde_eval_shift (by decide : 1 ≤ 4) 1 (r' ⟨1, by decide⟩)
  change (pPoly 4).eval (r' ⟨1, by decide⟩) =
    (1 : ℝ) ^ 4 + (4 : ℝ) * r' ⟨1, by decide⟩ * (pTilde 3 (1 + 1)).eval (r' ⟨1, by decide⟩) at hshift
  have h12 : (1 : ℝ) + 1 = 2 := by norm_num
  rw [h12, one_pow] at hshift
  have hdiff : (pTilde 3 2).eval (r' ⟨1, by decide⟩) - (pPoly 3).eval (r' ⟨1, by decide⟩) =
      6 * (r' ⟨1, by decide⟩ + 1) * (r' ⟨1, by decide⟩ + 7 / 10) +
        (24 / 5 * r' ⟨1, by decide⟩ + 14 / 5) := by
    rw [eval_pTilde_three_two, eval_pPoly_three]
    ring
  have hr1_zero : (pPoly 3).eval (r' ⟨1, by decide⟩) = 0 := (hr'_root ⟨1, by decide⟩).eq_zero
  have hprod_neg : 6 * (r' ⟨1, by decide⟩ + 1) * (r' ⟨1, by decide⟩ + 7 / 10) < 0 := by
    nlinarith [hr1_mem.1, hr1_mem.2]
  have hlin_neg : 24 / 5 * r' ⟨1, by decide⟩ + 14 / 5 < 0 := by linarith [hr1_mem.2]
  have hp32_neg : (pTilde 3 2).eval (r' ⟨1, by decide⟩) < 0 := by linarith
  have hp4_gt : 1 < (pPoly 4).eval (r' ⟨1, by decide⟩) := by
    nlinarith [hr1_mem.2, hp32_neg, hshift]
  simpa using hp4_gt

lemma alternating_sum_nonneg :
    ∀ m : ℕ, ∀ b : ℕ → ℝ, (∀ i < m, 0 ≤ b i) → (∀ i, i + 1 < m → b (i + 1) ≤ b i) →
      0 ≤ ∑ i ∈ 𝒦            m, (-1 : ℝ) ^ i * b i := by
  intro m
  induction m using 𝔤                       with
  | h m ih =>
    intro b hb_nonneg hb_anti
    rcases m with _ | _ | m
    · simp
    · simpa using hb_nonneg 0 (by omega)
    · rw [𝒽                     , 𝒽                     ]
      have htail : 0 ≤ ∑ i ∈ 𝒦            m, (-1 : ℝ) ^ i * b (i + 2) :=
        ih m (by omega) (fun i => b (i + 2))
          (fun i hi => hb_nonneg (i + 2) (by omega))
          (fun i hi => hb_anti (i + 2) (by omega))
      have hsign : ∑ i ∈ 𝒦            m, (-1 : ℝ) ^ (i + 1 + 1) * b (i + 1 + 1) =
          ∑ i ∈ 𝒦            m, (-1 : ℝ) ^ i * b (i + 2) := by
        refine 𝒳                rfl fun i _ => ?_
        have hpow : (-1 : ℝ) ^ (i + 1 + 1) = (-1 : ℝ) ^ i := by
          rw [show i + 1 + 1 = i + 2 by omega, pow_add]; norm_num
        rw [hpow]
      rw [hsign]
      have h01 : b 1 ≤ b 0 := hb_anti 0 (by omega)
      simp only [pow_zero, one_mul, zero_add, pow_one, neg_one_mul]
      linarith

lemma alternating_sum_pos {m : ℕ} (hm : 1 ≤ m) {b : ℕ → ℝ} (hb_pos : 0 < b 0)
    (hb_nonneg : ∀ i < m, 0 ≤ b i) (hb_anti : ∀ i, i + 1 < m → b (i + 1) ≤ b i)
    (h01 : 2 ≤ m → b 1 < b 0) :
    0 < ∑ i ∈ 𝒦            m, (-1 : ℝ) ^ i * b i := by
  rcases m with _ | _ | m
  · omega
  · simpa using hb_pos
  · rw [𝒽                     , 𝒽                     ]
    have htail : 0 ≤ ∑ i ∈ 𝒦            m, (-1 : ℝ) ^ i * b (i + 2) :=
      alternating_sum_nonneg m (fun i => b (i + 2))
        (fun i hi => hb_nonneg (i + 2) (by omega))
        (fun i hi => hb_anti (i + 2) (by omega))
    have hsign : ∑ i ∈ 𝒦            m, (-1 : ℝ) ^ (i + 1 + 1) * b (i + 1 + 1) =
        ∑ i ∈ 𝒦            m, (-1 : ℝ) ^ i * b (i + 2) := by
      refine 𝒳                rfl fun i _ => ?_
      have hpow : (-1 : ℝ) ^ (i + 1 + 1) = (-1 : ℝ) ^ i := by
        rw [show i + 1 + 1 = i + 2 by omega, pow_add]; norm_num
      rw [hpow]
    rw [hsign]
    have hlt := h01 (by omega)
    simp only [pow_zero, one_mul, zero_add, pow_one, neg_one_mul]
    linarith

private noncomputable def pCoeff (m j : ℕ) : ℝ :=
  (m.factorial : ℝ) / ((m - j).factorial : ℝ) * ((j : ℝ) + 1) ^ (m - j)

private noncomputable def aCoeff (n j : ℕ) : ℝ :=
  pCoeff n j - if j ≤ n - 1 then 2 * pCoeff (n - 1) j else 0

private lemma pCoeff_nonneg (m j : ℕ) : 0 ≤ pCoeff m j := by
  dsimp [pCoeff]
  positivity

private lemma cast_factorial_sub_succ (a b : ℕ) (h : b < a) :
    ((a - b).factorial : ℝ) = ((a - b : ℕ) : ℝ) * ((a - (b + 1)).factorial : ℝ) := by
  have h1 : a - b = (a - (b + 1)).succ := by omega
  rw [h1, 𝓣                 , 𝔎           ]

private lemma pCoeff_step_le {n : ℕ} (hn : 4 ≤ n) {j : ℕ} (hj1 : 2 ≤ j) (hj2 : j + 1 ≤ n - 1) :
    pCoeff (n - 1) (j + 1) * (5 / (4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2))) ≤
      pCoeff (n - 1) j := by
  dsimp [pCoeff]
  have hfac_pos : (0 : ℝ) < ((n - 2 - j).factorial : ℝ) :=
    𝒰.mpr            (𝒱                 _)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := 𝒰.mpr            (by omega)
  have hpow2_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 2) := by positivity
  have hsub1 : n - 1 - (j + 1) = n - 2 - j := by omega
  have hsub2 : n - 1 - j = (n - 2 - j) + 1 := by omega
  have hfac_step : ((n - 1 - j).factorial : ℝ) =
      ((n - 1 - j : ℕ) : ℝ) * ((n - 2 - j).factorial : ℝ) := by
    simpa [show n - 1 - (j + 1) = n - 2 - j by omega] using
      cast_factorial_sub_succ (n - 1) j (by omega)
  have hnj_pos : (0 : ℝ) < ((n - 1 - j : ℕ) : ℝ) := 𝒰.mpr            (by omega)
  rw [hsub1, hfac_step]
  have hadd1 : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
  rw [hadd1]
  have hj2_pow : ((j : ℝ) + 2) ^ (n - 2 - j) ≤
      (2 : ℝ) ^ (n - 2 - j) * ((j : ℝ) + 1) ^ (n - 2 - j) := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
    linarith
  have h2split : (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ j * (2 : ℝ) ^ (n - 2 - j) := by
    rw [← pow_add]
    congr 1
    omega
  have hpows : ((j : ℝ) + 1) ^ (n - 1 - j) =
      ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (n - 2 - j) := by
    rw [hsub2, pow_succ']
  have hnj_le : ((n - 1 - j : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n - 1 - j ≤ n - 1)
  have h2j_ge : (4 : ℝ) ≤ (2 : ℝ) ^ j := by
    have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj1
    norm_num at this
    exact this
  have hL : ((n - 1).factorial : ℝ) / ((n - 2 - j).factorial : ℝ) * ((j : ℝ) + 2) ^ (n - 2 - j) *
        (5 / (4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2))) =
      (((n - 1).factorial : ℝ) * ((j : ℝ) + 2) ^ (n - 2 - j) * 5) /
        (((n - 2 - j).factorial : ℝ) * (4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2))) := by ring
  have hR : ((n - 1).factorial : ℝ) / (((n - 1 - j : ℕ) : ℝ) * ((n - 2 - j).factorial : ℝ)) *
        ((j : ℝ) + 1) ^ (n - 1 - j) =
      (((n - 1).factorial : ℝ) * ((j : ℝ) + 1) ^ (n - 1 - j)) /
        (((n - 1 - j : ℕ) : ℝ) * ((n - 2 - j).factorial : ℝ)) := by ring
  rw [hL, hR, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    ((n - 1).factorial : ℝ) * ((j : ℝ) + 2) ^ (n - 2 - j) * 5 *
        (((n - 1 - j : ℕ) : ℝ) * ((n - 2 - j).factorial : ℝ))
      = ((n - 1).factorial : ℝ) * ((n - 2 - j).factorial : ℝ) *
          (5 * ((n - 1 - j : ℕ) : ℝ) * ((j : ℝ) + 2) ^ (n - 2 - j)) := by ring
    _ ≤ ((n - 1).factorial : ℝ) * ((n - 2 - j).factorial : ℝ) *
          (5 * ((n - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ (n - 2 - j) * ((j : ℝ) + 1) ^ (n - 2 - j))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hnj_le (by norm_num)) hj2_pow
          (by positivity) (by positivity)
    _ ≤ ((n - 1).factorial : ℝ) * ((n - 2 - j).factorial : ℝ) *
          (4 * ((n - 1 : ℕ) : ℝ) * ((2 : ℝ) ^ j * (2 : ℝ) ^ (n - 2 - j)) *
            (((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (n - 2 - j))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h5_le : 5 ≤ 4 * (2 : ℝ) ^ j * ((j : ℝ) + 1) := by
          have hj1_real : (1 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : 1 ≤ j + 1)
          nlinarith
        nlinarith [show (0 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2 - j) *
            ((j : ℝ) + 1) ^ (n - 2 - j) from by positivity]
    _ = ((n - 1).factorial : ℝ) * ((j : ℝ) + 1) ^ (n - 1 - j) *
          (((n - 2 - j).factorial : ℝ) * (4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2))) := by
        rw [← h2split, ← hpows]
        ring

private lemma aCoeff_j1_bound :
    ∀ n : ℕ, 4 ≤ n → 5 * ((n : ℝ) + 4) * (3 : ℝ) ^ (n - 3) < 8 * (4 : ℝ) ^ (n - 2) := by
  intro n hn
  induction n, hn using 𝓯                with
  | base => norm_num
  | succ k hk ih =>
    have hsub1 : k + 1 - 3 = (k - 3) + 1 := by omega
    have hsub2 : k + 1 - 2 = (k - 2) + 1 := by omega
    rw [hsub1, hsub2, pow_succ, pow_succ]
    have hlin : 3 * (((k + 1 : ℕ) : ℝ) + 4) ≤ 4 * ((k : ℝ) + 4) := by
      push_cast
      have hk_r : (4 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hpow3 : (0 : ℝ) ≤ (3 : ℝ) ^ (k - 3) := by positivity
    calc
      5 * (((k + 1 : ℕ) : ℝ) + 4) * ((3 : ℝ) ^ (k - 3) * 3)
        = 5 * (3 * (((k + 1 : ℕ) : ℝ) + 4)) * (3 : ℝ) ^ (k - 3) := by ring
      _ ≤ 5 * (4 * ((k : ℝ) + 4)) * (3 : ℝ) ^ (k - 3) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin (by norm_num)) hpow3
      _ = 4 * (5 * ((k : ℝ) + 4) * (3 : ℝ) ^ (k - 3)) := by ring
      _ < 4 * (8 * (4 : ℝ) ^ (k - 2)) := by linarith
      _ = 8 * ((4 : ℝ) ^ (k - 2) * 4) := by ring

private lemma aCoeff_pos {n : ℕ} (hn : 4 ≤ n) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ n) :
    0 < aCoeff n j := by
  dsimp [aCoeff]
  by_cases hjn : j = n
  · subst hjn
    have hnot : ¬ (j ≤ j - 1) := by omega
    rw [if_neg hnot, sub_zero]
    dsimp [pCoeff]
    positivity
  · have hj_le : j ≤ n - 1 := by omega
    rw [if_pos hj_le]
    dsimp [pCoeff]
    have hsub : n - j = (n - 1 - j).succ := by omega
    have hfac1 : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      exact_mod_cast (𝒾                      (by omega : n ≠ 0)).symm
    have hfac2 : ((n - j).factorial : ℝ) =
        ((n - j : ℕ) : ℝ) * ((n - 1 - j).factorial : ℝ) := by
      simpa [show n - (j + 1) = n - 1 - j by omega] using
        cast_factorial_sub_succ n j (by omega)
    have hpow : ((j : ℝ) + 1) ^ (n - j) = ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (n - 1 - j) := by
      rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ']
    rw [hfac1, hfac2, hpow]
    have hnj_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := 𝒰.mpr            (by omega)
    have heq : (n : ℝ) * ((n - 1).factorial : ℝ) / (((n - j : ℕ) : ℝ) * ((n - 1 - j).factorial : ℝ)) *
          (((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (n - 1 - j)) -
        2 * (((n - 1).factorial : ℝ) / ((n - 1 - j).factorial : ℝ) * ((j : ℝ) + 1) ^ (n - 1 - j)) =
      ((n - 1).factorial : ℝ) / ((n - j).factorial : ℝ) * ((j : ℝ) + 1) ^ (n - 1 - j) *
        ((n : ℝ) * ((j : ℝ) + 1) - 2 * ((n - j : ℕ) : ℝ)) := by
      rw [hfac2]
      field_simp [hnj_pos.ne']
    rw [heq]
    have hlin : 0 < (n : ℝ) * ((j : ℝ) + 1) - 2 * ((n - j : ℕ) : ℝ) := by
      have hcast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by
        rw [𝓀            (by omega : j ≤ n)]
      rw [hcast]
      have hj_r : (1 : ℝ) ≤ j := by exact_mod_cast hj1
      have hn_r : (4 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hfac_n1 : (0 : ℝ) < ((n - 1).factorial : ℝ) / ((n - j).factorial : ℝ) := by positivity
    have hpow_pos : (0 : ℝ) < ((j : ℝ) + 1) ^ (n - 1 - j) := by positivity
    exact mul_pos (mul_pos hfac_n1 hpow_pos) hlin

private lemma aCoeff_step_lt {n : ℕ} (hn : 4 ≤ n) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + 1 ≤ n) :
    aCoeff n (j + 1) * (5 / (4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2))) < aCoeff n j := by
  let u : ℝ := 5 / (4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2))
  change aCoeff n (j + 1) * u < aCoeff n j
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := 𝒰.mpr            (by omega)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hfac_eq : ∀ m : ℕ, 1 ≤ m → m ≤ n - 1 →
      aCoeff n m = ((n - 1).factorial : ℝ) / ((n - m).factorial : ℝ) *
        ((m : ℝ) + 1) ^ (n - 1 - m) * ((n : ℝ) * ((m : ℝ) + 1) - 2 * ((n - m : ℕ) : ℝ)) := by
    intro m hm1 hm2
    dsimp [aCoeff, pCoeff]
    rw [if_pos hm2]
    have hsub : n - m = (n - 1 - m).succ := by omega
    have hfac1 : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      exact_mod_cast (𝒾                      (by omega : n ≠ 0)).symm
    have hfac2 : ((n - m).factorial : ℝ) =
        ((n - m : ℕ) : ℝ) * ((n - 1 - m).factorial : ℝ) := by
      simpa [show n - (m + 1) = n - 1 - m by omega] using
        cast_factorial_sub_succ n m (by omega)
    have hpow : ((m : ℝ) + 1) ^ (n - m) = ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (n - 1 - m) := by
      rw [show n - m = (n - 1 - m) + 1 by omega, pow_succ']
    have hnm_pos : (0 : ℝ) < ((n - m : ℕ) : ℝ) := 𝒰.mpr            (by omega)
    rw [hfac1, hfac2, hpow]
    field_simp [hnm_pos.ne']
  by_cases hj_one : j = 1
  · subst hj_one
    rw [hfac_eq 1 (le_rfl) (by omega), hfac_eq 2 (by decide) (by omega)]
    have hfac_ratio : ((n - 1).factorial : ℝ) / ((n - 2).factorial : ℝ) = ((n - 1 : ℕ) : ℝ) := by
      have hfac := cast_factorial_sub_succ (n - 1) 0 (by omega)
      simp only [𝓋           , zero_add] at hfac
      rw [show n - 1 - 1 = n - 2 by omega] at hfac
      have hne : ((n - 2).factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     _)
      rw [hfac, mul_div_cancel_right₀ _ hne]
    have hfac_self : ((n - 1).factorial : ℝ) / ((n - 1).factorial : ℝ) = 1 :=
      div_self (𝒢.mpr                (𝒥                     _))
    have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [𝓀            (by omega)]; norm_num
    have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [𝓀            (by omega)]; norm_num
    have hlin1 : (n : ℝ) * ((1 : ℝ) + 1) - 2 * ((n - 1 : ℕ) : ℝ) = 2 := by rw [hcast1]; ring
    have hlin2 : (n : ℝ) * ((2 : ℝ) + 1) - 2 * ((n - 2 : ℕ) : ℝ) = (n : ℝ) + 4 := by
      rw [hcast2]; ring
    have hpow2_eq : ((1 : ℝ) + 1) ^ (n - 1 - 1) = (2 : ℝ) ^ (n - 2) := by
      rw [show n - 1 - 1 = n - 2 by omega]; norm_num
    have hpow3_eq : ((2 : ℝ) + 1) ^ (n - 1 - 2) = (3 : ℝ) ^ (n - 3) := by
      rw [show n - 1 - 2 = n - 3 by omega]; norm_num
    push_cast
    rw [hfac_ratio, hfac_self, hlin1, hlin2, hpow2_eq, hpow3_eq, one_mul]
    have hbound := aCoeff_j1_bound n hn
    have hpow4 : (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ (n - 2) = (4 : ℝ) ^ (n - 2) := by
      rw [← mul_pow]; norm_num
    dsimp [u]
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := 𝒢.mpr                (by omega)
    have hL : ((n - 1 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3) * ((n : ℝ) + 4) *
          (5 / (4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2))) =
        (5 * ((n : ℝ) + 4) * (3 : ℝ) ^ (n - 3)) / (4 * (2 : ℝ) ^ (n - 2)) := by
      field_simp [hn1_ne]
    rw [hL, div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (2 : ℝ) ^ (n - 2))]
    calc
      5 * ((n : ℝ) + 4) * (3 : ℝ) ^ (n - 3) < 8 * (4 : ℝ) ^ (n - 2) := hbound
      _ = (2 : ℝ) ^ (n - 2) * 2 * (4 * (2 : ℝ) ^ (n - 2)) := by rw [← hpow4]; ring
  · by_cases hj_last : j + 1 = n
    · have hjeq : j = n - 1 := by omega
      subst hjeq
      have ha_n : aCoeff n n = (n.factorial : ℝ) := by
        dsimp [aCoeff, pCoeff]
        have hnot : ¬ (n ≤ n - 1) := by omega
        rw [if_neg hnot, sub_zero, 𝓪           , 𝔯                 , 𝓿           , div_one,
          pow_zero, mul_one]
      have heq_sub : n - (n - 1) = 1 := by omega
      rw [show n - 1 + 1 = n by omega, ha_n, hfac_eq (n - 1) (by omega) (le_rfl),
        heq_sub, 𝔴                , 𝓿           , div_one, 𝓪           , pow_zero, mul_one]
      have hcast_n1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [𝓀            (by omega)]; norm_num
      have hlin_n1 : (n : ℝ) * (((n - 1 : ℕ) : ℝ) + 1) - 2 * 1 = (n : ℝ) ^ 2 - 2 := by
        rw [hcast_n1]; ring
      have hfac_n : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
        exact_mod_cast (𝒾                      (by omega : n ≠ 0)).symm
      rw [hlin_n1, hfac_n]
      dsimp [u]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      have hn_r : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have h2pow : (4 : ℝ) ≤ (2 : ℝ) ^ (n - 2) := by
        have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ (n - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
        norm_num at this; exact this
      have hn_le_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 - 2 := by nlinarith
      have h5_lt : 5 < 4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2) := by
        rw [hcast_n1]; nlinarith
      have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := 𝒰.mpr            (𝒱                 _)
      calc
        (n : ℝ) * ((n - 1).factorial : ℝ) * 5
          = ((n - 1).factorial : ℝ) * ((n : ℝ) * 5) := by ring
        _ < ((n - 1).factorial : ℝ) * (((n : ℝ) ^ 2 - 2) * (4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2))) := by
            refine mul_lt_mul_of_pos_left ?_ hfac_pos
            nlinarith
        _ = ((n - 1).factorial : ℝ) * ((n : ℝ) ^ 2 - 2) * (4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2)) := by
            ring
    · have hj2_ge : 2 ≤ j := by omega
      have hj1_le : j + 1 ≤ n - 1 := by omega
      rw [hfac_eq j hj1 (by omega), hfac_eq (j + 1) (by omega) hj1_le]
      have hsub1 : n - 1 - (j + 1) = n - 2 - j := by omega
      have hsub2 : n - 1 - j = (n - 2 - j) + 1 := by omega
      have hfac_j : ((n - j).factorial : ℝ) =
          ((n - j : ℕ) : ℝ) * ((n - (j + 1)).factorial : ℝ) :=
        cast_factorial_sub_succ n j (by omega)
      rw [hsub1, hfac_j]
      have hadd1 : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
      rw [hadd1]
      have hj2_pow : ((j : ℝ) + 2) ^ (n - 2 - j) ≤
          (2 : ℝ) ^ (n - 2 - j) * ((j : ℝ) + 1) ^ (n - 2 - j) := by
        rw [← mul_pow]
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        linarith
      have h2split : (2 : ℝ) ^ (n - 2) = (2 : ℝ) ^ j * (2 : ℝ) ^ (n - 2 - j) := by
        rw [← pow_add]; congr 1; omega
      have hpows : ((j : ℝ) + 1) ^ (n - 1 - j) =
          ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (n - 2 - j) := by
        rw [hsub2, pow_succ']
      have hcast_nj : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by rw [𝓀            (by omega)]
      have hcast_nj1 : ((n - (j + 1) : ℕ) : ℝ) = (n : ℝ) - ((j : ℝ) + 1) := by
        rw [𝓀            (by omega)]; push_cast; ring
      have hn_r : (4 : ℝ) ≤ n := by exact_mod_cast hn
      have hj_r : (2 : ℝ) ≤ j := by exact_mod_cast hj2_ge
      have hlin_a : (n : ℝ) * ((j : ℝ) + 1) - 2 * ((n - j : ℕ) : ℝ) =
          (n : ℝ) * (j : ℝ) - (n : ℝ) + 2 * (j : ℝ) := by
        rw [hcast_nj]; ring
      have hlin_b : (n : ℝ) * ((j : ℝ) + 2) - 2 * ((n - (j + 1) : ℕ) : ℝ) =
          (n : ℝ) * (j : ℝ) + 2 * (j : ℝ) + 2 := by
        rw [hcast_nj1]; ring
      rw [hlin_a, hlin_b]
      have hnj_ge_n : (n : ℝ) ≤ (n : ℝ) * (j : ℝ) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      have h3lin : (n : ℝ) * (j : ℝ) + 2 * (j : ℝ) + 2 ≤
          3 * ((n : ℝ) * (j : ℝ) - (n : ℝ) + 2 * (j : ℝ)) := by
        have h2j : (n : ℝ) ≤ (n : ℝ) * (2 * (j : ℝ) - 3) :=
          le_mul_of_one_le_right (by positivity) (by linarith)
        linarith
      have hnj_le : ((n - j : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - j ≤ n - 1)
      have h2j_ge : (4 : ℝ) ≤ (2 : ℝ) ^ j := by
        have : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ j := pow_le_pow_right₀ (by norm_num) hj2_ge
        norm_num at this; exact this
      dsimp [u]
      have hfac_n1_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := 𝒰.mpr            (𝒱                 _)
      have hfac_rem_pos : (0 : ℝ) < ((n - (j + 1)).factorial : ℝ) :=
        𝒰.mpr            (𝒱                 _)
      have hnj_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := 𝒰.mpr            (by omega)
      have hL : ((n - 1).factorial : ℝ) / ((n - (j + 1)).factorial : ℝ) * ((j : ℝ) + 2) ^ (n - 2 - j) *
            ((n : ℝ) * (j : ℝ) + 2 * (j : ℝ) + 2) *
            (5 / (4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2))) =
          (((n - 1).factorial : ℝ) * ((j : ℝ) + 2) ^ (n - 2 - j) *
            ((n : ℝ) * (j : ℝ) + 2 * (j : ℝ) + 2) * 5) /
            (((n - (j + 1)).factorial : ℝ) * (4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2))) := by ring
      have hR : ((n - 1).factorial : ℝ) / (((n - j : ℕ) : ℝ) * ((n - (j + 1)).factorial : ℝ)) *
            ((j : ℝ) + 1) ^ (n - 1 - j) * ((n : ℝ) * (j : ℝ) - (n : ℝ) + 2 * (j : ℝ)) =
          (((n - 1).factorial : ℝ) * ((j : ℝ) + 1) ^ (n - 1 - j) *
            ((n : ℝ) * (j : ℝ) - (n : ℝ) + 2 * (j : ℝ))) /
            (((n - j : ℕ) : ℝ) * ((n - (j + 1)).factorial : ℝ)) := by ring
      rw [hL, hR, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpos_a : 0 < (n : ℝ) * (j : ℝ) - (n : ℝ) + 2 * (j : ℝ) := by linarith
      have h15_lt : 15 < 4 * (2 : ℝ) ^ j * ((j : ℝ) + 1) := by
        have : 4 * (4 : ℝ) * (2 + 1) ≤ 4 * (2 : ℝ) ^ j * ((j : ℝ) + 1) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left h2j_ge (by norm_num))
            (by linarith) (by positivity) (by positivity)
        linarith
      have hpos_core : 0 < ((n - 1 : ℕ) : ℝ) * ((n : ℝ) * (j : ℝ) - (n : ℝ) + 2 * (j : ℝ)) *
          (2 : ℝ) ^ (n - 2 - j) * ((j : ℝ) + 1) ^ (n - 2 - j) := by positivity
      have hmid : 15 * (((n - 1 : ℕ) : ℝ) * ((n : ℝ) * (j : ℝ) - (n : ℝ) + 2 * (j : ℝ)) *
            (2 : ℝ) ^ (n - 2 - j) * ((j : ℝ) + 1) ^ (n - 2 - j)) <
          (4 * (2 : ℝ) ^ j * ((j : ℝ) + 1)) *
            (((n - 1 : ℕ) : ℝ) * ((n : ℝ) * (j : ℝ) - (n : ℝ) + 2 * (j : ℝ)) *
              (2 : ℝ) ^ (n - 2 - j) * ((j : ℝ) + 1) ^ (n - 2 - j)) :=
        mul_lt_mul_of_pos_right h15_lt hpos_core
      calc
        ((n - 1).factorial : ℝ) * ((j : ℝ) + 2) ^ (n - 2 - j) *
            ((n : ℝ) * (j : ℝ) + 2 * (j : ℝ) + 2) * 5 *
            (((n - j : ℕ) : ℝ) * ((n - (j + 1)).factorial : ℝ))
          = ((n - 1).factorial : ℝ) * ((n - (j + 1)).factorial : ℝ) *
              (5 * ((n - j : ℕ) : ℝ) * ((n : ℝ) * (j : ℝ) + 2 * (j : ℝ) + 2) *
                ((j : ℝ) + 2) ^ (n - 2 - j)) := by ring
        _ ≤ ((n - 1).factorial : ℝ) * ((n - (j + 1)).factorial : ℝ) *
              (5 * ((n - 1 : ℕ) : ℝ) * (3 * ((n : ℝ) * (j : ℝ) - (n : ℝ) + 2 * (j : ℝ))) *
                ((2 : ℝ) ^ (n - 2 - j) * ((j : ℝ) + 1) ^ (n - 2 - j))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine mul_le_mul ?_ hj2_pow (by positivity) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hnj_le (by norm_num)) h3lin
              (by positivity) (by positivity)
        _ < ((n - 1).factorial : ℝ) * ((n - (j + 1)).factorial : ℝ) *
              (4 * ((n - 1 : ℕ) : ℝ) * ((n : ℝ) * (j : ℝ) - (n : ℝ) + 2 * (j : ℝ)) *
                ((2 : ℝ) ^ j * (2 : ℝ) ^ (n - 2 - j)) *
                (((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (n - 2 - j))) := by
            refine mul_lt_mul_of_pos_left ?_ (mul_pos hfac_n1_pos hfac_rem_pos)
            linarith
        _ = ((n - 1).factorial : ℝ) * ((j : ℝ) + 1) ^ (n - 1 - j) *
              ((n : ℝ) * (j : ℝ) - (n : ℝ) + 2 * (j : ℝ)) *
              (((n - (j + 1)).factorial : ℝ) * (4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2))) := by
            rw [← h2split, ← hpows]
            ring

private lemma r0_gt_neg_u {n : ℕ} (hn : 4 ≤ n) (r' : Fin (n - 1) → ℝ)
    (hr'_neg : ∀ i, r' i < 0) (hr'_anti : StrictAnti r')
    (hr'_root : ∀ i, (pPoly (n - 1)).IsRoot (r' i)) :
    -(5 / (4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2))) < r' ⟨0, by omega⟩ := by
  let u : ℝ := 5 / (4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2))
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := 𝒰.mpr            (by omega)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hp_neg_u : (pPoly (n - 1)).eval (-u) < 0 := by
    rw [pPoly, eval_pTilde]
    have hsplit : n - 1 + 1 = 3 + (n - 3) := by omega
    have heq_sum : ∑ j ∈ 𝒦            (n - 1 + 1),
          ((n - 1).factorial : ℝ) / (((n - 1) - j).factorial : ℝ) *
            ((1 : ℝ) + (j : ℝ)) ^ ((n - 1) - j) * (-u) ^ j =
        1 - 5 / 4 + pCoeff (n - 1) 2 * u ^ 2 -
          ∑ i ∈ 𝒦            (n - 3), (-1 : ℝ) ^ i * (pCoeff (n - 1) (i + 3) * u ^ (i + 3)) := by
      rw [hsplit, 𝓭                   ]
      rw [𝒞                    , 𝒞                    , 𝒞                    , 𝒸                    ]
      have ht0 : ((n - 1).factorial : ℝ) / (((n - 1) - 0).factorial : ℝ) *
            ((1 : ℝ) + (0 : ℕ)) ^ ((n - 1) - 0) * (-u) ^ 0 = 1 := by
        have hne : ((n - 1).factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     _)
        simp [div_self hne]
      have ht1 : ((n - 1).factorial : ℝ) / (((n - 1) - 1).factorial : ℝ) *
            ((1 : ℝ) + (1 : ℕ)) ^ ((n - 1) - 1) * (-u) ^ 1 = -5 / 4 := by
        have hfac : ((n - 1).factorial : ℝ) = ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
          have h := cast_factorial_sub_succ (n - 1) 0 (by omega)
          simpa [show n - 1 - 1 = n - 2 by omega] using h
        have hsub : n - 1 - 1 = n - 2 := by omega
        have hne1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := 𝒢.mpr                (by omega)
        have hne2 : ((n - 2).factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     _)
        have hne2p : (2 : ℝ) ^ (n - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [hsub, hfac]
        push_cast
        dsimp [u]
        field_simp [hne1, hne2, hne2p]
        norm_num
      have ht2 : ((n - 1).factorial : ℝ) / (((n - 1) - 2).factorial : ℝ) *
            ((1 : ℝ) + (2 : ℕ)) ^ ((n - 1) - 2) * (-u) ^ 2 = pCoeff (n - 1) 2 * u ^ 2 := by
        dsimp [pCoeff]
        ring
      have htail : ∑ x ∈ 𝒦            (n - 3),
            ((n - 1).factorial : ℝ) / ((n - 1 - (3 + x)).factorial : ℝ) *
              (1 + ((3 + x : ℕ) : ℝ)) ^ (n - 1 - (3 + x)) * (-u) ^ (3 + x) =
          - ∑ i ∈ 𝒦            (n - 3), (-1 : ℝ) ^ i * (pCoeff (n - 1) (i + 3) * u ^ (i + 3)) := by
        rw [← 𝔡                     ]
        refine 𝒳                rfl fun i _ => ?_
        dsimp [pCoeff]
        have hadd1 : (3 + i : ℕ) = i + 3 := by omega
        have hpow_neg : (-u) ^ (i + 3) = -((-1 : ℝ) ^ i * u ^ (i + 3)) := by
          have : i + 3 = (i + 2) + 1 := by omega
          rw [show (-u) = (-1 : ℝ) * u by ring, mul_pow, pow_add]
          norm_num
        rw [hadd1, hpow_neg]
        push_cast
        ring
      rw [zero_add, ht0, ht1, ht2, htail]
      ring
    rw [heq_sum]
    have htail_nonneg : 0 ≤ ∑ i ∈ 𝒦            (n - 3),
        (-1 : ℝ) ^ i * (pCoeff (n - 1) (i + 3) * u ^ (i + 3)) := by
      refine alternating_sum_nonneg (n - 3) (fun i => pCoeff (n - 1) (i + 3) * u ^ (i + 3))
        (fun i _ => mul_nonneg (pCoeff_nonneg _ _) (pow_nonneg hu_pos.le _))
        (fun i hi => ?_)
      have hstep := pCoeff_step_le hn (by omega : 2 ≤ i + 3) (by omega : (i + 3) + 1 ≤ n - 1)
      have hpow_u : u ^ ((i + 1) + 3) = u * u ^ (i + 3) := by
        rw [show (i + 1) + 3 = (i + 3) + 1 by omega, pow_succ']
      rw [hpow_u, show (i + 1) + 3 = (i + 3) + 1 by omega]
      calc
        pCoeff (n - 1) ((i + 3) + 1) * (u * u ^ (i + 3))
          = (pCoeff (n - 1) ((i + 3) + 1) * u) * u ^ (i + 3) := by ring
        _ ≤ pCoeff (n - 1) (i + 3) * u ^ (i + 3) :=
            mul_le_mul_of_nonneg_right hstep (pow_nonneg hu_pos.le _)
    have ht2_lt : pCoeff (n - 1) 2 * u ^ 2 < 1 / 4 := by
      dsimp [pCoeff, u]
      have hfac : ((n - 1).factorial : ℝ) =
          ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3).factorial : ℝ) := by
        have h1 := cast_factorial_sub_succ (n - 1) 0 (by omega)
        have h2 := cast_factorial_sub_succ (n - 1) 1 (by omega)
        simp only [𝓋           , zero_add] at h1
        rw [show n - 1 - 1 = n - 2 by omega] at h1
        rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - (1 + 1) = n - 3 by omega] at h2
        rw [h1, h2]
        ring
      have hsub1 : n - 1 - 2 = n - 3 := by omega
      have hne3 : ((n - 3).factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     _)
      have hne1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := 𝒢.mpr                (by omega)
      have hpow2 : (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ (n - 2) = (4 : ℝ) ^ (n - 2) := by
        rw [← mul_pow]; norm_num
      rw [hsub1, hfac]
      have hnum_eq : ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3).factorial : ℝ) /
            ((n - 3).factorial : ℝ) * ((2 : ℝ) + 1) ^ (n - 3) *
            (5 / (4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2))) ^ 2 =
          25 * ((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3) /
            (16 * ((n - 1 : ℕ) : ℝ) * (4 : ℝ) ^ (n - 2)) := by
        rw [← hpow2]
        field_simp [hne3, hne1]
        norm_num
        ring
      rw [hnum_eq, div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hn2_le : ((n - 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : n - 2 ≤ n - 1)
      have h34_bound : 100 * ((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3) <
          16 * ((n - 1 : ℕ) : ℝ) * (4 : ℝ) ^ (n - 2) := by
        rcases eq_or_lt_of_le hn with rfl | hn5
        · norm_num
        · have h1 : (3 : ℝ) ^ (n - 3) = 9 * (3 : ℝ) ^ (n - 5) := by
            have : n - 3 = (n - 5) + 2 := by omega
            rw [this, pow_add]; norm_num; ring
          have h2 : (4 : ℝ) ^ (n - 2) = 64 * (4 : ℝ) ^ (n - 5) := by
            have : n - 2 = (n - 5) + 3 := by omega
            rw [this, pow_add]; norm_num; ring
          have hpow_le : (3 : ℝ) ^ (n - 5) ≤ (4 : ℝ) ^ (n - 5) :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) _
          have hpow4_pos : (0 : ℝ) < (4 : ℝ) ^ (n - 5) := by positivity
          have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := 𝒰.mpr            (by omega)
          rw [h1, h2]
          nlinarith
      nlinarith
    linarith
  have hp0 : 0 < (pPoly (n - 1)).eval 0 := by
    rw [pPoly, eval_pTilde_zero_y, one_pow]
    exact zero_lt_one
  have hex_root : ∃ y₀ ∈ Set.Ioo (-u) 0, (pPoly (n - 1)).eval y₀ = 0 :=
    exists_root_Ioo_of_opposite_sign (𝓍                     (pPoly (n - 1)))
      (neg_lt_zero.mpr hu_pos) (m := 0) (by simpa using hp_neg_u) (by simpa using hp0)
  rcases hex_root with ⟨y₀, hy₀_mem, hy₀_zero⟩
  have hlead_prev : 0 < (pPoly (n - 1)).coeff (n - 1) := by
    rw [pPoly, coeff_pTilde_self]
    exact 𝒰.mpr            (𝒱                 _)
  have hsign_prev := sign_of_deg_n_roots (by omega : 1 ≤ n - 1) (natDegree_pTilde (n - 1) 1)
    hlead_prev hr'_anti hr'_root
  have hy₀_le : y₀ ≤ r' ⟨0, by omega⟩ := by
    by_contra hlt
    push Not at hlt
    have hpos := hsign_prev.1 y₀ hlt
    rw [pPoly] at hy₀_zero
    linarith
  exact lt_of_lt_of_le hy₀_mem.1 hy₀_le

lemma pPoly_eval_root_gt_one_zero {n : ℕ} (hn : 4 ≤ n) (r' : Fin (n - 1) → ℝ)
    (hr'_neg : ∀ i, r' i < 0) (hr'_anti : StrictAnti r')
    (hr'_root : ∀ i, (pPoly (n - 1)).IsRoot (r' i))
    (k : Fin (n - 1)) (hk0 : k.val = 0) :
    1 < (-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k) := by
  have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
  rw [hkeq]
  let u : ℝ := 5 / (4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2))
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := 𝒰.mpr            (by omega)
  have hu_pos : 0 < u := by dsimp [u]; positivity
  have hr0_gt : -u < r' ⟨0, by omega⟩ := r0_gt_neg_u hn r' hr'_neg hr'_anti hr'_root
  have hr0_neg : r' ⟨0, by omega⟩ < 0 := hr'_neg ⟨0, by omega⟩
  let v : ℝ := -r' ⟨0, by omega⟩
  have hv_pos : 0 < v := neg_pos.mpr hr0_neg
  have hv_lt : v < u := by dsimp [v]; linarith
  have hsub_eval : (pPoly n).eval (r' ⟨0, by omega⟩) + 1 =
      (pPoly n).eval (-v) - 2 * (pPoly (n - 1)).eval (-v) + 1 := by
    have hr_v : r' ⟨0, by omega⟩ = -v := by dsimp [v]; ring
    rw [← hr_v, (hr'_root ⟨0, by omega⟩).eq_zero]
    ring
  have heq_alt : (pPoly n).eval (-v) - 2 * (pPoly (n - 1)).eval (-v) + 1 =
      - ∑ i ∈ 𝒦            n, (-1 : ℝ) ^ i * (aCoeff n (i + 1) * v ^ (i + 1)) := by
    rw [pPoly, pPoly, eval_pTilde, eval_pTilde]
    rw [𝒽                      (n := n), 𝒽                      (n := n - 1)]
    have hc0_n : (n.factorial : ℝ) / ((n - 0).factorial : ℝ) * ((1 : ℝ) + (0 : ℕ)) ^ (n - 0) *
        (-v) ^ 0 = 1 := by
      have hne : (n.factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     n)
      simp [div_self hne]
    have hc0_p : ((n - 1).factorial : ℝ) / (((n - 1) - 0).factorial : ℝ) *
        ((1 : ℝ) + (0 : ℕ)) ^ ((n - 1) - 0) * (-v) ^ 0 = 1 := by
      have hne : ((n - 1).factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     _)
      simp [div_self hne]
    rw [hc0_n, hc0_p]
    have hsplit_p : ∑ j ∈ 𝒦            (n - 1),
          ((n - 1).factorial : ℝ) / (((n - 1) - (j + 1)).factorial : ℝ) *
            ((1 : ℝ) + ((j + 1 : ℕ) : ℝ)) ^ ((n - 1) - (j + 1)) * (-v) ^ (j + 1) =
        ∑ i ∈ 𝒦            n,
          (if i + 1 ≤ n - 1 then pCoeff (n - 1) (i + 1) * (-v) ^ (i + 1) else 0) := by
      have hrange : 𝒦            n = 𝒦            ((n - 1) + 1) := by
        congr 1; omega
      rw [hrange, 𝒞                    ]
      have hlast : (if (n - 1) + 1 ≤ n - 1 then
          pCoeff (n - 1) ((n - 1) + 1) * (-v) ^ ((n - 1) + 1) else 0) = 0 := by
        rw [if_neg (by omega)]
      rw [hlast, add_zero]
      refine 𝒳                rfl fun j hj => ?_
      rw [𝒴               ] at hj
      rw [if_pos (by omega)]
      dsimp [pCoeff]
      push_cast
      ring
    rw [hsplit_p]
    have hcancel : ∀ S1 S2 : ℝ, (S1 + 1) - 2 * (S2 + 1) + 1 = S1 - 2 * S2 := fun S1 S2 => by ring
    rw [hcancel, 𝓑             , ← 𝔟                     , ← 𝔡                     ]
    refine 𝒳                rfl fun i hi => ?_
    rw [𝒴               ] at hi
    have hpow_neg : (-v) ^ (i + 1) = -((-1 : ℝ) ^ i * v ^ (i + 1)) := by
      rw [show (-v) = (-1 : ℝ) * v by ring, mul_pow, pow_succ]
      ring
    by_cases hi1 : i + 1 ≤ n - 1
    · rw [if_pos hi1]
      dsimp [aCoeff, pCoeff]
      rw [if_pos hi1, hpow_neg]
      push_cast
      ring
    · rw [if_neg hi1]
      dsimp [aCoeff, pCoeff]
      rw [if_neg hi1, hpow_neg]
      push_cast
      ring
  have halt_pos : 0 < ∑ i ∈ 𝒦            n, (-1 : ℝ) ^ i * (aCoeff n (i + 1) * v ^ (i + 1)) := by
    refine alternating_sum_pos (by omega : 1 ≤ n) ?_ ?_ ?_ ?_
    · rw [zero_add, pow_one]
      exact mul_pos (aCoeff_pos hn (le_rfl) (by omega)) hv_pos
    · intro i hi
      exact mul_nonneg (aCoeff_pos hn (by omega) (by omega)).le (pow_nonneg hv_pos.le _)
    · intro i hi
      have hstep := aCoeff_step_lt hn (by omega : 1 ≤ i + 1) (by omega : (i + 1) + 1 ≤ n)
      have ha_pos := aCoeff_pos hn (by omega : 1 ≤ (i + 1) + 1) (by omega : (i + 1) + 1 ≤ n)
      have hlt_v : aCoeff n ((i + 1) + 1) * v < aCoeff n (i + 1) :=
        lt_trans (mul_lt_mul_of_pos_left hv_lt ha_pos) hstep
      have hpow_v : v ^ ((i + 1) + 1) = v * v ^ (i + 1) := by rw [pow_succ']
      rw [show i + 1 + 1 = (i + 1) + 1 by omega, hpow_v]
      calc
        aCoeff n ((i + 1) + 1) * (v * v ^ (i + 1))
          = (aCoeff n ((i + 1) + 1) * v) * v ^ (i + 1) := by ring
        _ ≤ aCoeff n (i + 1) * v ^ (i + 1) :=
            (mul_lt_mul_of_pos_right hlt_v (pow_pos hv_pos _)).le
    · intro _
      have hstep := aCoeff_step_lt hn (le_rfl) (by omega : 1 + 1 ≤ n)
      have ha_pos := aCoeff_pos hn (by omega : 1 ≤ 1 + 1) (by omega : 1 + 1 ≤ n)
      have hlt_v : aCoeff n (1 + 1) * v < aCoeff n 1 :=
        lt_trans (mul_lt_mul_of_pos_left hv_lt ha_pos) hstep
      rw [show (1 + 1 : ℕ) = 2 by rfl, pow_two, pow_one]
      calc
        aCoeff n 2 * (v * v) = (aCoeff n 2 * v) * v := by ring
        _ < aCoeff n 1 * v := mul_lt_mul_of_pos_right hlt_v hv_pos
  have hp_lt : (pPoly n).eval (r' ⟨0, by omega⟩) + 1 < 0 := by linarith
  simp only [zero_add, pow_one, neg_one_mul]
  linarith

private lemma coeff_pTilde_of_le (m : ℕ) (s : ℝ) {j : ℕ} (hj : j ≤ m) :
    (pTilde m s).coeff j =
      (m.factorial : ℝ) / ((m - j).factorial : ℝ) * (s + (j : ℝ)) ^ (m - j) := by
  simp only [pTilde, 𝓗                         , 𝓅                           ]
  rw [𝓮                    j]
  · simp
  · intro i _ hne
    simp [hne.symm]
  · intro hmem
    simp only [𝒴               , not_lt] at hmem
    omega

private lemma coeff_prod_one_add_nonneg {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    (hc : ∀ i ∈ S, 0 ≤ c i) (k : ℕ) :
    0 ≤ (∏ i ∈ S, (1 + 𝒩            (c i) * 𝒯           )).coeff k := by
  classical
  induction S using 𝔧                   generalizing k with
  | empty =>
    simp only [𝖃                , 𝓔                   ]
    split_ifs <;> norm_num
  | @insert a S ha ih =>
    rw [𝔫                  ha, 𝓻                   ]
    refine 𝔭                 fun p _ => mul_nonneg ?_ (ih (fun i hi => hc i (𝔚                        hi)) p.2)
    simp only [𝒿                   , 𝓔                   , 𝓚                       ]
    have hca : 0 ≤ c a := hc a (𝔢                      a S)
    split_ifs <;> linarith

private lemma eval_zero_prod_one_add {ι : Type*} (S : Finset ι) (c : ι → ℝ) :
    (∏ i ∈ S, (1 + 𝒩            (c i) * 𝒯           )).coeff 0 = 1 := by
  rw [𝓛                                 , 𝓺                   ]
  refine 𝖂                  fun i _ => ?_
  simp

private lemma pPoly_eq_prod_one_add {m : ℕ} (_hm : 1 ≤ m) {r : Fin m → ℝ}
    (hr_neg : ∀ i, r i < 0) (hr_anti : StrictAnti r) (hr_root : ∀ i, (pPoly m).IsRoot (r i)) :
    pPoly m = ∏ i : Fin m, (1 + 𝒩            (-(r i)⁻¹) * 𝒯           ) := by
  have hlead : (pPoly m).coeff m ≠ 0 := by
    rw [pPoly, coeff_pTilde_self]
    exact 𝒢.mpr                (𝒥                     m)
  have hev : ∀ y : ℝ, (pPoly m).eval y = (pPoly m).coeff m * ∏ i : Fin m, (y - r i) :=
    eval_eq_lead_mul_prod (natDegree_pTilde m 1) hlead hr_anti.injective hr_root
  have h0 : 1 = (pPoly m).coeff m * ∏ i : Fin m, (-r i) := by
    have h := hev 0
    have hp0 : (pPoly m).eval 0 = 1 := by rw [pPoly, eval_pTilde_zero_y, one_pow]
    rw [hp0] at h
    simpa using h
  refine 𝕛                 fun y => ?_
  rw [hev y, 𝓺                   ]
  have hprod : ∏ i : Fin m, (y - r i) =
      (∏ i : Fin m, (-r i)) * ∏ i : Fin m, (1 + -(r i)⁻¹ * y) := by
    rw [← 𝔛                      ]
    refine 𝔈                 rfl fun i _ => ?_
    have hri : r i ≠ 0 := (hr_neg i).ne
    field_simp [hri]
    ring
  rw [hprod, ← mul_assoc, ← h0, one_mul]
  refine 𝔈                 rfl fun i _ => ?_
  simp

private lemma vieta_two_le {m : ℕ} (hm : 2 ≤ m) {r : Fin m → ℝ}
    (hr_neg : ∀ i, r i < 0) (hr_anti : StrictAnti r) (hr_root : ∀ i, (pPoly m).IsRoot (r i)) :
    (-(r ⟨0, by omega⟩)⁻¹) * (-(r ⟨1, by omega⟩)⁻¹) ≤ (pPoly m).coeff 2 := by
  classical
  rw [pPoly_eq_prod_one_add (by omega) hr_neg hr_anti hr_root]
  let c : Fin m → ℝ := fun i => -(r i)⁻¹
  have hc_nonneg : ∀ i : Fin m, 0 ≤ c i := fun i => (neg_pos.mpr (inv_lt_zero.mpr (hr_neg i))).le
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have hne : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  let S := (𝓇.erase           i0).erase i1
  have hprod : (∏ i : Fin m, (1 + 𝒩            (c i) * 𝒯           )) =
      ((1 + 𝒩            (c i0) * 𝒯           ) * (1 + 𝒩            (c i1) * 𝒯           )) *
        (∏ i ∈ S, (1 + 𝒩            (c i) * 𝒯           )) := by
    rw [← 𝓖                     𝓇           (fun i => 1 + 𝒩            (c i) * 𝒯           )
      (𝓉               i0)]
    rw [← 𝓖                     (𝓇.erase           i0) (fun i => 1 + 𝒩            (c i) * 𝒯           )
      (𝓷.mpr                ⟨hne, 𝓉               i1⟩)]
    ring
  rw [hprod, 𝓻                   , 𝓱                                               ]
  rw [𝒞                    , 𝒞                    , 𝒞                    , 𝒸                    ]
  let P := (1 + 𝒩            (c i0) * 𝒯           ) * (1 + 𝒩            (c i1) * 𝒯           )
  let R := ∏ i ∈ S, (1 + 𝒩            (c i) * 𝒯           )
  have hR_nonneg : ∀ k, 0 ≤ R.coeff k := fun k =>
    coeff_prod_one_add_nonneg S c (fun i _ => hc_nonneg i) k
  have hR0 : R.coeff 0 = 1 := eval_zero_prod_one_add S c
  have hP0 : 0 ≤ P.coeff 0 := by
    have hP : P = 1 + 𝒩            (c i0 + c i1) * 𝒯            +
        𝒩            (c i0 * c i1) * 𝒯            ^ 2 := by
      dsimp [P]; simp only [𝓴               , 𝓧               ]; ring
    rw [hP]
    simp
  have hP1 : 0 ≤ P.coeff 1 := by
    have hP : P = 1 + 𝒩            (c i0 + c i1) * 𝒯            +
        𝒩            (c i0 * c i1) * 𝒯            ^ 2 := by
      dsimp [P]; simp only [𝓴               , 𝓧               ]; ring
    rw [hP]
    simp only [𝒿                   , 𝓔                   , 𝓚                       ,
      𝓅                           ]
    norm_num
    linarith [hc_nonneg i0, hc_nonneg i1]
  have hP2 : P.coeff 2 = c i0 * c i1 := by
    have hP : P = 1 + 𝒩            (c i0 + c i1) * 𝒯            +
        𝒩            (c i0 * c i1) * 𝒯            ^ 2 := by
      dsimp [P]; simp only [𝓴               , 𝓧               ]; ring
    rw [hP]
    simp only [𝒿                   , 𝓔                   , 𝓚                       ,
      𝓅                           ]
    norm_num
  have ht0 : 0 ≤ P.coeff 0 * R.coeff 2 := mul_nonneg hP0 (hR_nonneg 2)
  have ht1 : 0 ≤ P.coeff 1 * R.coeff 1 := mul_nonneg hP1 (hR_nonneg 1)
  have ht2 : P.coeff 2 * R.coeff 0 = c i0 * c i1 := by rw [hP2, hR0, mul_one]
  change c i0 * c i1 ≤ 0 + P.coeff 0 * R.coeff (2 - 0) + P.coeff 1 * R.coeff (2 - 1) +
    P.coeff 2 * R.coeff (2 - 2)
  simp only [𝓋           , 𝓪           ]
  linarith

private lemma vieta_three_le {m : ℕ} (hm : 3 ≤ m) {r : Fin m → ℝ}
    (hr_neg : ∀ i, r i < 0) (hr_anti : StrictAnti r) (hr_root : ∀ i, (pPoly m).IsRoot (r i)) :
    (-(r ⟨0, by omega⟩)⁻¹) * (-(r ⟨1, by omega⟩)⁻¹) * (-(r ⟨2, by omega⟩)⁻¹) ≤ (pPoly m).coeff 3 := by
  classical
  rw [pPoly_eq_prod_one_add (by omega) hr_neg hr_anti hr_root]
  let c : Fin m → ℝ := fun i => -(r i)⁻¹
  have hc_nonneg : ∀ i : Fin m, 0 ≤ c i := fun i => (neg_pos.mpr (inv_lt_zero.mpr (hr_neg i))).le
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  let i2 : Fin m := ⟨2, by omega⟩
  have hne10 : i1 ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hne20 : i2 ≠ i0 := by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have hne21 : i2 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  let S := ((𝓇.erase           i0).erase i1).erase i2
  have hprod : (∏ i : Fin m, (1 + 𝒩            (c i) * 𝒯           )) =
      ((1 + 𝒩            (c i0) * 𝒯           ) * (1 + 𝒩            (c i1) * 𝒯           ) *
        (1 + 𝒩            (c i2) * 𝒯           )) *
        (∏ i ∈ S, (1 + 𝒩            (c i) * 𝒯           )) := by
    rw [← 𝓖                     𝓇           (fun i => 1 + 𝒩            (c i) * 𝒯           )
      (𝓉               i0)]
    rw [← 𝓖                     (𝓇.erase           i0) (fun i => 1 + 𝒩            (c i) * 𝒯           )
      (𝓷.mpr                ⟨hne10, 𝓉               i1⟩)]
    rw [← 𝓖                     ((𝓇.erase           i0).erase i1)
      (fun i => 1 + 𝒩            (c i) * 𝒯           )
      (𝓷.mpr                ⟨hne21, 𝓷.mpr                ⟨hne20, 𝓉               i2⟩⟩)]
    ring
  rw [hprod, 𝓻                   , 𝓱                                               ]
  rw [𝒞                    , 𝒞                    , 𝒞                    , 𝒞                    ,
    𝒸                    ]
  let P := (1 + 𝒩            (c i0) * 𝒯           ) * (1 + 𝒩            (c i1) * 𝒯           ) *
    (1 + 𝒩            (c i2) * 𝒯           )
  let R := ∏ i ∈ S, (1 + 𝒩            (c i) * 𝒯           )
  have hR_nonneg : ∀ k, 0 ≤ R.coeff k := fun k =>
    coeff_prod_one_add_nonneg S c (fun i _ => hc_nonneg i) k
  have hR0 : R.coeff 0 = 1 := eval_zero_prod_one_add S c
  have hP_nonneg : ∀ k, 0 ≤ P.coeff k := by
    intro k
    have hPeq : P = ∏ j ∈ (𝓇           : Finset (Fin 3)),
        (1 + 𝒩            (![c i0, c i1, c i2] j) * 𝒯           ) := by
      dsimp [P]
      rw [Fin.prod_univ_three]
      simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hPeq]
    refine coeff_prod_one_add_nonneg 𝓇           _ (fun j _ => ?_) k
    fin_cases j <;> exact hc_nonneg _
  have hP3 : P.coeff 3 = c i0 * c i1 * c i2 := by
    have hP : P = 1 + 𝒩            (c i0 + c i1 + c i2) * 𝒯            +
        𝒩            (c i0 * c i1 + c i0 * c i2 + c i1 * c i2) * 𝒯            ^ 2 +
        𝒩            (c i0 * c i1 * c i2) * 𝒯            ^ 3 := by
      dsimp [P]; simp only [𝓴               , 𝓧               ]; ring
    rw [hP]
    simp only [𝒿                   , 𝓔                   , 𝓚                       ,
      𝓅                           ]
    norm_num
  have ht0 : 0 ≤ P.coeff 0 * R.coeff 3 := mul_nonneg (hP_nonneg 0) (hR_nonneg 3)
  have ht1 : 0 ≤ P.coeff 1 * R.coeff 2 := mul_nonneg (hP_nonneg 1) (hR_nonneg 2)
  have ht2 : 0 ≤ P.coeff 2 * R.coeff 1 := mul_nonneg (hP_nonneg 2) (hR_nonneg 1)
  have ht3 : P.coeff 3 * R.coeff 0 = c i0 * c i1 * c i2 := by rw [hP3, hR0, mul_one]
  change c i0 * c i1 * c i2 ≤ 0 + P.coeff 0 * R.coeff (3 - 0) + P.coeff 1 * R.coeff (3 - 1) +
    P.coeff 2 * R.coeff (3 - 2) + P.coeff 3 * R.coeff (3 - 3)
  simp only [𝓋           , 𝓪           ]
  linarith

private lemma lam0_gt_bound {n : ℕ} (hn : 4 ≤ n) (r' : Fin (n - 1) → ℝ)
    (hr'_neg : ∀ i, r' i < 0) (hr'_anti : StrictAnti r')
    (hr'_root : ∀ i, (pPoly (n - 1)).IsRoot (r' i)) :
    (4 / 5 : ℝ) * (((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2)) < -(r' ⟨0, by omega⟩)⁻¹ := by
  have hr0_gt := r0_gt_neg_u hn r' hr'_neg hr'_anti hr'_root
  have hr0_neg : r' ⟨0, by omega⟩ < 0 := hr'_neg ⟨0, by omega⟩
  have hpos_r : 0 < -r' ⟨0, by omega⟩ := neg_pos.mpr hr0_neg
  have hlt_u : -r' ⟨0, by omega⟩ < 5 / (4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2)) := by linarith
  have hinv := inv_strictAnti₀ hpos_r hlt_u
  have heq1 : -(r' ⟨0, by omega⟩)⁻¹ = (-r' ⟨0, by omega⟩)⁻¹ := by rw [neg_inv]
  have heq2 : (5 / (4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2)))⁻¹ =
      (4 / 5 : ℝ) * (((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2)) := by
    have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := 𝒢.mpr                (by omega)
    field_simp [hne]
  linarith

private lemma lam1_lt_bound {n : ℕ} (hn : 5 ≤ n) (r' : Fin (n - 1) → ℝ)
    (hr'_neg : ∀ i, r' i < 0) (hr'_anti : StrictAnti r')
    (hr'_root : ∀ i, (pPoly (n - 1)).IsRoot (r' i)) :
    -(r' ⟨1, by omega⟩)⁻¹ <
      (5 / 4 : ℝ) * (((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3) / (2 : ℝ) ^ (n - 2)) := by
  have hlam0 := lam0_gt_bound (by omega) r' hr'_neg hr'_anti hr'_root
  have hvieta := vieta_two_le (by omega : 2 ≤ n - 1) hr'_neg hr'_anti hr'_root
  have hcoeff : (pPoly (n - 1)).coeff 2 =
      ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3) := by
    rw [pPoly, coeff_pTilde_of_le (n - 1) 1 (by omega)]
    have hfac : ((n - 1).factorial : ℝ) =
        ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3).factorial : ℝ) := by
      have h1 := cast_factorial_sub_succ (n - 1) 0 (by omega)
      have h2 := cast_factorial_sub_succ (n - 1) 1 (by omega)
      simp only [𝓋           , zero_add] at h1
      rw [show n - 1 - 1 = n - 2 by omega] at h1
      rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - (1 + 1) = n - 3 by omega] at h2
      rw [h1, h2]; ring
    have hne3 : ((n - 3).factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     _)
    rw [show n - 1 - 2 = n - 3 by omega, hfac]
    norm_num [hne3]
  have hlam1_pos : 0 < -(r' ⟨1, by omega⟩)⁻¹ := neg_pos.mpr (inv_lt_zero.mpr (hr'_neg _))
  have hprod_lt : (4 / 5 : ℝ) * (((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2)) * (-(r' ⟨1, by omega⟩)⁻¹) <
      ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3) := by
    calc
      (4 / 5 : ℝ) * (((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2)) * (-(r' ⟨1, by omega⟩)⁻¹)
        < (-(r' ⟨0, by omega⟩)⁻¹) * (-(r' ⟨1, by omega⟩)⁻¹) :=
          mul_lt_mul_of_pos_right hlam0 hlam1_pos
      _ ≤ (pPoly (n - 1)).coeff 2 := hvieta
      _ = ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3) := hcoeff
  have hpos_d : 0 < (4 / 5 : ℝ) * (((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2)) := by
    have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := 𝒰.mpr            (by omega)
    positivity
  have hdiv := (lt_div_iff₀' hpos_d).mpr hprod_lt
  have heq : (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3)) /
        ((4 / 5 : ℝ) * (((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2))) =
      (5 / 4 : ℝ) * (((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3) / (2 : ℝ) ^ (n - 2)) := by
    have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := 𝒢.mpr                (by omega)
    field_simp [hne]
  rwa [heq] at hdiv

private lemma lam_ge2_sq_lt_bound {n : ℕ} (hn : 5 ≤ n) (r' : Fin (n - 1) → ℝ)
    (hr'_neg : ∀ i, r' i < 0) (hr'_anti : StrictAnti r')
    (hr'_root : ∀ i, (pPoly (n - 1)).IsRoot (r' i)) (k : Fin (n - 1)) (hk2 : 2 ≤ k.val) :
    (-(r' k)⁻¹) ^ 2 <
      (5 / 64 : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) * (2 : ℝ) ^ n := by
  have hlam0 := lam0_gt_bound (by omega) r' hr'_neg hr'_anti hr'_root
  have hvieta := vieta_three_le (by omega : 3 ≤ n - 1) hr'_neg hr'_anti hr'_root
  have hcoeff : (pPoly (n - 1)).coeff 3 =
      ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) * (4 : ℝ) ^ (n - 4) := by
    rw [pPoly, coeff_pTilde_of_le (n - 1) 1 (by omega)]
    have hfac : ((n - 1).factorial : ℝ) =
        ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) * ((n - 4).factorial : ℝ) := by
      have h1 := cast_factorial_sub_succ (n - 1) 0 (by omega)
      have h2 := cast_factorial_sub_succ (n - 1) 1 (by omega)
      have h3 := cast_factorial_sub_succ (n - 1) 2 (by omega)
      simp only [𝓋           , zero_add] at h1
      rw [show n - 1 - 1 = n - 2 by omega] at h1
      rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - (1 + 1) = n - 3 by omega] at h2
      rw [show n - 1 - 2 = n - 3 by omega, show n - 1 - (2 + 1) = n - 4 by omega] at h3
      rw [h1, h2, h3]; ring
    have hne4 : ((n - 4).factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     _)
    rw [show n - 1 - 3 = n - 4 by omega, hfac]
    norm_num [hne4]
  let i2 : Fin (n - 1) := ⟨2, by omega⟩
  let i1 : Fin (n - 1) := ⟨1, by omega⟩
  have hlamk_pos : 0 < -(r' k)⁻¹ := neg_pos.mpr (inv_lt_zero.mpr (hr'_neg k))
  have hlam2_pos : 0 < -(r' i2)⁻¹ := neg_pos.mpr (inv_lt_zero.mpr (hr'_neg i2))
  have hlam1_pos : 0 < -(r' i1)⁻¹ := neg_pos.mpr (inv_lt_zero.mpr (hr'_neg i1))
  have hlamk_le2 : -(r' k)⁻¹ ≤ -(r' i2)⁻¹ := by
    have hle : r' k ≤ r' i2 := hr'_anti.antitone (show i2 ≤ k from hk2)
    have hpos2 : 0 < -r' i2 := neg_pos.mpr (hr'_neg i2)
    have hinv := inv_anti₀ hpos2 (by linarith : -r' i2 ≤ -r' k)
    rw [neg_inv, neg_inv]
    exact hinv
  have hlam2_lt1 : -(r' i2)⁻¹ < -(r' i1)⁻¹ := by
    have hlt : r' i2 < r' i1 := hr'_anti (show i1 < i2 from Nat.one_lt_two)
    have hpos1 : 0 < -r' i1 := neg_pos.mpr (hr'_neg i1)
    have hinv := inv_strictAnti₀ hpos1 (by linarith : -r' i1 < -r' i2)
    rw [neg_inv, neg_inv]
    exact hinv
  have hsq_lt : (-(r' k)⁻¹) ^ 2 < (-(r' ⟨1, by omega⟩)⁻¹) * (-(r' ⟨2, by omega⟩)⁻¹) := by
    have h1 : (-(r' k)⁻¹) ^ 2 ≤ (-(r' ⟨2, by omega⟩)⁻¹) ^ 2 :=
      pow_le_pow_left₀ hlamk_pos.le hlamk_le2 2
    have h2 : (-(r' ⟨2, by omega⟩)⁻¹) ^ 2 < (-(r' ⟨1, by omega⟩)⁻¹) * (-(r' ⟨2, by omega⟩)⁻¹) := by
      rw [pow_two]
      exact mul_lt_mul_of_pos_right hlam2_lt1 hlam2_pos
    exact lt_of_le_of_lt h1 h2
  have hprod_lt : (4 / 5 : ℝ) * (((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2)) *
        ((-(r' ⟨1, by omega⟩)⁻¹) * (-(r' ⟨2, by omega⟩)⁻¹)) <
      ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) * (4 : ℝ) ^ (n - 4) := by
    calc
      (4 / 5 : ℝ) * (((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2)) *
          ((-(r' ⟨1, by omega⟩)⁻¹) * (-(r' ⟨2, by omega⟩)⁻¹))
        < (-(r' ⟨0, by omega⟩)⁻¹) * ((-(r' ⟨1, by omega⟩)⁻¹) * (-(r' ⟨2, by omega⟩)⁻¹)) :=
          mul_lt_mul_of_pos_right hlam0 (mul_pos hlam1_pos hlam2_pos)
      _ = (-(r' ⟨0, by omega⟩)⁻¹) * (-(r' ⟨1, by omega⟩)⁻¹) * (-(r' ⟨2, by omega⟩)⁻¹) := by ring
      _ ≤ (pPoly (n - 1)).coeff 3 := hvieta
      _ = ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) * (4 : ℝ) ^ (n - 4) := hcoeff
  have hpos_d : 0 < (4 / 5 : ℝ) * (((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2)) := by
    have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := 𝒰.mpr            (by omega)
    positivity
  have hdiv := (lt_div_iff₀' hpos_d).mpr hprod_lt
  have hpow4 : (4 : ℝ) ^ (n - 4) * 16 = (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ (n - 2) := by
    have h42 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h42, ← pow_mul]
    have hexp : 2 * (n - 4) + 4 = (n - 2) + (n - 2) := by omega
    calc
      (2 : ℝ) ^ (2 * (n - 4)) * 16 = (2 : ℝ) ^ (2 * (n - 4)) * (2 : ℝ) ^ 4 := by norm_num
      _ = (2 : ℝ) ^ (2 * (n - 4) + 4) := by rw [← pow_add]
      _ = (2 : ℝ) ^ ((n - 2) + (n - 2)) := by rw [hexp]
      _ = (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ (n - 2) := by rw [pow_add]
  have hpow2 : (2 : ℝ) ^ (n - 2) * 4 = (2 : ℝ) ^ n := by
    have hexp : (n - 2) + 2 = n := by omega
    calc
      (2 : ℝ) ^ (n - 2) * 4 = (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ 2 := by norm_num
      _ = (2 : ℝ) ^ ((n - 2) + 2) := by rw [← pow_add]
      _ = (2 : ℝ) ^ n := by rw [hexp]
  have heq : (((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) * (4 : ℝ) ^ (n - 4)) /
        ((4 / 5 : ℝ) * (((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2))) =
      (5 / 256 : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) * (2 : ℝ) ^ n := by
    have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := 𝒢.mpr                (by omega)
    have hne2 : (2 : ℝ) ^ (n - 2) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [← hpow2, show (4 : ℝ) ^ (n - 4) = ((2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ (n - 2)) / 16 by linarith]
    field_simp [hne, hne2]
    ring
  rw [heq] at hdiv
  have hle_64 : (5 / 256 : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
      (5 / 64 : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) * (2 : ℝ) ^ n := by
    have hpos : 0 ≤ ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) * (2 : ℝ) ^ n := by positivity
    nlinarith
  exact lt_of_lt_of_le (lt_trans hsq_lt hdiv) hle_64

private noncomputable def U (lam : ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ 𝒦            (m + 1), (-lam) ^ j * (t - (j : ℝ)) ^ j / (j.factorial : ℝ)

private lemma U_zero (lam t : ℝ) : U lam 0 t = 1 := by
  simp [U]

private lemma U_succ_self (lam : ℝ) (m : ℕ) :
    U lam (m + 1) ((m + 1 : ℕ) : ℝ) = U lam m ((m + 1 : ℕ) : ℝ) := by
  rw [U, 𝒞                    , U]
  simp

private lemma hasDerivAt_U (lam : ℝ) {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    HasDerivAt (fun x => U lam m x) (-lam * U lam (m - 1) (t - 1)) t := by
  have hfun : (fun x => U lam m x) = fun x =>
      ∑ j ∈ 𝒦            (m + 1), (-lam) ^ j * (x - (j : ℝ)) ^ j / (j.factorial : ℝ) := rfl
  rw [hfun]
  have hsum : HasDerivAt
      (fun x => ∑ j ∈ 𝒦            (m + 1), (-lam) ^ j * (x - (j : ℝ)) ^ j / (j.factorial : ℝ))
      (∑ j ∈ 𝒦            (m + 1),
        if j = 0 then 0 else
          (-lam) * ((-lam) ^ (j - 1) * ((t - 1) - ((j - 1 : ℕ) : ℝ)) ^ (j - 1) /
            ((j - 1).factorial : ℝ))) t := by
    refine HasDerivAt.fun_sum fun j _ => ?_
    rcases j with _ | j
    · simp only [pow_zero, one_mul, 𝔣            , sub_zero, 𝔯                 , 𝓿           ,
        div_one]
      exact hasDerivAt_const t _
    · rw [if_neg (𝔸                j)]
      have hlin : HasDerivAt (fun x : ℝ => x - ((j + 1 : ℕ) : ℝ)) 1 t :=
        (hasDerivAt_id t).sub_const _
      have hpow0 := hlin.fun_pow (j + 1)
      rw [mul_one, 𝔰                 ] at hpow0
      have hconst := (hpow0.const_mul ((-lam) ^ (j + 1))).div_const (((j + 1).factorial : ℝ))
      have heq_sub : t - ((j + 1 : ℕ) : ℝ) = (t - 1) - (j : ℝ) := by push_cast; ring
      have hfac : ((j + 1).factorial : ℝ) = ((j + 1 : ℕ) : ℝ) * (j.factorial : ℝ) := by
        exact_mod_cast 𝓣                  j
      have hne1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := 𝒢.mpr                (𝔸                j)
      have heq_val : (-lam) ^ (j + 1) * (((j + 1 : ℕ) : ℝ) * (t - ((j + 1 : ℕ) : ℝ)) ^ j) /
            ((j + 1).factorial : ℝ) =
          -lam * ((-lam) ^ j * ((t - 1) - (j : ℝ)) ^ j / (j.factorial : ℝ)) := by
        rw [heq_sub, hfac, pow_succ']
        field_simp [hne1]
      rw [𝔰                 ]
      exact hconst.congr_deriv (by simpa using heq_val)
  convert hsum using 1
  rw [𝒽                     , if_pos rfl, add_zero]
  have hr : (m - 1) + 1 = m := by omega
  rw [U, hr, 𝓑             ]
  refine 𝒳                rfl fun j _ => ?_
  simp

private lemma continuous_U (lam : ℝ) (m : ℕ) : Continuous (fun x => U lam m x) := by
  simp only [U]
  refine continuous_finsetSum _ fun j _ => ?_
  exact (continuous_const.mul ((continuous_id.sub continuous_const).pow j)).div_const _

private lemma U_eq_pTilde (lam : ℝ) (hlam : lam ≠ 0) (m : ℕ) (s : ℝ) :
    U lam m ((m : ℝ) + s) = (-lam) ^ m / (m.factorial : ℝ) * (pTilde m s).eval (-1 / lam) := by
  rw [U, eval_pTilde, 𝓑             , ← 𝕺                       ]
  refine 𝒳                rfl fun j hj => ?_
  rw [𝒴               ] at hj
  have hjm : j ≤ m := by omega
  have hidx : m + 1 - 1 - j = m - j := by omega
  rw [hidx]
  have hpow_lam : (-lam) ^ m * (-1 / lam) ^ j = (-lam) ^ (m - j) := by
    have hsplit : m = (m - j) + j := by omega
    conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow]
    have hcancel : (-lam) * (-1 / lam) = 1 := by field_simp [hlam]
    rw [hcancel, one_pow, mul_one]
  have hsub : (m : ℝ) + s - ((m - j : ℕ) : ℝ) = s + (j : ℝ) := by
    rw [𝓀            hjm]; ring
  rw [hsub]
  calc
    (-lam) ^ (m - j) * (s + (j : ℝ)) ^ (m - j) / ((m - j).factorial : ℝ)
      = ((-lam) ^ m * (-1 / lam) ^ j) * (s + (j : ℝ)) ^ (m - j) / ((m - j).factorial : ℝ) := by
          rw [hpow_lam]
    _ = (-lam) ^ m / (m.factorial : ℝ) *
          ((m.factorial : ℝ) / ((m - j).factorial : ℝ) * (s + (j : ℝ)) ^ (m - j) *
            (-1 / lam) ^ j) := by
          have hfac0 : (m.factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     m)
          field_simp [hfac0]

private lemma pTilde_prev_sign_Ioo {n : ℕ} (hn : 4 ≤ n) (r' : Fin (n - 1) → ℝ)
    (_hr'_neg : ∀ i, r' i < 0) (hr'_anti : StrictAnti r')
    (hr'_root : ∀ i, (pPoly (n - 1)).IsRoot (r' i)) (k : Fin (n - 1))
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < (-1 : ℝ) ^ (k.val + 1) * (pTilde (n - 1) s).eval (r' k) := by
  have h1_Ioc : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  have hs_Ioc : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  rcases exists_pTilde_roots_family (n - 1) (by omega) with ⟨ρ', hρ'_props, hρ'_dec, hρ'_inter⟩
  rcases exists_pTilde_roots_family (n - 2) (by omega) with ⟨ρ'', hρ''_props, _, _⟩
  have hlead_1 : (pPoly (n - 1)).coeff (n - 1) ≠ 0 := by
    rw [pPoly, coeff_pTilde_self]
    exact 𝒢.mpr                (𝒥                     (n - 1))
  have hr'_eq : r' = ρ' 1 :=
    roots_unique_of_strictAnti (natDegree_pTilde (n - 1) 1) hlead_1 hr'_anti
      (hρ'_props 1 h1_Ioc).2.1 hr'_root (hρ'_props 1 h1_Ioc).2.2
  rw [hr'_eq]
  have hlead_s : 0 < (pTilde (n - 1) s).coeff (n - 1) := by
    rw [coeff_pTilde_self]
    exact 𝒰.mpr            (𝒱                 (n - 1))
  have hev := eval_eq_lead_mul_prod (natDegree_pTilde (n - 1) s) hlead_s.ne'
    (hρ'_props s hs_Ioc).2.1.injective (hρ'_props s hs_Ioc).2.2 (ρ' 1 k)
  rw [hev, mul_left_comm]
  refine mul_pos hlead_s (sign_prod_of_split (by omega : k.val + 1 ≤ n - 1) ?_ ?_)
  · intro i hi
    have hle : ρ' s k ≤ ρ' s i :=
      (hρ'_props s hs_Ioc).2.1.antitone (show i ≤ k from by change i.val ≤ k.val; omega)
    have hlt : ρ' 1 k < ρ' s k := hρ'_dec k hs_Ioc h1_Ioc hs.2
    linarith
  · intro i hi
    have hinter_s := (hρ'_inter (by omega : 2 ≤ n - 1) ρ'' hρ''_props).1 s hs_Ioc ⟨k.val, by omega⟩
    have hinter_1 := (hρ'_inter (by omega : 2 ≤ n - 1) ρ'' hρ''_props).1 1 h1_Ioc ⟨k.val, by omega⟩
    have hle : ρ' s i ≤ ρ' s ⟨k.val + 1, by omega⟩ :=
      (hρ'_props s hs_Ioc).2.1.antitone
        (show (⟨k.val + 1, by omega⟩ : Fin (n - 1)) ≤ i from by change k.val + 1 ≤ i.val; omega)
    linarith [hinter_s.1, hinter_1.2]

private lemma U_prev_nonpos_Icc {n : ℕ} (hn : 4 ≤ n) (r' : Fin (n - 1) → ℝ)
    (hr'_neg : ∀ i, r' i < 0) (hr'_anti : StrictAnti r')
    (hr'_root : ∀ i, (pPoly (n - 1)).IsRoot (r' i)) (k : Fin (n - 1))
    (hpar : (-1 : ℝ) ^ (k.val + 1) = (-1 : ℝ) ^ n) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, U (-(r' k)⁻¹) (n - 1) (((n - 1 : ℕ) : ℝ) + s) ≤ 0 := by
  let lam : ℝ := -(r' k)⁻¹
  have hlam_pos : 0 < lam := neg_pos.mpr (inv_lt_zero.mpr (hr'_neg k))
  have hinv_eq : -1 / lam = r' k := by
    have hrk : r' k ≠ 0 := (hr'_neg k).ne
    dsimp [lam]; field_simp [hrk]
  have hIoo : ∀ s ∈ Set.Ioo (0 : ℝ) 1, U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s) < 0 := by
    intro s hs
    rw [U_eq_pTilde lam hlam_pos.ne' (n - 1) s, hinv_eq]
    have hsign := pTilde_prev_sign_Ioo hn r' hr'_neg hr'_anti hr'_root k hs
    have hpow : (-lam) ^ (n - 1) = (-1 : ℝ) ^ (n - 1) * lam ^ (n - 1) := by
      rw [show (-lam) = (-1 : ℝ) * lam by ring, mul_pow]
    have hpar' : (-1 : ℝ) ^ (n - 1) = -(-1 : ℝ) ^ (k.val + 1) := by
      rw [hpar]
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow, hpar']
    have heq : -(-1 : ℝ) ^ (k.val + 1) * lam ^ (n - 1) / ((n - 1).factorial : ℝ) *
          (pTilde (n - 1) s).eval (r' k) =
        -(lam ^ (n - 1) / ((n - 1).factorial : ℝ) *
          ((-1 : ℝ) ^ (k.val + 1) * (pTilde (n - 1) s).eval (r' k))) := by ring
    rw [heq, neg_lt_zero]
    have hfac_pos : (0 : ℝ) < ((n - 1).factorial : ℝ) := 𝒰.mpr            (𝒱                 _)
    exact mul_pos (div_pos (pow_pos hlam_pos _) hfac_pos) hsign
  have hcont : Continuous (fun s : ℝ => U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)) :=
    (continuous_U lam (n - 1)).comp (continuous_const.add continuous_id)
  have hclosed : IsClosed {s : ℝ | U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s) ≤ 0} :=
    isClosed_le hcont continuous_const
  intro s hs
  have hmem : s ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact hs
  exact hclosed.closure_subset_iff.mpr (fun x hx => (hIoo x hx).le) hmem

private lemma U_eval_eq_integral {n : ℕ} (hn : 1 ≤ n) (lam : ℝ)
    (hroot : U lam (n - 1) (n : ℝ) = 0) :
    U lam n ((n + 1 : ℕ) : ℝ) =
      lam * ∫ s in (0 : ℝ)..1, (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)) := by
  have hderiv : ∀ s ∈ 𝕩        (0 : ℝ) 1,
      HasDerivAt (fun x => U lam n ((n : ℝ) + x))
        (lam * (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s))) s := by
    intro s _
    have hd1 := hasDerivAt_U lam hn ((n : ℝ) + s)
    have hd2 : HasDerivAt (fun x : ℝ => (n : ℝ) + x) 1 s := (hasDerivAt_id s).const_add (n : ℝ)
    have hd := hd1.comp s hd2
    rw [mul_one] at hd
    have hsub : (n : ℝ) + s - 1 = ((n - 1 : ℕ) : ℝ) + s := by
      rw [𝓀            hn]; push_cast; ring
    have heq : -lam * U lam (n - 1) ((n : ℝ) + s - 1) =
        lam * (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)) := by
      rw [hsub]; ring
    rwa [heq] at hd
  have hint : IntervalIntegrable (fun s => lam * (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)))
      𝓥                    0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    exact continuous_const.mul ((continuous_U lam (n - 1)).comp (continuous_const.add continuous_id)).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have h0 : U lam n ((n : ℝ) + 0) = 0 := by
    have hn_eq : n = (n - 1) + 1 := by omega
    rw [add_zero]
    conv_lhs => rw [hn_eq, show ((n - 1 + 1 : ℕ) : ℝ) = (((n - 1) + 1 : ℕ) : ℝ) from rfl]
    rw [U_succ_self, ← hn_eq]
    exact hroot
  have h1 : U lam n ((n : ℝ) + 1) = U lam n ((n + 1 : ℕ) : ℝ) := by
    push_cast; rfl
  rw [h0, h1, sub_zero] at hftc
  exact hftc.symm

private noncomputable def haleInv (lam : ℝ) (z : ℂ) (m : ℕ) : ℂ :=
  (U lam (m - 1) (m : ℝ) : ℂ) * 𝒪           (-z * (m : ℂ)) +
    z * ∫ s in (0 : ℝ)..1,
      (U lam (m - 1) (((m - 1 : ℕ) : ℝ) + s) : ℂ) *
        𝒪           (-z * ((((m - 1 : ℕ) : ℝ) + s : ℝ) : ℂ))

private lemma haleInv_one (lam : ℝ) {z : ℂ} (hz : z ≠ 0) : haleInv lam z 1 = 1 := by
  simp only [haleInv, 𝓪           , 𝓿           , 𝔣            , zero_add, U_zero, 𝔨                 ,
    one_mul]
  have hint : ∫ s in (0 : ℝ)..1, 𝒪           (-z * (s : ℂ)) =
      (1 - 𝒪           (-z)) / z := by
    have hderiv : ∀ s ∈ 𝕩        (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => -𝒪           (-z * (x : ℂ)) / z) (𝒪           (-z * (s : ℂ))) s := by
      intro s _
      have hd1 : HasDerivAt (fun x : ℝ => -z * (x : ℂ)) (-z) s := by
        simpa using (𝔂.hasDerivAt                 (x := s)).const_mul (-z)
      have hd2 : HasDerivAt (fun x : ℝ => 𝒪           (-z * (x : ℂ)))
          (𝒪           (-z * (s : ℂ)) * (-z)) s := hd1.cexp
      have hd3 := (hd2.neg).div_const z
      have heq_d : -(𝒪           (-z * (s : ℂ)) * (-z)) / z = 𝒪           (-z * (s : ℂ)) := by
        field_simp [hz]
      exact hd3.congr_deriv heq_d
    have hic : IntervalIntegrable (fun s : ℝ => 𝒪           (-z * (s : ℂ)))
        𝓥                    0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      exact 𝓸.comp                      (continuous_const.mul 𝓊                        )
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hic]
    simp only [𝔨                 , mul_one, 𝔦                  , mul_zero, 𝔮               ]
    ring
  rw [mul_one, hint]
  field_simp [hz]
  ring

private lemma haleInv_succ {lam : ℝ} {z : ℂ} (hz_eq : z * 𝒪           z = -(lam : ℂ))
    {m : ℕ} (hm : 1 ≤ m) :
    haleInv lam z (m + 1) = haleInv lam z m := by
  let f0 : ℝ → ℂ := fun u =>
    (U lam (m - 1) (((m - 1 : ℕ) : ℝ) + u) : ℂ) *
      𝒪           (-z * ((((m - 1 : ℕ) : ℝ) + u : ℝ) : ℂ))
  let f1 : ℝ → ℂ := fun u =>
    (U lam m ((m : ℝ) + u) : ℂ) *
      𝒪           (-z * ((((m : ℝ) + u : ℝ) : ℂ)))
  have hf0_cont : Continuous f0 :=
    (𝓊.comp                         ((continuous_U lam (m - 1)).comp
      (continuous_const.add continuous_id))).mul
      (𝓸.comp                      (continuous_const.mul
        (𝓊.comp                         (continuous_const.add continuous_id))))
  have hf1_cont : Continuous f1 :=
    (𝓊.comp                         ((continuous_U lam m).comp
      (continuous_const.add continuous_id))).mul
      (𝓸.comp                      (continuous_const.mul
        (𝓊.comp                         (continuous_const.add continuous_id))))
  let Ψ : ℝ → ℂ := fun t =>
    f1 t + z * (∫ u in t..1, f0 u) + z * (∫ u in (0 : ℝ)..t, f1 u)
  have hlam_exp : -(lam : ℂ) * 𝒪           (-z) = z := by
    rw [← hz_eq, mul_assoc, ← 𝓹              , add_neg_cancel, 𝔮               , mul_one]
  have hΨ_deriv : ∀ t : ℝ, HasDerivAt Ψ 0 t := by
    intro t
    have hU_m : HasDerivAt (fun x : ℝ => (U lam m ((m : ℝ) + x) : ℂ))
        ((-lam * U lam (m - 1) (((m - 1 : ℕ) : ℝ) + t) : ℝ) : ℂ) t := by
      have hd1 := hasDerivAt_U lam hm ((m : ℝ) + t)
      have hd2 : HasDerivAt (fun x : ℝ => (m : ℝ) + x) 1 t := (hasDerivAt_id t).const_add (m : ℝ)
      have hd := hd1.comp t hd2
      rw [mul_one] at hd
      have hsub : (m : ℝ) + t - 1 = ((m - 1 : ℕ) : ℝ) + t := by
        rw [𝓀            hm]; push_cast; ring
      rw [hsub] at hd
      exact 𝔂.hasFDerivAt.comp_hasDerivAt                 t hd
    have hexp : HasDerivAt (fun x : ℝ => 𝒪           (-z * (((m : ℝ) + x : ℝ) : ℂ)))
        (𝒪           (-z * (((m : ℝ) + t : ℝ) : ℂ)) * (-z)) t := by
      have hd1 : HasDerivAt (fun x : ℝ => -z * (((m : ℝ) + x : ℝ) : ℂ)) (-z) t := by
        have hlin : HasDerivAt (fun x : ℝ => (m : ℝ) + x) 1 t :=
          (hasDerivAt_id t).const_add (m : ℝ)
        have hc := 𝔂.hasFDerivAt.comp_hasDerivAt                 t hlin
        simpa using hc.const_mul (-z)
      exact hd1.cexp
    have hf1_deriv : HasDerivAt f1 (z * f0 t - z * f1 t) t := by
      have hp := hU_m.mul hexp
      have hsplit : 𝒪           (-z * (((m : ℝ) + t : ℝ) : ℂ)) =
          𝒪           (-z) * 𝒪           (-z * ((((m - 1 : ℕ) : ℝ) + t : ℝ) : ℂ)) := by
        rw [← 𝓹              ]
        congr 1
        have hcast : ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) := by
          exact_mod_cast (by omega : (m - 1) + 1 = m)
        push_cast
        rw [← hcast]
        ring
      have heq_f1 : ((-lam * U lam (m - 1) (((m - 1 : ℕ) : ℝ) + t) : ℝ) : ℂ) *
            𝒪           (-z * (((m : ℝ) + t : ℝ) : ℂ)) +
            (U lam m ((m : ℝ) + t) : ℂ) * (𝒪           (-z * (((m : ℝ) + t : ℝ) : ℂ)) * (-z)) =
          z * f0 t - z * f1 t := by
        dsimp [f0, f1]
        rw [hsplit]
        push_cast
        calc
          -(lam : ℂ) * (U lam (m - 1) (((m - 1 : ℕ) : ℝ) + t) : ℂ) *
              (𝒪           (-z) * 𝒪           (-z * (((m - 1 : ℕ) : ℂ) + (t : ℂ)))) +
              (U lam m ((m : ℝ) + t) : ℂ) *
                (𝒪           (-z) * 𝒪           (-z * (((m - 1 : ℕ) : ℂ) + (t : ℂ))) * (-z))
            = (-(lam : ℂ) * 𝒪           (-z)) *
                ((U lam (m - 1) (((m - 1 : ℕ) : ℝ) + t) : ℂ) *
                  𝒪           (-z * (((m - 1 : ℕ) : ℂ) + (t : ℂ)))) -
                z * ((U lam m ((m : ℝ) + t) : ℂ) *
                  (𝒪           (-z) * 𝒪           (-z * (((m - 1 : ℕ) : ℂ) + (t : ℂ))))) := by
                ring
          _ = z * ((U lam (m - 1) (((m - 1 : ℕ) : ℝ) + t) : ℂ) *
                𝒪           (-z * (((m - 1 : ℕ) : ℂ) + (t : ℂ)))) -
              z * ((U lam m ((m : ℝ) + t) : ℂ) *
                (𝒪           (-z) * 𝒪           (-z * (((m - 1 : ℕ) : ℂ) + (t : ℂ))))) := by
                rw [hlam_exp]
      exact hp.congr_deriv heq_f1
    have hint_l : HasDerivAt (fun u => z * ∫ s in u..1, f0 s) (z * (-f0 t)) t := by
      have hi := intervalIntegral.integral_hasDerivAt_left
        (hf0_cont.intervalIntegrable t 1) (hf0_cont.stronglyMeasurableAtFilter _ _)
        hf0_cont.continuousAt
      exact hi.const_mul z
    have hint_r : HasDerivAt (fun u => z * ∫ s in (0 : ℝ)..u, f1 s) (z * f1 t) t := by
      have hi := intervalIntegral.integral_hasDerivAt_right
        (hf1_cont.intervalIntegrable 0 t) (hf1_cont.stronglyMeasurableAtFilter _ _)
        hf1_cont.continuousAt
      exact hi.const_mul z
    have hsum := (hf1_deriv.add hint_l).add hint_r
    exact hsum.congr_deriv (by ring)
  have hconst : Ψ 1 = Ψ 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hΨ_deriv t) (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) 𝓥                    0 1)
    rw [intervalIntegral.integral_zero] at hftc
    exact (sub_eq_zero.mp hftc.symm)
  have hΨ0 : Ψ 0 = haleInv lam z m := by
    dsimp [Ψ, haleInv, f0, f1]
    simp only [add_zero, intervalIntegral.integral_same, mul_zero, 𝕱                     ]
    have hm_eq : m = (m - 1) + 1 := by omega
    have hU_eq : U lam m (m : ℝ) = U lam (m - 1) (m : ℝ) := by
      conv_lhs => rw [hm_eq]
      rw [U_succ_self, ← hm_eq]
    rw [hU_eq]
  have hΨ1 : Ψ 1 = haleInv lam z (m + 1) := by
    dsimp [Ψ, haleInv, f0, f1]
    simp only [intervalIntegral.integral_same, mul_zero, add_zero]
    have h1 : (((m : ℝ) + 1 : ℝ) : ℂ) = ((m + 1 : ℕ) : ℂ) := by push_cast; rfl
    have h2 : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [h1, h2]
  rw [← hΨ1, hconst, hΨ0]

private lemma haleInv_eq_one {lam : ℝ} {z : ℂ} (hz : z ≠ 0)
    (hz_eq : z * 𝒪           z = -(lam : ℂ)) {m : ℕ} (hm : 1 ≤ m) :
    haleInv lam z m = 1 := by
  induction m, hm using 𝓯                with
  | base => exact haleInv_one lam hz
  | succ k hk ih => rw [haleInv_succ hz_eq hk, ih]

private lemma three_mul_two_pow_lt_factorial :
    ∀ n : ℕ, 5 ≤ n → 3 * (2 : ℝ) ^ n < (n.factorial : ℝ) := by
  intro n hn
  induction n, hn using 𝓯                with
  | base => norm_num [𝒷            ]
  | succ k hk ih =>
    rw [pow_succ, 𝓣                 , 𝔎           ]
    push_cast
    have hk_r : (5 : ℝ) ≤ k := by exact_mod_cast hk
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := 𝒰.mpr            (𝒱                 k)
    nlinarith

private lemma hale_lower_bound {n : ℕ} (hn : 5 ≤ n) (r' : Fin (n - 1) → ℝ)
    (hr'_neg : ∀ i, r' i < 0) (hr'_anti : StrictAnti r')
    (hr'_root : ∀ i, (pPoly (n - 1)).IsRoot (r' i)) (k : Fin (n - 1))
    (hpar : (-1 : ℝ) ^ (k.val + 1) = (-1 : ℝ) ^ n)
    {z : ℂ} (hz_eq : z * 𝒪           z = -((-(r' k)⁻¹ : ℝ) : ℂ))
    (hz_cond : (0 ≤ z.re ∧ ‖z‖ ^ n < (n.factorial : ℝ)) ∨ (-1 ≤ z.re ∧ z.re < 0 ∧ ‖z‖ < 2)) :
    1 < (-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k) := by
  let lam : ℝ := -(r' k)⁻¹
  have hlam_pos : 0 < lam := neg_pos.mpr (inv_lt_zero.mpr (hr'_neg k))
  have hz_ne : z ≠ 0 := by
    intro hz0
    rw [hz0, zero_mul] at hz_eq
    have h0 : -(lam : ℂ) ≠ 0 := by
      simp [Complex.ofReal_ne_zero.mpr hlam_pos.ne']
    exact h0 hz_eq.symm
  have hlam_norm : ‖z‖ * 𝒜        z.re = lam := by
    have h := congrArg norm hz_eq
    rw [norm_mul, 𝔊               , norm_neg, 𝔃                , 𝖐                   hlam_pos.le] at h
    exact h
  have hinv_eq : -1 / lam = r' k := by
    have hrk : r' k ≠ 0 := (hr'_neg k).ne
    dsimp [lam]; field_simp [hrk]
  have hU_prev_zero : U lam (n - 1) (n : ℝ) = 0 := by
    have hn_eq : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
      rw [𝓀            (by omega)]; push_cast; ring
    rw [hn_eq, U_eq_pTilde lam hlam_pos.ne' (n - 1) 1, hinv_eq]
    have hrk0 : (pPoly (n - 1)).eval (r' k) = 0 := (hr'_root k).eq_zero
    rw [pPoly] at hrk0
    rw [hrk0, mul_zero]
  have hhale : z * ∫ s in (0 : ℝ)..1,
        (U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s) : ℂ) *
          𝒪           (-z * ((((n - 1 : ℕ) : ℝ) + s : ℝ) : ℂ)) = 1 := by
    have h1 := haleInv_eq_one hz_ne hz_eq (by omega : 1 ≤ n)
    change (U lam (n - 1) (n : ℝ) : ℂ) * 𝒪           (-z * (n : ℂ)) +
        z * ∫ s in (0 : ℝ)..1,
          (U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s) : ℂ) *
            𝒪           (-z * ((((n - 1 : ℕ) : ℝ) + s : ℝ) : ℂ)) = 1 at h1
    simpa [hU_prev_zero] using h1
  have hmul_exp : z * ∫ s in (0 : ℝ)..1,
        (U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s) : ℂ) *
          𝒪           (z * ((1 - s : ℝ) : ℂ)) = 𝒪           (z * (n : ℂ)) := by
    have hcongr : ∫ s in (0 : ℝ)..1,
          (U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s) : ℂ) *
            𝒪           (z * ((1 - s : ℝ) : ℂ)) =
        𝒪           (z * (n : ℂ)) * ∫ s in (0 : ℝ)..1,
          (U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s) : ℂ) *
            𝒪           (-z * ((((n - 1 : ℕ) : ℝ) + s : ℝ) : ℂ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      have hexp : 𝒪           (z * (n : ℂ)) *
            𝒪           (-z * ((((n - 1 : ℕ) : ℝ) + s : ℝ) : ℂ)) =
          𝒪           (z * ((1 - s : ℝ) : ℂ)) := by
        rw [← 𝓹              ]
        congr 1
        have hcast : ((n - 1 : ℕ) : ℂ) + 1 = (n : ℂ) := by
          exact_mod_cast (by omega : (n - 1) + 1 = n)
        push_cast
        rw [← hcast]
        ring
      calc
        (U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s) : ℂ) * 𝒪           (z * ((1 - s : ℝ) : ℂ))
          = (U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s) : ℂ) *
              (𝒪           (z * (n : ℂ)) *
                𝒪           (-z * ((((n - 1 : ℕ) : ℝ) + s : ℝ) : ℂ))) := by rw [hexp]
        _ = 𝒪           (z * (n : ℂ)) *
              ((U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s) : ℂ) *
                𝒪           (-z * ((((n - 1 : ℕ) : ℝ) + s : ℝ) : ℂ))) := by ring
    rw [hcongr]
    calc
      z * (𝒪           (z * (n : ℂ)) * ∫ s in (0 : ℝ)..1,
            (U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s) : ℂ) *
              𝒪           (-z * ((((n - 1 : ℕ) : ℝ) + s : ℝ) : ℂ)))
        = 𝒪           (z * (n : ℂ)) * (z * ∫ s in (0 : ℝ)..1,
            (U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s) : ℂ) *
              𝒪           (-z * ((((n - 1 : ℕ) : ℝ) + s : ℝ) : ℂ))) := by ring
      _ = 𝒪           (z * (n : ℂ)) := by rw [hhale, mul_one]
  have hnorm_eq := congrArg norm hmul_exp
  rw [norm_mul, 𝔊               , show (z * (n : ℂ)).re = z.re * (n : ℝ) by simp] at hnorm_eq
  have hnorm_le : ‖∫ s in (0 : ℝ)..1,
        (U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s) : ℂ) *
          𝒪           (z * ((1 - s : ℝ) : ℂ))‖ ≤
      ∫ s in (0 : ℝ)..1,
        (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)) * 𝒜        (z.re * (1 - s)) := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := 𝓥                   )
      (f := fun s : ℝ => (U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s) : ℂ) *
        𝒪           (z * ((1 - s : ℝ) : ℂ))) zero_le_one
    refine h1.trans_eq ?_
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hU_nonpos : U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s) ≤ 0 :=
      U_prev_nonpos_Icc (by omega) r' hr'_neg hr'_anti hr'_root k hpar s hs
    rw [norm_mul, 𝔃                , 𝔳               , abs_of_nonpos hU_nonpos,
      𝔊               ]
    simp
  have hU_n_eq : U lam n ((n + 1 : ℕ) : ℝ) =
      (lam ^ n / (n.factorial : ℝ)) * ((-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k)) := by
    have h1 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    rw [h1, U_eq_pTilde lam hlam_pos.ne' n 1, hinv_eq, ← pPoly]
    have hpow : (-lam) ^ n = (-1 : ℝ) ^ n * lam ^ n := by
      rw [show (-lam) = (-1 : ℝ) * lam by ring, mul_pow]
    rw [hpow, ← hpar]
    ring
  have hint_eq := U_eval_eq_integral (by omega : 1 ≤ n) lam hU_prev_zero
  have hint_norm : ‖z‖ * ∫ s in (0 : ℝ)..1,
        (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)) * 𝒜        (z.re * (1 - s)) ≥
      𝒜        (z.re * (n : ℝ)) := by
    have hmul_le := mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg z)
    linarith
  have hU_cont : Continuous (fun s : ℝ => -U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)) :=
    ((continuous_U lam (n - 1)).comp (continuous_const.add continuous_id)).neg
  have hInt_cont : Continuous (fun s : ℝ =>
      (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)) * 𝒜        (z.re * (1 - s))) :=
    hU_cont.mul (𝓠.comp                   (continuous_const.mul (continuous_const.sub continuous_id)))
  have hlam_pow : lam ^ n = ‖z‖ ^ n * 𝒜        (z.re * (n : ℝ)) := by
    rw [← hlam_norm, mul_pow, ← 𝒵               ]
    ring_nf
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := 𝒰.mpr            (𝒱                 n)
  have hexp_pos : 0 < 𝒜        (z.re * (n : ℝ)) := 𝓃            _
  rcases hz_cond with ⟨hz_re, hzn⟩ | ⟨hz_ge, hz_lt, hzn⟩
  · have hmono : ∫ s in (0 : ℝ)..1,
          (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)) * 𝒜        (z.re * (1 - s)) ≤
        𝒜        z.re * ∫ s in (0 : ℝ)..1, (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        (hInt_cont.intervalIntegrable 0 1)
        ((continuous_const.mul hU_cont).intervalIntegrable 0 1) fun s hs => ?_
      have hU_nn : 0 ≤ -U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s) :=
        neg_nonneg.mpr (U_prev_nonpos_Icc (by omega) r' hr'_neg hr'_anti hr'_root k hpar s hs)
      have hexp_le : 𝒜        (z.re * (1 - s)) ≤ 𝒜        z.re := by
        refine 𝓎.mpr               ?_
        nlinarith [hs.1, hs.2]
      calc
        (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)) * 𝒜        (z.re * (1 - s))
          ≤ (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)) * 𝒜        z.re :=
            mul_le_mul_of_nonneg_left hexp_le hU_nn
        _ = 𝒜        z.re * (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)) := by ring
    have hbound : 𝒜        (z.re * (n : ℝ)) ≤
        (‖z‖ ^ n * 𝒜        (z.re * (n : ℝ)) / (n.factorial : ℝ)) *
          ((-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k)) := by
      calc
        𝒜        (z.re * (n : ℝ))
          ≤ ‖z‖ * ∫ s in (0 : ℝ)..1,
              (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)) * 𝒜        (z.re * (1 - s)) := hint_norm
        _ ≤ ‖z‖ * (𝒜        z.re * ∫ s in (0 : ℝ)..1, (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s))) :=
            mul_le_mul_of_nonneg_left hmono (norm_nonneg z)
        _ = (‖z‖ * 𝒜        z.re / lam) *
              (lam * ∫ s in (0 : ℝ)..1, (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s))) := by
            field_simp [hlam_pos.ne']
        _ = U lam n ((n + 1 : ℕ) : ℝ) := by rw [hlam_norm, div_self hlam_pos.ne', one_mul, ← hint_eq]
        _ = (‖z‖ ^ n * 𝒜        (z.re * (n : ℝ)) / (n.factorial : ℝ)) *
              ((-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k)) := by rw [hU_n_eq, hlam_pow]
    have hbound' : 1 ≤ (‖z‖ ^ n / (n.factorial : ℝ)) *
        ((-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k)) := by
      have hdiv := div_le_div_of_nonneg_right hbound hexp_pos.le
      rw [div_self hexp_pos.ne'] at hdiv
      calc
        1 ≤ (‖z‖ ^ n * 𝒜        (z.re * (n : ℝ)) / (n.factorial : ℝ)) *
              ((-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k)) / 𝒜        (z.re * (n : ℝ)) := hdiv
        _ = (‖z‖ ^ n / (n.factorial : ℝ)) *
              ((-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k)) := by
            field_simp [hexp_pos.ne']
    have hz_pos : 0 < ‖z‖ ^ n / (n.factorial : ℝ) := div_pos (pow_pos (norm_pos_iff.mpr hz_ne) n) hfac_pos
    have hz_lt1 : ‖z‖ ^ n / (n.factorial : ℝ) < 1 := (div_lt_one hfac_pos).mpr hzn
    have hval_pos : 0 < (-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k) := by
      by_contra hle
      push Not at hle
      have : (‖z‖ ^ n / (n.factorial : ℝ)) * ((-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hz_pos.le hle
      linarith
    nlinarith
  · have hmono : ∫ s in (0 : ℝ)..1,
          (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)) * 𝒜        (z.re * (1 - s)) ≤
        ∫ s in (0 : ℝ)..1, (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hInt_cont.intervalIntegrable 0 1) (hU_cont.intervalIntegrable 0 1) fun s hs => ?_
      have hU_nn : 0 ≤ -U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s) :=
        neg_nonneg.mpr (U_prev_nonpos_Icc (by omega) r' hr'_neg hr'_anti hr'_root k hpar s hs)
      have hexp_le : 𝒜        (z.re * (1 - s)) ≤ 1 := by
        calc
          𝒜        (z.re * (1 - s)) ≤ 𝒜        0 :=
            𝓎.mpr               (mul_nonpos_of_nonpos_of_nonneg hz_lt.le (by linarith [hs.2]))
          _ = 1 := 𝖑            
      calc
        (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)) * 𝒜        (z.re * (1 - s))
          ≤ (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)) * 1 :=
            mul_le_mul_of_nonneg_left hexp_le hU_nn
        _ = -U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s) := mul_one _
    have hexp_zre_pos : 0 < 𝒜        z.re := 𝓃            _
    have hbound : 𝒜        (z.re * (n : ℝ)) ≤
        (1 / 𝒜        z.re) * ((‖z‖ ^ n * 𝒜        (z.re * (n : ℝ)) / (n.factorial : ℝ)) *
          ((-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k))) := by
      calc
        𝒜        (z.re * (n : ℝ))
          ≤ ‖z‖ * ∫ s in (0 : ℝ)..1,
              (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)) * 𝒜        (z.re * (1 - s)) := hint_norm
        _ ≤ ‖z‖ * ∫ s in (0 : ℝ)..1, (-U lam (n - 1) (((n - 1 : ℕ) : ℝ) + s)) :=
            mul_le_mul_of_nonneg_left hmono (norm_nonneg z)
        _ = (‖z‖ / lam) * U lam n ((n + 1 : ℕ) : ℝ) := by
            rw [hint_eq]; field_simp [hlam_pos.ne']
        _ = (1 / 𝒜        z.re) * ((‖z‖ ^ n * 𝒜        (z.re * (n : ℝ)) / (n.factorial : ℝ)) *
              ((-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k))) := by
            rw [hU_n_eq, hlam_pow, ← hlam_norm]
            have hzn0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz_ne
            field_simp [hzn0, hexp_zre_pos.ne']
    have hbound' : 𝒜        z.re ≤ (‖z‖ ^ n / (n.factorial : ℝ)) *
        ((-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k)) := by
      have hdiv := div_le_div_of_nonneg_right hbound hexp_pos.le
      rw [div_self hexp_pos.ne'] at hdiv
      have hmul := mul_le_mul_of_nonneg_left hdiv hexp_zre_pos.le
      calc
        𝒜        z.re = 𝒜        z.re * 1 := (mul_one _).symm
        _ ≤ 𝒜        z.re * ((1 / 𝒜        z.re) *
              ((‖z‖ ^ n * 𝒜        (z.re * (n : ℝ)) / (n.factorial : ℝ)) *
                ((-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k))) /
              𝒜        (z.re * (n : ℝ))) := hmul
        _ = (‖z‖ ^ n / (n.factorial : ℝ)) *
              ((-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k)) := by
            field_simp [hexp_zre_pos.ne', hexp_pos.ne']
    have hexp_gt_third : (1 / 3 : ℝ) < 𝒜        z.re := by
      have h1 : 𝒜        (-1 : ℝ) ≤ 𝒜        z.re := 𝓎.mpr               hz_ge
      have h2 : 𝒜        (1 : ℝ) < 3 := lt_trans 𝔅                  (by norm_num)
      have h3 : (1 / 3 : ℝ) < 𝒜        (-1 : ℝ) := by
        rw [𝕀           , one_div]
        exact inv_strictAnti₀ (𝓃            1) h2
      exact lt_of_lt_of_le h3 h1
    have hpow_lt : ‖z‖ ^ n < (2 : ℝ) ^ n :=
      pow_lt_pow_left₀ hzn (norm_nonneg z) (by omega)
    have hfac_gt := three_mul_two_pow_lt_factorial n hn
    have hz_pos : 0 < ‖z‖ ^ n / (n.factorial : ℝ) := div_pos (pow_pos (norm_pos_iff.mpr hz_ne) n) hfac_pos
    have hz_lt_third : ‖z‖ ^ n / (n.factorial : ℝ) < 1 / 3 := by
      rw [div_lt_div_iff₀ hfac_pos (by norm_num)]
      linarith
    have hval_pos : 0 < (-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k) := by
      by_contra hle
      push Not at hle
      have : (‖z‖ ^ n / (n.factorial : ℝ)) * ((-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hz_pos.le hle
      linarith
    nlinarith

private noncomputable def lamOfB (b : ℝ) : ℝ :=
  (b / 𝒬        b) * 𝒜        (-b * 𝒲        b / 𝒬        b)

private lemma sin_sub_mul_cos_pos {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) Real.pi) :
    0 < 𝒬        b - b * 𝒲        b := by
  let φ : ℝ → ℝ := fun t => 𝒬        t - t * 𝒲        t
  have hcont : Continuous φ :=
    𝓒.sub                   (continuous_id.mul 𝓲                  )
  have hmono : StrictMonoOn φ (Set.Icc 0 b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 b) hcont.continuousOn fun t ht => ?_
    rw [interior_Icc] at ht
    have hderiv : HasDerivAt φ (t * 𝒬        t) t := by
      have hd1 := 𝓜                   t
      have hd2 := (hasDerivAt_id t).mul (𝔬                   t)
      have hd := hd1.sub hd2
      exact hd.congr_deriv (by simp only [id_eq]; ring)
    rw [hderiv.deriv]
    have hsin : 0 < 𝒬        t := 𝒹                            ht.1 (lt_trans ht.2 hb.2)
    exact mul_pos ht.1 hsin
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hlt := hmono (𝔒.mpr                hb.1.le) (𝔏.mpr                 hb.1.le) hb.1
  rwa [hφ0] at hlt

private lemma strictMonoOn_div_sin :
    StrictMonoOn (fun b : ℝ => b / 𝒬        b) (Set.Ioo (0 : ℝ) Real.pi) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 Real.pi) ?_ ?_
  · intro x hx
    have hsin : 𝒬        x ≠ 0 := (𝒹                            hx.1 hx.2).ne'
    exact (continuousAt_id.div 𝓒.continuousAt                   hsin).continuousWithinAt
  · intro b hb
    rw [interior_Ioo] at hb
    have hsin_pos : 0 < 𝒬        b := 𝒹                            hb.1 hb.2
    have hderiv : HasDerivAt (fun t : ℝ => t / 𝒬        t)
        ((𝒬        b - b * 𝒲        b) / 𝒬        b ^ 2) b := by
      have hd := (hasDerivAt_id b).div (𝓜                   b) hsin_pos.ne'
      exact hd.congr_deriv (by simp only [id_eq]; ring)
    rw [hderiv.deriv]
    exact div_pos (sin_sub_mul_cos_pos hb) (sq_pos_of_pos hsin_pos)

private lemma strictMonoOn_lamOfB :
    StrictMonoOn lamOfB (Set.Ioo (0 : ℝ) Real.pi) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 Real.pi) ?_ ?_
  · intro x hx
    have hsin : 𝒬        x ≠ 0 := (𝒹                            hx.1 hx.2).ne'
    have h1 : ContinuousAt (fun b : ℝ => b / 𝒬        b) x :=
      continuousAt_id.div 𝓒.continuousAt                   hsin
    have h2 : ContinuousAt (fun b : ℝ => 𝒜        (-b * 𝒲        b / 𝒬        b)) x :=
      𝓠.continuousAt.comp                  
        ((continuousAt_id.neg.mul 𝓲.continuousAt                  ).div
          𝓒.continuousAt                   hsin)
    exact (h1.mul h2).continuousWithinAt
  · intro b hb
    rw [interior_Ioo] at hb
    have hsin_pos : 0 < 𝒬        b := 𝒹                            hb.1 hb.2
    have hsin_ne : 𝒬        b ≠ 0 := hsin_pos.ne'
    have hderiv_q : HasDerivAt (fun t : ℝ => t / 𝒬        t)
        ((𝒬        b - b * 𝒲        b) / 𝒬        b ^ 2) b := by
      have hd := (hasDerivAt_id b).div (𝓜                   b) hsin_ne
      exact hd.congr_deriv (by simp only [id_eq]; ring)
    have hderiv_arg : HasDerivAt (fun t : ℝ => -t * 𝒲        t / 𝒬        t)
        ((b - 𝒬        b * 𝒲        b) / 𝒬        b ^ 2) b := by
      have hnum : HasDerivAt (fun t : ℝ => -t * 𝒲        t)
          (-1 * 𝒲        b + -b * (-𝒬        b)) b :=
        (hasDerivAt_id b).neg.mul (𝔬                   b)
      have hd := hnum.div (𝓜                   b) hsin_ne
      refine hd.congr_deriv ?_
      have hsc : 𝒬        b ^ 2 + 𝒲        b ^ 2 = 1 := 𝓩                      b
      congr 1
      linear_combination b * hsc
    have hderiv_exp : HasDerivAt (fun t : ℝ => 𝒜        (-t * 𝒲        t / 𝒬        t))
        (𝒜        (-b * 𝒲        b / 𝒬        b) *
          ((b - 𝒬        b * 𝒲        b) / 𝒬        b ^ 2)) b :=
      hderiv_arg.exp
    have hderiv_prod : HasDerivAt lamOfB
        (𝒜        (-b * 𝒲        b / 𝒬        b) *
          ((b - 𝒬        b * 𝒲        b) ^ 2 + 𝒬        b ^ 4) / 𝒬        b ^ 3) b := by
      have hd := hderiv_q.mul hderiv_exp
      refine hd.congr_deriv ?_
      have hsc : 𝒬        b ^ 2 + 𝒲        b ^ 2 = 1 := 𝓩                      b
      field_simp [hsin_ne]
      nlinarith [hsc, show 𝒲        b ^ 2 - 1 = -𝒬        b ^ 2 by linarith]
    rw [hderiv_prod.deriv]
    have hexp_pos : 0 < 𝒜        (-b * 𝒲        b / 𝒬        b) := 𝓃            _
    have hnum_pos : 0 < (b - 𝒬        b * 𝒲        b) ^ 2 + 𝒬        b ^ 4 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hsin_pos 4)
    exact div_pos (mul_pos hexp_pos hnum_pos) (pow_pos hsin_pos 3)

private lemma exists_lambert_root {lam : ℝ} (hlam : 0 < lam) :
    (∃ z : ℂ, z * 𝒪           z = -(lam : ℂ) ∧ -1 ≤ z.re ∧ z.re < 0 ∧ ‖z‖ < 2) ∨
    (∃ b ∈ Set.Ico (Real.pi / 2) Real.pi, lamOfB b = lam ∧
      let a := -b * 𝒲        b / 𝒬        b
      let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
      z * 𝒪           z = -(lam : ℂ) ∧ 0 ≤ z.re ∧ z.re = a ∧
        ‖z‖ = b / 𝒬        b ∧ ‖z‖ ^ 2 = a ^ 2 + b ^ 2 ∧ lam = ‖z‖ * 𝒜        a) := by
  by_cases hle : lam ≤ 𝒜        (-1)
  · left
    let f : ℝ → ℝ := fun a => a * 𝒜        a
    have hf_cont : Continuous f := continuous_id.mul 𝓠                  
    have hfa : f (-1) ≤ -lam := by
      dsimp [f]
      linarith
    have hfb : -lam ≤ f 0 := by
      dsimp [f]
      linarith
    have hmem : -lam ∈ Set.Icc (f (-1)) (f 0) := ⟨hfa, hfb⟩
    rcases intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hf_cont.continuousOn hmem with
      ⟨a, ha_mem, ha_eq⟩
    have ha_neg : a < 0 := by
      by_contra h0
      push Not at h0
      have : 0 ≤ a * 𝒜        a := mul_nonneg h0 (𝓃            a).le
      dsimp [f] at ha_eq
      linarith
    refine ⟨(a : ℂ), ?_, ha_mem.1, ha_neg, ?_⟩
    · have hC : ((a * 𝒜        a : ℝ) : ℂ) = -(lam : ℂ) := by
        dsimp [f] at ha_eq
        rw [ha_eq]
        push_cast
        rfl
      simpa [𝔩                 ] using hC
    · rw [𝔃                , 𝔳               , abs_of_neg ha_neg]
      linarith [ha_mem.1]
  · push Not at hle
    have htend : 𝓦              lamOfB (nhdsWithin 0 (Set.Ioi 0)) (nhds (𝒜        (-1))) := by
      have hsin_d : 𝓦              (fun b : ℝ => 𝒬        b / b)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hsl := hasDerivAt_iff_tendsto_slope.mp (𝓜                   0)
        rw [𝔾            ] at hsl
        have hmono : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ nhdsWithin 0 {0}ᶜ :=
          nhdsWithin_mono 0 fun x hx => ne_of_gt hx
        have ht := hsl.mono_left hmono
        refine ht.congr' (𝓐                           fun b => ?_)
        simp [slope, 𝖋            , div_eq_inv_mul]
      have hdiv_sin : 𝓦              (fun b : ℝ => b / 𝒬        b)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hinv := hsin_d.inv₀ one_ne_zero
        rw [inv_one] at hinv
        refine hinv.congr' (𝓐                           fun b => ?_)
        rw [inv_div]
      have hcos : 𝓦              𝒲        (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have h : 𝓦              𝒲        (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds (𝒲        0)) :=
          (𝓲.continuousAt                   (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
        simpa [𝔾            ] using h
      have harg : 𝓦              (fun b : ℝ => -b * 𝒲        b / 𝒬        b)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (-1)) := by
        have hm := (hdiv_sin.neg).mul hcos
        rw [neg_mul, one_mul] at hm
        refine hm.congr' (𝓐                           fun b => ?_)
        ring
      have hexp := 𝓠.continuousAt.tendsto.comp                   harg
      have hmul := hdiv_sin.mul hexp
      rw [one_mul] at hmul
      refine hmul.congr' (𝓐                           fun b => ?_)
      simp [lamOfB]
    have hev_lt : ∀ᶠ b in nhdsWithin (0 : ℝ) (Set.Ioi 0), lamOfB b < lam :=
      htend.eventually (gt_mem_nhds hle)
    have hev_small : ∀ᶠ b in nhdsWithin (0 : ℝ) (Set.Ioi 0), b ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) :=
      Ioo_mem_nhdsGT (by positivity)
    rcases (hev_lt.and hev_small).exists with ⟨b₁, hb₁_lt, hb₁_mem⟩
    let d : ℝ := min (Real.pi / 4) (Real.pi / (4 * lam))
    have hd_pos : 0 < d := lt_min (by positivity) (by positivity)
    have hd_le_pi4 : d ≤ Real.pi / 4 := min_le_left _ _
    have hd_le_lam : d ≤ Real.pi / (4 * lam) := min_le_right _ _
    let b₂ : ℝ := Real.pi - d
    have hb₂_gt_pi2 : Real.pi / 2 < b₂ := by dsimp [b₂]; linarith [𝓏          ]
    have hb₂_lt_pi : b₂ < Real.pi := by dsimp [b₂]; linarith
    have hb₁_le_b₂ : b₁ ≤ b₂ := by linarith [hb₁_mem.2]
    have hlam_lt_b₂ : lam < lamOfB b₂ := by
      have hsin_eq : 𝒬        b₂ = 𝒬        d := 𝔶               d
      have hcos_eq : 𝒲        b₂ = -𝒲        d := 𝔷               d
      have hsin_d_pos : 0 < 𝒬        d :=
        𝒹                            hd_pos (by linarith [𝓏          ])
      have hsin_d_le : 𝒬        d ≤ d := 𝖎           hd_pos.le
      have hcos_d_nn : 0 ≤ 𝒲        d :=
        𝖕                          ⟨by linarith [𝓏          ], by linarith [𝓏          ]⟩
      have harg_nn : 0 ≤ -b₂ * 𝒲        b₂ / 𝒬        b₂ := by
        rw [hcos_eq, hsin_eq]
        have : -b₂ * (-𝒲        d) = b₂ * 𝒲        d := by ring
        rw [this]
        exact div_nonneg (mul_nonneg (by linarith [𝓏          ]) hcos_d_nn) hsin_d_pos.le
      have hexp_ge1 : 1 ≤ 𝒜        (-b₂ * 𝒲        b₂ / 𝒬        b₂) := 𝖏               harg_nn
      have hdiv_gt : 2 * lam < b₂ / 𝒬        b₂ := by
        rw [hsin_eq]
        have hsin_le_lam : 𝒬        d ≤ Real.pi / (4 * lam) := le_trans hsin_d_le hd_le_lam
        have hmul : 2 * lam * 𝒬        d ≤ Real.pi / 2 := by
          calc
            2 * lam * 𝒬        d ≤ 2 * lam * (Real.pi / (4 * lam)) :=
              mul_le_mul_of_nonneg_left hsin_le_lam (by positivity)
            _ = Real.pi / 2 := by field_simp [hlam.ne']; norm_num
        have hlt_num : 2 * lam * 𝒬        d < b₂ := lt_of_le_of_lt hmul hb₂_gt_pi2
        exact (lt_div_iff₀ hsin_d_pos).mpr hlt_num
      have hpos_div : 0 < b₂ / 𝒬        b₂ := lt_trans (by positivity) hdiv_gt
      have hmul_le : b₂ / 𝒬        b₂ ≤ lamOfB b₂ := by
        dsimp [lamOfB]
        exact le_mul_of_one_le_right hpos_div.le hexp_ge1
      linarith
    have hcont_lam : ContinuousOn lamOfB (Set.Icc b₁ b₂) := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hb₁_mem.1 hx.1
      have hx_lt : x < Real.pi := lt_of_le_of_lt hx.2 hb₂_lt_pi
      have hsin : 𝒬        x ≠ 0 := (𝒹                            hx_pos hx_lt).ne'
      have h1 : ContinuousAt (fun b : ℝ => b / 𝒬        b) x :=
        continuousAt_id.div 𝓒.continuousAt                   hsin
      have h2 : ContinuousAt (fun b : ℝ => 𝒜        (-b * 𝒲        b / 𝒬        b)) x :=
        𝓠.continuousAt.comp                  
          ((continuousAt_id.neg.mul 𝓲.continuousAt                  ).div
            𝓒.continuousAt                   hsin)
      exact (h1.mul h2).continuousWithinAt
    have hmem_lam : lam ∈ Set.Icc (lamOfB b₁) (lamOfB b₂) := ⟨hb₁_lt.le, hlam_lt_b₂.le⟩
    rcases intermediate_value_Icc hb₁_le_b₂ hcont_lam hmem_lam with ⟨b, hb_mem, hb_eq⟩
    have hb_Ioo : b ∈ Set.Ioo (0 : ℝ) Real.pi :=
      ⟨lt_of_lt_of_le hb₁_mem.1 hb_mem.1, lt_of_le_of_lt hb_mem.2 hb₂_lt_pi⟩
    have hsin_pos : 0 < 𝒬        b := 𝒹                            hb_Ioo.1 hb_Ioo.2
    have hsin_ne : 𝒬        b ≠ 0 := hsin_pos.ne'
    let a : ℝ := -b * 𝒲        b / 𝒬        b
    let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
    have hz_re : z.re = a := by simp [z]
    have hz_im : z.im = b := by simp [z]
    have hz_eq : z * 𝒪           z = -(lam : ℂ) := by
      have hexp_z : 𝒪           z = (𝒜        a : ℂ) *
          ((𝒲        b : ℂ) + (𝒬        b : ℂ) * Complex.I) := by
        dsimp [z]
        rw [𝓹              , 𝔩                 , 𝕶                ]
        simp [𝕳                 , 𝕯                 ]
      rw [hexp_z]
      apply 𝕵          
      · simp [z]
        have hsc : 𝒬        b ^ 2 + 𝒲        b ^ 2 = 1 := 𝓩                      b
        have heq_a : a * 𝒲        b - b * 𝒬        b = -(b / 𝒬        b) := by
          dsimp [a]
          rw [div_mul_eq_mul_div, div_sub' hsin_ne, ← neg_div]
          congr 1
          linear_combination -b * hsc
        calc
          a * (𝒜        a * 𝒲        b) - b * (𝒜        a * 𝒬        b)
            = 𝒜        a * (a * 𝒲        b - b * 𝒬        b) := by ring
          _ = -((b / 𝒬        b) * 𝒜        a) := by rw [heq_a]; ring
          _ = -lam := by rw [← hb_eq]; rfl
      · simp [z]
        have heq_a : a * 𝒬        b + b * 𝒲        b = 0 := by
          dsimp [a]
          field_simp [hsin_ne]
          ring
        calc
          a * (𝒜        a * 𝒬        b) + b * (𝒜        a * 𝒲        b)
            = 𝒜        a * (a * 𝒬        b + b * 𝒲        b) := by ring
          _ = 0 := by rw [heq_a, mul_zero]
    have hnorm_sq : ‖z‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [𝕮              , 𝕴                   , hz_re, hz_im]
      ring
    have hdiv_pos : 0 < b / 𝒬        b := div_pos hb_Ioo.1 hsin_pos
    have hnorm_eq : ‖z‖ = b / 𝒬        b := by
      have hsq_eq : ‖z‖ ^ 2 = (b / 𝒬        b) ^ 2 := by
        rw [hnorm_sq]
        have hsc : 𝒬        b ^ 2 + 𝒲        b ^ 2 = 1 := 𝓩                      b
        dsimp [a]
        field_simp [hsin_ne]
        nlinarith [hsc]
      nlinarith [norm_nonneg z, hdiv_pos]
    by_cases hb_half : b < Real.pi / 2
    · left
      have hcos_pos : 0 < 𝒲        b :=
        𝖒                       ⟨by linarith [hb_Ioo.1, 𝓏          ], hb_half⟩
      have ha_eq : a = -(b * 𝒲        b / 𝒬        b) := by dsimp [a]; ring
      have ha_neg : a < 0 := by
        have hpos : 0 < b * 𝒲        b / 𝒬        b := div_pos (mul_pos hb_Ioo.1 hcos_pos) hsin_pos
        linarith
      have ha_ge : -1 ≤ a := by
        have hs := sin_sub_mul_cos_pos hb_Ioo
        have hlt1 : b * 𝒲        b / 𝒬        b < 1 := (div_lt_one hsin_pos).mpr (by linarith)
        linarith
      have hnorm_lt2 : ‖z‖ < 2 := by
        rw [hnorm_eq]
        have hlt_pi2 : b / 𝒬        b < (Real.pi / 2) / 𝒬        (Real.pi / 2) :=
          strictMonoOn_div_sin hb_Ioo ⟨by positivity, by linarith [𝓏          ]⟩ hb_half
        rw [𝖌                  , div_one] at hlt_pi2
        linarith [𝔞            ]
      exact ⟨z, hz_eq, by rwa [hz_re], by rwa [hz_re], hnorm_lt2⟩
    · right
      push Not at hb_half
      have hcos_nonpos : 𝒲        b ≤ 0 :=
        𝖔                                      hb_half (by linarith [hb_Ioo.2])
      have ha_nn : 0 ≤ a := by
        dsimp [a]
        exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by linarith [hb_Ioo.1]) hcos_nonpos)
          hsin_pos.le
      refine ⟨b, ⟨hb_half, hb_Ioo.2⟩, hb_eq, ?_⟩
      dsimp only
      refine ⟨hz_eq, by rwa [hz_re], hz_re, hnorm_eq, hnorm_sq, ?_⟩
      rw [hnorm_eq, ← hb_eq]
      rfl

private lemma pPoly_eval_gt_one_of_angle {n : ℕ} (hn : 5 ≤ n) (r' : Fin (n - 1) → ℝ)
    (hr'_neg : ∀ i, r' i < 0) (hr'_anti : StrictAnti r')
    (hr'_root : ∀ i, (pPoly (n - 1)).IsRoot (r' i)) (k : Fin (n - 1))
    (hpar : (-1 : ℝ) ^ (k.val + 1) = (-1 : ℝ) ^ n)
    {B : ℝ} (hB_mem : B ∈ Set.Ioo (Real.pi / 2) Real.pi)
    (hlam_lt : -(r' k)⁻¹ < lamOfB B)
    (hz_lt : (B / 𝒬        B) ^ n < (n.factorial : ℝ)) :
    1 < (-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k) := by
  let lam : ℝ := -(r' k)⁻¹
  have hlam_pos : 0 < lam := neg_pos.mpr (inv_lt_zero.mpr (hr'_neg k))
  rcases exists_lambert_root hlam_pos with ⟨z, hz_eq, hz_ge, hz_lt0, hzn⟩ |
      ⟨b, hb_mem, hb_eq, hz_eq, hz_re, _, hnorm_eq, _, _⟩
  · exact hale_lower_bound hn r' hr'_neg hr'_anti hr'_root k hpar hz_eq (Or.inr ⟨hz_ge, hz_lt0, hzn⟩)
  · have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb_mem.1
    have hB_pos : 0 < B := lt_trans (by positivity) hB_mem.1
    have hb_lt_B : b < B := by
      by_contra hle
      push Not at hle
      have hlam_ge : lamOfB B ≤ lamOfB b :=
        strictMonoOn_lamOfB.monotoneOn ⟨hB_pos, hB_mem.2⟩ ⟨hb_pos, hb_mem.2⟩ hle
      linarith
    have hnorm_lt_B : ‖(((-b * 𝒲        b / 𝒬        b : ℝ) : ℂ) + (b : ℂ) * Complex.I)‖ <
        B / 𝒬        B := by
      rw [hnorm_eq]
      exact strictMonoOn_div_sin ⟨hb_pos, hb_mem.2⟩ ⟨hB_pos, hB_mem.2⟩ hb_lt_B
    have hnorm_nn : 0 ≤ ‖(((-b * 𝒲        b / 𝒬        b : ℝ) : ℂ) + (b : ℂ) * Complex.I)‖ :=
      norm_nonneg _
    have hpow_lt : ‖(((-b * 𝒲        b / 𝒬        b : ℝ) : ℂ) + (b : ℂ) * Complex.I)‖ ^ n <
        (B / 𝒬        B) ^ n :=
      pow_lt_pow_left₀ hnorm_lt_B hnorm_nn (by omega)
    exact hale_lower_bound hn r' hr'_neg hr'_anti hr'_root k hpar hz_eq
      (Or.inl ⟨hz_re, lt_trans hpow_lt hz_lt⟩)

private lemma pPoly_eval_gt_one_of_AB {n : ℕ} (hn : 5 ≤ n) (r' : Fin (n - 1) → ℝ)
    (hr'_neg : ∀ i, r' i < 0) (hr'_anti : StrictAnti r')
    (hr'_root : ∀ i, (pPoly (n - 1)).IsRoot (r' i)) (k : Fin (n - 1))
    (hpar : (-1 : ℝ) ^ (k.val + 1) = (-1 : ℝ) ^ n)
    {A B : ℝ} (hA_nn : 0 ≤ A) (hB_mem : B ∈ Set.Ioc (Real.pi / 2) Real.pi)
    (hA : (-(r' k)⁻¹) ^ 2 ≤ (A ^ 2 + 2) * 𝒜        (2 * A))
    (hB : B = Real.pi ∨ -(r' k)⁻¹ < lamOfB B)
    (hAB : (A ^ 2 + B ^ 2) ^ n ≤ ((n.factorial : ℝ)) ^ 2) :
    1 < (-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k) := by
  let lam : ℝ := -(r' k)⁻¹
  have hlam_pos : 0 < lam := neg_pos.mpr (inv_lt_zero.mpr (hr'_neg k))
  rcases exists_lambert_root hlam_pos with ⟨z, hz_eq, hz_ge, hz_lt0, hzn⟩ |
      ⟨b, hb_mem, hb_eq, hz_eq, hz_re, hza, _, hnorm_sq, hlam_eq⟩
  · exact hale_lower_bound hn r' hr'_neg hr'_anti hr'_root k hpar hz_eq (Or.inr ⟨hz_ge, hz_lt0, hzn⟩)
  · have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb_mem.1
    have hB_pos : 0 < B := lt_trans (by positivity) hB_mem.1
    have hb_lt_B : b < B := by
      rcases hB with rfl | hB_lt
      · exact hb_mem.2
      · by_cases hpi : B = Real.pi
        · subst hpi; exact hb_mem.2
        · have hB_lt_pi : B < Real.pi := lt_of_le_of_ne hB_mem.2 hpi
          by_contra hle
          push Not at hle
          have hlam_ge : lamOfB B ≤ lamOfB b :=
            strictMonoOn_lamOfB.monotoneOn ⟨hB_pos, hB_lt_pi⟩ ⟨hb_pos, hb_mem.2⟩ hle
          linarith
    let a : ℝ := -b * 𝒲        b / 𝒬        b
    let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
    change 0 ≤ z.re at hz_re
    change z.re = a at hza
    change ‖z‖ ^ 2 = a ^ 2 + b ^ 2 at hnorm_sq
    change lam = ‖z‖ * 𝒜        a at hlam_eq
    have ha_lt_A : a < A := by
      by_contra hle
      push Not at hle
      have hb_sq_gt2 : 2 < b ^ 2 := by
        have hpi2 : Real.pi / 2 > (3.1415 : ℝ) / 2 := by linarith [𝔹            ]
        nlinarith [hb_mem.1]
      have ha_sq_ge : A ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ hA_nn hle 2
      have hexp_ge : 𝒜        (2 * A) ≤ 𝒜        (2 * a) := 𝓎.mpr               (by linarith)
      have hlam_sq : lam ^ 2 = (a ^ 2 + b ^ 2) * 𝒜        (2 * a) := by
        rw [hlam_eq, mul_pow, hnorm_sq, ← 𝒵               ]
        ring_nf
      have hlt_sq : (A ^ 2 + 2) * 𝒜        (2 * A) < (a ^ 2 + b ^ 2) * 𝒜        (2 * a) := by
        have h1 : A ^ 2 + 2 < a ^ 2 + b ^ 2 := by linarith
        have hpos1 : 0 < A ^ 2 + 2 := by positivity
        have hpos2 : 0 < 𝒜        (2 * A) := 𝓃            _
        calc
          (A ^ 2 + 2) * 𝒜        (2 * A) < (a ^ 2 + b ^ 2) * 𝒜        (2 * A) :=
            mul_lt_mul_of_pos_right h1 hpos2
          _ ≤ (a ^ 2 + b ^ 2) * 𝒜        (2 * a) :=
            mul_le_mul_of_nonneg_left hexp_ge (by positivity)
      linarith
    have hnorm_sq_lt : ‖z‖ ^ 2 < A ^ 2 + B ^ 2 := by
      rw [hnorm_sq]
      have ha_sq : a ^ 2 < A ^ 2 := by
        have ha_nn : 0 ≤ a := by linarith
        nlinarith
      have hb_sq : b ^ 2 < B ^ 2 := by
        have hb_pos : 0 < b := lt_of_lt_of_le (by positivity) hb_mem.1
        nlinarith
      linarith
    have hpow_lt : (‖z‖ ^ n) ^ 2 < (A ^ 2 + B ^ 2) ^ n := by
      rw [← pow_mul, mul_comm n 2, pow_mul]
      exact pow_lt_pow_left₀ hnorm_sq_lt (sq_nonneg _) (by omega)
    have hpow_lt_fac : (‖z‖ ^ n) ^ 2 < ((n.factorial : ℝ)) ^ 2 := lt_of_lt_of_le hpow_lt hAB
    have hzn_lt : ‖z‖ ^ n < (n.factorial : ℝ) := by
      have hfac_nn : 0 ≤ (n.factorial : ℝ) := 𝔀               _
      nlinarith [pow_nonneg (norm_nonneg z) n]
    exact hale_lower_bound hn r' hr'_neg hr'_anti hr'_root k hpar hz_eq (Or.inl ⟨hz_re, hzn_lt⟩)

private lemma lam_lt_lam1_bound {n : ℕ} (hn : 5 ≤ n) (r' : Fin (n - 1) → ℝ)
    (hr'_neg : ∀ i, r' i < 0) (hr'_anti : StrictAnti r')
    (hr'_root : ∀ i, (pPoly (n - 1)).IsRoot (r' i)) (k : Fin (n - 1)) (hk : 1 ≤ k.val) :
    -(r' k)⁻¹ < (5 / 4 : ℝ) * (((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3) / (2 : ℝ) ^ (n - 2)) := by
  let i1 : Fin (n - 1) := ⟨1, by omega⟩
  have hle : r' k ≤ r' i1 := hr'_anti.antitone (show i1 ≤ k from hk)
  have hpos1 : 0 < -r' i1 := neg_pos.mpr (hr'_neg i1)
  have hinv := inv_anti₀ hpos1 (by linarith : -r' i1 ≤ -r' k)
  rw [inv_neg, inv_neg] at hinv
  exact lt_of_le_of_lt hinv (lam1_lt_bound hn r' hr'_neg hr'_anti hr'_root)

private lemma lamOfB_three_pi_div_four_gt : (30 : ℝ) < lamOfB (3 * Real.pi / 4) := by
  have hangle : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
  have hsin : 𝒬        (3 * Real.pi / 4) = 𝓢         2 / 2 := by
    rw [hangle, 𝔶              , 𝖍                   ]
  have hcos : 𝒲        (3 * Real.pi / 4) = -(𝓢         2 / 2) := by
    rw [hangle, 𝔷              , 𝖓                   ]
  have hsqrt2_pos : 0 < 𝓢         2 := 𝖉.mpr             (by norm_num)
  have hlam_eq : lamOfB (3 * Real.pi / 4) =
      (3 * Real.pi / (2 * 𝓢         2)) * 𝒜        (3 * Real.pi / 4) := by
    rw [lamOfB, hsin, hcos]
    have h1 : (3 * Real.pi / 4) / (𝓢         2 / 2) = 3 * Real.pi / (2 * 𝓢         2) := by
      field_simp [hsqrt2_pos.ne']
      ring
    have h2 : -(3 * Real.pi / 4) * -(𝓢         2 / 2) / (𝓢         2 / 2) = 3 * Real.pi / 4 := by
      field_simp [hsqrt2_pos.ne']
    rw [h1, h2]
  have hpi_gt : (3.1415 : ℝ) < Real.pi := 𝔹            
  have hsqrt2_lt : 𝓢         2 < 142 / 100 := (𝖊             (by norm_num)).mpr (by norm_num)
  have hq_gt : (331 / 100 : ℝ) < 3 * Real.pi / (2 * 𝓢         2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have harg_gt : (23 / 10 : ℝ) < 3 * Real.pi / 4 := by linarith
  have hexp_1 : (2.718 : ℝ) < 𝒜        1 := lt_trans (by norm_num) 𝔇                 
  have hexp_2 : (2.718 : ℝ) ^ 2 < 𝒜        2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, 𝒵               ]
    exact pow_lt_pow_left₀ hexp_1 (by norm_num) (by norm_num)
  have hexp_310 : (13 / 10 : ℝ) ≤ 𝒜        (3 / 10) := by
    linarith [𝓌                   (3 / 10 : ℝ)]
  have hexp_2310 : (96 / 10 : ℝ) < 𝒜        (23 / 10) := by
    rw [show (23 / 10 : ℝ) = 2 + 3 / 10 by norm_num, 𝓳           ]
    nlinarith [𝓃            2]
  have hexp_gt : (96 / 10 : ℝ) < 𝒜        (3 * Real.pi / 4) :=
    lt_of_lt_of_le hexp_2310 (𝓎.mpr               harg_gt.le)
  rw [hlam_eq]
  nlinarith

private lemma pPoly_eval_root_gt_one_small_n {n : ℕ} (hn : 5 ≤ n) (hn8 : n ≤ 8)
    (r' : Fin (n - 1) → ℝ) (hr'_neg : ∀ i, r' i < 0) (hr'_anti : StrictAnti r')
    (hr'_root : ∀ i, (pPoly (n - 1)).IsRoot (r' i)) (k : Fin (n - 1))
    (hk : 1 ≤ k.val) (hpar : (-1 : ℝ) ^ (k.val + 1) = (-1 : ℝ) ^ n) :
    1 < (-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k) := by
  let B : ℝ := 3 * Real.pi / 4
  have hB_mem : B ∈ Set.Ioc (Real.pi / 2) Real.pi := by
    refine ⟨?_, ?_⟩ <;> dsimp [B] <;> linarith [𝓏          ]
  have hB_lt_lam : (30 : ℝ) < lamOfB B := lamOfB_three_pi_div_four_gt
  have hpi_lt : Real.pi < 3.1416 := 𝔞            
  have hB_sq_le : B ^ 2 ≤ 5552 / 1000 := by
    dsimp [B]
    nlinarith [𝓏          ]
  have hlam_lt_b : -(r' k)⁻¹ <
      (5 / 4 : ℝ) * (((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3) / (2 : ℝ) ^ (n - 2)) :=
    lam_lt_lam1_bound hn r' hr'_neg hr'_anti hr'_root k hk
  have hlam_pos : 0 < -(r' k)⁻¹ := neg_pos.mpr (inv_lt_zero.mpr (hr'_neg k))
  have hexp_1 : (2.718 : ℝ) < 𝒜        1 := lt_trans (by norm_num) 𝔇                 
  interval_cases n
  · have hlam_lt : -(r' k)⁻¹ < 135 / 32 := by
      have heq : (5 / 4 : ℝ) * (((5 - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (5 - 3) / (2 : ℝ) ^ (5 - 2)) =
          135 / 32 := by norm_num
      linarith
    have hA : (-(r' k)⁻¹) ^ 2 ≤ (1 ^ 2 + 2) * 𝒜        (2 * 1) := by
      have hsq : (-(r' k)⁻¹) ^ 2 < (135 / 32 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hlam_lt hlam_pos.le (by norm_num)
      have hexp2 : (2.718 : ℝ) ^ 2 < 𝒜        (2 * 1) := by
        rw [show (2 * 1 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, 𝒵               ]
        exact pow_lt_pow_left₀ hexp_1 (by norm_num) (by norm_num)
      nlinarith
    have hAB : ((1 : ℝ) ^ 2 + B ^ 2) ^ 5 ≤ ((𝒷             5 : ℝ)) ^ 2 := by
      have h1 : (1 : ℝ) ^ 2 + B ^ 2 ≤ 1 ^ 2 + 5552 / 1000 := by linarith
      have hpow : ((1 : ℝ) ^ 2 + B ^ 2) ^ 5 ≤ (1 ^ 2 + 5552 / 1000 : ℝ) ^ 5 :=
        pow_le_pow_left₀ (by positivity) h1 5
      exact hpow.trans (by norm_num [𝒷            ])
    exact pPoly_eval_gt_one_of_AB (by omega) r' hr'_neg hr'_anti hr'_root k hpar
      (by norm_num) hB_mem hA (Or.inr (by linarith)) hAB
  · have hlam_lt : -(r' k)⁻¹ < 135 / 16 := by
      have heq : (5 / 4 : ℝ) * (((6 - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (6 - 3) / (2 : ℝ) ^ (6 - 2)) =
          135 / 16 := by norm_num
      linarith
    have hA : (-(r' k)⁻¹) ^ 2 ≤ ((3 / 2 : ℝ) ^ 2 + 2) * 𝒜        (2 * (3 / 2)) := by
      have hsq : (-(r' k)⁻¹) ^ 2 < (135 / 16 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hlam_lt hlam_pos.le (by norm_num)
      have hexp3 : (2.718 : ℝ) ^ 3 < 𝒜        (2 * (3 / 2)) := by
        rw [show (2 * (3 / 2 : ℝ)) = ((3 : ℕ) : ℝ) * 1 by norm_num, 𝒵               ]
        exact pow_lt_pow_left₀ hexp_1 (by norm_num) (by norm_num)
      nlinarith
    have hAB : ((3 / 2 : ℝ) ^ 2 + B ^ 2) ^ 6 ≤ ((𝒷             6 : ℝ)) ^ 2 := by
      have h1 : (3 / 2 : ℝ) ^ 2 + B ^ 2 ≤ (3 / 2) ^ 2 + 5552 / 1000 := by linarith
      have hpow : ((3 / 2 : ℝ) ^ 2 + B ^ 2) ^ 6 ≤ ((3 / 2) ^ 2 + 5552 / 1000 : ℝ) ^ 6 :=
        pow_le_pow_left₀ (by positivity) h1 6
      exact hpow.trans (by norm_num [𝒷            ])
    exact pPoly_eval_gt_one_of_AB (by omega) r' hr'_neg hr'_anti hr'_root k hpar
      (by norm_num) hB_mem hA (Or.inr (by linarith)) hAB
  · have hlam_lt : -(r' k)⁻¹ < 2025 / 128 := by
      have heq : (5 / 4 : ℝ) * (((7 - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (7 - 3) / (2 : ℝ) ^ (7 - 2)) =
          2025 / 128 := by norm_num
      linarith
    have hA : (-(r' k)⁻¹) ^ 2 ≤ ((2 : ℝ) ^ 2 + 2) * 𝒜        (2 * 2) := by
      have hsq : (-(r' k)⁻¹) ^ 2 < (2025 / 128 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hlam_lt hlam_pos.le (by norm_num)
      have hexp4 : (2.718 : ℝ) ^ 4 < 𝒜        (2 * 2) := by
        rw [show (2 * 2 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, 𝒵               ]
        exact pow_lt_pow_left₀ hexp_1 (by norm_num) (by norm_num)
      nlinarith
    have hAB : ((2 : ℝ) ^ 2 + B ^ 2) ^ 7 ≤ ((𝒷             7 : ℝ)) ^ 2 := by
      have h1 : (2 : ℝ) ^ 2 + B ^ 2 ≤ 2 ^ 2 + 5552 / 1000 := by linarith
      have hpow : ((2 : ℝ) ^ 2 + B ^ 2) ^ 7 ≤ (2 ^ 2 + 5552 / 1000 : ℝ) ^ 7 :=
        pow_le_pow_left₀ (by positivity) h1 7
      exact hpow.trans (by norm_num [𝒷            ])
    exact pPoly_eval_gt_one_of_AB (by omega) r' hr'_neg hr'_anti hr'_root k hpar
      (by norm_num) hB_mem hA (Or.inr (by linarith)) hAB
  · have hlam_lt : -(r' k)⁻¹ < 3645 / 128 := by
      have heq : (5 / 4 : ℝ) * (((8 - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (8 - 3) / (2 : ℝ) ^ (8 - 2)) =
          3645 / 128 := by norm_num
      linarith
    have hA : (-(r' k)⁻¹) ^ 2 ≤ ((5 / 2 : ℝ) ^ 2 + 2) * 𝒜        (2 * (5 / 2)) := by
      have hsq : (-(r' k)⁻¹) ^ 2 < (3645 / 128 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hlam_lt hlam_pos.le (by norm_num)
      have hexp5 : (2.718 : ℝ) ^ 5 < 𝒜        (2 * (5 / 2)) := by
        rw [show (2 * (5 / 2 : ℝ)) = ((5 : ℕ) : ℝ) * 1 by norm_num, 𝒵               ]
        exact pow_lt_pow_left₀ hexp_1 (by norm_num) (by norm_num)
      nlinarith
    have hAB : ((5 / 2 : ℝ) ^ 2 + B ^ 2) ^ 8 ≤ ((𝒷             8 : ℝ)) ^ 2 := by
      have h1 : (5 / 2 : ℝ) ^ 2 + B ^ 2 ≤ (5 / 2) ^ 2 + 5552 / 1000 := by linarith
      have hpow : ((5 / 2 : ℝ) ^ 2 + B ^ 2) ^ 8 ≤ ((5 / 2) ^ 2 + 5552 / 1000 : ℝ) ^ 8 :=
        pow_le_pow_left₀ (by positivity) h1 8
      exact hpow.trans (by norm_num [𝒷            ])
    exact pPoly_eval_gt_one_of_AB (by omega) r' hr'_neg hr'_anti hr'_root k hpar
      (by norm_num) hB_mem hA (Or.inr (by linarith)) hAB

private lemma two_le_exp_seven_tenths : (2 : ℝ) ≤ 𝒜        (7 / 10) := by
  have hsum := 𝖈                         (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
  rw [𝒞                    , 𝒞                    , 𝒞                    ,
    𝒞                    , 𝒸                    ] at hsum
  norm_num [𝒷            ] at hsum
  linarith

private lemma div_exp_pow_le_fac (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) / 𝒜        1) ^ n ≤ (n.factorial : ℝ) := by
  induction n, hn using 𝓯                with
  | base =>
    simp only [𝓿           , pow_one, 𝔴                ]
    exact div_le_one_of_le₀ (by linarith [𝓌                   (1 : ℝ)]) (𝓃            1).le
  | succ m hm ih =>
    have hm_pos : (0 : ℝ) < (m : ℝ) := 𝒰.mpr            hm
    have hexp_pos : 0 < 𝒜        1 := 𝓃            1
    have h1_le : ((m + 1 : ℝ) / (m : ℝ)) ^ m ≤ 𝒜        1 := by
      have hadd : (m + 1 : ℝ) / (m : ℝ) = 1 / (m : ℝ) + 1 := by
        field_simp [hm_pos.ne']
        ring
      rw [hadd]
      have hle := pow_le_pow_left₀ (by positivity) (𝓌                   (1 / (m : ℝ))) m
      rwa [← 𝒵               , mul_one_div, div_self hm_pos.ne'] at hle
    have hpow_eq : (((m + 1 : ℕ) : ℝ) / 𝒜        1) ^ (m + 1) =
        (m + 1 : ℝ) * ((m : ℝ) / 𝒜        1) ^ m * ((((m + 1 : ℝ) / (m : ℝ)) ^ m) / 𝒜        1) := by
      push_cast
      rw [pow_succ', div_pow, div_pow, div_pow]
      field_simp [hm_pos.ne', hexp_pos.ne']
    have hq_le : (((m + 1 : ℝ) / (m : ℝ)) ^ m) / 𝒜        1 ≤ 1 :=
      (div_le_one hexp_pos).mpr h1_le
    have hm_nonneg : 0 ≤ (m + 1 : ℝ) * ((m : ℝ) / 𝒜        1) ^ m := by positivity
    calc
      (((m + 1 : ℕ) : ℝ) / 𝒜        1) ^ (m + 1)
        = (m + 1 : ℝ) * ((m : ℝ) / 𝒜        1) ^ m * ((((m + 1 : ℝ) / (m : ℝ)) ^ m) / 𝒜        1) := hpow_eq
      _ ≤ (m + 1 : ℝ) * ((m : ℝ) / 𝒜        1) ^ m * 1 := mul_le_mul_of_nonneg_left hq_le hm_nonneg
      _ ≤ (m + 1 : ℝ) * (m.factorial : ℝ) := by
          rw [mul_one]
          exact mul_le_mul_of_nonneg_left ih (by positivity)
      _ = ((m + 1).factorial : ℝ) := by
          rw [𝓣                 , 𝔎           ]
          push_cast; ring

private lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : 𝒜        x ≤ (1 - x)⁻¹ := by
  have h1 : 0 < 1 - x := sub_pos.mpr hx
  have h2 : 1 - x ≤ 𝒜        (-x) := by linarith [𝓌                   (-x)]
  rw [𝕀           ] at h2
  have h3 := inv_anti₀ h1 h2
  rwa [inv_inv] at h3

private lemma ab_pow_le_fac_sq (n : ℕ) (hn : 12 ≤ n) :
    ((49 / 400 : ℝ) * (n : ℝ) ^ 2 + 10) ^ n ≤ ((n.factorial : ℝ)) ^ 2 := by
  by_cases hn28 : 28 ≤ n
  · have hexp_lt : 𝒜        1 < 2.7183 := lt_trans 𝔅                  (by norm_num)
    have hexp_pos : 0 < 𝒜        1 := 𝓃            1
    have hn_ge : (28 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn28
    have hquad : (49 / 400 : ℝ) * (n : ℝ) ^ 2 + 10 ≤ ((n : ℝ) / 𝒜        1) ^ 2 := by
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hexp_pos)]
      have hexp_sq : 𝒜        1 ^ 2 < 2.7183 ^ 2 := pow_lt_pow_left₀ hexp_lt hexp_pos.le (by norm_num)
      nlinarith
    have hpow := pow_le_pow_left₀ (by positivity) hquad n
    rw [← pow_mul, mul_comm 2 n, pow_mul] at hpow
    have hfac := pow_le_pow_left₀ (by positivity) (div_exp_pow_le_fac n (by omega)) 2
    exact hpow.trans hfac
  · have hn_le27 : n ≤ 27 := by omega
    let f : ℕ → ℝ := fun m => (49 / 400 : ℝ) * (m : ℝ) ^ 2 + 10
    have hstep_ge : ∀ m : ℕ, 12 ≤ m → m ≤ 26 →
        𝒜        ((m : ℝ) * (f (m + 1) - f m) / f m) * f (m + 1) ≤ ((m + 1 : ℝ)) ^ 2 := by
      intro m hm12 hm26
      have hexp_1 : 𝒜        1 < 2.7183 := lt_trans 𝔅                  (by norm_num)
      have hf_pos : 0 < f m := by dsimp [f]; positivity
      have hm_cast12 : (12 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm12
      have hdiff_eq : f (m + 1) - f m = (49 / 400 : ℝ) * (2 * (m : ℝ) + 1) := by
        dsimp [f]; push_cast; ring
      have hE_eq : (m : ℝ) * (f (m + 1) - f m) / f m =
          (49 * (m : ℝ) * (2 * (m : ℝ) + 1)) / (49 * (m : ℝ) ^ 2 + 4000) := by
        rw [hdiff_eq]
        dsimp [f]
        field_simp
        ring
      by_cases hm16 : m ≤ 16
      · have hm_le : (m : ℝ) ≤ 16 := by exact_mod_cast hm16
        have hE_le : (m : ℝ) * (f (m + 1) - f m) / f m ≤ 8 / 5 := by
          rw [hE_eq, div_le_iff₀ (by positivity)]
          nlinarith
        have hexp_le : 𝒜        (8 / 5 : ℝ) ≤ 2.7183 * (5 / 4) ^ 3 := by
          rw [show (8 / 5 : ℝ) = 1 + 3 * (1 / 5 : ℝ) by norm_num, 𝓳           ,
            show (3 : ℝ) * (1 / 5 : ℝ) = ((3 : ℕ) : ℝ) * (1 / 5 : ℝ) by norm_num, 𝒵               ]
          have h15 : 𝒜        (1 / 5 : ℝ) ≤ 5 / 4 := by
            simpa using (exp_le_inv_one_sub (by norm_num : (1 / 5 : ℝ) < 1)).trans (by norm_num)
          have h15_3 : 𝒜        (1 / 5 : ℝ) ^ 3 ≤ (5 / 4 : ℝ) ^ 3 :=
            pow_le_pow_left₀ (𝓃            _).le h15 3
          have hmul_exp := mul_le_mul hexp_1.le h15_3 (by positivity) (by positivity)
          linarith
        have hexp_E : 𝒜        ((m : ℝ) * (f (m + 1) - f m) / f m) ≤ 2.7183 * (5 / 4) ^ 3 :=
          (𝓎.mpr               hE_le).trans hexp_le
        have hf_nonneg : 0 ≤ f (m + 1) := by dsimp [f]; positivity
        have hmul1 : 𝒜        ((m : ℝ) * (f (m + 1) - f m) / f m) * f (m + 1) ≤
            (2.7183 * (5 / 4) ^ 3) * f (m + 1) := mul_le_mul_of_nonneg_right hexp_E hf_nonneg
        have hm1_ge : (13 : ℝ) ≤ (m + 1 : ℝ) := by linarith
        have hpoly : (2.7183 * (5 / 4) ^ 3) * f (m + 1) ≤ ((m + 1 : ℝ)) ^ 2 := by
          dsimp [f]; push_cast; nlinarith
        exact hmul1.trans hpoly
      · by_cases hm21 : m ≤ 21
        · have hm_ge17 : (17 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 17 ≤ m)
          have hm_le : (m : ℝ) ≤ 21 := by exact_mod_cast hm21
          have hE_le : (m : ℝ) * (f (m + 1) - f m) / f m ≤ 7 / 4 := by
            rw [hE_eq, div_le_iff₀ (by positivity)]
            nlinarith
          have hexp_le : 𝒜        (7 / 4 : ℝ) ≤ 2.7183 * (4 / 3) ^ 3 := by
            rw [show (7 / 4 : ℝ) = 1 + 3 * (1 / 4 : ℝ) by norm_num, 𝓳           ,
              show (3 : ℝ) * (1 / 4 : ℝ) = ((3 : ℕ) : ℝ) * (1 / 4 : ℝ) by norm_num, 𝒵               ]
            have h14 : 𝒜        (1 / 4 : ℝ) ≤ 4 / 3 := by
              simpa using (exp_le_inv_one_sub (by norm_num : (1 / 4 : ℝ) < 1)).trans (by norm_num)
            have h14_3 : 𝒜        (1 / 4 : ℝ) ^ 3 ≤ (4 / 3 : ℝ) ^ 3 :=
              pow_le_pow_left₀ (𝓃            _).le h14 3
            have hmul_exp := mul_le_mul hexp_1.le h14_3 (by positivity) (by positivity)
            linarith
          have hexp_E : 𝒜        ((m : ℝ) * (f (m + 1) - f m) / f m) ≤ 2.7183 * (4 / 3) ^ 3 :=
            (𝓎.mpr               hE_le).trans hexp_le
          have hf_nonneg : 0 ≤ f (m + 1) := by dsimp [f]; positivity
          have hmul1 : 𝒜        ((m : ℝ) * (f (m + 1) - f m) / f m) * f (m + 1) ≤
              (2.7183 * (4 / 3) ^ 3) * f (m + 1) := mul_le_mul_of_nonneg_right hexp_E hf_nonneg
          have hm1_ge : (18 : ℝ) ≤ (m + 1 : ℝ) := by linarith
          have hpoly : (2.7183 * (4 / 3) ^ 3) * f (m + 1) ≤ ((m + 1 : ℝ)) ^ 2 := by
            dsimp [f]; push_cast; nlinarith
          exact hmul1.trans hpoly
        · have hm_ge22 : (22 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 22 ≤ m)
          have hm_le : (m : ℝ) ≤ 26 := by exact_mod_cast hm26
          have hE_le : (m : ℝ) * (f (m + 1) - f m) / f m ≤ 11 / 6 := by
            rw [hE_eq, div_le_iff₀ (by positivity)]
            nlinarith
          have hexp_le : 𝒜        (11 / 6 : ℝ) ≤ 2.7183 * (6 / 5) ^ 5 := by
            rw [show (11 / 6 : ℝ) = 1 + 5 * (1 / 6 : ℝ) by norm_num, 𝓳           ,
              show (5 : ℝ) * (1 / 6 : ℝ) = ((5 : ℕ) : ℝ) * (1 / 6 : ℝ) by norm_num, 𝒵               ]
            have h16 : 𝒜        (1 / 6 : ℝ) ≤ 6 / 5 := by
              simpa using (exp_le_inv_one_sub (by norm_num : (1 / 6 : ℝ) < 1)).trans (by norm_num)
            have h16_5 : 𝒜        (1 / 6 : ℝ) ^ 5 ≤ (6 / 5 : ℝ) ^ 5 :=
              pow_le_pow_left₀ (𝓃            _).le h16 5
            have hmul_exp := mul_le_mul hexp_1.le h16_5 (by positivity) (by positivity)
            linarith
          have hexp_E : 𝒜        ((m : ℝ) * (f (m + 1) - f m) / f m) ≤ 2.7183 * (6 / 5) ^ 5 :=
            (𝓎.mpr               hE_le).trans hexp_le
          have hf_nonneg : 0 ≤ f (m + 1) := by dsimp [f]; positivity
          have hmul1 : 𝒜        ((m : ℝ) * (f (m + 1) - f m) / f m) * f (m + 1) ≤
              (2.7183 * (6 / 5) ^ 5) * f (m + 1) := mul_le_mul_of_nonneg_right hexp_E hf_nonneg
          have hm1_ge : (23 : ℝ) ≤ (m + 1 : ℝ) := by linarith
          have hpoly : (2.7183 * (6 / 5) ^ 5) * f (m + 1) ≤ ((m + 1 : ℝ)) ^ 2 := by
            dsimp [f]; push_cast; nlinarith
          exact hmul1.trans hpoly
    have hind : ∀ m : ℕ, 12 ≤ m → m ≤ 27 → f m ^ m ≤ ((m.factorial : ℝ)) ^ 2 := by
      intro m hm12 hm27
      induction m, hm12 using 𝓯                with
      | base =>
        dsimp [f]
        norm_num [𝒷            ]
      | succ k hk12 ih =>
        have hk26 : k ≤ 26 := by omega
        have ih' := ih (by omega)
        have hfk_pos : 0 < f k := by dsimp [f]; positivity
        have hfk1_nn : 0 ≤ f (k + 1) := by dsimp [f]; positivity
        have hratio_le : f (k + 1) / f k ≤ 𝒜        ((f (k + 1) - f k) / f k) := by
          have heq : f (k + 1) / f k = (f (k + 1) - f k) / f k + 1 := by
            field_simp [hfk_pos.ne']
            ring
          rw [heq]
          exact 𝓌                   _
        have hpow_ratio : (f (k + 1) / f k) ^ k ≤ 𝒜        ((k : ℝ) * (f (k + 1) - f k) / f k) := by
          have h1 := pow_le_pow_left₀ (div_nonneg hfk1_nn hfk_pos.le) hratio_le k
          rw [← 𝒵               ] at h1
          simpa [mul_div_assoc] using h1
        have hpow_eq : f (k + 1) ^ (k + 1) = f k ^ k * ((f (k + 1) / f k) ^ k * f (k + 1)) := by
          rw [pow_succ, div_pow]
          field_simp [hfk_pos.ne']
        have hstep1 : (f (k + 1) / f k) ^ k * f (k + 1) ≤ ((k + 1 : ℝ)) ^ 2 :=
          (mul_le_mul_of_nonneg_right hpow_ratio hfk1_nn).trans (hstep_ge k hk12 hk26)
        calc
          f (k + 1) ^ (k + 1)
            = f k ^ k * ((f (k + 1) / f k) ^ k * f (k + 1)) := hpow_eq
          _ ≤ ((k.factorial : ℝ)) ^ 2 * ((k + 1 : ℝ)) ^ 2 :=
              mul_le_mul ih' hstep1 (by positivity) (by positivity)
          _ = (((k + 1).factorial : ℝ)) ^ 2 := by
              rw [𝓣                 , 𝔎           ]
              push_cast; ring
    exact hind n hn hn_le27

private lemma pPoly_eval_root_gt_one_large_ge2 {n : ℕ} (hn : 9 ≤ n) (r' : Fin (n - 1) → ℝ)
    (hr'_neg : ∀ i, r' i < 0) (hr'_anti : StrictAnti r')
    (hr'_root : ∀ i, (pPoly (n - 1)).IsRoot (r' i)) (k : Fin (n - 1))
    (hk2 : 2 ≤ k.val) (hpar : (-1 : ℝ) ^ (k.val + 1) = (-1 : ℝ) ^ n) :
    1 < (-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k) := by
  have hB_mem : Real.pi ∈ Set.Ioc (Real.pi / 2) Real.pi := ⟨by linarith [𝓏          ], le_rfl⟩
  have hlam_sq := lam_ge2_sq_lt_bound (by omega) r' hr'_neg hr'_anti hr'_root k hk2
  have hpi_lt : Real.pi < 3.1416 := 𝔞            
  have hpi_sq_987 : Real.pi ^ 2 < 987 / 100 := by nlinarith [𝓏          ]
  have hpi_sq_10 : Real.pi ^ 2 ≤ 10 := by linarith
  have hexp_1 : (2.718 : ℝ) < 𝒜        1 := lt_trans (by norm_num) 𝔇                 
  by_cases hn12 : 12 ≤ n
  · let A : ℝ := (7 / 20 : ℝ) * (n : ℝ)
    have hA_nn : 0 ≤ A := by dsimp [A]; positivity
    have hA : (-(r' k)⁻¹) ^ 2 ≤ (A ^ 2 + 2) * 𝒜        (2 * A) := by
      have hexp_pow : (2 : ℝ) ^ n ≤ 𝒜        (2 * A) := by
        have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) two_le_exp_seven_tenths n
        rw [← 𝒵               ] at h1
        have harg : (n : ℝ) * (7 / 10 : ℝ) = 2 * A := by dsimp [A]; ring
        rwa [harg] at h1
      have hquad : (5 / 64 : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) ≤ A ^ 2 + 2 := by
        have hnm2 : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast 𝕁          n 2
        have hnm3 : ((n - 3 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast 𝕁          n 3
        have hnn2 : (0 : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := 𝔀               _
        have hnn3 : (0 : ℝ) ≤ ((n - 3 : ℕ) : ℝ) := 𝔀               _
        have hmul : ((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ) ≤ (n : ℝ) * (n : ℝ) :=
          mul_le_mul hnm2 hnm3 hnn3 (𝔀               n)
        dsimp [A]
        nlinarith
      have hprod := mul_le_mul hquad hexp_pow (by positivity) (by positivity)
      exact hlam_sq.le.trans hprod
    have hAB : (A ^ 2 + Real.pi ^ 2) ^ n ≤ ((n.factorial : ℝ)) ^ 2 := by
      have h1 : A ^ 2 + Real.pi ^ 2 ≤ (49 / 400 : ℝ) * (n : ℝ) ^ 2 + 10 := by
        dsimp [A]; linarith
      have hpow : (A ^ 2 + Real.pi ^ 2) ^ n ≤ ((49 / 400 : ℝ) * (n : ℝ) ^ 2 + 10) ^ n :=
        pow_le_pow_left₀ (by positivity) h1 n
      exact hpow.trans (ab_pow_le_fac_sq n hn12)
    exact pPoly_eval_gt_one_of_AB (by omega) r' hr'_neg hr'_anti hr'_root k hpar
      hA_nn hB_mem hA (Or.inl rfl) hAB
  · interval_cases n
    · have hlam_lt : (-(r' k)⁻¹) ^ 2 < 1680 := by
        have heq : (5 / 64 : ℝ) * ((9 - 2 : ℕ) : ℝ) * ((9 - 3 : ℕ) : ℝ) * (2 : ℝ) ^ 9 = 1680 := by norm_num
        linarith
      have hA : (-(r' k)⁻¹) ^ 2 ≤ ((8 / 3 : ℝ) ^ 2 + 2) * 𝒜        (2 * (8 / 3)) := by
        have hexp5 : (2.718 : ℝ) ^ 5 < 𝒜        5 := by
          rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) * 1 by norm_num, 𝒵               ]
          exact pow_lt_pow_left₀ hexp_1 (by norm_num) (by norm_num)
        have hexp13 : (4 / 3 : ℝ) ≤ 𝒜        (1 / 3) := by linarith [𝓌                   (1 / 3 : ℝ)]
        have hexp_eq : 𝒜        (2 * (8 / 3 : ℝ)) = 𝒜        5 * 𝒜        (1 / 3) := by
          rw [← 𝓳           ]; ring_nf
        rw [hexp_eq]
        nlinarith [𝓃            5]
      have hAB : ((8 / 3 : ℝ) ^ 2 + Real.pi ^ 2) ^ 9 ≤ ((𝒷             9 : ℝ)) ^ 2 := by
        have h1 : (8 / 3 : ℝ) ^ 2 + Real.pi ^ 2 ≤ (8 / 3) ^ 2 + 987 / 100 := by linarith
        have hpow : ((8 / 3 : ℝ) ^ 2 + Real.pi ^ 2) ^ 9 ≤ ((8 / 3) ^ 2 + 987 / 100 : ℝ) ^ 9 :=
          pow_le_pow_left₀ (by positivity) h1 9
        exact hpow.trans (by norm_num [𝒷            ])
      exact pPoly_eval_gt_one_of_AB (by omega) r' hr'_neg hr'_anti hr'_root k hpar
        (by norm_num) hB_mem hA (Or.inl rfl) hAB
    · have hlam_lt : (-(r' k)⁻¹) ^ 2 < 4480 := by
        have heq : (5 / 64 : ℝ) * ((10 - 2 : ℕ) : ℝ) * ((10 - 3 : ℕ) : ℝ) * (2 : ℝ) ^ 10 = 4480 := by norm_num
        linarith
      have hA : (-(r' k)⁻¹) ^ 2 ≤ ((31 / 10 : ℝ) ^ 2 + 2) * 𝒜        (2 * (31 / 10)) := by
        have hexp6 : (2.718 : ℝ) ^ 6 < 𝒜        6 := by
          rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) * 1 by norm_num, 𝒵               ]
          exact pow_lt_pow_left₀ hexp_1 (by norm_num) (by norm_num)
        have hexp15 : (6 / 5 : ℝ) ≤ 𝒜        (1 / 5) := by linarith [𝓌                   (1 / 5 : ℝ)]
        have hexp_eq : 𝒜        (2 * (31 / 10 : ℝ)) = 𝒜        6 * 𝒜        (1 / 5) := by
          rw [← 𝓳           ]; ring_nf
        rw [hexp_eq]
        nlinarith [𝓃            6]
      have hAB : ((31 / 10 : ℝ) ^ 2 + Real.pi ^ 2) ^ 10 ≤ ((𝒷             10 : ℝ)) ^ 2 := by
        have h1 : (31 / 10 : ℝ) ^ 2 + Real.pi ^ 2 ≤ (31 / 10) ^ 2 + 987 / 100 := by linarith
        have hpow : ((31 / 10 : ℝ) ^ 2 + Real.pi ^ 2) ^ 10 ≤ ((31 / 10) ^ 2 + 987 / 100 : ℝ) ^ 10 :=
          pow_le_pow_left₀ (by positivity) h1 10
        exact hpow.trans (by norm_num [𝒷            ])
      exact pPoly_eval_gt_one_of_AB (by omega) r' hr'_neg hr'_anti hr'_root k hpar
        (by norm_num) hB_mem hA (Or.inl rfl) hAB
    · have hlam_lt : (-(r' k)⁻¹) ^ 2 < 11520 := by
        have heq : (5 / 64 : ℝ) * ((11 - 2 : ℕ) : ℝ) * ((11 - 3 : ℕ) : ℝ) * (2 : ℝ) ^ 11 = 11520 := by norm_num
        linarith
      have hA : (-(r' k)⁻¹) ^ 2 ≤ ((7 / 2 : ℝ) ^ 2 + 2) * 𝒜        (2 * (7 / 2)) := by
        have hexp7 : (2.718 : ℝ) ^ 7 < 𝒜        7 := by
          rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, 𝒵               ]
          exact pow_lt_pow_left₀ hexp_1 (by norm_num) (by norm_num)
        have heq : (2 * (7 / 2 : ℝ)) = 7 := by ring
        rw [heq]
        nlinarith
      have hAB : ((7 / 2 : ℝ) ^ 2 + Real.pi ^ 2) ^ 11 ≤ ((𝒷             11 : ℝ)) ^ 2 := by
        have h1 : (7 / 2 : ℝ) ^ 2 + Real.pi ^ 2 ≤ (7 / 2) ^ 2 + 987 / 100 := by linarith
        have hpow : ((7 / 2 : ℝ) ^ 2 + Real.pi ^ 2) ^ 11 ≤ ((7 / 2) ^ 2 + 987 / 100 : ℝ) ^ 11 :=
          pow_le_pow_left₀ (by positivity) h1 11
        exact hpow.trans (by norm_num [𝒷            ])
      exact pPoly_eval_gt_one_of_AB (by omega) r' hr'_neg hr'_anti hr'_root k hpar
        (by norm_num) hB_mem hA (Or.inl rfl) hAB

private noncomputable def u1Bound (n : ℕ) : ℝ :=
  (3 / 2 : ℝ) * (2 : ℝ) ^ (n - 2) / (((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3))

private lemma u1Bound_pos {n : ℕ} (hn : 4 ≤ n) : 0 < u1Bound n := by
  dsimp [u1Bound]
  have hn2 : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := 𝒰.mpr            (by omega)
  positivity

private lemma pCoeff_step_le_third {n : ℕ} (hn : 10 ≤ n) {j : ℕ} (hj1 : 2 ≤ j)
    (hj2 : j + 1 ≤ n - 1) :
    pCoeff (n - 1) (j + 1) * u1Bound n ≤ (1 / 3 : ℝ) * pCoeff (n - 1) j := by
  dsimp [pCoeff, u1Bound]
  have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := 𝒰.mpr            (by omega)
  have hsub1 : n - 1 - (j + 1) = n - 2 - j := by omega
  have hsub2 : n - 1 - j = (n - 2 - j) + 1 := by omega
  have hfac_step : ((n - 1 - j).factorial : ℝ) =
      ((n - 1 - j : ℕ) : ℝ) * ((n - 2 - j).factorial : ℝ) := by
    simpa [show n - 1 - (j + 1) = n - 2 - j by omega] using
      cast_factorial_sub_succ (n - 1) j (by omega)
  have hnj_pos : (0 : ℝ) < ((n - 1 - j : ℕ) : ℝ) := 𝒰.mpr            (by omega)
  have hfac_pos : (0 : ℝ) < ((n - 2 - j).factorial : ℝ) :=
    𝒰.mpr            (𝒱                 _)
  rw [hsub1, hfac_step]
  have hadd1 : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
  rw [hadd1]
  have hj2_pow : ((j : ℝ) + 2) ^ (n - 2 - j) * (3 : ℝ) ^ (n - 2 - j) ≤
      (4 : ℝ) ^ (n - 2 - j) * ((j : ℝ) + 1) ^ (n - 2 - j) := by
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    nlinarith
  have h43_pow : 3 * (4 : ℝ) ^ (n - 2 - j) * (2 : ℝ) ^ (n - 3) ≤
      (3 : ℝ) ^ (n - 2 - j) * (3 : ℝ) ^ (n - 3) := by
    have h43 : (4 : ℝ) ^ (n - 2 - j) * (3 : ℝ) ^ (n - 4) ≤
        (3 : ℝ) ^ (n - 2 - j) * (4 : ℝ) ^ (n - 4) := by
      have hexp : n - 2 - j ≤ n - 4 := by omega
      have hdiv : ((4 / 3 : ℝ) ^ (n - 2 - j)) ≤ (4 / 3 : ℝ) ^ (n - 4) :=
        pow_le_pow_right₀ (by norm_num) hexp
      rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at hdiv
      linarith
    have h89 : (8 : ℝ) ^ (n - 4) ≤ (9 : ℝ) ^ (n - 4) * (1 / 2 : ℝ) := by
      have hexp6 : 6 ≤ n - 4 := by omega
      have hpow6 : (8 / 9 : ℝ) ^ (n - 4) ≤ (8 / 9 : ℝ) ^ 6 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hexp6
      have hnum : (8 / 9 : ℝ) ^ 6 ≤ 1 / 2 := by norm_num
      have hle := hpow6.trans hnum
      rw [div_pow, div_le_iff₀ (by positivity)] at hle
      linarith
    have hpow2 : (2 : ℝ) ^ (n - 3) = 2 * (2 : ℝ) ^ (n - 4) := by
      rw [show n - 3 = (n - 4) + 1 by omega, pow_succ']
    have hpow3 : (3 : ℝ) ^ (n - 3) = 3 * (3 : ℝ) ^ (n - 4) := by
      rw [show n - 3 = (n - 4) + 1 by omega, pow_succ']
    have h8_eq : (8 : ℝ) ^ (n - 4) = (4 : ℝ) ^ (n - 4) * (2 : ℝ) ^ (n - 4) := by
      rw [← mul_pow]; norm_num
    have h9_eq : (9 : ℝ) ^ (n - 4) = (3 : ℝ) ^ (n - 4) * (3 : ℝ) ^ (n - 4) := by
      rw [← mul_pow]; norm_num
    rw [hpow2, hpow3]
    have hmul_3 : 3 * (4 : ℝ) ^ (n - 2 - j) * (2 * (2 : ℝ) ^ (n - 4)) * (3 : ℝ) ^ (n - 4) ≤
        (3 : ℝ) ^ (n - 2 - j) * (3 * (3 : ℝ) ^ (n - 4)) * (3 : ℝ) ^ (n - 4) := by
      calc
        3 * (4 : ℝ) ^ (n - 2 - j) * (2 * (2 : ℝ) ^ (n - 4)) * (3 : ℝ) ^ (n - 4)
          = 6 * ((4 : ℝ) ^ (n - 2 - j) * (3 : ℝ) ^ (n - 4)) * (2 : ℝ) ^ (n - 4) := by ring
        _ ≤ 6 * ((3 : ℝ) ^ (n - 2 - j) * (4 : ℝ) ^ (n - 4)) * (2 : ℝ) ^ (n - 4) := by
            nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (n - 4) from by positivity]
        _ = 6 * (3 : ℝ) ^ (n - 2 - j) * (8 : ℝ) ^ (n - 4) := by rw [h8_eq]; ring
        _ ≤ 6 * (3 : ℝ) ^ (n - 2 - j) * ((9 : ℝ) ^ (n - 4) * (1 / 2 : ℝ)) := by
            nlinarith [show (0 : ℝ) ≤ (3 : ℝ) ^ (n - 2 - j) from by positivity]
        _ = (3 : ℝ) ^ (n - 2 - j) * (3 * (3 : ℝ) ^ (n - 4)) * (3 : ℝ) ^ (n - 4) := by
            rw [h9_eq]; ring
    exact le_of_mul_le_mul_right hmul_3 (by positivity)
  have hpows : ((j : ℝ) + 1) ^ (n - 1 - j) =
      ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (n - 2 - j) := by
    rw [hsub2, pow_succ']
  have hpow2n2 : (2 : ℝ) ^ (n - 2) = 2 * (2 : ℝ) ^ (n - 3) := by
    rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
  have hnj_le : ((n - 1 - j : ℕ) : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n - 1 - j ≤ n - 2)
  have hj3 : (3 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ j + 1)
  have hL : ((n - 1).factorial : ℝ) / ((n - 2 - j).factorial : ℝ) * ((j : ℝ) + 2) ^ (n - 2 - j) *
        ((3 / 2 : ℝ) * (2 : ℝ) ^ (n - 2) / (((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3))) =
      (((n - 1).factorial : ℝ) * 3 * (2 : ℝ) ^ (n - 3) * ((j : ℝ) + 2) ^ (n - 2 - j)) /
        (((n - 2 - j).factorial : ℝ) * ((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3)) := by
    rw [hpow2n2]; ring
  have hR : (1 / 3 : ℝ) * (((n - 1).factorial : ℝ) / (((n - 1 - j : ℕ) : ℝ) * ((n - 2 - j).factorial : ℝ)) *
        ((j : ℝ) + 1) ^ (n - 1 - j)) =
      (((n - 1).factorial : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (n - 2 - j)) /
        (3 * ((n - 1 - j : ℕ) : ℝ) * ((n - 2 - j).factorial : ℝ)) := by
    rw [hpows]; ring
  rw [hL, hR, div_le_div_iff₀ (by positivity) (by positivity)]
  have hcomb : 3 * ((j : ℝ) + 2) ^ (n - 2 - j) * (2 : ℝ) ^ (n - 3) ≤
      ((j : ℝ) + 1) ^ (n - 2 - j) * (3 : ℝ) ^ (n - 3) := by
    have hmul := mul_le_mul hj2_pow h43_pow (by positivity) (by positivity)
    have hmul' : 3 * ((j : ℝ) + 2) ^ (n - 2 - j) * (2 : ℝ) ^ (n - 3) *
          ((3 : ℝ) ^ (n - 2 - j) * (4 : ℝ) ^ (n - 2 - j)) ≤
        ((j : ℝ) + 1) ^ (n - 2 - j) * (3 : ℝ) ^ (n - 3) *
          ((3 : ℝ) ^ (n - 2 - j) * (4 : ℝ) ^ (n - 2 - j)) := by
      linarith
    exact le_of_mul_le_mul_right hmul' (by positivity)
  have hnj_prod : 3 * ((n - 1 - j : ℕ) : ℝ) ≤ ((j : ℝ) + 1) * ((n - 2 : ℕ) : ℝ) := by
    have h1 : 3 * ((n - 1 - j : ℕ) : ℝ) ≤ 3 * ((n - 2 : ℕ) : ℝ) := by linarith
    have h2 : 3 * ((n - 2 : ℕ) : ℝ) ≤ ((j : ℝ) + 1) * ((n - 2 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hj3 hn2_pos.le
    exact h1.trans h2
  calc
    ((n - 1).factorial : ℝ) * 3 * (2 : ℝ) ^ (n - 3) * ((j : ℝ) + 2) ^ (n - 2 - j) *
        (3 * ((n - 1 - j : ℕ) : ℝ) * ((n - 2 - j).factorial : ℝ))
      = ((n - 1).factorial : ℝ) * ((n - 2 - j).factorial : ℝ) *
          ((3 * ((n - 1 - j : ℕ) : ℝ)) * (3 * ((j : ℝ) + 2) ^ (n - 2 - j) * (2 : ℝ) ^ (n - 3))) := by ring
    _ ≤ ((n - 1).factorial : ℝ) * ((n - 2 - j).factorial : ℝ) *
          ((((j : ℝ) + 1) * ((n - 2 : ℕ) : ℝ)) * (((j : ℝ) + 1) ^ (n - 2 - j) * (3 : ℝ) ^ (n - 3))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul hnj_prod hcomb (by positivity) (by positivity)
    _ = ((n - 1).factorial : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (n - 2 - j) *
          (((n - 2 - j).factorial : ℝ) * ((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3)) := by ring

private lemma r1_gt_neg_u1 {n : ℕ} (hn : 10 ≤ n) (r' : Fin (n - 1) → ℝ)
    (hr'_neg : ∀ i, r' i < 0) (hr'_anti : StrictAnti r')
    (hr'_root : ∀ i, (pPoly (n - 1)).IsRoot (r' i)) :
    -u1Bound n < r' ⟨1, by omega⟩ := by
  let u1 := u1Bound n
  have hu1_pos : 0 < u1 := u1Bound_pos (by omega)
  have hp_pos_u1 : 0 < (pPoly (n - 1)).eval (-u1) := by
    rw [pPoly, eval_pTilde]
    have hsplit : n - 1 + 1 = 4 + (n - 4) := by omega
    have heq_sum : ∑ j ∈ 𝒦            (n - 1 + 1),
          ((n - 1).factorial : ℝ) / (((n - 1) - j).factorial : ℝ) *
            ((1 : ℝ) + (j : ℝ)) ^ ((n - 1) - j) * (-u1) ^ j =
        1 - pCoeff (n - 1) 1 * u1 + pCoeff (n - 1) 2 * u1 ^ 2 - pCoeff (n - 1) 3 * u1 ^ 3 +
          ∑ i ∈ 𝒦            (n - 4), (-1 : ℝ) ^ i * (pCoeff (n - 1) (i + 4) * u1 ^ (i + 4)) := by
      rw [hsplit, 𝓭                   ]
      rw [𝒞                    , 𝒞                    , 𝒞                    ,
        𝒞                    , 𝒸                    ]
      have ht0 : ((n - 1).factorial : ℝ) / (((n - 1) - 0).factorial : ℝ) *
            ((1 : ℝ) + (0 : ℕ)) ^ ((n - 1) - 0) * (-u1) ^ 0 = 1 := by
        have hne : ((n - 1).factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     _)
        simp [div_self hne]
      have ht1 : ((n - 1).factorial : ℝ) / (((n - 1) - 1).factorial : ℝ) *
            ((1 : ℝ) + (1 : ℕ)) ^ ((n - 1) - 1) * (-u1) ^ 1 = -(pCoeff (n - 1) 1 * u1) := by
        dsimp [pCoeff]; push_cast; ring
      have ht2 : ((n - 1).factorial : ℝ) / (((n - 1) - 2).factorial : ℝ) *
            ((1 : ℝ) + (2 : ℕ)) ^ ((n - 1) - 2) * (-u1) ^ 2 = pCoeff (n - 1) 2 * u1 ^ 2 := by
        dsimp [pCoeff]; ring
      have ht3 : ((n - 1).factorial : ℝ) / (((n - 1) - 3).factorial : ℝ) *
            ((1 : ℝ) + (3 : ℕ)) ^ ((n - 1) - 3) * (-u1) ^ 3 = -(pCoeff (n - 1) 3 * u1 ^ 3) := by
        dsimp [pCoeff]; ring
      have htail : ∑ x ∈ 𝒦            (n - 4),
            ((n - 1).factorial : ℝ) / (((n - 1) - (4 + x)).factorial : ℝ) *
              ((1 : ℝ) + ((4 + x : ℕ) : ℝ)) ^ ((n - 1) - (4 + x)) * (-u1) ^ (4 + x) =
          ∑ i ∈ 𝒦            (n - 4), (-1 : ℝ) ^ i * (pCoeff (n - 1) (i + 4) * u1 ^ (i + 4)) := by
        refine 𝒳                rfl fun i _ => ?_
        have hpow_neg : (-u1) ^ (4 + i) = (-1 : ℝ) ^ i * u1 ^ (i + 4) := by
          rw [show (-u1) = (-1 : ℝ) * u1 by ring, mul_pow, show 4 + i = i + 4 by omega, pow_add]
          norm_num
        rw [hpow_neg]
        dsimp [pCoeff]
        rw [show 4 + i = i + 4 by omega]
        push_cast
        ring
      rw [ht0, ht1, ht2, ht3, htail]
      ring
    rw [heq_sum]
    have hT2_eq : pCoeff (n - 1) 2 * u1 ^ 2 = (3 / 2 : ℝ) * (pCoeff (n - 1) 1 * u1) := by
      dsimp [pCoeff, u1, u1Bound]
      have hfac1 : ((n - 1).factorial : ℝ) = ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
        simpa [𝓋           , show n - 1 - 1 = n - 2 by omega] using
          cast_factorial_sub_succ (n - 1) 0 (by omega)
      have hfac2 : ((n - 1).factorial : ℝ) =
          ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) * ((n - 3).factorial : ℝ) := by
        have h2 := cast_factorial_sub_succ (n - 1) 1 (by omega)
        rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - (1 + 1) = n - 3 by omega] at h2
        rw [hfac1, h2]; ring
      have hne2 : ((n - 2).factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     _)
      have hne3 : ((n - 3).factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     _)
      have hn2_ne : ((n - 2 : ℕ) : ℝ) ≠ 0 := 𝒢.mpr                (by omega)
      rw [show n - 1 - 1 = n - 2 by omega, show n - 1 - 2 = n - 3 by omega]
      conv_lhs => rw [hfac2]
      conv_rhs => rw [hfac1]
      push_cast
      field_simp [hne2, hne3, hn2_ne]
      ring
    have hT3_le : pCoeff (n - 1) 3 * u1 ^ 3 ≤ (1 / 3 : ℝ) * (pCoeff (n - 1) 2 * u1 ^ 2) := by
      have hstep := pCoeff_step_le_third hn (by norm_num : 2 ≤ 2) (by omega : 2 + 1 ≤ n - 1)
      have heq1 : pCoeff (n - 1) 3 * u1 ^ 3 = (pCoeff (n - 1) 3 * u1) * u1 ^ 2 := by ring
      have heq2 : (1 / 3 : ℝ) * (pCoeff (n - 1) 2 * u1 ^ 2) = ((1 / 3 : ℝ) * pCoeff (n - 1) 2) * u1 ^ 2 := by
        ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_right hstep (sq_nonneg u1)
    have htail_nn : 0 ≤ ∑ i ∈ 𝒦            (n - 4),
        (-1 : ℝ) ^ i * (pCoeff (n - 1) (i + 4) * u1 ^ (i + 4)) := by
      refine alternating_sum_nonneg (n - 4) (fun i => pCoeff (n - 1) (i + 4) * u1 ^ (i + 4)) ?_ ?_
      · intro i _; exact mul_nonneg (pCoeff_nonneg _ _) (pow_nonneg hu1_pos.le _)
      · intro i hi
        have hstep := pCoeff_step_le_third hn (by omega : 2 ≤ i + 4) (by omega : (i + 4) + 1 ≤ n - 1)
        have hle1 : pCoeff (n - 1) (i + 4 + 1) * u1 ≤ pCoeff (n - 1) (i + 4) :=
          hstep.trans (mul_le_of_le_one_left (pCoeff_nonneg _ _) (by norm_num))
        have heq1 : pCoeff (n - 1) (i + 1 + 4) * u1 ^ (i + 1 + 4) =
            (pCoeff (n - 1) (i + 4 + 1) * u1) * u1 ^ (i + 4) := by
          rw [show i + 1 + 4 = i + 4 + 1 by omega, pow_succ']; ring
        rw [heq1]
        exact mul_le_mul_of_nonneg_right hle1 (pow_nonneg hu1_pos.le _)
    linarith
  have hu0_le_u1 : 5 / (4 * ((n - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n - 2)) ≤ u1 := by
    dsimp [u1, u1Bound]
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := 𝒰.mpr            (by omega)
    have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := 𝒰.mpr            (by omega)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hn2_le : ((n - 2 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n - 2 ≤ n - 1)
    have hpow34 : (3 : ℝ) ^ (n - 3) ≤ (4 : ℝ) ^ (n - 2) := by
      have h1 : (3 : ℝ) ^ (n - 3) ≤ (4 : ℝ) ^ (n - 3) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have h2 : (4 : ℝ) ^ (n - 3) ≤ (4 : ℝ) ^ (n - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      exact h1.trans h2
    have h42 : (4 : ℝ) ^ (n - 2) = (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ (n - 2) := by
      rw [← mul_pow]; norm_num
    have hmul : 5 * (((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3)) ≤
        6 * (((n - 1 : ℕ) : ℝ) * (4 : ℝ) ^ (n - 2)) := by
      have h1 : ((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3) ≤ ((n - 1 : ℕ) : ℝ) * (4 : ℝ) ^ (n - 2) :=
        mul_le_mul hn2_le hpow34 (by positivity) hn1_pos.le
      nlinarith
    rw [h42] at hmul
    linarith
  have hr0_gt : -u1 < r' ⟨0, by omega⟩ := by
    have hr0 := r0_gt_neg_u (by omega) r' hr'_neg hr'_anti hr'_root
    linarith
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hrt : (pPoly (n - 1)).eval (-u1) = 0 := by rw [← heq]; exact (hr'_root ⟨1, by omega⟩).eq_zero
    linarith
  · have hsign := (sign_of_deg_n_roots (by omega : 1 ≤ n - 1) (natDegree_pTilde (n - 1) 1)
      (by rw [coeff_pTilde_self]; exact 𝒰.mpr            (𝒱                 _)) hr'_anti hr'_root).2.1
      ⟨0, by omega⟩ (-u1) hlt hr0_gt
    simp only [zero_add, pow_one, neg_one_mul] at hsign
    rw [pPoly] at hp_pos_u1
    linarith

private noncomputable def dCoeff (n j : ℕ) : ℝ :=
  pCoeff n j - (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (if j ≤ n - 1 then pCoeff (n - 1) j else 0)

private lemma dCoeff_eq {n j : ℕ} (hn : 2 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n) :
    dCoeff n j = (((j : ℝ) - 1) * ((n : ℝ) + 1) / (((n - 1 : ℕ) : ℝ) * ((j : ℝ) + 1))) * pCoeff n j := by
  dsimp [dCoeff]
  have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := 𝒢.mpr                (by omega)
  have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
  by_cases hjn1 : j ≤ n - 1
  · rw [if_pos hjn1]
    dsimp [pCoeff]
    have hfac_n : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
      simpa [𝓋           , zero_add] using cast_factorial_sub_succ n 0 (by omega)
    have hfac_nj : ((n - j).factorial : ℝ) = ((n - j : ℕ) : ℝ) * ((n - 1 - j).factorial : ℝ) := by
      have h := cast_factorial_sub_succ n j (by omega)
      simpa [show n - (j + 1) = n - 1 - j by omega] using h
    have hpow_j : ((j : ℝ) + 1) ^ (n - j) = ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (n - 1 - j) := by
      rw [show n - j = (n - 1 - j) + 1 by omega, pow_succ']
    have hnj_ne : ((n - j : ℕ) : ℝ) ≠ 0 := 𝒢.mpr                (by omega)
    have hfac_ne : ((n - 1 - j).factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     _)
    have hnm1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [𝓀            (by omega)]; push_cast; ring
    have hnj_cast : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := by
      rw [𝓀            (by omega)]
    rw [hfac_n, hfac_nj, hpow_j]
    field_simp [hn1_ne, hj1_ne, hnj_ne, hfac_ne]
    rw [hnm1_cast, hnj_cast]
    ring
  · have hjeq : j = n := by omega
    rw [hjeq, if_neg (by omega), mul_zero, sub_zero]
    have hnm1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [𝓀            (by omega)]; push_cast; ring
    rw [hnm1_cast]
    field_simp [show (n : ℝ) - 1 ≠ 0 by linarith [show (2 : ℝ) ≤ n from by exact_mod_cast hn],
      show (n : ℝ) + 1 ≠ 0 by positivity]

private lemma dCoeff_pos {n j : ℕ} (hn : 2 ≤ n) (hj2 : 2 ≤ j) (hjn : j ≤ n) :
    0 < dCoeff n j := by
  rw [dCoeff_eq hn hj2 hjn]
  have h1 : (0 : ℝ) < (j : ℝ) - 1 := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    linarith
  have hn1 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := 𝒰.mpr            (by omega)
  have hp : 0 < pCoeff n j := by
    dsimp [pCoeff]
    have hfac : (0 : ℝ) < ((n - j).factorial : ℝ) := 𝒰.mpr            (𝒱                 _)
    positivity
  positivity

private lemma dCoeff_step_le_two_thirds {n : ℕ} (hn : 10 ≤ n) {j : ℕ} (hj2 : 2 ≤ j)
    (hjn : j + 1 ≤ n) :
    dCoeff n (j + 1) * u1Bound n ≤ (2 / 3 : ℝ) * dCoeff n j := by
  rw [dCoeff_eq (by omega) (by omega) hjn, dCoeff_eq (by omega) hj2 (by omega)]
  dsimp [pCoeff, u1Bound]
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := 𝒰.mpr            (by omega)
  have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := 𝒰.mpr            (by omega)
  have hsub1 : n - (j + 1) = n - 1 - j := by omega
  have hsub2 : n - j = (n - 1 - j) + 1 := by omega
  have hfac_step : ((n - j).factorial : ℝ) =
      ((n - j : ℕ) : ℝ) * ((n - 1 - j).factorial : ℝ) := by
    simpa [show n - (j + 1) = n - 1 - j by omega] using cast_factorial_sub_succ n j (by omega)
  have hnj_pos : (0 : ℝ) < ((n - j : ℕ) : ℝ) := 𝒰.mpr            (by omega)
  have hfac_pos : (0 : ℝ) < ((n - 1 - j).factorial : ℝ) := 𝒰.mpr            (𝒱                 _)
  rw [hsub1, hfac_step]
  have hadd1 : ((j + 1 : ℕ) : ℝ) + 1 = (j : ℝ) + 2 := by push_cast; ring
  have hsub_j : ((j + 1 : ℕ) : ℝ) - 1 = (j : ℝ) := by push_cast; ring
  rw [hadd1, hsub_j]
  have hj2_pow : ((j : ℝ) + 2) ^ (n - 1 - j) * (3 : ℝ) ^ (n - 1 - j) ≤
      (4 : ℝ) ^ (n - 1 - j) * ((j : ℝ) + 1) ^ (n - 1 - j) := by
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
    nlinarith
  have h89_pow : (4 : ℝ) ^ (n - 1 - j) * (2 : ℝ) ^ (n - 2) * 9 ≤
      (3 : ℝ) ^ (n - 1 - j) * (3 : ℝ) ^ (n - 3) * 8 := by
    have h43 : (4 : ℝ) ^ (n - 1 - j) * (3 : ℝ) ^ (n - 3) ≤
        (3 : ℝ) ^ (n - 1 - j) * (4 : ℝ) ^ (n - 3) := by
      have hexp : n - 1 - j ≤ n - 3 := by omega
      have hdiv : ((4 / 3 : ℝ) ^ (n - 1 - j)) ≤ (4 / 3 : ℝ) ^ (n - 3) :=
        pow_le_pow_right₀ (by norm_num) hexp
      rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)] at hdiv
      linarith
    have h89 : (8 : ℝ) ^ (n - 3) * 9 ≤ (9 : ℝ) ^ (n - 3) * 4 := by
      have hexp7 : 7 ≤ n - 3 := by omega
      have hpow7 : (8 / 9 : ℝ) ^ (n - 3) ≤ (8 / 9 : ℝ) ^ 7 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hexp7
      have hnum : (8 / 9 : ℝ) ^ 7 ≤ 4 / 9 := by norm_num
      have hle := hpow7.trans hnum
      rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num)] at hle
      linarith
    have hpow2 : (2 : ℝ) ^ (n - 2) = 2 * (2 : ℝ) ^ (n - 3) := by
      rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
    have h8_eq : (8 : ℝ) ^ (n - 3) = (4 : ℝ) ^ (n - 3) * (2 : ℝ) ^ (n - 3) := by
      rw [← mul_pow]; norm_num
    have h9_eq : (9 : ℝ) ^ (n - 3) = (3 : ℝ) ^ (n - 3) * (3 : ℝ) ^ (n - 3) := by
      rw [← mul_pow]; norm_num
    rw [hpow2]
    have hmul_3 : (4 : ℝ) ^ (n - 1 - j) * (2 * (2 : ℝ) ^ (n - 3)) * 9 * (3 : ℝ) ^ (n - 3) ≤
        (3 : ℝ) ^ (n - 1 - j) * (3 : ℝ) ^ (n - 3) * 8 * (3 : ℝ) ^ (n - 3) := by
      calc
        (4 : ℝ) ^ (n - 1 - j) * (2 * (2 : ℝ) ^ (n - 3)) * 9 * (3 : ℝ) ^ (n - 3)
          = 2 * ((4 : ℝ) ^ (n - 1 - j) * (3 : ℝ) ^ (n - 3)) * (2 : ℝ) ^ (n - 3) * 9 := by ring
        _ ≤ 2 * ((3 : ℝ) ^ (n - 1 - j) * (4 : ℝ) ^ (n - 3)) * (2 : ℝ) ^ (n - 3) * 9 := by
            nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (n - 3) from by positivity]
        _ = 2 * (3 : ℝ) ^ (n - 1 - j) * ((8 : ℝ) ^ (n - 3) * 9) := by rw [h8_eq]; ring
        _ ≤ 2 * (3 : ℝ) ^ (n - 1 - j) * ((9 : ℝ) ^ (n - 3) * 4) := by
            nlinarith [show (0 : ℝ) ≤ (3 : ℝ) ^ (n - 1 - j) from by positivity]
        _ = (3 : ℝ) ^ (n - 1 - j) * (3 : ℝ) ^ (n - 3) * 8 * (3 : ℝ) ^ (n - 3) := by
            rw [h9_eq]; ring
    exact le_of_mul_le_mul_right hmul_3 (by positivity)
  have hcomb : ((j : ℝ) + 2) ^ (n - 1 - j) * (2 : ℝ) ^ (n - 2) * 9 ≤
      ((j : ℝ) + 1) ^ (n - 1 - j) * (3 : ℝ) ^ (n - 3) * 8 := by
    have hmul := mul_le_mul hj2_pow h89_pow (by positivity) (by positivity)
    have hmul' : ((j : ℝ) + 2) ^ (n - 1 - j) * (2 : ℝ) ^ (n - 2) * 9 *
          ((3 : ℝ) ^ (n - 1 - j) * (4 : ℝ) ^ (n - 1 - j)) ≤
        ((j : ℝ) + 1) ^ (n - 1 - j) * (3 : ℝ) ^ (n - 3) * 8 *
          ((3 : ℝ) ^ (n - 1 - j) * (4 : ℝ) ^ (n - 1 - j)) := by
      linarith
    exact le_of_mul_le_mul_right hmul' (by positivity)
  have hpows : ((j : ℝ) + 1) ^ (n - j) =
      ((j : ℝ) + 1) * ((j : ℝ) + 1) ^ (n - 1 - j) := by
    rw [hsub2, pow_succ']
  have hj_ge2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
  have hj_sub1_pos : (0 : ℝ) < (j : ℝ) - 1 := by linarith
  have hj_prod : (2 : ℝ) * (j : ℝ) ≤ ((j : ℝ) - 1) * ((j : ℝ) + 2) := by
    nlinarith
  have hnj_le : ((n - j : ℕ) : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : n - j ≤ n - 2)
  have hL : (j : ℝ) * ((n : ℝ) + 1) / (((n - 1 : ℕ) : ℝ) * ((j : ℝ) + 2)) *
        ((n.factorial : ℝ) / ((n - 1 - j).factorial : ℝ) * ((j : ℝ) + 2) ^ (n - 1 - j)) *
        ((3 / 2 : ℝ) * (2 : ℝ) ^ (n - 2) / (((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3))) =
      ((n.factorial : ℝ) * ((n : ℝ) + 1) * 3 * (j : ℝ) * ((j : ℝ) + 2) ^ (n - 1 - j) * (2 : ℝ) ^ (n - 2)) /
        (2 * ((n - 1 : ℕ) : ℝ) * ((j : ℝ) + 2) * ((n - 1 - j).factorial : ℝ) * ((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3)) := by
    field_simp [hn1_pos.ne', hn2_pos.ne', hfac_pos.ne', show (j : ℝ) + 2 ≠ 0 by linarith]
  have hR : (2 / 3 : ℝ) * (((j : ℝ) - 1) * ((n : ℝ) + 1) / (((n - 1 : ℕ) : ℝ) * ((j : ℝ) + 1)) *
        ((n.factorial : ℝ) / (((n - j : ℕ) : ℝ) * ((n - 1 - j).factorial : ℝ)) * ((j : ℝ) + 1) ^ (n - j))) =
      (2 * (n.factorial : ℝ) * ((n : ℝ) + 1) * ((j : ℝ) - 1) * ((j : ℝ) + 1) ^ (n - 1 - j)) /
        (3 * ((n - 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) * ((n - 1 - j).factorial : ℝ)) := by
    rw [hpows]
    field_simp [hn1_pos.ne', hnj_pos.ne', hfac_pos.ne', show (j : ℝ) + 1 ≠ 0 by linarith]
  rw [hL, hR, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    (n.factorial : ℝ) * ((n : ℝ) + 1) * 3 * (j : ℝ) * ((j : ℝ) + 2) ^ (n - 1 - j) * (2 : ℝ) ^ (n - 2) *
        (3 * ((n - 1 : ℕ) : ℝ) * ((n - j : ℕ) : ℝ) * ((n - 1 - j).factorial : ℝ))
      = (n.factorial : ℝ) * ((n : ℝ) + 1) * ((n - 1 : ℕ) : ℝ) * ((n - 1 - j).factorial : ℝ) *
          ((2 * (j : ℝ)) * ((n - j : ℕ) : ℝ) * (((j : ℝ) + 2) ^ (n - 1 - j) * (2 : ℝ) ^ (n - 2) * 9)) * (1 / 2 : ℝ) := by
        ring
    _ ≤ (n.factorial : ℝ) * ((n : ℝ) + 1) * ((n - 1 : ℕ) : ℝ) * ((n - 1 - j).factorial : ℝ) *
          ((((j : ℝ) - 1) * ((j : ℝ) + 2)) * ((n - 2 : ℕ) : ℝ) *
            (((j : ℝ) + 1) ^ (n - 1 - j) * (3 : ℝ) ^ (n - 3) * 8)) * (1 / 2 : ℝ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
        have h1 : (2 * (j : ℝ)) * ((n - j : ℕ) : ℝ) ≤
            (((j : ℝ) - 1) * ((j : ℝ) + 2)) * ((n - 2 : ℕ) : ℝ) :=
          mul_le_mul hj_prod hnj_le (by positivity) (by positivity)
        exact mul_le_mul h1 hcomb (by positivity) (by positivity)
    _ = (2 * (n.factorial : ℝ) * ((n : ℝ) + 1) * ((j : ℝ) - 1) * ((j : ℝ) + 1) ^ (n - 1 - j)) *
          (2 * ((n - 1 : ℕ) : ℝ) * ((j : ℝ) + 2) * ((n - 1 - j).factorial : ℝ) * ((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3)) := by
        ring

private lemma pPoly_eval_root_gt_one_large_k1 {n : ℕ} (hn : 9 ≤ n) (r' : Fin (n - 1) → ℝ)
    (hr'_neg : ∀ i, r' i < 0) (hr'_anti : StrictAnti r')
    (hr'_root : ∀ i, (pPoly (n - 1)).IsRoot (r' i)) (k : Fin (n - 1))
    (hk1 : k.val = 1) (hpar : (-1 : ℝ) ^ (k.val + 1) = (-1 : ℝ) ^ n) :
    1 < (-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k) := by
  have hn10 : 10 ≤ n := by
    by_contra hlt
    have hn9 : n = 9 := by omega
    subst hn9
    rw [hk1] at hpar
    norm_num at hpar
  have hkeq : k = ⟨1, by omega⟩ := Fin.ext hk1
  rw [hkeq]
  simp only [pow_add, pow_one]
  norm_num only
  rw [one_mul]
  let v : ℝ := -r' ⟨1, by omega⟩
  have hr1_neg : r' ⟨1, by omega⟩ < 0 := hr'_neg ⟨1, by omega⟩
  have hv_pos : 0 < v := neg_pos.mpr hr1_neg
  have hv_lt : v < u1Bound n := by
    have h := r1_gt_neg_u1 hn10 r' hr'_neg hr'_anti hr'_root
    dsimp [v]; linarith
  let v_min : ℝ := (4 / 5 : ℝ) * (2 : ℝ) ^ (n - 2) / (((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3))
  have hn2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := 𝒰.mpr            (by omega)
  have hvm_lt_v : v_min < v := by
    have hlam := lam1_lt_bound (by omega) r' hr'_neg hr'_anti hr'_root
    have hinv_eq : v⁻¹ = -(r' ⟨1, by omega⟩)⁻¹ := by dsimp [v]; rw [inv_neg]
    rw [← hinv_eq] at hlam
    have hpos_rhs : 0 < (5 / 4 : ℝ) * (((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3) / (2 : ℝ) ^ (n - 2)) := by
      positivity
    have hinv := inv_strictAnti₀ (inv_pos.mpr hv_pos) hlam
    rw [inv_inv] at hinv
    have hvm_eq : ((5 / 4 : ℝ) * (((n - 2 : ℕ) : ℝ) * (3 : ℝ) ^ (n - 3) / (2 : ℝ) ^ (n - 2)))⁻¹ = v_min := by
      dsimp [v_min]
      field_simp [hn2_pos.ne']
    rwa [hvm_eq] at hinv
  have hsub_eval : (pPoly n).eval (r' ⟨1, by omega⟩) =
      (pPoly n).eval (-v) - (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (pPoly (n - 1)).eval (-v) := by
    have hrv : r' ⟨1, by omega⟩ = -v := by dsimp [v]; ring
    rw [← hrv, (hr'_root ⟨1, by omega⟩).eq_zero, mul_zero, sub_zero]
  have heq_diff : (pPoly n).eval (-v) - (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (pPoly (n - 1)).eval (-v) =
      -((n : ℝ) + 1) / ((n - 1 : ℕ) : ℝ) +
        (dCoeff n 2 * v ^ 2 - dCoeff n 3 * v ^ 3 +
          ∑ i ∈ 𝒦            (n - 3), (-1 : ℝ) ^ i * (dCoeff n (i + 4) * v ^ (i + 4))) := by
    rw [pPoly, pPoly, eval_pTilde, eval_pTilde]
    have hsplit_n : n + 1 = 4 + (n - 3) := by omega
    have hsplit_p : n - 1 + 1 = 4 + (n - 4) := by omega
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := 𝒢.mpr                (by omega)
    have hsum_p : ∑ j ∈ 𝒦            (n - 1 + 1),
          ((n - 1).factorial : ℝ) / (((n - 1) - j).factorial : ℝ) *
            ((1 : ℝ) + (j : ℝ)) ^ ((n - 1) - j) * (-v) ^ j =
        1 - pCoeff (n - 1) 1 * v + pCoeff (n - 1) 2 * v ^ 2 - pCoeff (n - 1) 3 * v ^ 3 +
          ∑ i ∈ 𝒦            (n - 3),
            (-1 : ℝ) ^ i * ((if i + 4 ≤ n - 1 then pCoeff (n - 1) (i + 4) else 0) * v ^ (i + 4)) := by
      rw [hsplit_p, 𝓭                   ]
      rw [𝒞                    , 𝒞                    , 𝒞                    ,
        𝒞                    , 𝒸                    ]
      have ht0 : ((n - 1).factorial : ℝ) / (((n - 1) - 0).factorial : ℝ) *
            ((1 : ℝ) + (0 : ℕ)) ^ ((n - 1) - 0) * (-v) ^ 0 = 1 := by
        have hne : ((n - 1).factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     _)
        simp [div_self hne]
      have ht1 : ((n - 1).factorial : ℝ) / (((n - 1) - 1).factorial : ℝ) *
            ((1 : ℝ) + (1 : ℕ)) ^ ((n - 1) - 1) * (-v) ^ 1 = -(pCoeff (n - 1) 1 * v) := by
        dsimp [pCoeff]; push_cast; ring
      have ht2 : ((n - 1).factorial : ℝ) / (((n - 1) - 2).factorial : ℝ) *
            ((1 : ℝ) + (2 : ℕ)) ^ ((n - 1) - 2) * (-v) ^ 2 = pCoeff (n - 1) 2 * v ^ 2 := by
        dsimp [pCoeff]; ring
      have ht3 : ((n - 1).factorial : ℝ) / (((n - 1) - 3).factorial : ℝ) *
            ((1 : ℝ) + (3 : ℕ)) ^ ((n - 1) - 3) * (-v) ^ 3 = -(pCoeff (n - 1) 3 * v ^ 3) := by
        dsimp [pCoeff]; ring
      have htail : ∑ x ∈ 𝒦            (n - 4),
            ((n - 1).factorial : ℝ) / (((n - 1) - (4 + x)).factorial : ℝ) *
              ((1 : ℝ) + ((4 + x : ℕ) : ℝ)) ^ ((n - 1) - (4 + x)) * (-v) ^ (4 + x) =
          ∑ i ∈ 𝒦            (n - 3),
            (-1 : ℝ) ^ i * ((if i + 4 ≤ n - 1 then pCoeff (n - 1) (i + 4) else 0) * v ^ (i + 4)) := by
        rw [show n - 3 = (n - 4) + 1 by omega, 𝒞                    ]
        have hlast : (-1 : ℝ) ^ (n - 4) *
            ((if (n - 4) + 4 ≤ n - 1 then pCoeff (n - 1) ((n - 4) + 4) else 0) * v ^ ((n - 4) + 4)) = 0 := by
          rw [if_neg (by omega)]; ring
        rw [hlast, add_zero]
        refine 𝒳                rfl fun i hi => ?_
        rw [𝒴               ] at hi
        rw [if_pos (by omega)]
        have hpow_neg : (-v) ^ (4 + i) = (-1 : ℝ) ^ i * v ^ (i + 4) := by
          rw [show (-v) = (-1 : ℝ) * v by ring, mul_pow, show 4 + i = i + 4 by omega, pow_add]
          norm_num
        rw [hpow_neg]
        dsimp [pCoeff]
        rw [show 4 + i = i + 4 by omega]
        push_cast; ring
      rw [ht0, ht1, ht2, ht3, htail]
      ring
    have hsum_n : ∑ j ∈ 𝒦            (n + 1),
          (n.factorial : ℝ) / ((n - j).factorial : ℝ) * ((1 : ℝ) + (j : ℝ)) ^ (n - j) * (-v) ^ j =
        1 - pCoeff n 1 * v + pCoeff n 2 * v ^ 2 - pCoeff n 3 * v ^ 3 +
          ∑ i ∈ 𝒦            (n - 3), (-1 : ℝ) ^ i * (pCoeff n (i + 4) * v ^ (i + 4)) := by
      rw [hsplit_n, 𝓭                   ]
      rw [𝒞                    , 𝒞                    , 𝒞                    ,
        𝒞                    , 𝒸                    ]
      have ht0 : (n.factorial : ℝ) / ((n - 0).factorial : ℝ) *
            ((1 : ℝ) + (0 : ℕ)) ^ (n - 0) * (-v) ^ 0 = 1 := by
        have hne : (n.factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     _)
        simp [div_self hne]
      have ht1 : (n.factorial : ℝ) / ((n - 1).factorial : ℝ) *
            ((1 : ℝ) + (1 : ℕ)) ^ (n - 1) * (-v) ^ 1 = -(pCoeff n 1 * v) := by
        dsimp [pCoeff]; push_cast; ring
      have ht2 : (n.factorial : ℝ) / ((n - 2).factorial : ℝ) *
            ((1 : ℝ) + (2 : ℕ)) ^ (n - 2) * (-v) ^ 2 = pCoeff n 2 * v ^ 2 := by
        dsimp [pCoeff]; ring
      have ht3 : (n.factorial : ℝ) / ((n - 3).factorial : ℝ) *
            ((1 : ℝ) + (3 : ℕ)) ^ (n - 3) * (-v) ^ 3 = -(pCoeff n 3 * v ^ 3) := by
        dsimp [pCoeff]; ring
      have htail : ∑ x ∈ 𝒦            (n - 3),
            (n.factorial : ℝ) / ((n - (4 + x)).factorial : ℝ) *
              ((1 : ℝ) + ((4 + x : ℕ) : ℝ)) ^ (n - (4 + x)) * (-v) ^ (4 + x) =
          ∑ i ∈ 𝒦            (n - 3), (-1 : ℝ) ^ i * (pCoeff n (i + 4) * v ^ (i + 4)) := by
        refine 𝒳                rfl fun i _ => ?_
        have hpow_neg : (-v) ^ (4 + i) = (-1 : ℝ) ^ i * v ^ (i + 4) := by
          rw [show (-v) = (-1 : ℝ) * v by ring, mul_pow, show 4 + i = i + 4 by omega, pow_add]
          norm_num
        rw [hpow_neg]
        dsimp [pCoeff]
        rw [show 4 + i = i + 4 by omega]
        push_cast; ring
      rw [ht0, ht1, ht2, ht3, htail]
      ring
    rw [hsum_n, hsum_p]
    have hc0 : 1 - (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ)) * 1 = -((n : ℝ) + 1) / ((n - 1 : ℕ) : ℝ) := by
      have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [𝓀            (by omega)]; push_cast; ring
      field_simp [hn1_ne]
      rw [hnm1]
      ring
    have hc1 : pCoeff n 1 = (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ)) * pCoeff (n - 1) 1 := by
      dsimp [pCoeff]
      have hfac_n : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
        simpa [𝓋           , zero_add] using cast_factorial_sub_succ n 0 (by omega)
      have hfac_nm1 : ((n - 1).factorial : ℝ) = ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
        simpa [𝓋           , zero_add, show n - 1 - 1 = n - 2 by omega] using
          cast_factorial_sub_succ (n - 1) 0 (by omega)
      have hne2 : ((n - 2).factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     _)
      have hpow : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
        rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']
      have h11 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
      rw [show n - 1 - 1 = n - 2 by omega, h11]
      conv_lhs => rw [hfac_n, hfac_nm1, hpow]
      conv_rhs => rw [hfac_nm1]
      field_simp [hn1_ne, hne2]
    have hc1v : pCoeff n 1 * v = (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ)) * pCoeff (n - 1) 1 * v := by
      rw [hc1]
    have htail_eq : ∑ i ∈ 𝒦            (n - 3), (-1 : ℝ) ^ i * (pCoeff n (i + 4) * v ^ (i + 4)) -
          (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ)) * ∑ i ∈ 𝒦            (n - 3),
            (-1 : ℝ) ^ i * ((if i + 4 ≤ n - 1 then pCoeff (n - 1) (i + 4) else 0) * v ^ (i + 4)) =
        ∑ i ∈ 𝒦            (n - 3), (-1 : ℝ) ^ i * (dCoeff n (i + 4) * v ^ (i + 4)) := by
      rw [𝓑             , ← 𝔟                     ]
      refine 𝒳                rfl fun i _ => ?_
      dsimp [dCoeff]
      ring
    have hd2 : dCoeff n 2 = pCoeff n 2 - (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ)) * pCoeff (n - 1) 2 := by
      dsimp [dCoeff]; rw [if_pos (by omega)]
    have hd3 : dCoeff n 3 = pCoeff n 3 - (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ)) * pCoeff (n - 1) 3 := by
      dsimp [dCoeff]; rw [if_pos (by omega)]
    have hd2v : dCoeff n 2 * v ^ 2 = pCoeff n 2 * v ^ 2 -
        (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (pCoeff (n - 1) 2 * v ^ 2) := by
      rw [hd2]; ring
    have hd3v : dCoeff n 3 * v ^ 3 = pCoeff n 3 * v ^ 3 -
        (2 * (n : ℝ) / ((n - 1 : ℕ) : ℝ)) * (pCoeff (n - 1) 3 * v ^ 3) := by
      rw [hd3]; ring
    linarith [hc0, hc1v, htail_eq, hd2v, hd3v]
  have htail_nn : 0 ≤ ∑ i ∈ 𝒦            (n - 3), (-1 : ℝ) ^ i * (dCoeff n (i + 4) * v ^ (i + 4)) := by
    refine alternating_sum_nonneg (n - 3) (fun i => dCoeff n (i + 4) * v ^ (i + 4)) ?_ ?_
    · intro i hi
      exact mul_nonneg (dCoeff_pos (by omega) (by omega) (by omega)).le (pow_nonneg hv_pos.le _)
    · intro i hi
      have hstep := dCoeff_step_le_two_thirds hn10 (by omega : 2 ≤ i + 4) (by omega : (i + 4) + 1 ≤ n)
      have hle_u1 : dCoeff n (i + 4 + 1) * v ≤ dCoeff n (i + 4) := by
        have h1 : dCoeff n (i + 4 + 1) * v ≤ dCoeff n (i + 4 + 1) * u1Bound n :=
          mul_le_mul_of_nonneg_left hv_lt.le (dCoeff_pos (by omega) (by omega) (by omega)).le
        have hd_pos : 0 ≤ dCoeff n (i + 4) := (dCoeff_pos (by omega) (by omega) (by omega)).le
        have h2 : (2 / 3 : ℝ) * dCoeff n (i + 4) ≤ dCoeff n (i + 4) := by
          nlinarith [hd_pos]
        exact h1.trans (hstep.trans h2)
      have heq1 : dCoeff n (i + 1 + 4) * v ^ (i + 1 + 4) =
          (dCoeff n (i + 4 + 1) * v) * v ^ (i + 4) := by
        rw [show i + 1 + 4 = i + 4 + 1 by omega, pow_succ']; ring
      rw [heq1]
      exact mul_le_mul_of_nonneg_right hle_u1 (pow_nonneg hv_pos.le _)
  have h3_le : dCoeff n 3 * v ^ 3 ≤ (2 / 3 : ℝ) * (dCoeff n 2 * v ^ 2) := by
    have hstep := dCoeff_step_le_two_thirds hn10 (le_rfl : 2 ≤ 2) (by omega : 2 + 1 ≤ n)
    have h1 : dCoeff n 3 * v ≤ (2 / 3 : ℝ) * dCoeff n 2 := by
      have hlt : dCoeff n 3 * v ≤ dCoeff n 3 * u1Bound n :=
        mul_le_mul_of_nonneg_left hv_lt.le (dCoeff_pos (by omega) (by omega) (by omega)).le
      exact hlt.trans hstep
    have heq1 : dCoeff n 3 * v ^ 3 = (dCoeff n 3 * v) * v ^ 2 := by ring
    have heq2 : (2 / 3 : ℝ) * (dCoeff n 2 * v ^ 2) = ((2 / 3 : ℝ) * dCoeff n 2) * v ^ 2 := by ring
    rw [heq1, heq2]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg v)
  have hd2_eq : dCoeff n 2 = (n : ℝ) * ((n : ℝ) + 1) * (3 : ℝ) ^ (n - 3) := by
    rw [dCoeff_eq (by omega) (le_rfl) (by omega)]
    dsimp [pCoeff]
    have hfac : (n.factorial : ℝ) =
        (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2).factorial : ℝ) := by
      have h1 := cast_factorial_sub_succ n 0 (by omega)
      have h2 := cast_factorial_sub_succ n 1 (by omega)
      simp only [𝓋           , zero_add] at h1
      rw [show n - (1 + 1) = n - 2 by omega] at h2
      rw [h1, h2]; ring
    have hne2 : ((n - 2).factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     _)
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := 𝒢.mpr                (by omega)
    have hpow : ((2 : ℝ) + 1) ^ (n - 2) = 3 * (3 : ℝ) ^ (n - 3) := by
      rw [show (2 : ℝ) + 1 = 3 by norm_num, show n - 2 = (n - 3) + 1 by omega, pow_succ']
    rw [hfac, hpow]
    field_simp [hn1_ne, hne2]
    ring
  have hmain_gt3 : (3 : ℝ) < (1 / 3 : ℝ) * (dCoeff n 2 * v ^ 2) := by
    have hv_sq : v_min ^ 2 < v ^ 2 := pow_lt_pow_left₀ hvm_lt_v (by dsimp [v_min]; positivity) (by norm_num)
    have hd2_pos : 0 < dCoeff n 2 := dCoeff_pos (by omega) (le_rfl) (by omega)
    have h1 : (1 / 3 : ℝ) * (dCoeff n 2 * v_min ^ 2) < (1 / 3 : ℝ) * (dCoeff n 2 * v ^ 2) := by
      nlinarith
    have hpow43 : (1 / 3 : ℝ) * (dCoeff n 2 * v_min ^ 2) =
        (64 / 75 : ℝ) * ((n : ℝ) * ((n : ℝ) + 1) / (((n - 2 : ℕ) : ℝ) ^ 2)) * (4 / 3 : ℝ) ^ (n - 3) := by
      rw [hd2_eq]
      dsimp [v_min]
      have hpow2 : (2 : ℝ) ^ (n - 2) = 2 * (2 : ℝ) ^ (n - 3) := by
        rw [show n - 2 = (n - 3) + 1 by omega, pow_succ']
      rw [hpow2, div_pow, mul_pow, mul_pow, mul_pow]
      have h4_eq : ((2 : ℝ) ^ (n - 3)) ^ 2 = (4 : ℝ) ^ (n - 3) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h9_eq : ((3 : ℝ) ^ (n - 3)) ^ 2 = (3 : ℝ) ^ (n - 3) * (3 : ℝ) ^ (n - 3) := by
        ring
      have h43_eq : (4 / 3 : ℝ) ^ (n - 3) * (3 : ℝ) ^ (n - 3) = (4 : ℝ) ^ (n - 3) := by
        rw [← mul_pow]; norm_num
      rw [h4_eq, h9_eq, ← h43_eq]
      have h3_ne : (3 : ℝ) ^ (n - 3) ≠ 0 := by positivity
      field_simp [hn2_pos.ne', h3_ne]
      ring
    have hrat_ge1 : (1 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 1) / (((n - 2 : ℕ) : ℝ) ^ 2) := by
      rw [one_le_div (sq_pos_of_pos hn2_pos)]
      have hnm2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [𝓀            (by omega)]; push_cast; ring
      rw [hnm2]
      have hn_ge10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
      nlinarith
    have hpow_ge7 : (4 / 3 : ℝ) ^ 7 ≤ (4 / 3 : ℝ) ^ (n - 3) :=
      pow_le_pow_right₀ (by norm_num) (by omega : 7 ≤ n - 3)
    have hnum : (3 : ℝ) < (64 / 75 : ℝ) * 1 * (4 / 3 : ℝ) ^ 7 := by norm_num
    have h2 : (64 / 75 : ℝ) * 1 * (4 / 3 : ℝ) ^ 7 ≤
        (64 / 75 : ℝ) * ((n : ℝ) * ((n : ℝ) + 1) / (((n - 2 : ℕ) : ℝ) ^ 2)) * (4 / 3 : ℝ) ^ (n - 3) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hrat_ge1 (by norm_num)) hpow_ge7 (by positivity) (by positivity)
    linarith [h1, hpow43, hnum, h2]
  have hconst_ge : -(2 : ℝ) ≤ -((n : ℝ) + 1) / ((n - 1 : ℕ) : ℝ) := by
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := 𝒰.mpr            (by omega)
    have hnm1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [𝓀            (by omega)]; push_cast; ring
    rw [le_div_iff₀ hn1_pos, hnm1]
    have hn_ge10 : (10 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn10
    linarith
  rw [hsub_eval, heq_diff]
  linarith

lemma pPoly_eval_root_gt_one_pos {n : ℕ} (hn : 5 ≤ n) (r' : Fin (n - 1) → ℝ)
    (hr'_neg : ∀ i, r' i < 0) (hr'_anti : StrictAnti r')
    (hr'_root : ∀ i, (pPoly (n - 1)).IsRoot (r' i)) (k : Fin (n - 1))
    (hk : 1 ≤ k.val) (hpar : (-1 : ℝ) ^ (k.val + 1) = (-1 : ℝ) ^ n) :
    1 < (-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k) := by
  by_cases hn8 : n ≤ 8
  · exact pPoly_eval_root_gt_one_small_n hn hn8 r' hr'_neg hr'_anti hr'_root k hk hpar
  · by_cases hk1 : k.val = 1
    · exact pPoly_eval_root_gt_one_large_k1 (by omega) r' hr'_neg hr'_anti hr'_root k hk1 hpar
    · exact pPoly_eval_root_gt_one_large_ge2 (by omega) r' hr'_neg hr'_anti hr'_root k (by omega) hpar

lemma pPoly_eval_root_gt_one {n : ℕ} (hn : 3 ≤ n) (r' : Fin (n - 1) → ℝ)
    (hr'_neg : ∀ i, r' i < 0) (hr'_anti : StrictAnti r')
    (hr'_root : ∀ i, (pPoly (n - 1)).IsRoot (r' i)) (k : Fin (n - 1))
    (hpar : (-1 : ℝ) ^ (k.val + 1) = (-1 : ℝ) ^ n) :
    1 < (-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k) := by
  rcases eq_or_lt_of_le hn with rfl | hn4
  · exact pPoly_eval_root_gt_one_three r' hr'_anti hr'_root k hpar
  · rcases eq_or_lt_of_le (by omega : 4 ≤ n) with rfl | hn5
    · exact pPoly_eval_root_gt_one_four r' hr'_anti hr'_root k hpar
    · by_cases hk0 : k.val = 0
      · exact pPoly_eval_root_gt_one_zero (by omega) r' hr'_neg hr'_anti hr'_root k hk0
      · exact pPoly_eval_root_gt_one_pos hn5 r' hr'_neg hr'_anti hr'_root k (by omega) hpar

lemma first_conjunct_ge_three {n : ℕ} (hn : 3 ≤ n) :
    ∀ z : ℂ, (OMA.S_arxiv_2502_17274.negativeUnitPolynomial n).IsRoot z →
      z.im = 0 ∧ z.re < 0 ∧
        (OMA.S_arxiv_2502_17274.negativeUnitPolynomial n).derivative.eval z ≠ 0 := by
  have hn1 : 1 ≤ n := by omega
  have hnm1 : 1 ≤ n - 1 := by omega
  have hnm2 : 2 ≤ n := by omega
  rw [← map_negUnitPolyR hn1]
  rcases exists_pPoly_interlacing_roots (n - 1) hnm1 with ⟨r', hr'_neg, hr'_anti, hr'_root, _⟩
  rcases exists_pPoly_interlacing_roots n hn1 with ⟨rn2, hrn2_neg, hrn2_anti, hrn2_root, hinter⟩
  have h_inter := hinter hnm2 r' hr'_neg hr'_anti hr'_root
  have hsign_n := sign_of_deg_n_roots hn1 (natDegree_pTilde n 1) (by
    rw [coeff_pTilde_self]; exact 𝒰.mpr            (𝒱                 n)) hrn2_anti hrn2_root
  let g : ℝ → ℝ := fun y => (SPoly n).eval y - (-1 : ℝ) ^ n
  have hg_cont : Continuous g :=
    (𝓍                     _).sub continuous_const
  have hg_at_r' : ∀ k : Fin (n - 1), 0 < (-1 : ℝ) ^ (k.val + 1) * g (r' k) := by
    intro k
    have hp_sign : 0 < (-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k) :=
      hsign_n.2.1 k (r' k) (h_inter k).1 (h_inter k).2
    have hS_eq : (SPoly n).eval (r' k) = (pPoly n).eval (r' k) := by
      simp only [SPoly, 𝓘                  , 𝒶                  , 𝒻                ,
        𝓁                , (hr'_root k).eq_zero, mul_zero, add_zero]
    have hg_eq : (-1 : ℝ) ^ (k.val + 1) * g (r' k) =
        (-1 : ℝ) ^ (k.val + 1) * (pPoly n).eval (r' k) -
          (-1 : ℝ) ^ (k.val + 1) * (-1 : ℝ) ^ n := by
      dsimp [g]; rw [hS_eq]; ring
    rw [hg_eq]
    rcases neg_one_pow_eq_or ℝ (k.val + 1) with hk1 | hk1 <;>
      rcases neg_one_pow_eq_or ℝ n with hn_pow | hn_pow
    · have hpar : (-1 : ℝ) ^ (k.val + 1) = (-1 : ℝ) ^ n := by rw [hk1, hn_pow]
      have hgt1 := pPoly_eval_root_gt_one hn r' hr'_neg hr'_anti hr'_root k hpar
      rw [hk1] at hgt1 ⊢; rw [hn_pow]; linarith
    · rw [hk1] at hp_sign ⊢; rw [hn_pow]; linarith
    · rw [hk1] at hp_sign ⊢; rw [hn_pow]; linarith
    · have hpar : (-1 : ℝ) ^ (k.val + 1) = (-1 : ℝ) ^ n := by rw [hk1, hn_pow]
      have hgt1 := pPoly_eval_root_gt_one hn r' hr'_neg hr'_anti hr'_root k hpar
      rw [hk1] at hgt1 ⊢; rw [hn_pow]; linarith
  have hS_bot : ∃ M < r' ⟨n - 2, by omega⟩, ∀ y ≤ M, 0 < (-1 : ℝ) ^ n * g y := by
    have hp_S : (SPoly n - 𝒩            ((-1 : ℝ) ^ n)).natDegree = n := by
      have hdegS := natDegree_SPoly hn1
      have hC_deg : (𝒩            ((-1 : ℝ) ^ n)).natDegree = 0 := 𝕌                      _
      refine le_antisymm ?_ ?_
      · exact 𝕂                           _ _ |>.trans (by rw [hdegS, hC_deg]; omega)
      · refine 𝓆                                  ?_
        rw [𝓓                   , coeff_SPoly_self hn1,
          𝔄                             (by omega : n ≠ 0), sub_zero]
        exact mul_ne_zero (by norm_num) (𝒢.mpr                (𝒥                     n))
    have hp_lead : 0 < (SPoly n - 𝒩            ((-1 : ℝ) ^ n)).coeff n := by
      rw [𝓓                   , coeff_SPoly_self hn1,
        𝔄                             (by omega : n ≠ 0), sub_zero]
      have hfac : (n.factorial : ℝ) > 0 := 𝒰.mpr            (𝒱                 n)
      positivity
    rcases pos_neg_one_pow_eval_of_le hp_S hp_lead with ⟨M0, _, hM0⟩
    let M := min M0 (r' ⟨n - 2, by omega⟩ - 1)
    refine ⟨M, lt_of_le_of_lt (min_le_right _ _) (by linarith), fun y hy => ?_⟩
    have hy0 : y ≤ M0 := le_trans hy (min_le_left _ _)
    simpa [g] using hM0 y hy0
  rcases hS_bot with ⟨M, hM_lt, hM_sign⟩
  have hmid_roots : ∀ k : Fin (n - 2),
      ∃ y ∈ Set.Ioo (r' ⟨k.val + 1, by omega⟩) (r' ⟨k.val, by omega⟩), g y = 0 := by
    intro k
    have hlt : r' ⟨k.val + 1, by omega⟩ < r' ⟨k.val, by omega⟩ :=
      hr'_anti (show (⟨k.val, by omega⟩ : Fin (n - 1)) < ⟨k.val + 1, by omega⟩ from
        by change k.val < k.val + 1; omega)
    have h1 := hg_at_r' ⟨k.val + 1, by omega⟩
    have h2 := hg_at_r' ⟨k.val, by omega⟩
    rcases neg_one_pow_eq_or ℝ (k.val + 1) with hk1 | hk1
    · have hk2 : (-1 : ℝ) ^ ((k.val + 1) + 1) = -1 := by
        rw [pow_succ, hk1]; ring
      rw [hk1, one_mul] at h2
      rw [hk2, neg_one_mul, neg_pos] at h1
      have hmem : (0 : ℝ) ∈ Set.Icc (g (r' ⟨k.val + 1, by omega⟩)) (g (r' ⟨k.val, by omega⟩)) :=
        ⟨h1.le, h2.le⟩
      rcases intermediate_value_Icc hlt.le hg_cont.continuousOn hmem with ⟨y, hy_mem, hy0⟩
      refine ⟨y, ⟨lt_of_le_of_ne hy_mem.1 ?_, lt_of_le_of_ne hy_mem.2 ?_⟩, hy0⟩
      · intro heq; subst heq; linarith
      · intro heq; subst heq; linarith
    · have hk2 : (-1 : ℝ) ^ ((k.val + 1) + 1) = 1 := by
        rw [pow_succ, hk1]; ring
      rw [hk1, neg_one_mul, neg_pos] at h2
      rw [hk2, one_mul] at h1
      have hmem : (0 : ℝ) ∈ Set.Icc (g (r' ⟨k.val, by omega⟩)) (g (r' ⟨k.val + 1, by omega⟩)) :=
        ⟨h2.le, h1.le⟩
      rcases intermediate_value_Icc' hlt.le hg_cont.continuousOn hmem with ⟨y, hy_mem, hy0⟩
      refine ⟨y, ⟨lt_of_le_of_ne hy_mem.1 ?_, lt_of_le_of_ne hy_mem.2 ?_⟩, hy0⟩
      · intro heq; subst heq; linarith
      · intro heq; subst heq; linarith
  have hleft_root : ∃ y ∈ Set.Ioo M (r' ⟨n - 2, by omega⟩), g y = 0 := by
    have hM := hM_sign M (le_refl M)
    have hr := hg_at_r' ⟨n - 2, by omega⟩
    have hpow_eq : (-1 : ℝ) ^ ((n - 2 : ℕ) + 1) = -(-1 : ℝ) ^ n := by
      have hn_eq : n = (n - 2 + 1) + 1 := by omega
      conv_rhs => rw [hn_eq, pow_succ]
      ring
    rw [hpow_eq, neg_mul, neg_pos] at hr
    rcases neg_one_pow_eq_or ℝ n with hnp | hnp
    · rw [hnp, one_mul] at hM hr
      have hmem : (0 : ℝ) ∈ Set.Icc (g (r' ⟨n - 2, by omega⟩)) (g M) := ⟨hr.le, hM.le⟩
      rcases intermediate_value_Icc' hM_lt.le hg_cont.continuousOn hmem with ⟨y, hy_mem, hy0⟩
      refine ⟨y, ⟨lt_of_le_of_ne hy_mem.1 ?_, lt_of_le_of_ne hy_mem.2 ?_⟩, hy0⟩
      · intro heq; subst heq; linarith
      · intro heq; subst heq; linarith
    · rw [hnp, neg_one_mul, neg_pos] at hM
      rw [hnp, neg_one_mul, neg_lt_zero] at hr
      have hmem : (0 : ℝ) ∈ Set.Icc (g M) (g (r' ⟨n - 2, by omega⟩)) := ⟨hM.le, hr.le⟩
      rcases intermediate_value_Icc hM_lt.le hg_cont.continuousOn hmem with ⟨y, hy_mem, hy0⟩
      refine ⟨y, ⟨lt_of_le_of_ne hy_mem.1 ?_, lt_of_le_of_ne hy_mem.2 ?_⟩, hy0⟩
      · intro heq; subst heq; linarith
      · intro heq; subst heq; linarith
  choose y_mid hy_mid_mem hy_mid_zero using hmid_roots
  rcases hleft_root with ⟨y_left, hy_left_mem, hy_left_zero⟩
  have hg_zero_val : g 0 = 1 - (-1 : ℝ) ^ n := by
    have hp0 : (pPoly n).eval 0 = 1 := by
      rw [pPoly, eval_pTilde_zero_y, one_pow]
    simp only [g, SPoly, 𝓘                  , 𝒶                  ,
      𝒻                , 𝓁                , mul_zero, zero_mul, add_zero, hp0]
  rcases Nat.even_or_odd n with he | ho
  · have hdeg : (negUnitPolyR n).natDegree = n - 1 := natDegree_negUnitPolyR_even hnm2 he
    let ys : Fin (negUnitPolyR n).natDegree → ℝ := fun i =>
      if h : i.val < n - 2 then y_mid ⟨i.val, h⟩ else y_left
    have hys_neg : ∀ i, ys i < 0 := by
      intro i
      dsimp [ys]
      split_ifs with h
      · exact lt_trans (hy_mid_mem ⟨i.val, h⟩).2 (hr'_neg _)
      · exact lt_trans hy_left_mem.2 (hr'_neg _)
    have hys_anti : StrictAnti ys := by
      intro i j hij
      have hi_lt : i.val < j.val := hij
      have hj_le : j.val ≤ n - 2 := by
        have := j.isLt
        omega
      dsimp [ys]
      by_cases hi : i.val < n - 2 <;> by_cases hj : j.val < n - 2
      · rw [dif_pos hi, dif_pos hj]
        have h1 : y_mid ⟨j.val, hj⟩ < r' ⟨j.val, by omega⟩ := (hy_mid_mem _).2
        have h2 : r' ⟨j.val, by omega⟩ ≤ r' ⟨i.val + 1, by omega⟩ := by
          by_cases h_eq : i.val + 1 = j.val
          · simp [h_eq]
          · exact (hr'_anti (show (⟨i.val + 1, by omega⟩ : Fin (n - 1)) < ⟨j.val, by omega⟩ from
              by change i.val + 1 < j.val; omega)).le
        have h3 : r' ⟨i.val + 1, by omega⟩ < y_mid ⟨i.val, hi⟩ := (hy_mid_mem ⟨i.val, hi⟩).1
        linarith
      · rw [dif_pos hi, dif_neg hj]
        have h1 : y_left < r' ⟨n - 2, by omega⟩ := hy_left_mem.2
        have h2 : r' ⟨n - 2, by omega⟩ ≤ r' ⟨i.val + 1, by omega⟩ := by
          by_cases h_eq : i.val + 1 = n - 2
          · simp [h_eq]
          · exact (hr'_anti (show (⟨i.val + 1, by omega⟩ : Fin (n - 1)) < ⟨n - 2, by omega⟩ from
              by change i.val + 1 < n - 2; omega)).le
        have h3 : r' ⟨i.val + 1, by omega⟩ < y_mid ⟨i.val, hi⟩ := (hy_mid_mem ⟨i.val, hi⟩).1
        linarith
      · exfalso; omega
      · exfalso; omega
    have hys_root : ∀ i, g (ys i) = 0 := by
      intro i
      dsimp [ys]
      split_ifs with h
      · exact hy_mid_zero _
      · exact hy_left_zero
    let xs : Fin (negUnitPolyR n).natDegree → ℝ := fun i => (ys i)⁻¹
    refine all_complex_roots_neg_real_simple (negUnitPolyR_ne_zero hn1) xs ?_ ?_ ?_
    · intro i j hij
      exact hys_anti.injective (inv_injective hij)
    · intro i
      exact inv_lt_zero.mpr (hys_neg i)
    · intro i
      rw [𝓂                ]
      have hy0 : ys i ≠ 0 := (hys_neg i).ne
      have heq := eval_SPoly_sub_eq hn1 hy0
      have hgz : (SPoly n).eval (ys i) - (-1 : ℝ) ^ n = 0 := hys_root i
      rw [hgz] at heq
      have hfac0 : (n.factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     n)
      have hpow0 : (ys i) ^ n ≠ 0 := pow_ne_zero n hy0
      exact (mul_eq_zero.mp heq.symm).resolve_left (mul_ne_zero hfac0 hpow0)
  · have hdeg : (negUnitPolyR n).natDegree = n := natDegree_negUnitPolyR_odd ho
    have hright_root : ∃ y ∈ Set.Ioo (r' ⟨0, hnm1⟩) 0, g y = 0 := by
      have hr0 := hg_at_r' ⟨0, hnm1⟩
      simp only [zero_add, pow_one, neg_one_mul, neg_pos] at hr0
      have hg0 : 0 < g 0 := by
        rw [hg_zero_val, ho.neg_one_pow]
        norm_num
      have hr0_neg : r' ⟨0, hnm1⟩ < 0 := hr'_neg ⟨0, hnm1⟩
      have hmem : (0 : ℝ) ∈ Set.Icc (g (r' ⟨0, hnm1⟩)) (g 0) := ⟨hr0.le, hg0.le⟩
      rcases intermediate_value_Icc hr0_neg.le hg_cont.continuousOn hmem with ⟨y, hy_mem, hy0⟩
      refine ⟨y, ⟨lt_of_le_of_ne hy_mem.1 ?_, lt_of_le_of_ne hy_mem.2 ?_⟩, hy0⟩
      · intro heq; subst heq; linarith
      · intro heq; subst heq; linarith
    rcases hright_root with ⟨y_right, hy_right_mem, hy_right_zero⟩
    let ys : Fin (negUnitPolyR n).natDegree → ℝ := fun i =>
      if h0 : i.val = 0 then y_right
      else if h1 : i.val - 1 < n - 2 then y_mid ⟨i.val - 1, h1⟩
      else y_left
    have hys_neg : ∀ i, ys i < 0 := by
      intro i
      dsimp [ys]
      split_ifs with h0 h1
      · exact hy_right_mem.2
      · exact lt_trans (hy_mid_mem ⟨i.val - 1, h1⟩).2 (hr'_neg _)
      · exact lt_trans hy_left_mem.2 (hr'_neg _)
    have hys_anti : StrictAnti ys := by
      intro i j hij
      have hi_lt : i.val < j.val := hij
      have hj_lt : j.val < n := by have := j.isLt; omega
      dsimp [ys]
      by_cases hi0 : i.val = 0
      · rw [if_pos hi0, if_neg (by omega : j.val ≠ 0)]
        by_cases hj1 : j.val - 1 < n - 2
        · rw [dif_pos hj1]
          have h1 : y_mid ⟨j.val - 1, hj1⟩ < r' ⟨j.val - 1, by omega⟩ := (hy_mid_mem _).2
          have h2 : r' ⟨j.val - 1, by omega⟩ ≤ r' ⟨0, hnm1⟩ := by
            by_cases h_eq : j.val - 1 = 0
            · simp [h_eq]
            · exact (hr'_anti (show (⟨0, hnm1⟩ : Fin (n - 1)) < ⟨j.val - 1, by omega⟩ from
                by change 0 < j.val - 1; omega)).le
          linarith [hy_right_mem.1]
        · rw [dif_neg hj1]
          have h1 : y_left < r' ⟨n - 2, by omega⟩ := hy_left_mem.2
          have h2 : r' ⟨n - 2, by omega⟩ ≤ r' ⟨0, hnm1⟩ :=
            hr'_anti.antitone (show (⟨0, hnm1⟩ : Fin (n - 1)) ≤ ⟨n - 2, by omega⟩ from 𝔔           _)
          linarith [hy_right_mem.1]
      · rw [if_neg hi0, if_neg (by omega : j.val ≠ 0)]
        have hi1 : i.val - 1 < n - 2 := by omega
        rw [dif_pos hi1]
        by_cases hj1 : j.val - 1 < n - 2
        · rw [dif_pos hj1]
          have h1 : y_mid ⟨j.val - 1, hj1⟩ < r' ⟨j.val - 1, by omega⟩ := (hy_mid_mem _).2
          have h2 : r' ⟨j.val - 1, by omega⟩ ≤ r' ⟨i.val, by omega⟩ := by
            by_cases h_eq : i.val = j.val - 1
            · simp [h_eq]
            · exact (hr'_anti (show (⟨i.val, by omega⟩ : Fin (n - 1)) < ⟨j.val - 1, by omega⟩ from
                by change i.val < j.val - 1; omega)).le
          have h3 : r' ⟨i.val, by omega⟩ < y_mid ⟨i.val - 1, hi1⟩ := by
            have hmid1 := (hy_mid_mem ⟨i.val - 1, hi1⟩).1
            have hidx : (⟨(i.val - 1) + 1, by omega⟩ : Fin (n - 1)) = ⟨i.val, by omega⟩ := by
              ext; dsimp; omega
            simpa [hidx] using hmid1
          linarith
        · rw [dif_neg hj1]
          have h1 : y_left < r' ⟨n - 2, by omega⟩ := hy_left_mem.2
          have h2 : r' ⟨n - 2, by omega⟩ ≤ r' ⟨i.val, by omega⟩ := by
            by_cases h_eq : i.val = n - 2
            · simp [h_eq]
            · exact (hr'_anti (show (⟨i.val, by omega⟩ : Fin (n - 1)) < ⟨n - 2, by omega⟩ from
                by change i.val < n - 2; omega)).le
          have h3 : r' ⟨i.val, by omega⟩ < y_mid ⟨i.val - 1, hi1⟩ := by
            have hmid1 := (hy_mid_mem ⟨i.val - 1, hi1⟩).1
            have hidx : (⟨(i.val - 1) + 1, by omega⟩ : Fin (n - 1)) = ⟨i.val, by omega⟩ := by
              ext; dsimp; omega
            simpa [hidx] using hmid1
          linarith
    have hys_root : ∀ i, g (ys i) = 0 := by
      intro i
      dsimp [ys]
      split_ifs
      · exact hy_right_zero
      · exact hy_mid_zero _
      · exact hy_left_zero
    let xs : Fin (negUnitPolyR n).natDegree → ℝ := fun i => (ys i)⁻¹
    refine all_complex_roots_neg_real_simple (negUnitPolyR_ne_zero hn1) xs ?_ ?_ ?_
    · intro i j hij
      exact hys_anti.injective (inv_injective hij)
    · intro i
      exact inv_lt_zero.mpr (hys_neg i)
    · intro i
      rw [𝓂                ]
      have hy0 : ys i ≠ 0 := (hys_neg i).ne
      have heq := eval_SPoly_sub_eq hn1 hy0
      have hgz : (SPoly n).eval (ys i) - (-1 : ℝ) ^ n = 0 := hys_root i
      rw [hgz] at heq
      have hfac0 : (n.factorial : ℝ) ≠ 0 := 𝒢.mpr                (𝒥                     n)
      have hpow0 : (ys i) ^ n ≠ 0 := pow_ne_zero n hy0
      exact (mul_eq_zero.mp heq.symm).resolve_left (mul_ne_zero hfac0 hpow0)

lemma first_conjunct :
    ∀ n : ℕ, 1 ≤ n → ∀ z : ℂ, (OMA.S_arxiv_2502_17274.negativeUnitPolynomial n).IsRoot z →
      z.im = 0 ∧ z.re < 0 ∧
        (OMA.S_arxiv_2502_17274.negativeUnitPolynomial n).derivative.eval z ≠ 0 := by
  intro n hn
  rcases lt_trichotomy n 2 with h1 | rfl | h3
  · have : n = 1 := by omega
    subst this
    exact first_conjunct_one
  · exact first_conjunct_two
  · exact first_conjunct_ge_three h3

end Arxiv250217274

theorem OMA.reusedParent : type_of% @OMA.S_arxiv_2502_17274.main :=
  ⟨Arxiv250217274.first_conjunct, Arxiv250217274.second_conjunct⟩

theorem OMA.solution : OMA.R_arxiv_2502_17274_R1.H1 := by
  intro n hn z hz
  exact (OMA.reusedParent.1 n hn z hz).1
